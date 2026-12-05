module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.RealHamiltonianForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euclidean, Reflection, and Companion-Matrix Helpers for Exceptional Models

This module factors out shared Euclidean basis lemmas, pairwise-orthogonal reflection expansion
identities (`refl_orth_pair`, `refl_orth₃`, `refl_orth₄`), algebraic `ℤ[√k]` matrix arithmetic
(`intMat`, `toRealMat`), and companion-matrix characteristic polynomial machinery (`companionMat`)
used across `ExceptionalFG.lean`, `ExceptionalE6.lean`, `ExceptionalE7.lean`, and
`ExceptionalE8.lean`.
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix Polynomial

/-! ### Standard Orthonormal Basis Helpers in `EuclideanSpace ℝ (Fin n)` -/

/-- Standard `i`-th orthonormal basis vector in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def stdBasisVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

theorem stdBasisVec_def (n : ℕ) (i : Fin n) :
    stdBasisVec n i = EuclideanSpace.single i 1 := by rfl

@[simp]
theorem inner_stdBasisVec (n : ℕ) (i j : Fin n) :
    inner ℝ (stdBasisVec n i) (stdBasisVec n j) = if i = j then 1 else 0 := by
  rw [stdBasisVec_def, stdBasisVec_def, EuclideanSpace.inner_single_left]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

@[simp]
theorem stdBasisVec_ofLp (n : ℕ) (i k : Fin n) :
    (stdBasisVec n i).ofLp k = if k = i then 1 else 0 := by
  simp [stdBasisVec_def, EuclideanSpace.single]

theorem euclidean_inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ k : Fin n, x.ofLp k * y.ofLp k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

@[simp]
theorem euclidean_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ k : Fin n, x.ofLp k * x.ofLp k := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_sum]

/-! ### Orthogonal Reflection Composition Identities -/

theorem refl_orth_pair {r : ℕ} {a b v : EuclideanSpace ℝ (Fin r)}
    (ha : inner ℝ a a = 2) (hb : inner ℝ b b = 2) (hab : inner ℝ a b = 0) :
    Submodule.reflection (ℝ ∙ a)ᗮ (Submodule.reflection (ℝ ∙ b)ᗮ v) =
      v - inner ℝ v a • a - inner ℝ v b • b := by
  have h1 : Submodule.reflection (ℝ ∙ b)ᗮ v = v - inner ℝ v b • b := by
    rw [reflection_orthogonal_singleton_apply, hb]
    have hcoeff : 2 * inner ℝ v b / 2 = inner ℝ v b := by ring
    rw [hcoeff]
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  rw [h1, reflection_orthogonal_singleton_apply, ha, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, hba, mul_zero, sub_zero]
  have hcoeff : 2 * inner ℝ v a / 2 = inner ℝ v a := by ring
  rw [hcoeff]
  abel

theorem refl_orth₃ {r : ℕ} {a b c v : EuclideanSpace ℝ (Fin r)}
    (ha : inner ℝ a a = 2) (hb : inner ℝ b b = 2) (hc : inner ℝ c c = 2)
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0) :
    ((Submodule.reflection (ℝ ∙ a)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ b)ᗮ).toLinearMap.comp
        (Submodule.reflection (ℝ ∙ c)ᗮ).toLinearMap)) v =
      v - inner ℝ v a • a - inner ℝ v b • b - inner ℝ v c • c := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  have hc0 : Submodule.reflection (ℝ ∙ c)ᗮ v = v - inner ℝ v c • c := by
    rw [reflection_orthogonal_singleton_apply, hc]
    have hcoeff : 2 * inner ℝ v c / 2 = inner ℝ v c := by ring
    rw [hcoeff]
  have hca : inner ℝ c a = 0 := by rw [real_inner_comm, hac]
  have hcb : inner ℝ c b = 0 := by rw [real_inner_comm, hbc]
  rw [hc0, refl_orth_pair ha hb hab, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hca,
    mul_zero, sub_zero, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hcb, mul_zero,
    sub_zero]
  abel

theorem refl_orth₄ {r : ℕ} {a b c d v : EuclideanSpace ℝ (Fin r)}
    (ha : inner ℝ a a = 2) (hb : inner ℝ b b = 2) (hc : inner ℝ c c = 2) (hd : inner ℝ d d = 2)
    (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (had : inner ℝ a d = 0)
    (hbc : inner ℝ b c = 0) (hbd : inner ℝ b d = 0) (hcd : inner ℝ c d = 0) :
    ((Submodule.reflection (ℝ ∙ a)ᗮ).toLinearMap.comp
      ((Submodule.reflection (ℝ ∙ b)ᗮ).toLinearMap.comp
        ((Submodule.reflection (ℝ ∙ c)ᗮ).toLinearMap.comp
          (Submodule.reflection (ℝ ∙ d)ᗮ).toLinearMap))) v =
      v - inner ℝ v a • a - inner ℝ v b • b - inner ℝ v c • c - inner ℝ v d • d := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  have hd0 : Submodule.reflection (ℝ ∙ d)ᗮ v = v - inner ℝ v d • d := by
    rw [reflection_orthogonal_singleton_apply, hd]
    have hcoeff : 2 * inner ℝ v d / 2 = inner ℝ v d := by ring
    rw [hcoeff]
  have hda : inner ℝ d a = 0 := by rw [real_inner_comm, had]
  have hdb : inner ℝ d b = 0 := by rw [real_inner_comm, hbd]
  have hdc : inner ℝ d c = 0 := by rw [real_inner_comm, hcd]
  have h3 := refl_orth₃ ha hb hc hab hac hbc (v := v - inner ℝ v d • d)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at h3
  rw [hd0, h3, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hda, mul_zero, sub_zero,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, hdb, mul_zero, sub_zero,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real, hdc, mul_zero, sub_zero]
  abel

/-! ### Exact `ℤ[√k]` Matrix Arithmetic and Companion Characteristic Polynomials -/

/-- Matrix constructed from a 2D array of entries, padded with `0`. -/
@[expose] def intMat {n : ℕ} (rows : Array (Array ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (rows.getD i.val #[]).getD j.val 0

theorem intMat_apply {n : ℕ} (rows : Array (Array ℤ)) (i j : Fin n) :
    intMat (n := n) rows i j = (rows.getD i.val #[]).getD j.val 0 := by rfl

/-- Real matrix `s • (A + d • B)` backed by integer matrices `A, B`. -/
noncomputable def toRealMat {n : ℕ} (s d : ℝ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  s • (A.map Int.cast + d • B.map Int.cast)

theorem toRealMat_def {n : ℕ} (s d : ℝ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    toRealMat s d A B = s • (A.map Int.cast + d • B.map Int.cast) := by rfl

theorem toRealMat_apply {n : ℕ} (s d : ℝ) (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    toRealMat s d A B i j = s * ((A i j : ℝ) + d * (B i j : ℝ)) := by rfl

theorem toRealMat_mul {n : ℕ} {k : ℤ} {s₁ s₂ d : ℝ} (hd : d * d = (k : ℝ))
    (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℤ) :
    toRealMat s₁ d A₁ B₁ * toRealMat s₂ d A₂ B₂ =
      toRealMat (s₁ * s₂) d
        (A₁ * A₂ + Matrix.of fun i j ↦ k * (B₁ * B₂) i j) (A₁ * B₂ + B₁ * A₂) := by
  ext i j
  simp only [toRealMat_def, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.of_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sum]
  calc
    ∑ x : Fin n, s₁ * ((A₁ i x : ℝ) + d * (B₁ i x : ℝ)) *
        (s₂ * ((A₂ x j : ℝ) + d * (B₂ x j : ℝ)))
      = ∑ x : Fin n, ((s₁ * s₂) * ((A₁ i x : ℝ) * (A₂ x j : ℝ)) +
          (s₁ * s₂ * (k : ℝ)) * ((B₁ i x : ℝ) * (B₂ x j : ℝ)) +
          ((s₁ * s₂ * d) * ((A₁ i x : ℝ) * (B₂ x j : ℝ)) +
            (s₁ * s₂ * d) * ((B₁ i x : ℝ) * (A₂ x j : ℝ)))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc
          s₁ * ((A₁ i x : ℝ) + d * (B₁ i x : ℝ)) * (s₂ * ((A₂ x j : ℝ) + d * (B₂ x j : ℝ)))
            = (s₁ * s₂) * ((A₁ i x : ℝ) * (A₂ x j : ℝ)) +
                (s₁ * s₂ * (d * d)) * ((B₁ i x : ℝ) * (B₂ x j : ℝ)) +
                ((s₁ * s₂ * d) * ((A₁ i x : ℝ) * (B₂ x j : ℝ)) +
                  (s₁ * s₂ * d) * ((B₁ i x : ℝ) * (A₂ x j : ℝ))) := by
              ring
          _ = _ := by rw [hd]
    _ = (s₁ * s₂) * ((∑ x : Fin n, (A₁ i x : ℝ) * (A₂ x j : ℝ) +
          (k : ℝ) * ∑ x : Fin n, (B₁ i x : ℝ) * (B₂ x j : ℝ)) +
          d * (∑ x : Fin n, (A₁ i x : ℝ) * (B₂ x j : ℝ) +
            ∑ x : Fin n, (B₁ i x : ℝ) * (A₂ x j : ℝ))) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

theorem toRealMat_transpose {n : ℕ} (s d : ℝ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    (toRealMat s d A B)ᵀ = toRealMat s d Aᵀ Bᵀ := by
  ext i j
  simp only [toRealMat_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.map_apply, smul_eq_mul]

theorem toRealMat_eq_one {n : ℕ} {s d : ℝ} {A B : Matrix (Fin n) (Fin n) ℤ}
    {m : ℤ} (hm : s * (m : ℝ) = 1) (hA : A = Matrix.diagonal (fun _ ↦ m)) (hB : B = 0) :
    toRealMat s d A B = 1 := by
  subst hA hB
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [toRealMat_def, hm]
  · simp [toRealMat_def, hij]

theorem toRealMat_eq_neg_one {n : ℕ} {s d : ℝ} {A B : Matrix (Fin n) (Fin n) ℤ}
    {m : ℤ} (hm : s * (m : ℝ) = 1) (hA : A = Matrix.diagonal (fun _ ↦ -m)) (hB : B = 0) :
    toRealMat s d A B = -1 := by
  subst hA hB
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [toRealMat_def, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
      Matrix.diagonal_apply_eq, Matrix.zero_apply, Int.cast_neg, Int.cast_zero, mul_zero,
      add_zero, smul_eq_mul, Matrix.neg_apply, Matrix.one_apply_eq]
    linear_combination -hm
  · simp [toRealMat_def, hij]

theorem toRealMat_eq_of_div {n : ℕ} {s₁ s₂ d : ℝ} {m : ℤ}
    (hs : s₁ * (m : ℝ) = s₂)
    {A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℤ}
    (hA : A₁ = Matrix.of fun i j ↦ m * A₂ i j) (hB : B₁ = Matrix.of fun i j ↦ m * B₂ i j) :
    toRealMat s₁ d A₁ B₁ = toRealMat s₂ d A₂ B₂ := by
  subst hA hB
  ext i j
  simp only [toRealMat_def, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul, Int.cast_mul]
  rw [← hs]
  ring

/-- Companion matrix of size `m + 1` with last column `-c`, whose characteristic polynomial
is `X^(m+1) + ∑ k, C (c k) * X^k`. -/
def companionMat {m : ℕ} (c : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j = Fin.last m then -c i else if i.val = j.val + 1 then 1 else 0

theorem companionMat_apply {m : ℕ} (c : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    companionMat c i j =
      if j = Fin.last m then -c i else if i.val = j.val + 1 then 1 else 0 := by rfl

theorem companionMat_zero (c : Fin 1 → ℝ) :
    (companionMat c).charpoly = X + C (c 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp [companionMat, Matrix.charmatrix]

theorem companionMat_succ {m : ℕ} (c : Fin (m + 2) → ℝ) :
    (companionMat c).charpoly =
      X * (companionMat (fun i : Fin (m + 1) ↦ c i.succ)).charpoly + C (c 0) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  have hsum : (∑ j : Fin (m + 2), (-1 : ℝ[X]) ^ (j : ℕ) *
        (companionMat c).charmatrix 0 j *
        ((companionMat c).charmatrix.submatrix Fin.succ j.succAbove).det) =
      (-1 : ℝ[X]) ^ (0 : ℕ) * (companionMat c).charmatrix 0 0 *
          ((companionMat c).charmatrix.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det +
        (-1 : ℝ[X]) ^ (Fin.last (m + 1) : ℕ) *
          (companionMat c).charmatrix 0 (Fin.last (m + 1)) *
          ((companionMat c).charmatrix.submatrix Fin.succ
            (Fin.last (m + 1)).succAbove).det := by
    rw [Fin.sum_univ_succ]
    congr 1
    rw [Fin.sum_univ_castSucc]
    have hzero : (∑ j : Fin m, (-1 : ℝ[X]) ^ (j.castSucc.succ : ℕ) *
        (companionMat c).charmatrix 0 j.castSucc.succ *
        ((companionMat c).charmatrix.submatrix Fin.succ
          j.castSucc.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne0 : (0 : Fin (m + 2)) ≠ j.castSucc.succ := by simp [Fin.ext_iff]
      have hneLast : j.castSucc.succ ≠ Fin.last (m + 1) := by
        simp [Fin.ext_iff]
        omega
      simp [Matrix.charmatrix_apply_ne _ _ _ hne0, companionMat, hneLast]
    rw [hzero, zero_add]
    rfl
  rw [hsum]
  have h00 : (companionMat c).charmatrix 0 0 = X := by
    have hneLast : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
    simp [Matrix.charmatrix_apply_eq, companionMat, hneLast]
  have h0last : (companionMat c).charmatrix 0 (Fin.last (m + 1)) = C (c 0) := by
    simp [Matrix.charmatrix, companionMat]
  have hsub0 : (companionMat c).charmatrix.submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
      (companionMat (fun i : Fin (m + 1) ↦ c i.succ)).charmatrix := by
    ext i j : 2
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    by_cases hij : i = j
    · subst hij
      have hlast : (i.succ = Fin.last (m + 1)) ↔ (i = Fin.last m) := by simp [Fin.ext_iff]
      simp [Matrix.charmatrix_apply_eq, companionMat, hlast]
    · have hij' : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
      have hlast : (j.succ = Fin.last (m + 1)) ↔ (j = Fin.last m) := by simp [Fin.ext_iff]
      simp [Matrix.charmatrix_apply_ne _ _ _ hij,
        Matrix.charmatrix_apply_ne _ _ _ hij', companionMat, hlast]
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ[X] :=
    (companionMat c).charmatrix.submatrix Fin.succ (Fin.last (m + 1)).succAbove
  have hT_ut : T.IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    have hsub : (Fin.last (m + 1)).succAbove j = j.castSucc := by rw [Fin.succAbove_last]
    have hne : i.succ ≠ j.castSucc := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    have hneLast : j.castSucc ≠ Fin.last (m + 1) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    have hneAdj : (i.succ : ℕ) ≠ (j.castSucc : ℕ) + 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    change (companionMat c).charmatrix i.succ ((Fin.last (m + 1)).succAbove j) = 0
    rw [hsub, Matrix.charmatrix_apply_ne _ _ _ hne]
    simp only [companionMat, Matrix.of_apply, hneLast, ↓reduceIte, hneAdj, map_zero, neg_zero]
  have hT_diag : ∀ i : Fin (m + 1), T i i = -1 := by
    intro i
    have hsub : (Fin.last (m + 1)).succAbove i = i.castSucc := by rw [Fin.succAbove_last]
    have hne : i.succ ≠ i.castSucc := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    have hneLast : i.castSucc ≠ Fin.last (m + 1) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      omega
    have hAdj : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
    change (companionMat c).charmatrix i.succ ((Fin.last (m + 1)).succAbove i) = -1
    rw [hsub, Matrix.charmatrix_apply_ne _ _ _ hne]
    simp only [companionMat, Matrix.of_apply, hneLast, ↓reduceIte, hAdj, map_one]
  have hT_det : T.det = (-1 : ℝ[X]) ^ (m + 1) := by
    rw [Matrix.det_of_isUpperTriangular hT_ut]
    simp [hT_diag]
  change (-1 : ℝ[X]) ^ (0 : ℕ) * (companionMat c).charmatrix 0 0 *
        ((companionMat c).charmatrix.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det +
      (-1 : ℝ[X]) ^ (Fin.last (m + 1) : ℕ) *
        (companionMat c).charmatrix 0 (Fin.last (m + 1)) * T.det =
    X * (companionMat (fun i : Fin (m + 1) ↦ c i.succ)).charpoly + C (c 0)
  rw [h00, h0last, hsub0, hT_det]
  simp only [pow_zero, one_mul, Fin.val_last, Matrix.charpoly]
  have hsign : (-1 : ℝ[X]) ^ (m + 1) * C (c 0) * (-1 : ℝ[X]) ^ (m + 1) = C (c 0) := by
    rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [hsign]

theorem charpoly_eq_companionMat {m : ℕ} (M B Binv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (c : Fin (m + 1) → ℝ) (hB : B * Binv = 1) (hMB : M * B = B * companionMat c) :
    M.charpoly = (companionMat c).charpoly := by
  have hdet : B.det ≠ 0 := by
    have h := congr_arg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  exact Matrix.charpoly_eq_of_mul_eq_mul hdet hMB

/-- Integer companion matrix for `by decide` similarity checks. -/
@[expose] def companionIntMat {m : ℕ} (c : Fin (m + 1) → ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦
    if j = Fin.last m then -c i else if i.val = j.val + 1 then 1 else 0

theorem companionMat_eq_toRealMat {m : ℕ} (d : ℝ) (c : Fin (m + 1) → ℤ) :
    companionMat (fun i ↦ (c i : ℝ)) = toRealMat (1 : ℝ) d (companionIntMat c) 0 := by
  ext i j
  by_cases hj : j = Fin.last m
  · simp [companionMat, toRealMat_def, companionIntMat, hj]
  · by_cases hadj : i.val = j.val + 1
    · simp [companionMat, toRealMat_def, companionIntMat, hj, hadj]
    · simp [companionMat, toRealMat_def, companionIntMat, hj, hadj]

end Papers.arxiv_2205_03844
