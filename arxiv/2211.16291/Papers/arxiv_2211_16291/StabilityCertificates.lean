module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2211_16291.UnstableSISOModalTruncation

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Lyapunov, Minimality, and Positive-Real-Part Winding Certificates

This module provides algebraic certificate theorems used to instantiate the numerical examples and
counterexamples of `arxiv.tex` Section 7 without approximate arithmetic:

1. **`posDef_of_strictDiagDom`** and **`isHurwitzStable_of_rat_lyapunov`**:
   symmetric strictly diagonally dominant matrices are positive definite, lifting rational
   `LDLᵀ` Lyapunov matrices `P = L D Lᵀ` and unit upper-triangular congruence matrices `S`
   to `Matrix.IsHurwitzStable` via `Matrix.isHurwitzStable_of_posDef_lyapunov`.
2. **`sisoObsMat`** and **`sisoCtrlMat`**:
   full-rank SISO observability and controllability determinant certificates over `ℝ` and `ℚ`.
3. **`windingNumber_eq_zero_of_pos_re`** and **`re_poly_mul_conj_eval_imag_pos`**:
   positive-real-part winding homotopy on `S¹` and even-coefficient positivity criterion for
   `Re(p_num(jω) * conj(p_den(jω))) > 0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Strict Diagonal Dominance and Rational Lyapunov Certificates -/

section LyapunovCertificates

/-- A real symmetric strictly diagonally dominant matrix `W` is positive definite. -/
theorem posDef_of_strictDiagDom {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.IsHermitian) (hdom : ∀ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| < W i i) :
    W.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hW fun x hx ↦ ?_
  have hsym : ∀ i j : n, W j i = W i j := fun i j ↦ by
    have hij := congrFun (congrFun hW i) j
    simpa [Matrix.conjTranspose_apply] using hij
  have hquad : x ⬝ᵥ (W *ᵥ x) =
      (∑ i : n, W i i * x i ^ 2) +
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, W i j * (x i * x j) := by
    calc x ⬝ᵥ (W *ᵥ x)
        = ∑ i : n, ∑ j : n, W i j * (x i * x j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : n, (W i i * x i ^ 2 + ∑ j ∈ Finset.univ.erase i, W i j * (x i * x j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
      _ = (∑ i : n, W i i * x i ^ 2) +
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, W i j * (x i * x j) := Finset.sum_add_distrib
  have hoff_abs :
      |∑ i : n, ∑ j ∈ Finset.univ.erase i, W i j * (x i * x j)| ≤
        ∑ i : n, (∑ j ∈ Finset.univ.erase i, |W i j|) * x i ^ 2 := by
    have hpt (i j : n) : |W i j * (x i * x j)| ≤ |W i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsq := two_mul_le_add_sq |x i| |x j|
      rw [sq_abs, sq_abs] at hsq
      linarith
    have hsum1 :
        |∑ i : n, ∑ j ∈ Finset.univ.erase i, W i j * (x i * x j)| ≤
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ hpt i j))
    have hswap :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x j ^ 2 / 2)) =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x i ^ 2 / 2) := by
      calc (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x j ^ 2 / 2))
          = ∑ i : n, ∑ j : n, if j = i then 0 else |W i j| * (x j ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if j = i then 0 else
              |W i j| * (x j ^ 2 / 2)) (Finset.mem_univ i)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_erase.mp hj).1]
        _ = ∑ j : n, ∑ i : n, if j = i then 0 else |W i j| * (x j ^ 2 / 2) := Finset.sum_comm
        _ = ∑ j : n, ∑ i : n, if i = j then 0 else |W j i| * (x j ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij, hsym i j]
        _ = ∑ j : n, ∑ i ∈ Finset.univ.erase j, |W j i| * (x j ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else
              |W j i| * (x j ^ 2 / 2)) (Finset.mem_univ j)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [(Finset.mem_erase.mp hi).1]
    have hsplit_sum :
        (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * ((x i ^ 2 + x j ^ 2) / 2)) =
          ∑ i : n, (∑ j ∈ Finset.univ.erase i, |W i j|) * x i ^ 2 := by
      calc (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * ((x i ^ 2 + x j ^ 2) / 2))
          = (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x i ^ 2 / 2)) +
              (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x j ^ 2 / 2)) := by
            simp_rw [add_div, mul_add, Finset.sum_add_distrib]
        _ = (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x i ^ 2 / 2)) +
              (∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * (x i ^ 2 / 2)) := by
            rw [hswap]
        _ = ∑ i : n, ∑ j ∈ Finset.univ.erase i, |W i j| * x i ^ 2 := by
            simp_rw [← two_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i : n, (∑ j ∈ Finset.univ.erase i, |W i j|) * x i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    exact hsum1.trans_eq hsplit_sum
  have hlow : (∑ i : n, (W i i - ∑ j ∈ Finset.univ.erase i, |W i j|) * x i ^ 2) ≤
      star x ⬝ᵥ (W *ᵥ x) := by
    rw [star_trivial, hquad]
    have hneg := (abs_le.mp hoff_abs).1
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hterm_pos : 0 < (W i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |W i₀ j|) * x i₀ ^ 2 :=
    mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_ne_zero hi₀)
  have hsum_pos :
      0 < ∑ i : n, (W i i - ∑ j ∈ Finset.univ.erase i, |W i j|) * x i ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i).le) (sq_nonneg _))
        (Finset.mem_univ i₀))
  exact hsum_pos.trans_le hlow

/-- Rational Lyapunov congruence matrix `Sᵀ * (-(Mᵀ P + P M)) * S` with
`P = L * diagonal d * Lᵀ`. -/
def ratLyapunovCongruence {N : ℕ} (M_q L_q : Matrix (Fin N) (Fin N) ℚ) (d_q : Fin N → ℚ)
    (S_q : Matrix (Fin N) (Fin N) ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  S_qᵀ * (-(M_qᵀ * (L_q * Matrix.diagonal d_q * L_qᵀ) +
    (L_q * Matrix.diagonal d_q * L_qᵀ) * M_q)) * S_q

theorem ratLyapunovCongruence_def {N : ℕ} (M_q L_q : Matrix (Fin N) (Fin N) ℚ) (d_q : Fin N → ℚ)
    (S_q : Matrix (Fin N) (Fin N) ℚ) :
    ratLyapunovCongruence M_q L_q d_q S_q =
      S_qᵀ * (-(M_qᵀ * (L_q * Matrix.diagonal d_q * L_qᵀ) +
        (L_q * Matrix.diagonal d_q * L_qᵀ) * M_q)) * S_q :=
  rfl

private lemma isHermitian_neg_lyap {N : ℕ} (M P : Matrix (Fin N) (Fin N) ℝ)
    (hP : P.IsHermitian) : (-(Mᵀ * P + P * M)).IsHermitian := by
  have hPt : Pᵀ = P := by
    ext i j
    have hij := congrFun (congrFun hP i) j
    simpa [Matrix.conjTranspose_apply] using hij
  change (-(Mᵀ * P + P * M))ᴴ = -(Mᵀ * P + P * M)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPt, add_comm]

private lemma isHermitian_congruence {N : ℕ} (S Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) : (Sᵀ * Q * S).IsHermitian := by
  have hQt : Qᵀ = Q := by
    ext i j
    have hij := congrFun (congrFun hQ i) j
    simpa [Matrix.conjTranspose_apply] using hij
  change (Sᵀ * Q * S)ᴴ = Sᵀ * Q * S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQt, Matrix.mul_assoc]

/-- Rational `LDLᵀ` + upper-triangular congruence Lyapunov certificate for `Matrix.IsHurwitzStable`
on `Fin N`. Every premise on `(M_q, L_q, d_q, S_q)` is decidable over `ℚ`. -/
theorem isHurwitzStable_of_rat_lyapunov {N : ℕ}
    (M_q L_q : Matrix (Fin N) (Fin N) ℚ) (d_q : Fin N → ℚ) (S_q : Matrix (Fin N) (Fin N) ℚ)
    (hL_tri : L_q.IsLowerTriangular)
    (hL_diag : ∀ i : Fin N, L_q i i = 1)
    (hd_pos : ∀ i : Fin N, 0 < d_q i)
    (hS_tri : S_q.IsUpperTriangular)
    (hS_diag : ∀ i : Fin N, S_q i i = 1)
    (hW_dom : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, |ratLyapunovCongruence M_q L_q d_q S_q i j| <
        ratLyapunovCongruence M_q L_q d_q S_q i i) :
    (M_q.map (algebraMap ℚ ℝ)).IsHurwitzStable := by
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  let M : Matrix (Fin N) (Fin N) ℝ := M_q.map φ
  let L : Matrix (Fin N) (Fin N) ℝ := L_q.map φ
  let d : Fin N → ℝ := fun i ↦ φ (d_q i)
  let S : Matrix (Fin N) (Fin N) ℝ := S_q.map φ
  let P : Matrix (Fin N) (Fin N) ℝ := L * Matrix.diagonal d * Lᵀ
  let Q : Matrix (Fin N) (Fin N) ℝ := -(Mᵀ * P + P * M)
  let W : Matrix (Fin N) (Fin N) ℝ := Sᵀ * Q * S
  have hd_real : ∀ i : Fin N, 0 < d i := fun i ↦ Rat.cast_pos.mpr (hd_pos i)
  have hD_pd : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd_real
  have hL_tri_r : L.IsLowerTriangular := fun i j hij ↦ by
    change φ (L_q i j) = 0
    rw [hL_tri hij, map_zero]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri_r]
    exact Finset.prod_eq_one fun i _ ↦ by
      change φ (L_q i i) = 1
      rw [hL_diag i, map_one]
  have hLt_unit : IsUnit Lᵀ :=
    (Matrix.isUnit_iff_isUnit_det Lᵀ).mpr (by rw [Matrix.det_transpose, hL_det]; exact isUnit_one)
  have hP_pd : P.PosDef := by
    have hstar : star Lᵀ * Matrix.diagonal d * Lᵀ = P := by
      simp only [P, Matrix.star_eq_conjTranspose]
      rfl
    rw [← hstar]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hLt_unit).mpr hD_pd
  have hQ_herm : Q.IsHermitian := isHermitian_neg_lyap M P hP_pd.isHermitian
  have hW_herm : W.IsHermitian := isHermitian_congruence S Q hQ_herm
  have hmap_mul {U V : Matrix (Fin N) (Fin N) ℚ} : (U * V).map φ = U.map φ * V.map φ :=
    Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_add {U V : Matrix (Fin N) (Fin N) ℚ} : (U + V).map φ = U.map φ + V.map φ :=
    Matrix.ext fun i j ↦ by simp [map_add]
  have hmap_neg {U : Matrix (Fin N) (Fin N) ℚ} : (-U).map φ = -(U.map φ) :=
    Matrix.ext fun i j ↦ by simp [map_neg]
  have hmap_tr {U : Matrix (Fin N) (Fin N) ℚ} : Uᵀ.map φ = (U.map φ)ᵀ := rfl
  have hW_map : W = (ratLyapunovCongruence M_q L_q d_q S_q).map φ := by
    have hdiag_map : (Matrix.diagonal d_q).map φ = Matrix.diagonal d :=
      Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, d]
    simp only [ratLyapunovCongruence, hmap_mul, hmap_neg, hmap_add, hmap_tr, hdiag_map]
    rfl
  have hW_dom_real : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, |W i j| < W i i := fun i ↦ by
    have hq := hW_dom i
    have hr := Rat.cast_lt (K := ℝ).mpr hq
    change φ (∑ j ∈ Finset.univ.erase i, |ratLyapunovCongruence M_q L_q d_q S_q i j|) <
      φ (ratLyapunovCongruence M_q L_q d_q S_q i i) at hr
    rw [map_sum] at hr
    simp only [hW_map, Matrix.map_apply]
    refine lt_of_eq_of_lt ?_ hr
    exact Finset.sum_congr rfl fun j _ ↦ (Rat.cast_abs _).symm
  have hW_pd : W.PosDef := posDef_of_strictDiagDom hW_herm hW_dom_real
  have hS_tri_r : S.IsUpperTriangular := fun i j hij ↦ by
    change φ (S_q i j) = 0
    rw [hS_tri hij, map_zero]
  have hS_det : S.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hS_tri_r]
    exact Finset.prod_eq_one fun i _ ↦ by
      change φ (S_q i i) = 1
      rw [hS_diag i, map_one]
  have hS_unit : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (by rw [hS_det]; exact isUnit_one)
  have hQ_pd : Q.PosDef := by
    have hstar : star S * Q * S = W := by
      simp only [W, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hS_unit).mp (hstar ▸ hW_pd)
  exact Matrix.isHurwitzStable_of_posDef_lyapunov hP_pd hQ_pd

end LyapunovCertificates

/-! ### 2. SISO Observability and Controllability Determinant Certificates -/

section SISOMinimalityCertificates

/-- Square `N × N` observability matrix of a SISO pair `(M, G)` over a commutative ring `R`. -/
def sisoObsMat {N : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin N) (Fin N) R) (G : Matrix (Fin 1) (Fin N) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ (G * M ^ (i : ℕ)) 0 j

/-- Square `N × N` controllability matrix of a SISO pair `(A, B)` over a commutative ring `R`. -/
def sisoCtrlMat {N : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin N) (Fin 1) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ (A ^ (j : ℕ) * B) i 0

theorem sisoObsMat_def {N : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin N) (Fin N) R) (G : Matrix (Fin 1) (Fin N) R) :
    sisoObsMat M G = Matrix.of fun i j ↦ (G * M ^ i.1) 0 j :=
  rfl

theorem sisoCtrlMat_def {N : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin N) (Fin 1) R) :
    sisoCtrlMat A B = Matrix.of fun i j ↦ (A ^ j.1 * B) i 0 :=
  rfl

private lemma sisoCtrlMat_transpose {N : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin N) (Fin 1) R) :
    (sisoCtrlMat A B)ᵀ = sisoObsMat Aᵀ Bᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, sisoCtrlMat, sisoObsMat, Matrix.of_apply]
  rw [← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.transpose_apply]

/-- A SISO pair `(M, G)` over `ℝ` is observable whenever `(sisoObsMat M G).det ≠ 0`. -/
theorem isObservable_of_sisoObsMat_det_ne_zero {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} {G : Matrix (Fin 1) (Fin N) ℝ}
    (hdet : (sisoObsMat M G).det ≠ 0) :
    M.IsObservable G := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hO_unit : IsUnit (sisoObsMat M G).det := isUnit_iff_ne_zero.mpr hdet
  have hOx : sisoObsMat M G *ᵥ x = 0 := by
    ext i
    have hi := congrFun (hx (i : ℕ)) 0
    simpa [sisoObsMat, Matrix.mulVec, dotProduct] using hi
  calc x = ((sisoObsMat M G)⁻¹ * sisoObsMat M G) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul _ hO_unit, Matrix.one_mulVec]
    _ = (sisoObsMat M G)⁻¹ *ᵥ (sisoObsMat M G *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hOx, Matrix.mulVec_zero]

/-- A SISO pair `(A, B)` over `ℝ` is controllable whenever `(sisoCtrlMat A B).det ≠ 0`. -/
theorem isControllable_of_sisoCtrlMat_det_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) (Fin 1) ℝ}
    (hdet : (sisoCtrlMat A B).det ≠ 0) :
    A.IsControllable B := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field]
  refine isObservable_of_sisoObsMat_det_ne_zero ?_
  rw [← sisoCtrlMat_transpose, Matrix.det_transpose]
  exact hdet

/-- Rational determinant observability certificate for `M_q.map φ`, `G_q.map φ`. -/
theorem isObservable_map_rat_of_det_ne_zero {N : ℕ}
    (M_q : Matrix (Fin N) (Fin N) ℚ) (G_q : Matrix (Fin 1) (Fin N) ℚ)
    (hdet : (sisoObsMat M_q G_q).det ≠ 0) :
    (M_q.map (algebraMap ℚ ℝ)).IsObservable (G_q.map (algebraMap ℚ ℝ)) := by
  refine isObservable_of_sisoObsMat_det_ne_zero ?_
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hmap : sisoObsMat (M_q.map φ) (G_q.map φ) = (sisoObsMat M_q G_q).map φ := by
    ext i j
    simp only [sisoObsMat, Matrix.of_apply, Matrix.map_apply]
    have hpow : (M_q.map φ) ^ (i : ℕ) = (M_q ^ (i : ℕ)).map φ := by
      simpa only [φ.mapMatrix_apply] using (map_pow φ.mapMatrix M_q (i : ℕ)).symm
    rw [hpow]
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (_root_.map_ne_zero φ).mpr hdet

/-- Rational determinant controllability certificate for `A_q.map φ`, `B_q.map φ`. -/
theorem isControllable_map_rat_of_det_ne_zero {N : ℕ}
    (A_q : Matrix (Fin N) (Fin N) ℚ) (B_q : Matrix (Fin N) (Fin 1) ℚ)
    (hdet : (sisoCtrlMat A_q B_q).det ≠ 0) :
    (A_q.map (algebraMap ℚ ℝ)).IsControllable (B_q.map (algebraMap ℚ ℝ)) := by
  refine isControllable_of_sisoCtrlMat_det_ne_zero ?_
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hmap : sisoCtrlMat (A_q.map φ) (B_q.map φ) = (sisoCtrlMat A_q B_q).map φ := by
    ext i j
    simp only [sisoCtrlMat, Matrix.of_apply, Matrix.map_apply]
    have hpow : (A_q.map φ) ^ (j : ℕ) = (A_q ^ (j : ℕ)).map φ := by
      simpa only [φ.mapMatrix_apply] using (map_pow φ.mapMatrix A_q (j : ℕ)).symm
    rw [hpow]
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (_root_.map_ne_zero φ).mpr hdet

end SISOMinimalityCertificates

/-! ### 3. Positive-Real-Part Winding Homotopy and Even-Coefficient Positivity -/

section PositiveRealPartWinding

/-- Any sphere-analytic map `h : ℂ → ℂ` whose values on `sphere 0 1` have strictly positive
real part satisfies `windingNumber (h ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 0`. -/
theorem windingNumber_eq_zero_of_pos_re {h : ℂ → ℂ}
    (han : ∀ w ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ h w)
    (hre : ∀ w ∈ sphere (0 : ℂ) 1, 0 < (h w).re) :
    TauCeti.Contour.windingNumber (h ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 0 := by
  have hcont : ContinuousOn h (sphere (0 : ℂ) 1) :=
    fun w hw ↦ (han w hw).continuousAt.continuousWithinAt
  let H : ℝ → ℝ → ℂ := fun ε t ↦ (1 - ε : ℂ) + (ε : ℂ) * h (circleMap 0 1 t)
  have hH_cont : ContinuousOn (Function.uncurry H)
      (Set.Icc 0 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
      (1 - (q.1.1 : ℂ)) + (q.1.1 : ℂ) * h (circleMap 0 1 q.1.2)
    have hcirc : Continuous fun t : ℝ ↦ circleMap (0 : ℂ) 1 t := continuous_circleMap 0 1
    have hc_h : Continuous fun t : ℝ ↦ h (circleMap 0 1 t) :=
      hcont.comp_continuous hcirc fun t ↦ circleMap_mem_sphere 0 zero_le_one t
    have h1 : Continuous fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
        (q.1.1 : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun q : ↥(Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) ↦
        h (circleMap 0 1 q.1.2) :=
      hc_h.comp (continuous_snd.comp continuous_subtype_val)
    exact (continuous_const.sub h1).add (h1.mul h2)
  have hH_pw : ∀ ε ∈ Set.Icc (0 : ℝ) 1, TauCeti.IsPiecewiseC1On (H ε) 0 (2 * Real.pi) := by
    intro ε _
    refine TauCeti.IsPiecewiseC1On.of_contDiffOn fun t _ ↦ ?_
    have hcirc_c1 : ContDiffAt ℝ 1 (circleMap (0 : ℂ) 1) t :=
      ((contDiff_circleMap 0 1).contDiffAt).of_le le_top
    have hh_c1 : ContDiffAt ℝ 1 h (circleMap 0 1 t) :=
      ((han _ (circleMap_mem_sphere 0 zero_le_one t)).contDiffAt.restrict_scalars ℝ).of_le le_top
    exact (contDiffAt_const.add (contDiffAt_const.mul (hh_c1.comp t hcirc_c1))).contDiffWithinAt
  have hH_closed : ∀ ε ∈ Set.Icc (0 : ℝ) 1, H ε 0 = H ε (2 * Real.pi) := by
    intro ε _
    dsimp only [H]
    have hper : circleMap (0 : ℂ) 1 (2 * Real.pi) = circleMap (0 : ℂ) 1 0 := by
      simpa using periodic_circleMap (0 : ℂ) 1 0
    rw [hper]
  have hH_avoid : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.uIcc 0 (2 * Real.pi), H ε t ≠ 0 := by
    intro ε hε t _ h0
    have hre_pos : 0 < (h (circleMap 0 1 t)).re := hre _ (circleMap_mem_sphere 0 zero_le_one t)
    have hHre : (H ε t).re = (1 - ε) + ε * (h (circleMap 0 1 t)).re := by
      simp [H, Complex.add_re, Complex.sub_re, Complex.mul_re]
    have hpos : 0 < (H ε t).re := by
      rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
      · linarith
      · have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
        have h2 : 0 < ε * (h (circleMap 0 1 t)).re := mul_pos hε_pos hre_pos
        linarith
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have heq := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry
    isPreconnected_Icc hH_cont hH_pw hH_closed hH_avoid
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  have h1 : H 1 = h ∘ circleMap 0 1 := funext fun t ↦ by simp [H]
  have h0 : H 0 = fun _ ↦ (1 : ℂ) := funext fun t ↦ by simp [H]
  rw [h1, h0] at heq
  simpa [TauCeti.Contour.windingNumber_const] using heq

/-- Coefficient of `ω ^ (2 * m)` in `Re(p(jω) * conj(q(jω)))` for polynomials `p, q : R[X]`. -/
def evenReProdCoeff {R : Type*} [Ring R] (p q : R[X]) (m : ℕ) : R :=
  ∑ a ∈ Finset.range (2 * m + 1), (-1 : R) ^ (m + a) * p.coeff a * q.coeff (2 * m - a)

theorem evenReProdCoeff_def {R : Type*} [Ring R] (p q : R[X]) (m : ℕ) :
    evenReProdCoeff p q m =
      ∑ a ∈ Finset.range (2 * m + 1), (-1 : R) ^ (m + a) * p.coeff a * q.coeff (2 * m - a) :=
  rfl

theorem evenReProdCoeff_map_rat (p q : ℚ[X]) (m : ℕ) :
    evenReProdCoeff (p.map (algebraMap ℚ ℝ)) (q.map (algebraMap ℚ ℝ)) m =
      (algebraMap ℚ ℝ) (evenReProdCoeff p q m) := by
  simp only [evenReProdCoeff, map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.coeff_map]

private lemma re_I_pow_mul_star_I_pow (a b : ℕ) :
    (Complex.I ^ a * star (Complex.I ^ b)).re =
      if (a + b) % 2 = 0 then (-1 : ℝ) ^ ((a + b) / 2 + a) else 0 := by
  have hstar : star (Complex.I ^ b) = (-1 : ℂ) ^ b * Complex.I ^ b := by
    rw [star_pow, Complex.star_def, Complex.conj_I, neg_eq_neg_one_mul, mul_pow]
  rw [hstar, mul_left_comm, ← pow_add]
  have hdiv := Nat.div_add_mod (a + b) 2
  set m : ℕ := (a + b) / 2
  rcases Nat.mod_two_eq_zero_or_one (a + b) with hev | hodd
  · simp only [hev, ↓reduceIte]
    have hab : a + b = 2 * m := by linarith
    have hIpow : Complex.I ^ (a + b) = ((-1 : ℝ) ^ m : ℝ) := by
      rw [hab, pow_mul, Complex.I_sq]
      push_cast
      rfl
    have hsign_prod : (-1 : ℝ) ^ a * (-1 : ℝ) ^ b = 1 := by
      rw [← pow_add, hab, pow_mul]
      norm_num
    have hsign_eq : (-1 : ℝ) ^ b = (-1 : ℝ) ^ a := by
      have ha2 : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ b = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ b := by rw [ha2, one_mul]
        _ = (-1 : ℝ) ^ a * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) := mul_assoc _ _ _
        _ = (-1 : ℝ) ^ a := by rw [hsign_prod, mul_one]
    have hcast_b : (-1 : ℂ) ^ b = (((-1 : ℝ) ^ b : ℝ) : ℂ) := by push_cast; rfl
    rw [hIpow, hcast_b, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm, hsign_eq, ← pow_add]
  · simp only [hodd, one_ne_zero, ↓reduceIte]
    have hab : a + b = 2 * m + 1 := by linarith
    have hIpow : Complex.I ^ (a + b) = (-1 : ℂ) ^ m * Complex.I := by
      rw [hab, pow_succ, pow_mul, Complex.I_sq]
    rw [hIpow, ← mul_assoc, ← pow_add]
    have hcast : (-1 : ℂ) ^ (b + m) = (((-1 : ℝ) ^ (b + m) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- Exact real-part expansion of `p(jω) * conj(q(jω))` as an even polynomial in `ω`. -/
theorem re_poly_mul_conj_eval_imag_eq (p q : ℝ[X]) (ω : ℝ) :
    ((p.map Complex.ofRealHom).eval (Complex.I * ω) *
        star ((q.map Complex.ofRealHom).eval (Complex.I * ω))).re =
      ∑ m ∈ Finset.range ((p.natDegree + q.natDegree) / 2 + 1),
        evenReProdCoeff p q m * ω ^ (2 * m) := by
  classical
  set s : ℂ := Complex.I * (ω : ℂ)
  have hpe : (p.map Complex.ofRealHom).eval s =
      ∑ a ∈ Finset.range (p.natDegree + 1), (p.coeff a : ℂ) * s ^ a := by
    rw [Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    exact Finset.sum_congr rfl fun a _ ↦ by simp
  have hqe : star ((q.map Complex.ofRealHom).eval s) =
      ∑ b ∈ Finset.range (q.natDegree + 1), (q.coeff b : ℂ) * star (s ^ b) := by
    rw [Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective, star_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [star_mul, Polynomial.coeff_map, mul_comm]
    simp [Complex.ofRealHom, Complex.conj_ofReal]
  let term : ℕ → ℕ → ℝ := fun a b ↦
    if (a + b) % 2 = 0 then (-1 : ℝ) ^ ((a + b) / 2 + a) * p.coeff a * q.coeff b * ω ^ (a + b)
    else 0
  have hre_prod :
      ((p.map Complex.ofRealHom).eval s * star ((q.map Complex.ofRealHom).eval s)).re =
        ∑ a ∈ Finset.range (p.natDegree + 1), ∑ b ∈ Finset.range (q.natDegree + 1), term a b := by
    rw [hpe, hqe, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hs_a : s ^ a = ((ω ^ a : ℝ) : ℂ) * Complex.I ^ a := by
      dsimp only [s]; rw [mul_pow, mul_comm (Complex.I ^ a)]; push_cast; rfl
    have hs_b : s ^ b = Complex.I ^ b * ((ω ^ b : ℝ) : ℂ) := by
      dsimp only [s]; rw [mul_pow]; push_cast; rfl
    have hstar_b : star (s ^ b) = ((ω ^ b : ℝ) : ℂ) * star (Complex.I ^ b) := by
      rw [hs_b, star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
    have hmul_c : ((p.coeff a : ℂ) * s ^ a) * ((q.coeff b : ℂ) * star (s ^ b)) =
        ((p.coeff a * q.coeff b * ω ^ (a + b) : ℝ) : ℂ) *
          (Complex.I ^ a * star (Complex.I ^ b)) := by
      rw [hs_a, hstar_b, pow_add]; push_cast; ring
    rw [hmul_c, Complex.re_ofReal_mul, re_I_pow_mul_star_I_pow]
    dsimp only [term]
    by_cases hev : (a + b) % 2 = 0
    · simp only [hev, ↓reduceIte]; ring
    · simp only [hev, ↓reduceIte, mul_zero]
  set M : ℕ := (p.natDegree + q.natDegree) / 2
  have hp_le : p.natDegree + 1 ≤ 2 * M + 2 := by omega
  have hq_le : q.natDegree + 1 ≤ 2 * M + 2 := by omega
  have hterm_zero_of_gt : ∀ a b, (p.natDegree < a ∨ q.natDegree < b) → term a b = 0 := by
    rintro a b (ha | hb) <;> dsimp only [term]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt ha]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hb]
  have hLHS_ext :
      ∑ a ∈ Finset.range (p.natDegree + 1), ∑ b ∈ Finset.range (q.natDegree + 1), term a b =
        ∑ a ∈ Finset.range (2 * M + 2), ∑ b ∈ Finset.range (2 * M + 2), term a b := by
    have hinner (a : ℕ) :
        ∑ b ∈ Finset.range (q.natDegree + 1), term a b =
          ∑ b ∈ Finset.range (2 * M + 2), term a b :=
      Finset.sum_subset (Finset.range_mono hq_le) fun b hb hbn ↦
        hterm_zero_of_gt a b (Or.inr (by simp only [Finset.mem_range, not_lt] at hb hbn; omega))
    simp_rw [hinner]
    refine Finset.sum_subset (Finset.range_mono hp_le) fun a ha han ↦ ?_
    refine Finset.sum_eq_zero fun b _ ↦ hterm_zero_of_gt a b
      (Or.inl (by simp only [Finset.mem_range, not_lt] at ha han; omega))
  have hLHS_le :
      ∑ a ∈ Finset.range (2 * M + 2), ∑ b ∈ Finset.range (2 * M + 2), term a b =
        ∑ a ∈ Finset.range (2 * M + 2), ∑ b ∈ Finset.range (2 * M + 2),
          if a + b ≤ 2 * M then term a b else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hle : a + b ≤ 2 * M
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      by_cases hdeg : p.natDegree < a ∨ q.natDegree < b
      · exact hterm_zero_of_gt a b hdeg
      · push Not at hdeg
        have hodd : (a + b) % 2 ≠ 0 := by omega
        simp [term, hodd]
  have hpart :
      ∑ a ∈ Finset.range (2 * M + 2), ∑ b ∈ Finset.range (2 * M + 2),
          (if a + b ≤ 2 * M then term a b else 0) =
        ∑ m ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (2 * M + 2),
          ∑ b ∈ Finset.range (2 * M + 2), if a + b = 2 * m then term a b else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    symm
    by_cases hle : a + b ≤ 2 * M
    · simp only [hle, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (a + b) with hev | hodd
      · have hm_mem : (a + b) / 2 ∈ Finset.range (M + 1) := by
          rw [Finset.mem_range]; omega
        have heq_m : ∀ m : ℕ, (a + b = 2 * m) ↔ m = (a + b) / 2 := fun m ↦ by omega
        simp_rw [heq_m, Finset.sum_ite_eq']
        simp only [hm_mem, ↓reduceIte]
      · simp only [term, hodd, one_ne_zero, ↓reduceIte]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        have hne : a + b ≠ 2 * m := by omega
        simp [hne]
    · simp only [hle, ↓reduceIte]
      refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
      rw [Finset.mem_range] at hm
      have hne : a + b ≠ 2 * m := by omega
      simp [hne]
  have hRHS :
      ∑ m ∈ Finset.range (M + 1), evenReProdCoeff p q m * ω ^ (2 * m) =
        ∑ m ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (2 * M + 2),
          ∑ b ∈ Finset.range (2 * M + 2), if a + b = 2 * m then term a b else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < M + 1 := Finset.mem_range.mp hm
    have h2m_le : 2 * m + 1 ≤ 2 * M + 2 := by omega
    rw [evenReProdCoeff, Finset.sum_mul]
    have hinner : ∀ a ∈ Finset.range (2 * M + 2),
        (∑ b ∈ Finset.range (2 * M + 2), if a + b = 2 * m then term a b else 0) =
          if a ≤ 2 * m then (-1 : ℝ) ^ (m + a) * p.coeff a * q.coeff (2 * m - a) * ω ^ (2 * m)
          else 0 := fun a _ ↦ by
      by_cases ha : a ≤ 2 * m
      · simp only [ha, ↓reduceIte]
        have hb_mem : 2 * m - a ∈ Finset.range (2 * M + 2) := by
          rw [Finset.mem_range]; omega
        have heq_b : ∀ b : ℕ, (a + b = 2 * m) ↔ b = 2 * m - a := fun b ↦ by omega
        simp_rw [heq_b, Finset.sum_ite_eq']
        simp only [hb_mem, ↓reduceIte]
        have hadd : a + (2 * m - a) = 2 * m := by omega
        simp [term, hadd]
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : a + b ≠ 2 * m := by omega
        simp [hne]
    refine Eq.trans ?_ (Finset.sum_congr rfl hinner).symm
    calc ∑ a ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ (m + a) * p.coeff a * q.coeff (2 * m - a) * ω ^ (2 * m)
        = ∑ a ∈ Finset.range (2 * m + 1),
            if a ≤ 2 * m then (-1 : ℝ) ^ (m + a) * p.coeff a * q.coeff (2 * m - a) * ω ^ (2 * m)
            else 0 := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hle : a ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          simp [hle]
      _ = ∑ a ∈ Finset.range (2 * M + 2),
            if a ≤ 2 * m then (-1 : ℝ) ^ (m + a) * p.coeff a * q.coeff (2 * m - a) * ω ^ (2 * m)
            else 0 := by
          refine Finset.sum_subset (Finset.range_mono h2m_le) fun a ha han ↦ ?_
          simp only [Finset.mem_range, not_lt] at ha han
          have hna : ¬ a ≤ 2 * m := by omega
          simp [hna]
  rw [hre_prod, hLHS_ext, hLHS_le, hpart, ← hRHS]

/-- Rational even-coefficient positivity certificate: if `evenReProdCoeff p_q q_q 0 > 0` and all
even coefficients of `m ≤ (deg p_q + deg q_q) / 2` are nonnegative, then
`0 < Re(p(jω) * conj(q(jω)))` for all `ω : ℝ`. -/
theorem re_poly_mul_conj_eval_imag_pos_of_rat (p_q q_q : ℚ[X])
    (h0 : 0 < evenReProdCoeff p_q q_q 0)
    (hnn : ∀ m ∈ Finset.range ((p_q.natDegree + q_q.natDegree) / 2 + 1),
      0 ≤ evenReProdCoeff p_q q_q m) (ω : ℝ) :
    0 < (((p_q.map (algebraMap ℚ ℝ)).map Complex.ofRealHom).eval (Complex.I * ω) *
      star (((q_q.map (algebraMap ℚ ℝ)).map Complex.ofRealHom).eval (Complex.I * ω))).re := by
  let p := p_q.map (algebraMap ℚ ℝ)
  let q := q_q.map (algebraMap ℚ ℝ)
  have hdegp : p.natDegree = p_q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective p_q
  have hdegq : q.natDegree = q_q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective q_q
  rw [re_poly_mul_conj_eval_imag_eq p q ω, hdegp, hdegq]
  set M : ℕ := (p_q.natDegree + q_q.natDegree) / 2
  have hterm_nn : ∀ m ∈ Finset.range (M + 1), 0 ≤ evenReProdCoeff p q m * ω ^ (2 * m) :=
    fun m hm ↦ by
      have hm_r : 0 ≤ evenReProdCoeff p q m := by
        rw [evenReProdCoeff_map_rat]
        exact Rat.cast_nonneg.mpr (hnn m hm)
      have hpow : 0 ≤ ω ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg ω) m
      exact mul_nonneg hm_r hpow
  have h0_pos : 0 < evenReProdCoeff p q 0 * ω ^ (2 * 0) := by
    rw [evenReProdCoeff_map_rat, mul_zero, pow_zero, mul_one]
    exact Rat.cast_pos.mpr h0
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (f := fun m ↦ evenReProdCoeff p q m * ω ^ (2 * m))
      hterm_nn (Finset.mem_range.mpr (Nat.zero_lt_succ M)))

end PositiveRealPartWinding

end Papers.arxiv_2211_16291
