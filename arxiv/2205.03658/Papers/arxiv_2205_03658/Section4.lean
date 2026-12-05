module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Some Estimate for the
   Norm of an Interpolation Projector", arXiv:2205.03658, https://arxiv.org/abs/2205.03658, DOI:
   https://doi.org/10.18255/1818-1015-2022-2-92-103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03658.Section3

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: Connection with Interpolation on a Ball (`arxiv-2205.03658`)

This module formalizes Section 4 of Mikhail Nevskii, *On Some Estimate for the Norm of an
Interpolation Projector* (`arXiv:2205.03658`):

- Maximal volume of a simplex inscribed in a Euclidean ball and uniqueness of regular inscribed
  simplices (Fejes Tóth 1964, Slepian 1969, Vandev 1992).
- Exact formula for the basic Lagrange polynomials of a regular simplex inscribed in a Euclidean
  ball and the Nevskii–Ukhalov (2019) formula $\|P\|_B = \max\{\psi(a), \psi(a + 1)\}$.
- Equation (14): $\sqrt{n} \le \|P\|_B \le \sqrt{n + 1}$, together with both equality
  characterizations ($\|P\|_B = \sqrt{n} \iff n = 1$ and $\|P\|_B = \sqrt{n + 1} \iff
  \exists m,\, n + 1 = m^2$).
- Repaired second proof of Theorem 2 via the circumscribing ball $B(0; \sqrt{n})$, together with
  the erratum disproof showing $Q_n' \not\subseteq B_n$ for all $n \ge 2$.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2205_03658

public section

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Maximal Volume of a Simplex in a Euclidean Ball -/

private lemma rpow_half_sq_eq_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
  rw [← Real.rpow_natCast (x ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hx]
  norm_num

private noncomputable def scaledBallMatrix {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j c ↦
    Fin.lastCases (1 / Real.sqrt (n : ℝ)) (fun i : Fin n ↦ R⁻¹ * (s.points j i - x₀ i)) c

private lemma scaledBallMatrix_det {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (scaledBallMatrix x₀ R s).det =
      (vertexMatrix s).det * (R ^ n)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r c ↦
      if r = c then Fin.lastCases (1 / Real.sqrt (n : ℝ)) (fun _ : Fin n ↦ R⁻¹) c
      else if r = Fin.last n then Fin.lastCases (0 : ℝ) (fun i : Fin n ↦ -R⁻¹ * x₀ i) c
      else 0
  have hmul : vertexMatrix s * C = scaledBallMatrix x₀ R s := by
    ext j c
    rw [Matrix.mul_apply]
    refine Fin.lastCases ?_ ?_ c
    · rw [Finset.sum_eq_single (Fin.last n)]
      · simp [C, scaledBallMatrix]
      · intro k _ hk; simp [C, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i
      have hine : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      rw [Finset.sum_eq_add i.castSucc (Fin.last n)]
      · simp only [C, scaledBallMatrix, Matrix.of_apply, ite_true, hine.symm, ite_false,
          Fin.lastCases_castSucc, vertexMatrix_apply, augVec_castSucc, augVec_last, one_mul]
        ring
      · exact hine
      · intro k _ hk; simp [C, hk.1, hk.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hCT_tri : Cᵀ.BlockTriangular id := by
    intro c r hcr
    have hne : r ≠ c := ne_of_lt hcr
    have hrlast : r ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hcr (Fin.le_last c))
    simp [C, hne, hrlast]
  have hC_det : C.det = (R ^ n)⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hCT_tri, Fin.prod_univ_castSucc]
    simp only [Matrix.transpose_apply, C, Matrix.of_apply, ite_true, Fin.lastCases_castSucc,
      Fin.lastCases_last, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
  rw [← hmul, Matrix.det_mul, hC_det, mul_assoc]

private lemma scaledBallMatrix_gram_apply {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (j k : Fin (n + 1)) :
    (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ) j k =
      ⟪R⁻¹ • (s.points j - x₀), R⁻¹ • (s.points k - x₀)⟫ + 1 / (n : ℝ) := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.conjTranspose_apply, star_trivial, scaledBallMatrix, Matrix.of_apply,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  have hlast : (1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) = 1 / (n : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hinner : ∑ i : Fin n, (R⁻¹ * (s.points j i - x₀ i)) * (R⁻¹ * (s.points k i - x₀ i)) =
      ⟪R⁻¹ • (s.points j - x₀), R⁻¹ • (s.points k - x₀)⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hlast, hinner]

private lemma scaledBallMatrix_gram_det_sq {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (M * Mᴴ).det = M.det ^ 2 := by
  have hH : Mᴴ = Mᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hH, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma scaledBallMatrix_gram_diag_le {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ Metric.closedBall x₀ R) (j : Fin (n + 1)) :
    (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ) j j ≤
      ((n : ℝ) + 1) / (n : ℝ) := by
  rw [scaledBallMatrix_gram_apply, real_inner_self_eq_norm_sq]
  have hnorm : ‖R⁻¹ • (s.points j - x₀)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm]
    calc R⁻¹ * dist (s.points j) x₀ ≤ R⁻¹ * R :=
          mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hs j)) (inv_nonneg.mpr hR.le)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hsq : ‖R⁻¹ • (s.points j - x₀)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (R⁻¹ • (s.points j - x₀))]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsplit : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  linarith

private lemma scaledBallMatrix_gram_sum_eigenvalues_le {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ Metric.closedBall x₀ R)
    (hG : (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ).IsHermitian) :
    ∑ i : Fin (n + 1), hG.eigenvalues i ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) / (n : ℝ)) := by
  have htr : ∑ i : Fin (n + 1), hG.eigenvalues i =
      (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ).trace := by
    simpa using hG.trace_eq_sum_eigenvalues.symm
  rw [htr, Matrix.trace]
  calc ∑ j : Fin (n + 1), (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ).diag j
      ≤ ∑ _j : Fin (n + 1), (((n : ℝ) + 1) / (n : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ scaledBallMatrix_gram_diag_le hn hR s hs j
    _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) / (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma scaledBallMatrix_det_sq_le {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ Metric.closedBall x₀ R) :
    (scaledBallMatrix x₀ R s).det ^ 2 ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) := by
  let M := scaledBallMatrix x₀ R s
  let G := M * Mᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let c : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hM_ne : M.det ≠ 0 := by
    rw [scaledBallMatrix_det x₀ R s]
    exact mul_ne_zero (mul_ne_zero (vertexMatrix_det_ne_zero s)
      (inv_ne_zero (pow_pos hR n).ne')) (inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne')
  have hdet : ∏ i : Fin (n + 1), hG.eigenvalues i = M.det ^ 2 := by
    have h := hG.det_eq_prod_eigenvalues
    rw [scaledBallMatrix_gram_det_sq] at h
    exact h.symm
  have htr_le : ∑ i : Fin (n + 1), hG.eigenvalues i ≤ ((n : ℝ) + 1) * c :=
    scaledBallMatrix_gram_sum_eigenvalues_le hn hR s hs hG
  have heig_pos : ∀ i : Fin (n + 1), 0 < hG.eigenvalues i := fun i ↦ by
    have hnn := Matrix.eigenvalues_self_mul_conjTranspose_nonneg M i
    refine lt_of_le_of_ne hnn fun hzi ↦ hM_ne (sq_eq_zero_iff.mp ?_)
    rw [← hdet]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzi.symm
  have hlog_sum : ∑ i : Fin (n + 1), Real.log (hG.eigenvalues i / c) ≤ 0 := by
    calc ∑ i : Fin (n + 1), Real.log (hG.eigenvalues i / c)
        ≤ ∑ i : Fin (n + 1), (hG.eigenvalues i / c - 1) :=
          Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hc_pos)
      _ = (∑ i : Fin (n + 1), hG.eigenvalues i) / c - ((n : ℝ) + 1) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
          simp [Nat.cast_add, Nat.cast_one]
      _ ≤ (((n : ℝ) + 1) * c) / c - ((n : ℝ) + 1) := by gcongr
      _ = 0 := by rw [mul_div_cancel_right₀ _ hc_pos.ne', sub_self]
  have hprod_div : ∏ i : Fin (n + 1), (hG.eigenvalues i / c) = M.det ^ 2 / c ^ (n + 1) := by
    rw [Finset.prod_div_distrib, hdet, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlog_le : Real.log (M.det ^ 2 / c ^ (n + 1)) ≤ 0 := by
    rw [← hprod_div, Real.log_prod fun i _ ↦ (div_pos (heig_pos i) hc_pos).ne']
    exact hlog_sum
  have hdiv_le : M.det ^ 2 / c ^ (n + 1) ≤ 1 :=
    (Real.log_nonpos_iff (div_pos (sq_pos_of_ne_zero hM_ne) (pow_pos hc_pos (n + 1))).le).mp hlog_le
  exact (div_le_one (pow_pos hc_pos (n + 1))).mp hdiv_le

private lemma simplex_volume_sq_eq_scaledBallMatrix_det_sq {n : ℕ} (hn : 1 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    s.volume ^ 2 =
      (scaledBallMatrix x₀ R s).det ^ 2 * (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hRn_ne : R ^ n ≠ 0 := (pow_pos hR n).ne'
  rw [simplex_volume_eq_abs_det_div_factorial, div_pow, sq_abs]
  have hsq : (scaledBallMatrix x₀ R s).det ^ 2 =
      (vertexMatrix s).det ^ 2 * ((R ^ n) ^ 2)⁻¹ * (n : ℝ)⁻¹ := by
    rw [scaledBallMatrix_det x₀ R s, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  rw [hsq]
  field_simp [hfac_ne, hRn_ne, hn_pos.ne']

private lemma ball_bound_sq {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    (R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
        ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2))) ^ 2 =
      (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) * (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2)) ^ 2 = ((n : ℝ) + 1) ^ (n + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      rpow_half_sq_eq_pow (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (n + 1)
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n :=
    rpow_half_sq_eq_pow hn_pos.le n
  rw [div_pow, mul_pow, mul_pow, h1, h2, div_pow, pow_succ]
  field_simp [hfac_ne, hn_pos.ne']
  ring

/-- Maximal volume bound for an $n$-simplex contained in a Euclidean ball $B(x^{(0)}; R)$. -/
theorem simplex_volume_le_ball_bound {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ Metric.closedBall x₀ R) :
    s.volume ≤ R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
      ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) := by
  have hvol_nn : 0 ≤ s.volume := by rw [simplex_volume_eq_abs_det_div_factorial]; positivity
  have hrhs_nn : 0 ≤ R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
      ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) := by positivity
  have hsq : s.volume ^ 2 ≤
      (R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
        ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2))) ^ 2 := by
    rw [simplex_volume_sq_eq_scaledBallMatrix_det_sq hn x₀ hR s, ball_bound_sq hn R]
    have hcoeff_nn : 0 ≤ (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2 := by positivity
    calc (scaledBallMatrix x₀ R s).det ^ 2 * (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2
        = (scaledBallMatrix x₀ R s).det ^ 2 * ((R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2) := by
          ring
      _ ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) *
            ((R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (scaledBallMatrix_det_sq_le hn hR s hs) hcoeff_nn
      _ = (((n : ℝ) + 1) / (n : ℝ)) ^ (n + 1) * (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2 := by
          ring
  nlinarith

/-- A simplex contained in a Euclidean ball $B(x^{(0)}; R)$ attains the maximal volume bound if
and only if it is a regular simplex inscribed in the bounding sphere. -/
theorem simplex_volume_eq_ball_bound_iff {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ Metric.closedBall x₀ R) :
    s.volume = R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
        ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) ↔
      (∀ j, dist (s.points j) x₀ = R) ∧ IsRegularSimplex s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let M := scaledBallMatrix x₀ R s
  let G := M * Mᴴ
  let c : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hc_pos : 0 < c := by positivity
  have hvol_nn : 0 ≤ s.volume := by rw [simplex_volume_eq_abs_det_div_factorial]; positivity
  have hrhs_nn : 0 ≤ R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
      ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) := by positivity
  have heq_det_iff :
      s.volume = R ^ n * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) /
          ((n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2)) ↔
        M.det ^ 2 = c ^ (n + 1) := by
    rw [← sq_eq_sq₀ hvol_nn hrhs_nn, simplex_volume_sq_eq_scaledBallMatrix_det_sq hn x₀ hR s,
      ball_bound_sq hn R]
    have hcoeff_pos : 0 < (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2 := by positivity
    constructor
    · intro h
      have h' : M.det ^ 2 * ((R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2) =
          c ^ (n + 1) * ((R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2) := by
        dsimp only [M, c]
        rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]
        exact h
      exact mul_right_cancel₀ hcoeff_pos.ne' h'
    · intro h
      change M.det ^ 2 * (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2 =
        c ^ (n + 1) * (R ^ n) ^ 2 * (n : ℝ) / (n.factorial : ℝ) ^ 2
      rw [h]
  rw [heq_det_iff]
  constructor
  · intro hdet_eq
    have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
    have hdet : ∏ i : Fin (n + 1), hG.eigenvalues i = c ^ (n + 1) := by
      have h := hG.det_eq_prod_eigenvalues
      rw [scaledBallMatrix_gram_det_sq, hdet_eq] at h
      exact h.symm
    have heig_pos : ∀ i : Fin (n + 1), 0 < hG.eigenvalues i := fun i ↦ by
      have hnn := Matrix.eigenvalues_self_mul_conjTranspose_nonneg M i
      refine lt_of_le_of_ne hnn fun hzi ↦ (pow_pos hc_pos (n + 1)).ne' ?_
      rw [← hdet]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzi.symm
    have hlog_sum : ∑ i : Fin (n + 1), Real.log (hG.eigenvalues i / c) = 0 := by
      rw [← Real.log_prod fun i _ ↦ (div_pos (heig_pos i) hc_pos).ne',
        Finset.prod_div_distrib, hdet, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        div_self (pow_pos hc_pos (n + 1)).ne', Real.log_one]
    have htr_le : ∑ i : Fin (n + 1), hG.eigenvalues i ≤ ((n : ℝ) + 1) * c :=
      scaledBallMatrix_gram_sum_eigenvalues_le hn hR s hs hG
    have hdiff_nn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ hG.eigenvalues i / c - 1 - Real.log (hG.eigenvalues i / c) := fun i _ ↦ by
      linarith [Real.log_le_sub_one_of_pos (div_pos (heig_pos i) hc_pos)]
    have hdiff_sum :
        ∑ i : Fin (n + 1), (hG.eigenvalues i / c - 1 - Real.log (hG.eigenvalues i / c)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg hdiff_nn)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hlog_sum, sub_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      have hdiv : (∑ i : Fin (n + 1), hG.eigenvalues i) / c ≤ ((n : ℝ) + 1) :=
        (div_le_iff₀ hc_pos).mpr htr_le
      linarith
    have heig_eq : ∀ i : Fin (n + 1), hG.eigenvalues i = c := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_sum i (Finset.mem_univ i)
      have hdiv1 : hG.eigenvalues i / c = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos (div_pos (heig_pos i) hc_pos) hne]
      exact (div_eq_one_iff_eq hc_pos.ne').mp hdiv1
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues) =
        c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, heig_eq]
    have hG_eq : G = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      have hspec := hG.spectral_theorem
      rw [hdiag, map_smul, map_one] at hspec
      exact hspec
    have hsphere : ∀ j : Fin (n + 1), dist (s.points j) x₀ = R := fun j ↦ by
      have hjj : G j j = c := by rw [hG_eq]; simp
      rw [show G j j = (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ) j j from rfl,
        scaledBallMatrix_gram_apply, real_inner_self_eq_norm_sq] at hjj
      have hnorm_sq : ‖R⁻¹ • (s.points j - x₀)‖ ^ 2 = 1 := by
        have hsplit : c = 1 + 1 / (n : ℝ) := by dsimp only [c]; field_simp [hn_pos.ne']
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm,
        mul_pow, inv_pow] at hnorm_sq
      have hdist_sq : dist (s.points j) x₀ ^ 2 = R ^ 2 := by
        field_simp [(pow_pos hR 2).ne'] at hnorm_sq
        linarith
      exact (sq_eq_sq₀ dist_nonneg hR.le).mp hdist_sq
    refine ⟨hsphere, ?_⟩
    rw [isRegularSimplex_def]
    refine ⟨R * Real.sqrt (2 * c), by positivity, fun j k hjk ↦ ?_⟩
    have hjk0 : G j k = 0 := by rw [hG_eq]; simp [hjk]
    rw [show G j k = (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ) j k from rfl,
      scaledBallMatrix_gram_apply] at hjk0
    have hinner : ⟪R⁻¹ • (s.points j - x₀), R⁻¹ • (s.points k - x₀)⟫ = -1 / (n : ℝ) := by
      rw [neg_div]; linarith
    have hunorm : ∀ m, ‖R⁻¹ • (s.points m - x₀)‖ = 1 := fun m ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm, hsphere m,
        inv_mul_cancel₀ hR.ne']
    have hsub_sq : ‖R⁻¹ • (s.points j - x₀) - R⁻¹ • (s.points k - x₀)‖ ^ 2 = 2 * c := by
      rw [norm_sub_sq_real, hunorm j, hunorm k, hinner]
      dsimp only [c]; field_simp [hn_pos.ne']; ring
    have hdist_sq : dist (s.points j) (s.points k) ^ 2 = (R * Real.sqrt (2 * c)) ^ 2 := by
      have hrew : R⁻¹ • (s.points j - x₀) - R⁻¹ • (s.points k - x₀) =
          R⁻¹ • (s.points j - s.points k) := by
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← dist_eq_norm,
        mul_pow, inv_pow] at hsub_sq
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [(pow_pos hR 2).ne'] at hsub_sq ⊢
      linarith
    have hrhs_nn' : 0 ≤ R * Real.sqrt (2 * c) := by positivity
    exact (sq_eq_sq₀ dist_nonneg hrhs_nn').mp hdist_sq
  · rintro ⟨hsphere, hreg⟩
    rw [isRegularSimplex_def] at hreg
    rcases hreg with ⟨d, _, hdist⟩
    have hG_eq : G = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      ext j k
      rw [show G j k = (scaledBallMatrix x₀ R s * (scaledBallMatrix x₀ R s)ᴴ) j k from rfl,
        scaledBallMatrix_gram_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
          ← dist_eq_norm, hsphere j, inv_mul_cancel₀ hR.ne']
        simp only [one_pow, ite_true, mul_one, c]
        field_simp [hn_pos.ne']
      · rw [inner_smul_left, inner_smul_right, regularSimplex_inscribed_inner s hsphere hdist hjk]
        simp only [conj_trivial, hjk, ite_false, mul_zero]
        field_simp [(pow_pos hR 2).ne', hn_pos.ne']
        ring
    have hdet : G.det = c ^ (n + 1) := by
      rw [hG_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    rwa [scaledBallMatrix_gram_det_sq] at hdet

/-! ### Exact Lagrange Polynomial Formula on a Ball -/

/-- Exact formula for the basic Lagrange polynomials of a regular $n$-simplex inscribed in a
Euclidean sphere of center $x^{(0)}$ and radius $R$. -/
theorem lagrangePoly_regularSimplex_ball {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R) (hreg : IsRegularSimplex s)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly s j x =
      1 / ((n : ℝ) + 1) + (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * ⟪s.points j - x₀, x - x₀⟫ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hR2_pos : 0 < R ^ 2 := pow_pos hR 2
  rw [isRegularSimplex_def] at hreg
  rcases hreg with ⟨d, _, hdist⟩
  let a : ℝ := (n : ℝ) / (((n : ℝ) + 1) * R ^ 2)
  let L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    { toFun := fun y ↦ 1 / ((n : ℝ) + 1) + a * ⟪s.points j - x₀, y - x₀⟫
      linear :=
        { toFun := fun v ↦ a * ⟪s.points j - x₀, v⟫
          map_add' := fun u v ↦ by rw [inner_add_right, mul_add]
          map_smul' := fun r v ↦ by
            rw [real_inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
        rw [show v + p - x₀ = (p - x₀) + v by abel, inner_add_right]; ring }
  have hvert : ∀ k : Fin (n + 1), L (s.points k) = if k = j then 1 else 0 := fun k ↦ by
    change 1 / ((n : ℝ) + 1) + a * ⟪s.points j - x₀, s.points k - x₀⟫ = if k = j then 1 else 0
    by_cases hkj : k = j
    · subst hkj
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hsphere k]
      simp only [ite_true, a]; field_simp [hn1_pos.ne', hR2_pos.ne']; ring
    · rw [regularSimplex_inscribed_inner s hsphere hdist (Ne.symm hkj)]
      simp only [hkj, ite_false, a]; field_simp [hn_pos.ne', hn1_pos.ne', hR2_pos.ne']; ring
  have hL := affineMap_eq_sum_lagrangePoly s L x
  simp only [hvert, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hL
  exact hL.symm

/-! ### Analysis of $\psi(t)$ via Lagrange's Identity -/

private lemma ballPsi_eq_u_form (n : ℕ) (t : ℝ) :
    ballPsi n t =
      Real.sqrt (n : ℝ) * Real.sqrt (1 - (1 - 2 * t / ((n : ℝ) + 1)) ^ 2) +
        |1 - 2 * t / ((n : ℝ) + 1)| := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ballPsi_def]
  congr 1
  have hprod : t * (((n : ℝ) + 1) - t) =
      (((n : ℝ) + 1) / 2) ^ 2 * (1 - (1 - 2 * t / ((n : ℝ) + 1)) ^ 2) := by
    field_simp [hn1_pos.ne']; ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp [hn1_pos.ne']

private lemma ballPsi_symm {n : ℕ} (t : ℝ) :
    ballPsi n ((n : ℝ) + 1 - t) = ballPsi n t := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ballPsi_def, ballPsi_def]
  have h1 : (((n : ℝ) + 1) - t) * (((n : ℝ) + 1) - (((n : ℝ) + 1) - t)) =
      t * (((n : ℝ) + 1) - t) := by ring
  have h2 : 1 - 2 * (((n : ℝ) + 1) - t) / ((n : ℝ) + 1) = -(1 - 2 * t / ((n : ℝ) + 1)) := by
    field_simp [hn1_pos.ne']; ring
  rw [h1, h2, abs_neg]

private lemma ballPsi_mid (n : ℕ) :
    ballPsi n (((n : ℝ) + 1) / 2) = Real.sqrt (n : ℝ) := by
  rw [ballPsi_eq_u_form]
  have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hzero : 1 - 2 * (((n : ℝ) + 1) / 2) / ((n : ℝ) + 1) = 0 := by
    field_simp [hn1_ne]; ring
  simp [hzero]

private lemma lagrange_identity_ballPsi (n : ℕ) {u : ℝ} (hu : u ^ 2 ≤ 1) :
    (Real.sqrt (n : ℝ) * Real.sqrt (1 - u ^ 2) + u) ^ 2 +
        (Real.sqrt (1 - u ^ 2) - Real.sqrt (n : ℝ) * u) ^ 2 =
      (n : ℝ) + 1 := by
  have hsq1 : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  ring_nf; rw [hsq1, hsqn]; ring

private lemma psiU_le_sqrt_add_one (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.sqrt (n : ℝ) * Real.sqrt (1 - u ^ 2) + u ≤ Real.sqrt ((n : ℝ) + 1) := by
  have hsq := lagrange_identity_ballPsi n (by nlinarith : u ^ 2 ≤ 1)
  have hle : (Real.sqrt (n : ℝ) * Real.sqrt (1 - u ^ 2) + u) ^ 2 ≤
      Real.sqrt ((n : ℝ) + 1) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt (1 - u ^ 2) - Real.sqrt (n : ℝ) * u)]
  have hlhs_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 - u ^ 2) + u := by positivity
  nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]

private lemma psiU_eq_sqrt_add_one_iff (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.sqrt (n : ℝ) * Real.sqrt (1 - u ^ 2) + u = Real.sqrt ((n : ℝ) + 1) ↔
      u = 1 / Real.sqrt ((n : ℝ) + 1) := by
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq := lagrange_identity_ballPsi n (by nlinarith : u ^ 2 ≤ 1)
  have hlhs_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 - u ^ 2) + u := by positivity
  rw [← sq_eq_sq₀ hlhs_nn (Real.sqrt_nonneg _), Real.sq_sqrt hn1_pos.le]
  constructor
  · intro heq
    have hdiff : Real.sqrt (1 - u ^ 2) = Real.sqrt (n : ℝ) * u := by
      have hzero : (Real.sqrt (1 - u ^ 2) - Real.sqrt (n : ℝ) * u) ^ 2 = 0 := by linarith
      nlinarith [sq_eq_zero_iff.mp hzero]
    have hu_sq : u ^ 2 = (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      have hsq' : Real.sqrt (1 - u ^ 2) ^ 2 = (Real.sqrt (n : ℝ) * u) ^ 2 := by rw [hdiff]
      rw [Real.sq_sqrt h1u, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq'
      rw [div_pow, one_pow, Real.sq_sqrt hn1_pos.le]
      field_simp [hn1_pos.ne']; linarith
    have hu_star_nn : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
    nlinarith [sq_eq_sq₀ hu0 hu_star_nn]
  · intro hu_eq
    have hdiff : Real.sqrt (1 - u ^ 2) = Real.sqrt (n : ℝ) * u := by
      rw [hu_eq, div_pow, one_pow, Real.sq_sqrt hn1_pos.le]
      have h1sub : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [hn1_pos.ne']; ring
      rw [h1sub, Real.sqrt_div (Nat.cast_nonneg n)]; ring
    nlinarith

private lemma psiG_strictAnti (n : ℕ) {u₁ u₂ : ℝ} (hu₁0 : 0 ≤ u₁) (h12 : u₁ < u₂) (hu₂1 : u₂ ≤ 1) :
    Real.sqrt (1 - u₂ ^ 2) - Real.sqrt (n : ℝ) * u₂ <
      Real.sqrt (1 - u₁ ^ 2) - Real.sqrt (n : ℝ) * u₁ := by
  have hsqrt_lt : Real.sqrt (1 - u₂ ^ 2) < Real.sqrt (1 - u₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hlin_le : Real.sqrt (n : ℝ) * u₁ ≤ Real.sqrt (n : ℝ) * u₂ :=
    mul_le_mul_of_nonneg_left h12.le (Real.sqrt_nonneg _)
  linarith

private lemma psiU_strictMono_left (n : ℕ) {u₁ u₂ : ℝ}
    (hu₁0 : 0 ≤ u₁) (h12 : u₁ < u₂) (hu₂ : u₂ ≤ 1 / Real.sqrt ((n : ℝ) + 1)) :
    Real.sqrt (n : ℝ) * Real.sqrt (1 - u₁ ^ 2) + u₁ <
      Real.sqrt (n : ℝ) * Real.sqrt (1 - u₂ ^ 2) + u₂ := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu₂_le1 : u₂ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc u₂ ≤ 1 / Real.sqrt ((n : ℝ) + 1) := hu₂
      _ ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one h1
      _ = 1 := by norm_num
  have hu₂0 : 0 ≤ u₂ := le_trans hu₁0 h12.le
  have hg_ge : 0 ≤ Real.sqrt (1 - u₂ ^ 2) - Real.sqrt (n : ℝ) * u₂ := by
    have hsq : (Real.sqrt (n : ℝ) * u₂) ^ 2 ≤ 1 - u₂ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hu2_sq : u₂ ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
        calc u₂ ^ 2 ≤ (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 := sq_le_sq' (by linarith) hu₂
          _ = 1 / ((n : ℝ) + 1) := by rw [div_pow, one_pow, Real.sq_sqrt hn1_pos.le]
      have hmul : ((n : ℝ) + 1) * u₂ ^ 2 ≤ 1 := by
        calc ((n : ℝ) + 1) * u₂ ^ 2 ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hu2_sq hn1_pos.le
          _ = 1 := by field_simp [hn1_pos.ne']
      linarith
    have hle : Real.sqrt (n : ℝ) * u₂ ≤ Real.sqrt (1 - u₂ ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (n : ℝ) * u₂)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hg_lt := psiG_strictAnti n hu₁0 h12 hu₂_le1
  have hid₁ := lagrange_identity_ballPsi n (by nlinarith : u₁ ^ 2 ≤ 1)
  have hid₂ := lagrange_identity_ballPsi n (by nlinarith : u₂ ^ 2 ≤ 1)
  have hf1_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 - u₁ ^ 2) + u₁ := by positivity
  have hf2_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 - u₂ ^ 2) + u₂ := by positivity
  nlinarith

private lemma psiU_strictAnti_right (n : ℕ) {u₁ u₂ : ℝ}
    (hu₁ : 1 / Real.sqrt ((n : ℝ) + 1) ≤ u₁) (h12 : u₁ < u₂) (hu₂1 : u₂ ≤ 1) :
    Real.sqrt (n : ℝ) * Real.sqrt (1 - u₂ ^ 2) + u₂ <
      Real.sqrt (n : ℝ) * Real.sqrt (1 - u₁ ^ 2) + u₁ := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu_star_nn : (0 : ℝ) ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
  have hu₁0 : 0 ≤ u₁ := le_trans hu_star_nn hu₁
  have hg_le : Real.sqrt (1 - u₁ ^ 2) - Real.sqrt (n : ℝ) * u₁ ≤ 0 := by
    have hsq : 1 - u₁ ^ 2 ≤ (Real.sqrt (n : ℝ) * u₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hu1_sq : 1 / ((n : ℝ) + 1) ≤ u₁ ^ 2 := by
        calc 1 / ((n : ℝ) + 1) = (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
              rw [div_pow, one_pow, Real.sq_sqrt hn1_pos.le]
          _ ≤ u₁ ^ 2 := sq_le_sq' (by linarith) hu₁
      have hmul : 1 ≤ ((n : ℝ) + 1) * u₁ ^ 2 := by
        calc (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp [hn1_pos.ne']
          _ ≤ ((n : ℝ) + 1) * u₁ ^ 2 := mul_le_mul_of_nonneg_left hu1_sq hn1_pos.le
      linarith
    have hle : Real.sqrt (1 - u₁ ^ 2) ≤ Real.sqrt (n : ℝ) * u₁ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (n : ℝ) * u₁)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hg_lt := psiG_strictAnti n hu₁0 h12 hu₂1
  have hid₁ := lagrange_identity_ballPsi n (by nlinarith : u₁ ^ 2 ≤ 1)
  have hid₂ := lagrange_identity_ballPsi n (by nlinarith : u₂ ^ 2 ≤ 1)
  have hu₂0 : 0 ≤ u₂ := le_trans hu₁0 h12.le
  have hf1_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 - u₁ ^ 2) + u₁ := by positivity
  have hf2_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt (1 - u₂ ^ 2) + u₂ := by positivity
  nlinarith

private lemma ballPsi_le_sqrt_add_one {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ (n : ℝ) + 1) :
    ballPsi n t ≤ Real.sqrt ((n : ℝ) + 1) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [ballPsi_eq_u_form]
  have hu_le1 : |1 - 2 * t / ((n : ℝ) + 1)| ≤ 1 := by
    rw [abs_le]
    have hdiv0 : 0 ≤ 2 * t / ((n : ℝ) + 1) := by positivity
    have hdiv2 : 2 * t / ((n : ℝ) + 1) ≤ 2 := (div_le_iff₀ hn1_pos).mpr (by linarith)
    constructor <;> linarith
  rw [← sq_abs (1 - 2 * t / ((n : ℝ) + 1))]
  exact psiU_le_sqrt_add_one n (abs_nonneg _) hu_le1

private lemma ballPsi_eq_sqrt_add_one_iff_left {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht_half : t ≤ ((n : ℝ) + 1) / 2) :
    ballPsi n t = Real.sqrt ((n : ℝ) + 1) ↔
      t = ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu0 : 0 ≤ 1 - 2 * t / ((n : ℝ) + 1) := by
    have : 2 * t / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    linarith
  have hu1 : 1 - 2 * t / ((n : ℝ) + 1) ≤ 1 := by
    have : 0 ≤ 2 * t / ((n : ℝ) + 1) := by positivity
    linarith
  rw [ballPsi_eq_u_form, abs_of_nonneg hu0, psiU_eq_sqrt_add_one_iff n hu0 hu1]
  have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
  have hs_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
  constructor
  · intro h
    have h' : 2 * t / ((n : ℝ) + 1) = 1 - 1 / Real.sqrt ((n : ℝ) + 1) := by linarith
    have hmul : 2 * t = ((n : ℝ) + 1) * (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := by
      have h'' := (div_eq_iff hn1_pos.ne').mp h'
      linarith
    have hdiv : ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
      rw [div_eq_iff hs_ne, ← sq, hsq]
    linarith [show ((n : ℝ) + 1) * (1 - 1 / Real.sqrt ((n : ℝ) + 1)) =
      ((n : ℝ) + 1) - Real.sqrt ((n : ℝ) + 1) by rw [mul_sub, mul_one, mul_one_div, hdiv]]
  · intro ht
    rw [ht]; field_simp [hn1_pos.ne', hs_ne]; nlinarith [hsq]

private lemma ballPsi_strictMono_left {n : ℕ} {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (ht₂ : t₂ ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2) :
    ballPsi n t₁ < ballPsi n t₂ := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have ht₂_half : t₂ ≤ ((n : ℝ) + 1) / 2 := by linarith
  rw [ballPsi_eq_u_form, ballPsi_eq_u_form]
  let u₁ := 1 - 2 * t₁ / ((n : ℝ) + 1)
  let u₂ := 1 - 2 * t₂ / ((n : ℝ) + 1)
  have hu₁0 : 0 ≤ u₁ := by
    have : 2 * t₁ / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    dsimp only [u₁]; linarith
  have hu₂0 : 0 ≤ u₂ := by
    have : 2 * t₂ / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    dsimp only [u₂]; linarith
  have hu₁1 : u₁ ≤ 1 := by
    have : 0 ≤ 2 * t₁ / ((n : ℝ) + 1) := by positivity
    dsimp only [u₁]; linarith
  have hu₂_ge : 1 / Real.sqrt ((n : ℝ) + 1) ≤ u₂ := by
    have hdiv : ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
      rw [div_eq_iff hs_pos.ne', ← sq, Real.sq_sqrt hn1_pos.le]
    have h2t_div : 2 * t₂ / ((n : ℝ) + 1) ≤ 1 - 1 / Real.sqrt ((n : ℝ) + 1) := by
      rw [div_le_iff₀ hn1_pos, sub_mul, one_mul, one_div_mul_eq_div, hdiv]; linarith
    dsimp only [u₂]; linarith
  have hu_lt : u₂ < u₁ := by
    have := div_lt_div_of_pos_right (show 2 * t₁ < 2 * t₂ by linarith) hn1_pos
    dsimp only [u₁, u₂]; linarith
  rw [abs_of_nonneg hu₁0, abs_of_nonneg hu₂0]
  exact psiU_strictAnti_right n hu₂_ge hu_lt hu₁1

private lemma ballPsi_strictAnti_right {n : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 ≤ t₁)
    (h12 : t₁ < t₂) (ht₂ : t₂ ≤ ((n : ℝ) + 1) / 2) :
    ballPsi n t₂ < ballPsi n t₁ := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  rw [ballPsi_eq_u_form, ballPsi_eq_u_form]
  let u₁ := 1 - 2 * t₁ / ((n : ℝ) + 1)
  let u₂ := 1 - 2 * t₂ / ((n : ℝ) + 1)
  have hu₂0 : 0 ≤ u₂ := by
    have : 2 * t₂ / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    dsimp only [u₂]; linarith
  have hu₁0 : 0 ≤ u₁ := by
    have : 2 * t₁ / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    dsimp only [u₁]; linarith
  have hu₁_le : u₁ ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    have hdiv : ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
      rw [div_eq_iff hs_pos.ne', ← sq, Real.sq_sqrt hn1_pos.le]
    have h2t_div : 1 - 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * t₁ / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hn1_pos, sub_mul, one_mul, one_div_mul_eq_div, hdiv]; linarith
    dsimp only [u₁]; linarith
  have hu_lt : u₂ < u₁ := by
    have := div_lt_div_of_pos_right (show 2 * t₁ < 2 * t₂ by linarith) hn1_pos
    dsimp only [u₁, u₂]; linarith
  rw [abs_of_nonneg hu₁0, abs_of_nonneg hu₂0]
  exact psiU_strictMono_left n hu₂0 hu_lt hu₁_le

private lemma ballOptimalIndex_one : ballOptimalIndex 1 = 0 := by
  rw [ballOptimalIndex_def]
  refine Nat.floor_eq_zero.mpr ?_
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h2]
  linarith

private lemma ballOptimalIndex_bounds {n : ℕ} (hn : 1 ≤ n) :
    (ballOptimalIndex n : ℝ) ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 ∧
      ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 < (ballOptimalIndex n : ℝ) + 1 ∧
      (ballOptimalIndex n : ℝ) + 1 ≤ ((n : ℝ) + 1) / 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let tStar : ℝ := ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2
  have htStar_nn : 0 ≤ tStar := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      nlinarith [Real.sq_sqrt hn1_pos.le, Real.sqrt_nonneg ((n : ℝ) + 1)]
    dsimp only [tStar]; linarith
  have hfl1 : (ballOptimalIndex n : ℝ) ≤ tStar := by
    rw [ballOptimalIndex_def]; exact Nat.floor_le htStar_nn
  have hfl2 : tStar < (ballOptimalIndex n : ℝ) + 1 := by
    rw [ballOptimalIndex_def]; exact Nat.lt_floor_add_one tStar
  have hfl3 : (ballOptimalIndex n : ℝ) + 1 ≤ ((n : ℝ) + 1) / 2 := by
    by_cases h3 : 3 ≤ n
    · have h4 : (4 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
        linarith
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
        calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      dsimp only [tStar] at hfl1; linarith
    · have hn12 : n = 1 ∨ n = 2 := by omega
      rcases hn12 with rfl | rfl
      · rw [ballOptimalIndex_one]; norm_num
      · have hlt1 : tStar < 1 := by
          have hgt1 : (1 : ℝ) < Real.sqrt 3 := by
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ < Real.sqrt 3 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          have h3' : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
          dsimp only [tStar]; rw [h3']; linarith
        have ha0 : ballOptimalIndex 2 = 0 := by
          rw [ballOptimalIndex_def]; exact Nat.floor_eq_zero.mpr hlt1
        rw [ha0]; norm_num
  exact ⟨hfl1, hfl2, hfl3⟩

private lemma ballPsi_nat_le_max_optimal {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n + 1) :
    ballPsi n (k : ℝ) ≤
      max (ballPsi n (ballOptimalIndex n)) (ballPsi n ((ballOptimalIndex n : ℝ) + 1)) := by
  have hb := ballOptimalIndex_bounds hn
  have hred : ∀ m : ℕ, (m : ℝ) ≤ ((n : ℝ) + 1) / 2 →
      ballPsi n (m : ℝ) ≤
        max (ballPsi n (ballOptimalIndex n)) (ballPsi n ((ballOptimalIndex n : ℝ) + 1)) := by
    intro m hm
    by_cases hma : m ≤ ballOptimalIndex n
    · rcases eq_or_lt_of_le hma with rfl | hlt
      · exact le_max_left _ _
      · exact le_trans (ballPsi_strictMono_left (Nat.cast_nonneg m)
          (by exact_mod_cast hlt) hb.1).le (le_max_left _ _)
    · have ha1 : ballOptimalIndex n + 1 ≤ m := by omega
      rcases eq_or_lt_of_le ha1 with rfl | hlt
      · simp [Nat.cast_add, Nat.cast_one]
      · exact le_trans (ballPsi_strictAnti_right hb.2.1.le (by exact_mod_cast hlt) hm).le
          (le_max_right _ _)
  by_cases hhalf : (k : ℝ) ≤ ((n : ℝ) + 1) / 2
  · exact hred k hhalf
  · have hsym : ballPsi n (k : ℝ) = ballPsi n (((n + 1 - k : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one, ballPsi_symm]
    rw [hsym]
    refine hred (n + 1 - k) ?_
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; linarith

/-! ### Exact Ball Projector Norm (Nevskii & Ukhalov 2019) -/

private lemma regularSimplex_sum_centered_eq_zero {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R d : ℝ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R)
    (hdist : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = d) :
    ∑ j : Fin (n + 1), (s.points j - x₀) = 0 := by
  have hcent := regularSimplex_inscribed_centroid_eq s hsphere hdist
  rw [Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)] at hcent
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one] at hcent
  rw [← Finset.smul_sum] at hcent
  have hsum : ∑ j : Fin (n + 1), s.points j = ((n : ℝ) + 1) • x₀ := by
    have h := congr_arg (fun v ↦ ((n : ℝ) + 1) • v) hcent
    simpa [smul_smul, mul_inv_cancel₀ (show ((n : ℝ) + 1) ≠ 0 by positivity)] using h
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp [Nat.cast_add, Nat.cast_one]

private lemma signed_sum_centered_norm_sq {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R d : ℝ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R)
    (hdist : ∀ j k, j ≠ k → dist (s.points j) (s.points k) = d)
    (S : Finset (Fin (n + 1))) :
    ‖∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀)‖ ^ 2 =
      (4 * R ^ 2 / (n : ℝ)) * (S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let u : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦ s.points j - x₀
  have hsum0 : ∑ j : Fin (n + 1), u j = 0 :=
    regularSimplex_sum_centered_eq_zero s hsphere hdist
  have hcompl : ∑ j ∈ Sᶜ, u j = -∑ j ∈ S, u j := by
    have h := Finset.sum_add_sum_compl S u
    rw [hsum0] at h
    exact eq_neg_of_add_eq_zero_right h
  have hw_eq : ∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • u j =
      (-2 : ℝ) • ∑ j ∈ S, u j := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ j ∈ S, (if j ∈ S then (-1 : ℝ) else 1) • u j = -∑ j ∈ S, u j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    have h2 : ∑ j ∈ Sᶜ, (if j ∈ S then (-1 : ℝ) else 1) • u j = ∑ j ∈ Sᶜ, u j := by
      refine Finset.sum_congr rfl fun j hj ↦ by
        simp [Finset.mem_compl.mp hj]
    rw [h1, h2, hcompl, ← neg_add, ← two_smul ℝ, neg_smul]
  rw [hw_eq, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num, mul_pow]
  have hS_norm_sq : ‖∑ j ∈ S, u j‖ ^ 2 =
      (R ^ 2 / (n : ℝ)) * (S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ)) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hterm : ∀ j ∈ S, ⟪u j, ∑ k ∈ S, u k⟫ =
        R ^ 2 + ((S.card : ℝ) - 1) * (-(R ^ 2) / (n : ℝ)) := fun j hj ↦ by
      rw [inner_sum, ← Finset.add_sum_erase _ _ hj, real_inner_self_eq_norm_sq,
        show ‖u j‖ = R by simpa [u, dist_eq_norm] using hsphere j]
      have herase : ∑ k ∈ S.erase j, ⟪u j, u k⟫ =
          ((S.card : ℝ) - 1) * (-(R ^ 2) / (n : ℝ)) := by
        rw [Finset.sum_congr rfl fun k hk ↦
            regularSimplex_inscribed_inner s hsphere hdist (Finset.ne_of_mem_erase hk).symm,
          Finset.sum_const, Finset.card_erase_of_mem hj, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
      rw [herase]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  rw [hS_norm_sq]; ring

private lemma signed_sum_lagrangePoly_ball {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R) (hreg : IsRegularSimplex s)
    (S : Finset (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) * lagrangePoly s j x =
      (1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)) +
        (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) *
          ⟪∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀), x - x₀⟫ := by
  classical
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp_rw [lagrangePoly_regularSimplex_ball hn hR s hsphere hreg, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul]
    have hsum_eps : ∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) =
        ((n : ℝ) + 1) - 2 * (S.card : ℝ) := by
      rw [← Finset.sum_add_sum_compl S]
      have h1 : ∑ j ∈ S, (if j ∈ S then (-1 : ℝ) else 1) = -(S.card : ℝ) := by
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : ∑ j ∈ Sᶜ, (if j ∈ S then (-1 : ℝ) else 1) = ((Sᶜ).card : ℝ) := by
        rw [Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_compl.mp hj)),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcc : ((Sᶜ).card : ℝ) + (S.card : ℝ) = (n : ℝ) + 1 := by
        have h := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at h
        have h' : ((S.card + (Sᶜ).card : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h'
        linarith
      rw [h1, h2]; linarith
    rw [hsum_eps]; field_simp [hn1_pos.ne']
  · rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]; ring

/-- Nevskii–Ukhalov formula for the norm of the interpolation projector of a regular $n$-simplex
inscribed in a Euclidean ball $B(x^{(0)}; R)$:
$\|P\|_B = \max\{\psi(a), \psi(a + 1)\}$. -/
theorem norm_interpProjector_ball_eq_max_psi {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := Metric.closedBall x₀ R) s
      (fun j ↦ by simp [Metric.mem_closedBall, hsphere j])‖ =
        max (ballPsi n (ballOptimalIndex n)) (ballPsi n (ballOptimalIndex n + 1)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hreg' := hreg
  rw [isRegularSimplex_def] at hreg'
  rcases hreg' with ⟨d, _, hdist⟩
  have hs_ball : ∀ j, s.points j ∈ Metric.closedBall x₀ R := fun j ↦ by
    simp [Metric.mem_closedBall, hsphere j]
  have : Nonempty (Metric.closedBall x₀ R) := ⟨⟨s.points 0, hs_ball 0⟩⟩
  let P := interpProjector (K := Metric.closedBall x₀ R) s hs_ball
  change ‖P‖ = max (ballPsi n (ballOptimalIndex n)) (ballPsi n (ballOptimalIndex n + 1))
  have hnorm_w : ∀ S : Finset (Fin (n + 1)),
      ‖∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀)‖ =
        (2 * R / Real.sqrt (n : ℝ)) *
          Real.sqrt ((S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ))) := fun S ↦ by
    have hcard_le : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
      have : S.card ≤ n + 1 := by simpa using Finset.card_le_univ S
      exact_mod_cast this
    have hsq := signed_sum_centered_norm_sq hn s hsphere hdist S
    have hprod_nn : 0 ≤ (S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hcard_le)
    have hrhs_nn : 0 ≤ (2 * R / Real.sqrt (n : ℝ)) *
        Real.sqrt ((S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ))) := by positivity
    have hsq_eq :
        ‖∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀)‖ ^ 2 =
          ((2 * R / Real.sqrt (n : ℝ)) *
            Real.sqrt ((S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ)))) ^ 2 := by
      rw [hsq, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hprod_nn]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_eq
  have hcoeff_mul : ∀ S : Finset (Fin (n + 1)),
      (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) *
          (‖∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀)‖ * R) =
        (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) *
          Real.sqrt ((S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ))) := fun S ↦ by
    rw [hnorm_w S]
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hn1_pos.ne', hR.ne', hsn_ne]
    rw [Real.sq_sqrt hn_pos.le]
  apply le_antisymm
  · rw [show P = interpProjector (K := Metric.closedBall x₀ R) s hs_ball from rfl,
      norm_interpProjector_eq_iSup]
    refine ciSup_le fun x ↦ ?_
    let S : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun j : Fin (n + 1) ↦ lagrangePoly s j x.1 < 0
    have hsum_abs : ∑ j : Fin (n + 1), |lagrangePoly s j x.1| =
        ∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) * lagrangePoly s j x.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : lagrangePoly s j x.1 < 0
      · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        simp [hmem, abs_of_neg hj]
      · have hnot : j ∉ S := by simp [S, hj]
        simp [hnot, abs_of_nonneg (not_lt.mp hj)]
    rw [hsum_abs, signed_sum_lagrangePoly_ball hn hR s hsphere hreg S x.1]
    let w := ∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀)
    have hinner_le : ⟪w, x.1 - x₀⟫ ≤ ‖w‖ * R := by
      have hxR : ‖x.1 - x₀‖ ≤ R := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp x.2
      calc ⟪w, x.1 - x₀⟫ ≤ |⟪w, x.1 - x₀⟫| := le_abs_self _
        _ ≤ ‖w‖ * ‖x.1 - x₀‖ := abs_real_inner_le_norm w (x.1 - x₀)
        _ ≤ ‖w‖ * R := mul_le_mul_of_nonneg_left hxR (norm_nonneg w)
    have hpsi : (1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)) +
        (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * ⟪w, x.1 - x₀⟫ ≤ ballPsi n (S.card : ℝ) := by
      rw [ballPsi_def]
      calc (1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)) +
              (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * ⟪w, x.1 - x₀⟫
          ≤ |1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)| +
              (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) := by
            gcongr; exact le_abs_self _
        _ = (2 * Real.sqrt (n : ℝ) / ((n : ℝ) + 1)) *
              Real.sqrt ((S.card : ℝ) * (((n : ℝ) + 1) - (S.card : ℝ))) +
              |1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)| := by rw [hcoeff_mul S, add_comm]
    exact le_trans hpsi (ballPsi_nat_le_max_optimal hn (by simpa using Finset.card_le_univ S))
  · have hge_nat : ∀ k : ℕ, k ≤ n + 1 → ballPsi n (k : ℝ) ≤ ‖P‖ := fun k hk ↦ by
      let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ j.val < k
      have hScard : S.card = k := by
        have himg : S = (Finset.range k).attach.image
            (fun i ↦ (⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hk⟩ : Fin (n + 1))) := by
          ext j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj ↦ ⟨j.val, hj, rfl⟩, fun ⟨m, hm, hmj⟩ ↦ by
            have hval : j.val = m := congr_arg Fin.val hmj.symm
            omega⟩
        rw [himg, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (congr_arg Fin.val hab)
      let w := ∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) • (s.points j - x₀)
      let c₁ : ℝ := 1 - 2 * (k : ℝ) / ((n : ℝ) + 1)
      have hbound_x : ∀ x ∈ Metric.closedBall x₀ R,
          |c₁ + (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * ⟪w, x - x₀⟫| ≤ ‖P‖ := fun x hx ↦ by
        have hsign : |∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) * lagrangePoly s j x| ≤
            ∑ j : Fin (n + 1), |lagrangePoly s j x| := by
          calc |∑ j : Fin (n + 1), (if j ∈ S then (-1 : ℝ) else 1) * lagrangePoly s j x|
              ≤ ∑ j : Fin (n + 1), |(if j ∈ S then (-1 : ℝ) else 1) * lagrangePoly s j x| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (n + 1), |lagrangePoly s j x| := Finset.sum_congr rfl fun j _ ↦ by
                rw [abs_mul]; by_cases hj : j ∈ S <;> simp [hj]
        have hval := signed_sum_lagrangePoly_ball hn hR s hsphere hreg S x
        rw [hScard] at hval
        rw [← hval]
        exact le_trans hsign (sum_abs_lagrangePoly_le_norm s hs_ball hx)
      by_cases hw0 : w = 0
      · have hw_norm0 : ‖w‖ = 0 := by rw [hw0, norm_zero]
        have hpsi_eq : ballPsi n (k : ℝ) = |c₁| := by
          rw [ballPsi_def, ← hScard, ← hcoeff_mul S]
          change (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) +
            |1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)| = |c₁|
          rw [hw_norm0, hScard]; simp [c₁]
        rw [hpsi_eq]
        simpa [hw0] using hbound_x x₀ (by simp [Metric.mem_closedBall, hR.le])
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        by_cases hc₁ : 0 ≤ c₁
        · let x := x₀ + (R / ‖w‖) • w
          have hx : x ∈ Metric.closedBall x₀ R := by
            rw [Metric.mem_closedBall, dist_eq_norm, show x - x₀ = (R / ‖w‖) • w by simp [x],
              norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hw_pos),
              div_mul_cancel₀ R hw_pos.ne']
          have hinner : ⟪w, x - x₀⟫ = ‖w‖ * R := by
            rw [show x - x₀ = (R / ‖w‖) • w by simp [x], real_inner_smul_right,
              real_inner_self_eq_norm_sq, sq]
            field_simp [hw_pos.ne']
          have hpsi_eq : ballPsi n (k : ℝ) =
              |c₁ + (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * ⟪w, x - x₀⟫| := by
            rw [hinner, ballPsi_def, ← hScard, ← hcoeff_mul S]
            change (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) +
              |1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)| = _
            rw [hScard]
            change (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) + |c₁| = _
            have hterm_nn : 0 ≤ (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) := by positivity
            rw [abs_of_nonneg (add_nonneg hc₁ hterm_nn), abs_of_nonneg hc₁, add_comm]
          rw [hpsi_eq]
          exact hbound_x x hx
        · let x := x₀ - (R / ‖w‖) • w
          have hx : x ∈ Metric.closedBall x₀ R := by
            rw [Metric.mem_closedBall, dist_eq_norm, show x - x₀ = -((R / ‖w‖) • w) by simp [x],
              norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hw_pos),
              div_mul_cancel₀ R hw_pos.ne']
          have hinner : ⟪w, x - x₀⟫ = -(‖w‖ * R) := by
            rw [show x - x₀ = -((R / ‖w‖) • w) by simp [x], inner_neg_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, sq]
            field_simp [hw_pos.ne']
          have hpsi_eq : ballPsi n (k : ℝ) =
              |c₁ + (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * ⟪w, x - x₀⟫| := by
            rw [hinner, ballPsi_def, ← hScard, ← hcoeff_mul S]
            change (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) +
              |1 - 2 * (S.card : ℝ) / ((n : ℝ) + 1)| = _
            rw [hScard]
            change (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) + |c₁| = _
            have hterm_nn : 0 ≤ (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * (‖w‖ * R) := by positivity
            have hneg_le : c₁ + (n : ℝ) / (((n : ℝ) + 1) * R ^ 2) * -(‖w‖ * R) ≤ 0 := by linarith
            rw [abs_of_nonpos hneg_le, abs_of_neg (not_le.mp hc₁)]; ring
          rw [hpsi_eq]
          exact hbound_x x hx
    have hb := ballOptimalIndex_bounds hn
    have ha1_le : ballOptimalIndex n + 1 ≤ n + 1 := by
      have hreal : ((ballOptimalIndex n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]; linarith [hb.2.2]
      exact_mod_cast hreal
    refine max_le (hge_nat (ballOptimalIndex n) (le_trans (Nat.le_succ _) ha1_le)) ?_
    simpa [Nat.cast_add, Nat.cast_one] using hge_nat (ballOptimalIndex n + 1) ha1_le

/-! ### Equation (14) and Equality Characterizations -/

/-- Bounds for the interpolation projector norm of a regular $n$-simplex inscribed in a Euclidean
ball: $\sqrt{n} \le \|P\|_B \le \sqrt{n + 1}$. -/
theorem norm_interpProjector_ball_bounds {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R) (hreg : IsRegularSimplex s) :
    Real.sqrt (n : ℝ) ≤
        ‖interpProjector (K := Metric.closedBall x₀ R) s
          (fun j ↦ by simp [Metric.mem_closedBall, hsphere j])‖ ∧
      ‖interpProjector (K := Metric.closedBall x₀ R) s
        (fun j ↦ by simp [Metric.mem_closedBall, hsphere j])‖ ≤
        Real.sqrt ((n : ℝ) + 1) := by
  rw [norm_interpProjector_ball_eq_max_psi hn hR s hsphere hreg]
  have hb := ballOptimalIndex_bounds hn
  constructor
  · have hle : Real.sqrt (n : ℝ) ≤ ballPsi n ((ballOptimalIndex n : ℝ) + 1) := by
      rw [← ballPsi_mid n]
      rcases eq_or_lt_of_le hb.2.2 with heq | hlt
      · rw [heq]
      · exact (ballPsi_strictAnti_right hb.2.1.le hlt le_rfl).le
    exact le_trans hle (le_max_right _ _)
  · exact max_le
      (ballPsi_le_sqrt_add_one (Nat.cast_nonneg _) (by linarith [hb.2.2]))
      (ballPsi_le_sqrt_add_one (by positivity) (by linarith [hb.2.2]))

/-- Equality $\|P\|_B = \sqrt{n}$ holds for a regular $n$-simplex inscribed in a Euclidean ball
if and only if $n = 1$. -/
theorem norm_interpProjector_ball_eq_sqrt_n_iff {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := Metric.closedBall x₀ R) s
        (fun j ↦ by simp [Metric.mem_closedBall, hsphere j])‖ = Real.sqrt (n : ℝ) ↔
      n = 1 := by
  rw [norm_interpProjector_ball_eq_max_psi hn hR s hsphere hreg]
  constructor
  · intro heq
    by_contra hn1
    have hn2 : 2 ≤ n := by omega
    have hb := ballOptimalIndex_bounds hn
    rcases eq_or_lt_of_le hb.2.2 with hhalf | hlt
    · have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ 2 := by linarith [hb.1]
      have hn4 : (n : ℝ) + 1 ≤ 4 := by
        have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 ≤ 2 ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg ((n : ℝ) + 1)]) hsqrt_le
        rw [Real.sq_sqrt (by positivity)] at hsq; linarith
      have h2a : 2 * (ballOptimalIndex n + 1) = n + 1 := by
        have hreal : (2 : ℝ) * ((ballOptimalIndex n : ℝ) + 1) = (n : ℝ) + 1 := by linarith
        exact_mod_cast hreal
      have hn_le3 : n ≤ 3 := by
        have : n + 1 ≤ 4 := by
          exact_mod_cast (show ((n + 1 : ℕ) : ℝ) ≤ (4 : ℝ) by
            simpa [Nat.cast_add, Nat.cast_one] using hn4)
        omega
      have hn3 : n = 3 := by omega
      subst hn3
      have ha1 : ballOptimalIndex 3 = 1 := by omega
      have hpsi31 : ballPsi 3 (ballOptimalIndex 3) = 2 := by
        rw [ha1, ballPsi_def]
        norm_num
        linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hgt : Real.sqrt (3 : ℝ) < ballPsi 3 (ballOptimalIndex 3) := by
        rw [hpsi31]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3 : ℝ)]
      have hle : ballPsi 3 (ballOptimalIndex 3) ≤ Real.sqrt ((3 : ℕ) : ℝ) := by
        rw [← heq]; exact le_max_left _ _
      norm_num at hle
      linarith
    · have hgt : Real.sqrt (n : ℝ) < ballPsi n ((ballOptimalIndex n : ℝ) + 1) := by
        rw [← ballPsi_mid n]
        exact ballPsi_strictAnti_right hb.2.1.le hlt le_rfl
      have hle : ballPsi n ((ballOptimalIndex n : ℝ) + 1) ≤ Real.sqrt (n : ℝ) := by
        rw [← heq]; exact le_max_right _ _
      linarith
  · rintro rfl
    rw [ballOptimalIndex_one]
    simp [ballPsi_def]
    norm_num

/-- Equality $\|P\|_B = \sqrt{n + 1}$ holds for a regular $n$-simplex inscribed in a Euclidean ball
if and only if $n + 1$ is a perfect square. -/
theorem norm_interpProjector_ball_eq_sqrt_add_one_iff {n : ℕ} (hn : 1 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hsphere : ∀ j, dist (s.points j) x₀ = R) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := Metric.closedBall x₀ R) s
        (fun j ↦ by simp [Metric.mem_closedBall, hsphere j])‖ = Real.sqrt ((n : ℝ) + 1) ↔
      ∃ m : ℕ, n + 1 = m ^ 2 := by
  rw [norm_interpProjector_ball_eq_max_psi hn hR s hsphere hreg]
  have hb := ballOptimalIndex_bounds hn
  constructor
  · intro heq
    have hright_lt : ballPsi n ((ballOptimalIndex n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 1) := by
      have hle := ballPsi_le_sqrt_add_one (n := n) (t := (ballOptimalIndex n : ℝ) + 1)
        (by positivity) (by linarith [hb.2.2])
      refine lt_of_le_of_ne hle fun h ↦ ?_
      linarith [(ballPsi_eq_sqrt_add_one_iff_left (by positivity) hb.2.2).mp h, hb.2.1]
    have hleft_eq : ballPsi n (ballOptimalIndex n) = Real.sqrt ((n : ℝ) + 1) := by
      rcases max_choice (ballPsi n (ballOptimalIndex n))
          (ballPsi n ((ballOptimalIndex n : ℝ) + 1)) with h | h <;> linarith
    have ha_eq : (ballOptimalIndex n : ℝ) =
        ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 :=
      (ballPsi_eq_sqrt_add_one_iff_left (Nat.cast_nonneg _) (by linarith [hb.2.2])).mp hleft_eq
    have h2a_le : 2 * ballOptimalIndex n ≤ n + 1 := by
      have hreal : (2 * ballOptimalIndex n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith [hb.2.2]
      exact_mod_cast hreal
    let m : ℕ := n + 1 - 2 * ballOptimalIndex n
    refine ⟨m, ?_⟩
    have hm_real : (m : ℝ) = Real.sqrt ((n : ℝ) + 1) := by
      rw [Nat.cast_sub h2a_le, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have hsq : ((m ^ 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, hm_real, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
    exact_mod_cast hsq.symm
  · rintro ⟨m, hm⟩
    have hm_real : Real.sqrt ((n : ℝ) + 1) = (m : ℝ) := by
      have hcast : (n : ℝ) + 1 = (m : ℝ) ^ 2 := by
        have h : ((n + 1 : ℕ) : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
        simpa [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h
      rw [hcast, Real.sqrt_sq (Nat.cast_nonneg m)]
    have hm_le : m ≤ n + 1 := by rw [hm]; exact Nat.le_self_pow two_ne_zero m
    have heven : Even (n + 1 - m) := by
      rw [hm]
      have hfac : m ^ 2 - m = m * (m - 1) := by
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel, sq]
          rw [Nat.mul_succ, Nat.add_sub_cancel]
      rw [hfac]
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨r * (m - 1), ?_⟩; rw [hr]; ring
      · refine ⟨m * r, ?_⟩; rw [show m - 1 = 2 * r by omega]; ring
    rcases heven with ⟨k, hk⟩
    have hk_eq : (k : ℝ) = ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
      have hcast : ((n + 1 - m : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hm_le, Nat.cast_add, Nat.cast_one, Nat.cast_add, ← hm_real] at hcast
      linarith
    have ha_eq : ballOptimalIndex n = k := by
      rw [ballOptimalIndex_def, ← hk_eq, Nat.floor_natCast]
    have hleft_eq : ballPsi n (ballOptimalIndex n) = Real.sqrt ((n : ℝ) + 1) := by
      rw [ha_eq]
      exact (ballPsi_eq_sqrt_add_one_iff_left (Nat.cast_nonneg k) (by
        rw [hk_eq]; linarith [Real.sqrt_nonneg ((n : ℝ) + 1)])).mpr hk_eq
    apply le_antisymm
    · exact max_le (le_of_eq hleft_eq)
        (ballPsi_le_sqrt_add_one (by positivity) (by linarith [hb.2.2]))
    · rw [← hleft_eq]; exact le_max_left _ _

/-! ### Repaired Second Proof of Theorem 2 via $B(0; \sqrt{n})$ and Erratum Disproof -/

/-- Monotonicity of the interpolation projector norm with respect to domain inclusion. -/
theorem norm_interpProjector_mono {n : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    [CompactSpace K₁] [CompactSpace K₂] (hsub : K₁ ⊆ K₂)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K₁) :
    ‖interpProjector (K := K₁) s hs‖ ≤
      ‖interpProjector (K := K₂) s (fun j ↦ hsub (hs j))‖ := by
  have : Nonempty K₁ := ⟨⟨s.points 0, hs 0⟩⟩
  rw [norm_interpProjector_eq_iSup]
  exact ciSup_le fun x ↦ sum_abs_lagrangePoly_le_norm s (fun j ↦ hsub (hs j)) (hsub x.2)

/-- The symmetric cube $Q_n' = [-1, 1]^n$ is contained in the closed Euclidean ball
$B(0; \sqrt{n})$. -/
theorem symmCube_subset_closedBall_sqrt (n : ℕ) :
    symmCube n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_symmCube_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          have hxi := hx i
          nlinarith
      _ = (n : ℝ) := by simp
  have hsq' : ‖x‖ ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [norm_nonneg x, Real.sqrt_nonneg (n : ℝ)]

/-- Every vertex of $Q_n' = [-1, 1]^n$ lies on the sphere of radius $\sqrt{n}$ centered at $0$. -/
theorem dist_zero_of_mem_symmCubeVertices {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ symmCubeVertices n) :
    dist x 0 = Real.sqrt (n : ℝ) := by
  rw [dist_zero_right]
  rw [mem_symmCubeVertices_iff] at hx
  have hsq : ‖x‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, (x i) ^ 2 = 1 := fun i ↦ by
      rcases hx i with h | h <;> simp [h]
    simp [Real.norm_eq_abs, sq_abs, hterm]
  rw [← hsq, Real.sqrt_sq (norm_nonneg x)]

/-- Repaired second proof of Theorem 2 via the circumscribing ball $B(0; \sqrt{n})$:
for any regular $n$-simplex $S$ with vertices in $\mathrm{ver}(Q_n')$,
$\|P\|_{Q_n'} \le \|P\|_{B(0; \sqrt{n})} \le \sqrt{n + 1}$. -/
theorem theorem2_norm_le_sqrt_via_ball {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hvert : ∀ j, s.points j ∈ symmCubeVertices n) (hreg : IsRegularSimplex s) :
    ‖interpProjector (K := symmCube n) s
      (fun j ↦ symmCubeVertices_subset_symmCube n (Finset.mem_coe.mpr (hvert j)))‖ ≤
        ‖interpProjector
          (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ))) s
          (fun j ↦ symmCube_subset_closedBall_sqrt n
            (symmCubeVertices_subset_symmCube n (Finset.mem_coe.mpr (hvert j))))‖ ∧
      ‖interpProjector
        (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ))) s
        (fun j ↦ symmCube_subset_closedBall_sqrt n
          (symmCubeVertices_subset_symmCube n (Finset.mem_coe.mpr (hvert j))))‖ ≤
        Real.sqrt ((n : ℝ) + 1) := by
  have hsphere : ∀ j, dist (s.points j) 0 = Real.sqrt (n : ℝ) := fun j ↦
    dist_zero_of_mem_symmCubeVertices (hvert j)
  have hR : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨norm_interpProjector_mono (symmCube_subset_closedBall_sqrt n) s _,
    (norm_interpProjector_ball_bounds hn hR s hsphere hreg).2⟩

/-- Erratum disproof: for every $n \ge 2$, the symmetric cube $Q_n' = [-1, 1]^n$ is not
contained in the unit ball $B_n = B(0; 1)$ (its vertices have Euclidean norm $\sqrt{n} > 1$);
instead $Q_n'$ is inscribed in $B(0; \sqrt{n})$. -/
theorem errata_symmCube_not_subset_unitBall {n : ℕ} (hn : 2 ≤ n) :
    ¬ (symmCube n ⊆ unitBall n) ∧
    symmCube n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) ∧
    ∀ x ∈ symmCubeVertices n, dist x 0 = Real.sqrt (n : ℝ) := by
  refine ⟨?_, symmCube_subset_closedBall_sqrt n, fun x hx ↦ dist_zero_of_mem_symmCubeVertices hx⟩
  intro hsub
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hv_vert : v ∈ symmCubeVertices n := by
    rw [mem_symmCubeVertices_iff]; intro i; left; rfl
  have hv_ball : v ∈ unitBall n :=
    hsub (symmCubeVertices_subset_symmCube n (Finset.mem_coe.mpr hv_vert))
  rw [mem_unitBall_iff] at hv_ball
  have hv_norm : ‖v‖ = Real.sqrt (n : ℝ) := by
    simpa [dist_zero_right] using dist_zero_of_mem_symmCubeVertices hv_vert
  rw [hv_norm] at hv_ball
  have hsq : (n : ℝ) ≤ 1 := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (n : ℝ)]) hv_ball
    rwa [Real.sq_sqrt (Nat.cast_nonneg n), one_pow] at this
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

end

end Papers.arxiv_2205_03658
