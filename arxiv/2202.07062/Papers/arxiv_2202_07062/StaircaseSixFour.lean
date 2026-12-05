module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.LinePacking

/-!
# Bukh--Cox Codimension-Two Lower Bound and the `(6, 4)` Staircase Grassmannian Frame

Formalization under standard Lean axioms of the Bukh--Cox codimension-two coherence lower bound
`3 / (2 * m - 3)` for `m ≥ 3` unit vectors in any `(m - 2)`-dimensional real inner product space,
together with the explicit `(6, 4)` staircase frame demonstrating sharpness at `(m, n) = (6, 4)` and
optimality of single-vector removal spanning (`main.tex`,
`arXiv:2202.07062v1`, lines 335–354).

## Main declarations

* Bukh--Cox codimension-two lower bound (`Papers.arxiv_2202_07062`):
  `sum_sum_abs_inner_le_four_thirds_mul`, `three_div_two_mul_sub_three_le_coherence`,
  `three_div_two_mul_sub_three_le_grassmannianAngle`, `one_third_le_grassmannianAngle_six_four`.
* Explicit `(6, 4)` staircase frame (`Papers.arxiv_2202_07062`): `staircaseSixFourFrame`,
  `staircaseSixFourFrame_def`, `staircaseSixFourFrame_apply`,
  `isUnitNorm_staircaseSixFourFrame`, `isFrame_staircaseSixFourFrame`,
  `isUnitNormFrame_staircaseSixFourFrame`, `abs_inner_staircaseSixFourFrame_ne`,
  `isEquiangular_staircaseSixFourFrame`, `coherence_staircaseSixFourFrame`,
  `grassmannianAngle_real_six_four`, `isGrassmannian_staircaseSixFourFrame`,
  `injective_staircaseSixFourFrame`, `not_isTight_staircaseSixFourFrame`,
  `span_drop_first_two_staircaseSixFourFrame_ne_top`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 4,
lines 335–354):
* Explicit `(6, 4)` equiangular Grassmannian frame example (lines 337–345):
  `staircaseSixFourFrame`, `isUnitNormFrame_staircaseSixFourFrame`,
  `abs_inner_staircaseSixFourFrame_ne`, `isEquiangular_staircaseSixFourFrame`,
  `coherence_staircaseSixFourFrame`, `grassmannianAngle_real_six_four`,
  `isGrassmannian_staircaseSixFourFrame`, `injective_staircaseSixFourFrame`,
  `not_isTight_staircaseSixFourFrame`, `span_drop_first_two_staircaseSixFourFrame_ne_top`.
* Bukh--Cox codimension-two lower bound cited on lines 344 and 347–349 (`\cite{BC}` at
  `m = n + 2`): `sum_sum_abs_inner_le_four_thirds_mul`,
  `three_div_two_mul_sub_three_le_coherence`,
  `three_div_two_mul_sub_three_le_grassmannianAngle`, `one_third_le_grassmannianAngle_six_four`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Bukh--Cox Codimension-Two Lower Bound -/

section BukhCox

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma sqrt_le_quadratic_on_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.sqrt s ≤ (2 + 11 * s - 4 * s ^ 2) / 9 := by
  have hnum_nn : 0 ≤ (2 + 11 * s - 4 * s ^ 2) / 9 := by nlinarith
  refine Real.sqrt_le_iff.mpr ⟨hnum_nn, ?_⟩
  have hpoly : (2 + 11 * s - 4 * s ^ 2) ^ 2 - 81 * s =
      (1 - s) * (4 * s - 1) ^ 2 * (4 - s) := by ring
  have hrhs_nn : 0 ≤ (1 - s) * (4 * s - 1) ^ 2 * (4 - s) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg _)) (by linarith)
  linarith

private lemma sum_sum_abs_inner_le_quadratic {m : ℕ} (l : Fin m → ℝ) (hl : ∀ i, 0 ≤ l i)
    (u z : Fin m → EuclideanSpace ℝ (Fin 2)) (hu : ∀ i, ‖u i‖ = 1)
    (hzu : ∀ i j, ⟪z i, z j⟫_ℝ = 2 * ⟪u i, u j⟫_ℝ ^ 2 - 1) (hz_norm : ∀ i, ‖z i‖ = 1) :
    ∑ i : Fin m, ∑ j : Fin m, l i * l j * |⟪u i, u j⟫_ℝ| ≤
      2 / 3 * (∑ i : Fin m, l i) ^ 2 + 7 / 18 * ‖∑ i : Fin m, l i • z i‖ ^ 2 := by
  have hterm : ∀ i j : Fin m,
      l i * l j * |⟪u i, u j⟫_ℝ| ≤
        l i * l j * ((13 + 7 * ⟪z i, z j⟫_ℝ - 2 * ⟪z i, z j⟫_ℝ ^ 2) / 18) := by
    intro i j
    have hcs : |⟪u i, u j⟫_ℝ| ≤ 1 := by
      simpa [hu i, hu j] using abs_real_inner_le_norm (u i) (u j)
    have hs1 : ⟪u i, u j⟫_ℝ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ⟪u i, u j⟫_ℝ, sq_abs ⟪u i, u j⟫_ℝ]
    have hsqrt := sqrt_le_quadratic_on_unit (sq_nonneg ⟪u i, u j⟫_ℝ) hs1
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    have hsub : (2 + 11 * ⟪u i, u j⟫_ℝ ^ 2 - 4 * (⟪u i, u j⟫_ℝ ^ 2) ^ 2) / 9 =
        (13 + 7 * ⟪z i, z j⟫_ℝ - 2 * ⟪z i, z j⟫_ℝ ^ 2) / 18 := by
      rw [hzu i j]
      ring
    rw [hsub] at hsqrt
    exact mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (hl i) (hl j))
  have hsum_le : ∑ i : Fin m, ∑ j : Fin m, l i * l j * |⟪u i, u j⟫_ℝ| ≤
      ∑ i : Fin m, ∑ j : Fin m,
        l i * l j * ((13 + 7 * ⟪z i, z j⟫_ℝ - 2 * ⟪z i, z j⟫_ℝ ^ 2) / 18) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hsplit : ∑ i : Fin m, ∑ j : Fin m,
      l i * l j * ((13 + 7 * ⟪z i, z j⟫_ℝ - 2 * ⟪z i, z j⟫_ℝ ^ 2) / 18) =
      13 / 18 * (∑ i : Fin m, l i) ^ 2 +
        7 / 18 * (∑ i : Fin m, ∑ j : Fin m, l i * l j * ⟪z i, z j⟫_ℝ) -
        1 / 9 * (∑ i : Fin m, ∑ j : Fin m, l i * l j * ⟪z i, z j⟫_ℝ ^ 2) := by
    have hS2 : (∑ i : Fin m, l i) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, l i * l j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hS2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hR : ∑ i : Fin m, ∑ j : Fin m, l i * l j * ⟪z i, z j⟫_ℝ =
      ‖∑ i : Fin m, l i • z i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  let A00 : ℝ := ∑ i : Fin m, l i * z i 0 ^ 2
  let A01 : ℝ := ∑ i : Fin m, l i * z i 0 * z i 1
  let A11 : ℝ := ∑ i : Fin m, l i * z i 1 ^ 2
  have hQ : ∑ i : Fin m, ∑ j : Fin m, l i * l j * ⟪z i, z j⟫_ℝ ^ 2 =
      A00 ^ 2 + 2 * A01 ^ 2 + A11 ^ 2 := by
    have hterm_q : ∀ i j : Fin m, l i * l j * ⟪z i, z j⟫_ℝ ^ 2 =
        (l i * z i 0 ^ 2) * (l j * z j 0 ^ 2) +
          2 * ((l i * z i 0 * z i 1) * (l j * z j 0 * z j 1)) +
          (l i * z i 1 ^ 2) * (l j * z j 1 ^ 2) := fun i j ↦ by
      rw [inner_finTwo]
      ring
    simp_rw [hterm_q, Finset.sum_add_distrib]
    have hA00 : A00 ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (l i * z i 0 ^ 2) * (l j * z j 0 ^ 2) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hA01 : 2 * A01 ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, 2 * ((l i * z i 0 * z i 1) * (l j * z j 0 * z j 1)) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hA11 : A11 ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (l i * z i 1 ^ 2) * (l j * z j 1 ^ 2) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hA00, hA01, hA11]
  have hA_sum : A00 + A11 = ∑ i : Fin m, l i := by
    dsimp [A00, A11]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz_sq : z i 0 ^ 2 + z i 1 ^ 2 = 1 := by
      rw [← norm_sq_finTwo, hz_norm i, one_pow]
    calc l i * z i 0 ^ 2 + l i * z i 1 ^ 2 = l i * (z i 0 ^ 2 + z i 1 ^ 2) := by ring
      _ = l i := by rw [hz_sq, mul_one]
  have hQ_ge : (∑ i : Fin m, l i) ^ 2 / 2 ≤
      ∑ i : Fin m, ∑ j : Fin m, l i * l j * ⟪z i, z j⟫_ℝ ^ 2 := by
    rw [hQ, ← hA_sum]
    nlinarith [sq_nonneg (A00 - A11), sq_nonneg A01]
  linarith

private lemma sum_sq_add_norm_sq_le_two_mul {m : ℕ} (l : Fin m → ℝ)
    (hl_sq : ∑ i : Fin m, l i ^ 2 = 2) (z : Fin m → EuclideanSpace ℝ (Fin 2))
    (hz_norm : ∀ i, ‖z i‖ = 1) (hz_bal : ∑ i : Fin m, l i ^ 2 • z i = 0) :
    (∑ i : Fin m, l i) ^ 2 + ‖∑ i : Fin m, l i • z i‖ ^ 2 ≤ 2 * (m : ℝ) := by
  set S : ℝ := ∑ i : Fin m, l i
  set wsum : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin m, l i • z i
  set R : ℝ := ‖wsum‖
  by_cases hR0 : R = 0
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) l (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hl_sq] at hcs
    nlinarith [hR0]
  · have hR_pos : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR0)
    let v : EuclideanSpace ℝ (Fin 2) := R⁻¹ • wsum
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      exact inv_mul_cancel₀ hR_pos.ne'
    let a : Fin m → ℝ := fun i ↦ ⟪z i, v⟫_ℝ
    have ha_le : ∀ i : Fin m, |a i| ≤ 1 := fun i ↦ by
      simpa [hz_norm i, hv] using abs_real_inner_le_norm (z i) v
    have h_lin : ∑ i : Fin m, l i * a i = R := by
      have h1 : ∑ i : Fin m, l i * a i = ⟪wsum, v⟫_ℝ := by
        dsimp [wsum, a]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
      rw [h1]
      dsimp [v]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      change R⁻¹ * R ^ 2 = R
      field_simp [hR_pos.ne']
    have h_quad : ∑ i : Fin m, l i ^ 2 * a i = 0 := by
      have h1 : ∑ i : Fin m, l i ^ 2 * a i = ⟪∑ i : Fin m, l i ^ 2 • z i, v⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
      rw [h1, hz_bal, inner_zero_left]
    have hcs_pos : (S + R) ^ 2 ≤ 2 * ((m : ℝ) + ∑ i : Fin m, a i) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun i ↦ l i * Real.sqrt (1 + a i)) (fun i ↦ Real.sqrt (1 + a i))
      have ha_nn : ∀ i : Fin m, 0 ≤ 1 + a i := fun i ↦ by
        linarith [(abs_le.mp (ha_le i)).1]
      have hlhs : ∑ i : Fin m, (l i * Real.sqrt (1 + a i)) * Real.sqrt (1 + a i) = S + R := by
        have hterm : ∀ i : Fin m,
            (l i * Real.sqrt (1 + a i)) * Real.sqrt (1 + a i) = l i + l i * a i := fun i ↦ by
          rw [mul_assoc, Real.mul_self_sqrt (ha_nn i)]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, h_lin]
        rfl
      have hrhs1 : ∑ i : Fin m, (l i * Real.sqrt (1 + a i)) ^ 2 = 2 := by
        have hterm : ∀ i : Fin m, (l i * Real.sqrt (1 + a i)) ^ 2 = l i ^ 2 + l i ^ 2 * a i :=
          fun i ↦ by
            rw [mul_pow, Real.sq_sqrt (ha_nn i)]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, hl_sq, h_quad, add_zero]
      have hrhs2 : ∑ i : Fin m, Real.sqrt (1 + a i) ^ 2 = (m : ℝ) + ∑ i : Fin m, a i := by
        simp_rw [fun i ↦ Real.sq_sqrt (ha_nn i), Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hlhs, hrhs1, hrhs2] at hcs
      exact hcs
    have hcs_neg : (S - R) ^ 2 ≤ 2 * ((m : ℝ) - ∑ i : Fin m, a i) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun i ↦ l i * Real.sqrt (1 - a i)) (fun i ↦ Real.sqrt (1 - a i))
      have ha_nn : ∀ i : Fin m, 0 ≤ 1 - a i := fun i ↦ by
        linarith [(abs_le.mp (ha_le i)).2]
      have hlhs : ∑ i : Fin m, (l i * Real.sqrt (1 - a i)) * Real.sqrt (1 - a i) = S - R := by
        have hterm : ∀ i : Fin m,
            (l i * Real.sqrt (1 - a i)) * Real.sqrt (1 - a i) = l i - l i * a i := fun i ↦ by
          rw [mul_assoc, Real.mul_self_sqrt (ha_nn i)]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, h_lin]
        rfl
      have hrhs1 : ∑ i : Fin m, (l i * Real.sqrt (1 - a i)) ^ 2 = 2 := by
        have hterm : ∀ i : Fin m, (l i * Real.sqrt (1 - a i)) ^ 2 = l i ^ 2 - l i ^ 2 * a i :=
          fun i ↦ by
            rw [mul_pow, Real.sq_sqrt (ha_nn i)]
            ring
        simp_rw [hterm, Finset.sum_sub_distrib, hl_sq, h_quad, sub_zero]
      have hrhs2 : ∑ i : Fin m, Real.sqrt (1 - a i) ^ 2 = (m : ℝ) - ∑ i : Fin m, a i := by
        simp_rw [fun i ↦ Real.sq_sqrt (ha_nn i), Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hlhs, hrhs1, hrhs2] at hcs
      exact hcs
    linarith

/-- **Two-dimensional Parseval absolute-Gram bound.** For any family `w : Fin m → EuclideanSpace ℝ
(Fin 2)` whose coordinate vectors are orthonormal (`∑ i, w i 0 ^ 2 = 1`, `∑ i, w i 1 ^ 2 = 1`,
`∑ i, w i 0 * w i 1 = 0`), the sum of all pairwise inner-product magnitudes satisfies
`∑ i, ∑ j, |⟪w i, w j⟫_ℝ| ≤ 4 / 3 * m`. -/
theorem sum_sum_abs_inner_le_four_thirds_mul {m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin 2))
    (hw0 : ∑ i : Fin m, w i 0 ^ 2 = 1) (hw1 : ∑ i : Fin m, w i 1 ^ 2 = 1)
    (hw01 : ∑ i : Fin m, w i 0 * w i 1 = 0) :
    ∑ i : Fin m, ∑ j : Fin m, |⟪w i, w j⟫_ℝ| ≤ 4 / 3 * (m : ℝ) := by
  let l : Fin m → ℝ := fun i ↦ ‖w i‖
  let u : Fin m → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if w i = 0 then WithLp.toLp 2 ![1, 0] else (l i)⁻¹ • w i
  have hl_nn : ∀ i : Fin m, 0 ≤ l i := fun i ↦ norm_nonneg _
  have hu_norm : ∀ i : Fin m, ‖u i‖ = 1 := fun i ↦ by
    dsimp [u]
    split_ifs with h0
    · have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_sq_finTwo]
        norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]
    · have hl_pos : 0 < l i := norm_pos_iff.mpr h0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl_pos)]
      exact inv_mul_cancel₀ hl_pos.ne'
  have hw_eq : ∀ i : Fin m, w i = l i • u i := fun i ↦ by
    dsimp [u]
    split_ifs with h0
    · have hl0 : l i = 0 := by simp [l, h0]
      rw [h0, hl0, zero_smul]
    · have hl_pos : 0 < l i := norm_pos_iff.mpr h0
      rw [smul_smul, mul_inv_cancel₀ hl_pos.ne', one_smul]
  have hl_sq : ∑ i : Fin m, l i ^ 2 = 2 := by
    have hterm : ∀ i : Fin m, l i ^ 2 = w i 0 ^ 2 + w i 1 ^ 2 := fun i ↦ norm_sq_finTwo (w i)
    simp_rw [hterm, Finset.sum_add_distrib, hw0, hw1]
    norm_num
  let z : Fin m → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ WithLp.toLp 2 ![u i 0 ^ 2 - u i 1 ^ 2, 2 * u i 0 * u i 1]
  have hz_norm : ∀ i : Fin m, ‖z i‖ = 1 := fun i ↦ by
    have hu_sq : u i 0 ^ 2 + u i 1 ^ 2 = 1 := by rw [← norm_sq_finTwo, hu_norm i, one_pow]
    have hsq : ‖z i‖ ^ 2 = 1 := by
      rw [norm_sq_finTwo]
      change (u i 0 ^ 2 - u i 1 ^ 2) ^ 2 + (2 * u i 0 * u i 1) ^ 2 = 1
      nlinarith [hu_sq]
    nlinarith [norm_nonneg (z i)]
  have hzu : ∀ i j : Fin m, ⟪z i, z j⟫_ℝ = 2 * ⟪u i, u j⟫_ℝ ^ 2 - 1 := fun i j ↦ by
    have hui : u i 0 ^ 2 + u i 1 ^ 2 = 1 := by rw [← norm_sq_finTwo, hu_norm i, one_pow]
    have huj : u j 0 ^ 2 + u j 1 ^ 2 = 1 := by rw [← norm_sq_finTwo, hu_norm j, one_pow]
    rw [inner_finTwo, inner_finTwo]
    change (u i 0 ^ 2 - u i 1 ^ 2) * (u j 0 ^ 2 - u j 1 ^ 2) +
        (2 * u i 0 * u i 1) * (2 * u j 0 * u j 1) =
      2 * (u i 0 * u j 0 + u i 1 * u j 1) ^ 2 - 1
    calc (u i 0 ^ 2 - u i 1 ^ 2) * (u j 0 ^ 2 - u j 1 ^ 2) +
          (2 * u i 0 * u i 1) * (2 * u j 0 * u j 1)
        = 2 * (u i 0 * u j 0 + u i 1 * u j 1) ^ 2 -
            (u i 0 ^ 2 + u i 1 ^ 2) * (u j 0 ^ 2 + u j 1 ^ 2) := by ring
      _ = 2 * (u i 0 * u j 0 + u i 1 * u j 1) ^ 2 - 1 := by rw [hui, huj, mul_one]
  have hz_bal : ∑ i : Fin m, l i ^ 2 • z i = 0 := by
    have hcoord : ∀ k : Fin 2, (∑ i : Fin m, l i ^ 2 • z i) k =
        ∑ i : Fin m, l i ^ 2 * z i k := fun k ↦ by
      have h := inner_sum (𝕜 := ℝ) (x := EuclideanSpace.single k (1 : ℝ)) Finset.univ
        (fun i ↦ l i ^ 2 • z i)
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
        inner_smul_right] at h
      exact h
    have hw_coord : ∀ i : Fin m, (w i 0 = l i * u i 0) ∧ (w i 1 = l i * u i 1) := fun i ↦
      ⟨congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (hw_eq i),
        congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (hw_eq i)⟩
    have hc0 : (∑ i : Fin m, l i ^ 2 • z i) 0 = 0 := by
      rw [hcoord 0]
      have hsub : ∑ i : Fin m, l i ^ 2 * z i 0 = ∑ i : Fin m, (w i 0 ^ 2 - w i 1 ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h0 := (hw_coord i).1
        have h1 := (hw_coord i).2
        change l i ^ 2 * (u i 0 ^ 2 - u i 1 ^ 2) = w i 0 ^ 2 - w i 1 ^ 2
        rw [h0, h1]
        ring
      rw [hsub, Finset.sum_sub_distrib, hw0, hw1, sub_self]
    have hc1 : (∑ i : Fin m, l i ^ 2 • z i) 1 = 0 := by
      rw [hcoord 1]
      have hmul : ∑ i : Fin m, l i ^ 2 * z i 1 = 2 * ∑ i : Fin m, w i 0 * w i 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h0 := (hw_coord i).1
        have h1 := (hw_coord i).2
        change l i ^ 2 * (2 * u i 0 * u i 1) = 2 * (w i 0 * w i 1)
        rw [h0, h1]
        ring
      rw [hmul, hw01, mul_zero]
    ext k
    fin_cases k
    · exact hc0
    · exact hc1
  have hinner_w : ∀ i j : Fin m, |⟪w i, w j⟫_ℝ| = l i * l j * |⟪u i, u j⟫_ℝ| := fun i j ↦ by
    conv_lhs => rw [hw_eq i, hw_eq j]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, abs_mul, abs_mul,
      abs_of_nonneg (hl_nn i), abs_of_nonneg (hl_nn j)]
    ring
  simp_rw [hinner_w]
  have hquad := sum_sum_abs_inner_le_quadratic l hl_nn u z hu_norm hzu hz_norm
  have hbal := sum_sq_add_norm_sq_le_two_mul l hl_sq z hz_norm hz_bal
  have hR_nn : 0 ≤ ‖∑ i : Fin m, l i • z i‖ ^ 2 := sq_nonneg _
  linarith

/-- **Bukh--Cox codimension-two lower bound.** For any `m ≥ 3`, any real inner product space `E` of
dimension `m - 2`, and any unit-norm family `Φ : Fin m → E`, the pairwise coherence satisfies
`3 / (2 * m - 3) ≤ coherence ℝ Φ`. -/
theorem three_div_two_mul_sub_three_le_coherence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 3 ≤ m) (hdim : finrank ℝ E = m - 2)
    {Φ : Fin m → E} (hΦ : IsUnitNorm Φ) :
    (3 : ℝ) / (2 * (m : ℝ) - 3) ≤ coherence ℝ Φ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega : 0 < finrank ℝ E)
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := TauCeti.synthesisMap ℝ Φ
  have hrank := LinearMap.finrank_range_add_finrank_ker T
  rw [finrank_euclideanSpace_fin] at hrank
  have hrange : finrank ℝ (LinearMap.range T) ≤ finrank ℝ E := Submodule.finrank_le _
  have hker : 2 ≤ finrank ℝ (LinearMap.ker T) := by omega
  let b := stdOrthonormalBasis ℝ (LinearMap.ker T)
  let b₀ : EuclideanSpace ℝ (Fin m) := (b ⟨0, by omega⟩ : LinearMap.ker T)
  let b₁ : EuclideanSpace ℝ (Fin m) := (b ⟨1, by omega⟩ : LinearMap.ker T)
  have hb₀_norm : ‖b₀‖ = 1 := by
    change ‖(b ⟨0, by omega⟩ : LinearMap.ker T)‖ = 1
    exact b.orthonormal.norm_eq_one ⟨0, by omega⟩
  have hb₁_norm : ‖b₁‖ = 1 := by
    change ‖(b ⟨1, by omega⟩ : LinearMap.ker T)‖ = 1
    exact b.orthonormal.norm_eq_one ⟨1, by omega⟩
  have hb01 : ⟪b₀, b₁⟫_ℝ = 0 := by
    have hne : (⟨0, by omega⟩ : Fin (finrank ℝ (LinearMap.ker T))) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne Nat.zero_ne_one
    exact b.orthonormal.2 hne
  have hTb₀ : ∑ j : Fin m, b₀ j • Φ j = 0 := by
    rw [← TauCeti.synthesisMap_apply (𝕜 := ℝ) Φ b₀]
    exact (LinearMap.mem_ker.mp (b ⟨0, by omega⟩).2)
  have hTb₁ : ∑ j : Fin m, b₁ j • Φ j = 0 := by
    rw [← TauCeti.synthesisMap_apply (𝕜 := ℝ) Φ b₁]
    exact (LinearMap.mem_ker.mp (b ⟨1, by omega⟩).2)
  let w : Fin m → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 ![b₀ i, b₁ i]
  have hw0 : ∑ i : Fin m, w i 0 ^ 2 = 1 := by
    have hsum : ∑ i : Fin m, w i 0 ^ 2 = ‖b₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, Real.norm_eq_abs, sq_abs]
    rw [hsum, hb₀_norm, one_pow]
  have hw1 : ∑ i : Fin m, w i 1 ^ 2 = 1 := by
    have hsum : ∑ i : Fin m, w i 1 ^ 2 = ‖b₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, Real.norm_eq_abs, sq_abs]
    rw [hsum, hb₁_norm, one_pow]
  have hw01 : ∑ i : Fin m, w i 0 * w i 1 = 0 := by
    have hsum : ∑ i : Fin m, w i 0 * w i 1 = ⟪b₀, b₁⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, RCLike.inner_apply, mul_comm]
    rw [hsum, hb01]
  have hw_sq_sum : ∑ i : Fin m, ‖w i‖ ^ 2 = 2 := by
    simp_rw [norm_sq_finTwo, Finset.sum_add_distrib, hw0, hw1]
    norm_num
  have hbal_w : ∀ i : Fin m, ∑ j : Fin m, ⟪Φ i, Φ j⟫_ℝ • w j = 0 := fun i ↦ by
    have h0 : ∑ j : Fin m, ⟪Φ i, Φ j⟫_ℝ * b₀ j = 0 := by
      have h := congrArg (fun y ↦ ⟪Φ i, y⟫_ℝ) hTb₀
      rw [inner_sum, inner_zero_right] at h
      simpa only [inner_smul_right, mul_comm] using h
    have h1 : ∑ j : Fin m, ⟪Φ i, Φ j⟫_ℝ * b₁ j = 0 := by
      have h := congrArg (fun y ↦ ⟪Φ i, y⟫_ℝ) hTb₁
      rw [inner_sum, inner_zero_right] at h
      simpa only [inner_smul_right, mul_comm] using h
    ext k
    fin_cases k
    · simpa [w] using h0
    · simpa [w] using h1
  let c : ℝ := coherence ℝ Φ
  have hwi_bound : ∀ i : Fin m, ‖w i‖ ^ 2 ≤ c * (∑ j : Fin m, |⟪w i, w j⟫_ℝ| - ‖w i‖ ^ 2) := by
    intro i
    have herase : w i + ∑ j ∈ Finset.univ.erase i, ⟪Φ i, Φ j⟫_ℝ • w j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ⟪Φ i, Φ j⟫_ℝ • w j)
        (Finset.mem_univ i)
      rw [real_inner_self_eq_norm_sq, hΦ.norm_sq_eq_one i, one_smul] at hsplit
      rw [hsplit, hbal_w i]
    have hwi_eq : w i = -∑ j ∈ Finset.univ.erase i, ⟪Φ i, Φ j⟫_ℝ • w j :=
      eq_neg_of_add_eq_zero_left herase
    have hsq_eq : ‖w i‖ ^ 2 = -∑ j ∈ Finset.univ.erase i, ⟪Φ i, Φ j⟫_ℝ * ⟪w i, w j⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hwi_eq]
      rw [inner_neg_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
    have htri : ‖w i‖ ^ 2 ≤ ∑ j ∈ Finset.univ.erase i, |⟪Φ i, Φ j⟫_ℝ| * |⟪w i, w j⟫_ℝ| := by
      rw [hsq_eq]
      calc -∑ j ∈ Finset.univ.erase i, ⟪Φ i, Φ j⟫_ℝ * ⟪w i, w j⟫_ℝ
          ≤ |∑ j ∈ Finset.univ.erase i, ⟪Φ i, Φ j⟫_ℝ * ⟪w i, w j⟫_ℝ| := neg_le_abs _
        _ ≤ ∑ j ∈ Finset.univ.erase i, |⟪Φ i, Φ j⟫_ℝ * ⟪w i, w j⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, |⟪Φ i, Φ j⟫_ℝ| * |⟪w i, w j⟫_ℝ| := by
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    have hc_mul : ∑ j ∈ Finset.univ.erase i, |⟪Φ i, Φ j⟫_ℝ| * |⟪w i, w j⟫_ℝ| ≤
        c * ∑ j ∈ Finset.univ.erase i, |⟪w i, w j⟫_ℝ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hcoh : |⟪Φ i, Φ j⟫_ℝ| ≤ c := by
        simpa [Real.norm_eq_abs] using norm_inner_le_coherence (𝕜 := ℝ) Φ hji.symm
      exact mul_le_mul_of_nonneg_right hcoh (abs_nonneg _)
    have herase_w : ∑ j ∈ Finset.univ.erase i, |⟪w i, w j⟫_ℝ| =
        ∑ j : Fin m, |⟪w i, w j⟫_ℝ| - ‖w i‖ ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j ↦ |⟪w i, w j⟫_ℝ|) (Finset.mem_univ i)
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w i‖)] at hsplit
      linarith
    rw [herase_w] at hc_mul
    exact htri.trans hc_mul
  have hsum_bound : 2 * (1 + c) ≤ c * ∑ i : Fin m, ∑ j : Fin m, |⟪w i, w j⟫_ℝ| := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hwi_bound i
    rw [hw_sq_sum] at hsum
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sq_sum] at hsum
    linarith
  have hparseval := sum_sum_abs_inner_le_four_thirds_mul w hw0 hw1 hw01
  have hc_nn : 0 ≤ c := coherence_nonneg Φ
  have hmul : 2 * (1 + c) ≤ c * (4 / 3 * (m : ℝ)) :=
    hsum_bound.trans (mul_le_mul_of_nonneg_left hparseval hc_nn)
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < 2 * (m : ℝ) - 3 := by linarith
  rw [div_le_iff₀ hden_pos]
  linarith

/-- **Bukh--Cox codimension-two Grassmannian angle lower bound.** For any `m ≥ 3`,
`3 / (2 * m - 3) ≤ grassmannianAngle ℝ m (m - 2)`. -/
theorem three_div_two_mul_sub_three_le_grassmannianAngle {m : ℕ} (hm : 3 ≤ m) :
    (3 : ℝ) / (2 * (m : ℝ) - 3) ≤ grassmannianAngle ℝ m (m - 2) := by
  refine le_grassmannianAngle (by omega) (by omega) fun Φ hΦ ↦ ?_
  exact three_div_two_mul_sub_three_le_coherence hm finrank_euclideanSpace_fin hΦ.isUnitNorm

/-- The Grassmannian angle of `6` vectors in `ℝ^4` is at least `1 / 3`. -/
theorem one_third_le_grassmannianAngle_six_four :
    (1 : ℝ) / 3 ≤ grassmannianAngle ℝ 6 4 := by
  have h := three_div_two_mul_sub_three_le_grassmannianAngle (m := 6) (by decide)
  norm_num at h
  exact h

end BukhCox

/-! ### Explicit `(6, 4)` Staircase Frame -/

section StaircaseSixFour

/-- Explicit `(6, 4)` staircase frame in `EuclideanSpace ℝ (Fin 4)` with columns
`(1/√3)(1, ±√2, 0, 0)`, `(1/√3)(1, 0, ±√2, 0)`, and `(1/√3)(1, 0, 0, ±√2)`. -/
def staircaseSixFourFrame : Fin 6 → EuclideanSpace ℝ (Fin 4) := fun i ↦
  if i.val = 0 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, Real.sqrt 2, 0, 0]
  else if i.val = 1 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, -Real.sqrt 2, 0, 0]
  else if i.val = 2 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, Real.sqrt 2, 0]
  else if i.val = 3 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, -Real.sqrt 2, 0]
  else if i.val = 4 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, 0, Real.sqrt 2]
  else (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, 0, -Real.sqrt 2]

/-- Definitional equation for `staircaseSixFourFrame`. -/
theorem staircaseSixFourFrame_def :
    staircaseSixFourFrame = fun i : Fin 6 ↦
      if i.val = 0 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, Real.sqrt 2, 0, 0]
      else if i.val = 1 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, -Real.sqrt 2, 0, 0]
      else if i.val = 2 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, Real.sqrt 2, 0]
      else if i.val = 3 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, -Real.sqrt 2, 0]
      else if i.val = 4 then (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, 0, Real.sqrt 2]
      else (1 / Real.sqrt 3) • WithLp.toLp 2 ![1, 0, 0, -Real.sqrt 2] := rfl

/-- Coordinate evaluation of `staircaseSixFourFrame`. -/
@[simp, grind =]
theorem staircaseSixFourFrame_apply (i : Fin 6) (k : Fin 4) :
    staircaseSixFourFrame i k =
      (1 / Real.sqrt 3) *
        (if k.val = 0 then 1
        else if k.val = 1 then
          if i.val = 0 then Real.sqrt 2 else if i.val = 1 then -Real.sqrt 2 else 0
        else if k.val = 2 then
          if i.val = 2 then Real.sqrt 2 else if i.val = 3 then -Real.sqrt 2 else 0
        else if i.val = 4 then Real.sqrt 2 else if i.val = 5 then -Real.sqrt 2 else 0) := by
  fin_cases i <;> fin_cases k <;> simp [staircaseSixFourFrame_def]

private lemma norm_sq_finFour (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma inner_finFour (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [RCLike.inner_apply, mul_comm]

/-- Every vector in `staircaseSixFourFrame` has norm `1`. -/
theorem isUnitNorm_staircaseSixFourFrame : IsUnitNorm staircaseSixFourFrame := by
  refine isUnitNorm_iff.mpr fun i ↦ ?_
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖staircaseSixFourFrame i‖ ^ 2 = 1 := by
    rw [norm_sq_finFour]
    fin_cases i <;> (simp; field_simp [hs3_ne]; rw [hs2, hs3]; norm_num)
  nlinarith [norm_nonneg (staircaseSixFourFrame i)]

private lemma sum_norm_inner_sq_staircaseSixFourFrame (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 6, ‖⟪staircaseSixFourFrame i, x⟫_ℝ‖ ^ 2 =
      2 * x 0 ^ 2 + 4 / 3 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_six]
  simp only [Real.norm_eq_abs, sq_abs, inner_finFour, staircaseSixFourFrame_apply]
  norm_num
  field_simp [hs3_ne]
  ring_nf
  rw [hs2, hs3]
  ring

/-- `staircaseSixFourFrame` is a finite frame on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFrame_staircaseSixFourFrame : IsFrame ℝ staircaseSixFourFrame := by
  refine isFrame_iff.mpr ⟨4 / 3, 2, hasBounds_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ?_⟩⟩
  rw [sum_norm_inner_sq_staircaseSixFourFrame, norm_sq_finFour]
  constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- `staircaseSixFourFrame` is a unit-norm frame on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isUnitNormFrame_staircaseSixFourFrame : IsUnitNormFrame ℝ staircaseSixFourFrame :=
  isUnitNormFrame_iff.mpr ⟨isFrame_staircaseSixFourFrame, isUnitNorm_staircaseSixFourFrame⟩

/-- Every pair of distinct vectors in `staircaseSixFourFrame` has inner-product magnitude `1 / 3`.
-/
theorem abs_inner_staircaseSixFourFrame_ne {i j : Fin 6} (hij : i ≠ j) :
    |⟪staircaseSixFourFrame i, staircaseSixFourFrame j⟫_ℝ| = 1 / 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs3]
    norm_num
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]
    norm_num
  have hsq : ⟪staircaseSixFourFrame i, staircaseSixFourFrame j⟫_ℝ ^ 2 = 1 / 9 := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hij rfl)
      | (simp only [inner_finFour, staircaseSixFourFrame_apply];
          norm_num; field_simp [hs3_ne]; ring_nf; norm_num [hs2_4, hs3_4])
  have habs_sq : |⟪staircaseSixFourFrame i, staircaseSixFourFrame j⟫_ℝ| ^ 2 = (1 / 3 : ℝ) ^ 2 := by
    rw [sq_abs, hsq]
    norm_num
  exact (sq_eq_sq₀ (abs_nonneg _) (by norm_num)).mp habs_sq

/-- `staircaseSixFourFrame` is equiangular over `ℝ`. -/
theorem isEquiangular_staircaseSixFourFrame : IsEquiangular ℝ staircaseSixFourFrame :=
  isEquiangular_iff.mpr ⟨isUnitNorm_staircaseSixFourFrame, 1 / 3, by norm_num, fun _ _ hij ↦ by
    simpa only [Real.norm_eq_abs] using abs_inner_staircaseSixFourFrame_ne hij⟩

/-- The pairwise coherence of `staircaseSixFourFrame` equals `1 / 3`. -/
theorem coherence_staircaseSixFourFrame : coherence ℝ staircaseSixFourFrame = 1 / 3 := by
  have h := isEquiangular_staircaseSixFourFrame.forall_norm_inner_eq_coherence
    (i := 0) (j := 1) (by decide)
  rw [Real.norm_eq_abs, abs_inner_staircaseSixFourFrame_ne (by decide)] at h
  exact h.symm

/-- The Grassmannian angle of `6` vectors in `ℝ^4` equals `1 / 3`. -/
theorem grassmannianAngle_real_six_four : grassmannianAngle ℝ 6 4 = 1 / 3 := by
  refine le_antisymm ?_ one_third_le_grassmannianAngle_six_four
  have h := grassmannianAngle_le_coherence isUnitNormFrame_staircaseSixFourFrame
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin, coherence_staircaseSixFourFrame] using h

/-- `staircaseSixFourFrame` is a Grassmannian frame for `EuclideanSpace ℝ (Fin 4)`. -/
theorem isGrassmannian_staircaseSixFourFrame : IsGrassmannian ℝ staircaseSixFourFrame := by
  refine (isGrassmannian_iff_coherence_eq_grassmannianAngle
    (by simp) (by simp) staircaseSixFourFrame).mpr ?_
  refine ⟨isUnitNormFrame_staircaseSixFourFrame, ?_⟩
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin, coherence_staircaseSixFourFrame,
    grassmannianAngle_real_six_four]

/-- `staircaseSixFourFrame` is injective. -/
theorem injective_staircaseSixFourFrame : Function.Injective staircaseSixFourFrame :=
  isGrassmannian_staircaseSixFourFrame.injective (by simp)

/-- `staircaseSixFourFrame` is not `A`-tight for any `A : ℝ`. -/
theorem not_isTight_staircaseSixFourFrame : ∀ A : ℝ, ¬ IsTight ℝ A staircaseSixFourFrame := by
  intro A hA
  have h0 := hA.sum_norm_inner_sq (WithLp.toLp 2 ![1, 0, 0, 0])
  have h1 := hA.sum_norm_inner_sq (WithLp.toLp 2 ![0, 1, 0, 0])
  rw [sum_norm_inner_sq_staircaseSixFourFrame, norm_sq_finFour] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
  linarith

/-- Dropping the first two vectors of `staircaseSixFourFrame` leaves a proper subspace that does
not span `EuclideanSpace ℝ (Fin 4)`. -/
theorem span_drop_first_two_staircaseSixFourFrame_ne_top :
    Submodule.span ℝ (staircaseSixFourFrame '' {i : Fin 6 | i ≠ 0 ∧ i ≠ 1}) ≠ ⊤ := by
  intro htop
  have hmem : (WithLp.toLp 2 ![0, 1, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
      Submodule.span ℝ (staircaseSixFourFrame '' {i : Fin 6 | i ≠ 0 ∧ i ≠ 1}) := by
    rw [htop]
    trivial
  have hzero : ∀ v ∈ Submodule.span ℝ (staircaseSixFourFrame '' {i : Fin 6 | i ≠ 0 ∧ i ≠ 1}),
      v 1 = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ w 1 = 0) ?_ rfl
      (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun c a _ ha ↦ by simp [ha]) hv
    rintro _ ⟨i, ⟨hi0, hi1⟩, rfl⟩
    have hi0' : i.val ≠ 0 := Fin.val_ne_of_ne hi0
    have hi1' : i.val ≠ 1 := Fin.val_ne_of_ne hi1
    simp [staircaseSixFourFrame_apply, hi0', hi1']
  have hbad := hzero (WithLp.toLp 2 ![0, 1, 0, 0]) hmem
  simp at hbad

end StaircaseSixFour

end Papers.arxiv_2202_07062
