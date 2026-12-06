module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11593.Defs

/-!
# Weighted Motion Norms and Euclidean Isometries

This module formalizes the weighted Euclidean geometry on six-dimensional rigid motions
$\mathbb{M} = \mathbb{R}^3 \times \mathbb{R}^3$ and $n$-component motion vectors
$\mathbb{M}^n$ from Liqun Qi, *Motion, Unit Dual Quaternion and Motion Optimization*
(`arXiv:2212.11593v1`, `main.tex`, end of Section 2 and beginning
of Section 3), inside `namespace Papers.arxiv_2212_11593` using standard Lean axioms:

1. **Weighted motion magnitude on `Motion`**: translation-weighted magnitude
   `motionNorm σ x = √(‖x.1‖² + σ ‖x.2‖²)`, its explicit six-coordinate formula, norm axioms for
   `0 < σ`, the isometric linear equivalence `motionLinearEquivSix` onto
   `EuclideanSpace ℝ (Fin 6)`, and `Module.finrank ℝ Motion = 6`.
2. **Motion vector space `Fin n → Motion` and norm `motionVecNorm`**: `n`-component motion vector
   norm `motionVecNorm`, its explicit `6n`-coordinate expansion, full norm axioms (positivity,
   definiteness for `0 < σ`, absolute homogeneity, and triangle inequality), the isometric linear
   equivalence `motionVecLinearEquiv` onto `EuclideanSpace ℝ (Fin n × Fin 6)`, and
   `Module.finrank ℝ (Fin n → Motion) = 6 * n`.
-/

public section

namespace Papers.arxiv_2212_11593

open scoped RealInnerProductSpace

/-! ### 1. Weighted motion magnitude on `Motion` -/

section MotionNorm

private lemma norm_sq_fin_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, sq_abs]
  ring

/-- Weighted Euclidean magnitude `√(‖x.1‖² + σ * ‖x.2‖²)` of a six-dimensional motion
`x = (r, t) : Motion` with translation weight `σ : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def motionNorm (σ : ℝ) (x : Motion) : ℝ :=
  Real.sqrt (‖x.1‖ ^ 2 + σ * ‖x.2‖ ^ 2)

/-- Definitional formula for `motionNorm`. -/
theorem motionNorm_def (σ : ℝ) (x : Motion) :
    motionNorm σ x = Real.sqrt (‖x.1‖ ^ 2 + σ * ‖x.2‖ ^ 2) := by
  rfl

/-- Explicit six-coordinate formula for `motionNorm` in terms of the three rotation
coordinates and `σ`-weighted translation coordinates. -/
theorem motionNorm_eq_coords (σ : ℝ) (x : Motion) :
    motionNorm σ x =
      Real.sqrt (|x.1 0| ^ 2 + |x.1 1| ^ 2 + |x.1 2| ^ 2 +
        σ * |x.2 0| ^ 2 + σ * |x.2 1| ^ 2 + σ * |x.2 2| ^ 2) := by
  rw [motionNorm_def, norm_sq_fin_three x.1, norm_sq_fin_three x.2]
  congr 1
  ring

/-- `motionNorm` is nonnegative for all `σ : ℝ` and `x : Motion`. -/
theorem motionNorm_nonneg (σ : ℝ) (x : Motion) :
    0 ≤ motionNorm σ x := by
  rw [motionNorm_def]
  exact Real.sqrt_nonneg _

@[simp, grind =]
theorem motionNorm_zero (σ : ℝ) :
    motionNorm σ 0 = 0 := by
  simp [motionNorm_def]

@[simp, grind =]
theorem motionNorm_neg (σ : ℝ) (x : Motion) :
    motionNorm σ (-x) = motionNorm σ x := by
  simp [motionNorm_def]

/-- Squared magnitude formula `motionNorm σ x ^ 2 = ‖x.1‖ ^ 2 + σ * ‖x.2‖ ^ 2` when `0 ≤ σ`. -/
theorem sq_motionNorm {σ : ℝ} (hσ : 0 ≤ σ) (x : Motion) :
    motionNorm σ x ^ 2 = ‖x.1‖ ^ 2 + σ * ‖x.2‖ ^ 2 := by
  rw [motionNorm_def]
  exact Real.sq_sqrt (by positivity)

/-- Absolute homogeneity of `motionNorm` under real scalar multiplication for `0 ≤ σ`. -/
theorem motionNorm_smul {σ : ℝ} (hσ : 0 ≤ σ) (c : ℝ) (x : Motion) :
    motionNorm σ (c • x) = |c| * motionNorm σ x := by
  have hsq : motionNorm σ (c • x) ^ 2 = (|c| * motionNorm σ x) ^ 2 := by
    rw [sq_motionNorm hσ, mul_pow, sq_abs, sq_motionNorm hσ]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  exact (sq_eq_sq₀ (motionNorm_nonneg σ (c • x))
    (mul_nonneg (abs_nonneg c) (motionNorm_nonneg σ x))).mp hsq

/-- For `0 < σ`, `motionNorm σ x` vanishes if and only if `x = 0`. -/
theorem motionNorm_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) (x : Motion) :
    motionNorm σ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by rw [hx, motionNorm_zero]⟩
  have hsq : ‖x.1‖ ^ 2 + σ * ‖x.2‖ ^ 2 = 0 := by
    rw [← sq_motionNorm hσ.le, h0, sq, mul_zero]
  have hx1_sq : ‖x.1‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖x.1‖, mul_nonneg hσ.le (sq_nonneg ‖x.2‖)]
  have hx2_sq : ‖x.2‖ ^ 2 = 0 := by
    have hmul : σ * ‖x.2‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hσ.ne'
  have hx1 : x.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx1_sq)
  have hx2 : x.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx2_sq)
  exact Prod.ext hx1 hx2

/-- Linear equivalence between `Motion` and `EuclideanSpace ℝ (Fin 6)` scaling the three
translation coordinates by `√σ` for `0 < σ`. -/
@[nolint defsWithUnderscore]
noncomputable def motionLinearEquivSix (σ : ℝ) (hσ : 0 < σ) :
    Motion ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x :=
    WithLp.toLp 2 fun j : Fin 6 ↦
      if hj : j.1 < 3 then x.1 ⟨j.1, hj⟩ else Real.sqrt σ * x.2 ⟨j.1 - 3, by omega⟩
  map_add' x y := by
    ext j
    simp only [PiLp.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c x := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]
  invFun y :=
    (WithLp.toLp 2 fun k : Fin 3 ↦ y ⟨k.1, by omega⟩,
      WithLp.toLp 2 fun k : Fin 3 ↦ (Real.sqrt σ)⁻¹ * y ⟨k.1 + 3, by omega⟩)
  left_inv x := by
    have hsqrt : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    apply Prod.ext
    · ext k
      fin_cases k <;> simp
    · ext k
      fin_cases k <;> simp [inv_mul_cancel_left₀ hsqrt]
  right_inv y := by
    have hsqrt : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
    ext j
    fin_cases j <;> simp [mul_inv_cancel_left₀ hsqrt]

/-- Coordinate formula for `motionLinearEquivSix`. -/
theorem motionLinearEquivSix_apply (σ : ℝ) (hσ : 0 < σ) (x : Motion) (j : Fin 6) :
    motionLinearEquivSix σ hσ x j =
      if hj : j.1 < 3 then x.1 ⟨j.1, hj⟩ else Real.sqrt σ * x.2 ⟨j.1 - 3, by omega⟩ := by
  rfl

@[simp, grind =]
theorem fst_motionLinearEquivSix_symm (σ : ℝ) (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin 6)) (k : Fin 3) :
    ((motionLinearEquivSix σ hσ).symm y).1 k = y ⟨k.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem snd_motionLinearEquivSix_symm (σ : ℝ) (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin 6)) (k : Fin 3) :
    ((motionLinearEquivSix σ hσ).symm y).2 k = (Real.sqrt σ)⁻¹ * y ⟨k.1 + 3, by omega⟩ := by
  rfl

/-- `motionLinearEquivSix` pulls the standard Euclidean norm on
`EuclideanSpace ℝ (Fin 6)` back to `motionNorm σ`. -/
theorem norm_motionLinearEquivSix {σ : ℝ} (hσ : 0 < σ) (x : Motion) :
    ‖motionLinearEquivSix σ hσ x‖ = motionNorm σ x := by
  have h0 : motionLinearEquivSix σ hσ x 0 = x.1 0 := by rfl
  have h1 : motionLinearEquivSix σ hσ x 1 = x.1 1 := by rfl
  have h2 : motionLinearEquivSix σ hσ x 2 = x.1 2 := by rfl
  have h3 : motionLinearEquivSix σ hσ x 3 = Real.sqrt σ * x.2 0 := by rfl
  have h4 : motionLinearEquivSix σ hσ x 4 = Real.sqrt σ * x.2 1 := by rfl
  have h5 : motionLinearEquivSix σ hσ x 5 = Real.sqrt σ * x.2 2 := by rfl
  have hsq : ‖motionLinearEquivSix σ hσ x‖ ^ 2 = motionNorm σ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_six,
      sq_motionNorm hσ.le, norm_sq_fin_three x.1, norm_sq_fin_three x.2]
    simp only [RCLike.inner_apply, conj_trivial, sq_abs]
    rw [h0, h1, h2, h3, h4, h5]
    calc
      x.1 0 * x.1 0 + x.1 1 * x.1 1 + x.1 2 * x.1 2 +
          (Real.sqrt σ * x.2 0) * (Real.sqrt σ * x.2 0) +
          (Real.sqrt σ * x.2 1) * (Real.sqrt σ * x.2 1) +
          (Real.sqrt σ * x.2 2) * (Real.sqrt σ * x.2 2) =
        x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 +
          (Real.sqrt σ * Real.sqrt σ) * (x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2) := by ring
      _ = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + σ * (x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2) := by
        rw [Real.mul_self_sqrt hσ.le]
  exact (sq_eq_sq₀ (norm_nonneg _) (motionNorm_nonneg σ x)).mp hsq

/-- Triangle inequality for `motionNorm` when `0 ≤ σ`. -/
theorem motionNorm_add_le {σ : ℝ} (hσ : 0 ≤ σ) (x y : Motion) :
    motionNorm σ (x + y) ≤ motionNorm σ x + motionNorm σ y := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · simp only [motionNorm_def, zero_mul, add_zero, Real.sqrt_sq (norm_nonneg _), Prod.fst_add]
    exact norm_add_le x.1 y.1
  · rw [← norm_motionLinearEquivSix hpos, ← norm_motionLinearEquivSix hpos,
      ← norm_motionLinearEquivSix hpos, map_add]
    exact norm_add_le _ _

/-- The real motion space `Motion` has dimension `6`. -/
theorem finrank_motion_eq_six : Module.finrank ℝ Motion = 6 := by
  rw [(motionLinearEquivSix 1 zero_lt_one).finrank_eq, finrank_euclideanSpace_fin]

end MotionNorm

/-! ### 2. Motion vector space `Fin n → Motion` and norm `motionVecNorm` -/

section MotionVecNorm

/-- Weighted Euclidean norm `√(∑ i, motionNorm σ (x i) ^ 2)` on `n`-component motion vectors
`x : Fin n → Motion`. -/
@[nolint defsWithUnderscore]
noncomputable def motionVecNorm (σ : ℝ) {n : ℕ} (x : Fin n → Motion) : ℝ :=
  Real.sqrt (∑ i : Fin n, motionNorm σ (x i) ^ 2)

/-- Definitional formula for `motionVecNorm`. -/
theorem motionVecNorm_def (σ : ℝ) {n : ℕ} (x : Fin n → Motion) :
    motionVecNorm σ x = Real.sqrt (∑ i : Fin n, motionNorm σ (x i) ^ 2) := by
  rfl

/-- Explicit `6n`-coordinate expansion of `motionVecNorm` when `0 ≤ σ`. -/
theorem motionVecNorm_eq_coords {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (x : Fin n → Motion) :
    motionVecNorm σ x =
      Real.sqrt (∑ i : Fin n,
        (|(x i).1 0| ^ 2 + |(x i).1 1| ^ 2 + |(x i).1 2| ^ 2 +
          σ * |(x i).2 0| ^ 2 + σ * |(x i).2 1| ^ 2 + σ * |(x i).2 2| ^ 2)) := by
  rw [motionVecNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq_motionNorm hσ, norm_sq_fin_three (x i).1, norm_sq_fin_three (x i).2]
  ring

/-- `motionVecNorm` is nonnegative for all `σ : ℝ` and `x : Fin n → Motion`. -/
theorem motionVecNorm_nonneg (σ : ℝ) {n : ℕ} (x : Fin n → Motion) :
    0 ≤ motionVecNorm σ x := by
  rw [motionVecNorm_def]
  exact Real.sqrt_nonneg _

@[simp, grind =]
theorem motionVecNorm_zero (σ : ℝ) {n : ℕ} :
    motionVecNorm σ (0 : Fin n → Motion) = 0 := by
  simp [motionVecNorm_def]

@[simp, grind =]
theorem motionVecNorm_neg (σ : ℝ) {n : ℕ} (x : Fin n → Motion) :
    motionVecNorm σ (-x) = motionVecNorm σ x := by
  simp [motionVecNorm_def]

/-- Unconditional squared norm identity `motionVecNorm σ x ^ 2 = ∑ i, motionNorm σ (x i) ^ 2`. -/
theorem sq_motionVecNorm_eq_sum (σ : ℝ) {n : ℕ} (x : Fin n → Motion) :
    motionVecNorm σ x ^ 2 = ∑ i : Fin n, motionNorm σ (x i) ^ 2 := by
  rw [motionVecNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared norm expansion `motionVecNorm σ x ^ 2 = ∑ i, (‖(x i).1‖ ^ 2 + σ * ‖(x i).2‖ ^ 2)`
for `0 ≤ σ`. -/
theorem sq_motionVecNorm {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (x : Fin n → Motion) :
    motionVecNorm σ x ^ 2 = ∑ i : Fin n, (‖(x i).1‖ ^ 2 + σ * ‖(x i).2‖ ^ 2) := by
  rw [sq_motionVecNorm_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ sq_motionNorm hσ (x i)

/-- Absolute homogeneity of `motionVecNorm` under scalar multiplication for `0 ≤ σ`. -/
theorem motionVecNorm_smul {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (c : ℝ) (x : Fin n → Motion) :
    motionVecNorm σ (c • x) = |c| * motionVecNorm σ x := by
  have hsq : motionVecNorm σ (c • x) ^ 2 = (|c| * motionVecNorm σ x) ^ 2 := by
    rw [sq_motionVecNorm_eq_sum, mul_pow, sq_abs, sq_motionVecNorm_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, motionNorm_smul hσ, mul_pow, sq_abs]
  exact (sq_eq_sq₀ (motionVecNorm_nonneg σ (c • x))
    (mul_nonneg (abs_nonneg c) (motionVecNorm_nonneg σ x))).mp hsq

/-- For `0 < σ`, `motionVecNorm σ x` vanishes if and only if `x = 0`. -/
theorem motionVecNorm_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (x : Fin n → Motion) :
    motionVecNorm σ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by rw [hx, motionVecNorm_zero]⟩
  have hsum : ∑ i : Fin n, motionNorm σ (x i) ^ 2 = 0 := by
    rw [← sq_motionVecNorm_eq_sum, h0, sq, mul_zero]
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), motionNorm σ (x i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum
  funext i
  exact (motionNorm_eq_zero_iff hσ (x i)).mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))

/-- Linear equivalence realizing the `n`-component motion vector space `Fin n → Motion` as the
`6n`-dimensional Euclidean space `EuclideanSpace ℝ (Fin n × Fin 6)` for `0 < σ`. -/
@[nolint defsWithUnderscore]
noncomputable def motionVecLinearEquiv (σ : ℝ) (hσ : 0 < σ) (n : ℕ) :
    (Fin n → Motion) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin 6) where
  toFun x := WithLp.toLp 2 fun p : Fin n × Fin 6 ↦ motionLinearEquivSix σ hσ (x p.1) p.2
  map_add' x y := by
    ext p
    simp [map_add]
  map_smul' c x := by
    ext p
    simp [map_smul]
  invFun y i := (motionLinearEquivSix σ hσ).symm (WithLp.toLp 2 fun j : Fin 6 ↦ y (i, j))
  left_inv x := by
    funext i
    dsimp only
    have heq : (WithLp.toLp 2 fun j : Fin 6 ↦
        (WithLp.toLp 2 fun p : Fin n × Fin 6 ↦ motionLinearEquivSix σ hσ (x p.1) p.2) (i, j)) =
        motionLinearEquivSix σ hσ (x i) := by
      ext j
      rfl
    rw [heq, LinearEquiv.symm_apply_apply]
  right_inv y := by
    ext ⟨i, j⟩
    simp

@[simp, grind =]
theorem motionVecLinearEquiv_apply (σ : ℝ) (hσ : 0 < σ) {n : ℕ} (x : Fin n → Motion)
    (p : Fin n × Fin 6) :
    motionVecLinearEquiv σ hσ n x p = motionLinearEquivSix σ hσ (x p.1) p.2 := by
  rfl

@[simp, grind =]
theorem motionVecLinearEquiv_symm_apply (σ : ℝ) (hσ : 0 < σ) {n : ℕ}
    (y : EuclideanSpace ℝ (Fin n × Fin 6)) (i : Fin n) :
    (motionVecLinearEquiv σ hσ n).symm y i =
      (motionLinearEquivSix σ hσ).symm (WithLp.toLp 2 fun j : Fin 6 ↦ y (i, j)) := by
  rfl

/-- `motionVecLinearEquiv` pulls the standard Euclidean norm on
`EuclideanSpace ℝ (Fin n × Fin 6)` back to `motionVecNorm σ`. -/
theorem norm_motionVecLinearEquiv {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (x : Fin n → Motion) :
    ‖motionVecLinearEquiv σ hσ n x‖ = motionVecNorm σ x := by
  have hsq : ‖motionVecLinearEquiv σ hσ n x‖ ^ 2 = motionVecNorm σ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type,
      sq_motionVecNorm_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← norm_motionLinearEquivSix hσ (x i), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (motionVecNorm_nonneg σ x)).mp hsq

/-- Triangle inequality for `motionVecNorm` when `0 ≤ σ`, completing the proof that
`motionVecNorm σ` is a norm on `Fin n → Motion` for `0 < σ`. -/
theorem motionVecNorm_add_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (x y : Fin n → Motion) :
    motionVecNorm σ (x + y) ≤ motionVecNorm σ x + motionVecNorm σ y := by
  rcases eq_or_lt_of_le hσ with rfl | hpos
  · let proj : (Fin n → Motion) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin 3) :=
      { toFun := fun z ↦ WithLp.toLp 2 fun p : Fin n × Fin 3 ↦ (z p.1).1 p.2
        map_add' := fun u v ↦ by ext p; simp
        map_smul' := fun c u ↦ by ext p; simp }
    have hnorm : ∀ z : Fin n → Motion, motionVecNorm 0 z = ‖proj z‖ := by
      intro z
      have hsq : motionVecNorm 0 z ^ 2 = ‖proj z‖ ^ 2 := by
        rw [sq_motionVecNorm le_rfl, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [zero_mul, add_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        rfl
      exact (sq_eq_sq₀ (motionVecNorm_nonneg 0 z) (norm_nonneg (proj z))).mp hsq
    rw [hnorm (x + y), hnorm x, hnorm y, map_add]
    exact norm_add_le _ _
  · rw [← norm_motionVecLinearEquiv hpos, ← norm_motionVecLinearEquiv hpos,
      ← norm_motionVecLinearEquiv hpos, map_add]
    exact norm_add_le _ _

/-- The `n`-component motion vector space `Fin n → Motion` has dimension `6 * n`. -/
theorem finrank_motionVec_eq_six_mul (n : ℕ) :
    Module.finrank ℝ (Fin n → Motion) = 6 * n := by
  rw [(motionVecLinearEquiv 1 zero_lt_one n).finrank_eq, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

end MotionVecNorm

end Papers.arxiv_2212_11593
