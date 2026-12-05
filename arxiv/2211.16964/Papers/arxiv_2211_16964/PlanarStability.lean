module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered H\'enon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Planar Quadratic Spectral Radius, Schur–Cohn Stability, and Local Hyperbolic Theory

General two-dimensional spectral and local dynamical stability infrastructure for `C¹` maps on
`EuclideanSpace ℝ (Fin 2)` needed by `arxiv-2211.16964` (*A filtered Hénon map* by Vinícius S.
Borges and Marcio Eisencraft): quadratic characteristic roots and Schur–Cohn criterion, `2 × 2`
matrix spectral radius and Gelfand operator-norm asymptotics, and local exponential stability
(`ρ < 1`) / Lyapunov instability (`ρ > 1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

- Quadratic roots & Schur–Cohn: `quadRootPlus`, `quadRootPlus_def`, `quadRootMinus`,
  `quadRootMinus_def`, `quadSpectralRadius`, `quadSpectralRadius_def`,
  `quadSpectralRadius_nonneg`, `quadRootPlus_add_quadRootMinus`,
  `quadRootPlus_mul_quadRootMinus`, `sub_quadRootPlus_mul_sub_quadRootMinus`,
  `quadSpectralRadius_neg_first`, `norm_quadRootPlus_of_disc_neg`,
  `norm_quadRootMinus_of_disc_neg`, `quadSpectralRadius_disc_neg`, `quadRootPlus_of_disc_nonneg`,
  `quadRootMinus_of_disc_nonneg`, `quadSpectralRadius_lt_one_iff`, `disc_pos_of_eval_one_neg`,
  `one_lt_realRootPlus_of_eval_one_neg`, `one_lt_quadSpectralRadius_of_eval_one_neg`.
- Matrix spectral radius & Gelfand asymptotics: `matrixMaxEigModulus`, `matrixMaxEigModulus_def`,
  `matrixMaxEigModulus_nonneg`, `matrix_charpoly_fin_two`, `matrix_charpoly_fin_two_eq_zero_iff`,
  `mem_spectrum_map_complex_iff`, `exists_pow_opNorm_le_of_matrixMaxEigModulus_lt`,
  `exists_pow_opNorm_le_of_matrixMaxEigModulus_lt_one`,
  `exists_pow_opNorm_lt_half_of_matrixMaxEigModulus_lt_one`, `tendsto_log_opNorm_pow_div`,
  `opNorm_toEuclideanCLM_le_frobenius`.
- Local stability & instability: `IsDiscreteExpStable`, `isDiscreteExpStable_def`,
  `isDiscreteExpStable_iff`, `IsDiscreteLyapunovStable`, `isDiscreteLyapunovStable_def`,
  `isDiscreteLyapunovStable_iff`, `IsDiscreteExpStable.isDiscreteLyapunovStable`,
  `IsDiscreteExpStable.tendsto_iterate`, `isDiscreteExpStable_of_matrixMaxEigModulus_lt_one`,
  `not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus`.

## Source correspondence

Supporting 2D stability and Lyapunov-exponent infrastructure for
`CSF-Vinicius-Marcio-Final.tex` (`arXiv:2211.16964`):
- Section 3.1: eigenvalue-modulus criterion (`λ < 1` vs `λ > 1`) via
  `quadSpectralRadius_lt_one_iff`, `one_lt_quadSpectralRadius_of_eval_one_neg`,
  `isDiscreteExpStable_of_matrixMaxEigModulus_lt_one`, and
  `not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus`.
- Section 3.2: fixed-point tangent-map growth rate
  `tendsto_log_opNorm_pow_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

open Filter
open scoped ENNReal NNReal Topology

/-! ### Section 1: Quadratic polynomial roots and Schur–Cohn stability -/

section QuadraticRoots

/-- The `+`-branch complex root `(-A + √(A² - 4 B)) / 2` of `z² + A z + B = 0`. -/
noncomputable def quadRootPlus (A B : ℝ) : ℂ :=
  (-(A : ℂ) + Complex.sqrt (((A : ℂ) ^ 2 - 4 * (B : ℂ)))) / 2

/-- Definitional unfolding of `quadRootPlus`. -/
theorem quadRootPlus_def (A B : ℝ) :
    quadRootPlus A B = (-(A : ℂ) + Complex.sqrt (((A : ℂ) ^ 2 - 4 * (B : ℂ)))) / 2 := rfl

/-- The `-`-branch complex root `(-A - √(A² - 4 B)) / 2` of `z² + A z + B = 0`. -/
noncomputable def quadRootMinus (A B : ℝ) : ℂ :=
  (-(A : ℂ) - Complex.sqrt (((A : ℂ) ^ 2 - 4 * (B : ℂ)))) / 2

/-- Definitional unfolding of `quadRootMinus`. -/
theorem quadRootMinus_def (A B : ℝ) :
    quadRootMinus A B = (-(A : ℂ) - Complex.sqrt (((A : ℂ) ^ 2 - 4 * (B : ℂ)))) / 2 := rfl

/-- The spectral radius `max ‖λ₊‖ ‖λ₋‖` of the quadratic `z² + A z + B`. -/
noncomputable def quadSpectralRadius (A B : ℝ) : ℝ :=
  max ‖quadRootPlus A B‖ ‖quadRootMinus A B‖

/-- Definitional unfolding of `quadSpectralRadius`. -/
theorem quadSpectralRadius_def (A B : ℝ) :
    quadSpectralRadius A B = max ‖quadRootPlus A B‖ ‖quadRootMinus A B‖ := rfl

/-- `quadSpectralRadius` is nonnegative. -/
theorem quadSpectralRadius_nonneg (A B : ℝ) : 0 ≤ quadSpectralRadius A B :=
  le_max_of_le_left (norm_nonneg _)

/-- Vieta sum identity: the sum of the two roots of `z² + A z + B` is `-A`. -/
@[simp, grind =]
theorem quadRootPlus_add_quadRootMinus (A B : ℝ) :
    quadRootPlus A B + quadRootMinus A B = -(A : ℂ) := by
  rw [quadRootPlus_def, quadRootMinus_def]; ring

/-- Vieta product identity: the product of the two roots of `z² + A z + B` is `B`. -/
@[simp, grind =]
theorem quadRootPlus_mul_quadRootMinus (A B : ℝ) :
    quadRootPlus A B * quadRootMinus A B = (B : ℂ) := by
  rw [quadRootPlus_def, quadRootMinus_def]
  have hsq : Complex.sqrt ((A : ℂ) ^ 2 - 4 * (B : ℂ)) ^ 2 = (A : ℂ) ^ 2 - 4 * (B : ℂ) := by
    rw [Complex.sqrt]; exact Complex.cpow_ofNat_inv_pow _ 2
  linear_combination -hsq / 4

/-- Linear factorization `(z - λ₊) * (z - λ₋) = z² + A z + B`. -/
theorem sub_quadRootPlus_mul_sub_quadRootMinus (A B : ℝ) (z : ℂ) :
    (z - quadRootPlus A B) * (z - quadRootMinus A B) = z ^ 2 + (A : ℂ) * z + (B : ℂ) := by
  linear_combination -z * quadRootPlus_add_quadRootMinus A B + quadRootPlus_mul_quadRootMinus A B

/-- Negating the linear coefficient preserves `quadSpectralRadius`. -/
@[simp]
theorem quadSpectralRadius_neg_first (A B : ℝ) :
    quadSpectralRadius (-A) B = quadSpectralRadius A B := by
  have h1 : quadRootPlus (-A) B = -quadRootMinus A B := by
    rw [quadRootPlus_def, quadRootMinus_def]; simp; ring
  have h2 : quadRootMinus (-A) B = -quadRootPlus A B := by
    rw [quadRootMinus_def, quadRootPlus_def]; simp; ring
  rw [quadSpectralRadius_def, quadSpectralRadius_def, h1, h2, norm_neg, norm_neg, max_comm]

private lemma pos_of_sq_sub_four_mul_lt_zero {A B : ℝ} (h : A ^ 2 - 4 * B < 0) : 0 < B := by
  nlinarith [sq_nonneg A]

private lemma complex_sqrt_ofReal_nonneg {d : ℝ} (hd : 0 ≤ d) :
    Complex.sqrt (d : ℂ) = (Real.sqrt d : ℂ) := by
  open ComplexOrder in
  rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hd), Complex.ofReal_re]

/-- When `A² - 4 B < 0`, the `+`-branch root has modulus `√B`. -/
theorem norm_quadRootPlus_of_disc_neg {A B : ℝ} (h : A ^ 2 - 4 * B < 0) :
    ‖quadRootPlus A B‖ = Real.sqrt B := by
  open ComplexOrder in
  let d : ℝ := 4 * B - A ^ 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hsub : ((A : ℂ) ^ 2 - 4 * (B : ℂ)) = -((d : ℝ) : ℂ) := by dsimp [d]; push_cast; ring
  have hsqrt : Complex.sqrt (((A : ℂ) ^ 2 - 4 * (B : ℂ))) = Complex.I * (Real.sqrt d : ℂ) := by
    rw [hsub, Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr hd.le),
      complex_sqrt_ofReal_nonneg hd.le]
  have hsplit : quadRootPlus A B =
      ((-A / 2 : ℝ) : ℂ) + ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I := by
    rw [quadRootPlus_def, hsqrt]; push_cast; ring
  have hsq : ‖quadRootPlus A B‖ ^ 2 = B := by
    rw [hsplit, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hdsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
    dsimp [d] at hdsq; nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg B)).mp
    (hsq.trans (Real.sq_sqrt (pos_of_sq_sub_four_mul_lt_zero h).le).symm)

/-- When `A² - 4 B < 0`, the `-`-branch root has modulus `√B`. -/
theorem norm_quadRootMinus_of_disc_neg {A B : ℝ} (h : A ^ 2 - 4 * B < 0) :
    ‖quadRootMinus A B‖ = Real.sqrt B := by
  have h1 : quadRootMinus A B = -quadRootPlus (-A) B := by
    rw [quadRootMinus_def, quadRootPlus_def]; simp; ring
  rw [h1, norm_neg]; exact norm_quadRootPlus_of_disc_neg (by linarith [h])

/-- When `A² - 4 B < 0`, `quadSpectralRadius A B = √B`. -/
theorem quadSpectralRadius_disc_neg {A B : ℝ} (h : A ^ 2 - 4 * B < 0) :
    quadSpectralRadius A B = Real.sqrt B := by
  rw [quadSpectralRadius_def, norm_quadRootPlus_of_disc_neg h, norm_quadRootMinus_of_disc_neg h,
    max_self]

/-- When `0 ≤ A² - 4 B`, `quadRootPlus A B` is the real number `(-A + √(A² - 4 B)) / 2`. -/
theorem quadRootPlus_of_disc_nonneg {A B : ℝ} (h : 0 ≤ A ^ 2 - 4 * B) :
    quadRootPlus A B = (((-A + Real.sqrt (A ^ 2 - 4 * B)) / 2 : ℝ) : ℂ) := by
  have hsub : ((A : ℂ) ^ 2 - 4 * (B : ℂ)) = ((A ^ 2 - 4 * B : ℝ) : ℂ) := by push_cast; ring
  rw [quadRootPlus_def, hsub, complex_sqrt_ofReal_nonneg h]; push_cast; ring

/-- When `0 ≤ A² - 4 B`, `quadRootMinus A B` is the real number `(-A - √(A² - 4 B)) / 2`. -/
theorem quadRootMinus_of_disc_nonneg {A B : ℝ} (h : 0 ≤ A ^ 2 - 4 * B) :
    quadRootMinus A B = (((-A - Real.sqrt (A ^ 2 - 4 * B)) / 2 : ℝ) : ℂ) := by
  have hsub : ((A : ℂ) ^ 2 - 4 * (B : ℂ)) = ((A ^ 2 - 4 * B : ℝ) : ℂ) := by push_cast; ring
  rw [quadRootMinus_def, hsub, complex_sqrt_ofReal_nonneg h]; push_cast; ring

/-- **Schur–Cohn criterion**: both roots of `z² + A z + B` lie strictly inside the unit disk if
and only if `1 + A + B > 0`, `1 - A + B > 0`, and `B < 1`. -/
theorem quadSpectralRadius_lt_one_iff (A B : ℝ) :
    quadSpectralRadius A B < 1 ↔ 1 + A + B > 0 ∧ 1 - A + B > 0 ∧ B < 1 := by
  by_cases hdisc : A ^ 2 - 4 * B < 0
  · have hB := pos_of_sq_sub_four_mul_lt_zero hdisc
    rw [quadSpectralRadius_disc_neg hdisc, Real.sqrt_lt' one_pos, one_pow]
    exact ⟨fun hB1 ↦ ⟨by nlinarith [sq_nonneg (A + 2)], by nlinarith [sq_nonneg (A - 2)], hB1⟩,
      fun h ↦ h.2.2⟩
  · have hnd : 0 ≤ A ^ 2 - 4 * B := not_lt.mp hdisc
    let s : ℝ := Real.sqrt (A ^ 2 - 4 * B)
    let r₁ : ℝ := (-A + s) / 2
    let r₂ : ℝ := (-A - s) / 2
    have hs_sq : s ^ 2 = A ^ 2 - 4 * B := Real.sq_sqrt hnd
    have hr_le : r₂ ≤ r₁ := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg (A ^ 2 - 4 * B)]
    have hsum : r₁ + r₂ = -A := by dsimp [r₁, r₂]; ring
    have hmul : r₁ * r₂ = B := by dsimp [r₁, r₂]; nlinarith
    have hrad : quadSpectralRadius A B = max |r₁| |r₂| := by
      rw [quadSpectralRadius_def, quadRootPlus_of_disc_nonneg hnd,
        quadRootMinus_of_disc_nonneg hnd, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hrad, max_lt_iff, abs_lt, abs_lt]
    constructor
    · rintro ⟨⟨_, hr1⟩, ⟨hr2, _⟩⟩
      have h1 : 1 + A + B = (1 - r₁) * (1 - r₂) := by nlinarith [hsum, hmul]
      have h2 : 1 - A + B = (1 + r₁) * (1 + r₂) := by nlinarith [hsum, hmul]
      have h3 : 1 - B = ((1 - r₁) * (1 + r₂) + (1 + r₁) * (1 - r₂)) / 2 := by nlinarith [hmul]
      exact ⟨h1 ▸ mul_pos (by linarith) (by linarith), h2 ▸ mul_pos (by linarith) (by linarith),
        by have : 0 < 1 - B := by rw [h3]; nlinarith
           linarith⟩
    · rintro ⟨h1, h2, hB⟩
      have hs1 : s < 2 + A := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 + A)]; exact Real.sqrt_lt_sqrt hnd (by nlinarith)
      have hs2 : s < 2 - A := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 - A)]; exact Real.sqrt_lt_sqrt hnd (by nlinarith)
      have hr1_lt : r₁ < 1 := by dsimp [r₁]; linarith
      have hr2_gt : -1 < r₂ := by dsimp [r₂]; linarith
      exact ⟨⟨hr2_gt.trans_le hr_le, hr1_lt⟩, ⟨hr2_gt, hr_le.trans_lt hr1_lt⟩⟩

/-- If `1 + A + B < 0`, the quadratic discriminant `A² - 4 B` is strictly positive. -/
theorem disc_pos_of_eval_one_neg {A B : ℝ} (h : 1 + A + B < 0) : 0 < A ^ 2 - 4 * B := by
  nlinarith [sq_nonneg (A + 2)]

/-- If `1 + A + B < 0`, the larger real root `(-A + √(A² - 4 B)) / 2` exceeds `1`. -/
theorem one_lt_realRootPlus_of_eval_one_neg {A B : ℝ} (h : 1 + A + B < 0) :
    1 < (-A + Real.sqrt (A ^ 2 - 4 * B)) / 2 := by
  have hdisc := disc_pos_of_eval_one_neg h
  suffices hlt : 2 + A < Real.sqrt (A ^ 2 - 4 * B) by linarith
  by_cases ha : 2 + A ≤ 0
  · exact ha.trans_lt (Real.sqrt_pos.mpr hdisc)
  · rw [← Real.sqrt_sq (not_le.mp ha).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- **Positive-discriminant instability criterion**: if `1 + A + B < 0`, then
`1 < quadSpectralRadius A B`. -/
theorem one_lt_quadSpectralRadius_of_eval_one_neg {A B : ℝ} (h : 1 + A + B < 0) :
    1 < quadSpectralRadius A B := by
  have hnorm : 1 < ‖quadRootPlus A B‖ := by
    rw [quadRootPlus_of_disc_nonneg (disc_pos_of_eval_one_neg h).le, Complex.norm_real,
      Real.norm_eq_abs]
    exact (one_lt_realRootPlus_of_eval_one_neg h).trans_le (le_abs_self _)
  exact lt_max_of_lt_left hnorm

end QuadraticRoots

/-! ### Section 2: `2 × 2` Real Matrix Spectral Radius and Operator Norm Asymptotics -/

section MatrixSpectral

open scoped Matrix.Norms.L2Operator

/-- Maximum modulus of the complex eigenvalues of a `2 × 2` real matrix `M`. -/
noncomputable def matrixMaxEigModulus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  quadSpectralRadius (-M.trace) M.det

/-- Definitional unfolding of `matrixMaxEigModulus`. -/
theorem matrixMaxEigModulus_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixMaxEigModulus M = quadSpectralRadius (-M.trace) M.det := rfl

/-- `matrixMaxEigModulus` is nonnegative. -/
theorem matrixMaxEigModulus_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ matrixMaxEigModulus M :=
  quadSpectralRadius_nonneg (-M.trace) M.det

/-- Explicit `2 × 2` characteristic polynomial determinant over `ℂ`. -/
theorem matrix_charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map (algebraMap ℝ ℂ)).det =
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.map_apply, Complex.coe_algebraMap]
  norm_num; ring

/-- The characteristic determinant of a `2 × 2` real matrix vanishes at `z : ℂ` iff `z` is one of
the quadratic roots `quadRootPlus (-M.trace) M.det` or `quadRootMinus (-M.trace) M.det`. -/
theorem matrix_charpoly_fin_two_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map (algebraMap ℝ ℂ)).det = 0 ↔
      z = quadRootPlus (-M.trace) M.det ∨ z = quadRootMinus (-M.trace) M.det := by
  rw [matrix_charpoly_fin_two]
  have hfac : z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) =
      (z - quadRootPlus (-M.trace) M.det) * (z - quadRootMinus (-M.trace) M.det) := by
    rw [sub_quadRootPlus_mul_sub_quadRootMinus]; push_cast; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The complex spectrum of `M.map (algebraMap ℝ ℂ)` consists precisely of the two quadratic
roots `quadRootPlus (-M.trace) M.det` and `quadRootMinus (-M.trace) M.det`. -/
theorem mem_spectrum_map_complex_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      z = quadRootPlus (-M.trace) M.det ∨ z = quadRootMinus (-M.trace) M.det := by
  rw [← matrix_charpoly_fin_two_eq_zero_iff M z, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

private lemma l2_opNorm_map_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖A.map (algebraMap ℝ ℂ)‖ = ‖A‖ := by
  let Aℂ := A.map (algebraMap ℝ ℂ)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let Tℂ := Matrix.toEuclideanCLM (𝕜 := ℂ) Aℂ
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine le_antisymm ?_ ?_
  · refine Tℂ.opNorm_le_bound (norm_nonneg T) fun z ↦ ?_
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z i).re)
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z i).im)
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      simp [x, y, sq]
    have hTz : ‖Tℂ z‖ ^ 2 = ‖T x‖ ^ 2 + ‖T y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp : (Tℂ z) i = ((T x i : ℝ) : ℂ) + ((T y i : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;>
          simp [Tℂ, T, Aℂ, x, y, Matrix.mulVec, dotProduct, Complex.mul_re, Complex.mul_im]
      rw [hcomp, Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hbound : ‖Tℂ z‖ ^ 2 ≤ (‖T‖ * ‖z‖) ^ 2 := by
      calc ‖Tℂ z‖ ^ 2 = ‖T x‖ ^ 2 + ‖T y‖ ^ 2 := hTz
        _ ≤ (‖T‖ * ‖x‖) ^ 2 + (‖T‖ * ‖y‖) ^ 2 := by
          gcongr; · exact T.le_opNorm x
          · exact T.le_opNorm y
        _ = ‖T‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ = (‖T‖ * ‖z‖) ^ 2 := by rw [← hz]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hbound
  · refine T.opNorm_le_bound (norm_nonneg Tℂ) fun x ↦ ?_
    let xℂ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ (x i : ℂ))
    have hx : ‖xℂ‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [xℂ, Complex.norm_real]
    have hTx : ‖T x‖ = ‖Tℂ xℂ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp : (Tℂ xℂ) i = ((T x i : ℝ) : ℂ) := by
        simp [Tℂ, T, Aℂ, xℂ, Matrix.mulVec, dotProduct]
      rw [hcomp, Complex.norm_real]
    rw [hTx, ← hx]; exact Tℂ.le_opNorm xℂ

private lemma gelfandRadius_map_complex (M : Matrix (Fin 2) (Fin 2) ℝ) :
    gelfandRadius (M.map (algebraMap ℝ ℂ)) = matrixMaxEigModulus M := by
  let Mℂ := M.map (algebraMap ℝ ℂ)
  have hspec_eq : spectralRadius ℂ Mℂ = ENNReal.ofReal (matrixMaxEigModulus M) := by
    rw [spectralRadius_eq_of_unital Mℂ]
    have hsup : (⨆ z ∈ spectrum ℂ Mℂ, (‖z‖₊ : ℝ≥0∞)) =
        max (‖quadRootPlus (-M.trace) M.det‖₊ : ℝ≥0∞)
          (‖quadRootMinus (-M.trace) M.det‖₊ : ℝ≥0∞) := by
      apply le_antisymm
      · refine iSup₂_le fun z hz ↦ ?_
        rcases (mem_spectrum_map_complex_iff M z).mp hz with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact max_le
          (le_iSup₂_of_le (quadRootPlus (-M.trace) M.det)
            ((mem_spectrum_map_complex_iff M _).mpr (Or.inl rfl)) le_rfl)
          (le_iSup₂_of_le (quadRootMinus (-M.trace) M.det)
            ((mem_spectrum_map_complex_iff M _).mpr (Or.inr rfl)) le_rfl)
    rw [hsup, matrixMaxEigModulus_def, quadSpectralRadius_def, ENNReal.ofReal_max,
      ENNReal.ofReal_eq_coe_nnreal, ENNReal.ofReal_eq_coe_nnreal]
    rfl
  have hg := spectrum.spectralRadius_eq_gelfandRadius Mℂ
  rw [hspec_eq] at hg
  exact ((ENNReal.ofReal_eq_ofReal_iff (matrixMaxEigModulus_nonneg M)
    (gelfandRadius_nonneg Mℂ)).mp hg).symm

private lemma opNorm_pow_toEuclideanCLM_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ = ‖(M.map (algebraMap ℝ ℂ)) ^ n‖ := by
  have hpow : (Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ n) :=
    (map_pow (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)) M n).symm
  have hmap : (M ^ n).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ)) ^ n :=
    map_pow ((algebraMap ℝ ℂ).mapMatrix) M n
  rw [hpow, Matrix.l2_opNorm_toEuclideanCLM, ← hmap, l2_opNorm_map_complex]

/-- For `M : Matrix (Fin 2) (Fin 2) ℝ`, if `matrixMaxEigModulus M < r`, there exists `C ≥ 1`
such that `‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ ≤ C * r ^ n` for all `n : ℕ`. -/
theorem exists_pow_opNorm_le_of_matrixMaxEigModulus_lt {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (hr : matrixMaxEigModulus M < r) :
    ∃ C ≥ 1, ∀ n : ℕ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ ≤ C * r ^ n := by
  have hr0 : 0 < r := (matrixMaxEigModulus_nonneg M).trans_lt hr
  have hg : gelfandRadius (M.map (algebraMap ℝ ℂ)) < r := by rwa [gelfandRadius_map_complex]
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (M.map (algebraMap ℝ ℂ)) hg
  refine ⟨max C 1, le_max_right C 1, fun n ↦ ?_⟩
  rw [opNorm_pow_toEuclideanCLM_eq]
  exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hr0.le n))

/-- Power operator norm decay when `matrixMaxEigModulus M < 1`: there exist `C ≥ 1` and
`0 ≤ r < 1` such that `‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ ≤ C * r ^ n` for all `n : ℕ`. -/
theorem exists_pow_opNorm_le_of_matrixMaxEigModulus_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : matrixMaxEigModulus M < 1) :
    ∃ C ≥ 1, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n : ℕ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ ≤ C * r ^ n := by
  let r : ℝ := (matrixMaxEigModulus M + 1) / 2
  obtain ⟨C, hC1, hC⟩ := exists_pow_opNorm_le_of_matrixMaxEigModulus_lt
    (by dsimp [r]; linarith : matrixMaxEigModulus M < r)
  exact ⟨C, hC1, r, by dsimp [r]; linarith [matrixMaxEigModulus_nonneg M],
    by dsimp [r]; linarith, hC⟩

/-- When `matrixMaxEigModulus M < 1`, some positive iterate of `Matrix.toEuclideanCLM (𝕜 := ℝ) M`
has operator norm strictly less than `1 / 2`. -/
theorem exists_pow_opNorm_lt_half_of_matrixMaxEigModulus_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : matrixMaxEigModulus M < 1) :
    ∃ k : ℕ, 0 < k ∧ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ k‖ < 1 / 2 := by
  obtain ⟨C, _, r, hr0, hr1, hC⟩ := exists_pow_opNorm_le_of_matrixMaxEigModulus_lt_one hM
  have hlim : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  have hev : ∀ᶠ k : ℕ in atTop, C * r ^ k < 1 / 2 := hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨k, hk, hk0⟩ := (hev.and (eventually_ge_atTop 1)).exists
  exact ⟨k, hk0, (hC k).trans_lt hk⟩

/-- **Gelfand spectral radius limit**: when `0 < matrixMaxEigModulus M`, the exponential growth
rate `Real.log ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ / n` converges to
`Real.log (matrixMaxEigModulus M)`. -/
theorem tendsto_log_opNorm_pow_div {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : 0 < matrixMaxEigModulus M) :
    Tendsto (fun n : ℕ ↦ Real.log ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M) ^ n‖ / (n : ℝ))
      atTop (𝓝 (Real.log (matrixMaxEigModulus M))) := by
  have hg := tendsto_gelfandRadius (M.map (algebraMap ℝ ℂ))
  rw [gelfandRadius_map_complex] at hg
  have hg_log : Tendsto (fun n : ℕ ↦ Real.log (‖(M.map (algebraMap ℝ ℂ)) ^ n‖ ^ (n : ℝ)⁻¹))
      atTop (𝓝 (Real.log (matrixMaxEigModulus M))) :=
    (Real.continuousAt_log hM.ne').tendsto.comp hg
  refine hg_log.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle : gelfandRadius (M.map (algebraMap ℝ ℂ)) ^ n ≤ ‖(M.map (algebraMap ℝ ℂ)) ^ n‖ :=
    gelfandRadius_pow_le_norm_pow _ (Nat.pos_iff_ne_zero.mp hn)
  rw [gelfandRadius_map_complex] at hle
  rw [opNorm_pow_toEuclideanCLM_eq, Real.log_rpow ((pow_pos hM n).trans_le hle), inv_mul_eq_div]

/-- Frobenius norm upper bound on the Euclidean operator norm of a `2 × 2` real matrix. -/
theorem opNorm_toEuclideanCLM_le_frobenius (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, M i j ^ 2) := by
  let F := Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, M i j ^ 2)
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) M).opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
  have hFsq : F ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, M i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤ (F * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow (i : Fin 2) : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M x) i‖ ^ 2 ≤
        (∑ j : Fin 2, M i j ^ 2) * ‖x‖ ^ 2 := by
      have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) i = ∑ j : Fin 2, M i j * x j := by
        simp [Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, sq_abs, hcomp]
      refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2)) (M i) x).trans_eq ?_
      congr 1; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    calc ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) M x) i‖ ^ 2
        ≤ ∑ i : Fin 2, (∑ j : Fin 2, M i j ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin 2, ∑ j : Fin 2, M i j ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (F * ‖x‖) ^ 2 := by rw [mul_pow, hFsq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

end MatrixSpectral

/-! ### Section 3: Local exponential stability and Lyapunov instability in `ℝ²` -/

section PlanarStability

/-- Local discrete exponential stability of `F` at a fixed point `p : EuclideanSpace ℝ (Fin 2)`. -/
def IsDiscreteExpStable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  F p = p ∧ ∃ δ > 0, ∃ C ≥ 1, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
    ∀ x ∈ Metric.ball p δ, ∀ n : ℕ, ‖F^[n] x - p‖ ≤ C * r ^ n * ‖x - p‖

/-- Definitional unfolding of `IsDiscreteExpStable`. -/
theorem isDiscreteExpStable_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsDiscreteExpStable F p =
      (F p = p ∧ ∃ δ > 0, ∃ C ≥ 1, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        ∀ x ∈ Metric.ball p δ, ∀ n : ℕ, ‖F^[n] x - p‖ ≤ C * r ^ n * ‖x - p‖) := rfl

/-- Characterization of `IsDiscreteExpStable`. -/
@[simp, grind =]
theorem isDiscreteExpStable_iff (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsDiscreteExpStable F p ↔
      F p = p ∧ ∃ δ > 0, ∃ C ≥ 1, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
        ∀ x ∈ Metric.ball p δ, ∀ n : ℕ, ‖F^[n] x - p‖ ≤ C * r ^ n * ‖x - p‖ := Iff.rfl

/-- Discrete Lyapunov stability of `F` at a fixed point `p : EuclideanSpace ℝ (Fin 2)`. -/
def IsDiscreteLyapunovStable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  F p = p ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball p δ, ∀ n : ℕ, ‖F^[n] x - p‖ < ε

/-- Definitional unfolding of `IsDiscreteLyapunovStable`. -/
theorem isDiscreteLyapunovStable_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsDiscreteLyapunovStable F p =
      (F p = p ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball p δ, ∀ n : ℕ, ‖F^[n] x - p‖ < ε) := rfl

/-- Characterization of `IsDiscreteLyapunovStable`. -/
@[simp, grind =]
theorem isDiscreteLyapunovStable_iff (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsDiscreteLyapunovStable F p ↔
      F p = p ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball p δ, ∀ n : ℕ, ‖F^[n] x - p‖ < ε := Iff.rfl

/-- Local discrete exponential stability implies discrete Lyapunov stability. -/
theorem IsDiscreteExpStable.isDiscreteLyapunovStable
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (h : IsDiscreteExpStable F p) : IsDiscreteLyapunovStable F p := by
  rcases h with ⟨hp, δ, hδ, C, hC, r, hr0, hr1, hbound⟩
  have hC0 : 0 < C := by linarith
  refine ⟨hp, fun ε hε ↦ ⟨min δ (ε / C), lt_min hδ (div_pos hε hC0), fun x hx n ↦ ?_⟩⟩
  have hxδ : x ∈ Metric.ball p δ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  have hxC : ‖x - p‖ < ε / C := by
    simpa [Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
  calc ‖F^[n] x - p‖ ≤ C * r ^ n * ‖x - p‖ := hbound x hxδ n
    _ ≤ C * 1 * ‖x - p‖ := by gcongr; exact pow_le_one₀ hr0 hr1.le
    _ < C * (ε / C) := by nlinarith
    _ = ε := mul_div_cancel₀ ε hC0.ne'

/-- Orbits starting sufficiently close to a locally exponentially stable fixed point converge to
it. -/
theorem IsDiscreteExpStable.tendsto_iterate
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (h : IsDiscreteExpStable F p) :
    ∃ δ > 0, ∀ x ∈ Metric.ball p δ, Tendsto (fun n : ℕ ↦ F^[n] x) atTop (𝓝 p) := by
  rcases h with ⟨_, δ, hδ, C, _, r, hr0, hr1, hbound⟩
  refine ⟨δ, hδ, fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n * ‖x - p‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C).mul_const ‖x - p‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) (fun n ↦ hbound x hx n)

private lemma exists_adapted_norm_of_matrixMaxEigModulus_lt_one
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : matrixMaxEigModulus A < 1) :
    ∃ (N : EuclideanSpace ℝ (Fin 2) → ℝ) (c₁ c₂ r : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < r ∧ r < 1 ∧
      (∀ u, c₁ * ‖u‖ ≤ N u) ∧ (∀ u, N u ≤ c₂ * ‖u‖) ∧
      (∀ u v, N (u + v) ≤ N u + N v) ∧ (∀ u, N (-u) = N u) ∧
      (∀ u, N ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) u) ≤ r * N u) := by
  let S := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let r₀ : ℝ := (matrixMaxEigModulus A + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [matrixMaxEigModulus_nonneg A]
  let r₁ : ℝ := (r₀ + 1) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁, r₀]; linarith [matrixMaxEigModulus_nonneg A]
  have hr₁_lt : r₁ < 1 := by dsimp [r₁, r₀]; linarith
  obtain ⟨C, _, hC⟩ := exists_pow_opNorm_le_of_matrixMaxEigModulus_lt
    (by dsimp [r₀]; linarith [matrixMaxEigModulus_nonneg A] : matrixMaxEigModulus A < r₀)
  have hratio : Tendsto (fun k : ℕ ↦ C * (r₀ / r₁) ^ k) atTop (𝓝 0) := by
    have h01 : r₀ / r₁ < 1 := (div_lt_one hr₁_pos).mpr (by dsimp [r₁, r₀]; linarith)
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hr₀_pos hr₁_pos).le h01).const_mul C
  obtain ⟨k, hk_lt, hk1⟩ := ((hratio.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  have hSk : ‖S ^ k‖ ≤ r₁ ^ k := by
    have h2 : r₀ ^ k = (r₀ / r₁) ^ k * r₁ ^ k := by
      calc r₀ ^ k = (r₀ / r₁ * r₁) ^ k := by rw [div_mul_cancel₀ _ hr₁_pos.ne']
        _ = (r₀ / r₁) ^ k * r₁ ^ k := mul_pow _ _ _
    calc ‖S ^ k‖ ≤ (C * (r₀ / r₁) ^ k) * r₁ ^ k := by simpa [mul_assoc] using h2 ▸ hC k
      _ ≤ 1 * r₁ ^ k := mul_le_mul_of_nonneg_right hk_lt.le (pow_nonneg hr₁_pos.le k)
      _ = r₁ ^ k := one_mul _
  let N : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u ↦ ∑ j ∈ Finset.range k, r₁ ^ (k - 1 - j) * ‖(S ^ j) u‖
  let c₁ : ℝ := r₁ ^ (k - 1)
  let c₂ : ℝ := ∑ j ∈ Finset.range k, r₁ ^ (k - 1 - j) * ‖S ^ j‖
  have hc₁ : 0 < c₁ := pow_pos hr₁_pos _
  have hc₂ : 0 < c₂ := by
    have hterm : r₁ ^ (k - 1) * ‖(S ^ 0 : _ →L[ℝ] _)‖ ≤ c₂ := by
      simpa [c₂] using Finset.single_le_sum (f := fun j ↦ r₁ ^ (k - 1 - j) * ‖S ^ j‖)
        (fun j _ ↦ mul_nonneg (pow_nonneg hr₁_pos.le _) (norm_nonneg _)) (Finset.mem_range.mpr hk1)
    exact (by simpa [pow_zero] using pow_pos hr₁_pos (k - 1) :
      (0 : ℝ) < r₁ ^ (k - 1) * ‖(S ^ 0 : _ →L[ℝ] _)‖).trans_le hterm
  refine ⟨N, c₁, c₂, r₁, hc₁, hc₂, hr₁_pos, hr₁_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simpa [c₁] using Finset.single_le_sum (f := fun j ↦ r₁ ^ (k - 1 - j) * ‖(S ^ j) u‖)
      (fun j _ ↦ mul_nonneg (pow_nonneg hr₁_pos.le _) (norm_nonneg _)) (Finset.mem_range.mpr hk1)
  · intro u
    calc N u ≤ ∑ j ∈ Finset.range k, r₁ ^ (k - 1 - j) * (‖S ^ j‖ * ‖u‖) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ((S ^ j).le_opNorm u)
          (pow_nonneg hr₁_pos.le _)
      _ = c₂ * ‖u‖ := by
        simp only [c₂, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro u v; dsimp [N]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [map_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hr₁_pos.le _)
  · intro u; simp [N]
  · intro u; change N (S u) ≤ r₁ * N u
    have hstep (j : ℕ) : (S ^ j) (S u) = (S ^ (j + 1)) u := by rw [pow_succ]; rfl
    dsimp [N]; simp_rw [hstep]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hsplit : ∑ j ∈ Finset.range k, r₁ ^ (k - 1 - j) * ‖(S ^ (j + 1)) u‖ =
        (∑ j ∈ Finset.range (k - 1), r₁ ^ (k - 1 - j) * ‖(S ^ (j + 1)) u‖) + ‖(S ^ k) u‖ := by
      conv_lhs => rw [hk_eq, Finset.sum_range_succ]; simp [← hk_eq]
    have hlast : ‖(S ^ k) u‖ ≤ r₁ * (r₁ ^ (k - 1) * ‖(S ^ 0) u‖) := by
      have hu0 : (S ^ 0) u = u := rfl
      rw [hu0, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
      exact ((S ^ k).le_opNorm u).trans (mul_le_mul_of_nonneg_right hSk (norm_nonneg u))
    have hshift : ∑ j ∈ Finset.range (k - 1), r₁ ^ (k - 1 - j) * ‖(S ^ (j + 1)) u‖ =
        r₁ * ∑ m ∈ Finset.Ico 1 k, r₁ ^ (k - 1 - m) * ‖(S ^ m) u‖ := by
      rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      rw [add_comm 1 j, ← mul_assoc, ← pow_succ']; congr 2; omega
    have hfront : ∑ m ∈ Finset.range k, r₁ ^ (k - 1 - m) * ‖(S ^ m) u‖ =
        r₁ ^ (k - 1) * ‖(S ^ 0) u‖ + ∑ m ∈ Finset.Ico 1 k, r₁ ^ (k - 1 - m) * ‖(S ^ m) u‖ := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk1, Nat.sub_zero]
    rw [hsplit, hshift, hfront]; linarith

/-- Local discrete exponential stability at a fixed point `p` whose Jacobian matrix `M` has
spectral radius strictly less than `1`. -/
theorem isDiscreteExpStable_of_matrixMaxEigModulus_lt_one
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : F p = p)
    (hfd : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) M) p)
    (hspec : matrixMaxEigModulus M < 1) :
    IsDiscreteExpStable F p := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  obtain ⟨N, c₁, c₂, r₁, hc₁, hc₂, _, hr₁_lt, hlow, hupp, hadd, _, hstep⟩ :=
    exists_adapted_norm_of_matrixMaxEigModulus_lt_one M hspec
  let ε : ℝ := (1 - r₁) * c₁ / (2 * c₂)
  have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hr₁_lt) hc₁) (mul_pos two_pos hc₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hfd.isLittleO.bound hε)
  let r : ℝ := (r₁ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hstep_r : ∀ y ∈ Metric.ball p δ, N (F y - p) ≤ r * N (y - p) := fun y hy ↦ by
    have hsplit : F y - p = T (y - p) + (F y - F p - T (y - p)) := by rw [hp]; abel
    calc N (F y - p) ≤ N (T (y - p)) + N (F y - F p - T (y - p)) := by rw [hsplit]; exact hadd _ _
      _ ≤ r₁ * N (y - p) + c₂ * ‖F y - F p - T (y - p)‖ := add_le_add (hstep _) (hupp _)
      _ ≤ r₁ * N (y - p) + c₂ * (ε * (N (y - p) / c₁)) := by
          gcongr; exact (hball hy).trans (mul_le_mul_of_nonneg_left
            ((le_div_iff₀' hc₁).mpr (hlow _)) hε.le)
      _ = r * N (y - p) := by dsimp [ε, r]; field_simp [hc₁.ne', hc₂.ne']; ring
  let δ' : ℝ := c₁ / (2 * c₂) * δ
  have hC_ge : 1 ≤ c₂ / c₁ := (le_div_iff₀ hc₁).mpr <| by
    let e := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    simpa [he] using (hlow e).trans (hupp e)
  refine ⟨hp, δ', mul_pos (div_pos hc₁ (mul_pos two_pos hc₂)) hδ, c₂ / c₁, hC_ge, r, hr0, hr1,
    fun x hx n ↦ ?_⟩
  have hNx : N (x - p) < c₁ * δ := by
    calc N (x - p) ≤ c₂ * ‖x - p‖ := hupp _
      _ < c₂ * δ' := mul_lt_mul_of_pos_left (by simpa [Metric.mem_ball, dist_eq_norm] using hx) hc₂
      _ = c₁ / 2 * δ := by dsimp [δ']; field_simp [hc₂.ne']
      _ < c₁ * δ := by linarith [mul_pos hc₁ hδ]
  have hind : ∀ m : ℕ, F^[m] x ∈ Metric.ball p δ ∧ N (F^[m] x - p) ≤ r ^ m * N (x - p) := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨Metric.mem_ball.mpr ?_, by simp⟩
      rw [dist_eq_norm]; exact (mul_lt_mul_iff_right₀ hc₁).mp ((hlow _).trans_lt hNx)
    | succ m ih =>
      have hm1_N : N (F^[m + 1] x - p) ≤ r ^ (m + 1) * N (x - p) := by
        rw [Function.iterate_succ_apply']
        calc N (F (F^[m] x) - p) ≤ r * N (F^[m] x - p) := hstep_r _ ih.1
          _ ≤ r * (r ^ m * N (x - p)) := mul_le_mul_of_nonneg_left ih.2 hr0
          _ = r ^ (m + 1) * N (x - p) := by rw [pow_succ', mul_assoc]
      have hm1_lt : N (F^[m + 1] x - p) < c₁ * δ := by
        have hNx0 : 0 ≤ N (x - p) := (mul_nonneg hc₁.le (norm_nonneg _)).trans (hlow _)
        calc N (F^[m + 1] x - p) ≤ r ^ (m + 1) * N (x - p) := hm1_N
          _ ≤ 1 * N (x - p) := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) hNx0
          _ < c₁ * δ := by linarith
      refine ⟨Metric.mem_ball.mpr ?_, hm1_N⟩
      rw [dist_eq_norm]; exact (mul_lt_mul_iff_right₀ hc₁).mp ((hlow _).trans_lt hm1_lt)
  calc ‖F^[n] x - p‖ ≤ N (F^[n] x - p) / c₁ := (le_div_iff₀' hc₁).mpr (hlow _)
    _ ≤ (r ^ n * (c₂ * ‖x - p‖)) / c₁ := div_le_div_of_nonneg_right
        ((hind n).2.trans (mul_le_mul_of_nonneg_left (hupp _) (pow_nonneg hr0 n))) hc₁.le
    _ = (c₂ / c₁) * r ^ n * ‖x - p‖ := by ring

private lemma not_forall_pow_mul_le {γ c B : ℝ} (hγ : 1 < γ) (hc : 0 < c)
    (h : ∀ n : ℕ, γ ^ n * c ≤ B) : False := by
  obtain ⟨n, hn⟩ :=
    (((tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hc).eventually_gt_atTop B).exists
  exact absurd (h n) (not_le.mpr hn)

private lemma inv_matrixMaxEigModulus_lt_one_of_both_gt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : 1 < ‖quadRootPlus (-M.trace) M.det‖)
    (h2 : 1 < ‖quadRootMinus (-M.trace) M.det‖) :
    M.det ≠ 0 ∧ matrixMaxEigModulus M⁻¹ < 1 := by
  have hprod : (M.det : ℂ) = quadRootPlus (-M.trace) M.det * quadRootMinus (-M.trace) M.det := by
    rw [quadRootPlus_mul_quadRootMinus]
  have hne1 : quadRootPlus (-M.trace) M.det ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at h1; linarith
  have hne2 : quadRootMinus (-M.trace) M.det ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at h2; linarith
  have hdet : M.det ≠ 0 := fun hd ↦ (hprod ▸ mul_ne_zero hne1 hne2) (by simp [hd])
  refine ⟨hdet, ?_⟩
  have hinv_root (z : ℂ) (hz : z = quadRootPlus (-M⁻¹.trace) M⁻¹.det ∨
      z = quadRootMinus (-M⁻¹.trace) M⁻¹.det) : ‖z‖ < 1 := by
    have hpoly : z ^ 2 - (M⁻¹.trace : ℂ) * z + (M⁻¹.det : ℂ) = 0 := by
      rw [← matrix_charpoly_fin_two]; exact (matrix_charpoly_fin_two_eq_zero_iff M⁻¹ z).mpr hz
    have htr_adj : M.adjugate.trace = M.trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two]; simp [add_comm]
    have hinv_trace : M⁻¹.trace = M.trace / M.det := by
      rw [Matrix.inv_def, Matrix.trace_smul, smul_eq_mul, Ring.inverse_eq_inv, htr_adj,
        div_eq_inv_mul]
    have hinv_det : M⁻¹.det = M.det⁻¹ := by simp [Matrix.det_nonsing_inv]
    have hz0 : z ≠ 0 := fun hzz ↦ by rw [hzz, hinv_det] at hpoly; simp [hdet] at hpoly
    have hMpoly : (z⁻¹) ^ 2 - (M.trace : ℂ) * z⁻¹ + (M.det : ℂ) = 0 := by
      rw [show (z⁻¹) ^ 2 - (M.trace : ℂ) * z⁻¹ + (M.det : ℂ) =
          (M.det : ℂ) * (z⁻¹) ^ 2 * (z ^ 2 - (M⁻¹.trace : ℂ) * z + (M⁻¹.det : ℂ)) by
        rw [hinv_trace, hinv_det]; push_cast; field_simp [hz0, hdet]; ring, hpoly, mul_zero]
    have hroot : z⁻¹ = quadRootPlus (-M.trace) M.det ∨
        z⁻¹ = quadRootMinus (-M.trace) M.det := by
      rw [← matrix_charpoly_fin_two_eq_zero_iff M z⁻¹, matrix_charpoly_fin_two]; exact hMpoly
    have hinv_norm : 1 < ‖z‖⁻¹ := by rw [← norm_inv]; rcases hroot with hr | hr <;> rwa [hr]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mp hinv_norm
  rw [matrixMaxEigModulus_def, quadSpectralRadius_def, max_lt_iff]
  exact ⟨hinv_root _ (Or.inl rfl), hinv_root _ (Or.inr rfl)⟩

private lemma unstable_of_inv_matrixMaxEigModulus_lt_one
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : F p = p) (hfd : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) M) p)
    (hdet : M.det ≠ 0) (hinv : matrixMaxEigModulus M⁻¹ < 1) :
    ¬ IsDiscreteLyapunovStable F p := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let Tinv := Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  have hTinv : ∀ v, Tinv (T v) = v := fun v ↦ by
    have hmul : Tinv * T = 1 := by
      dsimp [Tinv, T]
      rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), map_one]
    change (Tinv * T) v = v; rw [hmul]; rfl
  obtain ⟨N, c₁, c₂, r, hc₁, hc₂, hr0, hr1, hlow, hupp, hadd, hneg, hstep⟩ :=
    exists_adapted_norm_of_matrixMaxEigModulus_lt_one M⁻¹ hinv
  have hT_expand : ∀ v, r⁻¹ * N v ≤ N (T v) := fun v ↦ by
    have h2 : N (Tinv (T v)) ≤ r * N (T v) := hstep (T v)
    rw [hTinv v] at h2; exact (inv_mul_le_iff₀ hr0).mpr h2
  let η : ℝ := (r⁻¹ + 1) / 2
  have hη : 1 < η := by have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1; dsimp [η]; linarith
  let ε : ℝ := (r⁻¹ - 1) * c₁ / (2 * c₂)
  have hε : 0 < ε :=
    div_pos (mul_pos (sub_pos.mpr ((one_lt_inv₀ hr0).mpr hr1)) hc₁) (mul_pos two_pos hc₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hfd.isLittleO.bound hε)
  have hF_expand : ∀ y ∈ Metric.ball p δ, η * N (y - p) ≤ N (F y - p) := fun y hy ↦ by
    have htri : N (T (y - p)) ≤ N (F y - p) + N (F y - F p - T (y - p)) := by
      conv_lhs => rw [show T (y - p) = (F y - p) + (-(F y - F p - T (y - p))) by rw [hp]; abel]
      exact (hadd _ _).trans_eq (by rw [hneg])
    have h4 : c₂ * (ε * ‖y - p‖) ≤ c₂ * (ε * (N (y - p) / c₁)) := by
      gcongr; exact (le_div_iff₀' hc₁).mpr (hlow _)
    have hsub : r⁻¹ * N (y - p) - c₂ * (ε * (N (y - p) / c₁)) ≤ N (F y - p) := by
      linarith [hT_expand (y - p), htri, hupp (F y - F p - T (y - p)),
        mul_le_mul_of_nonneg_left (hball hy) hc₂.le, h4]
    exact le_trans (by dsimp [ε, η]; field_simp [hc₁.ne', hc₂.ne']; ring_nf; rfl) hsub
  intro hstab; obtain ⟨δ₁, hδ₁, hstay⟩ := hstab.2 δ hδ
  let x₀ : EuclideanSpace ℝ (Fin 2) := p + (min δ δ₁ / 2) • EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀ - p‖ = min δ δ₁ / 2 := by
    simp only [x₀, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (lt_min hδ hδ₁) two_pos)]; simp
  have hx₀_ball : x₀ ∈ Metric.ball p δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm, hx₀_norm]
    exact (half_lt_self (lt_min hδ hδ₁)).trans_le (min_le_right _ _)
  refine not_forall_pow_mul_le (B := c₂ * δ) hη
    ((mul_pos hc₁ (by rw [hx₀_norm]; positivity)).trans_le (hlow _)) fun n ↦ ?_
  have hgrow : η ^ n * N (x₀ - p) ≤ N (F^[n] x₀ - p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hball_n : F^[n] x₀ ∈ Metric.ball p δ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hstay x₀ hx₀_ball n
      calc η ^ (n + 1) * N (x₀ - p) = η * (η ^ n * N (x₀ - p)) := by rw [pow_succ', mul_assoc]
        _ ≤ η * N (F^[n] x₀ - p) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ N (F (F^[n] x₀) - p) := hF_expand _ hball_n
  exact hgrow.trans ((hupp _).trans (mul_le_mul_of_nonneg_left (hstay x₀ hx₀_ball n).le hc₂.le))

private lemma exists_eigenvector_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (hroot : r ^ 2 - M.trace * r + M.det = 0) (hdisc : 0 < M.trace ^ 2 - 4 * M.det) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ (Matrix.toEuclideanCLM (𝕜 := ℝ) M) v = r • v := by
  have hchar : (r - M 0 0) * (r - M 1 1) = M 0 1 * M 1 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hroot; linarith
  have hdiff : 0 < (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hdisc; linarith
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then M 0 1 else r - M 0 0)
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then r - M 1 1 else M 1 0)
  have hu₁ : Matrix.toEuclideanCLM (𝕜 := ℝ) M u₁ = r • u₁ := by
    ext i; fin_cases i <;> simp [u₁, Matrix.mulVec, dotProduct] <;> linarith
  have hu₂ : Matrix.toEuclideanCLM (𝕜 := ℝ) M u₂ = r • u₂ := by
    ext i; fin_cases i <;> simp [u₂, Matrix.mulVec, dotProduct] <;> linarith
  by_cases h1 : u₁ = 0
  · refine ⟨u₂, fun h2 ↦ ?_, hu₂⟩
    have h01 : M 0 1 = 0 := by
      simpa [u₁] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h1
    have hr0 : r - M 0 0 = 0 := by
      simpa [u₁] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h1
    have hr1 : r - M 1 1 = 0 := by
      simpa [u₂] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h2
    have h10 : M 1 0 = 0 := by
      simpa [u₂] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h2
    rw [show M 0 0 = M 1 1 by linarith, h01, h10] at hdiff; norm_num at hdiff
  · exact ⟨u₁, h1, hu₁⟩

private lemma abs_linComb_div_le (a b Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |(a * x 0 + b * x 1) / Δ| ≤ ((|a| + |b|) / |Δ| + 1) * ‖x‖ := by
  have hx0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hx1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have hnum : |a * x 0 + b * x 1| ≤ (|a| + |b|) * ‖x‖ := by
    calc |a * x 0 + b * x 1| ≤ |a * x 0| + |b * x 1| := abs_add_le _ _
      _ ≤ |a| * ‖x‖ + |b| * ‖x‖ := by rw [abs_mul, abs_mul]; gcongr
      _ = (|a| + |b|) * ‖x‖ := by ring
  calc |(a * x 0 + b * x 1) / Δ| = |a * x 0 + b * x 1| / |Δ| := abs_div _ _
    _ ≤ ((|a| + |b|) * ‖x‖) / |Δ| := div_le_div_of_nonneg_right hnum (abs_nonneg _)
    _ = ((|a| + |b|) / |Δ|) * ‖x‖ := by ring
    _ ≤ ((|a| + |b|) / |Δ| + 1) * ‖x‖ := by nlinarith [norm_nonneg x]

private lemma exists_eigen_coords_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} {μ ν : ℝ}
    (hμν : μ ≠ ν) (hroot_μ : μ ^ 2 - M.trace * μ + M.det = 0)
    (hroot_ν : ν ^ 2 - M.trace * ν + M.det = 0) (hdisc : 0 < M.trace ^ 2 - 4 * M.det) :
    ∃ (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (Ccoord : ℝ),
      v₁ ≠ 0 ∧ 0 < Ccoord ∧ (∀ x, x = α x • v₁ + β x • v₂) ∧
      (∀ x y, α (x + y) = α x + α y) ∧ (∀ x y, β (x + y) = β x + β y) ∧
      (∀ x, α ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) x) = μ * α x) ∧
      (∀ x, β ((Matrix.toEuclideanCLM (𝕜 := ℝ) M) x) = ν * β x) ∧
      (∀ c : ℝ, α (c • v₁) = c ∧ β (c • v₁) = 0) ∧
      (∀ x, |α x| ≤ Ccoord * ‖x‖ ∧ |β x| ≤ Ccoord * ‖x‖) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  obtain ⟨v₁, hv₁_ne, hv₁⟩ := exists_eigenvector_fin_two hroot_μ hdisc
  obtain ⟨v₂, hv₂_ne, hv₂⟩ := exists_eigenvector_fin_two hroot_ν hdisc
  let Δ : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hΔ : Δ ≠ 0 := by
    intro hΔ0
    have hcombo (a b : ℝ) (hab : a • v₁ + b • v₂ = 0) : a = 0 ∧ b = 0 := by
      have hT : a • T v₁ + b • T v₂ = 0 := by rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]
      rw [hv₁, hv₂, smul_smul, smul_smul] at hT
      have ha_vec : (a * (μ - ν)) • v₁ = 0 := by
        calc (a * (μ - ν)) • v₁ = (a * μ) • v₁ + (b * ν) • v₂ - ν • (a • v₁ + b • v₂) := by module
          _ = 0 := by rw [hT, hab, smul_zero, sub_zero]
      have ha : a = 0 := (smul_eq_zero.mp ha_vec).elim
        (fun hc ↦ (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hμν)) (absurd · hv₁_ne)
      exact ⟨ha, (smul_eq_zero.mp (by simpa [ha] using hab : b • v₂ = 0)).resolve_right hv₂_ne⟩
    have hc0 := hcombo (v₂ 0) (-v₁ 0) (by ext i; fin_cases i <;> simp <;> linarith)
    have hc1 := hcombo (v₂ 1) (-v₁ 1) (by ext i; fin_cases i <;> simp <;> linarith)
    exact hv₁_ne (by
      ext i; fin_cases i <;> [exact neg_eq_zero.mp hc0.2; exact neg_eq_zero.mp hc1.2])
  let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (v₂ 1 * x 0 + (-v₂ 0) * x 1) / Δ
  let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (-v₁ 1 * x 0 + v₁ 0 * x 1) / Δ
  let Ccoord : ℝ := max ((|v₂ 1| + |-v₂ 0|) / |Δ| + 1) ((|-v₁ 1| + |v₁ 0|) / |Δ| + 1)
  have hdecomp : ∀ x, x = α x • v₁ + β x • v₂ := fun x ↦ by
    ext i; fin_cases i <;> dsimp [α, β] <;> field_simp [hΔ] <;> ring
  have hTx_eq (x : EuclideanSpace ℝ (Fin 2)) : T x = (μ * α x) • v₁ + (ν * β x) • v₂ := by
    conv_lhs => rw [hdecomp x]
    rw [map_add, map_smul, map_smul, hv₁, hv₂, smul_smul, smul_smul, mul_comm (α x) μ,
      mul_comm (β x) ν]
  have hα_val (y : EuclideanSpace ℝ (Fin 2)) : α y = (v₂ 1 * y 0 + (-v₂ 0) * y 1) / Δ := rfl
  have hβ_val (y : EuclideanSpace ℝ (Fin 2)) : β y = (-v₁ 1 * y 0 + v₁ 0 * y 1) / Δ := rfl
  refine ⟨v₁, v₂, α, β, Ccoord, hv₁_ne, lt_max_of_lt_left (by positivity), hdecomp,
    fun x y ↦ by dsimp [α]; change (v₂ 1 * (x 0 + y 0) + (-v₂ 0) * (x 1 + y 1)) / Δ = _; ring,
    fun x y ↦ by dsimp [β]; change (-v₁ 1 * (x 0 + y 0) + v₁ 0 * (x 1 + y 1)) / Δ = _; ring,
    fun x ↦ ?_, fun x ↦ ?_, fun c ↦ ?_, fun x ↦ ?_⟩
  · have h0 : (T x) 0 = μ * α x * v₁ 0 + ν * β x * v₂ 0 := by rw [hTx_eq x]; rfl
    have h1 : (T x) 1 = μ * α x * v₁ 1 + ν * β x * v₂ 1 := by rw [hTx_eq x]; rfl
    rw [hα_val (T x), h0, h1, hα_val x, hβ_val x]; field_simp [hΔ]; ring
  · have h0 : (T x) 0 = μ * α x * v₁ 0 + ν * β x * v₂ 0 := by rw [hTx_eq x]; rfl
    have h1 : (T x) 1 = μ * α x * v₁ 1 + ν * β x * v₂ 1 := by rw [hTx_eq x]; rfl
    rw [hβ_val (T x), h0, h1, hα_val x, hβ_val x]; field_simp [hΔ]; ring
  · dsimp [α, β]; change (v₂ 1 * (c * v₁ 0) + (-v₂ 0) * (c * v₁ 1)) / Δ = c ∧
      (-v₁ 1 * (c * v₁ 0) + v₁ 0 * (c * v₁ 1)) / Δ = 0
    constructor <;> field_simp [hΔ] <;> ring
  · exact ⟨(abs_linComb_div_le (v₂ 1) (-v₂ 0) Δ x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      (abs_linComb_div_le (-v₁ 1) (v₁ 0) Δ x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

private lemma unstable_of_saddle_eigs
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : F p = p) (hfd : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) M) p)
    {μ ν : ℝ} (hμ : 1 < |μ|) (hν : |ν| ≤ 1) (hμν : μ ≠ ν)
    (hroot_μ : μ ^ 2 - M.trace * μ + M.det = 0)
    (hroot_ν : ν ^ 2 - M.trace * ν + M.det = 0) (hdisc : 0 < M.trace ^ 2 - 4 * M.det) :
    ¬ IsDiscreteLyapunovStable F p := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  obtain ⟨v₁, v₂, α, β, Ccoord, hv₁_ne, hCcoord, hdecomp, hα_lin, hβ_lin, hα_T, hβ_T, hcv₁,
    hcoord_bound⟩ := exists_eigen_coords_fin_two hμν hroot_μ hroot_ν hdisc
  have hnorm_cone (x : EuclideanSpace ℝ (Fin 2)) (hcone : |β x| ≤ |α x|) :
      ‖x‖ ≤ (‖v₁‖ + ‖v₂‖) * |α x| := by
    conv_lhs => rw [hdecomp x]
    calc ‖α x • v₁ + β x • v₂‖ ≤ ‖α x • v₁‖ + ‖β x • v₂‖ := norm_add_le _ _
      _ ≤ |α x| * ‖v₁‖ + |α x| * ‖v₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; gcongr
      _ = (‖v₁‖ + ‖v₂‖) * |α x| := by ring
  have hv₁_norm : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  have hv_sum : 0 < ‖v₁‖ + ‖v₂‖ := add_pos_of_pos_of_nonneg hv₁_norm (norm_nonneg _)
  let η : ℝ := (|μ| - 1) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  let ε : ℝ := η / (Ccoord * (‖v₁‖ + ‖v₂‖))
  have hε : 0 < ε := div_pos hη (mul_pos hCcoord hv_sum)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hfd.isLittleO.bound hε)
  let γ : ℝ := |μ| - η
  have hγ : 1 < γ := by dsimp [γ, η]; linarith
  have hcone_step : ∀ y ∈ Metric.ball p δ, |β (y - p)| ≤ |α (y - p)| →
      |β (F y - p)| ≤ |α (F y - p)| ∧ γ * |α (y - p)| ≤ |α (F y - p)| := fun y hy hcone ↦ by
    let r := F y - F p - T (y - p)
    have hr_xy : ‖r‖ ≤ (η / Ccoord) * |α (y - p)| := by
      calc ‖r‖ ≤ ε * ((‖v₁‖ + ‖v₂‖) * |α (y - p)|) :=
          (hball hy).trans (mul_le_mul_of_nonneg_left (hnorm_cone _ hcone) hε.le)
        _ = (η / Ccoord) * |α (y - p)| := by dsimp [ε]; field_simp [hCcoord.ne', hv_sum.ne']
    have hαr : |α r| ≤ η * |α (y - p)| := (hcoord_bound r).1.trans
      ((mul_le_mul_of_nonneg_left hr_xy hCcoord.le).trans_eq (by field_simp [hCcoord.ne']))
    have hβr : |β r| ≤ η * |α (y - p)| := (hcoord_bound r).2.trans
      ((mul_le_mul_of_nonneg_left hr_xy hCcoord.le).trans_eq (by field_simp [hCcoord.ne']))
    have hFy_eq : F y - p = T (y - p) + r := by dsimp [r]; rw [hp]; abel
    have hα_Fy : γ * |α (y - p)| ≤ |α (F y - p)| := by
      rw [hFy_eq, hα_lin, hα_T]
      have htri : |μ * α (y - p)| - |α r| ≤ |μ * α (y - p) + α r| :=
        sub_le_iff_le_add.mpr (by simpa [abs_neg] using abs_add_le (μ * α (y - p) + α r) (-α r))
      rw [abs_mul] at htri; dsimp [γ]; nlinarith
    have hβ_Fy : |β (F y - p)| ≤ |α (F y - p)| := by
      have htri : |β (F y - p)| ≤ |ν| * |β (y - p)| + |β r| := by
        rw [hFy_eq, hβ_lin, hβ_T]
        calc |ν * β (y - p) + β r| ≤ |ν * β (y - p)| + |β r| := abs_add_le _ _
          _ = |ν| * |β (y - p)| + |β r| := by rw [abs_mul]
      have hν_le : |ν| * |β (y - p)| ≤ 1 * |α (y - p)| :=
        mul_le_mul hν hcone (abs_nonneg _) zero_le_one
      have hcmp : (1 + η) * |α (y - p)| ≤ γ * |α (y - p)| :=
        mul_le_mul_of_nonneg_right (by dsimp [γ, η]; linarith) (abs_nonneg _)
      exact (htri.trans (by linarith)).trans (hcmp.trans hα_Fy)
    exact ⟨hβ_Fy, hα_Fy⟩
  intro hstab; obtain ⟨δ₁, hδ₁, hstay⟩ := hstab.2 δ hδ
  let c : ℝ := min δ δ₁ / (2 * ‖v₁‖)
  have hc : 0 < c := div_pos (lt_min hδ hδ₁) (mul_pos two_pos hv₁_norm)
  let x₀ : EuclideanSpace ℝ (Fin 2) := p + c • v₁
  have hx₀_diff : x₀ - p = c • v₁ := add_sub_cancel_left p (c • v₁)
  have hx₀_ball : x₀ ∈ Metric.ball p δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm, hx₀_diff, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      show c * ‖v₁‖ = min δ δ₁ / 2 by dsimp [c]; field_simp [hv₁_norm.ne']]
    exact (half_lt_self (lt_min hδ hδ₁)).trans_le (min_le_right _ _)
  have hind : ∀ n : ℕ, |β (F^[n] x₀ - p)| ≤ |α (F^[n] x₀ - p)| ∧
      γ ^ n * c ≤ |α (F^[n] x₀ - p)| := fun n ↦ by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, hx₀_diff, (hcv₁ c).1,
        (hcv₁ c).2, abs_zero]
      exact ⟨abs_nonneg _, le_abs_self _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hcone_n1, hα_n1⟩ := hcone_step _
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hstay x₀ hx₀_ball n)) ih.1
      refine ⟨hcone_n1, ?_⟩
      calc γ ^ (n + 1) * c = γ * (γ ^ n * c) := by rw [pow_succ', mul_assoc]
        _ ≤ γ * |α (F^[n] x₀ - p)| := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ ≤ |α (F (F^[n] x₀) - p)| := hα_n1
  refine not_forall_pow_mul_le (B := Ccoord * δ) hγ hc fun n ↦ ?_
  exact (hind n).2.trans ((hcoord_bound _).1.trans (mul_le_mul_of_nonneg_left
    (hstay x₀ hx₀_ball n).le hCcoord.le))

/-- Nonlinear Lyapunov instability: if a fixed point `p` has Jacobian matrix `M` with spectral
radius strictly greater than `1`, then `p` is not discrete Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_of_one_lt_matrixMaxEigModulus
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hp : F p = p)
    (hfd : HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) M) p)
    (hspec : 1 < matrixMaxEigModulus M) :
    ¬ IsDiscreteLyapunovStable F p := by
  by_cases hboth : 1 < ‖quadRootPlus (-M.trace) M.det‖ ∧
      1 < ‖quadRootMinus (-M.trace) M.det‖
  · obtain ⟨hdet, hinv⟩ := inv_matrixMaxEigModulus_lt_one_of_both_gt_one hboth.1 hboth.2
    exact unstable_of_inv_matrixMaxEigModulus_lt_one hp hfd hdet hinv
  · have hdisc : 0 ≤ M.trace ^ 2 - 4 * M.det := by
      by_contra hlt
      have hneg : (-M.trace) ^ 2 - 4 * M.det < 0 := by linarith [not_le.mp hlt]
      have hrad : matrixMaxEigModulus M = Real.sqrt M.det := by
        rw [matrixMaxEigModulus_def, quadSpectralRadius_disc_neg hneg]
      exact hboth ⟨(norm_quadRootPlus_of_disc_neg hneg).symm ▸ hrad ▸ hspec,
        (norm_quadRootMinus_of_disc_neg hneg).symm ▸ hrad ▸ hspec⟩
    have hdisc' : 0 ≤ (-M.trace) ^ 2 - 4 * M.det := by linarith
    let s : ℝ := Real.sqrt ((-M.trace) ^ 2 - 4 * M.det)
    let r₁ : ℝ := (M.trace + s) / 2
    let r₂ : ℝ := (M.trace - s) / 2
    have hn1 : ‖quadRootPlus (-M.trace) M.det‖ = |r₁| := by
      rw [show quadRootPlus (-M.trace) M.det = (r₁ : ℂ) by
        rw [quadRootPlus_of_disc_nonneg hdisc']; simp [r₁, s], Complex.norm_real, Real.norm_eq_abs]
    have hn2 : ‖quadRootMinus (-M.trace) M.det‖ = |r₂| := by
      rw [show quadRootMinus (-M.trace) M.det = (r₂ : ℂ) by
        rw [quadRootMinus_of_disc_nonneg hdisc']; simp [r₂, s], Complex.norm_real, Real.norm_eq_abs]
    have hnot_both : ¬ (1 < |r₁| ∧ 1 < |r₂|) := by rwa [← hn1, ← hn2]
    have hmax : 1 < max |r₁| |r₂| := by
      simpa [matrixMaxEigModulus_def, quadSpectralRadius_def, hn1, hn2] using hspec
    have hs2 : s ^ 2 = M.trace ^ 2 - 4 * M.det := by dsimp [s]; rw [Real.sq_sqrt hdisc']; ring
    have hdisc_pos : 0 < M.trace ^ 2 - 4 * M.det := lt_of_le_of_ne hdisc fun heq ↦ by
      have hs0 : s = 0 := by
        dsimp [s]; rw [show (-M.trace) ^ 2 - 4 * M.det = 0 by linarith, Real.sqrt_zero]
      have heq_r : r₁ = r₂ := by dsimp [r₁, r₂]; rw [hs0]; ring
      rw [heq_r, max_self] at hmax; exact hnot_both ⟨heq_r ▸ hmax, hmax⟩
    suffices hsaddle : ∀ a b : ℝ, 1 < |a| → |b| ≤ 1 → a ^ 2 - M.trace * a + M.det = 0 →
        b ^ 2 - M.trace * b + M.det = 0 → ¬ IsDiscreteLyapunovStable F p by
      rcases lt_max_iff.mp hmax with hr₁ | hr₂
      · exact hsaddle r₁ r₂ hr₁ (by by_contra hgt; exact hnot_both ⟨hr₁, not_le.mp hgt⟩)
          (by dsimp [r₁]; nlinarith) (by dsimp [r₂]; nlinarith)
      · exact hsaddle r₂ r₁ hr₂ (by by_contra hgt; exact hnot_both ⟨not_le.mp hgt, hr₂⟩)
          (by dsimp [r₂]; nlinarith) (by dsimp [r₁]; nlinarith)
    exact fun a b ha hb ha0 hb0 ↦
      unstable_of_saddle_eigs hp hfd ha hb (fun h ↦ by linarith [ha, hb, h ▸ ha]) ha0 hb0 hdisc_pos

end PlanarStability

end Papers.arxiv_2211_16964
