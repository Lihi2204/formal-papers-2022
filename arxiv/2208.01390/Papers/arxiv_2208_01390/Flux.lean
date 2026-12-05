module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue-Cheng Tai, Ragnar Winther, Xiaodi
   Zhang, Weiying Zheng, "A Uniform Preconditioner for a Newton Algorithm for Total Variation
   Minimization and Minimum-Surface Problems", arXiv:2208.01390,
   https://arxiv.org/abs/2208.01390, DOI: https://doi.org/10.1137/22m1512776. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Regularized Euclidean Norm, Flux, and Newton Jacobian Matrix

This module formalizes the pointwise $\beta$-regularized Euclidean norm, regularized flux,
Picard coefficient, and Newton Jacobian matrix $H(r)$ (with Sherman--Morrison inverse, Fréchet
derivatives, Rayleigh bounds, and $L^\infty$ uniform ellipticity) from Sections 1, 2, and 6 of
Xue-Cheng Tai, Ragnar Winther, Xiaodi Zhang, and Weiying Zheng, *A Uniform Preconditioner for a
Newton Algorithm for Total-Variation Minimization and Minimum-surface Problems*
(`arXiv:2208.01390v1`).

## Main declarations

* `Papers.arxiv_2208_01390.regNorm`: regularized Euclidean norm
  $|x|_\beta = \sqrt{\|x\|^2 + \beta}$, with `convexOn_regNorm` and `strictConvexOn_regNorm`.
* `Papers.arxiv_2208_01390.regUnitFlux` and `Papers.arxiv_2208_01390.regFlux`: regularized
  unit flux $x / |x|_\beta$ and scaled flux $\alpha x / |x|_\beta$, with monotonicity
  `inner_regUnitFlux_sub_pos`.
* `Papers.arxiv_2208_01390.newtonMatrix`, `Papers.arxiv_2208_01390.newtonMatrixInv`,
  `Papers.arxiv_2208_01390.newtonMatrixEquiv`, and `Papers.arxiv_2208_01390.picardScalar`:
  the Newton Jacobian $H(r) = |r|_\beta^{-1} (I - |r|_\beta^{-2} r r^\top)$, its
  Sherman--Morrison inverse $|r|_\beta (I + \beta^{-1} r r^\top)$, their continuous linear
  equivalence for $\beta > 0$, Fréchet derivatives `hasFDerivAt_regNorm`,
  `hasFDerivAt_regUnitFlux`, `hasFDerivAt_regFlux`, Rayleigh bounds
  `newtonMatrix_rayleigh_bounds`, and uniform ellipticity `newtonMatrix_uniform_elliptic_ae`.

## Source correspondence

* Section 1: $\beta$-regularized norm and flux in `\eqref{eq:rofp}` and
  `\eqref{eq:rofpmodelu}`.
* Section 2:
  * Regularized norm $|x|_\beta$ (`ROF20211230.tex`, line 204): `regNorm`,
    `regNorm_eq_sqrt_sum_sq`.
  * `\eqref{eq:MatrixH}` (`ROF20211230.tex`, lines 259--268): `newtonMatrix`,
    `newtonMatrix_symm`, `newtonMatrix_quad_bounds`, `newtonMatrix_rayleigh_bounds`,
    `newtonMatrix_uniform_elliptic_ae`.
* Section 6 Picard weight $\widehat{H}(r) = 1/|r|_\beta$ (`ROF20211230.tex`, line 733):
  `picardScalar`, `picardScalar_le_inv_sqrt`, `picardScalar_le_inv_of_mem_Ioc`.

## Formalization Notes

None. Note that for $\beta > 0$, $|r|_\beta = \sqrt{\|r\|^2 + \beta} > 0$ holds for every
$r \in \mathbb{R}^d$ including $r = 0$, so the convenience remark $r(x) \neq 0$ in Section 2
(`ROF20211230.tex`, line 257) is unneeded for `newtonMatrix` or the Fréchet derivative of the
regularized flux; at $r = 0$, $H(0) = \beta^{-1/2} I$ and only the attainment of the lower
Rayleigh bound $\beta / |r|_\beta^3$ along $\xi = r$ requires $r \neq 0$. Note also on line 740
that $\widehat{H}(r) = 1 / |r|_\beta \le 1 / \sqrt{\beta}$, which implies
$\widehat{H}(r) \le 1 / \beta$ in the regime $\beta \in (0, 1]$ (line 123).
-/

public section

namespace Papers.arxiv_2208_01390

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Regularized Euclidean norm -/

section RegularizedNorm

/-- The $\beta$-regularized Euclidean norm $|x|_\beta = \sqrt{\|x\|^2 + \beta}$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def regNorm {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + β)

/-- Definitional formula for the $\beta$-regularized Euclidean norm. -/
theorem regNorm_def {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regNorm β x = Real.sqrt (‖x‖ ^ 2 + β) :=
  by rfl

/-- Coordinate expansion of `regNorm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem regNorm_eq_sqrt_sum_sq {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regNorm β x = Real.sqrt (∑ i : Fin d, (x i) ^ 2 + β) := by
  rw [regNorm_def, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem regNorm_zero {d : ℕ} (β : ℝ) : regNorm β (0 : EuclideanSpace ℝ (Fin d)) = Real.sqrt β := by
  simp [regNorm_def]

@[simp]
theorem regNorm_neg {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regNorm β (-x) = regNorm β x := by
  simp [regNorm_def]

/-- Lower bound $\sqrt{\beta} \le |x|_\beta$ for every $\beta \in \mathbb{R}$. -/
theorem sqrt_le_regNorm {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt β ≤ regNorm β x := by
  rw [regNorm_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Positivity of $|x|_\beta$ when $\beta > 0$. -/
theorem regNorm_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    0 < regNorm β x := by
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hβ)

/-- Nonvanishing of $|x|_\beta$ when $\beta > 0$. -/
theorem regNorm_ne_zero {d : ℕ} {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    regNorm β x ≠ 0 :=
  (regNorm_pos hβ x).ne'

/-- Exact square identity $|x|_\beta^2 = \|x\|^2 + \beta$ for $\beta \ge 0$. -/
theorem regNorm_sq {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    regNorm β x ^ 2 = ‖x‖ ^ 2 + β := by
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) hβ)

/-- Strict lower bound $\|x\| < |x|_\beta$ when $\beta > 0$. -/
theorem norm_lt_regNorm {d : ℕ} {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ < regNorm β x := by
  rw [regNorm_def]
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ < Real.sqrt (‖x‖ ^ 2 + β) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hβ)

/-- Non-strict lower bound $\|x\| \le |x|_\beta$ when $\beta \ge 0$. -/
theorem norm_le_regNorm {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ regNorm β x := by
  rw [regNorm_def]
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + β) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hβ)

/-- Upper bound $|x|_\beta \le \|x\| + \sqrt{\beta}$ for $\beta \ge 0$. -/
theorem regNorm_le_norm_add_sqrt {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    regNorm β x ≤ ‖x‖ + Real.sqrt β := by
  rw [← sq_le_sq₀ (by rw [regNorm_def]; exact Real.sqrt_nonneg _) (by positivity), regNorm_sq hβ]
  nlinarith [Real.sq_sqrt hβ, norm_nonneg x, Real.sqrt_nonneg β]

private lemma inner_sq_le_norm_sq_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have habs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  calc
    ⟪x, y⟫_ℝ ^ 2 = |⟪x, y⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x‖ * ‖y‖) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg ⟪x, y⟫_ℝ, norm_nonneg x, norm_nonneg y]) habs
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring

/-- Inequality $(⟨x, y⟩ + \beta)^2 \le (\|x\|^2 + \beta)(\|y\|^2 + \beta)$ for $\beta \ge 0$. -/
theorem norm_inner_add_sq_le_regNorm_mul {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (⟪x, y⟫_ℝ + β) ^ 2 ≤ (‖x‖ ^ 2 + β) * (‖y‖ ^ 2 + β) := by
  have hcs := inner_sq_le_norm_sq_mul x y
  have hsub :
      (‖x‖ ^ 2 + β) * (‖y‖ ^ 2 + β) - (⟪x, y⟫_ℝ + β) ^ 2 =
        (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) + β * ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  have hpos : 0 ≤ (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) + β * ‖x - y‖ ^ 2 :=
    add_nonneg (sub_nonneg.mpr hcs) (mul_nonneg hβ (sq_nonneg _))
  linarith

private lemma inner_add_lt_regNorm_mul {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ⟪x, y⟫_ℝ + β < regNorm β x * regNorm β y := by
  have hcs := inner_sq_le_norm_sq_mul x y
  have hsub :
      (regNorm β x * regNorm β y) ^ 2 - (⟪x, y⟫_ℝ + β) ^ 2 =
        (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2) + β * ‖x - y‖ ^ 2 := by
    rw [mul_pow, regNorm_sq hβ.le, regNorm_sq hβ.le, norm_sub_sq_real]
    ring
  have hdiff_pos : 0 < β * ‖x - y‖ ^ 2 :=
    mul_pos hβ (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy))
  have hsq_lt : (⟪x, y⟫_ℝ + β) ^ 2 < (regNorm β x * regNorm β y) ^ 2 := by
    linarith [sub_nonneg.mpr hcs]
  have hmul_nonneg : 0 ≤ regNorm β x * regNorm β y :=
    mul_nonneg (regNorm_pos hβ x).le (regNorm_pos hβ y).le
  exact (le_abs_self _).trans_lt ((sq_lt_sq.mp hsq_lt).trans_le (abs_of_nonneg hmul_nonneg).le)

/-- 1-Lipschitz continuity of `regNorm β` for $\beta \ge 0$:
$|\,|x|_\beta - |y|_\beta\,| \le \|x - y\|$. -/
theorem abs_regNorm_sub_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |regNorm β x - regNorm β y| ≤ ‖x - y‖ := by
  have h1 : ⟪x, y⟫_ℝ + β ≤ regNorm β x * regNorm β y := by
    have hsq : (⟪x, y⟫_ℝ + β) ^ 2 ≤ (regNorm β x * regNorm β y) ^ 2 := by
      rw [mul_pow, regNorm_sq hβ, regNorm_sq hβ]
      exact norm_inner_add_sq_le_regNorm_mul hβ x y
    have hmul_nonneg : 0 ≤ regNorm β x * regNorm β y := by
      rw [regNorm_def, regNorm_def]
      positivity
    exact (le_abs_self _).trans ((sq_le_sq.mp hsq).trans (abs_of_nonneg hmul_nonneg).le)
  have hdiff_sq : (regNorm β x - regNorm β y) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have h_expand :
        (regNorm β x - regNorm β y) ^ 2 =
          (‖x‖ ^ 2 + β) + (‖y‖ ^ 2 + β) - 2 * (regNorm β x * regNorm β y) := by
      calc
        (regNorm β x - regNorm β y) ^ 2 =
            regNorm β x ^ 2 + regNorm β y ^ 2 - 2 * (regNorm β x * regNorm β y) := by ring
        _ = (‖x‖ ^ 2 + β) + (‖y‖ ^ 2 + β) - 2 * (regNorm β x * regNorm β y) := by
            rw [regNorm_sq hβ, regNorm_sq hβ]
    rw [h_expand, norm_sub_sq_real]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdiff_sq

/-- `regNorm β` is 1-Lipschitz on `EuclideanSpace ℝ (Fin d)` when $\beta \ge 0$. -/
theorem lipschitzWith_regNorm {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzWith 1 (regNorm β : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [Real.dist_eq, dist_eq_norm] using abs_regNorm_sub_le hβ x y

/-- `regNorm β` is convex on `EuclideanSpace ℝ (Fin d)` for every $\beta \ge 0$. -/
theorem convexOn_regNorm {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (regNorm β : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hrhs_nonneg : 0 ≤ a * regNorm β x + b * regNorm β y := by
    rw [regNorm_def, regNorm_def]
    positivity
  have hcross : a * b * (⟪x, y⟫_ℝ + β) ≤ a * b * (regNorm β x * regNorm β y) := by
    have hsq : (⟪x, y⟫_ℝ + β) ^ 2 ≤ (regNorm β x * regNorm β y) ^ 2 := by
      rw [mul_pow, regNorm_sq hβ, regNorm_sq hβ]
      exact norm_inner_add_sq_le_regNorm_mul hβ x y
    have hmul_nonneg : 0 ≤ regNorm β x * regNorm β y := by
      rw [regNorm_def, regNorm_def]
      positivity
    have hle : ⟪x, y⟫_ℝ + β ≤ regNorm β x * regNorm β y :=
      (le_abs_self _).trans ((sq_le_sq.mp hsq).trans (abs_of_nonneg hmul_nonneg).le)
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg ha hb)
  have hsq_le : regNorm β (a • x + b • y) ^ 2 ≤ (a * regNorm β x + b * regNorm β y) ^ 2 := by
    rw [regNorm_sq hβ, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have h_ab : a ^ 2 * β + b ^ 2 * β + 2 * a * b * β = β := by
      nlinarith [show (a + b) ^ 2 = 1 by rw [hab, one_pow]]
    nlinarith [regNorm_sq hβ x, regNorm_sq hβ y]
  have hlhs_nonneg : 0 ≤ regNorm β (a • x + b • y) := by
    rw [regNorm_def]
    exact Real.sqrt_nonneg _
  simpa only [smul_eq_mul] using
    (abs_of_nonneg hlhs_nonneg).symm.trans_le
      ((sq_le_sq.mp hsq_le).trans (abs_of_nonneg hrhs_nonneg).le)

/-- `regNorm β` is strictly convex on `EuclideanSpace ℝ (Fin d)` whenever $\beta > 0$. -/
theorem strictConvexOn_regNorm {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    StrictConvexOn ℝ Set.univ (regNorm β : EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hrhs_pos : 0 < a * regNorm β x + b * regNorm β y :=
    add_pos (mul_pos ha (regNorm_pos hβ x)) (mul_pos hb (regNorm_pos hβ y))
  have hcross : a * b * (⟪x, y⟫_ℝ + β) < a * b * (regNorm β x * regNorm β y) :=
    mul_lt_mul_of_pos_left (inner_add_lt_regNorm_mul hβ hxy) (mul_pos ha hb)
  have hsq_lt : regNorm β (a • x + b • y) ^ 2 < (a * regNorm β x + b * regNorm β y) ^ 2 := by
    rw [regNorm_sq hβ.le, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have h_ab : a ^ 2 * β + b ^ 2 * β + 2 * a * b * β = β := by
      nlinarith [show (a + b) ^ 2 = 1 by rw [hab, one_pow]]
    nlinarith [regNorm_sq hβ.le x, regNorm_sq hβ.le y]
  have hpos_lhs : 0 < regNorm β (a • x + b • y) := regNorm_pos hβ _
  simpa only [smul_eq_mul] using
    (abs_of_pos hpos_lhs).symm.trans_lt ((sq_lt_sq.mp hsq_lt).trans_le (abs_of_pos hrhs_pos).le)

end RegularizedNorm

/-! ### Regularized flux, Newton Jacobian, and elliptic bounds -/

section FluxAndMatrix

/-- The regularized normalized flux $x / |x|_\beta$. -/
noncomputable def regUnitFlux {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (regNorm β x)⁻¹ • x

/-- Definitional formula for `regUnitFlux`. -/
theorem regUnitFlux_def {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regUnitFlux β x = (regNorm β x)⁻¹ • x :=
  by rfl

@[simp]
theorem regUnitFlux_zero {d : ℕ} (β : ℝ) :
    regUnitFlux β (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [regUnitFlux_def]

@[simp]
theorem regUnitFlux_neg {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regUnitFlux β (-x) = -regUnitFlux β x := by
  simp [regUnitFlux_def]

/-- The scaled regularized flux $\alpha x / |x|_\beta$. -/
noncomputable def regFlux {d : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  α • regUnitFlux β x

/-- Definitional formula for `regFlux`. -/
theorem regFlux_def {d : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regFlux α β x = α • regUnitFlux β x :=
  by rfl

@[simp]
theorem regFlux_zero {d : ℕ} (α β : ℝ) :
    regFlux α β (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [regFlux_def]

@[simp]
theorem regFlux_neg {d : ℕ} (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regFlux α β (-x) = -regFlux α β x := by
  simp [regFlux_def]

/-- Strict norm bound $\|x / |x|_\beta\| < 1$ for $\beta > 0$. -/
theorem norm_regUnitFlux_lt_one {d : ℕ} {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖regUnitFlux β x‖ < 1 := by
  rw [regUnitFlux_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (regNorm_pos hβ x).le),
    inv_mul_lt_one₀ (regNorm_pos hβ x)]
  exact norm_lt_regNorm hβ x

/-- Norm bound $\|x / |x|_\beta\| \le 1$ for $\beta \ge 0$. -/
theorem norm_regUnitFlux_le_one {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖regUnitFlux β x‖ ≤ 1 := by
  rw [regUnitFlux_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by rw [regNorm_def]; exact Real.sqrt_nonneg _))]
  rcases eq_or_lt_of_le (show 0 ≤ regNorm β x by rw [regNorm_def]; exact Real.sqrt_nonneg _) with
      h0 | hpos
  · rw [← h0, inv_zero, zero_mul]
    exact zero_le_one
  · rw [inv_mul_le_one₀ hpos]
    exact norm_le_regNorm hβ x

/-- Norm bound $\|\alpha x / |x|_\beta\| \le |\alpha|$ for $\beta \ge 0$. -/
theorem norm_regFlux_le {d : ℕ} (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    ‖regFlux α β x‖ ≤ |α| := by
  rw [regFlux_def, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg α) (norm_regUnitFlux_le_one hβ x)

/-- Strict monotonicity of $x \mapsto x / |x|_\beta$ for $\beta > 0$:
$\langle x / |x|_\beta - y / |y|_\beta, x - y \rangle > 0$ whenever $x \neq y$. -/
theorem inner_regUnitFlux_sub_pos {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    0 < ⟪regUnitFlux β x - regUnitFlux β y, x - y⟫_ℝ := by
  have hrx : 0 < regNorm β x := regNorm_pos hβ x
  have hry : 0 < regNorm β y := regNorm_pos hβ y
  have hlt : ⟪x, y⟫_ℝ + β < regNorm β x * regNorm β y := inner_add_lt_regNorm_mul hβ hxy
  have h1 : 0 < ‖x‖ ^ 2 / regNorm β x + ‖y‖ ^ 2 / regNorm β y -
      ⟪x, y⟫_ℝ * (1 / regNorm β x + 1 / regNorm β y) := by
    have hexp :
        regNorm β x * regNorm β y *
            (‖x‖ ^ 2 / regNorm β x + ‖y‖ ^ 2 / regNorm β y -
              ⟪x, y⟫_ℝ * (1 / regNorm β x + 1 / regNorm β y)) =
          regNorm β x * (‖y‖ ^ 2 - ⟪x, y⟫_ℝ) + regNorm β y * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) := by
      field_simp [hrx.ne', hry.ne']
      ring
    have hid :
        regNorm β x * (‖y‖ ^ 2 - ⟪x, y⟫_ℝ) + regNorm β y * (‖x‖ ^ 2 - ⟪x, y⟫_ℝ) =
          regNorm β x * (regNorm β y ^ 2 - (⟪x, y⟫_ℝ + β)) +
            regNorm β y * (regNorm β x ^ 2 - (⟪x, y⟫_ℝ + β)) := by
      rw [regNorm_sq hβ.le x, regNorm_sq hβ.le y]
      ring
    have hsum_pos :
        0 < regNorm β x * (regNorm β y ^ 2 - (⟪x, y⟫_ℝ + β)) +
          regNorm β y * (regNorm β x ^ 2 - (⟪x, y⟫_ℝ + β)) := by
      have ha :
          regNorm β x * (regNorm β y ^ 2 - (⟪x, y⟫_ℝ + β)) +
            regNorm β y * (regNorm β x ^ 2 - (⟪x, y⟫_ℝ + β)) =
          (regNorm β x + regNorm β y) * (regNorm β x * regNorm β y - (⟪x, y⟫_ℝ + β)) := by
        ring
      rw [ha]
      exact mul_pos (add_pos hrx hry) (sub_pos.mpr hlt)
    rw [← hid, ← hexp] at hsum_pos
    exact (mul_pos_iff_of_pos_left (mul_pos hrx hry)).mp hsum_pos
  rw [regUnitFlux_def, regUnitFlux_def, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm y x]
  have heq :
      (regNorm β x)⁻¹ * ‖x‖ ^ 2 - (regNorm β x)⁻¹ * ⟪y, x⟫_ℝ -
          ((regNorm β y)⁻¹ * ⟪y, x⟫_ℝ - (regNorm β y)⁻¹ * ‖y‖ ^ 2) =
        ‖x‖ ^ 2 / regNorm β x + ‖y‖ ^ 2 / regNorm β y -
          ⟪x, y⟫_ℝ * (1 / regNorm β x + 1 / regNorm β y) := by
    rw [real_inner_comm y x]
    field_simp [hrx.ne', hry.ne']
    ring
  simp only [starRingEnd_apply, star_trivial]
  rw [heq]
  exact h1

/-- The Newton Jacobian matrix $H(r) = |r|_\beta^{-1} (I - |r|_\beta^{-2} r r^\top)$
as a continuous linear map on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def newtonMatrix {d : ℕ} (β : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (regNorm β r)⁻¹ •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      ((regNorm β r) ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ r r)

/-- Evaluation formula for `newtonMatrix`. -/
@[simp, grind =]
theorem newtonMatrix_apply {d : ℕ} (β : ℝ) (r v : EuclideanSpace ℝ (Fin d)) :
    newtonMatrix β r v = (regNorm β r)⁻¹ • (v - ((regNorm β r) ^ 2)⁻¹ • ⟪r, v⟫_ℝ • r) := by
  simp [newtonMatrix]

/-- The inverse Newton matrix $H(r)^{-1} = |r|_\beta (I + \beta^{-1} r r^\top)$
as a continuous linear map on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def newtonMatrixInv {d : ℕ} (β : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  regNorm β r •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
      β⁻¹ • InnerProductSpace.rankOne ℝ r r)

/-- Evaluation formula for `newtonMatrixInv`. -/
@[simp, grind =]
theorem newtonMatrixInv_apply {d : ℕ} (β : ℝ) (r v : EuclideanSpace ℝ (Fin d)) :
    newtonMatrixInv β r v = regNorm β r • (v + β⁻¹ • ⟪r, v⟫_ℝ • r) := by
  simp [newtonMatrixInv]

/-- Sherman--Morrison identity: $H(r)(H(r)^{-1} v) = v$ for $\beta > 0$. -/
theorem newtonMatrix_newtonMatrixInv {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r v : EuclideanSpace ℝ (Fin d)) :
    newtonMatrix β r (newtonMatrixInv β r v) = v := by
  have hr : regNorm β r ≠ 0 := regNorm_ne_zero hβ r
  have hsq : regNorm β r ^ 2 = ‖r‖ ^ 2 + β := regNorm_sq hβ.le r
  simp only [newtonMatrix_apply, newtonMatrixInv_apply, inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq, smul_add, smul_sub, smul_smul]
  have hcoeff :
      (regNorm β r)⁻¹ * (regNorm β r * (β⁻¹ * ⟪r, v⟫_ℝ)) -
        (regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ *
          (regNorm β r * ⟪r, v⟫_ℝ + regNorm β r * (β⁻¹ * ⟪r, v⟫_ℝ) * ‖r‖ ^ 2)) = 0 := by
    field_simp [hr, hβ.ne']
    rw [hsq]
    ring
  have hexpand :
      ((regNorm β r)⁻¹ * regNorm β r) • v +
          ((regNorm β r)⁻¹ * (regNorm β r * (β⁻¹ * ⟪r, v⟫_ℝ))) • r -
        ((regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ *
          (regNorm β r * ⟪r, v⟫_ℝ + regNorm β r * (β⁻¹ * ⟪r, v⟫_ℝ) * ‖r‖ ^ 2))) • r =
        ((regNorm β r)⁻¹ * regNorm β r) • v +
          ((regNorm β r)⁻¹ * (regNorm β r * (β⁻¹ * ⟪r, v⟫_ℝ)) -
            (regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ *
              (regNorm β r * ⟪r, v⟫_ℝ + regNorm β r * (β⁻¹ * ⟪r, v⟫_ℝ) * ‖r‖ ^ 2))) • r := by
    module
  rw [hexpand, hcoeff, zero_smul, add_zero, inv_mul_cancel₀ hr, one_smul]

/-- Sherman--Morrison identity: $H(r)^{-1}(H(r) v) = v$ for $\beta > 0$. -/
theorem newtonMatrixInv_newtonMatrix {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r v : EuclideanSpace ℝ (Fin d)) :
    newtonMatrixInv β r (newtonMatrix β r v) = v := by
  have hr : regNorm β r ≠ 0 := regNorm_ne_zero hβ r
  have hsq : regNorm β r ^ 2 = ‖r‖ ^ 2 + β := regNorm_sq hβ.le r
  simp only [newtonMatrixInv_apply, newtonMatrix_apply, inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, smul_add, smul_sub, smul_smul]
  have hcoeff :
      -(regNorm β r * ((regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ * ⟪r, v⟫_ℝ))) +
        regNorm β r * (β⁻¹ * ((regNorm β r)⁻¹ * ⟪r, v⟫_ℝ -
          (regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ * ⟪r, v⟫_ℝ) * ‖r‖ ^ 2)) = 0 := by
    field_simp [hr, hβ.ne']
    rw [hsq]
    ring
  have hexpand :
      (regNorm β r * (regNorm β r)⁻¹) • v -
          (regNorm β r * ((regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ * ⟪r, v⟫_ℝ))) • r +
        (regNorm β r * (β⁻¹ * ((regNorm β r)⁻¹ * ⟪r, v⟫_ℝ -
          (regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ * ⟪r, v⟫_ℝ) * ‖r‖ ^ 2))) • r =
        (regNorm β r * (regNorm β r)⁻¹) • v +
          (-(regNorm β r * ((regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ * ⟪r, v⟫_ℝ))) +
            regNorm β r * (β⁻¹ * ((regNorm β r)⁻¹ * ⟪r, v⟫_ℝ -
              (regNorm β r)⁻¹ * ((regNorm β r ^ 2)⁻¹ * ⟪r, v⟫_ℝ) * ‖r‖ ^ 2))) • r := by
    module
  rw [hexpand, hcoeff, zero_smul, add_zero, mul_inv_cancel₀ hr, one_smul]

/-- Bundled continuous linear equivalence $H(r) \simeq H(r)^{-1}$ for $\beta > 0$. -/
noncomputable def newtonMatrixEquiv {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := (newtonMatrix β r).toLinearMap
  invFun := newtonMatrixInv β r
  left_inv := newtonMatrixInv_newtonMatrix hβ r
  right_inv := newtonMatrix_newtonMatrixInv hβ r
  continuous_toFun := (newtonMatrix β r).continuous
  continuous_invFun := (newtonMatrixInv β r).continuous

@[simp]
theorem newtonMatrixEquiv_apply {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r v : EuclideanSpace ℝ (Fin d)) :
    newtonMatrixEquiv hβ r v = newtonMatrix β r v :=
  by rfl

@[simp]
theorem newtonMatrixEquiv_symm_apply {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r v : EuclideanSpace ℝ (Fin d)) :
    (newtonMatrixEquiv hβ r).symm v = newtonMatrixInv β r v :=
  by rfl

/-- The Picard scalar coefficient $\widehat{H}(r) = 1 / |r|_\beta$. -/
noncomputable def picardScalar {d : ℕ} (β : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (regNorm β r)⁻¹

/-- Definitional formula for `picardScalar`. -/
theorem picardScalar_def {d : ℕ} (β : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    picardScalar β r = (regNorm β r)⁻¹ :=
  by rfl

/-- Positivity of $\widehat{H}(r)$ for $\beta > 0$. -/
theorem picardScalar_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) :
    0 < picardScalar β r := by
  exact inv_pos.mpr (regNorm_pos hβ r)

/-- Upper bound $\widehat{H}(r) \le 1 / \sqrt{\beta}$ for $\beta > 0$. -/
theorem picardScalar_le_inv_sqrt {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (Fin d)) :
    picardScalar β r ≤ 1 / Real.sqrt β := by
  rw [picardScalar, one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr hβ) (sqrt_le_regNorm β r)

/-- Upper bound $\widehat{H}(r) \le 1 / \beta$ in the regime $\beta \in (0, 1]$. -/
theorem picardScalar_le_inv_of_mem_Ioc {d : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    (r : EuclideanSpace ℝ (Fin d)) :
    picardScalar β r ≤ 1 / β := by
  have hsqrt_ge : β ≤ Real.sqrt β := by
    calc
      β = Real.sqrt (β ^ 2) := (Real.sqrt_sq hβ.1.le).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt (by nlinarith [hβ.1, hβ.2])
  exact (picardScalar_le_inv_sqrt hβ.1 r).trans (one_div_le_one_div_of_le hβ.1 hsqrt_ge)

/-- Exact Fréchet derivative of $x \mapsto |x|_\beta$ at every $r \in \mathbb{R}^d$ for
$\beta > 0$. -/
theorem hasFDerivAt_regNorm {d : ℕ} {β : ℝ} (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (regNorm β) ((regNorm β r)⁻¹ • innerSL ℝ r) r := by
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + β)
      (2 • innerSL ℝ r) r :=
    (hasStrictFDerivAt_norm_sq r).hasFDerivAt.add_const β
  have hne : ‖r‖ ^ 2 + β ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) hβ).ne'
  have hsqrt := hsq.sqrt hne
  have hcoeff :
      (1 / (2 * Real.sqrt (‖r‖ ^ 2 + β))) • (2 • innerSL ℝ r) =
        (regNorm β r)⁻¹ • innerSL ℝ r := by
    ext v
    have hpos : Real.sqrt (‖r‖ ^ 2 + β) ≠ 0 := (regNorm_pos hβ r).ne'
    simp only [smul_apply, smul_eq_mul, regNorm_def, two_smul, add_apply]
    field_simp [hpos]
    ring
  rw [← hcoeff]
  exact hsqrt

/-- Exact Fréchet derivative of $x \mapsto x / |x|_\beta$ at every $r \in \mathbb{R}^d$ for
$\beta > 0$, given by `newtonMatrix β r`. -/
theorem hasFDerivAt_regUnitFlux {d : ℕ} {β : ℝ} (hβ : 0 < β) (r : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (regUnitFlux β) (newtonMatrix β r) r := by
  have hr : regNorm β r ≠ 0 := regNorm_ne_zero hβ r
  have hinv :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (regNorm β x)⁻¹)
        ((-(regNorm β r ^ 2)⁻¹) • ((regNorm β r)⁻¹ • innerSL ℝ r)) r := by
    have h1 := (hasDerivAt_inv hr).comp_hasFDerivAt r (hasFDerivAt_regNorm hβ r)
    simpa only [Function.comp_def, smul_smul] using h1
  have hprod := hinv.fun_smul (hasFDerivAt_id r)
  have hderiv :
      (regNorm β r)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((-(regNorm β r ^ 2)⁻¹) • ((regNorm β r)⁻¹ • innerSL ℝ r)).smulRight r =
        newtonMatrix β r := by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, newtonMatrix_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    ring
  rw [← hderiv]
  exact hprod

/-- Exact Fréchet derivative of $x \mapsto \alpha x / |x|_\beta$ at every $r \in \mathbb{R}^d$
for $\beta > 0$. -/
theorem hasFDerivAt_regFlux {d : ℕ} (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (regFlux α β) (α • newtonMatrix β r) r := by
  exact (hasFDerivAt_regUnitFlux hβ r).const_smul α

/-- Symmetry of $H(r)$: $\langle H(r) u, v \rangle = \langle u, H(r) v \rangle$. -/
theorem newtonMatrix_symm {d : ℕ} (β : ℝ) (r u v : EuclideanSpace ℝ (Fin d)) :
    ⟪newtonMatrix β r u, v⟫_ℝ = ⟪u, newtonMatrix β r v⟫_ℝ := by
  simp only [newtonMatrix_apply, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm u r, real_inner_comm v r]
  ring

/-- Symmetry of $H(r)^{-1}$: $\langle H(r)^{-1} u, v \rangle = \langle u, H(r)^{-1} v \rangle$. -/
theorem newtonMatrixInv_symm {d : ℕ} (β : ℝ) (r u v : EuclideanSpace ℝ (Fin d)) :
    ⟪newtonMatrixInv β r u, v⟫_ℝ = ⟪u, newtonMatrixInv β r v⟫_ℝ := by
  simp only [newtonMatrixInv_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm u r, real_inner_comm v r]
  ring

/-- Quadratic form bounds for $H(r)$ when $\beta > 0$:
$(\beta / |r|_\beta^3) \|\xi\|^2 \le \langle H(r)\xi, \xi \rangle \le (1 / |r|_\beta) \|\xi\|^2$. -/
theorem newtonMatrix_quad_bounds {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r ξ : EuclideanSpace ℝ (Fin d)) :
    (β / regNorm β r ^ 3) * ‖ξ‖ ^ 2 ≤ ⟪newtonMatrix β r ξ, ξ⟫_ℝ ∧
      ⟪newtonMatrix β r ξ, ξ⟫_ℝ ≤ (1 / regNorm β r) * ‖ξ‖ ^ 2 := by
  have hr : 0 < regNorm β r := regNorm_pos hβ r
  have hinv_nonneg : 0 ≤ (regNorm β r)⁻¹ := inv_nonneg.mpr hr.le
  have hsq : regNorm β r ^ 2 = ‖r‖ ^ 2 + β := regNorm_sq hβ.le r
  have hcs := inner_sq_le_norm_sq_mul r ξ
  have hform :
      ⟪newtonMatrix β r ξ, ξ⟫_ℝ =
        (regNorm β r)⁻¹ * (‖ξ‖ ^ 2 - (regNorm β r ^ 2)⁻¹ * ⟪r, ξ⟫_ℝ ^ 2) := by
    simp only [newtonMatrix_apply, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]
    rw [real_inner_comm ξ r]
    ring
  rw [hform]
  constructor
  · have h_num : (β / regNorm β r ^ 2) * ‖ξ‖ ^ 2 ≤
        ‖ξ‖ ^ 2 - (regNorm β r ^ 2)⁻¹ * ⟪r, ξ⟫_ℝ ^ 2 := by
      rw [← sub_nonneg]
      have h_eq :
          ‖ξ‖ ^ 2 - (regNorm β r ^ 2)⁻¹ * ⟪r, ξ⟫_ℝ ^ 2 - β / regNorm β r ^ 2 * ‖ξ‖ ^ 2 =
            (regNorm β r ^ 2)⁻¹ * (‖r‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪r, ξ⟫_ℝ ^ 2) := by
        field_simp [hr.ne']
        rw [hsq]
        ring
      rw [h_eq]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sub_nonneg.mpr hcs)
    calc
      (β / regNorm β r ^ 3) * ‖ξ‖ ^ 2 = (regNorm β r)⁻¹ * ((β / regNorm β r ^ 2) * ‖ξ‖ ^ 2) := by
        field_simp [hr.ne']
      _ ≤ (regNorm β r)⁻¹ * (‖ξ‖ ^ 2 - (regNorm β r ^ 2)⁻¹ * ⟪r, ξ⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left h_num hinv_nonneg
  · calc
      (regNorm β r)⁻¹ * (‖ξ‖ ^ 2 - (regNorm β r ^ 2)⁻¹ * ⟪r, ξ⟫_ℝ ^ 2)
        ≤ (regNorm β r)⁻¹ * ‖ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hinv_nonneg
          exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))
      _ = (1 / regNorm β r) * ‖ξ‖ ^ 2 := by rw [one_div]

/-- Rayleigh quotient bounds for $H(r)$ when $\beta > 0$ and $\xi \neq 0$:
$\beta / |r|_\beta^3 \le \langle H(r)\xi, \xi \rangle / \|\xi\|^2 \le 1 / |r|_\beta$. -/
theorem newtonMatrix_rayleigh_bounds {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    β / regNorm β r ^ 3 ≤ ⟪newtonMatrix β r ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2 ∧
      ⟪newtonMatrix β r ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2 ≤ 1 / regNorm β r := by
  have hnorm_sq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  obtain ⟨hlo, hhi⟩ := newtonMatrix_quad_bounds hβ r ξ
  exact ⟨(le_div_iff₀ hnorm_sq).mpr hlo, (div_le_iff₀ hnorm_sq).mpr hhi⟩

/-- Quadratic form bounds for $H(r)^{-1}$ when $\beta > 0$:
$|r|_\beta \|\xi\|^2 \le \langle H(r)^{-1}\xi, \xi \rangle \le (|r|_\beta^3 / \beta) \|\xi\|^2$. -/
theorem newtonMatrixInv_quad_bounds {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (r ξ : EuclideanSpace ℝ (Fin d)) :
    regNorm β r * ‖ξ‖ ^ 2 ≤ ⟪newtonMatrixInv β r ξ, ξ⟫_ℝ ∧
      ⟪newtonMatrixInv β r ξ, ξ⟫_ℝ ≤ (regNorm β r ^ 3 / β) * ‖ξ‖ ^ 2 := by
  have hr : 0 < regNorm β r := regNorm_pos hβ r
  have hsq : regNorm β r ^ 2 = ‖r‖ ^ 2 + β := regNorm_sq hβ.le r
  have hcs := inner_sq_le_norm_sq_mul r ξ
  have hform :
      ⟪newtonMatrixInv β r ξ, ξ⟫_ℝ =
        regNorm β r * (‖ξ‖ ^ 2 + β⁻¹ * ⟪r, ξ⟫_ℝ ^ 2) := by
    simp only [newtonMatrixInv_apply, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]
    rw [real_inner_comm ξ r]
    ring
  rw [hform]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg _))) hr.le
  · have h_up : ‖ξ‖ ^ 2 + β⁻¹ * ⟪r, ξ⟫_ℝ ^ 2 ≤ (regNorm β r ^ 2 / β) * ‖ξ‖ ^ 2 := by
      have h_eq :
          (regNorm β r ^ 2 / β) * ‖ξ‖ ^ 2 - (‖ξ‖ ^ 2 + β⁻¹ * ⟪r, ξ⟫_ℝ ^ 2) =
            β⁻¹ * (‖r‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪r, ξ⟫_ℝ ^ 2) := by
        field_simp [hβ.ne']
        rw [hsq]
        ring
      rw [← sub_nonneg, h_eq]
      exact mul_nonneg (inv_nonneg.mpr hβ.le) (sub_nonneg.mpr hcs)
    calc
      regNorm β r * (‖ξ‖ ^ 2 + β⁻¹ * ⟪r, ξ⟫_ℝ ^ 2)
        ≤ regNorm β r * ((regNorm β r ^ 2 / β) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_up hr.le
      _ = (regNorm β r ^ 3 / β) * ‖ξ‖ ^ 2 := by ring

/-- Attainment of the lower Rayleigh bound at $\xi = r$ ($r \neq 0$). -/
theorem newtonMatrix_rayleigh_lower_eq {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {r : EuclideanSpace ℝ (Fin d)} (hr : r ≠ 0) :
    ⟪newtonMatrix β r r, r⟫_ℝ / ‖r‖ ^ 2 = β / regNorm β r ^ 3 := by
  have hrpos : regNorm β r ≠ 0 := regNorm_ne_zero hβ r
  have hnorm : ‖r‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hr)).ne'
  have hsq : regNorm β r ^ 2 = ‖r‖ ^ 2 + β := regNorm_sq hβ.le r
  simp only [newtonMatrix_apply, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    starRingEnd_apply, star_trivial]
  field_simp [hrpos, hnorm]
  rw [hsq]
  ring

/-- Attainment of the upper Rayleigh bound for nonzero $\xi \perp r$. -/
theorem newtonMatrix_rayleigh_upper_eq {d : ℕ} (β : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0)
    (horth : ⟪r, ξ⟫_ℝ = 0) :
    ⟪newtonMatrix β r ξ, ξ⟫_ℝ / ‖ξ‖ ^ 2 = 1 / regNorm β r := by
  have hnorm : ‖ξ‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hξ)).ne'
  simp only [newtonMatrix_apply, horth, zero_smul, smul_zero, sub_zero, inner_smul_left,
    real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, one_div]
  field_simp [hnorm]

/-- Uniform ellipticity of $H(r)$ for $r \in \mathbf{L}^\infty(\Omega)$ and $\beta > 0$. -/
theorem newtonMatrix_uniform_elliptic_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {β : ℝ} (hβ : 0 < β)
    (r : Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), ∀ ξ : EuclideanSpace ℝ (Fin d),
      (β / (Real.sqrt (‖r‖ ^ 2 + β)) ^ 3) * ‖ξ‖ ^ 2 ≤ ⟪newtonMatrix β (r x) ξ, ξ⟫_ℝ ∧
        ⟪newtonMatrix β (r x) ξ, ξ⟫_ℝ ≤ (1 / Real.sqrt β) * ‖ξ‖ ^ 2 := by
  filter_upwards [Lp.ae_norm_le_norm_top r] with x hx ξ
  obtain ⟨hlo, hhi⟩ := newtonMatrix_quad_bounds hβ (r x) ξ
  have hrx_pos : 0 < regNorm β (r x) := regNorm_pos hβ (r x)
  have hrx_le : regNorm β (r x) ≤ Real.sqrt (‖r‖ ^ 2 + β) := by
    rw [regNorm_def]
    exact Real.sqrt_le_sqrt (add_le_add_left
      (sq_le_sq' (by linarith [norm_nonneg (r x), norm_nonneg r]) hx) β)
  have hpow_le : regNorm β (r x) ^ 3 ≤ (Real.sqrt (‖r‖ ^ 2 + β)) ^ 3 :=
    pow_le_pow_left₀ hrx_pos.le hrx_le 3
  have hlo_const : β / (Real.sqrt (‖r‖ ^ 2 + β)) ^ 3 ≤ β / regNorm β (r x) ^ 3 :=
    div_le_div_of_nonneg_left hβ.le (pow_pos hrx_pos 3) hpow_le
  have hhi_const : 1 / regNorm β (r x) ≤ 1 / Real.sqrt β :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hβ) (sqrt_le_regNorm β (r x))
  exact ⟨(mul_le_mul_of_nonneg_right hlo_const (sq_nonneg _)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hhi_const (sq_nonneg _))⟩

end FluxAndMatrix

end Papers.arxiv_2208_01390
