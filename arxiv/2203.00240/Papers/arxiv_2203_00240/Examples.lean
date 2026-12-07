module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha Saxena, J. P. Jaiswal, K. R.
   Pardasani, "Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition
   in Banach Spaces", arXiv:2203.00240 (v1), https://arxiv.org/abs/2203.00240. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2203_00240.Defs
public import Papers.arxiv_2203_00240.RayAverage
public import Papers.arxiv_2203_00240.SpecialKappa
public import Papers.arxiv_2203_00240.Uniqueness
public import Papers.arxiv_2203_00240.WeakAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Numerical Examples on $\mathbb{R}^3$ and $C([0, 1], \mathbb{R})$

This module formalizes the motivational and numerical benchmark examples from Section 1 and
Section 6 (Examples 6.1 and 6.2) of `arXiv:2203.00240v1` under standard Lean axioms,
constructing concrete non-degenerate intended-domain witnesses instantiating the paper's
convergence and uniqueness theorems across Euclidean $\mathbb{R}^3$ and the infinite-dimensional
Banach space $C([0, 1], \mathbb{R})$.

## Main declarations

* `Papers.arxiv_2203_00240.example61Op`, `Papers.arxiv_2203_00240.example61FDeriv`,
  `Papers.arxiv_2203_00240.isCenterLipschitz_example61Op`,
  `Papers.arxiv_2203_00240.isPairwiseLipschitz_example61Op_one`,
  `Papers.arxiv_2203_00240.isPairwiseLipschitz_example61Op_restricted`,
  `Papers.arxiv_2203_00240.example61_kappa_strict_order`,
  `Papers.arxiv_2203_00240.example61_one_step_radii_strict_order`,
  `Papers.arxiv_2203_00240.example61_repaired_radii_strict_order`,
  `Papers.arxiv_2203_00240.example61_convergence_and_uniqueness`: the benchmark operator
  $w \mapsto (e^{w_0} - 1, \frac{e - 1}{2} w_1^2 + w_1, w_2)$ on `EuclideanSpace ℝ (Fin 3)`,
  its diagonal Fréchet derivative, global and restricted Lipschitz constants, strict radius
  orderings, fifth-order convergence on $B(0, \delta_{2,\mathrm{rep}})$, and uniqueness on
  $B(0, 1)$.
* `Papers.arxiv_2203_00240.example62Op`, `Papers.arxiv_2203_00240.example62FDeriv`,
  `Papers.arxiv_2203_00240.isAverageCenterLipschitz_example62Op`,
  `Papers.arxiv_2203_00240.isRayAverageLipschitz_example62Op`,
  `Papers.arxiv_2203_00240.isCrossRayAverageLipschitz_example62Op`,
  `Papers.arxiv_2203_00240.example62_affine_convergence`,
  `Papers.arxiv_2203_00240.example62_uniqueness`,
  `Papers.arxiv_2203_00240.example62_witness_theorem_3_1`: the nonlinear Hammerstein integral
  operator $h(x) - x \int_0^1 \tau h(\tau)^3\,d\tau$ on `C(Set.Icc (0 : ℝ) 1, ℝ)`, its Fréchet
  derivative, linear $\kappa_0$- and $\kappa$-average bounds, uniqueness on $B(0, 1)$, and
  concrete non-degenerate instantiation of `theorem_3_1_repaired` at the constant function
  $x_0 \equiv 1/10$ with $y_0 \ne 0$ and $z_0 \ne 0$.

## Source correspondence

* Introductory motivational example (`main.tex` lines 86–100), Remark 5.4(b) ordering, and
  Example 6.1 (`main.tex` lines 886–904) $\leftrightarrow$
  `example61Op`, `example61_kappa_strict_order`, `example61_one_step_radii_strict_order`,
  `example61_repaired_radii_strict_order`, `example61_convergence_and_uniqueness`
  (instantiating `remark_5_4_b_const` and `corollary_4_2`).
* Example 6.2 (`main.tex` lines 906–920) $\leftrightarrow$ `example62Op`,
  `example62_affine_convergence` (instantiating `corollary_4_3_repaired`),
  `example62_uniqueness` (instantiating `corollary_4_4_repaired`), and
  `example62_witness_theorem_3_1` (instantiating `theorem_3_1_repaired`).

## Formalization Notes

* **Three-step vs. one-step radius values in Example 6.1**: Example 6.1 (`main.tex` lines
  888–903) evaluates $\delta_0, \delta_1, \delta_2$ using the one-step Newton formula
  $1 / (2\kappa_0 + \kappa)$ (already disproved for the three-step Newton–Traub iteration in
  `Uniqueness.lean`) rather than the three-step formula $1 / (2\kappa_0 + 3\kappa)$. Below we
  establish the strict ordering $\delta_0 < \delta_1 < \delta_2$ for **both** the displayed
  one-step radii (`example61_one_step_radii_strict_order`) and the repaired three-step radii
  (`example61_repaired_radii_strict_order`), and prove fifth-order convergence on
  $B(0, \delta_{2,\mathrm{rep}})$ via `remark_5_4_b_const`.
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2203_00240

/-! ### Three-Dimensional Euclidean Benchmark Operator -/

section Example61

/-- Three-dimensional nonlinear operator on `EuclideanSpace ℝ (Fin 3)` sending $w$ to
$(e^{w_0} - 1, \frac{e - 1}{2} w_1^2 + w_1, w_2)$. -/
@[expose] noncomputable def example61Op (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.exp (w 0) - 1, ((Real.exp 1 - 1) / 2) * (w 1) ^ 2 + w 1, w 2]

theorem example61Op_def (w : EuclideanSpace ℝ (Fin 3)) :
    example61Op w =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.exp (w 0) - 1, ((Real.exp 1 - 1) / 2) * (w 1) ^ 2 + w 1, w 2] := rfl

@[simp, grind =]
theorem example61Op_apply_zero (w : EuclideanSpace ℝ (Fin 3)) :
    example61Op w 0 = Real.exp (w 0) - 1 := rfl

@[simp, grind =]
theorem example61Op_apply_one (w : EuclideanSpace ℝ (Fin 3)) :
    example61Op w 1 = ((Real.exp 1 - 1) / 2) * (w 1) ^ 2 + w 1 := rfl

@[simp, grind =]
theorem example61Op_apply_two (w : EuclideanSpace ℝ (Fin 3)) :
    example61Op w 2 = w 2 := rfl

@[simp, grind =]
theorem example61Op_zero : example61Op 0 = 0 := by
  ext i
  fin_cases i <;> simp [example61Op]

/-- Diagonal continuous linear map on `EuclideanSpace ℝ (Fin 3)` representing the Fréchet
derivative of `example61Op` at $w$, sending $p$ to
$(p_0 e^{w_0}, p_1 ((e - 1) w_1 + 1), p_2)$. -/
@[expose] noncomputable def example61FDeriv (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (Real.exp (w 0)),
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight ((Real.exp 1 - 1) * w 1 + 1),
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)])

theorem example61FDeriv_def (w : EuclideanSpace ℝ (Fin 3)) :
    example61FDeriv w =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (Real.exp (w 0)),
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight ((Real.exp 1 - 1) * w 1 + 1),
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)]) := rfl

@[simp, grind =]
theorem example61FDeriv_apply_zero (w p : EuclideanSpace ℝ (Fin 3)) :
    example61FDeriv w p 0 = p 0 * Real.exp (w 0) := rfl

@[simp, grind =]
theorem example61FDeriv_apply_one (w p : EuclideanSpace ℝ (Fin 3)) :
    example61FDeriv w p 1 = p 1 * ((Real.exp 1 - 1) * w 1 + 1) := rfl

@[simp, grind =]
theorem example61FDeriv_apply_two (w p : EuclideanSpace ℝ (Fin 3)) :
    example61FDeriv w p 2 = p 2 := rfl

/-- `example61Op` is Fréchet differentiable at every $w \in \mathbb{R}^3$ with diagonal
derivative `example61FDeriv w`. -/
theorem hasFDerivAt_example61Op (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt example61Op (example61FDeriv w) w := by
  let coord : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ) := fun u ↦
    ![Real.exp (u 0) - 1, ((Real.exp 1 - 1) / 2) * (u 1) ^ 2 + u 1, u 2]
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ coord u 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (Real.exp (w 0))) w := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp (w 0)) (w 0) :=
      (Real.hasDerivAt_exp (w 0)).sub_const 1
    have hcomp := hd.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have hclm : Real.exp (w 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toContinuousLinearMap =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (Real.exp (w 0)) := by
      ext p; simp [mul_comm]
    exact hcomp.congr_fderiv hclm
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ coord u 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight ((Real.exp 1 - 1) * w 1 + 1)) w := by
    have hd : HasDerivAt (fun t : ℝ ↦ ((Real.exp 1 - 1) / 2) * t ^ 2 + t)
        ((Real.exp 1 - 1) * w 1 + 1) (w 1) := by
      convert ((hasDerivAt_pow 2 (w 1)).const_mul ((Real.exp 1 - 1) / 2)).add
        (hasDerivAt_id (w 1)) using 2
      · simp
      · push_cast; ring
    have hcomp := hd.comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
    have hclm : ((Real.exp 1 - 1) * w 1 + 1) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toContinuousLinearMap =
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight ((Real.exp 1 - 1) * w 1 + 1) := by
      ext p; simp [mul_comm]
    exact hcomp.congr_fderiv hclm
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ coord u 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hpi : HasFDerivAt coord
      (ContinuousLinearMap.pi
        ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (Real.exp (w 0)),
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight ((Real.exp 1 - 1) * w 1 + 1),
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)]) w := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp w hpi

@[simp]
theorem fderiv_example61Op (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ example61Op w = example61FDeriv w :=
  (hasFDerivAt_example61Op w).fderiv

/-- The Fréchet derivative of `example61Op` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_fderiv_example61Op : Continuous (fderiv ℝ example61Op) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single 0 1)
  let e1 : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single 1 1)
  let e2 : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single 2 1)
  let f0 : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (Real.exp (w 0) • e0)
  let f1 : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (((Real.exp 1 - 1) * w 1 + 1) • e1)
  let f2 : EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e2
  have heq : fderiv ℝ example61Op = fun w ↦ f0 w + f1 w + f2 w := by
    ext w p i
    fin_cases i <;>
      simp [fderiv_example61Op, f0, f1, f2, e0, e1, e2, mul_comm]
  rw [heq]
  have hf0 : Continuous f0 :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))).continuous.comp
      ((Real.continuous_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).smul
        continuous_const)
  have hf1 : Continuous f1 :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).continuous.comp
      (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).add
        continuous_const).smul continuous_const)
  exact (hf0.add hf1).add continuous_const

/-- At the origin $0 \in \mathbb{R}^3$, the Fréchet derivative of `example61Op` is the identity
operator. -/
theorem fderiv_example61Op_zero :
    fderiv ℝ example61Op 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [fderiv_example61Op]
  ext p i
  fin_cases i <;> simp

/-- `fderiv ℝ example61Op 0` is invertible as a continuous linear map. -/
theorem isInvertible_fderiv_example61Op_zero : (fderiv ℝ example61Op 0).IsInvertible := by
  rw [fderiv_example61Op_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), rfl⟩

/-- The inverse of `fderiv ℝ example61Op 0` is the identity operator. -/
theorem inverse_fderiv_example61Op_zero :
    (fderiv ℝ example61Op 0).inverse = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [fderiv_example61Op_zero]
  exact ContinuousLinearMap.inverse_id

private lemma abs_coord_le_norm_fin3 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have habs : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (x i), norm_nonneg x]

private lemma diag_diff_opNorm_le
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (c₀ c₁ c₂ M : ℝ) (hM : 0 ≤ M)
    (happ : ∀ p : EuclideanSpace ℝ (Fin 3),
      L p 0 = p 0 * c₀ ∧ L p 1 = p 1 * c₁ ∧ L p 2 = p 2 * c₂)
    (hc₀ : |c₀| ≤ M) (hc₁ : |c₁| ≤ M) (hc₂ : |c₂| ≤ M) :
    ‖L‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound L hM fun p ↦ ?_
  obtain ⟨hp0, hp1, hp2⟩ := happ p
  have h0 : c₀ ^ 2 ≤ M ^ 2 := by rw [← sq_abs c₀]; nlinarith [abs_nonneg c₀]
  have h1 : c₁ ^ 2 ≤ M ^ 2 := by rw [← sq_abs c₁]; nlinarith [abs_nonneg c₁]
  have h2 : c₂ ^ 2 ≤ M ^ 2 := by rw [← sq_abs c₂]; nlinarith [abs_nonneg c₂]
  have hp_sq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hmul : (M * ‖p‖) ^ 2 = M ^ 2 * ‖p‖ ^ 2 := mul_pow M ‖p‖ 2
  have hnorm_sq : ‖L p‖ ^ 2 ≤ (M * ‖p‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hp0, hp1, hp2, hmul, hp_sq]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  nlinarith [norm_nonneg (L p), mul_nonneg hM (norm_nonneg p)]

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ (Real.exp 1 - 1) * |x| := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx1 : x ≤ 1 := (abs_le.mp hx).2
    have hge : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (sub_nonneg.mpr hx1) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg hx0]
    linarith
  · have hlt1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx0
    have hlow : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    rw [abs_of_neg (sub_neg.mpr hlt1), abs_of_neg hx0]
    nlinarith

private lemma abs_exp_sub_exp_le {a b r : ℝ} (ha : a ≤ r) (hb : b ≤ r) :
    |Real.exp a - Real.exp b| ≤ Real.exp r * |a - b| := by
  have aux : ∀ x y : ℝ, x ≤ y → y ≤ r → Real.exp y - Real.exp x ≤ Real.exp r * (y - x) := by
    intro x y hxy hyr
    have h1 : (x - y) + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
    have hmul : ((x - y) + 1) * Real.exp y ≤ Real.exp x := by
      calc
        ((x - y) + 1) * Real.exp y ≤ Real.exp (x - y) * Real.exp y :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
        _ = Real.exp x := by rw [← Real.exp_add]; ring_nf
    have hexp_le : Real.exp y ≤ Real.exp r := Real.exp_le_exp.mpr hyr
    nlinarith
  rcases le_total a b with hab | hba
  · rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      ← abs_neg (a - b), neg_sub, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aux a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact aux b a hba ha

/-- `example61Op` satisfies the normalized center Lipschitz condition on $B(0, 1)$ with constant
$\kappa_0 = \frac{e - 1}{2}$. -/
theorem isCenterLipschitz_example61Op :
    IsCenterLipschitz example61Op 0 1 ((Real.exp 1 - 1) / 2) := by
  rw [isCenterLipschitz_iff]
  intro w hw
  have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  rw [inverse_fderiv_example61Op_zero, ContinuousLinearMap.id_comp, fderiv_example61Op_zero,
    fderiv_example61Op, radialDist_def, sub_zero]
  have hM : 0 ≤ (Real.exp 1 - 1) * ‖w‖ := mul_nonneg he1_pos.le (norm_nonneg w)
  have hbound :
      ‖example61FDeriv w - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))‖ ≤
        (Real.exp 1 - 1) * ‖w‖ := by
    refine diag_diff_opNorm_le _ (Real.exp (w 0) - 1) ((Real.exp 1 - 1) * w 1) 0
      ((Real.exp 1 - 1) * ‖w‖) hM (fun p ↦ ?_) ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
    · have hw0 : |w 0| ≤ 1 := (abs_coord_le_norm_fin3 w 0).trans hw_norm.le
      exact (abs_exp_sub_one_le hw0).trans
        (mul_le_mul_of_nonneg_left (abs_coord_le_norm_fin3 w 0) he1_pos.le)
    · rw [abs_mul, abs_of_pos he1_pos]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_norm_fin3 w 1) he1_pos.le
    · simp [hM]
  exact hbound.trans_eq (by ring)

private lemma isPairwiseLipschitz_example61Op_of_exp_ge {r : ℝ}
    (hr : 0 < r) (hexp_ge : Real.exp 1 - 1 ≤ Real.exp r) :
    IsPairwiseLipschitz example61Op 0 r (Real.exp r / 2) := by
  rw [isPairwiseLipschitz_iff]
  intro u hu v hv
  have hu_lt : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hv_lt : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
  rw [inverse_fderiv_example61Op_zero, ContinuousLinearMap.id_comp, fderiv_example61Op,
    fderiv_example61Op]
  have hM : 0 ≤ Real.exp r * ‖u - v‖ := mul_nonneg (Real.exp_pos r).le (norm_nonneg _)
  have hbound : ‖example61FDeriv u - example61FDeriv v‖ ≤ Real.exp r * ‖u - v‖ := by
    refine diag_diff_opNorm_le _ (Real.exp (u 0) - Real.exp (v 0))
      ((Real.exp 1 - 1) * (u 1 - v 1)) 0 (Real.exp r * ‖u - v‖) hM (fun p ↦ ?_) ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
    · have hu0 : u 0 ≤ r := (le_abs_self _).trans ((abs_coord_le_norm_fin3 u 0).trans hu_lt.le)
      have hv0 : v 0 ≤ r := (le_abs_self _).trans ((abs_coord_le_norm_fin3 v 0).trans hv_lt.le)
      have h0 := abs_exp_sub_exp_le hu0 hv0
      have hcoord : |u 0 - v 0| ≤ ‖u - v‖ := abs_coord_le_norm_fin3 (u - v) 0
      exact h0.trans (mul_le_mul_of_nonneg_left hcoord (Real.exp_pos r).le)
    · have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
      have h1 : |(Real.exp 1 - 1) * (u 1 - v 1)| = (Real.exp 1 - 1) * |(u - v) 1| := by
        rw [abs_mul, abs_of_pos he1_pos]; rfl
      rw [h1]
      exact (mul_le_mul hexp_ge (abs_coord_le_norm_fin3 (u - v) 1) (abs_nonneg _)
        (Real.exp_pos r).le)
    · simpa using hM
  have _ := hr
  exact hbound.trans_eq (by ring)

/-- `example61Op` satisfies the normalized pairwise Lipschitz condition on $B(0, 1)$ with constant
$\kappa = \frac{e}{2}$. -/
theorem isPairwiseLipschitz_example61Op_one :
    IsPairwiseLipschitz example61Op 0 1 (Real.exp 1 / 2) :=
  isPairwiseLipschitz_example61Op_of_exp_ge zero_lt_one (by linarith)

/-- Strict ordering $\frac{e - 1}{2} < \frac{e^{1/(e - 1)}}{2} < \frac{e}{2}$ between the center,
restricted-ball, and unit-ball Lipschitz constants of `example61Op`. -/
theorem example61_kappa_strict_order :
    (Real.exp 1 - 1) / 2 < Real.exp (1 / (Real.exp 1 - 1)) / 2 ∧
      Real.exp (1 / (Real.exp 1 - 1)) / 2 < Real.exp 1 / 2 := by
  have he_gt := Real.exp_one_gt_d9
  have he_lt := Real.exp_one_lt_d9
  have hs_pos : 0 < 1 / (Real.exp 1 - 1) := one_div_pos.mpr (by linarith)
  have hs_gt : (25 : ℝ) / 43 < 1 / (Real.exp 1 - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hsum := Real.sum_le_exp_of_nonneg hs_pos.le 3
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial, pow_one, mul_one, Nat.cast_one, div_one] at hsum
  have h1 : Real.exp 1 - 1 < Real.exp (1 / (Real.exp 1 - 1)) := by nlinarith
  have hs_lt_one : 1 / (Real.exp 1 - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h2 : Real.exp (1 / (Real.exp 1 - 1)) < Real.exp 1 := Real.exp_lt_exp.mpr hs_lt_one
  exact ⟨by linarith, by linarith⟩

/-- On the restricted ball $B(0, \frac{1}{e - 1})$, `example61Op` satisfies the normalized
pairwise Lipschitz condition with strictly smaller constant
$\overline{\kappa} = \frac{e^{1/(e - 1)}}{2}$. -/
theorem isPairwiseLipschitz_example61Op_restricted :
    IsPairwiseLipschitz example61Op 0 (1 / (Real.exp 1 - 1))
      (Real.exp (1 / (Real.exp 1 - 1)) / 2) := by
  have he1_pos : 0 < Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
  have hlt := example61_kappa_strict_order.1
  exact isPairwiseLipschitz_example61Op_of_exp_ge (one_div_pos.mpr he1_pos) (by linarith)

/-- Strict ordering $\delta_0 < \delta_1 < \delta_2$ for the one-step radii
$\frac{1}{3\kappa} < \frac{1}{2\kappa_0 + \kappa} < \frac{1}{2\kappa_0 + \overline{\kappa}}$
associated with `example61Op`. -/
theorem example61_one_step_radii_strict_order :
    let κ₀ := (Real.exp 1 - 1) / 2
    let κ := Real.exp 1 / 2
    let κBar := Real.exp (1 / (Real.exp 1 - 1)) / 2
    1 / (3 * κ) < 1 / (2 * κ₀ + κ) ∧
      1 / (2 * κ₀ + κ) < 1 / (2 * κ₀ + κBar) := by
  dsimp only
  obtain ⟨h1, h2⟩ := example61_kappa_strict_order
  have hκ₀_pos : 0 < (Real.exp 1 - 1) / 2 := by linarith [Real.exp_one_gt_two]
  have hκBar_pos : 0 < Real.exp (1 / (Real.exp 1 - 1)) / 2 := by positivity
  exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

/-- Strict ordering $\delta_{0,\mathrm{rep}} < \delta_{1,\mathrm{rep}} < \delta_{2,\mathrm{rep}} <
\frac{1}{e - 1}$ for the repaired three-step Newton–Traub convergence radii
$\frac{1}{2\kappa_0 + 3\kappa}$ associated with `example61Op`. -/
theorem example61_repaired_radii_strict_order :
    let κ₀ := (Real.exp 1 - 1) / 2
    let κ := Real.exp 1 / 2
    let κBar := Real.exp (1 / (Real.exp 1 - 1)) / 2
    let δ₀_rep := 1 / (2 * κ + 3 * κ)
    let δ₁_rep := 1 / (2 * κ₀ + 3 * κ)
    let δ₂_rep := 1 / (2 * κ₀ + 3 * κBar)
    0 < δ₀_rep ∧ δ₀_rep < δ₁_rep ∧ δ₁_rep < δ₂_rep ∧ δ₂_rep < 1 / (Real.exp 1 - 1) := by
  dsimp only
  obtain ⟨h1, h2⟩ := example61_kappa_strict_order
  have hκ₀_pos : 0 < (Real.exp 1 - 1) / 2 := by linarith [Real.exp_one_gt_two]
  have hκBar_pos : 0 < Real.exp (1 / (Real.exp 1 - 1)) / 2 := by positivity
  have hκ_pos : 0 < Real.exp 1 / 2 := by positivity
  refine ⟨by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_lt_one_div_of_lt (by positivity) (by linarith),
    one_div_lt_one_div_of_lt (by linarith) (by linarith)⟩

/-- Fifth-order local convergence of the three-step Newton–Traub iteration for `example61Op` on
$B(0, \delta_{2,\mathrm{rep}})$ via `remark_5_4_b_const`, together with uniqueness of the root $0$
across the full unit ball $B(0, 1)$ via `corollary_4_2`. -/
theorem example61_convergence_and_uniqueness :
    let κ₀ := (Real.exp 1 - 1) / 2
    let κBar := Real.exp (1 / (Real.exp 1 - 1)) / 2
    let δ₂_rep := 1 / (2 * κ₀ + 3 * κBar)
    0 < δ₂_rep ∧
      (∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ₂_rep,
        (∀ t : ℕ, newtonTraubIter example61Op x₀ t ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ₂_rep) ∧
          (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
            ∀ t : ℕ, radialDist 0 (newtonTraubIter example61Op x₀ t) ≤
              E ^ (5 ^ t - 1) * radialDist 0 x₀) ∧
          Tendsto (newtonTraubIter example61Op x₀) atTop
            (nhds (0 : EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ yStar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        example61Op yStar = 0 → yStar = 0) := by
  dsimp only
  let κ₀ := (Real.exp 1 - 1) / 2
  let κ := Real.exp 1 / 2
  let κBar := Real.exp (1 / (Real.exp 1 - 1)) / 2
  let δ₂_rep := 1 / (2 * κ₀ + 3 * κBar)
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; linarith
  have hκBar_pos : 0 < κBar := by dsimp [κBar]; positivity
  have hκBar_lt : κBar < κ := example61_kappa_strict_order.2
  have h2κ₀_eq : 1 / (2 * κ₀) = 1 / (Real.exp 1 - 1) := by dsimp [κ₀]; ring
  have hrec_lt_one : 1 / (Real.exp 1 - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hδ₂_lt_rec : δ₂_rep < 1 / (Real.exp 1 - 1) := example61_repaired_radii_strict_order.2.2.2
  have hmin_eq : min (1 : ℝ) (1 / (2 * κ₀)) = 1 / (Real.exp 1 - 1) := by
    rw [h2κ₀_eq, min_eq_right hrec_lt_one.le]
  have hLipMin : IsPairwiseLipschitz example61Op 0 (min 1 (1 / (2 * κ₀))) κBar := by
    rw [hmin_eq]
    exact isPairwiseLipschitz_example61Op_restricted
  have hDiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      DifferentiableAt ℝ example61Op x :=
    fun x _ ↦ (hasFDerivAt_example61Op x).differentiableAt
  obtain ⟨_, _, _, hδ₂_pos, hConv⟩ :=
    remark_5_4_b_const hκ₀_pos hκBar_pos hκBar_lt rfl (hδ₂_lt_rec.trans hrec_lt_one).le
      example61Op_zero hDiff continuous_fderiv_example61Op.continuousOn
      isInvertible_fderiv_example61Op_zero isCenterLipschitz_example61Op hLipMin
  have hCenterOne : IsCenterLipschitz example61Op 0 1 1 := by
    rw [isCenterLipschitz_iff]
    intro x hx
    refine ((isCenterLipschitz_iff.mp isCenterLipschitz_example61Op) x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (radialDist_nonneg 0 x)
  have hUniq := corollary_4_2 zero_lt_one (by norm_num : (1 : ℝ) = 1 / 1) example61Op_zero
    hDiff continuous_fderiv_example61Op.continuousOn isInvertible_fderiv_example61Op_zero
    hCenterOne
  exact ⟨hδ₂_pos, hConv, hUniq⟩

end Example61

/-! ### Nonlinear Hammerstein Integral Operator on $C([0, 1], \mathbb{R})$ -/

section Example62

/-- Coordinate inclusion $x \mapsto x$ as an element of `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[expose] def iccIdMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ), continuous_subtype_val⟩

@[simp]
lemma iccIdMap_apply (x : Icc (0 : ℝ) 1) : iccIdMap x = (x : ℝ) := rfl

/-- Nonlinear Hammerstein integral operator on `C(Set.Icc (0 : ℝ) 1, ℝ)` defined by
$(T h)(x) = h(x) - x \int_0^1 \tau h(\mathrm{proj}_{[0,1]}(\tau))^3\,d\tau$. -/
@[expose] noncomputable def example62Op (h : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ h x - (x : ℝ) * ∫ τ in (0 : ℝ)..1, τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3,
    h.continuous.sub (continuous_subtype_val.mul continuous_const)⟩

theorem example62Op_def (h : C(Icc (0 : ℝ) 1, ℝ)) :
    example62Op h =
      ⟨fun x ↦ h x - (x : ℝ) * ∫ τ in (0 : ℝ)..1, τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3,
        h.continuous.sub (continuous_subtype_val.mul continuous_const)⟩ := rfl

@[simp, grind =]
theorem example62Op_apply (h : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    example62Op h x =
      h x - (x : ℝ) * ∫ τ in (0 : ℝ)..1, τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3 := rfl

@[simp, grind =]
theorem example62Op_zero : example62Op 0 = 0 := by
  ext x
  simp

private lemma integral_id_zero_one : (∫ τ in (0 : ℝ)..1, τ) = 1 / 2 := by
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) τ τ := fun τ _ ↦ by
    convert (hasDerivAt_pow 2 τ).div_const 2 using 1
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma integral_tau_mul_le {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : Continuous f) (_hM : 0 ≤ M) (hf_le : ∀ τ ∈ Icc (0 : ℝ) 1, |f τ| ≤ M) :
    |∫ τ in (0 : ℝ)..1, τ * f τ| ≤ (1 / 2) * M := by
  have hInt1 : IntervalIntegrable (fun τ : ℝ ↦ |τ * f τ|) volume 0 1 :=
    (continuous_id.mul hf_cont).abs.intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun τ : ℝ ↦ τ * M) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  calc
    |∫ τ in (0 : ℝ)..1, τ * f τ|
      ≤ ∫ τ in (0 : ℝ)..1, |τ * f τ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ τ in (0 : ℝ)..1, τ * M := by
        refine intervalIntegral.integral_mono_on zero_le_one hInt1 hInt2 fun τ hτ ↦ ?_
        rw [abs_mul, abs_of_nonneg hτ.1]
        exact mul_le_mul_of_nonneg_left (hf_le τ hτ) hτ.1
    _ = (1 / 2) * M := by
        rw [intervalIntegral.integral_mul_const, integral_id_zero_one]

private lemma continuous_example62_integrand (h p : C(Icc (0 : ℝ) 1, ℝ)) :
    Continuous (fun τ : ℝ ↦
      τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) := by
  fun_prop

private lemma continuous_example62_factor (h p : C(Icc (0 : ℝ) 1, ℝ)) :
    Continuous (fun τ : ℝ ↦
      (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) := by
  fun_prop

/-- Bounded linear functional $p \mapsto \int_0^1 \tau h(\mathrm{proj}_{[0,1]}(\tau))^2
p(\mathrm{proj}_{[0,1]}(\tau))\,d\tau$ on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[expose] noncomputable def example62LinearFunctional (h : C(Icc (0 : ℝ) 1, ℝ)) :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun p ↦
        ∫ τ in (0 : ℝ)..1,
          τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)
      map_add' := fun p q ↦ by
        have hp : IntervalIntegrable
            (fun τ : ℝ ↦ τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
              p (Set.projIcc 0 1 zero_le_one τ)) volume 0 1 :=
          (continuous_example62_integrand h p).intervalIntegrable 0 1
        have hq : IntervalIntegrable
            (fun τ : ℝ ↦ τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
              q (Set.projIcc 0 1 zero_le_one τ)) volume 0 1 :=
          (continuous_example62_integrand h q).intervalIntegrable 0 1
        rw [← intervalIntegral.integral_add hp hq]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [ContinuousMap.add_apply]; ring
      map_smul' := fun c p ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        ring }
    ((1 / 2) * ‖h‖ ^ 2)
    (fun p ↦ by
      rw [Real.norm_eq_abs]
      have hb := integral_tau_mul_le
        (f := fun τ ↦ (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
          p (Set.projIcc 0 1 zero_le_one τ))
        (M := ‖h‖ ^ 2 * ‖p‖)
        (continuous_example62_factor h p) (by positivity)
        (fun τ _ ↦ by
          rw [abs_mul, abs_pow]
          have hh : |h (Set.projIcc 0 1 zero_le_one τ)| ≤ ‖h‖ :=
            h.norm_coe_le_norm _
          have hp : |p (Set.projIcc 0 1 zero_le_one τ)| ≤ ‖p‖ :=
            p.norm_coe_le_norm _
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh 2) hp
            (abs_nonneg _) (sq_nonneg _))
      have hb' : |∫ τ in (0 : ℝ)..1,
          τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)| ≤
          (1 / 2) * (‖h‖ ^ 2 * ‖p‖) := by
        simpa only [mul_assoc] using hb
      calc
        |∫ τ in (0 : ℝ)..1,
            τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)|
          ≤ (1 / 2) * (‖h‖ ^ 2 * ‖p‖) := hb'
        _ = (1 / 2) * ‖h‖ ^ 2 * ‖p‖ := by ring)

private lemma example62LinearFunctional_apply (h p : C(Icc (0 : ℝ) 1, ℝ)) :
    example62LinearFunctional h p =
      ∫ τ in (0 : ℝ)..1,
        τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ) :=
  rfl

/-- Continuous linear Fréchet derivative operator of `example62Op` at $h$, given by
$(D_h p)(x) = p(x) - 3 x \int_0^1 \tau h(\mathrm{proj}_{[0,1]}(\tau))^2
p(\mathrm{proj}_{[0,1]}(\tau))\,d\tau$. -/
@[expose] noncomputable def example62FDeriv (h : C(Icc (0 : ℝ) 1, ℝ)) :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  ContinuousLinearMap.id ℝ (C(Icc (0 : ℝ) 1, ℝ)) -
    ((3 : ℝ) • example62LinearFunctional h).smulRight iccIdMap

@[simp, grind =]
theorem example62FDeriv_apply (h p : C(Icc (0 : ℝ) 1, ℝ)) (x : Icc (0 : ℝ) 1) :
    example62FDeriv h p x =
      p x - 3 * (x : ℝ) *
        ∫ τ in (0 : ℝ)..1,
          τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ) := by
  simp only [example62FDeriv, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, iccIdMap_apply,
    example62LinearFunctional_apply]
  ring

/-- `example62Op` is Fréchet differentiable at every $h \in C([0, 1], \mathbb{R})$ with derivative
`example62FDeriv h`. -/
theorem hasFDerivAt_example62Op (h : C(Icc (0 : ℝ) 1, ℝ)) :
    HasFDerivAt example62Op (example62FDeriv h) h := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Tendsto (fun p : C(Icc (0 : ℝ) 1, ℝ) ↦ (3 / 2) * ‖h‖ * ‖p‖ + (1 / 2) * ‖p‖ ^ 2)
      (nhds 0) (nhds 0) := by
    convert ((continuous_const.mul continuous_norm).add
      (continuous_const.mul (continuous_norm.pow 2))).continuousAt.tendsto using 2
    simp
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with p hp
  have hrem_le :
      ‖example62Op (h + p) - example62Op h - example62FDeriv h p‖ ≤
        ((3 / 2) * ‖h‖ * ‖p‖ + (1 / 2) * ‖p‖ ^ 2) * ‖p‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    simp only [ContinuousMap.sub_apply, example62Op_apply, ContinuousMap.add_apply,
      example62FDeriv_apply, Real.norm_eq_abs]
    have hInt1 : IntervalIntegrable
        (fun τ : ℝ ↦ τ * (h (Set.projIcc 0 1 zero_le_one τ) +
          p (Set.projIcc 0 1 zero_le_one τ)) ^ 3) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hInt2 : IntervalIntegrable
        (fun τ : ℝ ↦ τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hInt3 : IntervalIntegrable
        (fun τ : ℝ ↦ 3 * (τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
          p (Set.projIcc 0 1 zero_le_one τ))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hcomb :
        (h x + p x - (x : ℝ) * ∫ τ in (0 : ℝ)..1,
            τ * (h (Set.projIcc 0 1 zero_le_one τ) + p (Set.projIcc 0 1 zero_le_one τ)) ^ 3) -
          (h x - (x : ℝ) * ∫ τ in (0 : ℝ)..1, τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3) -
          (p x - 3 * (x : ℝ) * ∫ τ in (0 : ℝ)..1,
            τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) =
        -(x : ℝ) * ((∫ τ in (0 : ℝ)..1,
            τ * (h (Set.projIcc 0 1 zero_le_one τ) + p (Set.projIcc 0 1 zero_le_one τ)) ^ 3) -
          (∫ τ in (0 : ℝ)..1, τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3) -
          ∫ τ in (0 : ℝ)..1, 3 * (τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
            p (Set.projIcc 0 1 zero_le_one τ))) := by
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hcomb, ← intervalIntegral.integral_sub hInt1 hInt2,
      ← intervalIntegral.integral_sub (hInt1.sub hInt2) hInt3]
    have hcongr :
        (∫ τ in (0 : ℝ)..1,
          (τ * (h (Set.projIcc 0 1 zero_le_one τ) + p (Set.projIcc 0 1 zero_le_one τ)) ^ 3 -
            τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 3 -
            3 * (τ * (h (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
              p (Set.projIcc 0 1 zero_le_one τ)))) =
        ∫ τ in (0 : ℝ)..1,
          τ * (3 * h (Set.projIcc 0 1 zero_le_one τ) * (p (Set.projIcc 0 1 zero_le_one τ)) ^ 2 +
            (p (Set.projIcc 0 1 zero_le_one τ)) ^ 3) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hcongr, abs_mul, abs_neg, abs_of_nonneg x.2.1]
    have hI := integral_tau_mul_le
      (f := fun τ ↦ 3 * h (Set.projIcc 0 1 zero_le_one τ) *
        (p (Set.projIcc 0 1 zero_le_one τ)) ^ 2 + (p (Set.projIcc 0 1 zero_le_one τ)) ^ 3)
      (M := 3 * ‖h‖ * ‖p‖ ^ 2 + ‖p‖ ^ 3)
      (by fun_prop) (by positivity)
      (fun τ _ ↦ by
        let y := Set.projIcc 0 1 zero_le_one τ
        have hh : |h y| ≤ ‖h‖ := h.norm_coe_le_norm y
        have hp_le : |p y| ≤ ‖p‖ := p.norm_coe_le_norm y
        have hp2 : |p y| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp_le 2
        have hp3 : |p y| ^ 3 ≤ ‖p‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hp_le 3
        calc
          |3 * h y * (p y) ^ 2 + (p y) ^ 3|
            ≤ |3 * h y * (p y) ^ 2| + |(p y) ^ 3| := abs_add_le _ _
          _ = 3 * |h y| * |p y| ^ 2 + |p y| ^ 3 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow, abs_pow]
          _ ≤ 3 * ‖h‖ * ‖p‖ ^ 2 + ‖p‖ ^ 3 := by
              nlinarith [abs_nonneg (h y), abs_nonneg (p y)])
    calc
      (x : ℝ) * |∫ τ in (0 : ℝ)..1,
          τ * (3 * h (Set.projIcc 0 1 zero_le_one τ) *
            (p (Set.projIcc 0 1 zero_le_one τ)) ^ 2 +
            (p (Set.projIcc 0 1 zero_le_one τ)) ^ 3)|
        ≤ 1 * ((1 / 2) * (3 * ‖h‖ * ‖p‖ ^ 2 + ‖p‖ ^ 3)) :=
          mul_le_mul x.2.2 hI (abs_nonneg _) zero_le_one
      _ = ((3 / 2) * ‖h‖ * ‖p‖ + (1 / 2) * ‖p‖ ^ 2) * ‖p‖ := by ring
  exact hrem_le.trans (mul_le_mul_of_nonneg_right hp.le (norm_nonneg p))

@[simp]
theorem fderiv_example62Op (h : C(Icc (0 : ℝ) 1, ℝ)) :
    fderiv ℝ example62Op h = example62FDeriv h :=
  (hasFDerivAt_example62Op h).fderiv

private lemma norm_example62FDeriv_sub_le (g k : C(Icc (0 : ℝ) 1, ℝ)) :
    ‖example62FDeriv g - example62FDeriv k‖ ≤ (3 / 2) * (‖g‖ + ‖k‖) * ‖g - k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  simp only [sub_apply, ContinuousMap.sub_apply, example62FDeriv_apply, Real.norm_eq_abs]
  have hInt1 : IntervalIntegrable
      (fun τ : ℝ ↦ τ * (g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
        p (Set.projIcc 0 1 zero_le_one τ)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable
      (fun τ : ℝ ↦ τ * (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2 *
        p (Set.projIcc 0 1 zero_le_one τ)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hsub :
      (p x - 3 * (x : ℝ) * ∫ τ in (0 : ℝ)..1,
          τ * (g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) -
        (p x - 3 * (x : ℝ) * ∫ τ in (0 : ℝ)..1,
          τ * (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) =
      -(3 * (x : ℝ)) * ∫ τ in (0 : ℝ)..1,
        τ * (((g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 -
          (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2) * p (Set.projIcc 0 1 zero_le_one τ)) := by
    have hcongr :
        (∫ τ in (0 : ℝ)..1,
          (τ * (g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ) -
            τ * (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ))) =
        ∫ τ in (0 : ℝ)..1,
          τ * (((g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 -
            (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2) * p (Set.projIcc 0 1 zero_le_one τ)) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hdiff :
        (∫ τ in (0 : ℝ)..1,
            τ * (g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) -
          (∫ τ in (0 : ℝ)..1,
            τ * (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * p (Set.projIcc 0 1 zero_le_one τ)) =
        ∫ τ in (0 : ℝ)..1,
          τ * (((g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 -
            (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2) * p (Set.projIcc 0 1 zero_le_one τ)) :=
      (intervalIntegral.integral_sub hInt1 hInt2).symm.trans hcongr
    rw [← hdiff]
    ring
  rw [hsub, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    abs_of_nonneg x.2.1]
  have hI := integral_tau_mul_le
    (f := fun τ ↦ ((g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 -
      (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2) * p (Set.projIcc 0 1 zero_le_one τ))
    (M := (‖g‖ + ‖k‖) * ‖g - k‖ * ‖p‖)
    (by fun_prop) (by positivity)
    (fun τ _ ↦ by
      let y := Set.projIcc 0 1 zero_le_one τ
      have hfac : (g y) ^ 2 - (k y) ^ 2 = (g y + k y) * ((g - k) y) := by
        simp only [ContinuousMap.sub_apply]; ring
      rw [hfac, abs_mul, abs_mul]
      have hsum : |g y + k y| ≤ ‖g‖ + ‖k‖ :=
        (abs_add_le _ _).trans (add_le_add (g.norm_coe_le_norm y) (k.norm_coe_le_norm y))
      have hgk : |(g - k) y| ≤ ‖g - k‖ := (g - k).norm_coe_le_norm y
      have hp_le : |p y| ≤ ‖p‖ := p.norm_coe_le_norm y
      exact mul_le_mul (mul_le_mul hsum hgk (abs_nonneg _) (by positivity))
        hp_le (abs_nonneg _) (by positivity))
  have hx3 : 3 * (x : ℝ) ≤ 3 := by linarith [x.2.2]
  calc
    3 * (x : ℝ) * |∫ τ in (0 : ℝ)..1,
        τ * (((g (Set.projIcc 0 1 zero_le_one τ)) ^ 2 -
          (k (Set.projIcc 0 1 zero_le_one τ)) ^ 2) * p (Set.projIcc 0 1 zero_le_one τ))|
      ≤ 3 * ((1 / 2) * ((‖g‖ + ‖k‖) * ‖g - k‖ * ‖p‖)) :=
        mul_le_mul hx3 hI (abs_nonneg _) (by norm_num)
    _ = (3 / 2) * (‖g‖ + ‖k‖) * ‖g - k‖ * ‖p‖ := by ring

/-- The Fréchet derivative of `example62Op` is continuous on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem continuous_fderiv_example62Op : Continuous (fderiv ℝ example62Op) := by
  rw [continuous_iff_continuousAt]
  intro g
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / ((3 / 2) * (2 * ‖g‖ + 1) + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {k} hk ↦ ?_⟩
  rw [dist_eq_norm] at hk ⊢
  rw [fderiv_example62Op, fderiv_example62Op]
  have hk_lt_1 : ‖k - g‖ < 1 := hk.trans_le (min_le_left _ _)
  have hk_lt_eps : ‖k - g‖ < ε / ((3 / 2) * (2 * ‖g‖ + 1) + 1) :=
    hk.trans_le (min_le_right _ _)
  have hkg_sum : ‖k‖ + ‖g‖ ≤ 2 * ‖g‖ + 1 := by
    have hkn : ‖k‖ ≤ ‖g‖ + ‖k - g‖ := norm_le_insert' k g
    linarith
  calc
    ‖example62FDeriv k - example62FDeriv g‖
      ≤ (3 / 2) * (‖k‖ + ‖g‖) * ‖k - g‖ := norm_example62FDeriv_sub_le k g
    _ ≤ ((3 / 2) * (2 * ‖g‖ + 1) + 1) * ‖k - g‖ := by
        nlinarith [norm_nonneg (k - g)]
    _ < ((3 / 2) * (2 * ‖g‖ + 1) + 1) * (ε / ((3 / 2) * (2 * ‖g‖ + 1) + 1)) :=
        mul_lt_mul_of_pos_left hk_lt_eps (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- At $0 \in C([0, 1], \mathbb{R})$, the Fréchet derivative of `example62Op` is the identity
operator. -/
theorem fderiv_example62Op_zero :
    fderiv ℝ example62Op 0 = ContinuousLinearMap.id ℝ (C(Icc (0 : ℝ) 1, ℝ)) := by
  rw [fderiv_example62Op]
  ext p x
  simp

/-- `fderiv ℝ example62Op 0` is invertible as a continuous linear map. -/
theorem isInvertible_fderiv_example62Op_zero : (fderiv ℝ example62Op 0).IsInvertible := by
  rw [fderiv_example62Op_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ (C(Icc (0 : ℝ) 1, ℝ)), rfl⟩

/-- The inverse of `fderiv ℝ example62Op 0` is the identity operator. -/
theorem inverse_fderiv_example62Op_zero :
    (fderiv ℝ example62Op 0).inverse = ContinuousLinearMap.id ℝ (C(Icc (0 : ℝ) 1, ℝ)) := by
  rw [fderiv_example62Op_zero]
  exact ContinuousLinearMap.inverse_id

private lemma integral_linear_interval (c a b : ℝ) :
    (∫ u in a..b, c * u) = (c / 2) * (b ^ 2 - a ^ 2) := by
  have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ (c / 2) * t ^ 2) (c * u) u := fun u _ ↦ by
    convert (hasDerivAt_pow 2 u).const_mul (c / 2) using 1
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).intervalIntegrable a b)]
  ring

/-- `example62Op` satisfies `IsAverageCenterLipschitz` on $B(0, 1)$ with linear center function
$\kappa_0(u) = \frac{3}{2} u$. -/
theorem isAverageCenterLipschitz_example62Op :
    IsAverageCenterLipschitz example62Op 0 1 (fun u ↦ (3 / 2) * u) := by
  rw [isAverageCenterLipschitz_iff]
  intro h _
  rw [inverse_fderiv_example62Op_zero, ContinuousLinearMap.id_comp, fderiv_example62Op,
    fderiv_example62Op, integral_linear_interval, radialDist_def, sub_zero]
  have hb := norm_example62FDeriv_sub_le h 0
  simp only [norm_zero, add_zero, sub_zero] at hb
  refine hb.trans ?_
  nlinarith [sq_nonneg ‖h‖]

/-- `example62Op` satisfies `IsRayAverageLipschitz` on $B(0, 1)$ with linear radius function
$\kappa(u) = 3 u$. -/
theorem isRayAverageLipschitz_example62Op :
    IsRayAverageLipschitz example62Op 0 1 (fun u ↦ 3 * u) := by
  rw [isRayAverageLipschitz_iff]
  intro h _ τ hτ
  rw [inverse_fderiv_example62Op_zero, ContinuousLinearMap.id_comp, fderiv_example62Op,
    fderiv_example62Op, integral_linear_interval]
  have hray_norm : ‖rayPoint (0 : C(Icc (0 : ℝ) 1, ℝ)) h τ‖ = τ * ‖h‖ := by
    rw [rayPoint_def, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hτ.1]
  have hsub_norm : ‖h - rayPoint (0 : C(Icc (0 : ℝ) 1, ℝ)) h τ‖ = (1 - τ) * ‖h‖ := by
    rw [self_sub_rayPoint, sub_zero, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2)]
  have hb := norm_example62FDeriv_sub_le h (rayPoint 0 h τ)
  rw [hray_norm, hsub_norm] at hb
  rw [radialDist_def, sub_zero]
  have hτ2 : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
  have h1 : (3 / 2) * (‖h‖ + τ * ‖h‖) * ((1 - τ) * ‖h‖) = (3 / 2) * (1 - τ ^ 2) * ‖h‖ ^ 2 := by
    ring
  have h2 : (3 / 2 : ℝ) * ((2 * ‖h‖) ^ 2 - (2 * τ * ‖h‖) ^ 2) = 6 * (1 - τ ^ 2) * ‖h‖ ^ 2 := by
    ring
  rw [h1] at hb
  rw [h2]
  refine hb.trans ?_
  nlinarith [mul_nonneg hτ2 (sq_nonneg ‖h‖)]

/-- `example62Op` satisfies `IsCrossRayAverageLipschitz` on $B(0, 1)$ with linear radius function
$\kappa(u) = 3 u$. -/
theorem isCrossRayAverageLipschitz_example62Op :
    IsCrossRayAverageLipschitz example62Op 0 1 (fun u ↦ 3 * u) := by
  rw [isCrossRayAverageLipschitz_iff]
  intro g _ k _ τ hτ
  rw [inverse_fderiv_example62Op_zero, ContinuousLinearMap.id_comp, fderiv_example62Op,
    fderiv_example62Op, integral_linear_interval]
  have hray_norm : ‖rayPoint (0 : C(Icc (0 : ℝ) 1, ℝ)) k τ‖ = τ * ‖k‖ := by
    rw [rayPoint_def, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hτ.1]
  have hsub_le : ‖g - rayPoint (0 : C(Icc (0 : ℝ) 1, ℝ)) k τ‖ ≤ ‖g‖ + τ * ‖k‖ := by
    simpa [radialDist_def] using norm_sub_rayPoint_le (0 : C(Icc (0 : ℝ) 1, ℝ)) g k hτ.1
  have hb := norm_example62FDeriv_sub_le g (rayPoint 0 k τ)
  rw [hray_norm] at hb
  rw [radialDist_def, radialDist_def, sub_zero, sub_zero]
  have hnonneg : 0 ≤ (3 / 2 : ℝ) * (‖g‖ + τ * ‖k‖) :=
    mul_nonneg (by positivity) (add_nonneg (norm_nonneg g) (mul_nonneg hτ.1 (norm_nonneg k)))
  have hb' : ‖example62FDeriv g - example62FDeriv (rayPoint 0 k τ)‖ ≤
      (3 / 2) * (‖g‖ + τ * ‖k‖) ^ 2 := by
    calc
      ‖example62FDeriv g - example62FDeriv (rayPoint 0 k τ)‖
        ≤ (3 / 2) * (‖g‖ + τ * ‖k‖) * ‖g - rayPoint 0 k τ‖ := hb
      _ ≤ (3 / 2) * (‖g‖ + τ * ‖k‖) * (‖g‖ + τ * ‖k‖) :=
          mul_le_mul_of_nonneg_left hsub_le hnonneg
      _ = (3 / 2) * (‖g‖ + τ * ‖k‖) ^ 2 := by ring
  refine hb'.trans ?_
  nlinarith [sq_nonneg (‖g‖ + τ * ‖k‖)]

/-- Fifth-order local convergence of the three-step Newton–Traub iteration for `example62Op` on
`C(Set.Icc (0 : ℝ) 1, ℝ)` via `corollary_4_3_repaired` with $\gamma = 0$, $\kappa_0 = 3/2$, and
$\kappa = 3$ (giving $\delta = \sqrt{68} / 34 = 1 / \sqrt{17}$). -/
theorem example62_affine_convergence :
    let δ : ℝ := (-5 * (0 : ℝ) + Real.sqrt (25 * (0 : ℝ) ^ 2 + (56 / 3) * 3 + 8 * (3 / 2))) /
      ((28 / 3) * 3 + 4 * (3 / 2))
    0 < δ ∧ δ < 1 ∧
      ∀ x₀ ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) δ,
        (∀ t : ℕ, newtonTraubIter example62Op x₀ t ∈
            Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) δ) ∧
          (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
            ∀ t : ℕ, radialDist 0 (newtonTraubIter example62Op x₀ t) ≤
              E ^ (5 ^ t - 1) * radialDist 0 x₀) ∧
          Tendsto (newtonTraubIter example62Op x₀) atTop
            (nhds (0 : C(Icc (0 : ℝ) 1, ℝ))) := by
  dsimp only
  let δ : ℝ := (-5 * (0 : ℝ) + Real.sqrt (25 * (0 : ℝ) ^ 2 + (56 / 3) * 3 + 8 * (3 / 2))) /
    ((28 / 3) * 3 + 4 * (3 / 2))
  have hδ_simp : δ = Real.sqrt 68 / 34 := by
    dsimp [δ]
    have h68 : (25 * (0 : ℝ) ^ 2 + (56 / 3) * 3 + 8 * (3 / 2)) = 68 := by norm_num
    rw [h68]
    ring
  have hsqrt68_lt : Real.sqrt 68 < 9 := by
    have h9 : (9 : ℝ) = Real.sqrt (9 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hδ_lt_one : δ < 1 := by rw [hδ_simp]; linarith
  have hRay : IsRayAverageLipschitz example62Op 0 δ (fun u ↦ 0 + 3 * u) := by
    simpa [zero_add] using isRayAverageLipschitz_example62Op.mono hδ_lt_one.le
  have hCross : IsCrossRayAverageLipschitz example62Op 0 δ (fun u ↦ 0 + 3 * u) := by
    simpa [zero_add] using isCrossRayAverageLipschitz_example62Op.mono hδ_lt_one.le
  have hCenter : IsAverageCenterLipschitz example62Op 0 δ (fun u ↦ 0 + (3 / 2) * u) := by
    simpa [zero_add] using isAverageCenterLipschitz_example62Op.mono hδ_lt_one.le
  obtain ⟨hδ_pos, _, hConv⟩ :=
    corollary_4_3_repaired (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) ≤ 3 / 2) rfl example62Op_zero
      (fun x _ ↦ (hasFDerivAt_example62Op x).differentiableAt)
      continuous_fderiv_example62Op.continuousOn isInvertible_fderiv_example62Op_zero
      hRay hCross hCenter
  refine ⟨hδ_pos, hδ_lt_one, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨_, _, _, hMem, _, _, _, _, hE, hT⟩ := hConv x₀ hx₀
  exact ⟨hMem, hE, hT⟩

/-- Uniqueness of the zero solution $0 \in C([0, 1], \mathbb{R})$ of `example62Op` on the entire
unit ball $B(0, 1)$ via `corollary_4_4_repaired` ($\gamma = 0$, $\kappa_0 = 3/2$). -/
theorem example62_uniqueness :
    ∀ yStar ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) 1,
      example62Op yStar = 0 → yStar = 0 := by
  have hδ_eq : (1 : ℝ) =
      (-2 * (0 : ℝ) + Real.sqrt (4 * (0 : ℝ) ^ 2 + (32 / 3) * (3 / 2))) /
        ((8 / 3) * (3 / 2)) := by
    have h16 : (4 * (0 : ℝ) ^ 2 + (32 / 3) * (3 / 2)) = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
    norm_num
  have hCenter : IsAverageCenterLipschitz example62Op 0 1 (fun u ↦ 0 + (3 / 2) * u) := by
    simpa [zero_add] using isAverageCenterLipschitz_example62Op
  exact (corollary_4_4_repaired (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 3 / 2)
    hδ_eq example62Op_zero (fun x _ ↦ (hasFDerivAt_example62Op x).differentiableAt)
    continuous_fderiv_example62Op.continuousOn isInvertible_fderiv_example62Op_zero hCenter).2.2

private lemma integral_pow_zero_one (n : ℕ) :
    (∫ τ in (0 : ℝ)..1, τ ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]
  simp

private lemma projIcc_eq_on_uIcc_zero_one {τ : ℝ} (hτ : τ ∈ uIcc (0 : ℝ) 1) :
    (Set.projIcc 0 1 zero_le_one τ : ℝ) = τ := by
  rw [uIcc_of_le zero_le_one] at hτ
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hτ)

/-- Concrete infinite-dimensional witness instantiating `theorem_3_1_repaired` for `example62Op`
at the non-zero initial function $x_0 = \mathrm{const}(1/10) \in B(0, \delta)$ with
$\delta = \sqrt{68}/34$, verifying $x_0, y_0, z_0 \ne 0$, guarded explicit order-factor bounds
(`crossRayOrderFactor` and `theorem3OrderFactor`, both $\ge 1$), and a genuine contracting
fifth-order bound $\rho(x_t) \le E^{5^t - 1} \rho(x_0)$ with $0 \le E < 1$
in `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem example62_witness_theorem_3_1 :
    let δ : ℝ := Real.sqrt 68 / 34
    let x₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 / 10)
    let κ₀ : ℝ → ℝ := fun u ↦ (3 / 2) * u
    let κ : ℝ → ℝ := fun u ↦ 3 * u
    0 < δ ∧
      x₀ ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) δ ∧
      newtonTraubY example62Op x₀ ≠ 0 ∧
      newtonTraubZ example62Op x₀ ≠ 0 ∧
      (0 ≤ rayRateC1 0 κ κ₀ x₀ ∧ rayRateC1 0 κ κ₀ x₀ < 1) ∧
      (0 ≤ crossRayRateC2 example62Op 0 κ κ₀ x₀ ∧
        crossRayRateC2 example62Op 0 κ κ₀ x₀ < 1) ∧
      (0 ≤ crossRayRateC3 example62Op 0 κ κ₀ x₀ ∧
        crossRayRateC3 example62Op 0 κ κ₀ x₀ < 1) ∧
      (∀ t : ℕ, newtonTraubIter example62Op x₀ t ∈
        Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) δ) ∧
      (∀ t : ℕ,
        radialDist 0 (newtonTraubIter example62Op x₀ t) ≤
          (crossRayOrderFactor example62Op 0 κ κ₀ x₀) ^ ((5 : ℝ) ^ t - 1) *
            radialDist 0 x₀) ∧
      (∀ t : ℕ,
        radialDist 0 (newtonTraubIter example62Op x₀ t) ≤
          (theorem3OrderFactor example62Op 0 κ κ₀ x₀) ^ ((5 : ℝ) ^ t - 1) *
            radialDist 0 x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ, radialDist 0 (newtonTraubIter example62Op x₀ t) ≤
          E ^ ((5 : ℝ) ^ t - 1) * radialDist 0 x₀) ∧
      Tendsto (newtonTraubIter example62Op x₀) atTop
        (nhds (0 : C(Icc (0 : ℝ) 1, ℝ))) := by
  dsimp only
  let δ : ℝ := Real.sqrt 68 / 34
  let x₀ : C(Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Icc (0 : ℝ) 1) (1 / 10)
  let κ₀ : ℝ → ℝ := fun u ↦ (3 / 2) * u
  let κ : ℝ → ℝ := fun u ↦ 3 * u
  have hsqrt68_gt : 8 < Real.sqrt 68 := by
    have h8 : (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h8]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt68_lt : Real.sqrt 68 < 9 := by
    have h9 : (9 : ℝ) = Real.sqrt (9 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt_one : δ < 1 := by dsimp [δ]; linarith
  have hx₀_norm : ‖x₀‖ ≤ 1 / 10 := by
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro x
    simp [x₀]
  have hx₀_mem : x₀ ∈ Metric.ball (0 : C(Icc (0 : ℝ) 1, ℝ)) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hx₀_norm.trans_lt (by dsimp [δ]; linarith)
  have hGx₀ : example62Op x₀ = x₀ - (1 / 2000 : ℝ) • iccIdMap := by
    ext x
    simp only [example62Op_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      iccIdMap_apply, smul_eq_mul]
    have hI : (∫ τ in (0 : ℝ)..1, τ * (x₀ (Set.projIcc 0 1 zero_le_one τ)) ^ 3) = 1 / 2000 := by
      have hc : (fun τ : ℝ ↦ τ * (x₀ (Set.projIcc 0 1 zero_le_one τ)) ^ 3) =
          fun τ ↦ τ * (1 / 10 : ℝ) ^ 3 := by ext τ; simp [x₀]
      rw [hc, intervalIntegral.integral_mul_const, integral_id_zero_one]
      norm_num
    rw [hI]
    ring
  have hDx₀_x₀ : example62FDeriv x₀ x₀ = x₀ - (3 / 2000 : ℝ) • iccIdMap := by
    ext x
    simp only [example62FDeriv_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      iccIdMap_apply, smul_eq_mul]
    have hI : (∫ τ in (0 : ℝ)..1,
        τ * (x₀ (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * x₀ (Set.projIcc 0 1 zero_le_one τ)) =
        1 / 2000 := by
      have hc : (fun τ : ℝ ↦
          τ * (x₀ (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * x₀ (Set.projIcc 0 1 zero_le_one τ)) =
          fun τ ↦ τ * (1 / 1000 : ℝ) := by ext τ; simp [x₀]; ring
      rw [hc, intervalIntegral.integral_mul_const, integral_id_zero_one]
      norm_num
    rw [hI]
    ring
  have hDx₀_id : example62FDeriv x₀ iccIdMap = (99 / 100 : ℝ) • iccIdMap := by
    ext x
    simp only [example62FDeriv_apply, ContinuousMap.smul_apply, iccIdMap_apply, smul_eq_mul]
    have hCongr :
        (∫ τ in (0 : ℝ)..1,
          τ * (x₀ (Set.projIcc 0 1 zero_le_one τ)) ^ 2 * (Set.projIcc 0 1 zero_le_one τ : ℝ)) =
          ∫ τ in (0 : ℝ)..1, (1 / 100 : ℝ) * τ ^ 2 := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      simp only [x₀, ContinuousMap.const_apply]
      rw [projIcc_eq_on_uIcc_zero_one hτ]
      ring
    rw [hCongr, intervalIntegral.integral_const_mul, integral_pow_zero_one 2]
    norm_num
    ring
  have hInv_x₀ : (fderiv ℝ example62Op x₀).IsInvertible := by
    have h1 := (isAverageCenterLipschitz_iff.mp isAverageCenterLipschitz_example62Op) x₀
      (Metric.ball_subset_ball hδ_lt_one.le hx₀_mem)
    have hI_lt : (∫ u in (0 : ℝ)..(2 * radialDist 0 x₀), (3 / 2 : ℝ) * u) < 1 := by
      rw [integral_linear_interval, radialDist_def, sub_zero]
      nlinarith [norm_nonneg x₀, hx₀_norm]
    exact (isInvertible_and_norm_inverse_comp_le isInvertible_fderiv_example62Op_zero h1 hI_lt).1
  have hInvApply : ∀ u v : C(Icc (0 : ℝ) 1, ℝ),
      example62FDeriv x₀ u = v → (fderiv ℝ example62Op x₀).inverse v = u := by
    intro u v huv
    rw [← huv, ← fderiv_example62Op x₀]
    exact DFunLike.congr_fun hInv_x₀.inverse_comp_self u
  have hy₀_eq : newtonTraubY example62Op x₀ = (-1 / 990 : ℝ) • iccIdMap := by
    have hsol : example62FDeriv x₀ (x₀ + (1 / 990 : ℝ) • iccIdMap) = example62Op x₀ := by
      rw [map_add, map_smul, hDx₀_x₀, hDx₀_id, hGx₀, smul_smul]
      ext x
      simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      ring
    rw [newtonTraubY_eq_sub, hInvApply _ _ hsol]
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    ring
  let pt1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f pt1) h0
    simp [x₀] at hval
  have hy₀_ne : newtonTraubY example62Op x₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f pt1) (hy₀_eq.symm.trans h0)
    simp [pt1] at hval
  have hGy₀ : example62Op ((-1 / 990 : ℝ) • iccIdMap) =
      ((-1 / 990 : ℝ) - (-1 / 990 : ℝ) ^ 3 / 5) • iccIdMap := by
    ext x
    simp only [example62Op_apply, ContinuousMap.smul_apply, iccIdMap_apply, smul_eq_mul]
    have hCongr :
        (∫ τ in (0 : ℝ)..1,
          τ * ((-1 / 990 : ℝ) * (Set.projIcc 0 1 zero_le_one τ : ℝ)) ^ 3) =
        ∫ τ in (0 : ℝ)..1, (-1 / 990 : ℝ) ^ 3 * τ ^ 4 := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [projIcc_eq_on_uIcc_zero_one hτ]
      ring
    rw [hCongr, intervalIntegral.integral_const_mul, integral_pow_zero_one 4]
    norm_num
    ring
  let αz : ℝ := (-1 / 990 : ℝ) - (100 / 99 : ℝ) * ((-1 / 990 : ℝ) - (-1 / 990 : ℝ) ^ 3 / 5)
  have hz₀_eq : newtonTraubZ example62Op x₀ = αz • iccIdMap := by
    let c : ℝ := (100 / 99 : ℝ) * ((-1 / 990 : ℝ) - (-1 / 990 : ℝ) ^ 3 / 5)
    have hsol : example62FDeriv x₀ (c • iccIdMap) = example62Op (newtonTraubY example62Op x₀) := by
      rw [hy₀_eq, hGy₀, map_smul, hDx₀_id, smul_smul]
      congr 1
      dsimp [c]
      norm_num
    rw [newtonTraubZ_def, hInvApply _ _ hsol, hy₀_eq]
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, αz, c]
    ring
  have hz₀_ne : newtonTraubZ example62Op x₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C(Icc (0 : ℝ) 1, ℝ) ↦ f pt1) (hz₀_eq.symm.trans h0)
    simp only [ContinuousMap.smul_apply, iccIdMap_apply, smul_eq_mul, mul_one,
      ContinuousMap.zero_apply, pt1, αz] at hval
    norm_num at hval
  have hBudget : crossRayIntegral κ δ δ + (∫ u in (0 : ℝ)..(2 * δ), κ₀ u) ≤ 1 := by
    have hc : (fun u : ℝ ↦ 0 + 3 * u) = κ := by ext u; simp [κ]
    have hc0 : (fun u : ℝ ↦ 0 + (3 / 2) * u) = κ₀ := by ext u; simp [κ₀]
    have hlin : (fun u : ℝ ↦ 0 + (3 / 2) * u) = fun u ↦ (3 / 2) * u := by ext u; ring
    rw [← hc, ← hc0, crossRayIntegral_affine, hlin, integral_linear_interval]
    dsimp [δ]
    have hsq : Real.sqrt 68 ^ 2 = 68 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]
  have hMono₀ : MonotoneOn κ₀ (Ioc 0 (2 * δ)) := fun u _ v _ huv ↦ by dsimp only [κ₀]; linarith
  have hMono : MonotoneOn κ (Ioc 0 (4 * δ)) := fun u _ v _ huv ↦ by dsimp only [κ]; linarith
  obtain ⟨hC₁, hC₂, hC₃, hMem, _, _, _, _, hOrd1, hOrd2, hContract, hTendsto⟩ :=
    theorem_3_1_repaired hδ_pos example62Op_zero
      (fun x _ ↦ (hasFDerivAt_example62Op x).differentiableAt)
      continuous_fderiv_example62Op.continuousOn isInvertible_fderiv_example62Op_zero
      (isAverageCenterLipschitz_example62Op.mono hδ_lt_one.le)
      (isRayAverageLipschitz_example62Op.mono hδ_lt_one.le)
      (isCrossRayAverageLipschitz_example62Op.mono hδ_lt_one.le)
      (fun u hu ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hu.1) hMono₀
      (fun u hu ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hu.1)
      (fun u hu ↦ mul_pos (by norm_num : (0 : ℝ) < 3) hu.1) hMono hBudget hx₀_mem
  exact ⟨hδ_pos, hx₀_mem, hy₀_ne, hz₀_ne, hC₁ hx₀_ne, hC₂, hC₃, hMem,
    hOrd1 hx₀_ne hy₀_ne hz₀_ne, hOrd2 hx₀_ne hy₀_ne hz₀_ne, hContract, hTendsto⟩

end Example62

end Papers.arxiv_2203_00240
