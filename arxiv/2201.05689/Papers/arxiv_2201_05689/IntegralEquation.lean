module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "New
   fixed point theorems for (\phi, F)-contraction on rectangular b-metric spaces",
   arXiv:2201.05689 (v1), https://arxiv.org/abs/2201.05689. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2201_05689.TypeImContraction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Application to Nonlinear Fredholm Integral Equations

This module formalizes Section 4 (Equation `(4.1)` and Theorem 4.2) of Mohamed Rossafi and
Abdelkarim Kari, *New fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric
spaces* (`arXiv:2201.05689v1`), under standard Lean axioms:

1. **Fredholm integral operator**: `integralOp` on $C([a, b], \mathbb{R})$ for $a \le b$ and a
   continuous kernel $K : [a, b]^2 \times \mathbb{R} \to \mathbb{R}$, together with
   `isFixedPt_integralOp_iff` equating fixed points to solutions of `(4.1)`.
2. **Sharp $b$-rectangular contraction bridge**: for $s > 1$, `(integralOp, d_s)` with
   $d_s(x, y) = \Vert x - y \Vert_\infty^s$ and sharp $b$-rectangular constant $3^{s - 1}$ is a
   type-$(\Im)$ $(\phi, F)$-contraction (`integralOp_isBRecImContractionWith`, applying Theorem
   3.5); for $s = 1$, it is a metric $(\phi, F)$-contraction (`integralOp_isMetricPhiFContraction`,
   applying Theorem 2.12).
3. **Existence and uniqueness of continuous solutions**:
   `existsUnique_integralEq_solution_of_le` (for every $\lambda$ satisfying
   $3^{2(s-1)} (|\lambda| (b - a))^s \le s^{s(2+s)}$),
   `existsUnique_integralEq_solution` (Theorem 4.2, yielding $\lambda \ne 0$ with a unique
   solution), and a non-homogeneous kernel witness
   `existsUnique_integralEq_inhomogeneous_witness`.

## Main declarations

- `Papers.arxiv_2201_05689.integralOp`, `Papers.arxiv_2201_05689.integralOp_def`,
  `Papers.arxiv_2201_05689.integralOp_apply`,
  `Papers.arxiv_2201_05689.isFixedPt_integralOp_iff`.
- `Papers.arxiv_2201_05689.integralOp_isBRecImContractionWith`,
  `Papers.arxiv_2201_05689.integralOp_isMetricPhiFContraction`.
- `Papers.arxiv_2201_05689.existsUnique_integralEq_solution_of_le`,
  `Papers.arxiv_2201_05689.existsUnique_integralEq_solution`,
  `Papers.arxiv_2201_05689.existsUnique_integralEq_inhomogeneous_witness`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Section 4:
  - Equation `(4.1)` (`lines 1002–1005`, ):
    `Papers.arxiv_2201_05689.integralOp`, `Papers.arxiv_2201_05689.isFixedPt_integralOp_iff`.
  - Theorem 4.2 (`lines 1006–1010`, ):
    `Papers.arxiv_2201_05689.integralOp_isBRecImContractionWith`,
    `Papers.arxiv_2201_05689.integralOp_isMetricPhiFContraction`,
    `Papers.arxiv_2201_05689.existsUnique_integralEq_solution_of_le`,
    `Papers.arxiv_2201_05689.existsUnique_integralEq_solution`.

## Formalization Notes

See `README.md#formalization-notes` (Section 4's proof uses
$d_s(x, y) = \Vert x - y \Vert_\infty^s$ with sharp $b$-rectangular constant $S = 3^{s - 1}$
rather than $s$, and $1 / (M^s + 1) \le s / (M + 1)$ via weighted AM–GM; both are handled
explicitly here so Theorem 4.2 holds cleanly for all $s \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function MeasureTheory RectangularBMetric Set
open scoped Interval Topology

/-! ### Fredholm Integral Operator and Solutions of `(4.1)` -/

section IntegralOperator

/-- Nonlinear Fredholm integral operator
$x \mapsto \bigl(t \mapsto \lambda \int_a^b K(t, r, x(r))\,dr\bigr)$ on $C([a, b], \mathbb{R})$ for
$a \le b$ and a continuous kernel $K : [a, b]^2 \times \mathbb{R} \to \mathbb{R}$. -/
noncomputable def integralOp (a b : ℝ) (hab : a ≤ b)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (lam : ℝ) (x : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) where
  toFun t := lam * ∫ r in a..b, K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r))
  continuous_toFun := by
    have hproj : Continuous (fun p : Set.Icc a b × ℝ ↦ Set.projIcc a b hab p.2) :=
      continuous_projIcc.comp continuous_snd
    have hcomp : Continuous (fun p : Set.Icc a b × ℝ ↦
        K p.1 (Set.projIcc a b hab p.2) (x (Set.projIcc a b hab p.2))) :=
      hK_cont.comp (Continuous.prodMk continuous_fst
        (Continuous.prodMk hproj (x.continuous.comp hproj)))
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp a b)

lemma integralOp_def (a b : ℝ) (hab : a ≤ b)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (lam : ℝ) (x : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    integralOp a b hab hK_cont lam x t =
      lam * ∫ r in a..b, K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r)) := rfl

@[simp, grind =]
lemma integralOp_apply (a b : ℝ) (hab : a ≤ b)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (lam : ℝ) (x : C(Set.Icc a b, ℝ)) (t : Set.Icc a b) :
    integralOp a b hab hK_cont lam x t =
      lam * ∫ r in a..b, K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r)) := rfl

/-- Fixed points of `integralOp a b hab hK_cont lam` coincide with continuous solutions of the
nonlinear Fredholm integral equation `(4.1)`. -/
theorem isFixedPt_integralOp_iff (a b : ℝ) (hab : a ≤ b)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (lam : ℝ) (x : C(Set.Icc a b, ℝ)) :
    IsFixedPt (integralOp a b hab hK_cont lam) x ↔
      ∀ t : Set.Icc a b,
        x t = lam * ∫ r in a..b, K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r)) := by
  rw [IsFixedPt, DFunLike.ext_iff]
  refine forall_congr' fun t ↦ ?_
  rw [integralOp_apply, eq_comm]

end IntegralOperator

/-! ### Contraction Estimates and Theorem 4.2 -/

section Theorem42

private lemma add_one_le_mul_rpow_add_one {M s : ℝ} (hM : 0 ≤ M) (hs : 1 ≤ s) :
    M + 1 ≤ s * (M ^ s + 1) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hw₁ : 0 ≤ 1 / s := one_div_nonneg.mpr hs_pos.le
  have hw₂ : 0 ≤ 1 - 1 / s := by
    have hle : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs_pos.le
    linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (Real.rpow_nonneg hM s) zero_le_one (by ring)
  have hpow : (M ^ s) ^ (1 / s) = M := by
    rw [← Real.rpow_mul hM, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  rw [hpow, Real.one_rpow, mul_one, mul_one] at hgm
  have hsm : s * M ≤ s * (1 / s * M ^ s + (1 - 1 / s)) :=
    mul_le_mul_of_nonneg_left hgm hs_pos.le
  have hs_rhs : s * (1 / s * M ^ s + (1 - 1 / s)) = M ^ s + s - 1 := by
    field_simp [hs_pos.ne']
    ring
  rw [hs_rhs] at hsm
  have hM_le : M ≤ s * M := le_mul_of_one_le_left hM hs
  have hMs_le : M ^ s ≤ s * M ^ s := le_mul_of_one_le_left (Real.rpow_nonneg hM s) hs
  linarith

private lemma integralOp_dist_le {a b s : ℝ} (hab : a ≤ b) (hs : 1 ≤ s)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (hK_lip : ∀ t r : Set.Icc a b, ∀ u v : ℝ,
      |K t r u - K t r v| ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|u - v| + 1)) * |u - v|)
    (lam : ℝ) (x y : C(Set.Icc a b, ℝ)) :
    dist (integralOp a b hab hK_cont lam x) (integralOp a b hab hK_cont lam y) ≤
      (|lam| * (b - a) / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hC_nn : 0 ≤ (|lam| * (b - a) / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg lam) (sub_nonneg.mpr hab))
      (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le) dist_nonneg
  rw [ContinuousMap.dist_le hC_nn]
  intro t
  rw [Real.dist_eq, integralOp_apply, integralOp_apply, ← mul_sub, abs_mul]
  let fx : ℝ → ℝ := fun r ↦ K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r))
  let fy : ℝ → ℝ := fun r ↦ K t (Set.projIcc a b hab r) (y (Set.projIcc a b hab r))
  have hproj : Continuous (Set.projIcc a b hab) := continuous_projIcc
  have hfx_cont : Continuous fx :=
    hK_cont.comp (continuous_const.prodMk (hproj.prodMk (x.continuous.comp hproj)))
  have hfy_cont : Continuous fy :=
    hK_cont.comp (continuous_const.prodMk (hproj.prodMk (y.continuous.comp hproj)))
  have hsub_int : (∫ r in a..b, fx r) - ∫ r in a..b, fy r = ∫ r in a..b, (fx r - fy r) :=
    (intervalIntegral.integral_sub (hfx_cont.intervalIntegrable a b)
      (hfy_cont.intervalIntegrable a b)).symm
  change |lam| * |(∫ r in a..b, fx r) - ∫ r in a..b, fy r| ≤ _
  rw [hsub_int]
  have hpt : ∀ r ∈ Ι a b, ‖fx r - fy r‖ ≤
      (1 / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y := by
    intro r _
    rw [Real.norm_eq_abs]
    let r' := Set.projIcc a b hab r
    have hlip := hK_lip t r' (x r') (y r')
    have hr'_dist : |x r' - y r'| ≤ dist x y := by
      simpa only [Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := x) (g := y) r'
    have hexp_le : Real.exp (-1 / (|x r' - y r'| + 1)) ≤ Real.exp (-1 / (dist x y + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcoeff_nn : 0 ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|x r' - y r'| + 1)) :=
      mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le
    have hcoeff2_nn : 0 ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) :=
      mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hs_pos.le _)) (Real.exp_pos _).le
    calc
      |fx r - fy r| ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|x r' - y r'| + 1)) * |x r' - y r'| :=
        hlip
      _ ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|x r' - y r'| + 1)) * dist x y :=
        mul_le_mul_of_nonneg_left hr'_dist hcoeff_nn
      _ ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (one_div_nonneg.mpr (Real.rpow_nonneg hs_pos.le _)))
          dist_nonneg
      _ = (1 / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y := rfl
  have hint : |∫ r in a..b, (fx r - fy r)| ≤
      ((1 / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y) * (b - a) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  calc
    |lam| * |∫ r in a..b, (fx r - fy r)|
      ≤ |lam| * (((1 / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y) * (b - a)) :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg lam)
    _ = (|lam| * (b - a) / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y := by ring

private lemma integralOp_rpow_dist_contraction {a b s : ℝ} (hab : a ≤ b) (hs : 1 ≤ s)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (hK_lip : ∀ t r : Set.Icc a b, ∀ u v : ℝ,
      |K t r u - K t r v| ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|u - v| + 1)) * |u - v|)
    {lam : ℝ} (hlam : (3 : ℝ) ^ (2 * (s - 1)) * (|lam| * (b - a)) ^ s ≤ s ^ (s * (2 + s)))
    (x y : C(Set.Icc a b, ℝ)) :
    ((3 : ℝ) ^ (s - 1)) ^ 2 *
        (dist (integralOp a b hab hK_cont lam x) (integralOp a b hab hK_cont lam y) ^ s) ≤
      Real.exp (-1 / (dist x y ^ s + 1)) * dist x y ^ s := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hdist := integralOp_dist_le hab hs hK_cont hK_lip lam x y
  have h1_nn : 0 ≤ |lam| * (b - a) / s ^ (2 + s) :=
    div_nonneg (mul_nonneg (abs_nonneg lam) (sub_nonneg.mpr hab)) (Real.rpow_nonneg hs_pos.le _)
  have hrpow : dist (integralOp a b hab hK_cont lam x) (integralOp a b hab hK_cont lam y) ^ s ≤
      ((|lam| * (b - a) / s ^ (2 + s)) * Real.exp (-1 / (dist x y + 1)) * dist x y) ^ s :=
    Real.rpow_le_rpow dist_nonneg hdist hs_pos.le
  rw [Real.mul_rpow (mul_nonneg h1_nn (Real.exp_pos _).le) dist_nonneg,
    Real.mul_rpow h1_nn (Real.exp_pos _).le,
    Real.div_rpow (mul_nonneg (abs_nonneg lam) (sub_nonneg.mpr hab)) (Real.rpow_nonneg hs_pos.le _)]
    at hrpow
  have hs_pow : (s ^ (2 + s)) ^ s = s ^ (s * (2 + s)) := by
    rw [← Real.rpow_mul hs_pos.le, mul_comm (2 + s) s]
  have h3_pow : ((3 : ℝ) ^ (s - 1)) ^ 2 = (3 : ℝ) ^ (2 * (s - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (s - 1) ((2 : ℕ) : ℝ)]
    norm_num
  have hcoeff_le :
      ((3 : ℝ) ^ (s - 1)) ^ 2 * ((|lam| * (b - a)) ^ s / (s ^ (2 + s)) ^ s) ≤ 1 := by
    rw [hs_pow, h3_pow, mul_div_assoc', div_le_one (Real.rpow_pos_of_pos hs_pos _)]
    exact hlam
  have hexp_pow : (Real.exp (-1 / (dist x y + 1))) ^ s ≤ Real.exp (-1 / (dist x y ^ s + 1)) := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    have hkey : dist x y + 1 ≤ s * (dist x y ^ s + 1) :=
      add_one_le_mul_rpow_add_one dist_nonneg hs
    have hdiv : 1 / (dist x y ^ s + 1) ≤ s / (dist x y + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hneg : (-1 / (dist x y + 1)) * s = -(s / (dist x y + 1)) := by ring
    rw [hneg, neg_div]
    linarith
  have hexp_nn : 0 ≤ (Real.exp (-1 / (dist x y + 1))) ^ s :=
    Real.rpow_nonneg (Real.exp_pos _).le s
  have h3_nn : 0 ≤ ((3 : ℝ) ^ (s - 1)) ^ 2 := sq_nonneg _
  have hrhs_le : ((3 : ℝ) ^ (s - 1)) ^ 2 *
      ((|lam| * (b - a)) ^ s / (s ^ (2 + s)) ^ s *
        (Real.exp (-1 / (dist x y + 1))) ^ s * dist x y ^ s) ≤
      Real.exp (-1 / (dist x y ^ s + 1)) * dist x y ^ s := by
    calc
      ((3 : ℝ) ^ (s - 1)) ^ 2 * ((|lam| * (b - a)) ^ s / (s ^ (2 + s)) ^ s *
          (Real.exp (-1 / (dist x y + 1))) ^ s * dist x y ^ s)
        = (((3 : ℝ) ^ (s - 1)) ^ 2 * ((|lam| * (b - a)) ^ s / (s ^ (2 + s)) ^ s)) *
            ((Real.exp (-1 / (dist x y + 1))) ^ s * dist x y ^ s) := by ring
      _ ≤ 1 * ((Real.exp (-1 / (dist x y + 1))) ^ s * dist x y ^ s) :=
          mul_le_mul_of_nonneg_right hcoeff_le
            (mul_nonneg hexp_nn (Real.rpow_nonneg dist_nonneg s))
      _ = (Real.exp (-1 / (dist x y + 1))) ^ s * dist x y ^ s := one_mul _
      _ ≤ Real.exp (-1 / (dist x y ^ s + 1)) * dist x y ^ s :=
          mul_le_mul_of_nonneg_right hexp_pow (Real.rpow_nonneg dist_nonneg s)
  exact (mul_le_mul_of_nonneg_left hrpow h3_nn).trans hrhs_le

/-- For $s > 1$ and $3^{2(s-1)} (|\lambda| (b - a))^s \le s^{s(2+s)}$, `integralOp` is a
type-$(\Im)$ $(\phi, F)$-contraction on $(C([a, b], \mathbb{R}), d_s)$ with
$d_s(x, y) = \Vert x - y \Vert_\infty^s$, sharp $b$-rectangular constant $3^{s - 1}$,
$F(t) = \ln t$, and $\phi(t) = 1 / (1 + t)$. -/
theorem integralOp_isBRecImContractionWith {a b s : ℝ} (hab : a ≤ b) (hs : 1 < s)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (hK_lip : ∀ t r : Set.Icc a b, ∀ u v : ℝ,
      |K t r u - K t r v| ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|u - v| + 1)) * |u - v|)
    {lam : ℝ} (hlam : (3 : ℝ) ^ (2 * (s - 1)) * (|lam| * (b - a)) ^ s ≤ s ^ (s * (2 + s))) :
    IsBRecImContractionWith (3 ^ (s - 1))
      (fun x y : C(Set.Icc a b, ℝ) ↦ dist x y ^ s) Real.log (fun t ↦ 1 / (1 + t))
      (integralOp a b hab hK_cont lam) := by
  refine ⟨⟨isPiriKumamFunction_real_log, isPhiControl_inv_one_add⟩, fun x y hpos ↦ ?_⟩
  let T := integralOp a b hab hK_cont lam
  let ds : C(Set.Icc a b, ℝ) → C(Set.Icc a b, ℝ) → ℝ := fun u v ↦ dist u v ^ s
  have hrec := rpow_dist_isRectangularBMetric (X := C(Set.Icc a b, ℝ)) hs.le
  have hxy : x ≠ y := by
    rintro rfl
    dsimp only [T, ds] at hpos
    rw [hrec.self] at hpos
    exact lt_irrefl _ hpos
  have hdxy_pos : 0 < ds x y := hrec.pos_of_ne hxy
  have h3_pos : 0 < (3 : ℝ) ^ (s - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hlhs_pos : 0 < ((3 : ℝ) ^ (s - 1)) ^ 2 * ds (T x) (T y) :=
    mul_pos (sq_pos_of_pos h3_pos) hpos
  have hcontr := integralOp_rpow_dist_contraction hab hs.le hK_cont hK_lip hlam x y
  have hlog := Real.log_le_log hlhs_pos hcontr
  have hexp_pos : 0 < Real.exp (-1 / (ds x y + 1)) := Real.exp_pos _
  rw [Real.log_mul hexp_pos.ne' hdxy_pos.ne', Real.log_exp, neg_div] at hlog
  have hF_mono : Real.log (ds x y) ≤ Real.log (brecImMax ds T x y) :=
    (isPiriKumamFunction_real_log.le_iff_le hdxy_pos
      (brecImMax_pos_of_apply_pos hrec hpos)).mpr (le_brecImMax_self ds T x y)
  have hcomm : 1 / (1 + ds x y) = 1 / (ds x y + 1) := by ring_nf
  dsimp only
  rw [hcomm]
  exact (by linarith : Real.log (((3 : ℝ) ^ (s - 1)) ^ 2 * ds (T x) (T y)) +
    1 / (ds x y + 1) ≤ Real.log (ds x y)).trans hF_mono

/-- For $s = 1$ and $|\lambda| (b - a) \le 1$, `integralOp` is a metric $(\phi, F)$-contraction
on $C([a, b], \mathbb{R})$ with $F(t) = \ln t$ and $\phi(t) = 1 / (1 + t)$. -/
theorem integralOp_isMetricPhiFContraction {a b : ℝ} (hab : a ≤ b)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (hK_lip : ∀ t r : Set.Icc a b, ∀ u v : ℝ,
      |K t r u - K t r v| ≤ (1 / (1 : ℝ) ^ (2 + (1 : ℝ))) * Real.exp (-1 / (|u - v| + 1)) *
        |u - v|)
    {lam : ℝ} (hlam : |lam| * (b - a) ≤ 1) :
    IsMetricPhiFContraction Real.log (fun t ↦ 1 / (1 + t)) (integralOp a b hab hK_cont lam) := by
  refine ⟨⟨isWardowskiFunction_real_log, isPhiControl_inv_one_add⟩, fun x y hTxy ↦ ?_⟩
  have hlam' : (3 : ℝ) ^ (2 * ((1 : ℝ) - 1)) * (|lam| * (b - a)) ^ (1 : ℝ) ≤
      (1 : ℝ) ^ ((1 : ℝ) * (2 + 1)) := by
    simpa using hlam
  have hcontr := integralOp_rpow_dist_contraction hab le_rfl hK_cont hK_lip hlam' x y
  simp only [sub_self, Real.rpow_zero, one_pow, one_mul, Real.rpow_one] at hcontr
  have hxy : x ≠ y := fun heq ↦ hTxy (by rw [heq])
  have hlhs_pos : 0 < dist (integralOp a b hab hK_cont lam x) (integralOp a b hab hK_cont lam y) :=
    dist_pos.mpr hTxy
  have hdxy_pos : 0 < dist x y := dist_pos.mpr hxy
  have hexp_pos : 0 < Real.exp (-1 / (dist x y + 1)) := Real.exp_pos _
  have hlog := Real.log_le_log hlhs_pos hcontr
  rw [Real.log_mul hexp_pos.ne' hdxy_pos.ne', Real.log_exp, neg_div] at hlog
  have hcomm : 1 / (1 + dist x y) = 1 / (dist x y + 1) := by ring_nf
  dsimp only
  rw [hcomm]
  linarith

/-- Explicit-parameter form of **Theorem 4.2**: for every $a \le b$, $s \ge 1$, continuous kernel
$K$ satisfying the exponential contraction bound, and $\lambda \in \mathbb{R}$ with
$3^{2(s-1)} (|\lambda| (b - a))^s \le s^{s(2+s)}$, the nonlinear Fredholm integral equation `(4.1)`
has a unique continuous solution in $C([a, b], \mathbb{R})$. -/
theorem existsUnique_integralEq_solution_of_le {a b s : ℝ} (hab : a ≤ b) (hs : 1 ≤ s)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (hK_lip : ∀ t r : Set.Icc a b, ∀ u v : ℝ,
      |K t r u - K t r v| ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|u - v| + 1)) * |u - v|)
    {lam : ℝ} (hlam : (3 : ℝ) ^ (2 * (s - 1)) * (|lam| * (b - a)) ^ s ≤ s ^ (s * (2 + s))) :
    ∃! x : C(Set.Icc a b, ℝ),
      ∀ t : Set.Icc a b,
        x t = lam * ∫ r in a..b, K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r)) := by
  have : Nonempty (C(Set.Icc a b, ℝ)) := ⟨ContinuousMap.const _ 0⟩
  have hfp : ∃! x : C(Set.Icc a b, ℝ), IsFixedPt (integralOp a b hab hK_cont lam) x := by
    rcases eq_or_lt_of_le hs with rfl | hgt
    · have hlam1 : |lam| * (b - a) ≤ 1 := by simpa using hlam
      exact (integralOp_isMetricPhiFContraction hab hK_cont hK_lip hlam1).existsUnique_fixedPt
    · exact (integralOp_isBRecImContractionWith hab hgt hK_cont hK_lip hlam).existsUnique_fixedPt
        (rpow_dist_isRectangularBMetric hgt.le)
        (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hgt))
        (rpow_dist_isComplete hgt.le)
  simpa only [isFixedPt_integralOp_iff] using hfp

/-- **Theorem 4.2**: for every $a \le b$, $s \ge 1$, and continuous kernel
$K : [a, b]^2 \times \mathbb{R} \to \mathbb{R}$ satisfying
$|K(t, r, u) - K(t, r, v)| \le \frac{1}{s^{2+s}} e^{-1 / (|u - v| + 1)} |u - v|$, there exists a
nonzero constant $\lambda$ (depending only on $a$ and $b$) for which the nonlinear Fredholm
integral equation `(4.1)` admits a unique solution $x \in C([a, b], \mathbb{R})$. -/
theorem existsUnique_integralEq_solution {a b s : ℝ} (hab : a ≤ b) (hs : 1 ≤ s)
    {K : Set.Icc a b → Set.Icc a b → ℝ → ℝ}
    (hK_cont : Continuous (fun p : Set.Icc a b × Set.Icc a b × ℝ ↦ K p.1 p.2.1 p.2.2))
    (hK_lip : ∀ t r : Set.Icc a b, ∀ u v : ℝ,
      |K t r u - K t r v| ≤ (1 / s ^ (2 + s)) * Real.exp (-1 / (|u - v| + 1)) * |u - v|) :
    ∃ lam : ℝ, lam ≠ 0 ∧ ∃! x : C(Set.Icc a b, ℝ),
      ∀ t : Set.Icc a b,
        x t = lam * ∫ r in a..b, K t (Set.projIcc a b hab r) (x (Set.projIcc a b hab r)) := by
  let lam : ℝ := 1 / (9 * max (b - a) 1)
  have hden_pos : 0 < 9 * max (b - a) 1 := by positivity
  have hlam_pos : 0 < lam := one_div_pos.mpr hden_pos
  have hprod_le : |lam| * (b - a) ≤ 1 / 9 := by
    rw [abs_of_pos hlam_pos, one_div_mul_eq_div, div_le_div_iff₀ hden_pos (by norm_num)]
    have hba : b - a ≤ max (b - a) 1 := le_max_left _ _
    linarith
  have hprod_nn : 0 ≤ |lam| * (b - a) := mul_nonneg (abs_nonneg lam) (sub_nonneg.mpr hab)
  have hrpow_le : (|lam| * (b - a)) ^ s ≤ (1 / 9 : ℝ) ^ s :=
    Real.rpow_le_rpow hprod_nn hprod_le (zero_le_one.trans hs)
  have hpow9 : (1 / 9 : ℝ) ^ s = (3 : ℝ) ^ (-(2 * s)) := by
    have h9 : (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h9, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hlhs_le : (3 : ℝ) ^ (2 * (s - 1)) * (|lam| * (b - a)) ^ s ≤ 1 := by
    calc
      (3 : ℝ) ^ (2 * (s - 1)) * (|lam| * (b - a)) ^ s
        ≤ (3 : ℝ) ^ (2 * (s - 1)) * (3 : ℝ) ^ (-(2 * s)) := by
          rw [← hpow9]
          exact mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by norm_num) _)
      _ = (3 : ℝ) ^ (2 * (s - 1) + -(2 * s)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = (3 : ℝ) ^ (-2 : ℝ) := by congr 1; ring
      _ ≤ 1 := by norm_num
  have hrhs_ge : (1 : ℝ) ≤ s ^ (s * (2 + s)) :=
    Real.one_le_rpow hs (mul_nonneg (zero_le_one.trans hs) (by linarith))
  exact ⟨lam, hlam_pos.ne',
    existsUnique_integralEq_solution_of_le hab hs hK_cont hK_lip (hlhs_le.trans hrhs_ge)⟩

/-- Concrete non-homogeneous intended-domain witness for Theorem 4.2 on $[0, 1]$ with $s = 2$ and
kernel $K(t, r, u) = t + \frac{1}{64} u$. -/
theorem existsUnique_integralEq_inhomogeneous_witness :
    ∃ lam : ℝ, lam ≠ 0 ∧ ∃! x : C(Set.Icc (0 : ℝ) 1, ℝ),
      ∀ t : Set.Icc (0 : ℝ) 1,
        x t = lam * ∫ r in (0 : ℝ)..1,
          ((t : ℝ) + (1 / 64 : ℝ) * x (Set.projIcc 0 1 zero_le_one r)) := by
  let K : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ → ℝ :=
    fun t _ u ↦ (t : ℝ) + (1 / 64 : ℝ) * u
  have hK_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × ℝ ↦
      K p.1 p.2.1 p.2.2) := by
    refine Continuous.add (continuous_subtype_val.comp continuous_fst) ?_
    exact continuous_const.mul (continuous_snd.comp continuous_snd)
  have hK_lip : ∀ t r : Set.Icc (0 : ℝ) 1, ∀ u v : ℝ,
      |K t r u - K t r v| ≤
        (1 / (2 : ℝ) ^ ((2 : ℝ) + 2)) * Real.exp (-1 / (|u - v| + 1)) * |u - v| := by
    intro t _ u v
    have heq : K t t u - K t t v = (1 / 64 : ℝ) * (u - v) := by simp only [K]; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    have hexp_ge : Real.exp (-1 : ℝ) ≤ Real.exp (-1 / (|u - v| + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (by linarith [abs_nonneg (u - v)]) (by positivity)
    have hcoeff : (1 / 64 : ℝ) ≤ (1 / (2 : ℝ) ^ ((2 : ℝ) + 2)) * Real.exp (-1 : ℝ) := by
      rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.exp_neg,
        ← one_div, one_div_mul_one_div, one_div_le_one_div (by norm_num) (by positivity)]
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have hle_coeff : (1 / 64 : ℝ) ≤
        (1 / (2 : ℝ) ^ ((2 : ℝ) + 2)) * Real.exp (-1 / (|u - v| + 1)) :=
      hcoeff.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
    exact mul_le_mul_of_nonneg_right hle_coeff (abs_nonneg _)
  exact existsUnique_integralEq_solution zero_le_one (by norm_num : (1 : ℝ) ≤ 2) hK_cont hK_lip

end Theorem42

end Papers.arxiv_2201_05689
