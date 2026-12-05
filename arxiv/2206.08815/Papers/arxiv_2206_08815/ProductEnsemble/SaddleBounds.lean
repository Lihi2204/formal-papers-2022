module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2206_08815.ProductEnsemble.Asymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Saddle-Point Constants, Quadratic Bounds, and Local Expansions for Product Kernels

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the additive
saddle-point constant `prodLogAsympConst m`, Gaussian second-moment integrals, and the Young/convex
saddle-point potential `prodSaddleF m y` together with its quadratic lower bounds and local limits
needed for the recursive Laplace expansion of `prodLog m`.

## Main declarations

- `Papers.arxiv_2206_08815.prodLogAsympConst`,
  `Papers.arxiv_2206_08815.prodLogAsympConst_def`,
  `Papers.arxiv_2206_08815.prodLogAsympConst_one`,
  `Papers.arxiv_2206_08815.prodLogAsympConst_succ`
- `Papers.arxiv_2206_08815.integrable_exp_neg_mul_sq`,
  `Papers.arxiv_2206_08815.integrable_sq_mul_exp_neg_mul_sq`,
  `Papers.arxiv_2206_08815.integral_sq_mul_exp_neg_mul_sq`
- `Papers.arxiv_2206_08815.prodSaddleF`, `Papers.arxiv_2206_08815.prodSaddleF_def`,
  `Papers.arxiv_2206_08815.prodSaddleF_nonneg`, `Papers.arxiv_2206_08815.young_prodSaddle`,
  `Papers.arxiv_2206_08815.exp_neg_saddle_mul_le`,
  `Papers.arxiv_2206_08815.saddle_exp_mul_sub_one_sq_le`,
  `Papers.arxiv_2206_08815.tendsto_saddleF_mul_exp`,
  `Papers.arxiv_2206_08815.tendsto_exp_neg_sub_one_sq`

## Source correspondence

- `ABEv2.tex`, Section 1.3 (`\eqref{Q products}`, lines 608–615)
  and Definition 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Asymptotic constant and Gaussian integrals -/

/-- Additive constant $c_m = -\frac{m - 1}{2} \log(2\pi) + \frac{1}{2} \log m$ in the
large-$u$ expansion (unnumbered large-$N$ potential asymptotic, Section 1.3, lines 608–613) of
`prodLog m u`. -/
def prodLogAsympConst (m : ℕ) : ℝ :=
  -((m : ℝ) - 1) / 2 * Real.log (2 * Real.pi) + 1 / 2 * Real.log (m : ℝ)

/-- Unfolding lemma for `prodLogAsympConst`. -/
theorem prodLogAsympConst_def (m : ℕ) :
    prodLogAsympConst m =
      -((m : ℝ) - 1) / 2 * Real.log (2 * Real.pi) + 1 / 2 * Real.log (m : ℝ) := by rfl

/-- Base constant `prodLogAsympConst 1 = 0`. -/
theorem prodLogAsympConst_one : prodLogAsympConst 1 = 0 := by simp [prodLogAsympConst]

/-- Recursive relation between `prodLogAsympConst (m + 1)` and `prodLogAsympConst m`. -/
theorem prodLogAsympConst_succ {m : ℕ} (hm : 1 ≤ m) :
    prodLogAsympConst (m + 1) =
      -Real.log (Real.exp (-prodLogAsympConst m) *
        Real.sqrt (2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_exp, Real.log_sqrt (by positivity), Real.log_div (by positivity) hm1_pos.ne',
    Real.log_mul (by positivity) hm_pos.ne']
  dsimp [prodLogAsympConst]; push_cast; ring

/-- Integrability of `x ↦ Real.exp (-a * x ^ 2)` on `ℝ` for `a > 0`. -/
theorem integrable_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 0)

/-- Integrability of `x ↦ x ^ 2 * Real.exp (-a * x ^ 2)` on `ℝ` for `a > 0`. -/
theorem integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) := by
  refine (integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Gaussian second moment `∫ x, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (π / a) / (2 * a)`
for `a > 0`. -/
theorem integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := id) (u' := fun _ ↦ 1)
    (v := fun x : ℝ ↦ -Real.exp (-a * x ^ 2) / (2 * a))
    (v' := fun x : ℝ ↦ x * Real.exp (-a * x ^ 2))
    (fun x _ ↦ hasDerivAt_id x)
    (fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-a * (2 * x)) x :=
        ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by ring)
      refine ((hd.exp.neg).div_const (2 * a)).congr_deriv ?_
      field_simp [ha.ne'])
    ((integrable_sq_mul_exp_neg_mul_sq ha).congr (Eventually.of_forall fun x ↦ by
      dsimp; ring))
    ((integrable_exp_neg_mul_sq ha).div_const (2 * a) |>.neg.congr
      (Eventually.of_forall fun x ↦ by dsimp; ring))
    ((integrable_mul_exp_neg_mul_sq ha).div_const (2 * a) |>.neg.congr
      (Eventually.of_forall fun x ↦ by dsimp; ring))
  rw [show ∫ x : ℝ, id x * (x * Real.exp (-a * x ^ 2)) =
      ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring),
    show -∫ x : ℝ, (1 : ℝ) * (-Real.exp (-a * x ^ 2) / (2 * a)) =
      (1 / (2 * a)) * ∫ x : ℝ, Real.exp (-a * x ^ 2) by
      rw [← integral_neg, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring),
    integral_gaussian a] at h1
  linarith [show (1 / (2 * a)) * Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / a) / (2 * a) by
    ring]

/-! ### 2. Saddle-point excess potential, quadratic bounds, and local limits -/

/-- Excess saddle-point exponent `m * exp (y / m) + exp (-y) - (m + 1)`. -/
def prodSaddleF (m : ℕ) (y : ℝ) : ℝ :=
  (m : ℝ) * Real.exp (y / (m : ℝ)) + Real.exp (-y) - ((m + 1 : ℕ) : ℝ)

/-- Unfolding lemma for `prodSaddleF`. -/
theorem prodSaddleF_def (m : ℕ) (y : ℝ) :
    prodSaddleF m y = (m : ℝ) * Real.exp (y / (m : ℝ)) + Real.exp (-y) - ((m + 1 : ℕ) : ℝ) := by
  rfl

private lemma hasDerivAt_prodSaddleF {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    HasDerivAt (prodSaddleF m) (Real.exp (y / (m : ℝ)) - Real.exp (-y)) y ∧
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / (m : ℝ)) - Real.exp (-t))
      (1 / (m : ℝ) * Real.exp (y / (m : ℝ)) + Real.exp (-y)) y := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hd1 := ((hasDerivAt_id y).div_const (m : ℝ)).exp
  have hd2 := (hasDerivAt_id y).neg.exp
  refine ⟨(((hd1.const_mul (m : ℝ)).add hd2).sub_const _).congr_deriv ?_,
    (hd1.sub hd2).congr_deriv ?_⟩
  · simp; field_simp [hm_ne]; ring
  · simp; ring

private lemma sq_div_two_mul_le_prodSaddleF {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    y ^ 2 / (2 * (m : ℝ)) ≤ prodSaddleF m y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : ℝ → ℝ := fun t ↦ prodSaddleF m t - t ^ 2 / (2 * (m : ℝ))
  let g' : ℝ → ℝ := fun t ↦ Real.exp (t / (m : ℝ)) - Real.exp (-t) - t / (m : ℝ)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((hasDerivAt_prodSaddleF hm t).1.sub (((hasDerivAt_pow 2 t).div_const _))).congr_deriv
      (by dsimp [g']; field_simp [hm_pos.ne'])
  have hg' : ∀ t, HasDerivAt g' (1 / (m : ℝ) * Real.exp (t / (m : ℝ)) + Real.exp (-t) -
      1 / (m : ℝ)) t := fun t ↦
    ((hasDerivAt_prodSaddleF hm t).2.sub ((hasDerivAt_id t).div_const (m : ℝ))).congr_deriv
      (by ring)
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg (fun t ↦ (hg' t).differentiableAt)
    fun t ↦ by
      rw [(hg' t).deriv]
      rcases le_total 0 t with ht | ht
      · have hexp := Real.one_le_exp (div_nonneg ht hm_pos.le)
        linarith [Real.exp_pos (-t), show (0 : ℝ) ≤ 1 / (m : ℝ) * (Real.exp (t / (m : ℝ)) - 1)
          from mul_nonneg (by positivity) (sub_nonneg.mpr hexp)]
      · have h1m : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
        linarith [Real.one_le_exp (neg_nonneg.mpr ht),
          mul_pos (by positivity : 0 < 1 / (m : ℝ)) (Real.exp_pos (t / (m : ℝ)))]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g, prodSaddleF]
  suffices h : 0 ≤ g y from sub_nonneg.mp h
  rcases le_total 0 y with hy | hy
  · rw [← hg0]
    exact (monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hg t).deriv, ← hg'0]; exact hg'_mono (interior_subset ht).1)
      (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  · rw [← hg0]
    exact (antitoneOn_of_deriv_nonpos (convex_Icc y 0)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hg t).deriv, ← hg'0]; exact hg'_mono (interior_subset ht).2)
      (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy

private lemma sq_div_two_le_prodSaddleF_of_nonpos {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y ≤ 0) :
    y ^ 2 / 2 ≤ prodSaddleF m y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : ℝ → ℝ := fun t ↦ prodSaddleF m t - t ^ 2 / 2
  let g' : ℝ → ℝ := fun t ↦ Real.exp (t / (m : ℝ)) - Real.exp (-t) - t
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((hasDerivAt_prodSaddleF hm t).1.sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
      (by dsimp [g']; ring)
  have hg' : ∀ t, HasDerivAt g' (1 / (m : ℝ) * Real.exp (t / (m : ℝ)) + Real.exp (-t) - 1) t :=
    fun t ↦ ((hasDerivAt_prodSaddleF hm t).2.sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hg'_mono : MonotoneOn g' (Iic 0) := monotoneOn_of_deriv_nonneg (convex_Iic 0)
    (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hg' t).deriv]
      have ht0 : t ≤ 0 := interior_subset ht
      linarith [Real.one_le_exp (neg_nonneg.mpr ht0),
        mul_pos (by positivity : 0 < 1 / (m : ℝ)) (Real.exp_pos (t / (m : ℝ)))]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg0 : g 0 = 0 := by simp [g, prodSaddleF]
  suffices h : 0 ≤ g y from sub_nonneg.mp h
  rw [← hg0]
  exact (antitoneOn_of_deriv_nonpos (convex_Icc y 0)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hg t).deriv, ← hg'0]
      exact hg'_mono (interior_subset ht).2 (mem_Iic.mpr le_rfl) (interior_subset ht).2)
    (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy

/-- Nonnegativity `0 ≤ prodSaddleF m y` for every `m ≥ 1` and `y : ℝ`. -/
theorem prodSaddleF_nonneg {m : ℕ} (hm : 1 ≤ m) (y : ℝ) : 0 ≤ prodSaddleF m y :=
  (div_nonneg (sq_nonneg y) (by positivity)).trans (sq_div_two_mul_le_prodSaddleF hm y)

/-- Saddle-point decomposition of `m * exp (v / m) + exp (u - v) - (m + 1) * exp (u / (m + 1))`. -/
theorem young_prodSaddle {m : ℕ} (hm : 1 ≤ m) (u v : ℝ) :
    (m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) -
      ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) =
    Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
      prodSaddleF m (v - (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u) := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : v / (m : ℝ) = u / ((m + 1 : ℕ) : ℝ) +
      (v - (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u) / (m : ℝ) := by
    push_cast; field_simp [hm_ne, hm1_ne]; ring
  have h2 : u - v = u / ((m + 1 : ℕ) : ℝ) + -(v - (m : ℝ) / ((m + 1 : ℕ) : ℝ) * u) := by
    push_cast; field_simp [hm1_ne]; ring
  rw [prodSaddleF_def, h1, Real.exp_add, h2, Real.exp_add]; ring

/-- Uniform Gaussian upper bounds for the rescaled saddle-point kernel (`0 ≤ u`). -/
theorem exp_neg_saddle_mul_le {m : ℕ} (hm : 1 ≤ m) {u s : ℝ} (hu : 0 ≤ u) :
    let R := Real.exp (u / ((m + 1 : ℕ) : ℝ))
    let r := Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
    Real.exp (-R * prodSaddleF m (s / r) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r)) ≤
      Real.exp (1 / 4) * Real.exp (-s ^ 2 / (4 * (m : ℝ))) ∧
    Real.exp (-(1 / 2) * R * prodSaddleF m (s / r) - ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r)) ≤
      Real.exp (1 / 2) * Real.exp (-s ^ 2 / (8 * (m : ℝ))) := by
  intro R r; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr_ge1 : 1 ≤ r := Real.one_le_exp (div_nonneg hu (by positivity))
  have hr2 : r ^ 2 = R := by
    dsimp [r, R]; rw [sq, ← Real.exp_add]; congr 1; field_simp; ring
  have hRs : R * (s / r) ^ 2 = s ^ 2 := by
    rw [div_pow, hr2, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hlin : |((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r)| ≤ |s| / 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ)),
      abs_of_nonneg (sub_nonneg.mpr hm_ge1), abs_div, abs_of_pos (Real.exp_pos _)]
    have h1 : ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have h2 : |s| / r ≤ |s| := div_le_self (abs_nonneg s) hr_ge1
    have h3 : 0 ≤ |s| / r := div_nonneg (abs_nonneg s) (Real.exp_pos _).le
    nlinarith
  have h1m : s ^ 2 / (4 * (m : ℝ)) ≤ s ^ 2 / 4 :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by linarith)
  have h2m : s ^ 2 / (8 * (m : ℝ)) ≤ s ^ 2 / 8 :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) (by linarith)
  rw [← Real.exp_add, ← Real.exp_add]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · rcases le_total 0 (s / r) with hy | hy
    · have hf : R * ((s / r) ^ 2 / (2 * (m : ℝ))) ≤ R * prodSaddleF m (s / r) :=
        mul_le_mul_of_nonneg_left (sq_div_two_mul_le_prodSaddleF hm (s / r))
          (Real.exp_pos _).le
      have hy_lin : 0 ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hm_ge1) (by positivity)) hy
      have h1 : R * ((s / r) ^ 2 / (2 * (m : ℝ))) = s ^ 2 / (2 * (m : ℝ)) := by
        rw [← mul_div_assoc, hRs]
      have h2 : s ^ 2 / (2 * (m : ℝ)) = 2 * (s ^ 2 / (4 * (m : ℝ))) := by ring
      have h3 : -s ^ 2 / (4 * (m : ℝ)) = -(s ^ 2 / (4 * (m : ℝ))) := by ring
      linarith [div_nonneg (sq_nonneg s) (by positivity : 0 ≤ 4 * (m : ℝ))]
    · have hf : R * ((s / r) ^ 2 / 2) ≤ R * prodSaddleF m (s / r) :=
        mul_le_mul_of_nonneg_left (sq_div_two_le_prodSaddleF_of_nonpos hm hy)
          (Real.exp_pos _).le
      have h1 : R * ((s / r) ^ 2 / 2) = s ^ 2 / 2 := by rw [← mul_div_assoc, hRs]
      have h2 : -s ^ 2 / (4 * (m : ℝ)) = -(s ^ 2 / (4 * (m : ℝ))) := by ring
      linarith [neg_abs_le (((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r)), sq_nonneg (|s| - 1),
        sq_abs s]
  · rcases le_total 0 (s / r) with hy | hy
    · have hf := mul_le_mul_of_nonneg_left (sq_div_two_mul_le_prodSaddleF hm (s / r))
        (by positivity : 0 ≤ 1 / 2 * R)
      have hy_lin : 0 ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hm_ge1) (by positivity)) hy
      have h1 : 1 / 2 * R * ((s / r) ^ 2 / (2 * (m : ℝ))) = s ^ 2 / (4 * (m : ℝ)) := by
        rw [← mul_div_assoc, mul_assoc (1 / 2), hRs]; ring
      have h2 : s ^ 2 / (4 * (m : ℝ)) = 2 * (s ^ 2 / (8 * (m : ℝ))) := by ring
      have h3 : -s ^ 2 / (8 * (m : ℝ)) = -(s ^ 2 / (8 * (m : ℝ))) := by ring
      linarith [div_nonneg (sq_nonneg s) (by positivity : 0 ≤ 8 * (m : ℝ))]
    · have hf := mul_le_mul_of_nonneg_left (sq_div_two_le_prodSaddleF_of_nonpos hm hy)
        (by positivity : 0 ≤ 1 / 2 * R)
      have h1 : 1 / 2 * R * ((s / r) ^ 2 / 2) = s ^ 2 / 4 := by
        rw [← mul_div_assoc, mul_assoc (1 / 2), hRs]; ring
      have hsq_half : |s| / 2 ≤ s ^ 2 / 8 + 1 / 2 := by
        have : 0 ≤ (|s| - 2) ^ 2 := sq_nonneg (|s| - 2)
        have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
        linarith
      have h3 : -s ^ 2 / (8 * (m : ℝ)) = -(s ^ 2 / (8 * (m : ℝ))) := by ring
      linarith [neg_abs_le (((m : ℝ) - 1) / (2 * (m : ℝ)) * (s / r))]

/-- Uniform polynomial-Gaussian bound for `R * (exp (-(s / r)) - 1) ^ 2 * exp (-R/2 * F(s/r))`
(`0 ≤ u`). -/
theorem saddle_exp_mul_sub_one_sq_le {m : ℕ} (hm : 1 ≤ m) {u s : ℝ} (hu : 0 ≤ u) :
    let R := Real.exp (u / ((m + 1 : ℕ) : ℝ))
    let r := Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
    R * (Real.exp (-(s / r)) - 1) ^ 2 * Real.exp (-(1 / 2) * R * prodSaddleF m (s / r)) ≤
      Real.exp 2 * s ^ 2 + 8 * (max (2 : ℝ) (4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ))) ^ 2 := by
  intro R r; set y := s / r
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_ge1 : 1 ≤ R := Real.one_le_exp (div_nonneg hu (by positivity))
  have hr2 : r ^ 2 = R := by
    dsimp [r, R]; rw [sq, ← Real.exp_add]; congr 1; field_simp; ring
  have hRs : R * y ^ 2 = s ^ 2 := by
    dsimp [y]; rw [div_pow, hr2, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hexp_le1 : Real.exp (-(1 / 2) * R * prodSaddleF m y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [prodSaddleF_nonneg hm y, hR_ge1])
  rcases le_or_gt (-1) y with hy | hy
  · have hsq_le : (Real.exp (-y) - 1) ^ 2 ≤ Real.exp 2 * y ^ 2 := by
      rcases le_total 0 y with hy0 | hy0
      · have h1 : 0 ≤ 1 - Real.exp (-y) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have h2 : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
        rw [← neg_sq (Real.exp (-y) - 1), neg_sub]
        exact (pow_le_pow_left₀ h1 h2 2).trans (le_mul_of_one_le_left (sq_nonneg y)
          (Real.one_le_exp (by norm_num)))
      · have h1 : 0 ≤ Real.exp (-y) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
        have h2 : Real.exp (-y) - 1 ≤ Real.exp 1 * (-y) := by
          have hadd := Real.add_one_le_exp y
          have he := mul_le_mul_of_nonneg_left (show 1 - Real.exp y ≤ -y by linarith)
            (Real.exp_pos (-y)).le
          rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
          exact he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
            (by linarith))
        refine (pow_le_pow_left₀ h1 h2 2).trans_eq ?_
        rw [mul_pow, ← Real.exp_nat_mul, neg_sq]; norm_num
    calc R * (Real.exp (-y) - 1) ^ 2 * Real.exp (-(1 / 2) * R * prodSaddleF m y)
        ≤ R * (Real.exp 2 * y ^ 2) * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hsq_le (zero_le_one.trans hR_ge1)) hexp_le1
          (Real.exp_pos _).le (by positivity)
      _ = Real.exp 2 * s ^ 2 := by
          rw [mul_one, ← mul_assoc, mul_comm R (Real.exp 2), mul_assoc, hRs]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · set Cm : ℝ := max (2 : ℝ) (4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ))
    have hf_ge : 1 / (2 * (m : ℝ)) ≤ prodSaddleF m y :=
      (by rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith :
        1 / (2 * (m : ℝ)) ≤ y ^ 2 / (2 * (m : ℝ))).trans (sq_div_two_mul_le_prodSaddleF hm y)
    have hdiff_le : Real.exp (-y) - 1 ≤ Cm * prodSaddleF m y := by
      rcases le_or_gt (Real.exp (-y)) (2 * ((m + 1 : ℕ) : ℝ)) with hle | hgt
      · have h1 : Real.exp (-y) - 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) := by linarith
        have h2 : 2 * ((m + 1 : ℕ) : ℝ) ≤ (4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ)) * prodSaddleF m y :=
          by
            have := mul_le_mul_of_nonneg_left hf_ge
              (by positivity : 0 ≤ 4 * (m : ℝ) * ((m + 1 : ℕ) : ℝ))
            refine (le_of_eq ?_).trans this; field_simp [hm_pos.ne']; norm_num
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (prodSaddleF_nonneg hm y)))
      · have h1 : Real.exp (-y) - 1 ≤ 2 * prodSaddleF m y := by
          have : 0 < Real.exp (y / (m : ℝ)) := Real.exp_pos _
          rw [prodSaddleF_def] at *; nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (prodSaddleF_nonneg hm y))
    have hdiff_nn : 0 ≤ Real.exp (-y) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    have ht_exp : (R * prodSaddleF m y) ^ 2 * Real.exp (-(1 / 2) * R * prodSaddleF m y) ≤ 8 := by
      have hx2 := Real.pow_div_factorial_le_exp (R * prodSaddleF m y / 2)
        (div_nonneg (mul_nonneg (Real.exp_pos _).le (prodSaddleF_nonneg hm y)) zero_le_two) 2
      rw [show (2! : ℝ) = 2 by norm_num] at hx2
      have hpos := Real.exp_pos (-(1 / 2) * R * prodSaddleF m y)
      have hmul : Real.exp (R * prodSaddleF m y / 2) *
          Real.exp (-(1 / 2) * R * prodSaddleF m y) = 1 := by
        rw [← Real.exp_add, show R * prodSaddleF m y / 2 + -(1 / 2) * R * prodSaddleF m y = 0 by
          ring, Real.exp_zero]
      nlinarith
    have hinvR : Cm ^ 2 / R ≤ Cm ^ 2 := div_le_self (sq_nonneg _) hR_ge1
    calc R * (Real.exp (-y) - 1) ^ 2 * Real.exp (-(1 / 2) * R * prodSaddleF m y)
        ≤ R * (Cm * prodSaddleF m y) ^ 2 * Real.exp (-(1 / 2) * R * prodSaddleF m y) := by
          gcongr
      _ = (Cm ^ 2 / R) * ((R * prodSaddleF m y) ^ 2 *
          Real.exp (-(1 / 2) * R * prodSaddleF m y)) := by
          field_simp [(Real.exp_pos _).ne']
      _ ≤ Cm ^ 2 * 8 := mul_le_mul hinvR ht_exp (by positivity) (sq_nonneg _)
      _ ≤ Real.exp 2 * s ^ 2 + 8 * Cm ^ 2 := by
          linarith [mul_nonneg (Real.exp_pos 2).le (sq_nonneg s)]

/-- Pointwise quadratic limit of `R(u) * prodSaddleF m (s / r(u))` as `u → +∞`. -/
theorem tendsto_saddleF_mul_exp {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
      prodSaddleF m (s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))))
      atTop (𝓝 (((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * s ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let y : ℝ → ℝ := fun u ↦ s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
  have hy0 : Tendsto y atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by positivity)))
  have hsad_o : (fun u : ℝ ↦ prodSaddleF m (y u) - ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * y u ^ 2)
      =o[atTop] fun u ↦ y u ^ 2 := by
    have h1 := ((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto
      (by simpa using hy0.div_const (m : ℝ))).const_mul_left (m : ℝ)
    have h2 := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto (by simpa using hy0.neg)
    have h1' : (fun u : ℝ ↦ (m : ℝ) * (Real.exp (y u / (m : ℝ)) - (1 + y u / (m : ℝ) +
        (y u / (m : ℝ)) ^ 2 / 2))) =o[atTop] fun u ↦ y u ^ 2 := by
      refine (h1.congr_left fun u ↦ ?_).trans_isBigO (isBigO_iff.mpr ⟨1 / (m : ℝ) ^ 2,
        Eventually.of_forall fun u ↦ ?_⟩)
      · simp [Finset.sum_range_succ, Nat.factorial]
      · rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
          (sq_nonneg _), div_pow, one_div, mul_comm, ← div_eq_mul_inv]
    have h2' : (fun u : ℝ ↦ Real.exp (-y u) - (1 - y u + y u ^ 2 / 2)) =o[atTop]
        fun u ↦ y u ^ 2 :=
      h2.congr' (Eventually.of_forall fun u ↦ by
        simp [Finset.sum_range_succ, Nat.factorial]; ring)
        (Eventually.of_forall fun u ↦ by simp)
    refine (h1'.add h2').congr_left fun u ↦ ?_
    rw [prodSaddleF_def]; push_cast; field_simp [hm_pos.ne']; ring
  rcases eq_or_ne s 0 with rfl | hs
  · simp [prodSaddleF]
  · have hlim := ((Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun u h0 ↦
      absurd h0 (pow_ne_zero 2 (div_ne_zero hs (Real.exp_pos _).ne')))).mp hsad_o).const_mul (s ^ 2)
    rw [mul_zero] at hlim
    have hfin := hlim.add_const (((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * s ^ 2)
    rw [zero_add] at hfin
    refine hfin.congr (fun u ↦ ?_)
    have hy_ne : y u ≠ 0 := div_ne_zero hs (Real.exp_pos _).ne'
    have hRy : Real.exp (u / ((m + 1 : ℕ) : ℝ)) * y u ^ 2 = s ^ 2 := by
      dsimp [y]; rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (u / (2 * ((m + 1 : ℕ) : ℝ))) =
        u / ((m + 1 : ℕ) : ℝ) by push_cast; field_simp,
        mul_div_cancel₀ _ (Real.exp_pos _).ne']
    calc s ^ 2 * ((prodSaddleF m (y u) - ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * y u ^ 2) /
          (s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))) ^ 2) +
          ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * s ^ 2
        = s ^ 2 * ((prodSaddleF m (y u) - ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * y u ^ 2) /
          y u ^ 2) + ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * s ^ 2 := rfl
      _ = (Real.exp (u / ((m + 1 : ℕ) : ℝ)) * y u ^ 2) *
            ((prodSaddleF m (y u) - ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * y u ^ 2) / y u ^ 2) +
            ((m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) * (Real.exp (u / ((m + 1 : ℕ) : ℝ)) * y u ^ 2) := by
          rw [hRy]
      _ = Real.exp (u / ((m + 1 : ℕ) : ℝ)) * prodSaddleF m (y u) := by
          field_simp [hm_pos.ne', hy_ne]; ring

/-- Pointwise limit `R(u) * (exp (-(s / r(u))) - 1) ^ 2 → s ^ 2` as `u → +∞`. -/
theorem tendsto_exp_neg_sub_one_sq {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
      (Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) - 1) ^ 2)
      atTop (𝓝 (s ^ 2)) := by
  let r : ℝ → ℝ := fun u ↦ Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ)))
  have hy0 : Tendsto (fun u : ℝ ↦ -(s / r u)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by positivity)))).neg.trans_eq
      (congrArg 𝓝 neg_zero)
  have h1 := ((Real.exp_sub_sum_range_succ_isLittleO_pow 1).comp_tendsto hy0).congr_right
    fun _ ↦ pow_one _
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hlim : Tendsto (fun u : ℝ ↦ (Real.exp (-(s / r u)) - 1) / (-(s / r u))) atTop (𝓝 1) := by
      have ht := (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun u h0 ↦
        absurd h0 (neg_ne_zero.mpr (div_ne_zero hs (Real.exp_pos _).ne')))).mp h1
      have ht1 := ht.add_const 1
      rw [zero_add] at ht1
      refine ht1.congr' (Eventually.of_forall fun u ↦ ?_)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Function.comp_apply]
      have hne : -(s / r u) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hs (Real.exp_pos _).ne')
      dsimp only [r] at hne ⊢
      field_simp [hne]; ring
    have hsq : Tendsto (fun u : ℝ ↦ Real.exp (u / ((m + 1 : ℕ) : ℝ)) *
        (Real.exp (-(s / Real.exp (u / (2 * ((m + 1 : ℕ) : ℝ))))) - 1) ^ 2)
        atTop (𝓝 (s ^ 2 * 1 ^ 2)) := by
      refine ((hlim.pow 2).const_mul (s ^ 2)).congr (fun u ↦ ?_)
      have hr2 : r u ^ 2 = Real.exp (u / ((m + 1 : ℕ) : ℝ)) := by
        dsimp [r]; rw [sq, ← Real.exp_add]; congr 1; field_simp; ring
      rw [div_pow, neg_sq, div_pow, ← hr2]
      dsimp only [r]
      field_simp [hs, (Real.exp_pos _).ne']
    simpa using hsq

end Papers.arxiv_2206_08815
