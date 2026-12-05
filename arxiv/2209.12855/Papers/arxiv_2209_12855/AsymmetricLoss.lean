module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeria Bignozzi, Luca Merlo, Lea Petrella,
   "Inter-order relations between moments of a Student $t$ distribution, with an application to
   $L_p$-quantiles", arXiv:2209.12855, https://arxiv.org/abs/2209.12855v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Asymmetric Power Loss Function

This module formalizes the asymmetric power loss function $\ell_{p,\tau}(x) = \tau (x_+)^p +
(1 - \tau)(x_-)^p$ and its analytic properties from Section 4 of Bignozzi, Merlo, and Petrella
("Inter-order relations between moments of a Student $t$ distribution, with an application to
$L_p$-quantiles", arXiv:2209.12855) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_12855.asymmetricPowerLoss` — the asymmetric power loss
  $\ell_{p,\tau}(x) = \tau (x_+)^p + (1 - \tau)(x_-)^p$, with zero, sign-branch, positivity,
  reflection, positive homogeneity, and symmetric ($\tau = 1 / 2$) identities.
* `Papers.arxiv_2209_12855.continuous_asymmetricPowerLoss`,
  `Papers.arxiv_2209_12855.measurable_asymmetricPowerLoss`,
  `Papers.arxiv_2209_12855.abs_asymmetricPowerLoss_sub_le`,
  `Papers.arxiv_2209_12855.abs_asymmetricPowerLoss_sub_sub_le`, and
  `Papers.arxiv_2209_12855.integrable_asymmetricPowerLoss_iff` — continuity, Borel
  measurability, local Lipschitz bounds, and moment equivalence for integrability.
* `Papers.arxiv_2209_12855.hasDerivAt_asymmetricPowerLoss`,
  `Papers.arxiv_2209_12855.hasDerivAt_asymmetricPowerLoss_sub`,
  `Papers.arxiv_2209_12855.strictMono_focPointwise`,
  `Papers.arxiv_2209_12855.convexOn_asymmetricPowerLoss`, and
  `Papers.arxiv_2209_12855.strictConvexOn_asymmetricPowerLoss` — differentiability, strict
  monotonicity of the pointwise first-order score, convexity ($p \ge 1$), and strict convexity
  ($p \ge 2$).

## Source correspondence

* Section 4 (`\label{seq:lp-quant}`, `\eqref{eq:Lpquantilescore}`, `\eqref{eq:Lpquantile}`):
  `asymmetricPowerLoss` and its algebraic, regularity, differentiability, and convexity APIs.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2209_12855

/-! ### Definition and algebraic properties -/

/-- The asymmetric power loss function $\ell_{p,\tau}(x) = \tau (x_+)^p + (1 - \tau)(x_-)^p$
used to define $L_p$-quantiles. -/
def asymmetricPowerLoss (p : ℕ) (τ x : ℝ) : ℝ :=
  τ * x⁺ ^ p + (1 - τ) * x⁻ ^ p

/-- Definitional unfolding of `asymmetricPowerLoss`. -/
theorem asymmetricPowerLoss_def (p : ℕ) (τ x : ℝ) :
    asymmetricPowerLoss p τ x = τ * x⁺ ^ p + (1 - τ) * x⁻ ^ p :=
  rfl

/-- Value of `asymmetricPowerLoss p τ` at `0` (`1` if `p = 0`, and `0` otherwise). -/
@[simp, grind =]
theorem asymmetricPowerLoss_zero (p : ℕ) (τ : ℝ) :
    asymmetricPowerLoss p τ 0 = if p = 0 then 1 else 0 := by
  rw [asymmetricPowerLoss_def, posPart_zero, negPart_zero]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · simp [hp]

/-- For `0 < p`, the asymmetric power loss vanishes at `0`. -/
theorem asymmetricPowerLoss_zero_of_pos {p : ℕ} (hp : 0 < p) (τ : ℝ) :
    asymmetricPowerLoss p τ 0 = 0 := by
  simp [hp.ne']

/-- At successor order `p + 1`, the asymmetric power loss vanishes at `0`. -/
@[grind =]
theorem asymmetricPowerLoss_succ_zero (p : ℕ) (τ : ℝ) :
    asymmetricPowerLoss (p + 1) τ 0 = 0 :=
  asymmetricPowerLoss_zero_of_pos (Nat.succ_pos p) τ

/-- On `[0, ∞)`, for `0 < p`, `asymmetricPowerLoss p τ x` simplifies to `τ * x ^ p`. -/
theorem asymmetricPowerLoss_of_nonneg {p : ℕ} (hp : 0 < p) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    asymmetricPowerLoss p τ x = τ * x ^ p := by
  rw [asymmetricPowerLoss_def, posPart_eq_self.mpr hx, negPart_eq_zero.mpr hx,
    zero_pow hp.ne', mul_zero, add_zero]

/-- On `(-∞, 0]`, for `0 < p`, `asymmetricPowerLoss p τ x` simplifies to `(1 - τ) * (-x) ^ p`. -/
theorem asymmetricPowerLoss_of_nonpos {p : ℕ} (hp : 0 < p) (τ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    asymmetricPowerLoss p τ x = (1 - τ) * (-x) ^ p := by
  rw [asymmetricPowerLoss_def, posPart_eq_zero.mpr hx, negPart_eq_neg.mpr hx,
    zero_pow hp.ne', mul_zero, zero_add]

/-- For `τ ∈ [0, 1]`, `asymmetricPowerLoss p τ x` is nonnegative for all `p : ℕ` and `x : ℝ`. -/
theorem asymmetricPowerLoss_nonneg {p : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ asymmetricPowerLoss p τ x := by
  rw [asymmetricPowerLoss_def]
  exact add_nonneg (mul_nonneg hτ.1 (pow_nonneg (posPart_nonneg x) _))
    (mul_nonneg (sub_nonneg.mpr hτ.2) (pow_nonneg (negPart_nonneg x) _))

/-- For `0 < p`, `τ ∈ (0, 1)`, and `x ≠ 0`, `asymmetricPowerLoss p τ x` is strictly positive. -/
theorem asymmetricPowerLoss_pos {p : ℕ} (hp : 0 < p) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {x : ℝ} (hx : x ≠ 0) : 0 < asymmetricPowerLoss p τ x := by
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · rw [asymmetricPowerLoss_of_nonpos hp τ hxlt.le]
    exact mul_pos (sub_pos.mpr hτ.2) (pow_pos (neg_pos.mpr hxlt) p)
  · rw [asymmetricPowerLoss_of_nonneg hp τ hxgt.le]
    exact mul_pos hτ.1 (pow_pos hxgt p)

/-- For `0 < p` and `τ ∈ (0, 1)`, `asymmetricPowerLoss p τ x = 0` iff `x = 0`. -/
theorem asymmetricPowerLoss_eq_zero_iff {p : ℕ} (hp : 0 < p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} :
    asymmetricPowerLoss p τ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ asymmetricPowerLoss_zero_of_pos hp τ⟩
  by_contra hx
  exact (asymmetricPowerLoss_pos hp hτ hx).ne' h

/-- Reflection symmetry: negating `x` in `asymmetricPowerLoss p τ` replaces `τ` with `1 - τ`. -/
theorem asymmetricPowerLoss_neg (p : ℕ) (τ x : ℝ) :
    asymmetricPowerLoss p τ (-x) = asymmetricPowerLoss p (1 - τ) x := by
  rw [asymmetricPowerLoss_def, asymmetricPowerLoss_def, posPart_neg, negPart_neg]
  ring

private lemma posPart_mul_of_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : (b * x)⁺ = b * x⁺ := by
  rcases le_or_gt 0 x with hx | hx
  · rw [posPart_eq_self.mpr (mul_nonneg hb hx), posPart_eq_self.mpr hx]
  · rw [posPart_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hb hx.le),
      posPart_eq_zero.mpr hx.le, mul_zero]

private lemma negPart_mul_of_nonneg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : (b * x)⁻ = b * x⁻ := by
  have h : -(b * x) = b * (-x) := by ring
  simpa only [← posPart_neg, h] using posPart_mul_of_nonneg hb (-x)

/-- Positive homogeneity of degree `p` of `asymmetricPowerLoss p τ` for `0 ≤ b`. -/
theorem asymmetricPowerLoss_mul_nonneg (p : ℕ) (τ : ℝ) {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    asymmetricPowerLoss p τ (b * x) = b ^ p * asymmetricPowerLoss p τ x := by
  rw [asymmetricPowerLoss_def, asymmetricPowerLoss_def, posPart_mul_of_nonneg hb,
    negPart_mul_of_nonneg hb, mul_pow, mul_pow]
  ring

/-- At `τ = 1 / 2` with `0 < p`, `asymmetricPowerLoss p (1 / 2) x = |x| ^ p / 2`. -/
theorem asymmetricPowerLoss_half {p : ℕ} (hp : 0 < p) (x : ℝ) :
    asymmetricPowerLoss p (1 / 2) x = |x| ^ p / 2 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [asymmetricPowerLoss_of_nonneg hp _ hx, abs_of_nonneg hx]; ring
  · rw [asymmetricPowerLoss_of_nonpos hp _ hx.le, abs_of_neg hx]; ring

/-- Upper bound `asymmetricPowerLoss p τ x ≤ |x| ^ p` for `0 < p` and `τ ∈ [0, 1]`. -/
theorem asymmetricPowerLoss_le_abs_pow {p : ℕ} (hp : 0 < p) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    asymmetricPowerLoss p τ x ≤ |x| ^ p := by
  rcases le_or_gt 0 x with hx | hx
  · rw [asymmetricPowerLoss_of_nonneg hp τ hx, abs_of_nonneg hx]
    exact mul_le_of_le_one_left (pow_nonneg hx p) hτ.2
  · rw [asymmetricPowerLoss_of_nonpos hp τ hx.le, abs_of_neg hx]
    exact mul_le_of_le_one_left (pow_nonneg (neg_nonneg.mpr hx.le) p) (by linarith [hτ.1])

/-- Lower bound `min τ (1 - τ) * |x| ^ p ≤ asymmetricPowerLoss p τ x` for `0 < p` and any
`τ, x : ℝ`. -/
theorem min_mul_abs_pow_le_asymmetricPowerLoss {p : ℕ} (hp : 0 < p) (τ x : ℝ) :
    min τ (1 - τ) * |x| ^ p ≤ asymmetricPowerLoss p τ x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [asymmetricPowerLoss_of_nonneg hp τ hx, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hx p)
  · rw [asymmetricPowerLoss_of_nonpos hp τ hx.le, abs_of_neg hx]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg (neg_nonneg.mpr hx.le) p)

/-! ### Continuity, measurability, local Lipschitz bounds, and integrability -/

/-- `asymmetricPowerLoss p τ` is continuous on `ℝ` for every `p : ℕ` and `τ : ℝ`. -/
@[continuity, fun_prop]
theorem continuous_asymmetricPowerLoss (p : ℕ) (τ : ℝ) :
    Continuous (asymmetricPowerLoss p τ) := by
  unfold asymmetricPowerLoss
  have hpos : Continuous (fun x : ℝ ↦ x⁺) := by simp_rw [posPart_def]; fun_prop
  have hneg : Continuous (fun x : ℝ ↦ x⁻) := by simp_rw [negPart_def]; fun_prop
  exact (continuous_const.mul (hpos.pow p)).add (continuous_const.mul (hneg.pow p))

/-- `asymmetricPowerLoss p τ` is Borel measurable on `ℝ` for every `p : ℕ` and `τ : ℝ`. -/
@[fun_prop]
theorem measurable_asymmetricPowerLoss (p : ℕ) (τ : ℝ) :
    Measurable (asymmetricPowerLoss p τ) :=
  (continuous_asymmetricPowerLoss p τ).measurable

private lemma abs_posPart_sub_le (x₁ x₂ : ℝ) : |x₁⁺ - x₂⁺| ≤ |x₁ - x₂| := by
  rw [posPart_def, posPart_def]
  rcases le_or_gt x₁ 0 with h₁ | h₁ <;> rcases le_or_gt x₂ 0 with h₂ | h₂
  · simp [max_eq_right h₁, max_eq_right h₂]
  · rw [max_eq_right h₁, max_eq_left h₂.le, zero_sub, abs_neg, abs_of_nonneg h₂.le,
      abs_of_neg (by linarith)]
    linarith
  · rw [max_eq_left h₁.le, max_eq_right h₂, sub_zero, abs_of_nonneg h₁.le,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_left h₁.le, max_eq_left h₂.le]

private lemma abs_pow_sub_pow_le (p : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u ^ p - v ^ p| ≤ (p : ℝ) * (max u v) ^ (p - 1) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (u ^ p), abs_sub_comm u v, max_comm]
    exact this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p) (fun t ↦ p * t ^ (p - 1))
    hlt (continuous_pow p).continuousOn (fun t _ ↦ hasDerivAt_pow p t)
  have heq : v ^ p - u ^ p = (p : ℝ) * c ^ (p - 1) * (v - u) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hderiv; linarith
  have hc0 : 0 ≤ c := hu.trans hc.1.le
  have hcm : c ≤ max u v := hc.2.le.trans (le_max_right u v)
  rw [abs_sub_comm (u ^ p), abs_sub_comm u v,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu huv p)),
    abs_of_nonneg (sub_nonneg.mpr hlt.le), heq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hcm (p - 1)) (Nat.cast_nonneg p))
    (sub_nonneg.mpr hlt.le)

private lemma abs_posPart_pow_sub_le (p : ℕ) (x₁ x₂ : ℝ) :
    |x₁⁺ ^ p - x₂⁺ ^ p| ≤ (p : ℝ) * (max |x₁| |x₂|) ^ (p - 1) * |x₁ - x₂| := by
  have hpos_le : ∀ x : ℝ, x⁺ ≤ |x| := fun x ↦ sup_le (le_abs_self x) (abs_nonneg x)
  have hmax : max x₁⁺ x₂⁺ ≤ max |x₁| |x₂| :=
    max_le ((hpos_le x₁).trans (le_max_left _ _)) ((hpos_le x₂).trans (le_max_right _ _))
  refine (abs_pow_sub_pow_le p (posPart_nonneg x₁) (posPart_nonneg x₂)).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_left (posPart_nonneg _)) hmax (p - 1))
      (Nat.cast_nonneg p)) (abs_posPart_sub_le x₁ x₂) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg p) (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _))

/-- Local Lipschitz bound for `asymmetricPowerLoss p τ` with `τ ∈ [0, 1]` on `ℝ`. -/
theorem abs_asymmetricPowerLoss_sub_le (p : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x₁ x₂ : ℝ) :
    |asymmetricPowerLoss p τ x₁ - asymmetricPowerLoss p τ x₂| ≤
      (p : ℝ) * (max |x₁| |x₂|) ^ (p - 1) * |x₁ - x₂| := by
  have hpos_bd := abs_posPart_pow_sub_le p x₁ x₂
  have hneg_bd : |x₁⁻ ^ p - x₂⁻ ^ p| ≤ (p : ℝ) * (max |x₁| |x₂|) ^ (p - 1) * |x₁ - x₂| := by
    simpa only [← posPart_neg, abs_neg, neg_sub_neg, abs_sub_comm x₂ x₁] using
      abs_posPart_pow_sub_le p (-x₁) (-x₂)
  have hdiff : asymmetricPowerLoss p τ x₁ - asymmetricPowerLoss p τ x₂ =
      τ * (x₁⁺ ^ p - x₂⁺ ^ p) + (1 - τ) * (x₁⁻ ^ p - x₂⁻ ^ p) := by
    simp only [asymmetricPowerLoss_def]; ring
  rw [hdiff]
  calc
    |τ * (x₁⁺ ^ p - x₂⁺ ^ p) + (1 - τ) * (x₁⁻ ^ p - x₂⁻ ^ p)|
        ≤ τ * |x₁⁺ ^ p - x₂⁺ ^ p| + (1 - τ) * |x₁⁻ ^ p - x₂⁻ ^ p| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
    _ ≤ τ * ((p : ℝ) * (max |x₁| |x₂|) ^ (p - 1) * |x₁ - x₂|) +
          (1 - τ) * ((p : ℝ) * (max |x₁| |x₂|) ^ (p - 1) * |x₁ - x₂|) :=
      add_le_add (mul_le_mul_of_nonneg_left hpos_bd hτ.1)
        (mul_le_mul_of_nonneg_left hneg_bd (sub_nonneg.mpr hτ.2))
    _ = (p : ℝ) * (max |x₁| |x₂|) ^ (p - 1) * |x₁ - x₂| := by ring

/-- Local Lipschitz bound for the shifted loss `m ↦ asymmetricPowerLoss p τ (y - m)` when
`τ ∈ [0, 1]`. -/
theorem abs_asymmetricPowerLoss_sub_sub_le (p : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y m₁ m₂ : ℝ) :
    |asymmetricPowerLoss p τ (y - m₁) - asymmetricPowerLoss p τ (y - m₂)| ≤
      (p : ℝ) * (|y| + max |m₁| |m₂|) ^ (p - 1) * |m₁ - m₂| := by
  have hm : max |y - m₁| |y - m₂| ≤ |y| + max |m₁| |m₂| :=
    max_le ((abs_sub y m₁).trans (add_le_add_right (le_max_left _ _) _))
      ((abs_sub y m₂).trans (add_le_add_right (le_max_right _ _) _))
  have hsub : |(y - m₁) - (y - m₂)| = |m₁ - m₂| := by
    rw [show (y - m₁) - (y - m₂) = -(m₁ - m₂) by ring, abs_neg]
  have hpow : (max |y - m₁| |y - m₂|) ^ (p - 1) ≤ (|y| + max |m₁| |m₂|) ^ (p - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm (p - 1)
  calc
    |asymmetricPowerLoss p τ (y - m₁) - asymmetricPowerLoss p τ (y - m₂)|
        ≤ (p : ℝ) * (max |y - m₁| |y - m₂|) ^ (p - 1) * |(y - m₁) - (y - m₂)| :=
      abs_asymmetricPowerLoss_sub_le p hτ (y - m₁) (y - m₂)
    _ ≤ (p : ℝ) * (|y| + max |m₁| |m₂|) ^ (p - 1) * |m₁ - m₂| := by
      rw [hsub]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg p)) (abs_nonneg _)

private lemma abs_add_pow_le (p : ℕ) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  have h2 : max |a| |b| ^ p ≤ |a| ^ p + |b| ^ p := by
    rcases le_total |a| |b| with hab | hab
    · rw [max_eq_right hab]; linarith [pow_nonneg (abs_nonneg a) p]
    · rw [max_eq_left hab]; linarith [pow_nonneg (abs_nonneg b) p]
  calc
    |a + b| ^ p ≤ (2 * max |a| |b|) ^ p := pow_le_pow_left₀ (abs_nonneg _) h1 p
    _ = (2 : ℝ) ^ p * max |a| |b| ^ p := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by gcongr

private lemma integrable_abs_sub_pow_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (p : ℕ) (m : ℝ) :
    Integrable (fun ω ↦ |Y ω - m| ^ p) P ↔ Integrable (fun ω ↦ |Y ω| ^ p) P := by
  constructor
  · intro hint
    refine ((hint.add (integrable_const (|m| ^ p))).const_mul ((2 : ℝ) ^ p)).mono'
      (hY.norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    simpa only [Pi.add_apply, sub_add_cancel] using abs_add_pow_le p (Y ω - m) m
  · intro hint
    refine ((hint.add (integrable_const (|-m| ^ p))).const_mul ((2 : ℝ) ^ p)).mono'
      ((hY.sub_const m).norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
    simpa only [Pi.add_apply, sub_eq_add_neg] using abs_add_pow_le p (Y ω) (-m)

/-- On a finite measure space, for `0 < p`, `τ ∈ (0, 1)`, and an a.e.-measurable `Y`,
`ω ↦ asymmetricPowerLoss p τ (Y ω - m)` is integrable iff `|Y| ^ p` is integrable. -/
theorem integrable_asymmetricPowerLoss_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {p : ℕ} (hp : 0 < p)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (m : ℝ) :
    Integrable (fun ω ↦ asymmetricPowerLoss p τ (Y ω - m)) P ↔
      Integrable (fun ω ↦ |Y ω| ^ p) P := by
  have hτIcc : τ ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
  have hmeas : AEStronglyMeasurable (fun ω ↦ asymmetricPowerLoss p τ (Y ω - m)) P :=
    ((measurable_asymmetricPowerLoss p τ).comp_aemeasurable
      (hY.sub_const m)).aestronglyMeasurable
  rw [← integrable_abs_sub_pow_iff hY p m]
  constructor
  · intro hint
    have hc : 0 < min τ (1 - τ) := lt_min hτ.1 (sub_pos.mpr hτ.2)
    refine (hint.const_mul (min τ (1 - τ))⁻¹).mono'
      ((hY.sub_const m).norm.pow_const p).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p), le_inv_mul_iff₀ hc]
    exact min_mul_abs_pow_le_asymmetricPowerLoss hp τ (Y ω - m)
  · intro hint
    refine hint.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (asymmetricPowerLoss_nonneg hτIcc _)]
    exact asymmetricPowerLoss_le_abs_pow hp hτIcc (Y ω - m)

/-! ### Differentiability and convexity -/

private lemma hasDerivAt_posPart_pow {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t⁺ ^ p) ((p : ℝ) * x⁺ ^ (p - 1)) x := by
  have hp0 : p ≠ 0 := by omega
  have hp1 : p - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ t⁺ ^ p) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [posPart_eq_zero.mpr ht.le, zero_pow hp0]
    rw [posPart_eq_zero.mpr hx.le, zero_pow hp1, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [posPart_zero, zero_pow hp1, mul_zero, hasDerivAt_iff_tendsto_slope,
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun t ht htdist ↦ ?_⟩
    have htabs : |t| < min 1 ε := by simpa [Real.dist_eq] using htdist
    have hpos_le : t⁺ ≤ |t| := sup_le (le_abs_self t) (abs_nonneg t)
    have hpow_eq : |t| ^ p / |t| = |t| ^ (p - 1) := by
      nth_rw 1 [show p = (p - 1) + 1 by omega]
      rw [pow_succ, mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht)]
    have hslope : ‖slope (fun t : ℝ ↦ t⁺ ^ p) 0 t - 0‖ ≤ |t| := by
      rw [slope_def_field, sub_zero, posPart_zero, zero_pow hp0, sub_zero, sub_zero,
        Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (posPart_nonneg t) p)]
      calc
        t⁺ ^ p / |t| ≤ |t| ^ p / |t| :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (posPart_nonneg t) hpos_le p) (abs_nonneg t)
        _ = |t| ^ (p - 1) := hpow_eq
        _ ≤ |t| ^ 1 := pow_le_pow_of_le_one (abs_nonneg t)
            (htabs.trans_le (min_le_left _ _)).le (by omega)
        _ = |t| := pow_one _
    simpa [Real.dist_eq] using hslope.trans_lt (htabs.trans_le (min_le_right _ _))
  · have hev : (fun t : ℝ ↦ t⁺ ^ p) =ᶠ[𝓝 x] fun t ↦ t ^ p := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [posPart_eq_self.mpr ht.le]
    rw [posPart_eq_self.mpr hx.le]
    exact (hasDerivAt_pow p x).congr_of_eventuallyEq hev

private lemma hasDerivAt_negPart_pow {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t⁻ ^ p) (-(p : ℝ) * x⁻ ^ (p - 1)) x := by
  have hcomp : (fun t : ℝ ↦ t⁻ ^ p) = (fun t : ℝ ↦ t⁺ ^ p) ∘ Neg.neg := by
    ext t; rw [Function.comp_apply, posPart_neg]
  rw [hcomp]
  simpa [posPart_neg] using (hasDerivAt_posPart_pow hp (-x)).comp x (hasDerivAt_neg x)

/-- For `2 ≤ p` and any `τ : ℝ`, `asymmetricPowerLoss p τ` is everywhere differentiable on `ℝ`
with derivative `x ↦ p * (τ * x⁺ ^ (p - 1) - (1 - τ) * x⁻ ^ (p - 1))`. -/
theorem hasDerivAt_asymmetricPowerLoss {p : ℕ} (hp : 2 ≤ p) (τ x : ℝ) :
    HasDerivAt (asymmetricPowerLoss p τ)
      ((p : ℝ) * (τ * x⁺ ^ (p - 1) - (1 - τ) * x⁻ ^ (p - 1))) x := by
  have h := ((hasDerivAt_posPart_pow hp x).const_mul τ).add
    ((hasDerivAt_negPart_pow hp x).const_mul (1 - τ))
  convert h using 1
  · ext t; simp [asymmetricPowerLoss_def]
  · ring

/-- For `2 ≤ p` and any `τ, y : ℝ`, the shifted loss `u ↦ asymmetricPowerLoss p τ (y - u)` has
derivative `-p * (τ * (y - m)⁺ ^ (p - 1) - (1 - τ) * (y - m)⁻ ^ (p - 1))` at `m`. -/
theorem hasDerivAt_asymmetricPowerLoss_sub {p : ℕ} (hp : 2 ≤ p) (τ y m : ℝ) :
    HasDerivAt (fun u ↦ asymmetricPowerLoss p τ (y - u))
      (-(p : ℝ) * (τ * (y - m)⁺ ^ (p - 1) - (1 - τ) * (y - m)⁻ ^ (p - 1))) m := by
  have hcomp : (fun u ↦ asymmetricPowerLoss p τ (y - u)) =
      (asymmetricPowerLoss p τ) ∘ (fun u ↦ y - u) := rfl
  rw [hcomp]
  have hsub : HasDerivAt (fun u : ℝ ↦ y - u) (-1) m := by
    simpa using (hasDerivAt_id m).const_sub y
  convert (hasDerivAt_asymmetricPowerLoss hp τ (y - m)).comp m hsub using 1
  ring

/-- For `1 ≤ k` and `τ ∈ (0, 1)`, the pointwise first-order score function
`x ↦ τ * x⁺ ^ k - (1 - τ) * x⁻ ^ k` is strictly increasing on `ℝ`. -/
theorem strictMono_focPointwise {k : ℕ} (hk : 1 ≤ k) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono fun x : ℝ ↦ τ * x⁺ ^ k - (1 - τ) * x⁻ ^ k := by
  intro x₁ x₂ hx
  dsimp only
  have hk0 : k ≠ 0 := by omega
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rcases le_or_gt x₁ 0 with h₁ | h₁ <;> rcases le_or_gt x₂ 0 with h₂ | h₂
  · rw [posPart_eq_zero.mpr h₁, posPart_eq_zero.mpr h₂, zero_pow hk0, mul_zero, zero_sub, zero_sub,
      negPart_eq_neg.mpr h₁, negPart_eq_neg.mpr h₂]
    simpa only [neg_mul, neg_lt_neg_iff] using
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by linarith) hk0) h1τ
  · rw [posPart_eq_zero.mpr h₁, zero_pow hk0, mul_zero, zero_sub,
      negPart_eq_neg.mpr h₁, posPart_eq_self.mpr h₂.le, negPart_eq_zero.mpr h₂.le,
      zero_pow hk0, mul_zero, sub_zero]
    have hle : -(1 - τ) * (-x₁) ^ k ≤ 0 := by
      have hnonneg : 0 ≤ (1 - τ) * (-x₁) ^ k := mul_nonneg h1τ.le (pow_nonneg (by linarith) k)
      linarith
    have hpos : 0 < τ * x₂ ^ k := mul_pos hτ.1 (pow_pos h₂ k)
    linarith
  · exact False.elim (by linarith)
  · rw [posPart_eq_self.mpr h₁.le, posPart_eq_self.mpr h₂.le,
      negPart_eq_zero.mpr h₁.le, negPart_eq_zero.mpr h₂.le, zero_pow hk0, mul_zero,
      sub_zero, sub_zero]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx h₁.le hk0) hτ.1

/-- For `2 ≤ p` and `τ ∈ (0, 1)`, `asymmetricPowerLoss p τ` is strictly convex on `ℝ`. -/
theorem strictConvexOn_asymmetricPowerLoss {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConvexOn ℝ Set.univ (asymmetricPowerLoss p τ) := by
  have hk : 1 ≤ p - 1 := by omega
  have hfn : deriv (asymmetricPowerLoss p τ) =
      fun x : ℝ ↦ (p : ℝ) * (τ * x⁺ ^ (p - 1) - (1 - τ) * x⁻ ^ (p - 1)) :=
    funext fun x ↦ (hasDerivAt_asymmetricPowerLoss hp τ x).deriv
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_asymmetricPowerLoss p τ) ?_
  rw [hfn]
  exact (strictMono_focPointwise hk hτ).const_mul (by positivity)

/-- For `2 ≤ p`, `τ ∈ (0, 1)`, and `y : ℝ`, `m ↦ asymmetricPowerLoss p τ (y - m)` is strictly
convex on `ℝ`. -/
theorem strictConvexOn_asymmetricPowerLoss_sub {p : ℕ} (hp : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    StrictConvexOn ℝ Set.univ (fun m ↦ asymmetricPowerLoss p τ (y - m)) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ hm a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_asymmetricPowerLoss hp hτ).2 (Set.mem_univ (y - m₁))
    (Set.mem_univ (y - m₂)) (fun h ↦ hm (by linarith)) ha hb hab
  have heq : a • (y - m₁) + b • (y - m₂) = y - (a • m₁ + b • m₂) := by
    simp only [smul_eq_mul]; linear_combination y * hab
  simpa only [heq] using hsc

/-- For `1 ≤ p` and `τ ∈ [0, 1]`, `asymmetricPowerLoss p τ` is convex on `ℝ`. -/
theorem convexOn_asymmetricPowerLoss {p : ℕ} (hp : 1 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ Set.univ (asymmetricPowerLoss p τ) := by
  have hpos_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x⁺) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [posPart_def, smul_eq_mul, max_le_iff]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb),
      add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
  have hneg_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x⁻) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [negPart_def, smul_eq_mul, max_le_iff]
    refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
    calc
      -(a * x + b * y) = a * (-x) + b * (-y) := by ring
      _ ≤ a * max (-x) 0 + b * max (-y) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ p) := by
    simpa [Real.rpow_natCast] using convexOn_rpow (p := (p : ℝ)) (Nat.one_le_cast.mpr hp)
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x⁺ ^ p) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      (pow_le_pow_left₀ (posPart_nonneg _)
        (hpos_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab) p).trans
        (hpow.2 (posPart_nonneg x) (posPart_nonneg y) ha hb hab)⟩
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x⁻ ^ p) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      (pow_le_pow_left₀ (negPart_nonneg _)
        (hneg_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab) p).trans
        (hpow.2 (negPart_nonneg x) (negPart_nonneg y) ha hb hab)⟩
  exact (h1.smul hτ.1).add (h2.smul (sub_nonneg.mpr hτ.2))

/-- For `1 ≤ p`, `τ ∈ [0, 1]`, and `y : ℝ`, `m ↦ asymmetricPowerLoss p τ (y - m)` is convex
on `ℝ`. -/
theorem convexOn_asymmetricPowerLoss_sub {p : ℕ} (hp : 1 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun m ↦ asymmetricPowerLoss p τ (y - m)) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_asymmetricPowerLoss hp hτ).2 (Set.mem_univ (y - m₁))
    (Set.mem_univ (y - m₂)) ha hb hab
  have heq : a • (y - m₁) + b • (y - m₂) = y - (a • m₁ + b • m₂) := by
    simp only [smul_eq_mul]; linear_combination y * hab
  simpa only [heq] using hconv

end Papers.arxiv_2209_12855
