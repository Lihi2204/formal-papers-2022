module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guanghua Shi, "Norm Inequalities Related to
Heinz and Logarithmic Means", arXiv:2206.05632 (v1), https://arxiv.org/abs/2206.05632. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Positive-Definite Hyperbolic Kernels and Euler Product Representations

This module formalizes the positive-definite hyperbolic kernels and Euler product identities from
Section 2 (Lemma 2.1, display equations (2.1)--(2.2), and the hyperbolic tangent ratio kernel used
in Theorem 2.4) of Guanghua Shi, *"Norm Inequalities Related to Heinz and Logarithmic Means"*
(`arXiv:2206.05632v1`), reusing `Real.sinhc` from
`PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2206_05632`:

* `Papers.arxiv_2206_05632.sinhRatio`, `Papers.arxiv_2206_05632.sinhRatio_def`,
  `Papers.arxiv_2206_05632.sinhRatio_zero`, `Papers.arxiv_2206_05632.sinhRatio_of_ne_zero`,
  `Papers.arxiv_2206_05632.sinhRatio_neg`, `Papers.arxiv_2206_05632.continuous_sinhRatio`,
  `Papers.arxiv_2206_05632.sinhRatio_eq_div_mul_sinhc_div`: regularized hyperbolic sine ratio
  $\sinh(\alpha x) / \sinh(\beta x)$ ($\alpha / \beta$ at $x = 0$).
* `Papers.arxiv_2206_05632.coshSinhRatio`, `Papers.arxiv_2206_05632.coshSinhRatio_def`,
  `Papers.arxiv_2206_05632.coshSinhRatio_zero`, `Papers.arxiv_2206_05632.coshSinhRatio_neg`,
  `Papers.arxiv_2206_05632.coshSinhRatio_of_ne_zero`,
  `Papers.arxiv_2206_05632.coshSinhRatio_pos`,
  `Papers.arxiv_2206_05632.continuous_coshSinhRatio`,
  `Papers.arxiv_2206_05632.coshSinhRatio_eq_mul`: regularized ratio
  $\beta x \cosh(\alpha x) / \sinh(\beta x) = \cosh(\alpha x) / \mathrm{sinhc}(\beta x)$.
* `Papers.arxiv_2206_05632.tanhc`, `Papers.arxiv_2206_05632.tanhc_def`,
  `Papers.arxiv_2206_05632.tanhc_zero`, `Papers.arxiv_2206_05632.tanhc_of_ne_zero`,
  `Papers.arxiv_2206_05632.tanhc_neg`, `Papers.arxiv_2206_05632.tanhc_pos`,
  `Papers.arxiv_2206_05632.continuous_tanhc`: hyperbolic cardinal tangent
  $\mathrm{tanhc}(x) = \tanh(x) / x$ ($\mathrm{tanhc}(0) = 1$).
* `Papers.arxiv_2206_05632.tendsto_euler_sinhc_prod`,
  `Papers.arxiv_2206_05632.tendsto_euler_cosh_prod`,
  `Papers.arxiv_2206_05632.tendsto_sinhRatio_prod`,
  `Papers.arxiv_2206_05632.tendsto_cosh_div_cosh_prod`,
  `Papers.arxiv_2206_05632.tendsto_euler_tanhc_prod`: Euler infinite products (2.1)--(2.2).
* `Papers.arxiv_2206_05632.isPositiveDefiniteSub_inv_one_add_mul_sq`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_inv_sinhc`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_cosh_div_cosh`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_cosh_div_cosh_of_lt`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_sinhRatio_of_le`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_sinhRatio`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_coshSinhRatio_of_le`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_coshSinhRatio`,
  `Papers.arxiv_2206_05632.isPositiveDefiniteSub_tanhc`,
  `Papers.arxiv_2206_05632.not_isPositiveDefiniteSub_cosh_div_cosh_of_gt`,
  `Papers.arxiv_2206_05632.not_isPositiveDefiniteSub_coshSinhRatio_one_one`: positive definiteness
  of rational/hyperbolic kernels and parameter-range sharpness witnesses.

## Source correspondence

* `main.tex` (`arXiv:2206.05632v1`):
  - Equations (2.1): `Papers.arxiv_2206_05632.tendsto_euler_sinhc_prod`,
    `Papers.arxiv_2206_05632.tendsto_euler_cosh_prod`.
  - Equations (2.2): `Papers.arxiv_2206_05632.tendsto_sinhRatio_prod`,
    `Papers.arxiv_2206_05632.tendsto_cosh_div_cosh_prod`.
  - Bhatia [Bh07, 5.2.7, 5.2.9, 5.2.11]:
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_inv_one_add_mul_sq`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_inv_sinhc`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_tanhc`.
  - Lemma 2.1(i)--(iii): `Papers.arxiv_2206_05632.isPositiveDefiniteSub_cosh_div_cosh_of_lt`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_cosh_div_cosh`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_sinhRatio`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_sinhRatio_of_le`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_coshSinhRatio`,
    `Papers.arxiv_2206_05632.isPositiveDefiniteSub_coshSinhRatio_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05632

open ComplexConjugate Filter MeasureTheory Set
open scoped ComplexOrder Topology

private lemma sinhc_ne_zero (x : ℝ) : Real.sinhc x ≠ 0 := (Real.sinhc_pos x).ne'

private lemma sinhc_two_mul (x : ℝ) : Real.sinhc (2 * x) = Real.sinhc x * Real.cosh x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinhc_of_ne_zero (mul_ne_zero two_ne_zero hx), Real.sinhc_of_ne_zero hx,
      Real.sinh_two_mul]
    ring

/-! ### Regularized hyperbolic ratio functions -/

/-- The regularized ratio of hyperbolic sines, defined by `Real.sinh (α * x) / Real.sinh (β * x)`
for `x ≠ 0` and `α / β` at `x = 0`. -/
noncomputable def sinhRatio (α β x : ℝ) : ℝ :=
  if x = 0 then α / β else Real.sinh (α * x) / Real.sinh (β * x)

/-- Definitional unfolding of `sinhRatio`. -/
theorem sinhRatio_def (α β x : ℝ) :
    sinhRatio α β x = if x = 0 then α / β else Real.sinh (α * x) / Real.sinh (β * x) := by rfl

/-- Evaluation of `sinhRatio` at `0`. -/
@[simp, grind =]
theorem sinhRatio_zero (α β : ℝ) : sinhRatio α β 0 = α / β := by simp [sinhRatio]

/-- Formula for `sinhRatio` away from `0`. -/
theorem sinhRatio_of_ne_zero {α β x : ℝ} (hx : x ≠ 0) :
    sinhRatio α β x = Real.sinh (α * x) / Real.sinh (β * x) := by simp [sinhRatio, hx]

/-- Evenness of `sinhRatio α β` in `x`. -/
@[simp, grind =]
theorem sinhRatio_neg (α β x : ℝ) : sinhRatio α β (-x) = sinhRatio α β x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinhRatio_of_ne_zero (neg_ne_zero.mpr hx), sinhRatio_of_ne_zero hx, mul_neg, mul_neg,
      Real.sinh_neg, Real.sinh_neg, neg_div_neg_eq]

/-- Factorization of `sinhRatio α β` in terms of `Real.sinhc` when `β ≠ 0`. -/
theorem sinhRatio_eq_div_mul_sinhc_div {α β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    sinhRatio α β x = (α / β) * (Real.sinhc (α * x) / Real.sinhc (β * x)) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinhRatio_of_ne_zero hx]
    by_cases hα : α = 0
    · simp [hα]
    · have hαx : α * x ≠ 0 := mul_ne_zero hα hx
      have hβx : β * x ≠ 0 := mul_ne_zero hβ hx
      rw [Real.sinhc_of_ne_zero hαx, Real.sinhc_of_ne_zero hβx]
      field_simp

/-- Global continuity of `sinhRatio α β` when `β ≠ 0`. -/
@[continuity, fun_prop]
theorem continuous_sinhRatio {α β : ℝ} (hβ : β ≠ 0) : Continuous (sinhRatio α β) := by
  have heq : sinhRatio α β = fun x ↦ (α / β) * (Real.sinhc (α * x) / Real.sinhc (β * x)) :=
    funext (sinhRatio_eq_div_mul_sinhc_div hβ)
  rw [heq]
  exact continuous_const.mul
    ((Real.continuous_sinhc.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_sinhc.comp (continuous_const.mul continuous_id)) fun x ↦ sinhc_ne_zero _)

/-- The regularized ratio `Real.cosh (α * x) / Real.sinhc (β * x)`, equal to
`β * x * Real.cosh (α * x) / Real.sinh (β * x)` away from `0` when `β ≠ 0` and `1` at `0`. -/
noncomputable def coshSinhRatio (α β x : ℝ) : ℝ :=
  Real.cosh (α * x) / Real.sinhc (β * x)

/-- Definitional unfolding of `coshSinhRatio`. -/
theorem coshSinhRatio_def (α β x : ℝ) :
    coshSinhRatio α β x = Real.cosh (α * x) / Real.sinhc (β * x) := by rfl

/-- Evaluation of `coshSinhRatio` at `0`. -/
@[simp, grind =]
theorem coshSinhRatio_zero (α β : ℝ) : coshSinhRatio α β 0 = 1 := by simp [coshSinhRatio]

/-- Formula for `coshSinhRatio` away from `0` when `β ≠ 0`. -/
theorem coshSinhRatio_of_ne_zero {α β x : ℝ} (hβ : β ≠ 0) (hx : x ≠ 0) :
    coshSinhRatio α β x = β * x * Real.cosh (α * x) / Real.sinh (β * x) := by
  rw [coshSinhRatio_def, Real.sinhc_of_ne_zero (mul_ne_zero hβ hx)]
  field_simp

/-- Evenness of `coshSinhRatio α β` in `x`. -/
@[simp, grind =]
theorem coshSinhRatio_neg (α β x : ℝ) : coshSinhRatio α β (-x) = coshSinhRatio α β x := by
  simp [coshSinhRatio_def]

/-- Strict positivity of `coshSinhRatio α β x` for all parameters and arguments. -/
theorem coshSinhRatio_pos (α β x : ℝ) : 0 < coshSinhRatio α β x :=
  div_pos (Real.cosh_pos _) (Real.sinhc_pos _)

/-- Global continuity of `coshSinhRatio α β`. -/
@[continuity, fun_prop]
theorem continuous_coshSinhRatio (α β : ℝ) : Continuous (coshSinhRatio α β) :=
  (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div
    (Real.continuous_sinhc.comp (continuous_const.mul continuous_id)) fun _ ↦ sinhc_ne_zero _

/-- Half-angle factorization of `coshSinhRatio α β x`. -/
theorem coshSinhRatio_eq_mul (α β x : ℝ) :
    coshSinhRatio α β x =
      (Real.sinhc ((β / 2) * x))⁻¹ * (Real.cosh (α * x) / Real.cosh ((β / 2) * x)) := by
  have h2 : 2 * ((β / 2) * x) = β * x := by ring
  rw [coshSinhRatio_def, ← h2, sinhc_two_mul]
  field_simp

/-- The hyperbolic cardinal tangent function, defined by `Real.sinhc x / Real.cosh x`, equal to
`Real.tanh x / x` for `x ≠ 0` and `1` at `0`. -/
noncomputable def tanhc (x : ℝ) : ℝ :=
  Real.sinhc x / Real.cosh x

/-- Definitional unfolding of `tanhc`. -/
theorem tanhc_def (x : ℝ) : tanhc x = Real.sinhc x / Real.cosh x := by rfl

/-- Evaluation of `tanhc` at `0`. -/
@[simp, grind =]
theorem tanhc_zero : tanhc 0 = 1 := by simp [tanhc]

/-- Formula for `tanhc` away from `0`. -/
theorem tanhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : tanhc x = Real.tanh x / x := by
  rw [tanhc_def, Real.sinhc_of_ne_zero hx, Real.tanh_eq_sinh_div_cosh, div_right_comm]

/-- Evenness of `tanhc`. -/
@[simp, grind =]
theorem tanhc_neg (x : ℝ) : tanhc (-x) = tanhc x := by simp [tanhc_def]

/-- Strict positivity of `tanhc x` for all `x : ℝ`. -/
theorem tanhc_pos (x : ℝ) : 0 < tanhc x :=
  div_pos (Real.sinhc_pos x) (Real.cosh_pos x)

/-- Global continuity of `tanhc`. -/
@[continuity, fun_prop]
theorem continuous_tanhc : Continuous tanhc :=
  Real.continuous_sinhc.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

/-! ### Euler infinite product formulas (Equations (2.1)--(2.2)) -/

/-- Euler infinite product representation for `Real.sinhc x`:
`∏_{k=0}^{n-1} (1 + x^2 / ((k + 1)^2 * π^2)) → Real.sinhc x`. -/
theorem tendsto_euler_sinhc_prod (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)))
      atTop (𝓝 (Real.sinhc x)) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hlim := Complex.tendsto_euler_sin_prod (Complex.I * (x : ℂ) / (Real.pi : ℂ))
    have hmul_ne : (Real.pi : ℂ) * (Complex.I * (x : ℂ) / (Real.pi : ℂ)) ≠ 0 := by
      rw [mul_div_cancel₀ _ hpi]
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
    have hdiv := hlim.const_mul (((Real.pi : ℂ) * (Complex.I * (x : ℂ) / (Real.pi : ℂ)))⁻¹)
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hdiv
    refine hre.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
    · dsimp only [Function.comp_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hmul_ne, one_mul]
      have hterm :
          ∏ j ∈ Finset.range n,
            ((1 : ℂ) - (Complex.I * (x : ℂ) / (Real.pi : ℂ)) ^ 2 / ((j : ℂ) + 1) ^ 2) =
            ((∏ k ∈ Finset.range n,
              (1 + x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hk_ne : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
        rw [div_pow, mul_pow, hI2]
        field_simp [hpi, hk_ne]
        ring
      rw [hterm, Complex.ofReal_re]
    · have hsin :
          Complex.sin ((Real.pi : ℂ) * (Complex.I * (x : ℂ) / (Real.pi : ℂ))) =
            ((Real.sinh x : ℝ) : ℂ) * Complex.I := by
        rw [mul_div_cancel₀ _ hpi, mul_comm Complex.I (x : ℂ), Complex.sin_mul_I,
          ← Complex.ofReal_sinh]
      have hcoef :
          ((Real.pi : ℂ) * (Complex.I * (x : ℂ) / (Real.pi : ℂ)))⁻¹ = (-Complex.I) / (x : ℂ) := by
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
        rw [mul_div_cancel₀ _ hpi]
        field_simp [Complex.I_ne_zero, hxC]
        rw [Complex.I_sq]
        ring
      rw [hsin, hcoef]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      have hval : (-Complex.I / (x : ℂ)) * (((Real.sinh x : ℝ) : ℂ) * Complex.I) =
          ((Real.sinh x / x : ℝ) : ℂ) := by
        calc
          (-Complex.I / (x : ℂ)) * (((Real.sinh x : ℝ) : ℂ) * Complex.I)
            = (-((Complex.I * Complex.I))) * ((Real.sinh x : ℂ) / (x : ℂ)) := by ring
          _ = ((Real.sinh x / x : ℝ) : ℂ) := by
            rw [Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_div]
      rw [hval, Complex.ofReal_re, Real.sinhc_of_ne_zero hx]

private lemma prod_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range (2 * n), f k =
      (∏ j ∈ Finset.range n, f (2 * j)) * (∏ j ∈ Finset.range n, f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

/-- Euler infinite product representation for `Real.cosh x`:
`∏_{k=0}^{n-1} (1 + 4 * x^2 / ((2 * k + 1)^2 * π^2)) → Real.cosh x`. -/
theorem tendsto_euler_cosh_prod (x : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∏ k ∈ Finset.range n, (1 + 4 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)))
      atTop (𝓝 (Real.cosh x)) := by
  have h2x :
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range (2 * n),
        (1 + (2 * x) ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) atTop (𝓝 (Real.sinhc (2 * x))) :=
    (tendsto_euler_sinhc_prod (2 * x)).comp (tendsto_id.const_mul_atTop' zero_lt_two)
  have hx := tendsto_euler_sinhc_prod x
  have hdiv := h2x.div hx (sinhc_ne_zero x)
  have hquot : Real.sinhc (2 * x) / Real.sinhc x = Real.cosh x := by
    rw [sinhc_two_mul, mul_div_cancel_left₀ _ (sinhc_ne_zero x)]
  rw [hquot] at hdiv
  refine hdiv.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [prod_range_two_mul]
  have heven :
      (∏ j ∈ Finset.range n, (1 + (2 * x) ^ 2 / ((((2 * j : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2))) =
        ∏ k ∈ Finset.range n, (1 + 4 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hodd :
      (∏ j ∈ Finset.range n,
          (1 + (2 * x) ^ 2 / ((((2 * j + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2))) =
        ∏ k ∈ Finset.range n, (1 + x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast
    have h4 : (2 * (k : ℝ) + 1 + 1) ^ 2 * Real.pi ^ 2 =
        4 * (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by ring
    field_simp
    ring
  have hden_ne :
      (∏ k ∈ Finset.range n, (1 + x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    positivity
  rw [heven, hodd, mul_div_cancel_right₀ _ hden_ne]

/-- Euler infinite product ratio representation for `sinhRatio α β x` when `β ≠ 0`. -/
theorem tendsto_sinhRatio_prod (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (α / β) * ∏ k ∈ Finset.range n,
      ((1 + α ^ 2 * x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) /
        (1 + β ^ 2 * x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2))))
      atTop (𝓝 (sinhRatio α β x)) := by
  have hnum := tendsto_euler_sinhc_prod (α * x)
  have hden := tendsto_euler_sinhc_prod (β * x)
  have hlim := (hnum.div hden (sinhc_ne_zero (β * x))).const_mul (α / β)
  rw [← sinhRatio_eq_div_mul_sinhc_div hβ x] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [Finset.prod_div_distrib]
  have h1 : (∏ k ∈ Finset.range n, (1 + (α * x) ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) =
      ∏ k ∈ Finset.range n, (1 + α ^ 2 * x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
    Finset.prod_congr rfl fun k _ ↦ by ring
  have h2 : (∏ k ∈ Finset.range n, (1 + (β * x) ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) =
      ∏ k ∈ Finset.range n, (1 + β ^ 2 * x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
    Finset.prod_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

/-- Euler infinite product ratio representation for `Real.cosh (α * x) / Real.cosh (β * x)`. -/
theorem tendsto_cosh_div_cosh_prod (α β x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n,
      ((1 + 4 * α ^ 2 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) /
        (1 + 4 * β ^ 2 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2))))
      atTop (𝓝 (Real.cosh (α * x) / Real.cosh (β * x))) := by
  have hlim := (tendsto_euler_cosh_prod (α * x)).div
    (tendsto_euler_cosh_prod (β * x)) (Real.cosh_pos (β * x)).ne'
  refine hlim.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [Finset.prod_div_distrib]
  have h1 : (∏ k ∈ Finset.range n, (1 + 4 * (α * x) ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) =
      ∏ k ∈ Finset.range n, (1 + 4 * α ^ 2 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
    Finset.prod_congr rfl fun k _ ↦ by ring
  have h2 : (∏ k ∈ Finset.range n, (1 + 4 * (β * x) ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2))) =
      ∏ k ∈ Finset.range n, (1 + 4 * β ^ 2 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
    Finset.prod_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

/-- Euler infinite product representation for `tanhc x`. -/
theorem tendsto_euler_tanhc_prod (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n,
      ((1 + x ^ 2 / (((k : ℝ) + 1) ^ 2 * Real.pi ^ 2)) /
        (1 + 4 * x ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2))))
      atTop (𝓝 (tanhc x)) := by
  have hlim := (tendsto_euler_sinhc_prod x).div (tendsto_euler_cosh_prod x) (Real.cosh_pos x).ne'
  rw [← tanhc_def x] at hlim
  refine hlim.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [Finset.prod_div_distrib]

/-! ### Positive-definite rational and hyperbolic kernels -/

/-- The Cauchy-type rational kernel `x ↦ (1 + b ^ 2 * x ^ 2)⁻¹` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_inv_one_add_mul_sq (b : ℝ) :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (((1 + b ^ 2 * x ^ 2)⁻¹ : ℝ) : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  let cfun : Fin n → Fin n → ℝ := fun i j ↦ 1 + b ^ 2 * (v i - v j) ^ 2
  have hcfun_pos : ∀ i j, 0 < cfun i j := fun i j ↦ by dsimp only [cfun]; positivity
  have hrep : ∀ i j, (((cfun i j)⁻¹ : ℝ) : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ) := by
    intro i j
    have hint := integral_exp_mul_Ioi (a := -(cfun i j)) (neg_lt_zero.mpr (hcfun_pos i j)) 0
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at hint
    have hbase := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hcfun_pos i j)) 0
    rw [← hint]
    exact (Complex.ofRealCLM.integral_comp_comm hbase).symm
  have hint_ij : ∀ i j,
      IntegrableOn (fun t : ℝ ↦ c i * conj (c j) * ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) := by
    intro i j
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(cfun i j) * t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hcfun_pos i j)) 0
    exact (hbase.ofReal).const_mul (c i * conj (c j))
  have hsum_int :
      ∑ i, ∑ j, c i * conj (c j) * (((cfun i j)⁻¹ : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ i, ∑ j, c i * conj (c j) * ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ) := by
    have houter :
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ i, ∑ j, c i * conj (c j) * ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ) =
          ∑ i, ∫ t in Set.Ioi (0 : ℝ),
            ∑ j, c i * conj (c j) * ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ) := by
      refine integral_finsetSum Finset.univ fun i _ ↦ ?_
      exact integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
    rw [houter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hrep i j]
  change 0 ≤ ∑ i, ∑ j, c i * conj (c j) * (((cfun i j)⁻¹ : ℝ) : ℂ)
  rw [hsum_int]
  let Q : ℝ → ℂ := fun t ↦ ∑ i, ∑ j, c i * conj (c j) * ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ)
  have hQ_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Q t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hgauss :
        TauCeti.IsPositiveDefiniteSub
          (fun u : ℝ ↦ Complex.exp (-((t * b ^ 2 : ℝ) * ‖u‖ ^ 2 : ℝ))) :=
      TauCeti.isPositiveDefiniteSub_iff_posSemidef.mpr (TauCeti.posSemidef_cexp_neg_mul_sq_norm
        (V := ℝ) (mul_nonneg ht0.le (sq_nonneg b)))
    have hQeq :
        Q t = ((Real.exp (-t) : ℝ) : ℂ) *
          ∑ i, ∑ j, c i * conj (c j) * Complex.exp (-((t * b ^ 2 : ℝ) * ‖v i - v j‖ ^ 2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp :
          ((Real.exp (-(cfun i j) * t) : ℝ) : ℂ) =
            ((Real.exp (-t) : ℝ) : ℂ) * Complex.exp (-((t * b ^ 2 : ℝ) * ‖v i - v j‖ ^ 2 : ℝ)) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        simp only [cfun, Real.norm_eq_abs, sq_abs]
        ring
      rw [hexp]
      ring
    rw [hQeq]
    exact mul_nonneg (Complex.zero_le_real.mpr (Real.exp_pos (-t)).le)
      (TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hgauss n c v)
  have hQ_int : IntegrableOn Q (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hre_eq : (∫ t in Set.Ioi (0 : ℝ), Q t).re = ∫ t in Set.Ioi (0 : ℝ), (Q t).re :=
      (Complex.reCLM.integral_comp_comm hQ_int).symm
    rw [hre_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ (Complex.nonneg_iff.mp (hQ_nonneg t ht)).1
  · have him_eq : (∫ t in Set.Ioi (0 : ℝ), Q t).im = ∫ t in Set.Ioi (0 : ℝ), (Q t).im :=
      (Complex.imCLM.integral_comp_comm hQ_int).symm
    rw [him_eq]
    have him_zero : Set.EqOn (fun t ↦ (Q t).im) (fun _ ↦ (0 : ℝ)) (Set.Ioi (0 : ℝ)) := fun t ht ↦
      ((Complex.nonneg_iff.mp (hQ_nonneg t ht)).2).symm
    rw [setIntegral_congr_fun measurableSet_Ioi him_zero, integral_zero]

private lemma isPositiveDefiniteSub_one_add_sq_div_one_add_sq {a b : ℝ} (hab : |a| ≤ |b|)
    (hb : b ≠ 0) :
    TauCeti.IsPositiveDefiniteSub
      (fun x : ℝ ↦ (((1 + a ^ 2 * x ^ 2) / (1 + b ^ 2 * x ^ 2) : ℝ) : ℂ)) := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have ha2_le : a ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs a, ← sq_abs b]
    exact sq_le_sq' (by linarith [abs_nonneg a]) hab
  have hc1 : 0 ≤ a ^ 2 / b ^ 2 := div_nonneg (sq_nonneg a) hb2.le
  have hc2 : 0 ≤ 1 - a ^ 2 / b ^ 2 := sub_nonneg.mpr ((div_le_one hb2).mpr ha2_le)
  have hcomb := (TauCeti.isPositiveDefiniteSub_const (G := ℝ) (Complex.zero_le_real.mpr hc1)).add
    ((isPositiveDefiniteSub_inv_one_add_mul_sq b).real_smul hc2)
  have heq :
      (fun x : ℝ ↦ ((a ^ 2 / b ^ 2 : ℝ) : ℂ) +
        (1 - a ^ 2 / b ^ 2) • (((1 + b ^ 2 * x ^ 2)⁻¹ : ℝ) : ℂ)) =
        fun x : ℝ ↦ (((1 + a ^ 2 * x ^ 2) / (1 + b ^ 2 * x ^ 2) : ℝ) : ℂ) := by
    ext x
    have hden : 1 + b ^ 2 * x ^ 2 ≠ 0 := by positivity
    simp only [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    field_simp
    ring
  exact heq ▸ hcomb

/-- The reciprocal hyperbolic cardinal sine `x ↦ (Real.sinhc x)⁻¹` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_inv_sinhc :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (((Real.sinhc x)⁻¹ : ℝ) : ℂ)) := by
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ((∏ k ∈ Finset.range n, (1 + (((k : ℝ) + 1) * Real.pi)⁻¹ ^ 2 * x ^ 2)⁻¹ : ℝ) : ℂ)
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (F := F) (l := (atTop : Filter ℕ))
    (Eventually.of_forall fun n ↦ ?_) fun x ↦ ?_
  · have hprod :
        F n = fun x ↦ ∏ k ∈ Finset.range n,
          (((1 + (((k : ℝ) + 1) * Real.pi)⁻¹ ^ 2 * x ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext x
      simp [F]
    rw [hprod]
    exact TauCeti.IsPositiveDefiniteSub.prod fun k _ ↦
      isPositiveDefiniteSub_inv_one_add_mul_sq (((k : ℝ) + 1) * Real.pi)⁻¹
  · have hlim := (tendsto_euler_sinhc_prod x).inv₀ (sinhc_ne_zero x)
    have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
    refine hlimC.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, F]
    congr 1
    rw [Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [inv_pow, mul_pow, inv_mul_eq_div]

private lemma isPositiveDefiniteSub_cosh_div_cosh_of_ne_zero {α β : ℝ} (hβ : β ≠ 0)
    (hαβ : |α| ≤ |β|) :
    TauCeti.IsPositiveDefiniteSub
      (fun x : ℝ ↦ ((Real.cosh (α * x) / Real.cosh (β * x) : ℝ) : ℂ)) := by
  let a_k : ℕ → ℝ := fun k ↦ 2 * α / ((2 * (k : ℝ) + 1) * Real.pi)
  let b_k : ℕ → ℝ := fun k ↦ 2 * β / ((2 * (k : ℝ) + 1) * Real.pi)
  have hden_pos : ∀ k : ℕ, 0 < (2 * (k : ℝ) + 1) * Real.pi := fun k ↦ by positivity [Real.pi_pos]
  have hbk_ne : ∀ k : ℕ, b_k k ≠ 0 := fun k ↦ div_ne_zero (mul_ne_zero two_ne_zero hβ)
    (hden_pos k).ne'
  have hab_k : ∀ k : ℕ, |a_k k| ≤ |b_k k| := fun k ↦ by
    simp only [a_k, b_k, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (hden_pos k)]
    gcongr
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ((∏ k ∈ Finset.range n,
      ((1 + (a_k k) ^ 2 * x ^ 2) / (1 + (b_k k) ^ 2 * x ^ 2)) : ℝ) : ℂ)
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (F := F) (l := (atTop : Filter ℕ))
    (Eventually.of_forall fun n ↦ ?_) fun x ↦ ?_
  · have hprod :
        F n = fun x ↦ ∏ k ∈ Finset.range n,
          (((1 + (a_k k) ^ 2 * x ^ 2) / (1 + (b_k k) ^ 2 * x ^ 2) : ℝ) : ℂ) := by
      ext x
      simp [F]
    rw [hprod]
    exact TauCeti.IsPositiveDefiniteSub.prod fun k _ ↦
      isPositiveDefiniteSub_one_add_sq_div_one_add_sq (hab_k k) (hbk_ne k)
  · have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_cosh_div_cosh_prod α β x)
    refine hlimC.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, F]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [a_k, b_k]
    field_simp
    ring

/-- If `|α| ≤ |β|`, then `x ↦ Real.cosh (α * x) / Real.cosh (β * x)` is positive definite on
`ℝ`. -/
theorem isPositiveDefiniteSub_cosh_div_cosh {α β : ℝ} (hαβ : |α| ≤ |β|) :
    TauCeti.IsPositiveDefiniteSub
      (fun x : ℝ ↦ ((Real.cosh (α * x) / Real.cosh (β * x) : ℝ) : ℂ)) := by
  by_cases hβ : β = 0
  · subst hβ
    have hα : α = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hαβ) (abs_nonneg α))
    subst hα
    simpa using TauCeti.isPositiveDefiniteSub_const (G := ℝ) (k := (1 : ℂ)) zero_le_one
  · exact isPositiveDefiniteSub_cosh_div_cosh_of_ne_zero hβ hαβ

/-- If `0 < |α|` and `|α| < |β|`, then `x ↦ Real.cosh (α * x) / Real.cosh (β * x)` is positive
definite on `ℝ`. -/
theorem isPositiveDefiniteSub_cosh_div_cosh_of_lt {α β : ℝ} (hα : 0 < |α|) (hαβ : |α| < |β|) :
    TauCeti.IsPositiveDefiniteSub
      (fun x : ℝ ↦ ((Real.cosh (α * x) / Real.cosh (β * x) : ℝ) : ℂ)) :=
  isPositiveDefiniteSub_cosh_div_cosh_of_ne_zero (abs_pos.mp (hα.trans hαβ)) hαβ.le

/-- If `|α| ≤ |β|` and `0 < α * β`, then `sinhRatio α β` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_sinhRatio_of_le {α β : ℝ} (hαβ : |α| ≤ |β|) (hsign : 0 < α * β) :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (sinhRatio α β x : ℂ)) := by
  have hβ : β ≠ 0 := right_ne_zero_of_mul hsign.ne'
  have hq_nonneg : 0 ≤ α / β := by
    have hq_eq : α / β = (α * β) / β ^ 2 := by field_simp
    rw [hq_eq]
    exact div_nonneg hsign.le (sq_nonneg β)
  let a_k : ℕ → ℝ := fun k ↦ α / (((k : ℝ) + 1) * Real.pi)
  let b_k : ℕ → ℝ := fun k ↦ β / (((k : ℝ) + 1) * Real.pi)
  have hden_pos : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * Real.pi := fun k ↦ by positivity [Real.pi_pos]
  have hbk_ne : ∀ k : ℕ, b_k k ≠ 0 := fun k ↦ div_ne_zero hβ (hden_pos k).ne'
  have hab_k : ∀ k : ℕ, |a_k k| ≤ |b_k k| := fun k ↦ by
    simp only [a_k, b_k, abs_div, abs_of_pos (hden_pos k)]
    gcongr
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (((α / β) * ∏ k ∈ Finset.range n,
      ((1 + (a_k k) ^ 2 * x ^ 2) / (1 + (b_k k) ^ 2 * x ^ 2)) : ℝ) : ℂ)
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (F := F) (l := (atTop : Filter ℕ))
    (Eventually.of_forall fun n ↦ ?_) fun x ↦ ?_
  · have hprod :
        F n = fun x ↦ (α / β) • ∏ k ∈ Finset.range n,
          (((1 + (a_k k) ^ 2 * x ^ 2) / (1 + (b_k k) ^ 2 * x ^ 2) : ℝ) : ℂ) := by
      ext x
      simp [F, Complex.real_smul]
    rw [hprod]
    exact (TauCeti.IsPositiveDefiniteSub.prod fun k _ ↦
      isPositiveDefiniteSub_one_add_sq_div_one_add_sq (hab_k k) (hbk_ne k)).real_smul hq_nonneg
  · have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_sinhRatio_prod α hβ x)
    refine hlimC.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, F]
    congr 2
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [a_k, b_k]
    field_simp

/-- If `|α| < |β|` and `0 < α * β`, then `sinhRatio α β` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_sinhRatio {α β : ℝ} (hαβ : |α| < |β|) (hsign : 0 < α * β) :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (sinhRatio α β x : ℂ)) :=
  isPositiveDefiniteSub_sinhRatio_of_le hαβ.le hsign

/-- If `0 < β` and `|α| ≤ β / 2`, then `coshSinhRatio α β` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_coshSinhRatio_of_le {α β : ℝ} (hβ : 0 < β) (hαβ : |α| ≤ β / 2) :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (coshSinhRatio α β x : ℂ)) := by
  have h1 :
      TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (((Real.sinhc ((β / 2) * x))⁻¹ : ℝ) : ℂ)) := by
    simpa [smul_eq_mul] using isPositiveDefiniteSub_inv_sinhc.comp_smul (β / 2)
  have h2 :
      TauCeti.IsPositiveDefiniteSub
        (fun x : ℝ ↦ ((Real.cosh (α * x) / Real.cosh ((β / 2) * x) : ℝ) : ℂ)) :=
    isPositiveDefiniteSub_cosh_div_cosh (by rwa [abs_of_pos (half_pos hβ)])
  have heq :
      (fun x : ℝ ↦ (((Real.sinhc ((β / 2) * x))⁻¹ : ℝ) : ℂ) *
        ((Real.cosh (α * x) / Real.cosh ((β / 2) * x) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (coshSinhRatio α β x : ℂ) := by
    ext x
    rw [← Complex.ofReal_mul, ← coshSinhRatio_eq_mul]
  exact heq ▸ h1.mul h2

/-- If `0 < β` and `|α| < β / 2`, then `coshSinhRatio α β` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_coshSinhRatio {α β : ℝ} (hβ : 0 < β) (hαβ : |α| < β / 2) :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (coshSinhRatio α β x : ℂ)) :=
  isPositiveDefiniteSub_coshSinhRatio_of_le hβ hαβ.le

/-- The hyperbolic cardinal tangent function `tanhc` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_tanhc :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (tanhc x : ℂ)) := by
  let a_k : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * Real.pi)
  let b_k : ℕ → ℝ := fun k ↦ 2 / ((2 * (k : ℝ) + 1) * Real.pi)
  have hden_a : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * Real.pi := fun k ↦ by positivity [Real.pi_pos]
  have hden_b : ∀ k : ℕ, 0 < (2 * (k : ℝ) + 1) * Real.pi := fun k ↦ by positivity [Real.pi_pos]
  have hbk_ne : ∀ k : ℕ, b_k k ≠ 0 := fun k ↦ div_ne_zero two_ne_zero (hden_b k).ne'
  have hab_k : ∀ k : ℕ, |a_k k| ≤ |b_k k| := fun k ↦ by
    have ha_pos : 0 < a_k k := div_pos one_pos (hden_a k)
    have hb_pos : 0 < b_k k := div_pos two_pos (hden_b k)
    rw [abs_of_pos ha_pos, abs_of_pos hb_pos]
    simp only [a_k, b_k]
    rw [div_le_div_iff₀ (hden_a k) (hden_b k)]
    nlinarith [Real.pi_pos]
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ((∏ k ∈ Finset.range n,
      ((1 + (a_k k) ^ 2 * x ^ 2) / (1 + (b_k k) ^ 2 * x ^ 2)) : ℝ) : ℂ)
  refine TauCeti.IsPositiveDefiniteSub.of_tendsto (F := F) (l := (atTop : Filter ℕ))
    (Eventually.of_forall fun n ↦ ?_) fun x ↦ ?_
  · have hprod :
        F n = fun x ↦ ∏ k ∈ Finset.range n,
          (((1 + (a_k k) ^ 2 * x ^ 2) / (1 + (b_k k) ^ 2 * x ^ 2) : ℝ) : ℂ) := by
      ext x
      simp [F]
    rw [hprod]
    exact TauCeti.IsPositiveDefiniteSub.prod fun k _ ↦
      isPositiveDefiniteSub_one_add_sq_div_one_add_sq (hab_k k) (hbk_ne k)
  · have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_euler_tanhc_prod x)
    refine hlimC.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, F]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [a_k, b_k]
    field_simp
    ring

/-! ### Sharpness counterexamples -/

/-- When `|β| < |α|`, `x ↦ Real.cosh (α * x) / Real.cosh (β * x)` is not positive definite on
`ℝ`. -/
theorem not_isPositiveDefiniteSub_cosh_div_cosh_of_gt {α β : ℝ} (hβα : |β| < |α|) :
    ¬ TauCeti.IsPositiveDefiniteSub
      (fun x : ℝ ↦ ((Real.cosh (α * x) / Real.cosh (β * x) : ℝ) : ℂ)) := by
  intro hpd
  have hdiff_pos : 0 < |α| - |β| := sub_pos.mpr hβα
  let x : ℝ := Real.log 4 / (|α| - |β|)
  have hx_pos : 0 < x := div_pos (Real.log_pos (by norm_num)) hdiff_pos
  have hle := hpd.norm_apply_le_map_zero_re x
  have h0 : (((Real.cosh (α * 0) / Real.cosh (β * 0) : ℝ) : ℂ)).re = 1 := by simp
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (Real.cosh_pos _)
    (Real.cosh_pos _))] at hle
  have hcosh_num : Real.exp (|α| * x) / 2 < Real.cosh (α * x) := by
    have habs : Real.cosh (α * x) = Real.cosh (|α| * x) := by
      rcases le_total 0 α with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_mul, Real.cosh_neg]
    rw [habs, Real.cosh_eq]
    linarith [Real.exp_pos (-(|α| * x))]
  have hcosh_den : Real.cosh (β * x) ≤ Real.exp (|β| * x) := by
    have habs : Real.cosh (β * x) = Real.cosh (|β| * x) := by
      rcases le_total 0 β with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_mul, Real.cosh_neg]
    rw [habs, Real.cosh_eq]
    have hnonneg : 0 ≤ |β| * x := mul_nonneg (abs_nonneg β) hx_pos.le
    have hexp_le : Real.exp (-(|β| * x)) ≤ Real.exp (|β| * x) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hratio_gt : 2 < Real.cosh (α * x) / Real.cosh (β * x) := by
    have hexp_eq : Real.exp (|α| * x) / Real.exp (|β| * x) = 4 := by
      rw [← Real.exp_sub]
      have harg : |α| * x - |β| * x = Real.log 4 := by
        dsimp only [x]
        rw [← sub_mul, mul_div_cancel₀ _ hdiff_pos.ne']
      rw [harg, Real.exp_log (by norm_num)]
    calc
      (2 : ℝ) = (4 : ℝ) / 2 := by norm_num
      _ = (Real.exp (|α| * x) / 2) / Real.exp (|β| * x) := by rw [div_right_comm, hexp_eq]
      _ < Real.cosh (α * x) / Real.exp (|β| * x) :=
        div_lt_div_of_pos_right hcosh_num (Real.exp_pos _)
      _ ≤ Real.cosh (α * x) / Real.cosh (β * x) :=
        div_le_div_of_nonneg_left (Real.cosh_pos _).le (Real.cosh_pos _) hcosh_den
  linarith

/-- At `α = 1`, `β = 1` (violating `|α| < β / 2`), `coshSinhRatio 1 1` is not positive definite
on `ℝ`. -/
theorem not_isPositiveDefiniteSub_coshSinhRatio_one_one :
    ¬ TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (coshSinhRatio 1 1 x : ℂ)) := by
  intro hpd
  have hle := hpd.norm_apply_le_map_zero_re 2
  have h0 : ((coshSinhRatio 1 1 0 : ℂ)).re = 1 := by simp
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coshSinhRatio_pos 1 1 2)] at hle
  have hval : coshSinhRatio 1 1 2 = 2 * Real.cosh 2 / Real.sinh 2 := by
    rw [coshSinhRatio_of_ne_zero one_ne_zero two_ne_zero, one_mul]
  have hsinh2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr two_pos
  have hcosh_gt : Real.sinh 2 < Real.cosh 2 := by
    have := Real.cosh_sub_sinh (2 : ℝ)
    linarith [Real.exp_pos (-2 : ℝ)]
  have hgt : 2 < coshSinhRatio 1 1 2 := by
    rw [hval, lt_div_iff₀ hsinh2]
    nlinarith
  linarith

end Papers.arxiv_2206_05632
