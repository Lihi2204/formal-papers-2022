module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Comerford, Anca Radulescu, Kieran
   Cavanagh, "Mandelbrot sets for fixed template iterations", arXiv:2206.03605,
   https://arxiv.org/abs/2206.03605v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03605.Defs
public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.Complex.Multiplier.Basin

import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Escape Perturbation Stability and Asymmetric Escape Trap for Two-Parameter Quadratics

This module formalizes in Lean with standard axioms the real-axis escape stability lemma and
the uniform attracting-basin perturbation mechanism underlying the failure of lower
semicontinuity for fixed-template Mandelbrot sets in two-parameter quadratic template iterations
$(c_0, c_1) = (\tfrac{1}{2} - \varepsilon_0, \tfrac{1}{4} - \varepsilon_1)$ with degrees $(2, 2)$.

## Main declarations

- **Two-parameter quadratic helpers and fixed points**:
  `Papers.arxiv_2206_03605.vec2`, `Papers.arxiv_2206_03605.quadDeg2`,
  `Papers.arxiv_2206_03605.alphaParam`, `Papers.arxiv_2206_03605.betaParam`,
  `Papers.arxiv_2206_03605.alphaParam_sq_add`, `Papers.arxiv_2206_03605.betaParam_sq_add`,
  `Papers.arxiv_2206_03605.isAttractingFixedPt_alphaParam`,
  `Papers.arxiv_2206_03605.isRepellingFixedPt_betaParam`,
  `Papers.arxiv_2206_03605.realTemplateComp`,
  `Papers.arxiv_2206_03605.templateComp_ofReal_eq`,
  `Papers.arxiv_2206_03605.real_templateComp_gt_three`.
- **Uniform real-escape perturbation stability (Lemma 3.3)**:
  `Papers.arxiv_2206_03605.exists_ball_subset_basinInf_of_le_real`,
  `Papers.arxiv_2206_03605.exists_ball_subset_iteratedBasinInf_of_le_real`.
- **Limit-template membership and asymmetric escape trap**:
  `Papers.arxiv_2206_03605.vec2_mem_fixedTemplateMandelbrot_limitTemplate`,
  `Papers.arxiv_2206_03605.exists_step_zero_one_one_zero_notMem_fixedTemplateMandelbrot`,
  `Papers.arxiv_2206_03605.exists_concrete_counterexample_params`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.03605v1`):
- Section 3, Lemma 3.3 (`\label{lemma_from_hell}`, lines 313–346):
  `realTemplateComp`, `templateComp_ofReal_eq`, `real_templateComp_gt_three`,
  `exists_ball_subset_basinInf_of_le_real`, `exists_ball_subset_iteratedBasinInf_of_le_real`.
- Section 3, Theorem 3.2 setup and perturbation argument (`\label{counterexample}`, lines 388–468):
  `alphaParam`, `betaParam`, `alphaParam_sq_add`, `betaParam_sq_add`,
  `isAttractingFixedPt_alphaParam`, `isRepellingFixedPt_betaParam`,
  `vec2_mem_fixedTemplateMandelbrot_limitTemplate`,
  `exists_step_zero_one_one_zero_notMem_fixedTemplateMandelbrot`,
  `exists_concrete_counterexample_params`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03605

open Filter Function Metric Set
open scoped Topology

/-! ### Two-Parameter Quadratic Helpers and Real Fixed-Point Setup -/

/-- Construct a $2$-tuple $(a, b) : \mathrm{Fin}\,2 \to \alpha$. -/
@[expose] def vec2 {α : Type*} (a b : α) : Fin 2 → α := fun i ↦ if i = 0 then a else b

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def {α : Type*} (a b : α) : vec2 a b = fun i ↦ if i = 0 then a else b := rfl

/-- First coordinate `vec2 a b 0 = a`. -/
@[simp, grind =] theorem vec2_zero {α : Type*} (a b : α) : vec2 a b 0 = a := rfl

/-- Second coordinate `vec2 a b 1 = b`. -/
@[simp, grind =] theorem vec2_one {α : Type*} (a b : α) : vec2 a b 1 = b := rfl

/-- The constant quadratic degree vector $(2, 2) : \mathrm{Fin}\,2 \to \mathbb{N}$. -/
@[expose] def quadDeg2 : Fin 2 → ℕ := fun _ ↦ 2

/-- Definitional unfolding of `quadDeg2`. -/
theorem quadDeg2_def : quadDeg2 = fun _ : Fin 2 ↦ 2 := rfl

/-- Pointwise evaluation `quadDeg2 i = 2`. -/
@[simp, grind =] theorem quadDeg2_apply (i : Fin 2) : quadDeg2 i = 2 := rfl

/-- The attracting real fixed point $\alpha(\varepsilon_1) := \tfrac{1}{2} - \sqrt{\varepsilon_1}$
of $z \mapsto z^2 + (\tfrac{1}{4} - \varepsilon_1)$. -/
@[expose] noncomputable def alphaParam (ε₁ : ℝ) : ℝ := 1 / 2 - Real.sqrt ε₁

/-- Definitional unfolding of `alphaParam`. -/
theorem alphaParam_def (ε₁ : ℝ) : alphaParam ε₁ = 1 / 2 - Real.sqrt ε₁ := rfl

/-- The repelling real fixed point $\beta(\varepsilon_1) := \tfrac{1}{2} + \sqrt{\varepsilon_1}$
of $z \mapsto z^2 + (\tfrac{1}{4} - \varepsilon_1)$. -/
@[expose] noncomputable def betaParam (ε₁ : ℝ) : ℝ := 1 / 2 + Real.sqrt ε₁

/-- Definitional unfolding of `betaParam`. -/
theorem betaParam_def (ε₁ : ℝ) : betaParam ε₁ = 1 / 2 + Real.sqrt ε₁ := rfl

private lemma sqrt_lt_half_of_le_one_eighth {ε₁ : ℝ} (hε₁ : ε₁ ≤ 1 / 8) :
    Real.sqrt ε₁ < 1 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  linarith

/-- Fixed-point equation $\alpha(\varepsilon_1)^2 + (\tfrac{1}{4} - \varepsilon_1) =
\alpha(\varepsilon_1)$ for $0 \le \varepsilon_1$. -/
theorem alphaParam_sq_add {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    alphaParam ε₁ ^ 2 + (1 / 4 - ε₁) = alphaParam ε₁ := by
  rw [alphaParam_def]
  have hsq : Real.sqrt ε₁ ^ 2 = ε₁ := Real.sq_sqrt hε₁
  linear_combination hsq

/-- Fixed-point equation $\beta(\varepsilon_1)^2 + (\tfrac{1}{4} - \varepsilon_1) =
\beta(\varepsilon_1)$ for $0 \le \varepsilon_1$. -/
theorem betaParam_sq_add {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    betaParam ε₁ ^ 2 + (1 / 4 - ε₁) = betaParam ε₁ := by
  rw [betaParam_def]
  have hsq : Real.sqrt ε₁ ^ 2 = ε₁ := Real.sq_sqrt hε₁
  linear_combination hsq

/-- Positivity $0 < \alpha(\varepsilon_1)$ when $\varepsilon_1 \le \tfrac{1}{8}$. -/
theorem alphaParam_pos {ε₁ : ℝ} (hε₁ : ε₁ ≤ 1 / 8) : 0 < alphaParam ε₁ := by
  rw [alphaParam_def]
  linarith [sqrt_lt_half_of_le_one_eighth hε₁]

/-- Upper bound $\beta(\varepsilon_1) < 1$ when $\varepsilon_1 \le \tfrac{1}{8}$. -/
theorem betaParam_lt_one {ε₁ : ℝ} (hε₁ : ε₁ ≤ 1 / 8) : betaParam ε₁ < 1 := by
  rw [betaParam_def]
  linarith [sqrt_lt_half_of_le_one_eighth hε₁]

/-- For $0 < \varepsilon_1 \le \tfrac{1}{8}$, $\alpha(\varepsilon_1)$ is an attracting fixed
point of the complex quadratic map $z \mapsto z^2 + (\tfrac{1}{4} - \varepsilon_1)$. -/
theorem isAttractingFixedPt_alphaParam {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8) :
    Dynamics.IsAttractingFixedPt (Complex.quadraticMap ↑(1 / 4 - ε₁)) ↑(alphaParam ε₁) := by
  rw [Dynamics.isAttractingFixedPt_iff]
  refine ⟨?_, Complex.differentiableAt_quadraticMap _ _, ?_⟩
  · change Complex.quadraticMap ↑(1 / 4 - ε₁) ↑(alphaParam ε₁) = ↑(alphaParam ε₁)
    rw [Complex.quadraticMap_def]
    exact_mod_cast alphaParam_sq_add hε₁_pos.le
  · rw [Complex.deriv_quadraticMap]
    have hpos : 0 < 2 * alphaParam ε₁ := mul_pos (by norm_num) (alphaParam_pos hε₁_le)
    have hlt : 2 * alphaParam ε₁ < 1 := by
      rw [alphaParam_def]
      linarith [Real.sqrt_pos.mpr hε₁_pos]
    have hnorm : ‖(2 : ℂ) * ↑(alphaParam ε₁)‖ = 2 * alphaParam ε₁ := by
      have hcast : (2 : ℂ) * ↑(alphaParam ε₁) = ↑(2 * alphaParam ε₁) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    linarith

/-- For $0 < \varepsilon_1$, $\beta(\varepsilon_1)$ is a repelling fixed point of the complex
quadratic map $z \mapsto z^2 + (\tfrac{1}{4} - \varepsilon_1)$. -/
theorem isRepellingFixedPt_betaParam {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) :
    Dynamics.IsRepellingFixedPt (Complex.quadraticMap ↑(1 / 4 - ε₁)) ↑(betaParam ε₁) := by
  rw [Dynamics.isRepellingFixedPt_iff]
  refine ⟨?_, Complex.differentiableAt_quadraticMap _ _, ?_⟩
  · change Complex.quadraticMap ↑(1 / 4 - ε₁) ↑(betaParam ε₁) = ↑(betaParam ε₁)
    rw [Complex.quadraticMap_def]
    exact_mod_cast betaParam_sq_add hε₁_pos.le
  · rw [Complex.deriv_quadraticMap]
    have hpos : 0 < 2 * betaParam ε₁ := by
      rw [betaParam_def]; linarith [Real.sqrt_pos.mpr hε₁_pos]
    have hgt : 1 < 2 * betaParam ε₁ := by
      rw [betaParam_def]; linarith [Real.sqrt_pos.mpr hε₁_pos]
    have hnorm : ‖(2 : ℂ) * ↑(betaParam ε₁)‖ = 2 * betaParam ε₁ := by
      have hcast : (2 : ℂ) * ↑(betaParam ε₁) = ↑(2 * betaParam ε₁) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    linarith

/-- Real two-parameter quadratic template composition $Q^{s,(c_0,c_1),(2,2)}_{m,n}$ on
$\mathbb{R}$. -/
@[expose] def realTemplateComp (c₀ c₁ : ℝ) (s : ℕ → Fin 2) (m : ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
    if m ≤ n then (realTemplateComp c₀ c₁ s m n x) ^ 2 + (if s n = 0 then c₀ else c₁) else x

/-- Base case `realTemplateComp c₀ c₁ s m 0 x = x`. -/
@[simp, grind =] theorem realTemplateComp_zero_right (c₀ c₁ : ℝ) (s : ℕ → Fin 2) (m : ℕ)
    (x : ℝ) : realTemplateComp c₀ c₁ s m 0 x = x := rfl

/-- When $n \le m$, `realTemplateComp c₀ c₁ s m n x = x`. -/
theorem realTemplateComp_of_le (c₀ c₁ : ℝ) (s : ℕ → Fin 2) {m n : ℕ} (hnm : n ≤ m) (x : ℝ) :
    realTemplateComp c₀ c₁ s m n x = x := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if m ≤ n then _ else x) = x
    exact ite_eq_right_iff.mpr fun hmn ↦ absurd hmn (by omega)

/-- Step recursion of `realTemplateComp` for $m \le n$. -/
theorem realTemplateComp_succ_of_le (c₀ c₁ : ℝ) (s : ℕ → Fin 2) {m n : ℕ} (hmn : m ≤ n) (x : ℝ) :
    realTemplateComp c₀ c₁ s m (n + 1) x =
      (realTemplateComp c₀ c₁ s m n x) ^ 2 + (if s n = 0 then c₀ else c₁) := by
  change (if m ≤ n then _ else x) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot

/-- Coercion compatibility between real and complex two-parameter quadratic template
compositions. -/
theorem templateComp_ofReal_eq (c₀ c₁ : ℝ) (s : ℕ → Fin 2) (m n : ℕ) (x : ℝ) :
    templateComp (vec2 ↑c₀ ↑c₁) quadDeg2 s m n ↑x = ↑(realTemplateComp c₀ c₁ s m n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [templateComp_succ_of_le _ _ s hmn, realTemplateComp_succ_of_le _ _ s hmn, ih,
        templateStepMap_def, unicriticalStepMap_def, quadDeg2_apply]
      have hvec : vec2 (c₀ : ℂ) (c₁ : ℂ) (s n) = ↑(if s n = 0 then c₀ else c₁) := by
        generalize s n = i
        fin_cases i <;> simp
      rw [hvec]
      push_cast
      ring
    · rw [templateComp_of_le _ _ s (by omega), realTemplateComp_of_le _ _ s (by omega)]

private lemma real_iter_lower_bound {ε₁ c₁ : ℝ} (hε₁_pos : 0 < ε₁) (hc₁ : c₁ = 1 / 4 - ε₁)
    (k : ℕ) :
    betaParam ε₁ + (1 + 2 * Real.sqrt ε₁) ^ k * Real.sqrt ε₁ ≤
      (fun y : ℝ ↦ y ^ 2 + c₁)^[k] (betaParam ε₁ + Real.sqrt ε₁) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set h : ℝ := (1 + 2 * Real.sqrt ε₁) ^ k * Real.sqrt ε₁
    have hr : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
    have hh_nonneg : 0 ≤ h := by positivity
    have hβ_nonneg : 0 ≤ betaParam ε₁ := by
      rw [betaParam_def]; linarith
    have hmono : (betaParam ε₁ + h) ^ 2 + c₁ ≤
        ((fun y : ℝ ↦ y ^ 2 + c₁)^[k] (betaParam ε₁ + Real.sqrt ε₁)) ^ 2 + c₁ := by
      have hle : 0 ≤ betaParam ε₁ + h := by linarith
      nlinarith
    have hstep : betaParam ε₁ + (1 + 2 * Real.sqrt ε₁) * h ≤ (betaParam ε₁ + h) ^ 2 + c₁ := by
      have hfix : betaParam ε₁ ^ 2 + c₁ = betaParam ε₁ := hc₁ ▸ betaParam_sq_add hε₁_pos.le
      have hβ : betaParam ε₁ = 1 / 2 + Real.sqrt ε₁ := betaParam_def ε₁
      nlinarith [sq_nonneg h]
    calc
      betaParam ε₁ + (1 + 2 * Real.sqrt ε₁) ^ (k + 1) * Real.sqrt ε₁
          = betaParam ε₁ + (1 + 2 * Real.sqrt ε₁) * h := by
              rw [pow_succ', mul_assoc]
      _ ≤ (betaParam ε₁ + h) ^ 2 + c₁ := hstep
      _ ≤ ((fun y : ℝ ↦ y ^ 2 + c₁)^[k] (betaParam ε₁ + Real.sqrt ε₁)) ^ 2 + c₁ := hmono

private lemma real_iter_le_realTemplateComp {c₀ c₁ : ℝ} (hc₁_nonneg : 0 ≤ c₁) (hc₁_le : c₁ ≤ c₀)
    (s : ℕ → Fin 2) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (k : ℕ) :
    0 ≤ (fun y : ℝ ↦ y ^ 2 + c₁)^[k] x₀ ∧
      (fun y : ℝ ↦ y ^ 2 + c₁)^[k] x₀ ≤ realTemplateComp c₀ c₁ s 0 k x := by
  induction k with
  | zero => exact ⟨hx₀, hx⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', realTemplateComp_succ_of_le c₀ c₁ s (Nat.zero_le k)]
    obtain ⟨h0, hle⟩ := ih
    have hc_le : c₁ ≤ if s k = 0 then c₀ else c₁ := by
      split_ifs <;> linarith
    refine ⟨by nlinarith, ?_⟩
    nlinarith

/-- Uniform real escape beyond $3$: there exists $N_0 \in \mathbb{N}$ (depending only on
$\varepsilon_1$) such that $3 < Q^{s,(c_0,c_1),(2,2)}_{0, N_0}(x)$ for every template $s$ and
every $x \ge \beta(\varepsilon_1) + \sqrt{\varepsilon_1}$. -/
theorem real_templateComp_gt_three {ε₀ ε₁ c₀ c₁ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₀ : c₀ = 1 / 2 - ε₀) (hc₁ : c₁ = 1 / 4 - ε₁) :
    ∃ N₀ : ℕ, ∀ (s : ℕ → Fin 2) (x : ℝ),
      betaParam ε₁ + Real.sqrt ε₁ ≤ x → 3 < realTemplateComp c₀ c₁ s 0 N₀ x := by
  have hr : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
  have htend : Tendsto (fun k : ℕ ↦ betaParam ε₁ + (1 + 2 * Real.sqrt ε₁) ^ k * Real.sqrt ε₁)
      atTop atTop :=
    tendsto_atTop_add_const_left atTop (betaParam ε₁)
      ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const hr)
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop.mp htend 4).exists
  refine ⟨N₀, fun s x hx ↦ ?_⟩
  have hx₀ : 0 ≤ betaParam ε₁ + Real.sqrt ε₁ := by
    rw [betaParam_def]; linarith
  have hc₁_nonneg : 0 ≤ c₁ := by linarith
  have hc₁_le : c₁ ≤ c₀ := by linarith
  have h1 := real_iter_lower_bound hε₁_pos hc₁ N₀
  have h2 := (real_iter_le_realTemplateComp hc₁_nonneg hc₁_le s hx₀ hx N₀).2
  linarith

/-! ### Uniform Real-Escape Perturbation Stability (Lemma 3.3) -/

private lemma norm_coord_le_two_of_dist_lt_one {ε₀ ε₁ c₀ c₁ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₀ : c₀ = 1 / 2 - ε₀) (hc₁ : c₁ = 1 / 4 - ε₁)
    {cTilde : Fin 2 → ℂ} (hdist : dist cTilde (vec2 ↑c₀ ↑c₁) < 1) (i : Fin 2) :
    ‖cTilde i‖ ≤ 2 := by
  have hcoord : dist (cTilde i) (vec2 (c₀ : ℂ) (c₁ : ℂ) i) < 1 :=
    (dist_le_pi_dist cTilde (vec2 ↑c₀ ↑c₁) i).trans_lt hdist
  rw [dist_eq_norm] at hcoord
  have hbase : ‖vec2 (c₀ : ℂ) (c₁ : ℂ) i‖ ≤ 1 := by
    fin_cases i
    · change ‖vec2 (c₀ : ℂ) (c₁ : ℂ) 0‖ ≤ 1
      rw [vec2_zero, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · change ‖vec2 (c₀ : ℂ) (c₁ : ℂ) 1‖ ≤ 1
      rw [vec2_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have htri : ‖cTilde i‖ ≤ ‖vec2 (c₀ : ℂ) (c₁ : ℂ) i‖ + ‖cTilde i - vec2 ↑c₀ ↑c₁ i‖ :=
    norm_le_insert' (cTilde i) (vec2 ↑c₀ ↑c₁ i)
  linarith

private lemma exists_prefix_escape_ball {c₀ c₁ : ℝ} {N₀ : ℕ} (p : Fin N₀ → Fin 2)
    {a b : ℝ} (hab : a ≤ b)
    (hgt : ∀ x ∈ Set.Icc a b,
      3 < realTemplateComp c₀ c₁ (fun k ↦ if hk : k < N₀ then p ⟨k, hk⟩ else 0) 0 N₀ x) :
    ∃ r > 0, ∀ (cTilde : Fin 2 → ℂ) (x : ℝ) (z : ℂ),
      dist cTilde (vec2 ↑c₀ ↑c₁) < r → x ∈ Set.Icc a b → dist z ↑x < r →
      2 < ‖templateComp cTilde quadDeg2
        (fun k ↦ if hk : k < N₀ then p ⟨k, hk⟩ else 0) 0 N₀ z‖ := by
  let sp : ℕ → Fin 2 := fun k ↦ if hk : k < N₀ then p ⟨k, hk⟩ else 0
  let F : (Fin 2 → ℂ) × ℂ → ℂ := fun q ↦ templateComp q.1 quadDeg2 sp 0 N₀ q.2
  have hF_cont : Continuous F := continuous_templateComp_cz quadDeg2 sp 0 N₀
  have hex : ∀ x : Set.Icc a b, ∃ rx > 0,
      ∀ q ∈ Metric.ball (vec2 (c₀ : ℂ) (c₁ : ℂ), (x.1 : ℂ)) rx, 2 < ‖F q‖ := fun x ↦ by
    have hopen : IsOpen (F ⁻¹' {w : ℂ | 2 < ‖w‖}) :=
      (isOpen_lt continuous_const continuous_norm).preimage hF_cont
    have hmem : (vec2 (c₀ : ℂ) (c₁ : ℂ), (x.1 : ℂ)) ∈ F ⁻¹' {w : ℂ | 2 < ‖w‖} := by
      change 2 < ‖templateComp (vec2 ↑c₀ ↑c₁) quadDeg2 sp 0 N₀ ↑x.1‖
      rw [templateComp_ofReal_eq, Complex.norm_real, Real.norm_eq_abs]
      have h3 := hgt x.1 x.2
      rw [abs_of_pos (by linarith)]
      linarith
    exact Metric.isOpen_iff.mp hopen _ hmem
  choose rx hrx_pos hrx_ball using hex
  have hsub_ne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc a b ↦ Metric.ball x.1 (rx x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrx_pos ⟨x, hx⟩))⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hsub_ne
    obtain ⟨y, hy_t, _⟩ := mem_iUnion₂.mp (ht hx₀)
    exact ⟨y, hy_t⟩
  refine ⟨t.inf' ht_ne (fun y ↦ rx y / 2), ?_, fun cTilde x z hc hx hz ↦ ?_⟩
  · exact (Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ half_pos (hrx_pos y)
  · obtain ⟨y, hy_t, hxy⟩ := mem_iUnion₂.mp (ht hx)
    have hr_le : t.inf' ht_ne (fun w ↦ rx w / 2) ≤ rx y / 2 := Finset.inf'_le _ hy_t
    have hc' : dist cTilde (vec2 (c₀ : ℂ) (c₁ : ℂ)) < rx y := by
      linarith [hrx_pos y]
    have hz' : dist z (y.1 : ℂ) < rx y := by
      have hxyC : dist (x : ℂ) (y.1 : ℂ) < rx y / 2 := by
        simpa only [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          Real.dist_eq] using Metric.mem_ball.mp hxy
      calc
        dist z (y.1 : ℂ) ≤ dist z (x : ℂ) + dist (x : ℂ) (y.1 : ℂ) :=
          dist_triangle z (x : ℂ) (y.1 : ℂ)
        _ < rx y / 2 + rx y / 2 := by linarith
        _ = rx y := add_halves (rx y)
    have hq : (cTilde, z) ∈ Metric.ball (vec2 (c₀ : ℂ) (c₁ : ℂ), (y.1 : ℂ)) (rx y) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hc', hz'⟩
    exact hrx_ball y (cTilde, z) hq

/-- **Uniform real-escape perturbation stability (Lemma 3.3)**: for
$0 < \varepsilon_0, \varepsilon_1 \le \tfrac{1}{8}$ and $c_0 = \tfrac{1}{2} - \varepsilon_0$,
$c_1 = \tfrac{1}{4} - \varepsilon_1$, there exist $\eta > 0$ and $\delta > 0$ such that for every
template $s : \mathbb{N} \to \mathrm{Fin}\,2$, every $\tilde{c} : \mathrm{Fin}\,2 \to \mathbb{C}$
with $\mathrm{dist}(\tilde{c}, (c_0, c_1)) < \eta$, and every $x \in \mathbb{R}$ with
$\beta(\varepsilon_1) + \sqrt{\varepsilon_1} \le x$, the open disc $B(x, \delta)$ is contained in
$\mathcal{A}^{s, \tilde{c}, (2, 2)}_\infty$. -/
theorem exists_ball_subset_basinInf_of_le_real {ε₀ ε₁ c₀ c₁ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₀ : c₀ = 1 / 2 - ε₀) (hc₁ : c₁ = 1 / 4 - ε₁) :
    ∃ η > 0, ∃ δ > 0, ∀ (s : ℕ → Fin 2) (cTilde : Fin 2 → ℂ),
      dist cTilde (vec2 ↑c₀ ↑c₁) < η → ∀ x : ℝ, betaParam ε₁ + Real.sqrt ε₁ ≤ x →
        Metric.ball (x : ℂ) δ ⊆ basinInf cTilde quadDeg2 s := by
  obtain ⟨N₀, hN₀⟩ := real_templateComp_gt_three hε₀_pos hε₀_le hε₁_pos hε₁_le hc₀ hc₁
  let a : ℝ := betaParam ε₁ + Real.sqrt ε₁
  have hab : a ≤ 3 := by
    have hβ : betaParam ε₁ < 1 := betaParam_lt_one hε₁_le
    have hr : Real.sqrt ε₁ < 1 / 2 := sqrt_lt_half_of_le_one_eighth hε₁_le
    dsimp only [a]; linarith
  have hex_pref : ∀ p : Fin N₀ → Fin 2, ∃ r > 0, ∀ (cTilde : Fin 2 → ℂ) (x : ℝ) (z : ℂ),
      dist cTilde (vec2 ↑c₀ ↑c₁) < r → x ∈ Set.Icc a 3 → dist z ↑x < r →
      2 < ‖templateComp cTilde quadDeg2
        (fun k ↦ if hk : k < N₀ then p ⟨k, hk⟩ else 0) 0 N₀ z‖ :=
    fun p ↦ exists_prefix_escape_ball p hab fun x hx ↦ hN₀ _ x hx.1
  choose rp hrp_pos hrp_esc using hex_pref
  let r₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty rp
  have hr₁_pos : 0 < r₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hrp_pos p
  refine ⟨min r₁ 1, lt_min hr₁_pos zero_lt_one, min r₁ 1, lt_min hr₁_pos zero_lt_one,
    fun s cTilde hc x hx z hz ↦ ?_⟩
  have hc_one : dist cTilde (vec2 ↑c₀ ↑c₁) < 1 := hc.trans_le (min_le_right r₁ 1)
  have hc_le_two : ∀ i : Fin 2, ‖cTilde i‖ ≤ 2 :=
    norm_coord_le_two_of_dist_lt_one hε₀_pos hε₀_le hε₁_pos hε₁_le hc₀ hc₁ hc_one
  by_cases hx3 : x ≤ 3
  · let p : Fin N₀ → Fin 2 := fun k ↦ s k.1
    have hrp_le : r₁ ≤ rp p := Finset.inf'_le rp (Finset.mem_univ p)
    have hgt := hrp_esc p cTilde x z (hc.trans_le ((min_le_left r₁ 1).trans hrp_le)) ⟨hx, hx3⟩
      ((Metric.mem_ball.mp hz).trans_le ((min_le_left r₁ 1).trans hrp_le))
    have hcongr : templateComp cTilde quadDeg2 s 0 N₀ z =
        templateComp cTilde quadDeg2 (fun k ↦ if hk : k < N₀ then p ⟨k, hk⟩ else 0) 0 N₀ z :=
      templateComp_congr_template cTilde quadDeg2 (fun k _ hkn ↦ by split_ifs; rfl) z
    rw [← hcongr] at hgt
    have hescN₀ : templateComp cTilde quadDeg2 s 0 N₀ z ∈ iteratedBasinInf cTilde quadDeg2 s N₀ :=
      mem_iteratedBasinInf_of_two_lt (deg := quadDeg2) (fun _ ↦ le_rfl) hc_le_two s N₀ hgt
    rw [basinInf_def, ← preimage_templateComp_iteratedBasinInf (deg := quadDeg2) (fun _ ↦ le_rfl)
      s (Nat.zero_le N₀)]
    exact hescN₀
  · push Not at hx3
    have hz_ball : dist z (x : ℂ) < 1 :=
      (Metric.mem_ball.mp hz).trans_le (min_le_right r₁ 1)
    rw [dist_eq_norm] at hz_ball
    have hx_norm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have htri : ‖(x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ) - z‖ := norm_le_insert' (x : ℂ) z
    rw [norm_sub_rev] at htri
    exact mem_basinInf_of_two_lt (deg := quadDeg2) (fun _ ↦ le_rfl) hc_le_two s (by linarith)

/-- **Shift-invariant form of Lemma 3.3**: with the same $\eta, \delta > 0$, the open disc
$B(x, \delta)$ lies in $\mathcal{A}^{s, \tilde{c}, (2, 2)}_{\infty, m}$ for every time $m \in
\mathbb{N}$. -/
theorem exists_ball_subset_iteratedBasinInf_of_le_real {ε₀ ε₁ c₀ c₁ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₀ : c₀ = 1 / 2 - ε₀) (hc₁ : c₁ = 1 / 4 - ε₁) :
    ∃ η > 0, ∃ δ > 0, ∀ (s : ℕ → Fin 2) (cTilde : Fin 2 → ℂ),
      dist cTilde (vec2 ↑c₀ ↑c₁) < η → ∀ (m : ℕ) (x : ℝ), betaParam ε₁ + Real.sqrt ε₁ ≤ x →
        Metric.ball (x : ℂ) δ ⊆ iteratedBasinInf cTilde quadDeg2 s m := by
  obtain ⟨η, hη, δ, hδ, h⟩ :=
    exists_ball_subset_basinInf_of_le_real hε₀_pos hε₀_le hε₁_pos hε₁_le hc₀ hc₁
  refine ⟨η, hη, δ, hδ, fun s cTilde hc m x hx ↦ ?_⟩
  rw [← basinInf_iterate_shift]
  exact h (templateShift^[m] s) cTilde hc x hx

/-! ### Limit-Template Membership and Asymmetric Escape Trap -/

private lemma iterate_quad_mem_Icc_beta {ε₁ c₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₁ : c₁ = 1 / 4 - ε₁) {y : ℝ} (hy : y ∈ Set.Icc (-betaParam ε₁) (betaParam ε₁)) (k : ℕ) :
    (fun t : ℝ ↦ t ^ 2 + c₁)^[k] y ∈ Set.Icc (-betaParam ε₁) (betaParam ε₁) := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set u : ℝ := (fun t : ℝ ↦ t ^ 2 + c₁)^[k] y
    have hβ_pos : 0 < betaParam ε₁ := by
      rw [betaParam_def]; linarith [Real.sqrt_pos.mpr hε₁_pos]
    have hfix : betaParam ε₁ ^ 2 + c₁ = betaParam ε₁ := hc₁ ▸ betaParam_sq_add hε₁_pos.le
    have hu_sq : u ^ 2 ≤ betaParam ε₁ ^ 2 := by
      have habs : |u| ≤ betaParam ε₁ := abs_le.mpr ih
      nlinarith [abs_nonneg u, sq_abs u]
    refine ⟨?_, by linarith⟩
    have hc₁_pos : 0 < c₁ := by linarith
    nlinarith [sq_nonneg u]

private lemma templateComp_limitTemplate_succ_eq {c₀ c₁ : ℝ} (m k : ℕ) (y : ℝ) :
    templateComp (vec2 ↑c₀ ↑c₁) quadDeg2 limitTemplate (m + 1) (m + 1 + k) ↑y =
      ↑((fun t : ℝ ↦ t ^ 2 + c₁)^[k] y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega,
      templateComp_succ_of_le _ _ limitTemplate (Nat.le_add_right (m + 1) k), ih,
      Function.iterate_succ_apply', templateStepMap_def, unicriticalStepMap_def, quadDeg2_apply,
      show m + 1 + k = (m + k) + 1 by omega, limitTemplate_succ, vec2_one]
    push_cast
    ring

/-- **Limit-template membership**: for $0 < \varepsilon_0, \varepsilon_1 \le \tfrac{1}{8}$,
$c_0 = \tfrac{1}{2} - \varepsilon_0$, and $c_1 = \tfrac{1}{4} - \varepsilon_1$, the parameter
$((c_0, c_1), (2, 2))$ lies in $\mathcal{M}^{s_{\mathrm{lim}}}$ for the limit template
$s_{\mathrm{lim}} = (0, 1, 1, 1, \dots)$. -/
theorem vec2_mem_fixedTemplateMandelbrot_limitTemplate {ε₀ ε₁ c₀ c₁ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₀ : c₀ = 1 / 2 - ε₀) (hc₁ : c₁ = 1 / 4 - ε₁) :
    (vec2 ↑c₀ ↑c₁, quadDeg2) ∈ fixedTemplateMandelbrot 2 limitTemplate := by
  rw [mem_fixedTemplateMandelbrot_iff_forall_critVal_mem_iteratedFilledJulia]
  refine ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun m ↦ ?_⟩
  rw [mem_iteratedFilledJulia_iff_forall_norm_le (deg := quadDeg2) (fun _ ↦ le_rfl)]
  have hβ_gt : 1 / 2 < betaParam ε₁ := by
    rw [betaParam_def]; linarith [Real.sqrt_pos.mpr hε₁_pos]
  have hβ_lt : betaParam ε₁ < 1 := betaParam_lt_one hε₁_le
  have hy_mem : (if m = 0 then c₀ else c₁) ∈ Set.Icc (-betaParam ε₁) (betaParam ε₁) := by
    split_ifs <;> constructor <;> linarith
  have hval : (vec2 (c₀ : ℂ) (c₁ : ℂ)) (limitTemplate m) = ↑(if m = 0 then c₀ else c₁) := by
    cases m with
    | zero => simp
    | succ m => simp
  intro n hmn
  dsimp only
  rw [hval, show n = m + 1 + (n - (m + 1)) by omega, templateComp_limitTemplate_succ_eq]
  have horb := iterate_quad_mem_Icc_beta hε₁_pos hε₁_le hc₁ hy_mem (n - (m + 1))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hR : 3 ≤ templateEscapeRadius (vec2 (c₀ : ℂ) (c₁ : ℂ)) := three_le_templateEscapeRadius _
  exact ⟨by linarith [horb.1], by linarith [horb.2]⟩

private noncomputable def alphaTilde (ε₁ c₁ : ℝ) (w : ℂ) : ℂ :=
  1 / 2 - Complex.sqrt ((ε₁ : ℂ) + ((c₁ : ℂ) - w))

private lemma alphaTilde_sq_add {ε₁ c₁ : ℝ} (hc₁ : c₁ = 1 / 4 - ε₁) (w : ℂ) :
    alphaTilde ε₁ c₁ w ^ 2 + w = alphaTilde ε₁ c₁ w := by
  dsimp only [alphaTilde]
  have hsq : Complex.sqrt ((ε₁ : ℂ) + ((c₁ : ℂ) - w)) ^ 2 = (ε₁ : ℂ) + ((c₁ : ℂ) - w) :=
    Complex.sq_sqrt _
  rw [hc₁] at hsq ⊢
  push_cast at hsq ⊢
  linear_combination hsq

private lemma alphaTilde_ofReal {ε₁ c₁ : ℝ} (hε₁ : 0 ≤ ε₁) :
    alphaTilde ε₁ c₁ ↑c₁ = ↑(alphaParam ε₁) := by
  dsimp only [alphaTilde, alphaParam]
  rw [sub_self, add_zero, Complex.sqrt_of_nonneg (by simp [hε₁])]
  simp only [Complex.ofReal_re]
  push_cast
  ring

private lemma re_pos_of_dist_lt {ε₁ c₁ : ℝ} {w : ℂ}
    (hw : dist w ↑c₁ < ε₁) : 0 < ((ε₁ : ℂ) + ((c₁ : ℂ) - w)).re := by
  have hre : ‖w - ↑c₁‖ < ε₁ := by simpa only [dist_eq_norm] using hw
  have habs : |w.re - c₁| ≤ ‖w - ↑c₁‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (w - ↑c₁)
  have hdiff : w.re - c₁ < ε₁ := (abs_lt.mp (habs.trans_lt hre)).2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.sub_re]
  linarith

private lemma continuousAt_alphaTilde {ε₁ c₁ : ℝ} {w : ℂ}
    (hw : dist w ↑c₁ < ε₁) : ContinuousAt (alphaTilde ε₁ c₁) w := by
  have harg : Continuous (fun u : ℂ ↦ (ε₁ : ℂ) + ((c₁ : ℂ) - u)) :=
    continuous_const.add (continuous_const.sub continuous_id)
  exact continuousAt_const.sub
    ((Complex.continuousAt_sqrt (Or.inl (re_pos_of_dist_lt hw).le)).comp
      (f := fun u : ℂ ↦ (ε₁ : ℂ) + ((c₁ : ℂ) - u)) harg.continuousAt)

private lemma iterate_quadraticMap_mem_ball_unif {w aTilde : ℂ} {r r₀ : ℝ}
    (hfix : aTilde ^ 2 + w = aTilde) (hmult : ‖2 * aTilde‖ < 1 - r₀) (hr_le : r ≤ r₀)
    {z : ℂ} (hz : z ∈ Metric.ball aTilde r) (k : ℕ) :
    (Complex.quadraticMap w)^[k] z ∈ Metric.ball aTilde r := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply', Metric.mem_ball, dist_eq_norm]
    have hlt : ‖(Complex.quadraticMap w)^[k] z - aTilde‖ < r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using ih
    set y : ℂ := (Complex.quadraticMap w)^[k] z
    have hdiff : Complex.quadraticMap w y - aTilde =
        (y - aTilde) * (2 * aTilde + (y - aTilde)) := by
      rw [Complex.quadraticMap_def]
      linear_combination hfix
    have hnorm : ‖Complex.quadraticMap w y - aTilde‖ ≤
        ‖y - aTilde‖ * (‖2 * aTilde‖ + ‖y - aTilde‖) := by
      rw [hdiff, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    have hfac : ‖2 * aTilde‖ + ‖y - aTilde‖ ≤ 1 := by linarith
    have hmul1 : ‖y - aTilde‖ * (‖2 * aTilde‖ + ‖y - aTilde‖) ≤ ‖y - aTilde‖ * 1 :=
      mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    linarith

private lemma exists_nat_forall_closedBall_iterate_quadraticMap_mem_ball {ε₁ c₁ τ₀ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8) (hc₁ : c₁ = 1 / 4 - ε₁) (hτ₀ : 0 < τ₀) :
    ∃ η₂ > 0, ∃ N₀ : ℕ, ∀ w ∈ Metric.closedBall (c₁ : ℂ) η₂, ∀ N ≥ N₀,
      (Complex.quadraticMap w)^[N] 0 ∈ Metric.ball (alphaParam ε₁ : ℂ) τ₀ := by
  have hcont₀ : ContinuousAt (alphaTilde ε₁ c₁) ↑c₁ :=
    continuousAt_alphaTilde (by simp [hε₁_pos])
  have hr_sqrt : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
  have heps_pos : 0 < min (τ₀ / 2) (Real.sqrt ε₁ / 2) := lt_min (half_pos hτ₀) (half_pos hr_sqrt)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont₀ _ heps_pos
  let η₂ : ℝ := min (r / 2) (ε₁ / 2)
  have hη₂_pos : 0 < η₂ := lt_min (half_pos hr_pos) (half_pos hε₁_pos)
  let ρ : ℝ := 1 - Real.sqrt ε₁
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; linarith [sqrt_lt_half_of_le_one_eighth hε₁_le]
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; linarith
  have hclose : ∀ w ∈ Metric.closedBall (c₁ : ℂ) η₂,
      dist (alphaTilde ε₁ c₁ w) ↑(alphaParam ε₁) < τ₀ / 2 ∧
        ‖2 * alphaTilde ε₁ c₁ w‖ < ρ := fun w hw ↦ by
    have hw_dist : dist w ↑c₁ ≤ η₂ := Metric.mem_closedBall.mp hw
    have hw_lt_r : dist w ↑c₁ < r :=
      hw_dist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hd := hr_ball hw_lt_r
    rw [alphaTilde_ofReal hε₁_pos.le] at hd
    refine ⟨hd.trans_le (min_le_left _ _), ?_⟩
    have hd2 : ‖alphaTilde ε₁ c₁ w - ↑(alphaParam ε₁)‖ < Real.sqrt ε₁ / 2 := by
      simpa only [dist_eq_norm] using hd.trans_le (min_le_right _ _)
    have hα_pos : 0 < alphaParam ε₁ := alphaParam_pos hε₁_le
    have hα_norm : ‖(2 : ℂ) * ↑(alphaParam ε₁)‖ = 1 - 2 * Real.sqrt ε₁ := by
      have hcast : (2 : ℂ) * ↑(alphaParam ε₁) = ↑(2 * alphaParam ε₁) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hα_pos),
        alphaParam_def]
      ring
    have htri : ‖2 * alphaTilde ε₁ c₁ w‖ ≤
        ‖(2 : ℂ) * ↑(alphaParam ε₁)‖ + ‖2 * alphaTilde ε₁ c₁ w - 2 * ↑(alphaParam ε₁)‖ :=
      norm_le_insert' (2 * alphaTilde ε₁ c₁ w) (2 * ↑(alphaParam ε₁))
    have hdiff : ‖2 * alphaTilde ε₁ c₁ w - 2 * ↑(alphaParam ε₁)‖ =
        2 * ‖alphaTilde ε₁ c₁ w - ↑(alphaParam ε₁)‖ := by
      rw [← mul_sub, norm_mul, Complex.norm_ofNat]
    dsimp only [ρ]; linarith
  let run : ℝ := min (Real.sqrt ε₁) (τ₀ / 2)
  have hrun_pos : 0 < run := lt_min hr_sqrt (half_pos hτ₀)
  have hex_w : ∀ w : Metric.closedBall (c₁ : ℂ) η₂, ∃ sw > 0, ∃ Mw : ℕ,
      ∀ u ∈ Metric.closedBall (c₁ : ℂ) η₂, u ∈ Metric.ball w.1 sw → ∀ N ≥ Mw,
        (Complex.quadraticMap u)^[N] 0 ∈ Metric.ball (alphaParam ε₁ : ℂ) τ₀ := fun w ↦ by
    have hatt : Dynamics.IsAttractingFixedPt (Complex.quadraticMap w.1) (alphaTilde ε₁ c₁ w.1) := by
      rw [Dynamics.isAttractingFixedPt_iff]
      refine ⟨alphaTilde_sq_add hc₁ w.1, Complex.differentiableAt_quadraticMap _ _, ?_⟩
      rw [Complex.deriv_quadraticMap]
      exact (hclose w.1 w.2).2.trans hρ_lt
    have hzero_mem : (0 : ℂ) ∈ Dynamics.attractingBasin (Complex.quadraticMap w.1)
        (alphaTilde ε₁ c₁ w.1) := by
      rw [← Dynamics.cycleAttractingBasin_one]
      exact Complex.zero_mem_cycleAttractingBasin_quadraticMap
        (Dynamics.isAttractingPeriodicPt_one_iff.mpr hatt)
    rw [Dynamics.mem_attractingBasin_iff, Metric.tendsto_nhds] at hzero_mem
    obtain ⟨Mw, hMw⟩ := (hzero_mem run hrun_pos).exists
    have hw_lt_ε₁ : dist w.1 ↑c₁ < ε₁ :=
      (Metric.mem_closedBall.mp w.2).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₁_pos))
    have hcont_orb : ContinuousAt
        (fun u : ℂ ↦ dist ((Complex.quadraticMap u)^[Mw] 0) (alphaTilde ε₁ c₁ u)) w.1 := by
      have hpoly : Continuous (fun u : ℂ ↦ (Complex.quadraticMap u)^[Mw] 0) := by
        have heq : (fun u : ℂ ↦ (Complex.quadraticMap u)^[Mw] 0) =
            fun u ↦ (Complex.mandelbrotPoly Mw).eval u :=
          funext fun u ↦ (Complex.eval_mandelbrotPoly Mw u).symm
        rw [heq]; exact (Complex.mandelbrotPoly Mw).continuous
      exact hpoly.continuousAt.dist (continuousAt_alphaTilde hw_lt_ε₁)
    obtain ⟨sw, hsw_pos, hsw⟩ :=
      Metric.continuousAt_iff.mp hcont_orb (run - dist ((Complex.quadraticMap w.1)^[Mw] 0)
        (alphaTilde ε₁ c₁ w.1)) (sub_pos.mpr hMw)
    refine ⟨sw, hsw_pos, Mw, fun u hu_ball huw N hN ↦ ?_⟩
    have hMw_u : (Complex.quadraticMap u)^[Mw] 0 ∈ Metric.ball (alphaTilde ε₁ c₁ u) run := by
      rw [Metric.mem_ball]
      have hd := hsw (Metric.mem_ball.mp huw)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    have hN_u : (Complex.quadraticMap u)^[N] 0 ∈ Metric.ball (alphaTilde ε₁ c₁ u) run := by
      rw [show N = (N - Mw) + Mw by omega, Function.iterate_add_apply]
      exact iterate_quadraticMap_mem_ball_unif (alphaTilde_sq_add hc₁ u) (hclose u hu_ball).2
        (min_le_left _ _) hMw_u (N - Mw)
    rw [Metric.mem_ball] at hN_u ⊢
    have hd1 : dist ((Complex.quadraticMap u)^[N] 0) (alphaTilde ε₁ c₁ u) < τ₀ / 2 :=
      hN_u.trans_le (min_le_right _ _)
    have hd2 : dist (alphaTilde ε₁ c₁ u) ↑(alphaParam ε₁) < τ₀ / 2 := (hclose u hu_ball).1
    calc
      dist ((Complex.quadraticMap u)^[N] 0) ↑(alphaParam ε₁)
          ≤ dist ((Complex.quadraticMap u)^[N] 0) (alphaTilde ε₁ c₁ u) +
              dist (alphaTilde ε₁ c₁ u) ↑(alphaParam ε₁) := dist_triangle _ _ _
      _ < τ₀ / 2 + τ₀ / 2 := by linarith
      _ = τ₀ := add_halves τ₀
  choose sw hsw_pos Mw hMw_prop using hex_w
  obtain ⟨t, ht⟩ := (isCompact_closedBall (c₁ : ℂ) η₂).elim_finite_subcover
    (fun w : Metric.closedBall (c₁ : ℂ) η₂ ↦ Metric.ball w.1 (sw w))
    (fun _ ↦ Metric.isOpen_ball)
    fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hsw_pos ⟨w, hw⟩)⟩
  refine ⟨η₂, hη₂_pos, t.sup Mw, fun u hu N hN ↦ ?_⟩
  obtain ⟨w, hw_t, huw⟩ := mem_iUnion₂.mp (ht hu)
  exact hMw_prop w u hu huw N ((Finset.le_sup hw_t).trans hN)

private lemma templateComp_one_iter_quadraticMap {cTilde : Fin 2 → ℂ} {u : ℕ → Fin 2} {N₁ : ℕ}
    (hu1 : ∀ k, 1 ≤ k → k ≤ N₁ → u k = 1) {j : ℕ} (hj : j ≤ N₁) (z : ℂ) :
    templateComp cTilde quadDeg2 u 1 (1 + j) z = (Complex.quadraticMap (cTilde 1))^[j] z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega,
      templateComp_succ_of_le cTilde quadDeg2 u (Nat.le_add_right 1 j),
      ih (by omega), Function.iterate_succ_apply', templateStepMap_def, unicriticalStepMap_def,
      quadDeg2_apply, hu1 (1 + j) (by omega) (by omega), Complex.quadraticMap_def]

/-- **Asymmetric escape trap (Theorem 3.2 core)**: for $0 < \varepsilon_0, \varepsilon_1 \le
\tfrac{1}{8}$ with $3\sqrt{\varepsilon_1} - \varepsilon_1 + \varepsilon_0 < \tfrac{1}{4}$,
$c_0 = \tfrac{1}{2} - \varepsilon_0$, and $c_1 = \tfrac{1}{4} - \varepsilon_1$, there exist
$\eta' > 0$ and $N_0 \in \mathbb{N}$ such that whenever $\mathrm{dist}(\tilde{c}, (c_0, c_1)) <
\eta'$, $N_1 \ge N_0$, and a template $u : \mathbb{N} \to \mathrm{Fin}\,2$ starts with
$u(0) = 0$, $u(k) = 1$ for $1 \le k \le N_1$, and $u(N_1 + 1) = 0$, we have
$(\tilde{c}, (2, 2)) \notin \mathcal{M}^u$. -/
theorem exists_step_zero_one_one_zero_notMem_fixedTemplateMandelbrot {ε₀ ε₁ c₀ c₁ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 8)
    (hc₀ : c₀ = 1 / 2 - ε₀) (hc₁ : c₁ = 1 / 4 - ε₁)
    (hsmall : 3 * Real.sqrt ε₁ - ε₁ + ε₀ < 1 / 4) :
    ∃ η' > 0, ∃ N₀ : ℕ, ∀ (cTilde : Fin 2 → ℂ) (u : ℕ → Fin 2) (N₁ : ℕ),
      dist cTilde (vec2 ↑c₀ ↑c₁) < η' → N₀ ≤ N₁ →
      u 0 = 0 → (∀ k, 1 ≤ k → k ≤ N₁ → u k = 1) → u (N₁ + 1) = 0 →
      (cTilde, quadDeg2) ∉ fixedTemplateMandelbrot 2 u := by
  have hright : betaParam ε₁ + Real.sqrt ε₁ ≤ alphaParam ε₁ ^ 2 + c₀ := by
    rw [alphaParam_def, betaParam_def, hc₀]
    have hsq : Real.sqrt ε₁ ^ 2 = ε₁ := Real.sq_sqrt hε₁_pos.le
    nlinarith
  obtain ⟨η, hη, δ, hδ, hbasin⟩ :=
    exists_ball_subset_iteratedBasinInf_of_le_real hε₀_pos hε₀_le hε₁_pos hε₁_le hc₀ hc₁
  obtain ⟨τ₀, hτ₀, hcont₀⟩ :=
    Metric.continuousAt_iff.mp (Complex.continuous_quadraticMap ↑c₀).continuousAt (δ / 2)
      (half_pos hδ)
  obtain ⟨η₂, hη₂, N₀, hN₀⟩ :=
    exists_nat_forall_closedBall_iterate_quadraticMap_mem_ball hε₁_pos hε₁_le hc₁ hτ₀
  refine ⟨min (min η (δ / 2)) η₂, lt_min (lt_min hη (half_pos hδ)) hη₂, N₀,
    fun cTilde u N₁ hdist hN₁ _ hu1 huN hmem ↦ ?_⟩
  have hdist_η : dist cTilde (vec2 ↑c₀ ↑c₁) < η :=
    hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdist_δ : dist cTilde (vec2 ↑c₀ ↑c₁) < δ / 2 :=
    hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdist_η₂ : dist cTilde (vec2 ↑c₀ ↑c₁) < η₂ := hdist.trans_le (min_le_right _ _)
  have hc1_mem : cTilde 1 ∈ Metric.closedBall (c₁ : ℂ) η₂ := by
    rw [Metric.mem_closedBall]
    exact ((dist_le_pi_dist cTilde (vec2 ↑c₀ ↑c₁) 1).trans_lt hdist_η₂).le
  have horb1 : templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ∈
      Metric.ball (alphaParam ε₁ : ℂ) τ₀ := by
    rw [show N₁ + 1 = 1 + N₁ by omega, templateComp_one_iter_quadraticMap hu1 le_rfl]
    exact hN₀ (cTilde 1) hc1_mem N₁ hN₁
  let x : ℝ := alphaParam ε₁ ^ 2 + c₀
  have horb2 : templateComp cTilde quadDeg2 u 1 (N₁ + 2) 0 ∈ Metric.ball (x : ℂ) δ := by
    rw [← templateComp_comp cTilde quadDeg2 u (by omega : 1 ≤ N₁ + 1) (Nat.le_succ (N₁ + 1)) 0,
      templateComp_succ_self, templateStepMap_def, unicriticalStepMap_def, quadDeg2_apply,
      huN, Metric.mem_ball]
    have hstep0 : dist (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + cTilde 0)
        (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + ↑c₀) < δ / 2 := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
      exact ((dist_le_pi_dist cTilde (vec2 ↑c₀ ↑c₁) 0).trans_lt hdist_δ)
    have hstep1 : dist (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + ↑c₀) (x : ℂ) < δ / 2 := by
      have hxC : Complex.quadraticMap ↑c₀ ↑(alphaParam ε₁) = (x : ℂ) := by
        rw [Complex.quadraticMap_def]; dsimp only [x]; push_cast; ring
      rw [← hxC]
      exact hcont₀ (Metric.mem_ball.mp horb1)
    calc
      dist (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + cTilde 0) (x : ℂ)
          ≤ dist (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + cTilde 0)
              (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + ↑c₀) +
            dist (templateComp cTilde quadDeg2 u 1 (N₁ + 1) 0 ^ 2 + ↑c₀) (x : ℂ) :=
          dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ
  have hescN2 : templateComp cTilde quadDeg2 u 1 (N₁ + 2) 0 ∈
      iteratedBasinInf cTilde quadDeg2 u (N₁ + 2) :=
    hbasin u cTilde hdist_η (N₁ + 2) x hright horb2
  have hesc1 : (0 : ℂ) ∈ iteratedBasinInf cTilde quadDeg2 u 1 := by
    rw [← preimage_templateComp_iteratedBasinInf (deg := quadDeg2) (fun _ ↦ le_rfl) u
      (by omega : 1 ≤ N₁ + 2)]
    exact hescN2
  have hnot_jul : (0 : ℂ) ∉ iteratedFilledJulia cTilde quadDeg2 u 1 := by
    rw [← compl_iteratedBasinInf (deg := quadDeg2) (fun _ ↦ le_rfl) u 1]
    exact notMem_compl_iff.mpr hesc1
  exact hnot_jul
    (((mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia).mp hmem).2 1)

/-- **Concrete rational parameter witness**: $\varepsilon_0 = \varepsilon_1 = \tfrac{1}{256}$
satisfies all hypotheses of the asymmetric escape trap. -/
theorem exists_concrete_counterexample_params :
    ∃ ε₀ ε₁ c₀ c₁ : ℝ,
      0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 8 ∧
      c₀ = 1 / 2 - ε₀ ∧ c₁ = 1 / 4 - ε₁ ∧
      3 * Real.sqrt ε₁ - ε₁ + ε₀ < 1 / 4 := by
  refine ⟨1 / 256, 1 / 256, 1 / 2 - 1 / 256, 1 / 4 - 1 / 256,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl, ?_⟩
  have hsqrt : Real.sqrt (1 / 256 : ℝ) = 1 / 16 := by
    rw [show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

end Papers.arxiv_2206_03605
