module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Incorporating History and Deviations in Forward--Backward Splitting",
   arXiv:2208.05498 (v2), https://arxiv.org/abs/2208.05498. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relaxation parameter sequences from concave non-decreasing functions

This module formalizes under standard Lean axioms the parametric family of relaxation sequences
`lam n = f n * lam₀` used in the special-case forward--backward splitting algorithms of Sadeghi,
Banert, and Giselsson (*Incorporating History and Deviations in Forward--Backward Splitting*,
`arXiv:2208.05498v2`).

## Main declarations

- `Papers.arxiv_2208_05498.LambdaSeqAssum`: admissibility structure on a domain `S : Set ℝ`
  and function `f : ℝ → ℝ` (`Set.Ici 0 ⊆ interior S`, differentiable on `interior S`, concave and
  non-decreasing on `S`, `f 0 = 1`, `deriv f 0 ∈ [0, 1]`).
- Core concavity consequences: `LambdaSeqAssum.one_le`,
  `LambdaSeqAssum.le_one_add_deriv_zero_mul`, `LambdaSeqAssum.deriv_antitoneOn`,
  `LambdaSeqAssum.sub_succ_le_deriv_zero`, `LambdaSeqAssum.step_ratio_sq_le_one`,
  `LambdaSeqAssum.eq_one_of_deriv_zero_eq_zero`, and
  `LambdaSeqAssum.deriv_zero_eq_zero_of_const_nat`.
- `Papers.arxiv_2208_05498.lambda_assumption_holds_zero` and
  `Papers.arxiv_2208_05498.lambda_assumption_holds_pos`: verification of the step-growth and
  linear upper bounds for `lam n = f n * lam₀` with `ε₁ = 0` in general and `ε₁ > 0` when
  `deriv f 0 < 1`.
- Concrete examples: `lambdaSeqAssum_rpow` (`(1 + x) ^ e` for `e ∈ [0, 1)`, with
  `deriv_rpow_one_add_zero`), `lambdaSeqAssum_rpow_one` and `lambdaSeqAssum_one_add` (`1 + x`, with
  `deriv_one_add_zero` and `eq_zero_of_linear_lambda_bounds` showing `ε₁ = 0` is forced),
  `lambdaSeqAssum_log` (`Real.log (x + 2) / Real.log 2`, with `deriv_log_add_two_zero`),
  `lambdaSeqAssum_const_one` (`1`, with `deriv_const_one_zero`), and
  `erratum_lambda_bounds_eq_counterexample`.

## Source correspondence

Corresponds to Section 5 (`\label{eq:lambda-bounds}`, and `\label{ex:lambda-sequence-examples}`) of
`ms_revision1.tex` (`arXiv:2208.05498v2`).

## Formalization Notes

In `\label{eq:lambda-bounds}` of `ms_revision1.tex` (`arXiv:2208.05498v2`), `=` is written between
`lam n + lam₀ - ε₁ / γ` and `(2 + n) * lam₀ - (n + 1) * (ε₁ / γ)`. For general concave
non-decreasing `f` (witnessed by `erratum_lambda_bounds_eq_counterexample` both at `ε₁ = 0` for
`f = 1` and across all `ε₁ : ℝ` for `f(x) = (1 + x) ^ (1 / 2)`), this holds with `≤` rather than
`=`, which is the inequality proved in `lambda_assumption_holds_zero` and
`lambda_assumption_holds_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2208_05498

open Set

/-- Admissibility assumptions on a real function `f` with domain `S` generating a relaxation
sequence `n ↦ f n * lam₀`. -/
structure LambdaSeqAssum (S : Set ℝ) (f : ℝ → ℝ) : Prop where
  /-- The non-negative half-line lies in the interior of `S`. -/
  ici_subset_interior : Set.Ici (0 : ℝ) ⊆ interior S
  /-- `f` is differentiable on the interior of `S`. -/
  differentiableOn_interior : DifferentiableOn ℝ f (interior S)
  /-- `f` is concave on `S`. -/
  concaveOn : ConcaveOn ℝ S f
  /-- `f` is non-decreasing on `S`. -/
  monotoneOn : MonotoneOn f S
  /-- Normalization at the origin: `f 0 = 1`. -/
  map_zero : f 0 = 1
  /-- Non-negativity of the derivative at `0`. -/
  deriv_zero_nonneg : 0 ≤ deriv f 0
  /-- Upper bound `deriv f 0 ≤ 1` ensuring at most linear growth. -/
  deriv_zero_le_one : deriv f 0 ≤ 1

/-- Unfolding characterization of `LambdaSeqAssum`. -/
theorem lambdaSeqAssum_iff {S : Set ℝ} {f : ℝ → ℝ} :
    LambdaSeqAssum S f ↔
      Set.Ici (0 : ℝ) ⊆ interior S ∧
      DifferentiableOn ℝ f (interior S) ∧
      ConcaveOn ℝ S f ∧
      MonotoneOn f S ∧
      f 0 = 1 ∧
      0 ≤ deriv f 0 ∧
      deriv f 0 ≤ 1 :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

section ConcavityLemmas

variable {S : Set ℝ} {f : ℝ → ℝ}

/-- Every non-negative real belongs to `interior S`. -/
theorem LambdaSeqAssum.mem_interior (hf : LambdaSeqAssum S f) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ interior S :=
  hf.ici_subset_interior hx

/-- Every non-negative real belongs to `S`. -/
theorem LambdaSeqAssum.mem_domain (hf : LambdaSeqAssum S f) {x : ℝ} (hx : 0 ≤ x) : x ∈ S :=
  interior_subset (hf.mem_interior hx)

/-- `0` belongs to `interior S`. -/
theorem LambdaSeqAssum.zero_mem_interior (hf : LambdaSeqAssum S f) : (0 : ℝ) ∈ interior S :=
  hf.mem_interior le_rfl

/-- `0` belongs to `S`. -/
theorem LambdaSeqAssum.zero_mem_domain (hf : LambdaSeqAssum S f) : (0 : ℝ) ∈ S :=
  hf.mem_domain le_rfl

/-- `f` is differentiable at every point of `interior S`. -/
theorem LambdaSeqAssum.differentiableAt_interior (hf : LambdaSeqAssum S f) {x : ℝ}
    (hx : x ∈ interior S) : DifferentiableAt ℝ f x :=
  hf.differentiableOn_interior.differentiableAt (isOpen_interior.mem_nhds hx)

/-- `f` is differentiable at every non-negative real. -/
theorem LambdaSeqAssum.differentiableAt (hf : LambdaSeqAssum S f) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt_interior (hf.mem_interior hx)

/-- `f` is differentiable at `0`. -/
theorem LambdaSeqAssum.differentiableAt_zero (hf : LambdaSeqAssum S f) : DifferentiableAt ℝ f 0 :=
  hf.differentiableAt le_rfl

/-- For every `x ≥ 0`, `1 ≤ f x`. -/
theorem LambdaSeqAssum.one_le (hf : LambdaSeqAssum S f) (x : ℝ) (hx : 0 ≤ x) : 1 ≤ f x := by
  rw [← hf.map_zero]
  exact hf.monotoneOn hf.zero_mem_domain (hf.mem_domain hx) hx

/-- For every `x ≥ 0`, `0 < f x`. -/
theorem LambdaSeqAssum.pos (hf : LambdaSeqAssum S f) (x : ℝ) (hx : 0 ≤ x) : 0 < f x :=
  lt_of_lt_of_le zero_lt_one (hf.one_le x hx)

/-- Concavity upper bound at the origin: `f x ≤ 1 + deriv f 0 * x` for all `x ≥ 0`. -/
theorem LambdaSeqAssum.le_one_add_deriv_zero_mul (hf : LambdaSeqAssum S f) (x : ℝ) (hx : 0 ≤ x) :
    f x ≤ 1 + deriv f 0 * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hf.map_zero]
  · have hslope := hf.concaveOn.slope_le_deriv
      hf.zero_mem_domain (hf.mem_domain hx) hx_pos hf.differentiableAt_zero
    rw [slope_def_field, hf.map_zero, sub_zero, div_le_iff₀ hx_pos] at hslope
    linarith

/-- The derivative `deriv f` is antitone on `interior S`. -/
theorem LambdaSeqAssum.deriv_antitoneOn (hf : LambdaSeqAssum S f) :
    AntitoneOn (deriv f) (interior S) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · rfl
  · exact (hf.concaveOn.deriv_le_slope (interior_subset hx) (interior_subset hy) hxy_lt
      (hf.differentiableAt_interior hy)).trans
      (hf.concaveOn.slope_le_deriv (interior_subset hx) (interior_subset hy) hxy_lt
        (hf.differentiableAt_interior hx))

/-- For every `x ≥ 0`, `deriv f x ≤ deriv f 0`. -/
theorem LambdaSeqAssum.deriv_le_deriv_zero (hf : LambdaSeqAssum S f) (x : ℝ) (hx : 0 ≤ x) :
    deriv f x ≤ deriv f 0 :=
  hf.deriv_antitoneOn hf.zero_mem_interior (hf.mem_interior hx) hx

/-- Unit-step increment bound on `[0, ∞)`: `f (x + 1) - f x ≤ deriv f 0`. -/
theorem LambdaSeqAssum.sub_add_one_le_deriv_zero (hf : LambdaSeqAssum S f) (x : ℝ) (hx : 0 ≤ x) :
    f (x + 1) - f x ≤ deriv f 0 := by
  have hx1 : 0 ≤ x + 1 := by linarith
  have hslope : f (x + 1) - f x ≤ deriv f x := by
    have h := hf.concaveOn.slope_le_deriv
      (hf.mem_domain hx) (hf.mem_domain hx1) (lt_add_one x) (hf.differentiableAt hx)
    simpa [slope_def_field] using h
  exact hslope.trans (hf.deriv_le_deriv_zero x hx)

/-- Unit-step increment bound on `ℕ`: `f (n + 1) - f n ≤ deriv f 0`. -/
theorem LambdaSeqAssum.sub_succ_le_deriv_zero (hf : LambdaSeqAssum S f) (n : ℕ) :
    f ((n : ℝ) + 1) - f n ≤ deriv f 0 :=
  hf.sub_add_one_le_deriv_zero n (Nat.cast_nonneg n)

/-- Unit-step increment bound on `ℕ`: `f (n + 1) - f n ≤ 1`. -/
theorem LambdaSeqAssum.sub_succ_le_one (hf : LambdaSeqAssum S f) (n : ℕ) :
    f ((n : ℝ) + 1) - f n ≤ 1 :=
  (hf.sub_succ_le_deriv_zero n).trans hf.deriv_zero_le_one

/-- Non-negativity of the Section 5 step ratio `(f (n + 1) - 1) / f n`. -/
theorem LambdaSeqAssum.step_ratio_nonneg (hf : LambdaSeqAssum S f) (n : ℕ) :
    0 ≤ (f ((n : ℝ) + 1) - 1) / f n := by
  have hnum : 0 ≤ f ((n : ℝ) + 1) - 1 := by
    linarith [hf.one_le ((n : ℝ) + 1) (by positivity)]
  have hden : 0 < f n := hf.pos n (Nat.cast_nonneg n)
  exact div_nonneg hnum hden.le

/-- Upper bound `(f (n + 1) - 1) / f n ≤ 1` for the Section 5 step ratio. -/
theorem LambdaSeqAssum.step_ratio_le_one (hf : LambdaSeqAssum S f) (n : ℕ) :
    (f ((n : ℝ) + 1) - 1) / f n ≤ 1 := by
  have hden : 0 < f n := hf.pos n (Nat.cast_nonneg n)
  rw [div_le_one hden]
  linarith [hf.sub_succ_le_one n]

/-- Squared step-ratio bound `((f (n + 1) - 1) / f n) ^ 2 ≤ 1`. -/
theorem LambdaSeqAssum.step_ratio_sq_le_one (hf : LambdaSeqAssum S f) (n : ℕ) :
    ((f ((n : ℝ) + 1) - 1) / f n) ^ 2 ≤ 1 := by
  have h0 := hf.step_ratio_nonneg n
  have h1 := hf.step_ratio_le_one n
  nlinarith

/-- If `deriv f 0 = 0`, then `f x = 1` for all `x ≥ 0`. -/
theorem LambdaSeqAssum.eq_one_of_deriv_zero_eq_zero (hf : LambdaSeqAssum S f)
    (hderiv : deriv f 0 = 0) (x : ℝ) (hx : 0 ≤ x) : f x = 1 := by
  have hlo := hf.one_le x hx
  have hhi := hf.le_one_add_deriv_zero_mul x hx
  rw [hderiv, zero_mul, add_zero] at hhi
  exact le_antisymm hhi hlo

/-- If `f n = 1` for all `n : ℕ`, then `deriv f 0 = 0`. -/
theorem LambdaSeqAssum.deriv_zero_eq_zero_of_const_nat (hf : LambdaSeqAssum S f)
    (hconst : ∀ n : ℕ, f n = 1) : deriv f 0 = 0 := by
  have hf1 : f 1 = 1 := by simpa using hconst 1
  have hEq : Set.EqOn f (fun _ ↦ 1) (Set.Icc 0 1) := by
    intro x hx
    have hlo : 1 ≤ f x := hf.one_le x hx.1
    have hhi : f x ≤ 1 := by
      calc
        f x ≤ f 1 := hf.monotoneOn (hf.mem_domain hx.1) (hf.mem_domain zero_le_one) hx.2
        _ = 1 := hf1
    exact le_antisymm hhi hlo
  have hd1 : HasDerivWithinAt f 0 (Set.Icc 0 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr
      hEq (by simp [hf.map_zero])
  have hd2 : HasDerivWithinAt f (deriv f 0) (Set.Icc 0 1) 0 :=
    hf.differentiableAt_zero.hasDerivAt.hasDerivWithinAt
  exact (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hd2 hd1

/-- Equivalence between `deriv f 0 = 0` and constancy of `n ↦ f n` on `ℕ`. -/
theorem LambdaSeqAssum.deriv_zero_eq_zero_iff_const_nat (hf : LambdaSeqAssum S f) :
    deriv f 0 = 0 ↔ ∀ n : ℕ, f n = 1 :=
  ⟨fun h n ↦ hf.eq_one_of_deriv_zero_eq_zero h n (Nat.cast_nonneg n),
   hf.deriv_zero_eq_zero_of_const_nat⟩

end ConcavityLemmas

section LambdaAssumptionHolds

/-- Under `LambdaSeqAssum S f`, the relaxation sequence `lam n = f n * lam₀` satisfies the
constant-step relaxation bounds and parameter growth condition with `ε₁ = 0`. -/
theorem lambda_assumption_holds_zero {S : Set ℝ} {f : ℝ → ℝ} {lam₀ γ : ℝ}
    (hlam₀ : 0 < lam₀) (hγ : 0 < γ) (hf : LambdaSeqAssum S f) :
    let lam : ℕ → ℝ := fun n ↦ f n * lam₀
    (∀ n : ℕ, lam n ≤ lam (n + 1) ∧
      lam (n + 1) ≤ lam n + lam₀ - 0 / γ ∧
      lam (n + 1) ≤ (2 + (n : ℝ)) * lam₀ - ((n : ℝ) + 1) * (0 / γ)) ∧
    (∀ n : ℕ, lam n ≤ lam (n + 1) ∧
      γ * lam (n + 1) - γ * lam n ≤ γ * lam 0 - 0) := by
  intro lam
  have hmono : ∀ n : ℕ, lam n ≤ lam (n + 1) := fun n ↦ by
    have hfn : f n ≤ f ((n : ℝ) + 1) :=
      hf.monotoneOn (hf.mem_domain (Nat.cast_nonneg n))
        (hf.mem_domain (by positivity)) (by linarith)
    simpa [lam, Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right hfn hlam₀.le
  refine ⟨fun n ↦ ⟨hmono n, ?_, ?_⟩, fun n ↦ ⟨hmono n, ?_⟩⟩
  · have hstep : f ((n : ℝ) + 1) - f n ≤ 1 := hf.sub_succ_le_one n
    have hmul := mul_le_mul_of_nonneg_right (show f ((n : ℝ) + 1) ≤ f n + 1 by linarith) hlam₀.le
    dsimp [lam]
    rw [Nat.cast_add, Nat.cast_one, zero_div, sub_zero]
    linarith
  · have hlin : f ((n : ℝ) + 1) ≤ 1 + deriv f 0 * ((n : ℝ) + 1) :=
      hf.le_one_add_deriv_zero_mul ((n : ℝ) + 1) (by positivity)
    have hlin' : f ((n : ℝ) + 1) ≤ 2 + (n : ℝ) := by
      have hmul : deriv f 0 * ((n : ℝ) + 1) ≤ 1 * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hf.deriv_zero_le_one (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hlin' hlam₀.le
    dsimp [lam]
    rw [Nat.cast_add, Nat.cast_one, zero_div, mul_zero, sub_zero]
    exact hmul
  · have hstep : f ((n : ℝ) + 1) - f n ≤ 1 := hf.sub_succ_le_one n
    have hmul : lam (n + 1) - lam n ≤ lam₀ := by
      have h := mul_le_mul_of_nonneg_right (show f ((n : ℝ) + 1) - f n ≤ 1 from hstep) hlam₀.le
      dsimp [lam]
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hγmul := mul_le_mul_of_nonneg_left hmul hγ.le
    have hlam_zero : lam 0 = lam₀ := by simp [lam, hf.map_zero]
    rw [hlam_zero]
    linarith

/-- Under `LambdaSeqAssum S f` with `deriv f 0 < 1`, there exists `ε₁ > 0` witnessing the
constant-step relaxation bounds and parameter growth condition for `lam n = f n * lam₀`. -/
theorem lambda_assumption_holds_pos {S : Set ℝ} {f : ℝ → ℝ} {lam₀ γ : ℝ}
    (hlam₀ : 0 < lam₀) (hγ : 0 < γ) (hf : LambdaSeqAssum S f) (hf' : deriv f 0 < 1) :
    let lam : ℕ → ℝ := fun n ↦ f n * lam₀
    ∃ ε₁ > 0,
      (∀ n : ℕ, lam n ≤ lam (n + 1) ∧
        lam (n + 1) ≤ lam n + lam₀ - ε₁ / γ ∧
        lam (n + 1) ≤ (2 + (n : ℝ)) * lam₀ - ((n : ℝ) + 1) * (ε₁ / γ)) ∧
      (∀ n : ℕ, lam n ≤ lam (n + 1) ∧
        γ * lam (n + 1) - γ * lam n ≤ γ * lam 0 - ε₁) := by
  intro lam
  refine ⟨(1 - deriv f 0) * γ * lam₀, mul_pos (mul_pos (sub_pos.mpr hf') hγ) hlam₀, ?_⟩
  have hdiv : (1 - deriv f 0) * γ * lam₀ / γ = (1 - deriv f 0) * lam₀ := by
    field_simp [hγ.ne']
  have hmono : ∀ n : ℕ, lam n ≤ lam (n + 1) := fun n ↦ by
    have hfn : f n ≤ f ((n : ℝ) + 1) :=
      hf.monotoneOn (hf.mem_domain (Nat.cast_nonneg n))
        (hf.mem_domain (by positivity)) (by linarith)
    simpa [lam, Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right hfn hlam₀.le
  have hstep_bound : ∀ n : ℕ, lam (n + 1) ≤ lam n + lam₀ - (1 - deriv f 0) * γ * lam₀ / γ :=
    fun n ↦ by
      have hstep : f ((n : ℝ) + 1) ≤ f n + deriv f 0 := by
        linarith [hf.sub_succ_le_deriv_zero n]
      have hmul := mul_le_mul_of_nonneg_right hstep hlam₀.le
      dsimp [lam]
      rw [Nat.cast_add, Nat.cast_one, hdiv]
      linarith
  refine ⟨fun n ↦ ⟨hmono n, hstep_bound n, ?_⟩, fun n ↦ ⟨hmono n, ?_⟩⟩
  · have hlin : f ((n : ℝ) + 1) ≤ 1 + deriv f 0 * ((n : ℝ) + 1) :=
      hf.le_one_add_deriv_zero_mul ((n : ℝ) + 1) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hlin hlam₀.le
    dsimp [lam]
    rw [Nat.cast_add, Nat.cast_one, hdiv]
    linarith
  · have hγmul := mul_le_mul_of_nonneg_left (hstep_bound n) hγ.le
    have hmul_div : γ * ((1 - deriv f 0) * γ * lam₀ / γ) = (1 - deriv f 0) * γ * lam₀ := by
      field_simp [hγ.ne']
    have hlam_zero : lam 0 = lam₀ := by simp [lam, hf.map_zero]
    rw [hlam_zero]
    linarith

end LambdaAssumptionHolds

section Examples

/-- Derivative of `t ↦ (1 + t) ^ e` on `(-1, ∞)`. -/
private theorem hasDerivAt_rpow_one_add (e : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ e) (e * (1 + x) ^ (e - 1)) x := by
  have hpos : 0 < 1 + x := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x h1

/-- Value of `deriv (fun t ↦ (1 + t) ^ e) 0`. -/
theorem deriv_rpow_one_add_zero (e : ℝ) :
    deriv (fun t : ℝ ↦ (1 + t) ^ e) 0 = e := by
  simpa using (hasDerivAt_rpow_one_add e (x := 0) (by norm_num)).deriv

/-- Strict derivative bound `deriv (fun t ↦ (1 + t) ^ e) 0 < 1` for `e < 1`. -/
theorem deriv_rpow_one_add_zero_lt_one {e : ℝ} (he₁ : e < 1) :
    deriv (fun t : ℝ ↦ (1 + t) ^ e) 0 < 1 := by
  rw [deriv_rpow_one_add_zero]
  exact he₁

/-- `f x = (1 + x) ^ e` satisfies `LambdaSeqAssum (Set.Ioi (-1))` for every `e ∈ [0, 1]`. -/
theorem lambdaSeqAssum_rpow_of_le {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ 1) :
    LambdaSeqAssum (Set.Ioi (-1 : ℝ)) (fun x : ℝ ↦ (1 + x) ^ e) where
  ici_subset_interior := by
    rw [interior_Ioi]
    intro x hx
    exact lt_of_lt_of_le (by norm_num) hx
  differentiableOn_interior := by
    rw [interior_Ioi]
    intro x hx
    exact (hasDerivAt_rpow_one_add e hx).differentiableAt.differentiableWithinAt
  concaveOn := by
    have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ (1 + x) ^ e) (interior (Set.Ioi (-1 : ℝ))) := by
      rw [interior_Ioi]
      intro x hx
      exact (hasDerivAt_rpow_one_add e hx).differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ e) (Set.Ioi (-1 : ℝ)) := by
      simpa [interior_Ioi] using hdiff.continuousOn
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioi (-1 : ℝ)) hcont hdiff ?_
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_rpow_one_add e hx).deriv, (hasDerivAt_rpow_one_add e hy).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ioi.mp hx]) (by linarith) (by linarith))
      he₀
  monotoneOn := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow (by linarith [Set.mem_Ioi.mp hx]) (by linarith) he₀
  map_zero := by simp
  deriv_zero_nonneg := by
    rw [deriv_rpow_one_add_zero]
    exact he₀
  deriv_zero_le_one := by
    rw [deriv_rpow_one_add_zero]
    exact he₁

/-- `f x = (1 + x) ^ e` satisfies `LambdaSeqAssum (Set.Ioi (-1))` for every `e ∈ [0, 1)`. -/
theorem lambdaSeqAssum_rpow {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e < 1) :
    LambdaSeqAssum (Set.Ioi (-1 : ℝ)) (fun x : ℝ ↦ (1 + x) ^ e) :=
  lambdaSeqAssum_rpow_of_le he₀ he₁.le

/-- `f x = (1 + x) ^ (1 : ℝ)` satisfies `LambdaSeqAssum (Set.Ioi (-1))`. -/
theorem lambdaSeqAssum_rpow_one :
    LambdaSeqAssum (Set.Ioi (-1 : ℝ)) (fun x : ℝ ↦ (1 + x) ^ (1 : ℝ)) :=
  lambdaSeqAssum_rpow_of_le zero_le_one le_rfl

/-- Value of `deriv (fun x : ℝ ↦ 1 + x) 0`. -/
theorem deriv_one_add_zero : deriv (fun x : ℝ ↦ 1 + x) 0 = 1 := by
  simp

/-- `f x = 1 + x` satisfies `LambdaSeqAssum Set.univ`. -/
theorem lambdaSeqAssum_one_add : LambdaSeqAssum Set.univ (fun x : ℝ ↦ 1 + x) where
  ici_subset_interior := by simp
  differentiableOn_interior := by
    rw [interior_univ]
    exact fun x _ ↦ ((hasDerivAt_id x).const_add 1).differentiableAt.differentiableWithinAt
  concaveOn := by
    have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ 1 + x) (interior Set.univ) := by
      rw [interior_univ]
      exact fun x _ ↦ ((hasDerivAt_id x).const_add 1).differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 + x) Set.univ := by
      simpa [interior_univ] using hdiff.continuousOn
    refine AntitoneOn.concaveOn_of_deriv convex_univ hcont hdiff ?_
    intro x _ y _ _
    have hdx : deriv (fun t : ℝ ↦ 1 + t) x = 1 := ((hasDerivAt_id x).const_add 1).deriv
    have hdy : deriv (fun t : ℝ ↦ 1 + t) y = 1 := ((hasDerivAt_id y).const_add 1).deriv
    rw [hdx, hdy]
  monotoneOn := fun _ _ _ _ hxy ↦ by linarith
  map_zero := by simp
  deriv_zero_nonneg := by
    rw [deriv_one_add_zero]
    exact zero_le_one
  deriv_zero_le_one := by
    rw [deriv_one_add_zero]

/-- For the linear choice `f x = 1 + x`, the relaxation bounds force `ε₁ = 0`. -/
theorem eq_zero_of_linear_lambda_bounds {lam₀ γ ε₁ : ℝ} (hγ : 0 < γ) (hε₁ : 0 ≤ ε₁)
    (hbounds : let lam : ℕ → ℝ := fun n ↦ (1 + (n : ℝ)) * lam₀
      ∀ n : ℕ, lam n ≤ lam (n + 1) ∧ lam (n + 1) ≤ lam n + lam₀ - ε₁ / γ ∧
        lam (n + 1) ≤ (2 + (n : ℝ)) * lam₀ - ((n : ℝ) + 1) * (ε₁ / γ)) :
    ε₁ = 0 := by
  have h0 := (hbounds 0).2.1
  dsimp at h0
  norm_num at h0
  have hdiv : ε₁ / γ ≤ 0 := by linarith
  have hle : ε₁ ≤ 0 := (div_le_iff₀ hγ).mp hdiv |>.trans_eq (zero_mul γ)
  exact le_antisymm hle hε₁

/-- For the linear choice `f x = 1 + x`, the parameter condition `γ * lam (n + 1) - γ * lam n ≤
γ * lam 0 - ε₁` forces `ε₁ = 0`. -/
theorem eq_zero_of_linear_lambda_param {lam₀ γ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hparam : let lam : ℕ → ℝ := fun n ↦ (1 + (n : ℝ)) * lam₀
      ∀ n : ℕ, lam n ≤ lam (n + 1) ∧ γ * lam (n + 1) - γ * lam n ≤ γ * lam 0 - ε₁) :
    ε₁ = 0 := by
  have h0 := (hparam 0).2
  dsimp at h0
  norm_num at h0
  linarith

private theorem one_lt_two_mul_log_two : 1 < 2 * Real.log 2 := by
  have hexp : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
    have h := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    have hneg : (-1 / 2 : ℝ) = -(1 / 2) := by ring
    rw [hneg, Real.exp_neg] at h
    linarith
  have hexp_lt : Real.exp (1 / 2) < 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
    have hmul := mul_lt_mul_of_pos_left hexp hpos
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_lt
  linarith

private theorem hasDerivAt_log_add_two {x : ℝ} (hx : -2 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t + 2) / Real.log 2) ((x + 2)⁻¹ / Real.log 2) x := by
  have hne : x + 2 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 2) 1 x := (hasDerivAt_id x).add_const 2
  simpa using ((Real.hasDerivAt_log hne).comp x h1).div_const (Real.log 2)

/-- Value of `deriv (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2) 0`. -/
theorem deriv_log_add_two_zero :
    deriv (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2) 0 = (2 * Real.log 2)⁻¹ := by
  have h := (hasDerivAt_log_add_two (x := 0) (by norm_num)).deriv
  rw [zero_add, div_eq_mul_inv] at h
  rw [h, ← mul_inv, mul_comm]

/-- Strict derivative bound `deriv (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2) 0 < 1`. -/
theorem deriv_log_add_two_zero_lt_one :
    deriv (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2) 0 < 1 := by
  rw [deriv_log_add_two_zero]
  exact inv_lt_one_of_one_lt₀ one_lt_two_mul_log_two

/-- `f x = Real.log (x + 2) / Real.log 2` satisfies `LambdaSeqAssum (Set.Ioi (-2))`. -/
theorem lambdaSeqAssum_log :
    LambdaSeqAssum (Set.Ioi (-2 : ℝ)) (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2) where
  ici_subset_interior := by
    rw [interior_Ioi]
    intro x hx
    exact lt_of_lt_of_le (by norm_num) hx
  differentiableOn_interior := by
    rw [interior_Ioi]
    intro x hx
    exact (hasDerivAt_log_add_two hx).differentiableAt.differentiableWithinAt
  concaveOn := by
    have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2)
        (interior (Set.Ioi (-2 : ℝ))) := by
      rw [interior_Ioi]
      intro x hx
      exact (hasDerivAt_log_add_two hx).differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (x + 2) / Real.log 2) (Set.Ioi (-2 : ℝ)) := by
      simpa [interior_Ioi] using hdiff.continuousOn
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioi (-2 : ℝ)) hcont hdiff ?_
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hasDerivAt_log_add_two hx).deriv, (hasDerivAt_log_add_two hy).deriv]
    exact div_le_div_of_nonneg_right
      (inv_anti₀ (by linarith [Set.mem_Ioi.mp hx]) (by linarith))
      (Real.log_pos one_lt_two).le
  monotoneOn := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith [Set.mem_Ioi.mp hx]) (by linarith))
      (Real.log_pos one_lt_two).le
  map_zero := by
    have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp [hne]
  deriv_zero_nonneg := by
    rw [deriv_log_add_two_zero]
    have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  deriv_zero_le_one := deriv_log_add_two_zero_lt_one.le

/-- Value of `deriv (fun _ : ℝ ↦ (1 : ℝ)) 0`. -/
theorem deriv_const_one_zero : deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 = 0 :=
  deriv_const (0 : ℝ) (1 : ℝ)

/-- Strict derivative bound `deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 < 1`. -/
theorem deriv_const_one_zero_lt_one : deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 < 1 := by
  rw [deriv_const_one_zero]
  exact zero_lt_one

/-- `f _ = 1` satisfies `LambdaSeqAssum Set.univ`. -/
theorem lambdaSeqAssum_const_one : LambdaSeqAssum Set.univ (fun _ : ℝ ↦ (1 : ℝ)) where
  ici_subset_interior := by simp
  differentiableOn_interior := by
    rw [interior_univ]
    exact differentiableOn_const 1
  concaveOn := concaveOn_const (1 : ℝ) convex_univ
  monotoneOn := monotoneOn_const
  map_zero := rfl
  deriv_zero_nonneg := by rw [deriv_const_one_zero]
  deriv_zero_le_one := deriv_const_one_zero_lt_one.le

/-- Counterexample showing why the right-hand relation in `\label{eq:lambda-bounds}` holds with `≤`
rather than `=`: (1) for `f = 1`, `lam₀ = 1`, `γ = 1`, and `ε₁ = 0`, equality fails at `n = 1`; and
(2) for `f x = (1 + x) ^ (1 / 2)` (`deriv f 0 = 1 / 2 < 1`), `lam₀ = 1`, `γ = 1`, no `ε₁ : ℝ`
makes `lam n + lam₀ - ε₁ / γ = (2 + n) * lam₀ - (n + 1) * (ε₁ / γ)` hold for all `n : ℕ`. -/
theorem erratum_lambda_bounds_eq_counterexample :
    (LambdaSeqAssum Set.univ (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ((1 : ℝ) * 1 + 1 - 0 / 1 ≠ (2 + ((1 : ℕ) : ℝ)) * 1 - (((1 : ℕ) : ℝ) + 1) * (0 / 1))) ∧
    (LambdaSeqAssum (Set.Ioi (-1 : ℝ)) (fun x : ℝ ↦ (1 + x) ^ (1 / 2 : ℝ)) ∧
      deriv (fun x : ℝ ↦ (1 + x) ^ (1 / 2 : ℝ)) 0 < 1 ∧
      ¬ ∃ ε₁ : ℝ, ∀ n : ℕ,
        (1 + (n : ℝ)) ^ (1 / 2 : ℝ) * 1 + 1 - ε₁ / 1 =
          (2 + (n : ℝ)) * 1 - ((n : ℝ) + 1) * (ε₁ / 1)) := by
  refine ⟨⟨lambdaSeqAssum_const_one, by norm_num⟩,
    ⟨lambdaSeqAssum_rpow (by norm_num) (by norm_num),
      deriv_rpow_one_add_zero_lt_one (by norm_num), ?_⟩⟩
  rintro ⟨ε₁, h_eq⟩
  have h4 : (1 + ((3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (1 + ((3 : ℕ) : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast 2 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have hε₁ : ε₁ = 2 / 3 := by
    have h3 := h_eq 3
    rw [h4] at h3
    push_cast at h3
    linarith
  have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) = 4 / 3 := by
    have h1 := h_eq 1
    rw [hε₁, show (1 + ((1 : ℕ) : ℝ)) = 2 by norm_num] at h1
    push_cast at h1
    linarith
  have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
    norm_num
  rw [h2] at hsq
  norm_num at hsq

end Examples

end Papers.arxiv_2208_05498
