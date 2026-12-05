module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Descartes's "Rule of
   Signs'' and Poincar\'e's Positivstellensatz", arXiv:2209.15599,
   https://arxiv.org/abs/2209.15599. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Trigonometric Identities and Conjugate-Root Multipliers for Poincaré's Positivstellensatz

This module formalizes the trigonometric polynomial identity from Appendix A and the angle-order
multiplier construction from Section 2 of Melvyn B. Nathanson,
*Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz* (`arXiv:2209.15599`).

Given a complex conjugate root pair `α ± γ i` with `α > 0` and `γ ≠ 0`, we set
`β = √(α ^ 2 + γ ^ 2) > α`, `φ = arccos (α / β) ∈ (0, π / 2)`, and `n = ⌈π / φ⌉ - 1 ≥ 2`, so that
`n φ < π ≤ (n + 1) φ < 3 π / 2`. The polynomial
`g(X) = ∑_{k=0}^{n-1} β^{n-1-k} sin((k + 1) φ) X^k` has nonnegative (strictly positive on degrees
`< n`) coefficients, and its product with `f(X) = X ^ 2 - 2 α X + (α ^ 2 + γ ^ 2)` equals
`β^{n+1} sin φ - β sin((n + 1) φ) X^n + sin(n φ) X^{n+1}`, which again has nonnegative
coefficients.

## Main declarations

* `Papers.«arxiv-2209.15599».trigIdentity_aux_mid`,
  `Papers.«arxiv-2209.15599».trigIdentity_aux_two`,
  `Papers.«arxiv-2209.15599».trigIdentity_aux_last`: sine recurrence identities.
* `Papers.«arxiv-2209.15599».poincareQuadratic`,
  `Papers.«arxiv-2209.15599».poincareMultiplier`,
  `Papers.«arxiv-2209.15599».poincare_trigIdentity`: Poincaré's trigonometric polynomial identity.
* `Papers.«arxiv-2209.15599».poincareRadius`, `Papers.«arxiv-2209.15599».poincareAngle`,
  `Papers.«arxiv-2209.15599».poincareOrder`, `Papers.«arxiv-2209.15599».rootPairQuadratic`,
  `Papers.«arxiv-2209.15599».rootPairMultiplier`: parameters and multiplier polynomial for a
  right-half-plane complex conjugate root pair.
* `Papers.«arxiv-2209.15599».coeff_rootPairMultiplier_nonneg`,
  `Papers.«arxiv-2209.15599».coeff_rootPairQuadratic_mul_rootPairMultiplier_nonneg`: nonnegativity
  of coefficients of `g` and `f * g`.

## Source correspondence

* `main.tex` (`arXiv:2209.15599`):
  - `\label{Poincare:trig-1}`: `trigIdentity_aux_mid`.
  - `\label{Poincare:trig-2}`: `trigIdentity_aux_two`.
  - `\label{Poincare:trig-3}`: `trigIdentity_aux_last`.
  - `\label{Poincare:lemma:trigIdentity}`: `poincare_trigIdentity`.
  - Section 2 (`\label{Poincare:theorem:no-p}` setup): `poincareRadius`, `poincareAngle`,
    `poincareOrder`, `rootPairQuadratic`, `rootPairMultiplier`, `coeff_rootPairMultiplier_nonneg`,
    `coeff_rootPairQuadratic_mul_rootPairMultiplier_nonneg`.
-/

@[expose] public section

namespace Papers.arxiv_2209_15599

open Polynomial Real

section TrigIdentities

/-- Sine addition-subtraction identity `sin((k + 1) φ) + sin((k - 1) φ) = 2 sin(k φ) cos φ`
for `k ≥ 1`. -/
theorem trigIdentity_aux_mid {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) :
    Real.sin ((k + 1 : ℕ) * φ) + Real.sin ((k - 1 : ℕ) * φ) =
      2 * Real.sin (k * φ) * Real.cos φ := by
  have h1 : ((k + 1 : ℕ) : ℝ) * φ = (k : ℝ) * φ + φ := by push_cast; ring
  have h2 : ((k - 1 : ℕ) : ℝ) * φ = (k : ℝ) * φ - φ := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- Double-angle sine identity `sin(2 φ) = 2 sin φ cos φ`. -/
theorem trigIdentity_aux_two (φ : ℝ) :
    Real.sin ((2 : ℕ) * φ) = 2 * Real.sin φ * Real.cos φ := by
  have h : ((2 : ℕ) : ℝ) * φ = 2 * φ := by norm_num
  rw [h, Real.sin_two_mul]

/-- End-step sine recurrence `sin((n + 1) φ) = 2 sin(n φ) cos φ - sin((n - 1) φ)` for `n ≥ 1`. -/
theorem trigIdentity_aux_last {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    Real.sin ((n + 1 : ℕ) * φ) =
      2 * Real.sin (n * φ) * Real.cos φ - Real.sin ((n - 1 : ℕ) * φ) := by
  linarith [trigIdentity_aux_mid hn φ]

/-- The real quadratic polynomial `X ^ 2 - (2 β cos φ) X + β ^ 2`. -/
noncomputable def poincareQuadratic (β φ : ℝ) : ℝ[X] :=
  X ^ 2 - C (2 * β * Real.cos φ) * X + C (β ^ 2)

/-- Unfolding equation for `poincareQuadratic`. -/
theorem poincareQuadratic_def (β φ : ℝ) :
    poincareQuadratic β φ = X ^ 2 - C (2 * β * Real.cos φ) * X + C (β ^ 2) := rfl

/-- Poincaré's trigonometric multiplier polynomial
`∑_{k=0}^{n-1} β^{n - 1 - k} sin((k + 1) φ) X^k`. -/
noncomputable def poincareMultiplier (n : ℕ) (β φ : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range n, monomial k (β ^ (n - 1 - k) * Real.sin ((k + 1 : ℕ) * φ))

/-- Unfolding equation for `poincareMultiplier`. -/
theorem poincareMultiplier_def (n : ℕ) (β φ : ℝ) :
    poincareMultiplier n β φ =
      ∑ k ∈ Finset.range n, monomial k (β ^ (n - 1 - k) * Real.sin ((k + 1 : ℕ) * φ)) := rfl

/-- At `n = 0`, `poincareMultiplier` vanishes. -/
@[simp]
theorem poincareMultiplier_zero (β φ : ℝ) : poincareMultiplier 0 β φ = 0 := by
  simp [poincareMultiplier]

/-- Step recurrence `poincareMultiplier (n + 1) β φ = C β * poincareMultiplier n β φ +
monomial n (sin((n + 1) φ))`. -/
theorem poincareMultiplier_succ (n : ℕ) (β φ : ℝ) :
    poincareMultiplier (n + 1) β φ =
      C β * poincareMultiplier n β φ + monomial n (Real.sin ((n + 1 : ℕ) * φ)) := by
  rw [poincareMultiplier_def, Finset.sum_range_succ, poincareMultiplier_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [C_mul_monomial, Nat.add_sub_cancel, hexp, pow_succ', mul_assoc]
  · simp

/-- The `k`-th coefficient of `poincareMultiplier n β φ`. -/
theorem coeff_poincareMultiplier (n : ℕ) (β φ : ℝ) (k : ℕ) :
    (poincareMultiplier n β φ).coeff k =
      if k < n then β ^ (n - 1 - k) * Real.sin ((k + 1 : ℕ) * φ) else 0 := by
  rw [poincareMultiplier_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro b _ hbk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hbk
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb_lt : b < n := Finset.mem_range.mp hb
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hb_lt) hk

/-- When `1 ≤ n` and `sin(n φ) ≠ 0`, `poincareMultiplier n β φ` is nonzero. -/
theorem poincareMultiplier_ne_zero {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {φ : ℝ}
    (hsin : Real.sin (n * φ) ≠ 0) :
    poincareMultiplier n β φ ≠ 0 := by
  intro hzero
  have hc := congrArg (fun P : ℝ[X] ↦ P.coeff (n - 1)) hzero
  have hlt : n - 1 < n := by omega
  rw [coeff_zero, coeff_poincareMultiplier, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
    Nat.sub_self, pow_zero, one_mul, Nat.sub_add_cancel hn] at hc
  exact hsin hc

/-- **Poincaré's trigonometric polynomial identity** (`\label{Poincare:lemma:trigIdentity}`):
`(X^2 - 2 β cos φ X + β^2) * ∑_{k=0}^{n-1} β^{n-1-k} sin((k + 1) φ) X^k =
β^{n+1} sin φ - β sin((n + 1) φ) X^n + sin(n φ) X^{n+1}`. -/
theorem poincare_trigIdentity (n : ℕ) (β φ : ℝ) :
    poincareQuadratic β φ * poincareMultiplier n β φ =
      C (β ^ (n + 1) * Real.sin φ) - monomial n (β * Real.sin ((n + 1 : ℕ) * φ)) +
        monomial (n + 1) (Real.sin (n * φ)) := by
  induction n with
  | zero =>
    simp [poincareMultiplier_zero]
  | succ n ih =>
    rw [poincareMultiplier_succ, mul_add]
    have h1 : poincareQuadratic β φ * (C β * poincareMultiplier n β φ) =
        C β * (poincareQuadratic β φ * poincareMultiplier n β φ) := by ring
    rw [h1, ih]
    have hstep : poincareQuadratic β φ * monomial n (Real.sin ((n + 1 : ℕ) * φ)) =
        monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) -
          monomial (n + 1) (2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ)) +
            monomial n (β ^ 2 * Real.sin ((n + 1 : ℕ) * φ)) := by
      rw [poincareQuadratic_def]
      have hx2 : X ^ 2 * monomial n (Real.sin ((n + 1 : ℕ) * φ)) =
          monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) := by
        rw [sq, mul_assoc, X_mul_monomial, X_mul_monomial]
      have hx1 : C (2 * β * Real.cos φ) * X * monomial n (Real.sin ((n + 1 : ℕ) * φ)) =
          monomial (n + 1) (2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ)) := by
        rw [mul_assoc, X_mul_monomial, C_mul_monomial]
      have hx0 : C (β ^ 2) * monomial n (Real.sin ((n + 1 : ℕ) * φ)) =
          monomial n (β ^ 2 * Real.sin ((n + 1 : ℕ) * φ)) := by
        rw [C_mul_monomial]
      calc
        (X ^ 2 - C (2 * β * Real.cos φ) * X + C (β ^ 2)) *
            monomial n (Real.sin ((n + 1 : ℕ) * φ))
          = X ^ 2 * monomial n (Real.sin ((n + 1 : ℕ) * φ)) -
              C (2 * β * Real.cos φ) * X * monomial n (Real.sin ((n + 1 : ℕ) * φ)) +
                C (β ^ 2) * monomial n (Real.sin ((n + 1 : ℕ) * φ)) := by ring
        _ = monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) -
              monomial (n + 1) (2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ)) +
                monomial n (β ^ 2 * Real.sin ((n + 1 : ℕ) * φ)) := by rw [hx2, hx1, hx0]
    rw [hstep, mul_add, mul_sub, ← C_mul, C_mul_monomial, C_mul_monomial]
    have hsin_rec :
        β * Real.sin (n * φ) - 2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ) =
          -(β * Real.sin ((n + 1 + 1 : ℕ) * φ)) := by
      have hmid := trigIdentity_aux_mid (k := n + 1) (by omega) φ
      rw [Nat.add_sub_cancel] at hmid
      have hmid' :
          β * (Real.sin ((n + 1 + 1 : ℕ) * φ) + Real.sin (n * φ)) =
            β * (2 * Real.sin ((n + 1 : ℕ) * φ) * Real.cos φ) :=
        congrArg (β * ·) hmid
      linarith
    have hpow1 : β * (β ^ (n + 1) * Real.sin φ) = β ^ (n + 1 + 1) * Real.sin φ := by
      rw [pow_succ' β (n + 1), mul_assoc]
    have hpow2 : β * (β * Real.sin ((n + 1 : ℕ) * φ)) = β ^ 2 * Real.sin ((n + 1 : ℕ) * φ) := by
      ring
    rw [hpow1, hpow2]
    calc
      C (β ^ (n + 1 + 1) * Real.sin φ) - monomial n (β ^ 2 * Real.sin ((n + 1 : ℕ) * φ)) +
          monomial (n + 1) (β * Real.sin (n * φ)) +
        (monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) -
          monomial (n + 1) (2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ)) +
            monomial n (β ^ 2 * Real.sin ((n + 1 : ℕ) * φ)))
        = C (β ^ (n + 1 + 1) * Real.sin φ) +
            (monomial (n + 1) (β * Real.sin (n * φ)) -
              monomial (n + 1) (2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ))) +
            monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) := by ring
      _ = C (β ^ (n + 1 + 1) * Real.sin φ) +
            monomial (n + 1) (β * Real.sin (n * φ) -
              2 * β * Real.cos φ * Real.sin ((n + 1 : ℕ) * φ)) +
            monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) := by rw [← monomial_sub]
      _ = C (β ^ (n + 1 + 1) * Real.sin φ) +
            monomial (n + 1) (-(β * Real.sin ((n + 1 + 1 : ℕ) * φ))) +
            monomial (n + 2) (Real.sin ((n + 1 : ℕ) * φ)) := by rw [hsin_rec]
      _ = C (β ^ (n + 1 + 1) * Real.sin φ) -
            monomial (n + 1) (β * Real.sin ((n + 1 + 1 : ℕ) * φ)) +
            monomial (n + 1 + 1) (Real.sin ((n + 1 : ℕ) * φ)) := by
          rw [monomial_neg, ← sub_eq_add_neg]

end TrigIdentities

section RootPairMultiplier

/-- Modulus `β = √(α ^ 2 + γ ^ 2)` of a complex root `α + γ i`. -/
noncomputable def poincareRadius (α γ : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 + γ ^ 2)

/-- Unfolding equation for `poincareRadius`. -/
theorem poincareRadius_def (α γ : ℝ) :
    poincareRadius α γ = Real.sqrt (α ^ 2 + γ ^ 2) := rfl

/-- Argument `φ = arccos (α / √(α ^ 2 + γ ^ 2))` of a right-half-plane root `α + γ i`. -/
noncomputable def poincareAngle (α γ : ℝ) : ℝ :=
  Real.arccos (α / poincareRadius α γ)

/-- Unfolding equation for `poincareAngle`. -/
theorem poincareAngle_def (α γ : ℝ) :
    poincareAngle α γ = Real.arccos (α / poincareRadius α γ) := rfl

/-- Integer order `n = ⌈π / φ⌉ - 1` satisfying `n φ < π ≤ (n + 1) φ < 3 π / 2`. -/
noncomputable def poincareOrder (α γ : ℝ) : ℕ :=
  Nat.ceil (Real.pi / poincareAngle α γ) - 1

/-- Unfolding equation for `poincareOrder`. -/
theorem poincareOrder_def (α γ : ℝ) :
    poincareOrder α γ = Nat.ceil (Real.pi / poincareAngle α γ) - 1 := rfl

/-- Real quadratic factor `X ^ 2 - 2 α X + (α ^ 2 + γ ^ 2)` associated with `α ± γ i`. -/
noncomputable def rootPairQuadratic (α γ : ℝ) : ℝ[X] :=
  X ^ 2 - C (2 * α) * X + C (α ^ 2 + γ ^ 2)

/-- Unfolding equation for `rootPairQuadratic`. -/
theorem rootPairQuadratic_def (α γ : ℝ) :
    rootPairQuadratic α γ = X ^ 2 - C (2 * α) * X + C (α ^ 2 + γ ^ 2) := rfl

/-- Poincaré's multiplier polynomial `g_λ(X)` for a root `α + γ i` with `α > 0` and `γ ≠ 0`. -/
noncomputable def rootPairMultiplier (α γ : ℝ) : ℝ[X] :=
  poincareMultiplier (poincareOrder α γ) (poincareRadius α γ) (poincareAngle α γ)

/-- Unfolding equation for `rootPairMultiplier`. -/
theorem rootPairMultiplier_def (α γ : ℝ) :
    rootPairMultiplier α γ =
      poincareMultiplier (poincareOrder α γ) (poincareRadius α γ) (poincareAngle α γ) := rfl

/-- When `γ ≠ 0`, `α < poincareRadius α γ`. -/
theorem alpha_lt_poincareRadius (α : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    α < poincareRadius α γ := by
  have hsq : α ^ 2 < α ^ 2 + γ ^ 2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero hγ)
  calc
    α ≤ |α| := le_abs_self α
    _ = Real.sqrt (α ^ 2) := (Real.sqrt_sq_eq_abs α).symm
    _ < Real.sqrt (α ^ 2 + γ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg α) hsq

/-- When `γ ≠ 0`, `0 < poincareRadius α γ`. -/
theorem poincareRadius_pos (α : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    0 < poincareRadius α γ :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_ne_zero hγ))

/-- The square of `poincareRadius α γ` equals `α ^ 2 + γ ^ 2`. -/
theorem poincareRadius_sq (α γ : ℝ) :
    poincareRadius α γ ^ 2 = α ^ 2 + γ ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg α) (sq_nonneg γ))

/-- For `0 < α` and `γ ≠ 0`, the ratio `α / poincareRadius α γ` lies strictly in `(0, 1)`. -/
theorem div_poincareRadius_mem_Ioo {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    0 < α / poincareRadius α γ ∧ α / poincareRadius α γ < 1 := by
  have hβ := poincareRadius_pos α hγ
  exact ⟨div_pos hα hβ, (div_lt_one hβ).mpr (alpha_lt_poincareRadius α hγ)⟩

/-- For `0 < α` and `γ ≠ 0`, `0 < poincareAngle α γ` and `poincareAngle α γ < π / 2`. -/
theorem poincareAngle_pos_and_lt_half_pi {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    0 < poincareAngle α γ ∧ poincareAngle α γ < Real.pi / 2 := by
  obtain ⟨hpos, hlt1⟩ := div_poincareRadius_mem_Ioo hα hγ
  refine ⟨?_, ?_⟩
  · rw [poincareAngle, Real.arccos_pos]
    exact hlt1
  · rw [poincareAngle, Real.arccos_lt_pi_div_two]
    exact hpos

/-- For `0 < α` and `γ ≠ 0`, `cos (poincareAngle α γ) = α / poincareRadius α γ`. -/
theorem cos_poincareAngle {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    Real.cos (poincareAngle α γ) = α / poincareRadius α γ := by
  obtain ⟨hpos, hlt1⟩ := div_poincareRadius_mem_Ioo hα hγ
  exact Real.cos_arccos (by linarith) hlt1.le

/-- For `0 < α` and `γ ≠ 0`, `2 ≤ poincareOrder α γ`. -/
theorem two_le_poincareOrder {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    2 ≤ poincareOrder α γ := by
  obtain ⟨hφ_pos, hφ_lt⟩ := poincareAngle_pos_and_lt_half_pi hα hγ
  have hgt2 : 2 < Real.pi / poincareAngle α γ := by
    rw [lt_div_iff₀ hφ_pos]
    linarith
  have hceil : 3 ≤ Nat.ceil (Real.pi / poincareAngle α γ) := by
    by_contra hlt
    push Not at hlt
    have hle2 : Nat.ceil (Real.pi / poincareAngle α γ) ≤ 2 := by omega
    have hle_real : Real.pi / poincareAngle α γ ≤ (2 : ℕ) :=
      (Nat.ceil_le).mp hle2
    norm_num at hle_real
    linarith
  rw [poincareOrder]
  omega

/-- The order `n = poincareOrder α γ` satisfies `n φ < π ≤ (n + 1) φ < 3 π / 2`. -/
theorem poincareOrder_mul_angle_bounds {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    (poincareOrder α γ : ℝ) * poincareAngle α γ < Real.pi ∧
      Real.pi ≤ ((poincareOrder α γ + 1 : ℕ) : ℝ) * poincareAngle α γ ∧
      ((poincareOrder α γ + 1 : ℕ) : ℝ) * poincareAngle α γ < 3 * Real.pi / 2 := by
  obtain ⟨hφ_pos, hφ_lt⟩ := poincareAngle_pos_and_lt_half_pi hα hγ
  have hn2 := two_le_poincareOrder hα hγ
  set c := Nat.ceil (Real.pi / poincareAngle α γ)
  have hc_eq : poincareOrder α γ + 1 = c := by
    rw [poincareOrder]
    have h3 : 3 ≤ c := by
      by_contra hlt
      push Not at hlt
      have hle2 : c ≤ 2 := by omega
      have hle_real : Real.pi / poincareAngle α γ ≤ (2 : ℕ) := (Nat.ceil_le).mp hle2
      norm_num at hle_real
      have hgt2 : 2 * poincareAngle α γ < Real.pi := by linarith
      exact absurd ((div_le_iff₀ hφ_pos).mp hle_real) (not_le_of_gt hgt2)
    omega
  have hn_lt_c : poincareOrder α γ < c := by omega
  have hlt_div : (poincareOrder α γ : ℝ) < Real.pi / poincareAngle α γ := by
    by_contra hge
    push Not at hge
    have hceil_le : c ≤ poincareOrder α γ := Nat.ceil_le.mpr hge
    omega
  have hnφ_lt : (poincareOrder α γ : ℝ) * poincareAngle α γ < Real.pi :=
    (lt_div_iff₀ hφ_pos).mp hlt_div
  have hdiv_le : Real.pi / poincareAngle α γ ≤ (c : ℝ) := Nat.le_ceil _
  have hpi_le : Real.pi ≤ ((poincareOrder α γ + 1 : ℕ) : ℝ) * poincareAngle α γ := by
    rw [hc_eq]
    exact (div_le_iff₀ hφ_pos).mp hdiv_le
  have hupper : ((poincareOrder α γ + 1 : ℕ) : ℝ) * poincareAngle α γ < 3 * Real.pi / 2 := by
    push_cast
    linarith
  exact ⟨hnφ_lt, hpi_le, hupper⟩

/-- For `1 ≤ k ≤ poincareOrder α γ`, `0 < sin (k * poincareAngle α γ)`. -/
theorem sin_mul_poincareAngle_pos {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ poincareOrder α γ) :
    0 < Real.sin ((k : ℝ) * poincareAngle α γ) := by
  obtain ⟨hφ_pos, _⟩ := poincareAngle_pos_and_lt_half_pi hα hγ
  obtain ⟨hnφ_lt, _, _⟩ := poincareOrder_mul_angle_bounds hα hγ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ (poincareOrder α γ : ℝ) := Nat.cast_le.mpr hkn
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos hφ_pos) ?_
  calc
    (k : ℝ) * poincareAngle α γ ≤ (poincareOrder α γ : ℝ) * poincareAngle α γ :=
      mul_le_mul_of_nonneg_right hk_le hφ_pos.le
    _ < Real.pi := hnφ_lt

/-- At `n + 1`, `sin ((poincareOrder α γ + 1) * poincareAngle α γ) ≤ 0`. -/
theorem sin_succ_poincareOrder_mul_angle_nonpos {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    Real.sin (((poincareOrder α γ + 1 : ℕ) : ℝ) * poincareAngle α γ) ≤ 0 := by
  obtain ⟨_, hpi_le, hupper⟩ := poincareOrder_mul_angle_bounds hα hγ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hshift := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (x := ((poincareOrder α γ + 1 : ℕ) : ℝ) * poincareAngle α γ - 2 * Real.pi)
    (by linarith) (by linarith)
  simpa [Real.sin_sub_two_pi] using hshift

/-- Rewrites `rootPairQuadratic α γ` as `poincareQuadratic (poincareRadius α γ)
(poincareAngle α γ)`. -/
theorem rootPairQuadratic_eq_poincareQuadratic {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    rootPairQuadratic α γ = poincareQuadratic (poincareRadius α γ) (poincareAngle α γ) := by
  have hβ := poincareRadius_pos α hγ
  rw [rootPairQuadratic, poincareQuadratic_def, poincareRadius_sq, cos_poincareAngle hα hγ]
  have h2α : 2 * poincareRadius α γ * (α / poincareRadius α γ) = 2 * α := by
    field_simp [hβ.ne']
  rw [h2α]

/-- `rootPairMultiplier α γ` is nonzero when `0 < α` and `γ ≠ 0`. -/
theorem rootPairMultiplier_ne_zero {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) :
    rootPairMultiplier α γ ≠ 0 := by
  have hn2 := two_le_poincareOrder hα hγ
  have hsin := sin_mul_poincareAngle_pos hα hγ (k := poincareOrder α γ) (by omega) le_rfl
  exact poincareMultiplier_ne_zero (by omega) (poincareRadius α γ) hsin.ne'

/-- Every coefficient of `rootPairMultiplier α γ` is nonnegative when `0 < α` and `γ ≠ 0`. -/
theorem coeff_rootPairMultiplier_nonneg {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0) (k : ℕ) :
    0 ≤ (rootPairMultiplier α γ).coeff k := by
  rw [rootPairMultiplier, coeff_poincareMultiplier]
  split_ifs with hk
  · refine mul_nonneg (pow_nonneg (poincareRadius_pos α hγ).le _) ?_
    exact (sin_mul_poincareAngle_pos hα hγ (by omega) (by omega)).le
  · exact le_rfl

/-- Every coefficient of the product `rootPairQuadratic α γ * rootPairMultiplier α γ` is
nonnegative when `0 < α` and `γ ≠ 0`. -/
theorem coeff_rootPairQuadratic_mul_rootPairMultiplier_nonneg {α γ : ℝ} (hα : 0 < α) (hγ : γ ≠ 0)
    (k : ℕ) :
    0 ≤ (rootPairQuadratic α γ * rootPairMultiplier α γ).coeff k := by
  rw [rootPairQuadratic_eq_poincareQuadratic hα hγ, rootPairMultiplier, poincare_trigIdentity]
  set n := poincareOrder α γ
  set β := poincareRadius α γ
  set φ := poincareAngle α γ
  have hβ_pos : 0 < β := poincareRadius_pos α hγ
  have hn2 : 2 ≤ n := two_le_poincareOrder hα hγ
  have hsin1 : 0 < Real.sin φ := by
    simpa using sin_mul_poincareAngle_pos hα hγ (k := 1) le_rfl (by omega)
  have hsinn : 0 < Real.sin ((n : ℝ) * φ) :=
    sin_mul_poincareAngle_pos hα hγ (by omega) le_rfl
  have hsinn1 : Real.sin (((n + 1 : ℕ) : ℝ) * φ) ≤ 0 :=
    sin_succ_poincareOrder_mul_angle_nonpos hα hγ
  simp only [coeff_add, coeff_sub, coeff_C, coeff_monomial, Finsupp.single_apply]
  split_ifs with h0 hn hn1 <;>
    try omega
  · subst k
    simp only [sub_zero, add_zero]
    exact mul_nonneg (pow_nonneg hβ_pos.le _) hsin1.le
  · subst k
    simp only [zero_sub, add_zero]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hβ_pos.le hsinn1)
  · subst k
    simp only [sub_zero, zero_add]
    exact hsinn.le
  · norm_num

end RootPairMultiplier

end Papers.arxiv_2209_15599
