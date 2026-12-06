module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08851.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Discrete Laplace Transform Identities for the Implicit Fractional Dirichlet Problem

This module establishes the initial-value evaluations, discrete Laplace transform identities, and
convolution representations of Section 2 of Cabada, Dimitrov, and Jonnalagadda
(`arXiv:2212.08851v1`, `main.tex`) under standard Lean axioms,
together with witnesses for the printed signs and exponents in `\eqref{2.2_4}` and `\eqref{Three}`:

1. **Initial-value evaluations (`\eqref{A}`, `\eqref{5}`)**: exact values of `(Δ^{υ - 2} y)(0)`,
   `(Δ^{υ - 1} y)(0)`, and `(Δ^{μ - 1} (s ↦ y (s + υ - μ)))(0)`.
2. **Discrete Laplace transform derivation (`\eqref{1}`--`\eqref{7}`, `\eqref{Main}`)**:
   transforms of `Δ^υ_{υ - 2} y`, `y(t + υ - μ)`, `Δ^μ_{υ - 1} y(t + υ - μ)`, `h(t + υ - 1)`, and
   the rational Laplace-domain relation `\eqref{Main}`.
3. **Shift, Mittag-Leffler, and ray-convolution identities (`\eqref{Z}`--`\eqref{Three}`,
   `main.tex:388–390`)**: shift rules, discrete delta Mittag-Leffler transforms, the ray-convolution
   identity, and the combined Laplace representation prior to inversion.
4. **Source sign and exponent witnesses (`\eqref{2.2_4}`, `\eqref{Three}`)**: disproofs for
   `\eqref{2.2_4}` under both fractional-sum and fractional-difference readings and `\eqref{Three}`.

## Main declarations

* `deltaFracSum_at_zero_of_lt_two`, `fwdDiff_deltaFracSum_at_zero_of_lt_two`,
  `deltaFracSum_shift_at_zero_of_lt_one`: initial-value evaluations.
* `discreteLaplace_deltaRLDiff_order_one_two`, `discreteLaplace_shift_implicit`,
  `discreteLaplace_deltaRLDiff_shift_implicit`, `discreteLaplace_shift_rhs`,
  `discreteLaplace_linearImplicit_eq`, `discreteLaplace_shift_step_mul`,
  `discreteLaplace_shift_step_implicit`: operational and rational Laplace identities.
* `discreteLaplace_discreteDeltaML_one`, `discreteLaplace_discreteDeltaML_two`,
  `discreteLaplace_discreteDeltaML_three`, `discreteLaplace_rayConv_discreteDeltaML_two`,
  `discreteLaplace_linearImplicit_eq_rayConv`: Mittag-Leffler and ray-convolution identities.
* `not_discreteLaplace_deltaRLDiff_neg_order`, `not_discreteDeltaML_three_step_eq`: source
  discrepancy witnesses.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 1 (`\eqref{2.2_4}`): `not_discreteLaplace_deltaRLDiff_neg_order`.
  - Section 2 (`\eqref{1}`--`\eqref{7}`, `\eqref{A}`, `\eqref{Main}`):
    `deltaFracSum_at_zero_of_lt_two`, `fwdDiff_deltaFracSum_at_zero_of_lt_two`,
    `deltaFracSum_shift_at_zero_of_lt_one`, `discreteLaplace_deltaRLDiff_order_one_two`,
    `discreteLaplace_shift_implicit`, `discreteLaplace_deltaRLDiff_shift_implicit`,
    `discreteLaplace_shift_rhs`, `discreteLaplace_linearImplicit_eq`.
  - Section 2 (`\eqref{Z}`--`\eqref{Three}`, `main.tex:388–390`):
    `discreteLaplace_shift_step_mul`, `discreteLaplace_shift_step_implicit`,
    `discreteLaplace_discreteDeltaML_one`, `discreteLaplace_discreteDeltaML_two`,
    `discreteLaplace_discreteDeltaML_three`, `discreteLaplace_rayConv_discreteDeltaML_two`,
    `discreteLaplace_linearImplicit_eq_rayConv`, `not_discreteDeltaML_three_step_eq`.

## Formalization notes

* In `\eqref{2.2_4}` (`main.tex:257`), the initial-condition operator is printed with exponent
  `-(\mu - m)` instead of `-(m - \mu)` (`not_discreteLaplace_deltaRLDiff_neg_order`).
* In lines 7--8 of `\eqref{Three}` (`main.tex:381`), the falling-power order and Gamma denominator
  are printed as `(k + 1)\upsilon - k\mu - 1` and `\Gamma((k + 1)\upsilon - k\mu)` instead of
  `(k + 1)(\upsilon - \mu) - 1` and `\Gamma((k + 1)(\upsilon - \mu))`
  (`not_discreteDeltaML_three_step_eq`).
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional

section InitialValuesAndLaplace

private lemma multichoose_nonneg_of_pos {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    0 ≤ Ring.multichoose γ m := by
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have heval : 0 ≤ (ascPochhammer ℝ m).eval γ := by
    clear hm
    induction m with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
  rw [← hm] at heval
  exact nonneg_of_mul_nonneg_right heval (Nat.cast_pos.mpr (Nat.factorial_pos m))

/-- Initial-value evaluation `(Δ^{υ - 2} y)(0) = y(υ - 2)` for `υ < 2`. -/
theorem deltaFracSum_at_zero_of_lt_two {υ : ℝ} (hυ2 : υ < 2) (y : ℝ → ℝ) :
    deltaFracSum (υ - 2) (2 - υ) y 0 = y (υ - 2) := by
  have hmc := deltaFracSum_eq_sum_multichoose (α := υ) (n := 2) (by simpa using hυ2) y 0
  norm_num at hmc
  exact hmc

/-- Initial-value evaluation `(Δ^{υ - 1} y)(0) = (1 - υ) y(υ - 2) + y(υ - 1)` for `υ < 2`. -/
theorem fwdDiff_deltaFracSum_at_zero_of_lt_two {υ : ℝ} (hυ2 : υ < 2) (y : ℝ → ℝ) :
    fwdDiff (1 : ℝ) (deltaFracSum (υ - 2) (2 - υ) y) 0 = (1 - υ) * y (υ - 2) + y (υ - 1) := by
  have hmc1 := deltaFracSum_eq_sum_multichoose (α := υ) (n := 2) (by simpa using hυ2) y 1
  norm_num at hmc1
  rw [fwdDiff, zero_add, hmc1, deltaFracSum_at_zero_of_lt_two hυ2 y,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Ring.multichoose_zero_right, Ring.multichoose_one_right,
    Nat.cast_zero, Nat.cast_one, add_zero]
  ring_nf

/-- Initial-value evaluation `(Δ^{μ - 1} (s ↦ y (s + υ - μ)))(0) = y(υ - 1)` for `μ < 1`. -/
theorem deltaFracSum_shift_at_zero_of_lt_one {υ μ : ℝ} (hμ1 : μ < 1) (y : ℝ → ℝ) :
    deltaFracSum (μ - 1) (1 - μ) (fun s ↦ y (s + υ - μ)) 0 = y (υ - 1) := by
  have hmc := deltaFracSum_eq_sum_multichoose (α := μ) (n := 1) (by simpa using hμ1)
    (fun s ↦ y (s + υ - μ)) 0
  norm_num at hmc
  rw [hmc, show μ - 1 + υ - μ = υ - 1 by ring]

/-- Discrete Laplace transform `R_0[Δ^υ_{υ - 2} y](s) = s^υ R_{υ - 2}[y](s) - s A - B` for
`1 < υ < 2` and `0 < s` under absolute summability of `R_{υ - 2}[y](s)`. -/
theorem discreteLaplace_deltaRLDiff_order_one_two {υ s : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hs : 0 < s) {y : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖)) :
    discreteLaplace 0 (deltaRLDiff (υ - 2) υ y) s =
      s ^ υ * discreteLaplace (υ - 2) y s - s * y (υ - 2) - ((1 - υ) * y (υ - 2) + y (υ - 1)) := by
  have hdl := discreteLaplace_deltaRLDiff (μ := υ) (s := s) (m := 2) (by omega)
    (by norm_num; exact hυ1) (by norm_num; exact hυ2) hs (f := y) (by simpa using hy)
  norm_num at hdl
  rw [hdl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, Function.iterate_zero_apply,
    Function.iterate_one]
  rw [deltaFracSum_at_zero_of_lt_two hυ2 y, fwdDiff_deltaFracSum_at_zero_of_lt_two hυ2 y]
  ring

private lemma summable_norm_discreteLaplace_shift {υ μ s : ℝ} (hs1 : 0 < s + 1) {y : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖)) :
    Summable (fun k : ℕ ↦
      ‖(1 / (s + 1)) ^ ((μ - 1) + (k : ℝ) + 1) * y ((μ - 1 + k) + υ - μ)‖) := by
  refine (((summable_nat_add_iff 1).mpr hy).mul_left ‖(s + 1) ^ (υ - μ)‖).congr fun k ↦ ?_
  rw [← norm_mul]
  congr 1
  have harg : μ - 1 + (k : ℝ) + υ - μ = υ - 2 + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hpow : (s + 1) ^ (υ - μ) * (1 / (s + 1)) ^ ((υ - 2) + ((k + 1 : ℕ) : ℝ) + 1) =
      (1 / (s + 1)) ^ ((μ - 1) + (k : ℝ) + 1) := by
    rw [one_div, Real.inv_rpow hs1.le, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le,
      ← Real.rpow_neg hs1.le, ← Real.rpow_add hs1]
    congr 1; push_cast; ring
  rw [← mul_assoc, hpow, harg]

/-- Discrete Laplace shift identity
`R_{μ - 1}[t ↦ y(t + υ - μ)](s) = (s + 1)^{υ - μ} R_{υ - 2}[y](s) - (s + 1)^{1 - μ} y(υ - 2)`
for `0 < s + 1`. -/
theorem discreteLaplace_shift_implicit {υ μ s : ℝ} (hs1 : 0 < s + 1) {y : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k))) :
    discreteLaplace (μ - 1) (fun t ↦ y (t + υ - μ)) s =
      (s + 1) ^ (υ - μ) * discreteLaplace (υ - 2) y s - (s + 1) ^ (1 - μ) * y (υ - 2) := by
  have hcongr : discreteLaplace (μ - 1) (fun t ↦ y (t + υ - μ)) s =
      discreteLaplace (μ - 1) (fun t ↦ y (t + (υ - μ))) s :=
    discreteLaplace_congr fun t _ ↦ by rw [add_sub_assoc]
  rw [hcongr, discreteLaplace_comp_add hs1 y, show (μ - 1) + (υ - μ) = (υ - 2) + 1 by ring]
  have hpeel := discreteLaplace_add_one hy
  have htail : discreteLaplace ((υ - 2) + 1) y s =
      discreteLaplace (υ - 2) y s - (1 / (s + 1)) ^ ((υ - 2) + 1) * y (υ - 2) := by linarith
  rw [htail, mul_sub, ← mul_assoc, one_div, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le,
    ← Real.rpow_add hs1, show (υ - μ) + -((υ - 2) + 1) = 1 - μ by ring]

/-- Discrete Laplace transform of the shifted `μ`-order fractional difference
`t ↦ Δ^μ_{υ - 1} y(t + υ - μ)` for `0 < μ < 1` and `0 < s`. -/
theorem discreteLaplace_deltaRLDiff_shift_implicit {υ μ s : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hs : 0 < s) {y : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖)) :
    discreteLaplace 0 (fun t ↦ deltaRLDiff (υ - 1) μ y (t + υ - μ)) s =
      s ^ μ * (s + 1) ^ (υ - μ) * discreteLaplace (υ - 2) y s +
        ((1 - υ) - s ^ μ * (s + 1) ^ (1 - μ)) * y (υ - 2) -
        ((1 - υ) * y (υ - 2) + y (υ - 1)) := by
  have hs1 : 0 < s + 1 := by linarith
  have hcongr : discreteLaplace 0 (fun t ↦ deltaRLDiff (υ - 1) μ y (t + υ - μ)) s =
      discreteLaplace 0 (deltaRLDiff (μ - 1) μ (fun r ↦ y (r + υ - μ))) s :=
    discreteLaplace_congr fun t _ ↦ (deltaRLDiff_shift_eq hμ0 hμ1 t y).symm
  have hnorm := summable_norm_discreteLaplace_shift (υ := υ) (μ := μ) hs1 hy
  have hdl := discreteLaplace_deltaRLDiff (μ := μ) (s := s) (m := 1) (by omega)
    (by norm_num; exact hμ0) (by norm_num; exact hμ1) hs (f := fun r ↦ y (r + υ - μ))
    (by simpa using hnorm)
  norm_num [Finset.sum_range_one] at hdl
  rw [hcongr, hdl, discreteLaplace_shift_implicit hs1 hy.of_norm,
    deltaFracSum_shift_at_zero_of_lt_one hμ1 y]
  ring

/-- Discrete Laplace shift identity
`R_0[t ↦ h(t + υ - 1)](s) = (s + 1)^{υ - 1} R_{υ - 2}[h](s) - h(υ - 2)` for `0 < s + 1`. -/
theorem discreteLaplace_shift_rhs {υ s : ℝ} (hs1 : 0 < s + 1) {h : ℝ → ℝ}
    (hh : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * h ((υ - 2) + k))) :
    discreteLaplace 0 (fun t ↦ h (t + υ - 1)) s =
      (s + 1) ^ (υ - 1) * discreteLaplace (υ - 2) h s - h (υ - 2) := by
  have hcongr : discreteLaplace 0 (fun t ↦ h (t + υ - 1)) s =
      discreteLaplace 0 (fun t ↦ h (t + (υ - 1))) s :=
    discreteLaplace_congr fun t _ ↦ by rw [add_sub_assoc]
  have hpeel := discreteLaplace_add_one hh
  have htail : discreteLaplace ((υ - 2) + 1) h s =
      discreteLaplace (υ - 2) h s - (1 / (s + 1)) ^ ((υ - 2) + 1) * h (υ - 2) := by linarith
  rw [hcongr, discreteLaplace_comp_add hs1 h, zero_add, show υ - 1 = (υ - 2) + 1 by ring, htail,
    mul_sub, ← mul_assoc, one_div, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le,
    ← Real.rpow_add hs1, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma summable_discreteLaplace_neg_deltaRLDiff {υ s : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hs : 0 < s) {y : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖)) :
    Summable (fun k : ℕ ↦
      (1 / (s + 1)) ^ ((0 : ℝ) + (k : ℝ) + 1) *
        ((-1 : ℝ) * deltaRLDiff (υ - 2) υ y ((0 : ℝ) + k))) := by
  have hs0 := summable_discreteLaplace_deltaRLDiff (μ := υ) (s := s) (m := 2) (by omega)
    (by norm_num; exact hυ1) (by norm_num; exact hυ2) hs (f := y) (by simpa using hy)
  refine (hs0.mul_left (-1 : ℝ)).congr fun k ↦ ?_
  rw [zero_add, show υ - ((2 : ℕ) : ℝ) = υ - 2 by norm_num]; ring

private lemma summable_discreteLaplace_smul_deltaRLDiff_shift {υ μ α s : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hs : 0 < s) {y : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖)) :
    Summable (fun k : ℕ ↦
      (1 / (s + 1)) ^ ((0 : ℝ) + (k : ℝ) + 1) *
        (α * deltaRLDiff (υ - 1) μ y ((0 : ℝ) + k + υ - μ))) := by
  have hnorm := summable_norm_discreteLaplace_shift (υ := υ) (μ := μ) (by linarith) hy
  have hs0 := summable_discreteLaplace_deltaRLDiff (μ := μ) (s := s) (m := 1) (by omega)
    (by norm_num; exact hμ0) (by norm_num; exact hμ1) hs (f := fun r ↦ y (r + υ - μ))
    (by simpa using hnorm)
  refine (hs0.mul_left α).congr fun k ↦ ?_
  rw [zero_add, show μ - ((1 : ℕ) : ℝ) = μ - 1 by norm_num, deltaRLDiff_shift_eq hμ0 hμ1 k y]; ring

/-- Rational Laplace-domain representation of `R_{υ - 2}[y](s)` for a solution of the linear
implicit fractional difference equation on `ℕ` whenever `s > 0` and
`s^υ - α s^μ (s + 1)^{υ - μ} ≠ 0` and both `R_{υ - 2}[y](s)` and `R_{υ - 2}[h](s)` converge. -/
theorem discreteLaplace_linearImplicit_eq {υ μ α s : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hs : 0 < s)
    (hchar : s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ) ≠ 0) {y h : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖))
    (hh : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * h ((υ - 2) + k)))
    (heq : ∀ t : ℕ,
      -deltaRLDiff (υ - 2) υ y t + α * deltaRLDiff (υ - 1) μ y (t + υ - μ) = h (t + υ - 1)) :
    discreteLaplace (υ - 2) y s =
      let denom := s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)
      let A := y (υ - 2)
      let B := (1 - υ) * y (υ - 2) + y (υ - 1)
      (s + α * (1 - υ) - α * s ^ μ * (s + 1) ^ (1 - μ)) / denom * A + (1 - α) / denom * B -
        (s + 1) ^ (υ - 1) / denom * discreteLaplace (υ - 2) h s + 1 / denom * h (υ - 2) := by
  have hs1 : 0 < s + 1 := by linarith
  have hlhs_sum1 := summable_discreteLaplace_neg_deltaRLDiff hυ1 hυ2 hs hy
  have hlhs_sum2 := summable_discreteLaplace_smul_deltaRLDiff_shift (α := α) hμ0 hμ1 hs hy
  have hR_eq : discreteLaplace 0 (fun t ↦ (-1 : ℝ) * deltaRLDiff (υ - 2) υ y t +
        α * deltaRLDiff (υ - 1) μ y (t + υ - μ)) s =
      discreteLaplace 0 (fun t ↦ h (t + υ - 1)) s := by
    refine discreteLaplace_congr fun t ht ↦ ?_
    obtain ⟨k, rfl⟩ := eq_add_natCast_of_mem_discreteRay ht
    rw [zero_add, neg_one_mul]; exact heq k
  rw [discreteLaplace_add (by simpa [zero_add] using hlhs_sum1)
      (by simpa [zero_add] using hlhs_sum2),
    discreteLaplace_smul 0 (-1 : ℝ), discreteLaplace_smul 0 α,
    discreteLaplace_deltaRLDiff_order_one_two hυ1 hυ2 hs hy,
    discreteLaplace_deltaRLDiff_shift_implicit hμ0 hμ1 hs hy,
    discreteLaplace_shift_rhs hs1 hh] at hR_eq
  have hlin : discreteLaplace (υ - 2) y s * (s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)) =
      (s + α * (1 - υ) - α * s ^ μ * (s + 1) ^ (1 - μ)) * y (υ - 2) +
        (1 - α) * ((1 - υ) * y (υ - 2) + y (υ - 1)) -
        (s + 1) ^ (υ - 1) * discreteLaplace (υ - 2) h s + h (υ - 2) := by
    linear_combination -hR_eq
  dsimp only; rw [eq_div_of_mul_eq hchar hlin]; ring

/-- Discrete Laplace shift identity
`R_{t₀}[t ↦ y(t + n(υ - μ))](s) = (s + 1)^{n(υ - μ)} R_{t₀ + n(υ - μ)}[y](s)` for `0 < s + 1`. -/
theorem discreteLaplace_shift_step_mul {t₀ υ μ s : ℝ} (hs1 : 0 < s + 1) (n : ℕ) (y : ℝ → ℝ) :
    discreteLaplace t₀ (fun t ↦ y (t + (n : ℝ) * (υ - μ))) s =
      (s + 1) ^ ((n : ℝ) * (υ - μ)) * discreteLaplace (t₀ + (n : ℝ) * (υ - μ)) y s :=
  discreteLaplace_comp_add hs1 y

/-- Discrete Laplace shift identity
`R_{υ - 2}[t ↦ y(t + n(υ - μ) - μ + 1)](s) =
  (s + 1)^{n υ - (n + 1) μ + 1} R_{(n + 1)(υ - μ) - 1}[y](s)` for `0 < s + 1`. -/
theorem discreteLaplace_shift_step_implicit {υ μ s : ℝ} (hs1 : 0 < s + 1) (n : ℕ) (y : ℝ → ℝ) :
    discreteLaplace (υ - 2) (fun t ↦ y (t + (n : ℝ) * (υ - μ) - μ + 1)) s =
      (s + 1) ^ ((n : ℝ) * υ - ((n + 1 : ℕ) : ℝ) * μ + 1) *
        discreteLaplace (((n + 1 : ℕ) : ℝ) * (υ - μ) - 1) y s := by
  have hcongr : discreteLaplace (υ - 2) (fun t ↦ y (t + (n : ℝ) * (υ - μ) - μ + 1)) s =
      discreteLaplace (υ - 2) (fun t ↦ y (t + ((n : ℝ) * (υ - μ) - μ + 1))) s :=
    discreteLaplace_congr fun t _ ↦ by ring_nf
  rw [hcongr, discreteLaplace_comp_add hs1 y,
    show (υ - 2) + ((n : ℝ) * (υ - μ) - μ + 1) = ((n + 1 : ℕ) : ℝ) * (υ - μ) - 1 by
      push_cast; ring,
    show (n : ℝ) * (υ - μ) - μ + 1 = (n : ℝ) * υ - ((n + 1 : ℕ) : ℝ) * μ + 1 by
      push_cast; ring]

private lemma hasSum_multichoose_mul_inv_succ {γ s : ℝ} (hs : 0 < s) :
    HasSum (fun m : ℕ ↦ Ring.multichoose γ m * ((s + 1)⁻¹) ^ m) ((s + 1) ^ γ / s ^ γ) := by
  have hs1 : 0 < s + 1 := by linarith
  have hz_mem : (s + 1)⁻¹ ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs1)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero γ).hasSum hz_mem
  have hz1 : 1 - (s + 1)⁻¹ = s / (s + 1) := by field_simp [hs1.ne']; ring
  rw [zero_add, hz1, Real.div_rpow hs.le hs1.le, one_div_div] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Ring.multichoose_eq γ k]

private lemma one_div_rpow_shift_eq {υ s : ℝ} (hs1 : 0 < s + 1) (m : ℕ) :
    (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) = (s + 1) ^ (-(υ - 1)) * ((s + 1)⁻¹) ^ m := by
  rw [one_div, Real.inv_rpow hs1.le, ← Real.rpow_neg hs1.le,
    show -((υ - 2) + (m : ℝ) + 1) = -(υ - 1) + -(m : ℝ) by ring, Real.rpow_add hs1,
    Real.rpow_neg hs1.le (m : ℝ), Real.rpow_natCast, inv_pow]

private lemma div_rpow_add_mul_eq {a β s : ℝ} (hs : 0 < s) (hs1 : 0 < s + 1) (k : ℕ) :
    (s + 1) ^ (a * (k : ℝ) + β) / s ^ (a * (k : ℝ) + β) =
      ((s + 1) ^ β / s ^ β) * (((s + 1) / s) ^ a) ^ k := by
  rw [Real.rpow_add hs1, Real.rpow_add hs, Real.rpow_mul hs1.le, Real.rpow_mul hs.le,
    Real.rpow_natCast, Real.rpow_natCast, Real.div_rpow hs1.le hs.le]
  ring

private lemma discreteDeltaML_hasSum_row {υ a β lam s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) *
        (lam ^ k * Ring.multichoose (a * k + β) m))
      ((s + 1) ^ (-(υ - 1)) * (s + 1) ^ β / s ^ β * (lam * ((s + 1) / s) ^ a) ^ k) := by
  have hs1 : 0 < s + 1 := by linarith
  have hms := (hasSum_multichoose_mul_inv_succ (γ := a * (k : ℝ) + β) hs).mul_left
    ((s + 1) ^ (-(υ - 1)) * lam ^ k)
  have hcongr : (fun m : ℕ ↦ (s + 1) ^ (-(υ - 1)) * lam ^ k *
      (Ring.multichoose (a * (k : ℝ) + β) m * ((s + 1)⁻¹) ^ m)) =
      fun m : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) *
        (lam ^ k * Ring.multichoose (a * k + β) m) := by
    ext m; rw [one_div_rpow_shift_eq hs1 m]; ring
  have hsum_val : (s + 1) ^ (-(υ - 1)) * lam ^ k *
      ((s + 1) ^ (a * (k : ℝ) + β) / s ^ (a * (k : ℝ) + β)) =
      (s + 1) ^ (-(υ - 1)) * (s + 1) ^ β / s ^ β * (lam * ((s + 1) / s) ^ a) ^ k := by
    rw [div_rpow_add_mul_eq hs hs1 k, mul_pow]; ring
  rwa [hcongr, hsum_val] at hms

private lemma abs_discreteDeltaML_le_abs {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (α : ℝ) (m : ℕ)
    (hsumm : Summable (fun k : ℕ ↦ |α| ^ k * Ring.multichoose (a * k + β) m)) :
    |Real.discreteDeltaML a β α m| ≤ Real.discreteDeltaML a β |α| m := by
  rw [Real.discreteDeltaML_eq_tsum_multichoose ha hβ α m,
    Real.discreteDeltaML_eq_tsum_multichoose ha hβ |α| m]
  have hterm_norm : Summable (fun k : ℕ ↦ ‖α ^ k * Ring.multichoose (a * k + β) m‖) := by
    refine hsumm.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (multichoose_nonneg_of_pos (by positivity) m)]
  refine (norm_tsum_le_tsum_norm hterm_norm).trans_eq (tsum_congr fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (multichoose_nonneg_of_pos (by positivity) m)]

private lemma summable_uncurry_swap {F : ℕ → ℕ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable (Function.uncurry fun m k ↦ F k m) :=
  hF.comp_injective Prod.swap_injective

private lemma discreteDeltaML_prod_summable {υ a β α s : ℝ} (ha : 0 ≤ a) (hβ : 0 < β)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ a < 1) :
    Summable (Function.uncurry fun k m : ℕ ↦
        (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * (α ^ k * Ring.multichoose (a * k + β) m)) ∧
      Summable (fun m : ℕ ↦
        ‖(1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * Real.discreteDeltaML a β α m‖) := by
  have hs1 : 0 < s + 1 := by linarith
  let g : ℕ → ℕ → ℝ := fun k m ↦
    (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * (|α| ^ k * Ring.multichoose (a * k + β) m)
  have hg_nonneg : ∀ k m : ℕ, 0 ≤ g k m := fun k m ↦
    mul_nonneg (Real.rpow_nonneg (one_div_pos.mpr hs1).le _)
      (mul_nonneg (pow_nonneg (abs_nonneg α) k) (multichoose_nonneg_of_pos (by positivity) m))
  have hg_term_sum : ∀ k : ℕ,
      HasSum (g k) ((s + 1) ^ (-(υ - 1)) * (s + 1) ^ β / s ^ β * (|α| * ((s + 1) / s) ^ a) ^ k) :=
    fun k ↦ discreteDeltaML_hasSum_row hs k
  have hg_outer : Summable (fun k : ℕ ↦ ∑' m : ℕ, g k m) :=
    ((summable_geometric_of_lt_one (by positivity) hconv).mul_left
      ((s + 1) ^ (-(υ - 1)) * (s + 1) ^ β / s ^ β)).congr fun k ↦ (hg_term_sum k).tsum_eq.symm
  have hg_prod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg fun p ↦ hg_nonneg p.1 p.2).mpr
      ⟨fun k ↦ (hg_term_sum k).summable, hg_outer⟩
  have hf_prod : Summable (Function.uncurry fun k m : ℕ ↦
      (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * (α ^ k * Ring.multichoose (a * k + β) m)) := by
    refine Summable.of_norm_bounded hg_prod fun ⟨k, m⟩ ↦ ?_
    dsimp only [Function.uncurry_apply_pair, g]
    have hpow_nn : 0 ≤ (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) :=
      Real.rpow_nonneg (one_div_pos.mpr hs1).le _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hpow_nn,
      abs_of_nonneg (multichoose_nonneg_of_pos (by positivity) m)]
  have hg_cols := (summable_prod_of_nonneg (f := Function.uncurry fun m k : ℕ ↦ g k m)
    fun p ↦ hg_nonneg p.2 p.1).mp (summable_uncurry_swap hg_prod)
  refine ⟨hf_prod, Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg_cols.2⟩
  have hm_sum : (∑' k : ℕ, g k m) =
      (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * Real.discreteDeltaML a β |α| m := by
    dsimp only [g]
    rw [Real.discreteDeltaML_eq_tsum_multichoose ha hβ |α| m, ← tsum_mul_left]
  have hpos_pow : 0 < (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) :=
    Real.rpow_pos_of_pos (one_div_pos.mpr hs1) _
  have hcol_k : Summable (fun k : ℕ ↦ |α| ^ k * Ring.multichoose (a * k + β) m) := by
    refine ((hg_cols.1 m).mul_left ((1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1))⁻¹).congr fun k ↦ ?_
    dsimp only [Function.uncurry_apply_pair, g]
    rw [inv_mul_cancel_left₀ hpos_pow.ne']
  simp only [Function.uncurry_apply_pair]
  rw [hm_sum, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_pow.le]
  exact mul_le_mul_of_nonneg_left (abs_discreteDeltaML_le_abs ha hβ α m hcol_k) hpos_pow.le

private lemma discreteLaplace_discreteDeltaML_general {υ a β α s : ℝ} (ha : 0 ≤ a) (hβ : 0 < β)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ a < 1) :
    Summable (fun m : ℕ ↦
        ‖(1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * Real.discreteDeltaML a β α m‖) ∧
      discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML a β α (t - (υ - 2))) s =
        (s + 1) ^ (β - υ + 1) / s ^ β / (1 - α * ((s + 1) / s) ^ a) := by
  have hs1 : 0 < s + 1 := by linarith
  obtain ⟨hf_prod, hnorm_sum⟩ := discreteDeltaML_prod_summable (υ := υ) ha hβ hs hconv
  refine ⟨hnorm_sum, ?_⟩
  have hlhs : discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML a β α (t - (υ - 2))) s =
      ∑' m : ℕ, ∑' k : ℕ,
        (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * (α ^ k * Ring.multichoose (a * k + β) m) := by
    rw [discreteLaplace_def]
    refine tsum_congr fun m ↦ ?_
    rw [add_sub_cancel_left, Real.discreteDeltaML_eq_tsum_multichoose ha hβ α m, ← tsum_mul_left]
  have hf_inner : (fun k : ℕ ↦ ∑' m : ℕ,
        (1 / (s + 1)) ^ ((υ - 2) + (m : ℝ) + 1) * (α ^ k * Ring.multichoose (a * k + β) m)) =
      fun k : ℕ ↦ ((s + 1) ^ (-(υ - 1)) * (s + 1) ^ β / s ^ β) *
        (α * ((s + 1) / s) ^ a) ^ k := funext fun k ↦ (discreteDeltaML_hasSum_row hs k).tsum_eq
  have hnorm_lt : ‖α * ((s + 1) / s) ^ a‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_pos hs1 hs).le a)]
  rw [hlhs, hf_prod.tsum_comm, hf_inner, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt,
    ← Real.rpow_add hs1, show -(υ - 1) + β = β - υ + 1 by ring]
  ring

private lemma charPoly_factor {υ μ α s : ℝ} (hs : 0 < s) (hs1 : 0 < s + 1) :
    s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ) = s ^ υ * (1 - α * ((s + 1) / s) ^ (υ - μ)) := by
  rw [Real.div_rpow hs1.le hs.le]
  have hpow : s ^ υ * (s ^ (υ - μ))⁻¹ = s ^ μ := by
    rw [← Real.rpow_neg hs.le, ← Real.rpow_add hs, show υ + -(υ - μ) = μ by ring]
  calc s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)
      = s ^ υ - α * (s ^ υ * (s ^ (υ - μ))⁻¹) * (s + 1) ^ (υ - μ) := by rw [hpow]
    _ = s ^ υ * (1 - α * ((s + 1) ^ (υ - μ) / s ^ (υ - μ))) := by ring

private lemma one_sub_mul_div_rpow_ne_zero {a α s : ℝ} (hs : 0 < s)
    (hconv : |α| * ((s + 1) / s) ^ a < 1) :
    1 - α * ((s + 1) / s) ^ a ≠ 0 := by
  have hs1 : 0 < s + 1 := by linarith
  have hab : |α * ((s + 1) / s) ^ a| < 1 := by
    rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_pos hs1 hs).le a)]
  linarith [(abs_lt.mp hab).2]

private lemma charPoly_ne_zero {υ μ α s : ℝ} (hs : 0 < s)
    (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) :
    s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ) ≠ 0 := by
  rw [charPoly_factor hs (by linarith)]
  exact mul_ne_zero (Real.rpow_pos_of_pos hs υ).ne' (one_sub_mul_div_rpow_ne_zero hs hconv)

/-- Discrete Laplace transform
`R_{υ - 2}[t ↦ e_{υ - μ, υ - 1}(α, t - υ + 2)](s) = s / (s^υ - α s^μ (s + 1)^{υ - μ})`
for `1 < υ`, `μ < 1`, `0 < s`, and `|α| ((s + 1) / s)^{υ - μ} < 1`. -/
theorem discreteLaplace_discreteDeltaML_one {υ μ α s : ℝ} (hυ1 : 1 < υ) (hμ1 : μ < 1)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) :
    discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2)) s =
      s / (s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)) := by
  have hs1 : 0 < s + 1 := by linarith
  have hcongr : discreteLaplace (υ - 2)
      (fun t ↦ Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2)) s =
      discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) (υ - 1) α (t - (υ - 2))) s :=
    discreteLaplace_congr fun t _ ↦ by ring_nf
  have hgen := (discreteLaplace_discreteDeltaML_general (υ := υ) (a := υ - μ) (β := υ - 1)
    (by linarith) (by linarith) hs hconv).2
  rw [hcongr, hgen, show υ - 1 - υ + 1 = 0 by ring, Real.rpow_zero, one_div]
  have hs_prod : s ^ υ = s * s ^ (υ - 1) := by
    calc s ^ υ = s ^ (1 + (υ - 1)) := by ring_nf
      _ = s * s ^ (υ - 1) := by rw [Real.rpow_add hs, Real.rpow_one]
  rw [charPoly_factor hs hs1, hs_prod]
  field_simp [(Real.rpow_pos_of_pos hs (υ - 1)).ne', one_sub_mul_div_rpow_ne_zero hs hconv]

private lemma summable_norm_discreteDeltaML_two {υ μ α s : ℝ} (hυ1 : 1 < υ) (hμ1 : μ < 1)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) :
    Summable (fun k : ℕ ↦
      ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) *
        Real.discreteDeltaML (υ - μ) υ α (((υ - 2) + (k : ℝ)) - υ + 1)‖) := by
  have hs1 : 0 < s + 1 := by linarith
  have hsumm_base := (discreteLaplace_discreteDeltaML_general (υ := υ) (a := υ - μ) (β := υ)
    (by linarith) (by linarith) hs hconv).1
  have hsucc : Summable (fun k : ℕ ↦
      ‖(1 / (s + 1)) ^ ((υ - 2) + ((k + 1 : ℕ) : ℝ) + 1) *
        Real.discreteDeltaML (υ - μ) υ α (((υ - 2) + ((k + 1 : ℕ) : ℝ)) - υ + 1)‖) := by
    refine (hsumm_base.mul_left ‖(s + 1)⁻¹‖).congr fun k ↦ ?_
    rw [← norm_mul, show (υ - 2) + ((k + 1 : ℕ) : ℝ) - υ + 1 = (k : ℝ) by push_cast; ring,
      one_div_rpow_shift_eq hs1 (k + 1), one_div_rpow_shift_eq hs1 k, pow_succ']
    congr 1
    ring
  exact (summable_nat_add_iff 1).mp hsucc

/-- Discrete Laplace transform
`R_{υ - 2}[t ↦ e_{υ - μ, υ}(α, t - υ + 1)](s) = 1 / (s^υ - α s^μ (s + 1)^{υ - μ})`
for `1 < υ`, `μ < 1`, `0 < s`, and `|α| ((s + 1) / s)^{υ - μ} < 1`. -/
theorem discreteLaplace_discreteDeltaML_two {υ μ α s : ℝ} (hυ1 : 1 < υ) (hμ1 : μ < 1)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) :
    discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)) s =
      1 / (s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)) := by
  have hs1 : 0 < s + 1 := by linarith
  have hgen := (discreteLaplace_discreteDeltaML_general (υ := υ) (a := υ - μ) (β := υ)
    (by linarith) (by linarith) hs hconv).2
  have hshift_sum := (summable_norm_discreteDeltaML_two hυ1 hμ1 hs hconv).of_norm
  have hcomp : discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)) s =
      (s + 1)⁻¹ *
        discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - (υ - 2))) s := by
    rw [discreteLaplace_def, discreteLaplace_def, hshift_sum.tsum_eq_zero_add, Nat.cast_zero,
      add_zero, show (υ - 2) - υ + 1 = (-1 : ℝ) by ring, Real.discreteDeltaML_at_neg_one,
      mul_zero, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show (υ - 2) + ((k + 1 : ℕ) : ℝ) - υ + 1 = (k : ℝ) by push_cast; ring,
      add_sub_cancel_left, one_div_rpow_shift_eq hs1 (k + 1), one_div_rpow_shift_eq hs1 k,
      pow_succ']
    ring
  rw [hcomp, hgen, show υ - υ + 1 = 1 by ring, Real.rpow_one, charPoly_factor hs hs1]
  field_simp [hs1.ne', (Real.rpow_pos_of_pos hs υ).ne']

/-- Discrete Laplace transform
`R_{υ - 2}[t ↦ e_{υ - μ, υ - μ}(α, t - υ + 2)](s) =
  s^μ (s + 1)^{1 - μ} / (s^υ - α s^μ (s + 1)^{υ - μ})`
for `1 < υ`, `μ < 1`, `0 < s`, and `|α| ((s + 1) / s)^{υ - μ} < 1`. -/
theorem discreteLaplace_discreteDeltaML_three {υ μ α s : ℝ} (hυ1 : 1 < υ) (hμ1 : μ < 1)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) :
    discreteLaplace (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)) s =
      s ^ μ * (s + 1) ^ (1 - μ) / (s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)) := by
  have hs1 : 0 < s + 1 := by linarith
  have hcongr : discreteLaplace (υ - 2)
      (fun t ↦ Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)) s =
      discreteLaplace (υ - 2)
        (fun t ↦ Real.discreteDeltaML (υ - μ) (υ - μ) α (t - (υ - 2))) s :=
    discreteLaplace_congr fun t _ ↦ by ring_nf
  have hgen := (discreteLaplace_discreteDeltaML_general (υ := υ) (a := υ - μ) (β := υ - μ)
    (by linarith) (by linarith) hs hconv).2
  rw [hcongr, hgen, show (υ - μ) - υ + 1 = 1 - μ by ring, charPoly_factor hs hs1,
    show s ^ υ = s ^ μ * s ^ (υ - μ) by
      rw [← Real.rpow_add hs, show μ + (υ - μ) = υ by ring]]
  field_simp [(Real.rpow_pos_of_pos hs (υ - μ)).ne', (Real.rpow_pos_of_pos hs μ).ne',
    one_sub_mul_div_rpow_ne_zero hs hconv]

/-- Convolution identity
`(s + 1)^{υ - 1} / (s^υ - α s^μ (s + 1)^{υ - μ}) * R_{υ - 2}[h](s) =
  R_{υ - 2}[e_{υ - μ, υ}(α, · - υ + 1) *_{υ - 2} h](s)`
for `1 < υ`, `μ < 1`, `0 < s`, `|α| ((s + 1) / s)^{υ - μ} < 1`, and absolutely summable
`R_{υ - 2}[h](s)`. -/
theorem discreteLaplace_rayConv_discreteDeltaML_two {υ μ α s : ℝ} (hυ1 : 1 < υ) (hμ1 : μ < 1)
    (hs : 0 < s) (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) {h : ℝ → ℝ}
    (hh : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * h ((υ - 2) + k)‖)) :
    (s + 1) ^ (υ - 1) / (s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)) * discreteLaplace (υ - 2) h s =
      discreteLaplace (υ - 2)
        (rayConv (υ - 2) (fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)) h) s := by
  have hs1 : 0 < s + 1 := by linarith
  have hf := summable_norm_discreteDeltaML_two hυ1 hμ1 hs hconv
  have hrc := discreteLaplace_rayConv (t₀ := υ - 2) (s := s) hs1
    (f := fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)) (g := h) hf hh
  rw [hrc, discreteLaplace_discreteDeltaML_two hυ1 hμ1 hs hconv, show (υ - 2) + 1 = υ - 1 by ring]
  ring

private lemma discreteLaplace_ivp_linComb (t₀ υ α s A B c : ℝ) (e₁ e₂ e₃ g : ℝ → ℝ)
    (se₁ : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * e₁ (t₀ + k)))
    (se₂ : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * e₂ (t₀ + k)))
    (se₃ : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * e₃ (t₀ + k)))
    (sg : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + k))) :
    discreteLaplace t₀ (fun t ↦
        (e₁ t + α * (1 - υ) * e₂ t - α * e₃ t) * A + (1 - α) * e₂ t * B - g t + e₂ t * c) s =
      (discreteLaplace t₀ e₁ s + α * (1 - υ) * discreteLaplace t₀ e₂ s -
          α * discreteLaplace t₀ e₃ s) * A +
        (1 - α) * discreteLaplace t₀ e₂ s * B -
        discreteLaplace t₀ g s +
        discreteLaplace t₀ e₂ s * c := by
  rw [discreteLaplace_def]
  have h1 : HasSum (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * e₁ (t₀ + k))
      (discreteLaplace t₀ e₁ s) := by rw [discreteLaplace_def]; exact se₁.hasSum
  have h2 : HasSum (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * e₂ (t₀ + k))
      (discreteLaplace t₀ e₂ s) := by rw [discreteLaplace_def]; exact se₂.hasSum
  have h3 : HasSum (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * e₃ (t₀ + k))
      (discreteLaplace t₀ e₃ s) := by rw [discreteLaplace_def]; exact se₃.hasSum
  have hg : HasSum (fun k : ℕ ↦ (1 / (s + 1)) ^ (t₀ + (k : ℝ) + 1) * g (t₀ + k))
      (discreteLaplace t₀ g s) := by rw [discreteLaplace_def]; exact sg.hasSum
  have hcomb := (((((h1.add (h2.mul_left (α * (1 - υ)))).sub (h3.mul_left α)).mul_right A).add
    ((h2.mul_left (1 - α)).mul_right B)).sub hg).add (h2.mul_right c)
  exact (hcomb.congr_fun fun k ↦ by ring).tsum_eq

/-- Mittag-Leffler and ray-convolution Laplace representation of `R_{υ - 2}[y](s)` for a solution
of the linear implicit fractional difference equation on `ℕ`, expressed both as a linear
combination of individual transforms and as a single transform on `discreteRay (υ - 2)`. -/
theorem discreteLaplace_linearImplicit_eq_rayConv {υ μ α s : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hs : 0 < s)
    (hconv : |α| * ((s + 1) / s) ^ (υ - μ) < 1) {y h : ℝ → ℝ}
    (hy : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * y ((υ - 2) + k)‖))
    (hh : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * h ((υ - 2) + k)‖))
    (heq : ∀ t : ℕ,
      -deltaRLDiff (υ - 2) υ y t + α * deltaRLDiff (υ - 1) μ y (t + υ - μ) = h (t + υ - 1)) :
    let e₁ := fun t ↦ Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2)
    let e₂ := fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)
    let e₃ := fun t ↦ Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)
    let A := y (υ - 2)
    let B := (1 - υ) * y (υ - 2) + y (υ - 1)
    discreteLaplace (υ - 2) y s =
        (discreteLaplace (υ - 2) e₁ s + α * (1 - υ) * discreteLaplace (υ - 2) e₂ s -
            α * discreteLaplace (υ - 2) e₃ s) * A +
          (1 - α) * discreteLaplace (υ - 2) e₂ s * B -
          discreteLaplace (υ - 2) (rayConv (υ - 2) e₂ h) s +
          discreteLaplace (υ - 2) e₂ s * h (υ - 2) ∧
      discreteLaplace (υ - 2) y s =
        discreteLaplace (υ - 2) (fun t ↦
          (e₁ t + α * (1 - υ) * e₂ t - α * e₃ t) * A + (1 - α) * e₂ t * B -
            rayConv (υ - 2) e₂ h t + e₂ t * h (υ - 2)) s := by
  have hs1 : 0 < s + 1 := by linarith
  have hmain := discreteLaplace_linearImplicit_eq hυ1 hυ2 hμ0 hμ1 hs
    (charPoly_ne_zero hs hconv) hy hh.of_norm heq
  let denom := s ^ υ - α * s ^ μ * (s + 1) ^ (υ - μ)
  let e₁ := fun t ↦ Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2)
  let e₂ := fun t ↦ Real.discreteDeltaML (υ - μ) υ α (t - υ + 1)
  let e₃ := fun t ↦ Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)
  let A := y (υ - 2)
  let B := (1 - υ) * y (υ - 2) + y (υ - 1)
  have hmain' : discreteLaplace (υ - 2) y s =
      (s + α * (1 - υ) - α * s ^ μ * (s + 1) ^ (1 - μ)) / denom * A +
        (1 - α) / denom * B - (s + 1) ^ (υ - 1) / denom * discreteLaplace (υ - 2) h s +
        1 / denom * h (υ - 2) := hmain
  have h1 : discreteLaplace (υ - 2) e₁ s = s / denom :=
    discreteLaplace_discreteDeltaML_one hυ1 hμ1 hs hconv
  have h2 : discreteLaplace (υ - 2) e₂ s = 1 / denom :=
    discreteLaplace_discreteDeltaML_two hυ1 hμ1 hs hconv
  have h3 : discreteLaplace (υ - 2) e₃ s = s ^ μ * (s + 1) ^ (1 - μ) / denom :=
    discreteLaplace_discreteDeltaML_three hυ1 hμ1 hs hconv
  have hrc : (s + 1) ^ (υ - 1) / denom * discreteLaplace (υ - 2) h s =
      discreteLaplace (υ - 2) (rayConv (υ - 2) e₂ h) s :=
    discreteLaplace_rayConv_discreteDeltaML_two hυ1 hμ1 hs hconv hh
  have hpart1 : discreteLaplace (υ - 2) y s =
      (discreteLaplace (υ - 2) e₁ s + α * (1 - υ) * discreteLaplace (υ - 2) e₂ s -
          α * discreteLaplace (υ - 2) e₃ s) * A +
        (1 - α) * discreteLaplace (υ - 2) e₂ s * B -
        discreteLaplace (υ - 2) (rayConv (υ - 2) e₂ h) s +
        discreteLaplace (υ - 2) e₂ s * h (υ - 2) := by
    rw [hmain', h1, h2, h3, ← hrc]
    ring
  have se₁ : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * e₁ ((υ - 2) + k)) :=
    ((discreteLaplace_discreteDeltaML_general (υ := υ) (a := υ - μ) (β := υ - 1)
      (by linarith) (by linarith) hs hconv).1.of_norm).congr fun k ↦ by
      dsimp only [e₁]; rw [show (υ - 2) + (k : ℝ) - υ + 2 = (k : ℝ) by ring]
  have se₂_norm := summable_norm_discreteDeltaML_two hυ1 hμ1 hs hconv
  have se₂ : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * e₂ ((υ - 2) + k)) :=
    se₂_norm.of_norm
  have se₃ : Summable (fun k : ℕ ↦ (1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * e₃ ((υ - 2) + k)) :=
    ((discreteLaplace_discreteDeltaML_general (υ := υ) (a := υ - μ) (β := υ - μ)
      (by linarith) (by linarith) hs hconv).1.of_norm).congr fun k ↦ by
      dsimp only [e₃]; rw [show (υ - 2) + (k : ℝ) - υ + 2 = (k : ℝ) by ring]
  have sc := summable_discreteLaplace_rayConv (t₀ := υ - 2) (s := s) hs1
    (f := e₂) (g := h) se₂_norm hh
  have hlin := discreteLaplace_ivp_linComb (υ - 2) υ α s A B (h (υ - 2))
    e₁ e₂ e₃ (rayConv (υ - 2) e₂ h) se₁ se₂ se₃ sc
  exact ⟨hpart1, hpart1.trans hlin.symm⟩

end InitialValuesAndLaplace

section SourceDiscrepancyWitness

/-- At `μ = 3 / 2`, `m = 2`, `s = 1`, and `f(t) = 1` for `t = -1 / 2` (vanishing elsewhere),
replacing the initial-condition fractional sum `Δ^{-(m - μ)}_{μ - m} f` in the Riemann--Liouville
Laplace formula by either `deltaFracSum (μ - m) (μ - m) f` or `deltaRLDiff (μ - m) (-(μ - m)) f`
yields `-1 / 8` instead of `1 / 2` and invalidates the identity. -/
theorem not_discreteLaplace_deltaRLDiff_neg_order :
    let μ : ℝ := 3 / 2
    let m : ℕ := 2
    let s : ℝ := 1
    let f : ℝ → ℝ := fun t ↦ if t = -(1 / 2 : ℝ) then 1 else 0
    0 < μ ∧ 0 < m ∧ (m : ℝ) - 1 < μ ∧ μ < (m : ℝ) ∧ 0 < s ∧
      Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖) ∧
      discreteLaplace 0 (deltaRLDiff (μ - m) μ f) s ≠
        s ^ μ * discreteLaplace (μ - m) f s -
          ∑ k ∈ Finset.range m,
            s ^ (m - 1 - k) * (fwdDiff (1 : ℝ))^[k] (deltaFracSum (μ - m) (μ - m) f) 0 ∧
      discreteLaplace 0 (deltaRLDiff (μ - m) μ f) s ≠
        s ^ μ * discreteLaplace (μ - m) f s -
          ∑ k ∈ Finset.range m,
            s ^ (m - 1 - k) * (fwdDiff (1 : ℝ))^[k] (deltaRLDiff (μ - m) (-(μ - m)) f) 0 := by
  intro μ m s f
  have hμ0 : 0 < μ := by norm_num [μ]
  have hm0 : 0 < m := by omega
  have hlo : (m : ℝ) - 1 < μ := by norm_num [μ, m]
  have hhi : μ < (m : ℝ) := by norm_num [μ, m]
  have hs : 0 < s := by norm_num [s]
  have hfz : ∀ j : ℕ, j ≠ 0 → f (μ - (m : ℝ) + (j : ℝ)) = 0 := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj)
    have hne : μ - (m : ℝ) + (j : ℝ) ≠ -(1 / 2 : ℝ) := by dsimp only [μ, m]; linarith
    exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
  have hsumm : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      rw [hfz k (by simpa using hk), mul_zero, norm_zero]
  have hGne_half : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGneg_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.Gamma (1 / 2 : ℝ) := by
    have hrec := Real.Gamma_add_one (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hrec
    linarith
  have hG32 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.Gamma (1 / 2 : ℝ) := by
    have hrec := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrec
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    norm_num [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  have htrue_k : ∀ k : ℕ,
      deltaFracSum (μ - m) ((m : ℝ) - μ) f k = Ring.multichoose (1 / 2 : ℝ) k := by
    intro k
    rw [deltaFracSum_eq_sum_multichoose hhi f k,
      Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [hfz j hj, mul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0)]
    norm_num [f, μ, m]
  have hmc2 : Ring.multichoose (1 / 2 : ℝ) 2 = 3 / 8 := by
    have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) 2
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
    simp only [Nat.factorial_two, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
      Polynomial.eval_one, Nat.cast_zero, Nat.cast_one] at hm
    linarith
  have hfalse1 : deltaFracSum (μ - m) (μ - m) f 1 = -(1 / 8 : ℝ) := by
    rw [deltaFracSum_def, show μ - (m : ℝ) = -(1 / 2 : ℝ) by norm_num [μ, m],
      show (1 : ℝ) - -(1 / 2 : ℝ) = -(1 / 2 : ℝ) + ((2 : ℕ) : ℝ) by norm_num,
      raySum_add_natCast, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : f (-(1 / 2 : ℝ) + ((0 : ℕ) : ℝ)) = 1 := by norm_num [f]
    have h1 : f (-(1 / 2 : ℝ) + ((1 : ℕ) : ℝ)) = 0 := by norm_num [f]
    have h2 : f (-(1 / 2 : ℝ) + ((2 : ℕ) : ℝ)) = 0 := by norm_num [f]
    rw [h0, h1, h2, mul_one, mul_zero, mul_zero, add_zero, add_zero, Nat.cast_zero, add_zero,
      Real.fallingPow_def, show (1 : ℝ) - (-(1 / 2 : ℝ) + 1) + 1 = 3 / 2 by norm_num,
      show (3 / 2 : ℝ) - (-(1 / 2 : ℝ) - 1) = 3 by norm_num, hGneg_half, hG32, hG3]
    field_simp [hGne_half]
    norm_num
  have hrl1 : deltaRLDiff (μ - m) (-(μ - m)) f 1 = -(1 / 8 : ℝ) := by
    rw [deltaRLDiff_eq_fwdDiff_deltaFracSum (by norm_num [μ, m]) (by norm_num [μ, m]),
      show 1 - -(μ - (m : ℝ)) = (m : ℝ) - μ by norm_num [μ, m], fwdDiff,
      show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      htrue_k 2, htrue_k 1, hmc2, Ring.multichoose_one_right]
    norm_num
  have hsum2 : ∀ g : ℝ → ℝ,
      ∑ k ∈ Finset.range m, s ^ (m - 1 - k) * (fwdDiff (1 : ℝ))^[k] g 0 = g 1 := by
    intro g
    rw [show m = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Function.iterate_zero_apply,
      Function.iterate_one, fwdDiff, zero_add, s]
    ring
  have hdl := discreteLaplace_deltaRLDiff hm0 hlo hhi hs hsumm
  rw [hsum2, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, htrue_k 1, Ring.multichoose_one_right] at hdl
  refine ⟨hμ0, hm0, hlo, hhi, hs, hsumm, ?_, ?_⟩
  · rw [hdl, hsum2, hfalse1]; linarith
  · rw [hdl, hsum2, hrl1]; linarith

/-- At `υ = 3 / 2`, `μ = 1 / 2`, `α = 0`, and `t = υ - 2 = -1 / 2`, the series with falling-power
order `(k + 1)υ - kμ - 1` and denominator `Γ((k + 1)υ - kμ)` evaluates to `2 / π`, whereas
`e_{υ - μ, υ - μ}(α, t - υ + 2)` evaluates to `1`. -/
theorem not_discreteDeltaML_three_step_eq :
    let υ : ℝ := 3 / 2
    let μ : ℝ := 1 / 2
    let α : ℝ := 0
    let t : ℝ := -(1 / 2)
    1 < υ ∧ υ < 2 ∧ 0 < μ ∧ μ < 1 ∧ |α| < 1 ∧ t = υ - 2 ∧
      (∑' k : ℕ, α ^ k *
          (t + (k : ℝ) * (υ - μ) - μ + 1).fallingPow
            (((k + 1 : ℕ) : ℝ) * υ - (k : ℝ) * μ - 1) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) * υ - (k : ℝ) * μ)) ≠
        Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2) := by
  intro υ μ α t
  have htsum : (∑' k : ℕ, α ^ k *
        (t + (k : ℝ) * (υ - μ) - μ + 1).fallingPow
          (((k + 1 : ℕ) : ℝ) * υ - (k : ℝ) * μ - 1) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * υ - (k : ℝ) * μ)) = 2 / Real.pi := by
    rw [tsum_eq_single 0 fun k hk ↦ by dsimp only [α]; rw [zero_pow hk, zero_mul, zero_div]]
    dsimp only [υ, μ, α, t]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, one_mul, zero_mul, add_zero,
      sub_zero]
    rw [show -(1 / 2 : ℝ) - 1 / 2 + 1 = 0 by norm_num,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.fallingPow_def,
      show (0 : ℝ) + 1 = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one]
    have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      have hrec := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
      rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrec
    have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hG32, Real.Gamma_one_half_eq, div_div, mul_comm (1 / 2 : ℝ) _, ← mul_assoc,
      Real.mul_self_sqrt Real.pi_pos.le]
    field_simp [hsqrt_ne, Real.pi_pos.ne']
  have hml : Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2) = 1 := by
    rw [show t - υ + 2 = (0 : ℝ) by norm_num [t, υ],
      Real.discreteDeltaML_at_zero (by norm_num [υ, μ]) (by norm_num [υ, μ]) (by norm_num [α])]
    norm_num [α]
  refine ⟨by norm_num [υ], by norm_num [υ], by norm_num [μ], by norm_num [μ], by norm_num [α],
    by norm_num [t, υ], ?_⟩
  rw [htsum, hml]
  intro hcontra
  have hmul : (2 : ℝ) = Real.pi := by
    have h2 := congrArg (· * Real.pi) hcontra
    rwa [div_mul_cancel₀ _ Real.pi_pos.ne', one_mul] at h2
  linarith [Real.pi_gt_three]

end SourceDiscrepancyWitness

end Papers.arxiv_2212_08851
