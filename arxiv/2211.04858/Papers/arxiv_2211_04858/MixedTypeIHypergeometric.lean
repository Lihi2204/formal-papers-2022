module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.HypergeometricODE
public import Papers.arxiv_2211_04858.MixedTypeI

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Type Multiple Orthogonal Polynomials (First Family): `${}_3F_3$` Representation and ODE

Formalizes Section 4.1.2 of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials
associated with the exponential integral"* (`arXiv:2211.04858`), proving every theorem under
standard Lean axioms:

1. **Hypergeometric `${}_3F_3$` expansion (`mixedTypeIFun_eq_3F3`)**: derives the explicit
   two-term `${}_3F_3` linear combination for `typeIFun ν A B` (`1 ≤ n₂`) from
   `mixedTypeIFun_rodrigues` via the Kummer–Gamma expansion of `E_{ν + 1}`, DLMF 16.3.2
   iterated fractional-power differentiation, and Kummer's first transformation.
2. **Fourth-order differential equation (`mixedTypeIFun_diff_eq`)**: proves that every mixed type
   I function (`IsMixedTypeIMOP`, covering both `1 ≤ n₂` and `n₂ = 0`) satisfies the fourth-order
   `${}_3F_3` hypergeometric ODE `diffOp3F3Neg`.
3. **Hypergeometric formula for `B_{\vec{n},\vec{m}}` (`mixedTypeI_B_eq_3F3`)**: propagates the
   Euler operator `thetaOp` up to order 4 onto `(A, B)`, extracts the `E_{ν + 1}` polynomial
   component via `linearIndependent_exp_expIntegral_over_poly`, and identifies `B` with the
   terminating `${}_3F_3` series via `eq_const_mul_hgSeries_of_diffOp3F3Neg_rpow_mul_poly`.

## Main declarations

* `mixedICoeffA`, `mixedICoeffA_def`, `mixedICoeffB`, `mixedICoeffB_def`.
* `mixedTypeIFun_eq_3F3`, `mixedTypeIFun_diff_eq`, `mixedTypeI_B_eq_3F3`,
  `mixedTypeI_B_eq_terminatingGeneralized`, `mixedTypeI_diff_eq_branch1`,
  `mixedTypeI_diff_eq_branch2`, `mixedTypeI_diff_eq_branch2_literal_counterexample`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 4.1.2, Proposition (lines 925–933): `mixedICoeffA`, `mixedICoeffB`,
    `mixedTypeIFun_eq_3F3`.
  - Section 4.1.2, fourth-order ODE, Frobenius branches, and `B_{\vec{n},\vec{m}}` formula
    (lines 946–950): `mixedTypeIFun_diff_eq`, `mixedTypeI_diff_eq_branch1`,
    `mixedTypeI_diff_eq_branch2`, `mixedTypeI_diff_eq_branch2_literal_counterexample`,
    `mixedTypeI_B_eq_3F3`, `mixedTypeI_B_eq_terminatingGeneralized`.

## Formalization notes

* In Section 4.1.2 (`MOP_ExpInt_Rev.tex`, line 948), the fourth linearly independent solution of
  the fourth-order `${}_3F_3` differential equation prints `-n₂ - α - ν + 1` as its first upper
  parameter instead of `-n₂ - β - ν + 1` (the `b₂ = β + 1` Frobenius shift of `-n₂ - ν + 1`).
  `mixedTypeI_diff_eq_branch2_literal_counterexample` refutes the literal formula under all
  standing parameter and non-resonance hypotheses, and `mixedTypeI_diff_eq_branch2` establishes
  the corrected solution.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Hypergeometric Series Helpers and `${}_3F_3$` Coefficients -/

section CoreAndSeriesHelpers

/-- First hypergeometric coefficient `𝒜_{\vec{n},\vec{m}} = (α+1)_{m₁} (β+1)_{m₂} / (ν)_{n₂}`
in the `${}_3F_3$` expansion of the mixed type I function. -/
def mixedICoeffA (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) : ℝ :=
  (ascPochhammer ℝ m₁).eval (α + 1) * (ascPochhammer ℝ m₂).eval (β + 1) /
    (ascPochhammer ℝ n₂).eval ν

/-- Definitional unfolding of `mixedICoeffA`. -/
theorem mixedICoeffA_def (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) :
    mixedICoeffA α β ν n₂ m₁ m₂ =
      (ascPochhammer ℝ m₁).eval (α + 1) * (ascPochhammer ℝ m₂).eval (β + 1) /
        (ascPochhammer ℝ n₂).eval ν := by rfl

/-- Second hypergeometric coefficient
`ℬ_{\vec{n},\vec{m}} = (α+ν+1)_{m₁} (β+ν+1)_{m₂} Γ(-ν) / (n₂ - 1)!` in the `${}_3F_3$`
expansion of the mixed type I function. -/
def mixedICoeffB (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) : ℝ :=
  (ascPochhammer ℝ m₁).eval (α + ν + 1) * (ascPochhammer ℝ m₂).eval (β + ν + 1) *
    Real.Gamma (-ν) / ((n₂ - 1)! : ℝ)

/-- Definitional unfolding of `mixedICoeffB`. -/
theorem mixedICoeffB_def (α β ν : ℝ) (n₂ m₁ m₂ : ℕ) :
    mixedICoeffB α β ν n₂ m₁ m₂ =
      (ascPochhammer ℝ m₁).eval (α + ν + 1) * (ascPochhammer ℝ m₂).eval (β + ν + 1) *
        Real.Gamma (-ν) / ((n₂ - 1)! : ℝ) := by rfl

private lemma ascPochhammer_eval_one (n : ℕ) : (ascPochhammer ℝ n).eval 1 = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma hgSeries_swap01_3 (x₀ x₁ x₂ y₀ y₁ y₂ t : ℝ) :
    hgSeries ![x₀, x₁, x₂] ![y₀, y₁, y₂] t = hgSeries ![x₁, x₀, x₂] ![y₁, y₀, y₂] t := by
  have hx : (![x₀, x₁, x₂] : Fin 3 → ℝ) = ![x₁, x₀, x₂] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  have hy : (![y₀, y₁, y₂] : Fin 3 → ℝ) = ![y₁, y₀, y₂] ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> rfl
  rw [hgSeries_def, hgSeries_def, hx, hy]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_comp_perm_upper,
    Hypergeometric.generalizedCoeff_comp_perm_lower]

private lemma hgSeries_swap12_3 (x₀ x₁ x₂ y₀ y₁ y₂ t : ℝ) :
    hgSeries ![x₀, x₁, x₂] ![y₀, y₁, y₂] t = hgSeries ![x₀, x₂, x₁] ![y₀, y₂, y₁] t := by
  have hx : (![x₀, x₁, x₂] : Fin 3 → ℝ) = ![x₀, x₂, x₁] ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> rfl
  have hy : (![y₀, y₁, y₂] : Fin 3 → ℝ) = ![y₀, y₂, y₁] ∘ Equiv.swap 1 2 := by
    funext j; fin_cases j <;> rfl
  rw [hgSeries_def, hgSeries_def, hx, hy]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_comp_perm_upper,
    Hypergeometric.generalizedCoeff_comp_perm_lower]

private lemma hgSeries_cycle_3 (x₀ x₁ x₂ y₀ y₁ y₂ t : ℝ) :
    hgSeries ![x₀, x₁, x₂] ![y₀, y₁, y₂] t = hgSeries ![x₂, x₀, x₁] ![y₂, y₀, y₁] t := by
  rw [hgSeries_swap12_3, hgSeries_swap01_3]

private lemma hgSeries_cons_cancel {a₀ c b₀ : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (x : ℝ) :
    hgSeries ![a₀, c] ![c, b₀] x = hgSeries ![a₀] ![b₀] x := by
  rw [hgSeries_def, hgSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc k
  field_simp [hne]

private lemma hgSeries_3_cancel_last {a₀ a₁ c b₀ b₁ : ℝ}
    (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (x : ℝ) :
    hgSeries ![a₀, a₁, c] ![b₀, b₁, c] x = hgSeries ![a₀, a₁] ![b₀, b₁] x := by
  rw [hgSeries_def, hgSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hne : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc k
  field_simp [hne]

private lemma hgSeries_empty_eq_exp (x : ℝ) : hgSeries ![] ![] x = Real.exp x := by
  rw [hgSeries_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def]
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma hgSeriesC_one_eq_kummerM (a b z : ℂ) :
    hgSeriesC ![a] ![b] z = Complex.kummerM a b z := by
  rw [hgSeriesC_def, Complex.kummerM_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  ring

private lemma exp_neg_mul_hgSeries_1F1 (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b + (k : ℝ) ≠ 0) (t : ℝ) :
    Real.exp (-t) * hgSeries ![a] ![b] t = hgSeries ![b - a] ![b] (-t) := by
  have hbC : ∀ k : ℕ, (b : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ hb k (by exact_mod_cast h)
  have hkm := Complex.kummerM_kummer_transform (a : ℂ) hbC (t : ℂ)
  have hmul := congr_arg (fun z : ℂ ↦ Complex.exp (-(t : ℂ)) * z) hkm
  have hexp1 : Complex.exp (-(t : ℂ)) * Complex.exp (t : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [← mul_assoc, hexp1, one_mul] at hmul
  have hre := congr_arg Complex.re hmul
  have hL : (Complex.exp (-(t : ℂ)) * Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ)).re =
      Real.exp (-t) * hgSeries ![a] ![b] t := by
    have hhg : Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ) =
        ((hgSeries ![a] ![b] t : ℝ) : ℂ) := by
      rw [hgSeries_ofReal]
      have ha' : (fun i : Fin 1 ↦ (![a] i : ℂ)) = ![(a : ℂ)] := by
        funext i; fin_cases i; rfl
      have hb' : (fun j : Fin 1 ↦ (![b] j : ℂ)) = ![(b : ℂ)] := by
        funext j; fin_cases j; rfl
      rw [ha', hb', hgSeriesC_one_eq_kummerM]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, hhg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR : (Complex.kummerM ((b : ℂ) - (a : ℂ)) (b : ℂ) (-(t : ℂ))).re =
      hgSeries ![b - a] ![b] (-t) := by
    have hhg : Complex.kummerM ((b : ℂ) - (a : ℂ)) (b : ℂ) (-(t : ℂ)) =
        ((hgSeries ![b - a] ![b] (-t) : ℝ) : ℂ) := by
      rw [hgSeries_ofReal]
      have ha' : (fun i : Fin 1 ↦ (![b - a] i : ℂ)) = ![(b : ℂ) - (a : ℂ)] := by
        funext i; fin_cases i; simp
      have hb' : (fun j : Fin 1 ↦ (![b] j : ℂ)) = ![(b : ℂ)] := by
        funext j; fin_cases j; rfl
      rw [ha', hb', Complex.ofReal_neg, hgSeriesC_one_eq_kummerM]
    rw [hhg, Complex.ofReal_re]
  rw [hL, hR] at hre
  exact hre

private lemma exp_mul_expIntegral_eq_hgSeries {ν : ℝ} (hν : ∀ k : ℤ, ν ≠ k) {t : ℝ}
    (ht : 0 < t) :
    Real.exp t * expIntegral (ν + 1) t =
      Real.Gamma (-ν) * (t ^ ν * hgSeries ![] ![] t) + ν⁻¹ * hgSeries ![1] ![1 - ν] t := by
  have hz : ∀ k : ℕ, (1 : ℂ) - ((ν + 1 : ℝ) : ℂ) ≠ -(k : ℂ) := fun k h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re,
      Complex.natCast_re] at hre
    exact hν (k : ℤ) (by push_cast; linarith)
  have hkm := Complex.expIntegralTail_eq_Gamma_sub_exp_mul_kummerM hz ht
  have hmul := congr_arg (fun z : ℂ ↦ Complex.exp (t : ℂ) * z) hkm
  have hexp : Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1 : (1 : ℂ) - ((ν + 1 : ℝ) : ℂ) = ((-ν : ℝ) : ℂ) := by push_cast; ring
  have h2 : (2 : ℂ) - ((ν + 1 : ℝ) : ℂ) = ((1 - ν : ℝ) : ℂ) := by push_cast; ring
  have h3 : ((ν + 1 : ℝ) : ℂ) - 1 = (ν : ℂ) := by push_cast; ring
  have hhg1 : Complex.kummerM 1 ((1 - ν : ℝ) : ℂ) (t : ℂ) =
      ((hgSeries ![1] ![1 - ν] t : ℝ) : ℂ) := by
    rw [hgSeries_ofReal]
    have ha' : (fun i : Fin 1 ↦ (![(1 : ℝ)] i : ℂ)) = ![1] := by
      funext i; fin_cases i; simp
    have hb' : (fun j : Fin 1 ↦ (![1 - ν] j : ℂ)) = ![((1 - ν : ℝ) : ℂ)] := by
      funext j; fin_cases j; rfl
    rw [ha', hb', hgSeriesC_one_eq_kummerM]
  have hre := congr_arg Complex.re hmul
  have hL : (Complex.exp (t : ℂ) * Complex.expIntegralTail ((ν + 1 : ℝ) : ℂ) t).re =
      Real.exp t * expIntegral (ν + 1) t := by
    rw [← Complex.ofReal_exp, Complex.re_ofReal_mul, expIntegral_eq_re_expIntegralTail (ν + 1) ht]
  have hR : (Complex.exp (t : ℂ) * (Complex.Gamma (1 - ((ν + 1 : ℝ) : ℂ)) *
        (t : ℂ) ^ (((ν + 1 : ℝ) : ℂ) - 1) -
      Complex.exp (-(t : ℂ)) / (1 - ((ν + 1 : ℝ) : ℂ)) *
        Complex.kummerM 1 (2 - ((ν + 1 : ℝ) : ℂ)) (t : ℂ))).re =
      Real.Gamma (-ν) * (t ^ ν * hgSeries ![] ![] t) + ν⁻¹ * hgSeries ![1] ![1 - ν] t := by
    have hsplit : Complex.exp (t : ℂ) * (Complex.Gamma (1 - ((ν + 1 : ℝ) : ℂ)) *
          (t : ℂ) ^ (((ν + 1 : ℝ) : ℂ) - 1) -
        Complex.exp (-(t : ℂ)) / (1 - ((ν + 1 : ℝ) : ℂ)) *
          Complex.kummerM 1 (2 - ((ν + 1 : ℝ) : ℂ)) (t : ℂ)) =
        (((Real.Gamma (-ν) * (t ^ ν * hgSeries ![] ![] t) +
          ν⁻¹ * hgSeries ![1] ![1 - ν] t : ℝ) : ℝ) : ℂ) := by
      rw [h1, h2, h3, Complex.Gamma_ofReal, hhg1, ← Complex.ofReal_cpow ht.le]
      have hsub : Complex.exp (t : ℂ) * ((Complex.exp (-(t : ℂ)) / ((-ν : ℝ) : ℂ)) *
            ((hgSeries ![1] ![1 - ν] t : ℝ) : ℂ)) =
          ((-(ν⁻¹ * hgSeries ![1] ![1 - ν] t) : ℝ) : ℂ) := by
        calc Complex.exp (t : ℂ) * ((Complex.exp (-(t : ℂ)) / ((-ν : ℝ) : ℂ)) *
              ((hgSeries ![1] ![1 - ν] t : ℝ) : ℂ))
            = (Complex.exp (t : ℂ) * Complex.exp (-(t : ℂ))) *
                ((hgSeries ![1] ![1 - ν] t : ℝ) : ℂ) / ((-ν : ℝ) : ℂ) := by ring
          _ = ((hgSeries ![1] ![1 - ν] t : ℝ) : ℂ) / ((-ν : ℝ) : ℂ) := by rw [hexp, one_mul]
          _ = ((hgSeries ![1] ![1 - ν] t / (-ν) : ℝ) : ℂ) := by push_cast; rfl
          _ = ((-(ν⁻¹ * hgSeries ![1] ![1 - ν] t) : ℝ) : ℂ) := by
              congr 1; rw [div_neg, div_eq_mul_inv, mul_comm]
      rw [mul_sub, hsub, ← Complex.ofReal_exp, hgSeries_empty_eq_exp]
      push_cast; ring
    rw [hsplit, Complex.ofReal_re]
  rw [hL, hR] at hre
  exact hre

end CoreAndSeriesHelpers

/-! ### 2. `${}_3F_3$` Representation of `typeIFun` -/

section Hypergeometric3F3

/-- **Mixed type I `${}_3F_3$` representation**: for `-1 < α, β, α + ν, β + ν`, `ν ∉ ℤ`,
`1 ≤ n₂`, `(A, B)` realizing `mixedTypeIMellin α β ν n₂ m₁ m₂` on `max 0 (-ν) < s`, and `0 < x`,
`typeIFun ν A B x` equals the explicit two-term `${}_3F_3` linear combination with coefficients
`mixedICoeffA` and `mixedICoeffB`. -/
theorem mixedTypeIFun_eq_3F3 {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hν : ∀ k : ℤ, ν ≠ k)
    {n₂ m₁ m₂ : ℕ} (hn₂ : 1 ≤ n₂) {A B : ℝ[X]}
    (hM : ∀ s : ℝ, max 0 (-ν) < s →
      realMellin (typeIFun ν A B) s = mixedTypeIMellin α β ν n₂ m₁ m₂ s)
    {x : ℝ} (hx : 0 < x) :
    typeIFun ν A B x =
      mixedICoeffA α β ν n₂ m₁ m₂ *
        hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1), -(n₂ : ℝ) - ν + 1]
          ![α + 1, β + 1, -ν + 1] (-x) +
      mixedICoeffB α β ν n₂ m₁ m₂ *
        hgSeries ![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)]
          ![ν + 1, α + ν + 1, β + ν + 1] (-x) * x ^ ν := by
  set N : ℕ := n₂ - 1 with hN_def
  have hN1 : N + 1 = n₂ := Nat.sub_add_cancel hn₂
  have hN_cast : (N : ℝ) + 1 = (n₂ : ℝ) := by exact_mod_cast hN1
  have hν_neg : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
    hν (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
  have hν_add1 : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hν (-((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have h1_sub_ν : ∀ k : ℕ, 1 - ν + (k : ℝ) ≠ 0 := fun k h ↦
    hν (((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hneg_ν_add1 : ∀ k : ℕ, -ν + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hν (((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hα1 : ∀ k : ℕ, α + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ1 : ∀ k : ℕ, β + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hαν1 : ∀ k : ℕ, α + ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβν1 : ∀ k : ℕ, β + ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrod := mixedTypeIFun_rodrigues hn₂ hν_neg hM hx
  have hinner_u : (fun u : ℝ ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
        iteratedDeriv N (fun v ↦ v ^ N * (Real.exp v * expIntegral (ν + 1) v)) u) =ᶠ[𝓝 x]
      fun u : ℝ ↦
        Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
          (u ^ ((m₂ : ℝ) + β + ν) * hgSeries ![-(n₂ : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * u)) +
        ν⁻¹ * (N ! : ℝ) *
          (u ^ ((m₂ : ℝ) + β) * hgSeries ![-(n₂ : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * u)) := by
    filter_upwards [eventually_gt_nhds hx] with u hu
    have hsplit_v : (fun v : ℝ ↦ v ^ N * (Real.exp v * expIntegral (ν + 1) v)) =ᶠ[𝓝 u]
        fun v : ℝ ↦
          Real.Gamma (-ν) * (v ^ (ν + (N : ℝ)) * hgSeries ![] ![] v) +
          ν⁻¹ * (v ^ (N : ℝ) * hgSeries ![1] ![1 - ν] v) := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      have hpow1 : v ^ (N : ℝ) * v ^ ν = v ^ (ν + (N : ℝ)) := by
        rw [← Real.rpow_add hv, add_comm]
      have hpow2 : (v ^ N : ℝ) = v ^ (N : ℝ) := (Real.rpow_natCast v N).symm
      rw [exp_mul_expIntegral_eq_hgSeries hν hv, mul_add, hpow2]
      calc v ^ (N : ℝ) * (Real.Gamma (-ν) * (v ^ ν * hgSeries ![] ![] v)) +
            v ^ (N : ℝ) * (ν⁻¹ * hgSeries ![1] ![1 - ν] v)
          = Real.Gamma (-ν) * ((v ^ (N : ℝ) * v ^ ν) * hgSeries ![] ![] v) +
            ν⁻¹ * (v ^ (N : ℝ) * hgSeries ![1] ![1 - ν] v) := by ring
        _ = Real.Gamma (-ν) * (v ^ (ν + (N : ℝ)) * hgSeries ![] ![] v) +
            ν⁻¹ * (v ^ (N : ℝ) * hgSeries ![1] ![1 - ν] v) := by rw [hpow1]
    have hcd_hg0 : ContDiff ℝ (⊤ : ℕ∞) (hgSeries ![] ![] : ℝ → ℝ) :=
      contDiff_hgSeries (le_refl 0) fun j ↦ j.elim0
    have hcd_hg1 : ContDiff ℝ (⊤ : ℕ∞) (hgSeries ![1] ![1 - ν]) :=
      contDiff_hgSeries (le_refl 1) fun j k ↦ by fin_cases j; simpa using h1_sub_ν k
    have hcd1 : ContDiffAt ℝ N
        (fun v : ℝ ↦ Real.Gamma (-ν) * (v ^ (ν + (N : ℝ)) * hgSeries ![] ![] v)) u :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hu.ne').mul
        (hcd_hg0.contDiffAt.of_le (by simp)))
    have hcd2 : ContDiffAt ℝ N (fun v : ℝ ↦ ν⁻¹ * (v ^ (N : ℝ) * hgSeries ![1] ![1 - ν] v)) u :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hu.ne').mul
        (hcd_hg1.contDiffAt.of_le (by simp)))
    have hder1 : iteratedDeriv N
        (fun v : ℝ ↦ Real.Gamma (-ν) * (v ^ (ν + (N : ℝ)) * hgSeries ![] ![] v)) u =
        Real.Gamma (-ν) * ((ascPochhammer ℝ N).eval (ν + 1) * u ^ ν *
          hgSeries ![ν + (n₂ : ℝ)] ![ν + 1] u) := by
      rw [iteratedDeriv_const_mul_field]
      have hd1 := iteratedDeriv_rpow_mul_hgSeries (le_refl 0) (ν + (N : ℝ)) N
        (a := ![]) (b := ![]) (fun j ↦ j.elim0)
        (fun k ↦ by
          rw [show ν + (N : ℝ) + 1 - (N : ℝ) + (k : ℝ) = ν + 1 + (k : ℝ) by ring]
          exact hν_add1 k) hu
      have hcons_a1 : (Fin.cons (ν + (N : ℝ) + 1) ![] : Fin 1 → ℝ) = ![ν + (n₂ : ℝ)] := by
        funext i; fin_cases i; simp [← hN_cast]; ring
      have hcons_b1 : (Fin.cons (ν + (N : ℝ) + 1 - (N : ℝ)) ![] : Fin 1 → ℝ) = ![ν + 1] := by
        funext j; fin_cases j; simp; ring
      rw [hd1, add_sub_cancel_right, hcons_a1, hcons_b1]
    have hder2 : iteratedDeriv N (fun v : ℝ ↦ ν⁻¹ * (v ^ (N : ℝ) * hgSeries ![1] ![1 - ν] v)) u =
        ν⁻¹ * ((N ! : ℝ) * hgSeries ![(n₂ : ℝ)] ![1 - ν] u) := by
      rw [iteratedDeriv_const_mul_field]
      have hd2 := iteratedDeriv_rpow_mul_hgSeries (le_refl 1) (N : ℝ) N
        (a := ![1]) (b := ![1 - ν]) (fun j k ↦ by fin_cases j; simpa using h1_sub_ν k)
        (fun k ↦ by
          rw [show (N : ℝ) + 1 - (N : ℝ) + (k : ℝ) = 1 + (k : ℝ) by ring]
          positivity) hu
      have hcons_a2 : (Fin.cons ((N : ℝ) + 1) ![1] : Fin 2 → ℝ) = ![(n₂ : ℝ), 1] := by
        funext i; fin_cases i <;> simp [hN_cast]
      have hcons_b2 : (Fin.cons ((N : ℝ) + 1 - (N : ℝ)) ![1 - ν] : Fin 2 → ℝ) = ![1, 1 - ν] := by
        funext j; fin_cases j <;> simp
      rw [hd2, sub_self, zero_add, Real.rpow_zero, mul_one, ascPochhammer_eval_one, hcons_a2,
        hcons_b2, hgSeries_cons_cancel (fun k ↦ by positivity)]
    rw [hsplit_v.iteratedDeriv_eq N, iteratedDeriv_fun_add hcd1 hcd2, hder1, hder2]
    have hk1 := exp_neg_mul_hgSeries_1F1 (ν + (n₂ : ℝ)) hν_add1 u
    have hk2 := exp_neg_mul_hgSeries_1F1 (n₂ : ℝ) h1_sub_ν u
    rw [show (ν + 1) - (ν + (n₂ : ℝ)) = -(n₂ : ℝ) + 1 by ring] at hk1
    rw [show (1 - ν) - (n₂ : ℝ) = -(n₂ : ℝ) - ν + 1 by ring,
      show (1 - ν : ℝ) = -ν + 1 by ring] at hk2
    have hpow_u : u ^ ((m₂ : ℝ) + β) * u ^ ν = u ^ ((m₂ : ℝ) + β + ν) := by
      rw [← Real.rpow_add hu]
    have hres1 : u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
          (Real.Gamma (-ν) * ((ascPochhammer ℝ N).eval (ν + 1) * u ^ ν *
            hgSeries ![ν + (n₂ : ℝ)] ![ν + 1] u)) =
        Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
          (u ^ ((m₂ : ℝ) + β + ν) * hgSeries ![-(n₂ : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * u)) := by
      rw [neg_one_mul]
      calc u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
            (Real.Gamma (-ν) * ((ascPochhammer ℝ N).eval (ν + 1) * u ^ ν *
              hgSeries ![ν + (n₂ : ℝ)] ![ν + 1] u))
          = Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
              ((u ^ ((m₂ : ℝ) + β) * u ^ ν) *
                (Real.exp (-u) * hgSeries ![ν + (n₂ : ℝ)] ![ν + 1] u)) := by ring
        _ = _ := by rw [hpow_u, hk1]
    have hres2 : u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
          (ν⁻¹ * ((N ! : ℝ) * hgSeries ![(n₂ : ℝ)] ![1 - ν] u)) =
        ν⁻¹ * (N ! : ℝ) *
          (u ^ ((m₂ : ℝ) + β) * hgSeries ![-(n₂ : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * u)) := by
      rw [neg_one_mul, show (1 - ν : ℝ) = -ν + 1 by ring]
      calc u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
            (ν⁻¹ * ((N ! : ℝ) * hgSeries ![(n₂ : ℝ)] ![-ν + 1] u))
          = ν⁻¹ * (N ! : ℝ) *
              (u ^ ((m₂ : ℝ) + β) * (Real.exp (-u) * hgSeries ![(n₂ : ℝ)] ![-ν + 1] u)) := by ring
        _ = _ := by rw [hk2]
    rw [mul_add, hres1, hres2]
  have hinner_t : (fun t : ℝ ↦ t ^ ((m₁ : ℝ) + α - β) *
        iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
          iteratedDeriv N (fun v ↦ v ^ N * (Real.exp v * expIntegral (ν + 1) v)) u) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
          (ascPochhammer ℝ m₂).eval (β + ν + 1) *
          (t ^ ((m₁ : ℝ) + α + ν) *
            hgSeries ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] ![β + ν + 1, ν + 1] ((-1 : ℝ) * t)) +
        ν⁻¹ * (N ! : ℝ) * (ascPochhammer ℝ m₂).eval (β + 1) *
          (t ^ ((m₁ : ℝ) + α) *
            hgSeries ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] ![β + 1, -ν + 1] ((-1 : ℝ) * t)) := by
    filter_upwards [hinner_u.eventuallyEq_nhds, eventually_gt_nhds hx] with t h₂t ht
    have hcd_g1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ ↦ hgSeries ![-(n₂ : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * u)) :=
      (contDiff_hgSeries (le_refl 1) fun j k ↦ by fin_cases j; simpa using hν_add1 k).comp
        (contDiff_const.mul contDiff_id)
    have hcd_g2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ ↦ hgSeries ![-(n₂ : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * u)) :=
      (contDiff_hgSeries (le_refl 1) fun j k ↦ by fin_cases j; simpa using hneg_ν_add1 k).comp
        (contDiff_const.mul contDiff_id)
    have hcd_u1 : ContDiffAt ℝ m₂ (fun u : ℝ ↦
        Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
          (u ^ ((m₂ : ℝ) + β + ν) * hgSeries ![-(n₂ : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * u))) t :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne ht.ne').mul
        (hcd_g1.contDiffAt.of_le (by simp)))
    have hcd_u2 : ContDiffAt ℝ m₂ (fun u : ℝ ↦
        ν⁻¹ * (N ! : ℝ) *
          (u ^ ((m₂ : ℝ) + β) * hgSeries ![-(n₂ : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * u))) t :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne ht.ne').mul
        (hcd_g2.contDiffAt.of_le (by simp)))
    have hd_u1 := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 1) ((m₂ : ℝ) + β + ν) (-1) m₂
      (a := ![-(n₂ : ℝ) + 1]) (b := ![ν + 1])
      (fun j k ↦ by fin_cases j; simpa using hν_add1 k)
      (fun k ↦ by
        rw [show (m₂ : ℝ) + β + ν + 1 - (m₂ : ℝ) + (k : ℝ) = β + ν + 1 + (k : ℝ) by ring]
        exact hβν1 k) ht
    have hd_u2 := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 1) ((m₂ : ℝ) + β) (-1) m₂
      (a := ![-(n₂ : ℝ) - ν + 1]) (b := ![-ν + 1])
      (fun j k ↦ by fin_cases j; simpa using hneg_ν_add1 k)
      (fun k ↦ by
        rw [show (m₂ : ℝ) + β + 1 - (m₂ : ℝ) + (k : ℝ) = β + 1 + (k : ℝ) by ring]
        exact hβ1 k) ht
    have ha_u1 : (Fin.cons ((m₂ : ℝ) + β + ν + 1) ![-(n₂ : ℝ) + 1] : Fin 2 → ℝ) =
        ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] := by funext i; fin_cases i <;> rfl
    have hb_u1 : (Fin.cons ((m₂ : ℝ) + β + ν + 1 - (m₂ : ℝ)) ![ν + 1] : Fin 2 → ℝ) =
        ![β + ν + 1, ν + 1] := by funext j; fin_cases j <;> simp; ring
    have ha_u2 : (Fin.cons ((m₂ : ℝ) + β + 1) ![-(n₂ : ℝ) - ν + 1] : Fin 2 → ℝ) =
        ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] := by funext i; fin_cases i <;> rfl
    have hb_u2 : (Fin.cons ((m₂ : ℝ) + β + 1 - (m₂ : ℝ)) ![-ν + 1] : Fin 2 → ℝ) =
        ![β + 1, -ν + 1] := by funext j; fin_cases j <;> simp; ring
    rw [ha_u1, hb_u1,
      show (m₂ : ℝ) + β + ν - (m₂ : ℝ) + 1 = β + ν + 1 by ring,
      show (m₂ : ℝ) + β + ν - (m₂ : ℝ) = β + ν by ring] at hd_u1
    rw [ha_u2, hb_u2,
      show (m₂ : ℝ) + β - (m₂ : ℝ) + 1 = β + 1 by ring,
      show (m₂ : ℝ) + β - (m₂ : ℝ) = β by ring] at hd_u2
    rw [h₂t.iteratedDeriv_eq m₂, iteratedDeriv_fun_add hcd_u1 hcd_u2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hd_u1, hd_u2]
    have hpow_t1 : t ^ ((m₁ : ℝ) + α - β) * t ^ (β + ν) = t ^ ((m₁ : ℝ) + α + ν) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hpow_t2 : t ^ ((m₁ : ℝ) + α - β) * t ^ β = t ^ ((m₁ : ℝ) + α) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [mul_add]
    congr 1
    · calc t ^ ((m₁ : ℝ) + α - β) *
            (Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
              ((ascPochhammer ℝ m₂).eval (β + ν + 1) * t ^ (β + ν) *
                hgSeries ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] ![β + ν + 1, ν + 1]
                  ((-1 : ℝ) * t)))
          = Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
              (ascPochhammer ℝ m₂).eval (β + ν + 1) *
              ((t ^ ((m₁ : ℝ) + α - β) * t ^ (β + ν)) *
                hgSeries ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] ![β + ν + 1, ν + 1]
                  ((-1 : ℝ) * t)) := by ring
        _ = _ := by rw [hpow_t1]
    · calc t ^ ((m₁ : ℝ) + α - β) *
            (ν⁻¹ * (N ! : ℝ) * ((ascPochhammer ℝ m₂).eval (β + 1) * t ^ β *
              hgSeries ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] ![β + 1, -ν + 1] ((-1 : ℝ) * t)))
          = ν⁻¹ * (N ! : ℝ) * (ascPochhammer ℝ m₂).eval (β + 1) *
              ((t ^ ((m₁ : ℝ) + α - β) * t ^ β) *
                hgSeries ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] ![β + 1, -ν + 1]
                  ((-1 : ℝ) * t)) := by ring
        _ = _ := by rw [hpow_t2]
  have hcd_f1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
      hgSeries ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] ![β + ν + 1, ν + 1] ((-1 : ℝ) * t)) :=
    (contDiff_hgSeries (le_refl 2) fun j k ↦ by
      fin_cases j
      · simpa using hβν1 k
      · simpa using hν_add1 k).comp (contDiff_const.mul contDiff_id)
  have hcd_f2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
      hgSeries ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] ![β + 1, -ν + 1] ((-1 : ℝ) * t)) :=
    (contDiff_hgSeries (le_refl 2) fun j k ↦ by
      fin_cases j
      · simpa using hβ1 k
      · simpa using hneg_ν_add1 k).comp (contDiff_const.mul contDiff_id)
  have hcd_T1 : ContDiffAt ℝ m₁ (fun t : ℝ ↦
      Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
        (ascPochhammer ℝ m₂).eval (β + ν + 1) *
        (t ^ ((m₁ : ℝ) + α + ν) *
          hgSeries ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] ![β + ν + 1, ν + 1] ((-1 : ℝ) * t)))
      x :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      (hcd_f1.contDiffAt.of_le (by simp)))
  have hcd_T2 : ContDiffAt ℝ m₁ (fun t : ℝ ↦
      ν⁻¹ * (N ! : ℝ) * (ascPochhammer ℝ m₂).eval (β + 1) *
        (t ^ ((m₁ : ℝ) + α) *
          hgSeries ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] ![β + 1, -ν + 1] ((-1 : ℝ) * t))) x :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      (hcd_f2.contDiffAt.of_le (by simp)))
  have hd_outer1 := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 2) ((m₁ : ℝ) + α + ν) (-1) m₁
    (a := ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1]) (b := ![β + ν + 1, ν + 1])
    (fun j k ↦ by
      fin_cases j
      · simpa using hβν1 k
      · simpa using hν_add1 k)
    (fun k ↦ by
      rw [show (m₁ : ℝ) + α + ν + 1 - (m₁ : ℝ) + (k : ℝ) = α + ν + 1 + (k : ℝ) by ring]
      exact hαν1 k) hx
  have hd_outer2 := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 2) ((m₁ : ℝ) + α) (-1) m₁
    (a := ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1]) (b := ![β + 1, -ν + 1])
    (fun j k ↦ by
      fin_cases j
      · simpa using hβ1 k
      · simpa using hneg_ν_add1 k)
    (fun k ↦ by
      rw [show (m₁ : ℝ) + α + 1 - (m₁ : ℝ) + (k : ℝ) = α + 1 + (k : ℝ) by ring]
      exact hα1 k) hx
  have ha_o1 : (Fin.cons ((m₁ : ℝ) + α + ν + 1) ![(m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] :
      Fin 3 → ℝ) = ![(m₁ : ℝ) + α + ν + 1, (m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] := by
    funext i; fin_cases i <;> rfl
  have hb_o1 : (Fin.cons ((m₁ : ℝ) + α + ν + 1 - (m₁ : ℝ)) ![β + ν + 1, ν + 1] :
      Fin 3 → ℝ) = ![α + ν + 1, β + ν + 1, ν + 1] := by
    funext j; fin_cases j <;> simp; ring
  have ha_o2 : (Fin.cons ((m₁ : ℝ) + α + 1) ![(m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] :
      Fin 3 → ℝ) = ![(m₁ : ℝ) + α + 1, (m₂ : ℝ) + β + 1, -(n₂ : ℝ) - ν + 1] := by
    funext i; fin_cases i <;> rfl
  have hb_o2 : (Fin.cons ((m₁ : ℝ) + α + 1 - (m₁ : ℝ)) ![β + 1, -ν + 1] :
      Fin 3 → ℝ) = ![α + 1, β + 1, -ν + 1] := by
    funext j; fin_cases j <;> simp; ring
  rw [ha_o1, hb_o1, neg_one_mul,
    show (m₁ : ℝ) + α + ν - (m₁ : ℝ) + 1 = α + ν + 1 by ring,
    show (m₁ : ℝ) + α + ν - (m₁ : ℝ) = α + ν by ring,
    hgSeries_cycle_3 ((m₁ : ℝ) + α + ν + 1) ((m₂ : ℝ) + β + ν + 1) (-(n₂ : ℝ) + 1)
      (α + ν + 1) (β + ν + 1) (ν + 1) (-x)] at hd_outer1
  rw [ha_o2, hb_o2, neg_one_mul,
    show (m₁ : ℝ) + α - (m₁ : ℝ) + 1 = α + 1 by ring,
    show (m₁ : ℝ) + α - (m₁ : ℝ) = α by ring] at hd_outer2
  have houter : iteratedDeriv m₁ (fun t ↦ t ^ ((m₁ : ℝ) + α - β) *
        iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u) *
          iteratedDeriv N (fun v ↦ v ^ N * (Real.exp v * expIntegral (ν + 1) v)) u) t) x =
      Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
        (ascPochhammer ℝ m₂).eval (β + ν + 1) *
        ((ascPochhammer ℝ m₁).eval (α + ν + 1) * x ^ (α + ν) *
          hgSeries ![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)]
            ![ν + 1, α + ν + 1, β + ν + 1] (-x)) +
      ν⁻¹ * (N ! : ℝ) * (ascPochhammer ℝ m₂).eval (β + 1) *
        ((ascPochhammer ℝ m₁).eval (α + 1) * x ^ α *
          hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1), -(n₂ : ℝ) - ν + 1]
            ![α + 1, β + 1, -ν + 1] (-x)) := by
    rw [hinner_t.iteratedDeriv_eq m₁, iteratedDeriv_fun_add hcd_T1 hcd_T2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    exact congrArg₂ (· + ·) (congrArg _ hd_outer1) (congrArg _ hd_outer2)
  rw [← hN_def] at hrod
  rw [hrod, houter]
  have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hpoch_N : (ascPochhammer ℝ N).eval (ν + 1) ≠ 0 := ascPochhammer_eval_ne_zero hν_add1 N
  have hpoch_n₂ : (ascPochhammer ℝ n₂).eval ν = ν * (ascPochhammer ℝ N).eval (ν + 1) := by
    rw [← hN1, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  have hν_ne : ν ≠ 0 := by simpa using hν 0
  have hx_a : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hx_av : x ^ (-α) * x ^ (α + ν) = x ^ ν := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [mixedICoeffA_def, mixedICoeffB_def, ← hN_def, hpoch_n₂]
  calc 1 / ((N ! : ℝ) * (ascPochhammer ℝ N).eval (ν + 1)) * x ^ (-α) *
        (Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
          (ascPochhammer ℝ m₂).eval (β + ν + 1) *
          ((ascPochhammer ℝ m₁).eval (α + ν + 1) * x ^ (α + ν) *
            hgSeries ![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)]
              ![ν + 1, α + ν + 1, β + ν + 1] (-x)) +
        ν⁻¹ * (N ! : ℝ) * (ascPochhammer ℝ m₂).eval (β + 1) *
          ((ascPochhammer ℝ m₁).eval (α + 1) * x ^ α *
            hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1), -(n₂ : ℝ) - ν + 1]
              ![α + 1, β + 1, -ν + 1] (-x)))
      = (1 / ((N ! : ℝ) * (ascPochhammer ℝ N).eval (ν + 1)) *
          (ν⁻¹ * (N ! : ℝ) * (ascPochhammer ℝ m₂).eval (β + 1) *
            (ascPochhammer ℝ m₁).eval (α + 1) *
            hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1), -(n₂ : ℝ) - ν + 1]
              ![α + 1, β + 1, -ν + 1] (-x)) *
          (x ^ (-α) * x ^ α)) +
        (1 / ((N ! : ℝ) * (ascPochhammer ℝ N).eval (ν + 1)) *
          (Real.Gamma (-ν) * (ascPochhammer ℝ N).eval (ν + 1) *
            (ascPochhammer ℝ m₂).eval (β + ν + 1) * (ascPochhammer ℝ m₁).eval (α + ν + 1) *
            hgSeries ![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)]
              ![ν + 1, α + ν + 1, β + ν + 1] (-x)) *
          (x ^ (-α) * x ^ (α + ν))) := by ring
    _ = _ := by rw [hx_a, hx_av]; field_simp [hNf, hpoch_N, hν_ne]

end Hypergeometric3F3

/-! ### 3. Fourth-Order Differential Equation and `B_{\vec{n},\vec{m}}` `${}_3F_3$` Formula -/

section DiffEqAndPolyB

private lemma multiLaguerreII_mul_exp_neg_eq_2F2 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m₁ m₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    (-1 : ℝ) ^ (m₁ + m₂) * ((multiLaguerreII α β m₁ m₂).eval x * Real.exp (-x)) =
      (ascPochhammer ℝ m₁).eval (α + 1) * (ascPochhammer ℝ m₂).eval (β + 1) *
        hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1)] ![α + 1, β + 1] (-x) := by
  have hα1 : ∀ k : ℕ, α + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ1 : ∀ k : ℕ, β + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrod := multiLaguerreII_rodrigues α β m₁ m₂ hx
  have hsign : (-1 : ℝ) ^ (m₁ + m₂) * (-1 : ℝ) ^ (m₁ + m₂) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinner : (fun t : ℝ ↦ t ^ ((m₁ : ℝ) + α - β) *
        iteratedDeriv m₂ (fun u ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u)) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        (ascPochhammer ℝ m₂).eval (β + 1) *
          (t ^ ((m₁ : ℝ) + α) * hgSeries ![(m₂ : ℝ) + β + 1] ![β + 1] ((-1 : ℝ) * t)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hfun_u : (fun u : ℝ ↦ u ^ ((m₂ : ℝ) + β) * Real.exp (-u)) =
        fun u ↦ u ^ ((m₂ : ℝ) + β) * hgSeries ![] ![] ((-1 : ℝ) * u) := by
      funext u; rw [neg_one_mul, hgSeries_empty_eq_exp]
    have hd_u := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 0) ((m₂ : ℝ) + β) (-1) m₂
      (a := ![]) (b := ![]) (fun j ↦ j.elim0)
      (fun k ↦ by
        rw [show (m₂ : ℝ) + β + 1 - (m₂ : ℝ) + (k : ℝ) = β + 1 + (k : ℝ) by ring]
        exact hβ1 k) ht
    have ha_u : (Fin.cons ((m₂ : ℝ) + β + 1) ![] : Fin 1 → ℝ) = ![(m₂ : ℝ) + β + 1] := by
      funext i; fin_cases i; rfl
    have hb_u : (Fin.cons ((m₂ : ℝ) + β + 1 - (m₂ : ℝ)) ![] : Fin 1 → ℝ) = ![β + 1] := by
      funext j; fin_cases j; simp; ring
    rw [hfun_u, hd_u, ha_u, hb_u,
      show (m₂ : ℝ) + β - (m₂ : ℝ) + 1 = β + 1 by ring,
      show (m₂ : ℝ) + β - (m₂ : ℝ) = β by ring]
    have hpow : t ^ ((m₁ : ℝ) + α - β) * t ^ β = t ^ ((m₁ : ℝ) + α) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc t ^ ((m₁ : ℝ) + α - β) *
          ((ascPochhammer ℝ m₂).eval (β + 1) * t ^ β *
            hgSeries ![(m₂ : ℝ) + β + 1] ![β + 1] ((-1 : ℝ) * t))
        = (ascPochhammer ℝ m₂).eval (β + 1) *
            ((t ^ ((m₁ : ℝ) + α - β) * t ^ β) *
              hgSeries ![(m₂ : ℝ) + β + 1] ![β + 1] ((-1 : ℝ) * t)) := by ring
      _ = _ := by rw [hpow]
  have hd_outer := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 1) ((m₁ : ℝ) + α) (-1) m₁
    (a := ![(m₂ : ℝ) + β + 1]) (b := ![β + 1])
    (fun j k ↦ by fin_cases j; simpa using hβ1 k)
    (fun k ↦ by
      rw [show (m₁ : ℝ) + α + 1 - (m₁ : ℝ) + (k : ℝ) = α + 1 + (k : ℝ) by ring]
      exact hα1 k) hx
  have ha_o : (Fin.cons ((m₁ : ℝ) + α + 1) ![(m₂ : ℝ) + β + 1] : Fin 2 → ℝ) =
      ![(m₁ : ℝ) + α + 1, (m₂ : ℝ) + β + 1] := by funext i; fin_cases i <;> rfl
  have hb_o : (Fin.cons ((m₁ : ℝ) + α + 1 - (m₁ : ℝ)) ![β + 1] : Fin 2 → ℝ) =
      ![α + 1, β + 1] := by funext j; fin_cases j <;> simp; ring
  rw [ha_o, hb_o, neg_one_mul,
    show (m₁ : ℝ) + α - (m₁ : ℝ) + 1 = α + 1 by ring,
    show (m₁ : ℝ) + α - (m₁ : ℝ) = α by ring] at hd_outer
  have hx_a : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  rw [hrod, hinner.iteratedDeriv_eq m₁, iteratedDeriv_const_mul_field, hd_outer]
  calc (-1 : ℝ) ^ (m₁ + m₂) *
        ((-1 : ℝ) ^ (m₁ + m₂) * Real.exp x * x ^ (-α) *
          ((ascPochhammer ℝ m₂).eval (β + 1) *
            ((ascPochhammer ℝ m₁).eval (α + 1) * x ^ α *
              hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1)] ![α + 1, β + 1] (-x))) *
          Real.exp (-x))
      = ((-1 : ℝ) ^ (m₁ + m₂) * (-1 : ℝ) ^ (m₁ + m₂)) * (Real.exp x * Real.exp (-x)) *
          (x ^ (-α) * x ^ α) *
          ((ascPochhammer ℝ m₁).eval (α + 1) * (ascPochhammer ℝ m₂).eval (β + 1) *
            hgSeries ![((m₁ : ℝ) + α + 1), ((m₂ : ℝ) + β + 1)] ![α + 1, β + 1] (-x)) := by ring
    _ = _ := by rw [hsign, hexp, hx_a]; ring

private lemma contDiffAt_typeIFun (ν : ℝ) (A B : ℝ[X]) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ k (typeIFun ν A B) x := by
  have hfun : typeIFun ν A B =
      fun t ↦ A.eval t * Real.exp (-t) + B.eval t * expIntegral (ν + 1) t :=
    funext (typeIFun_def ν A B)
  rw [hfun]
  have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcdA : ContDiffAt ℝ k (fun t ↦ A.eval t) x :=
    ((contDiff_poly_eval A).contDiffAt (x := x)).of_le hle
  have hcdB : ContDiffAt ℝ k (fun t ↦ B.eval t) x :=
    ((contDiff_poly_eval B).contDiffAt (x := x)).of_le hle
  have hcdExp : ContDiffAt ℝ k (fun t ↦ Real.exp (-t)) x :=
    ((Real.contDiff_exp.comp contDiff_neg).contDiffAt (x := x)).of_le hle
  exact (hcdA.mul hcdExp).add (hcdB.mul (contDiffAt_expIntegral (ν + 1) k hx))

private lemma diffOp3F3Neg_const_mul (a₁ a₂ a₃ b₁ b₂ b₃ c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ c * f t) x =
      c * diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ f x := by
  rw [diffOp3F3Neg_def, diffOp3F3Neg_def, deriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  ring

private lemma diffOp3F3Neg_add (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun t ↦ f t + g t) x =
      diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ f x + diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ g x := by
  rw [diffOp3F3Neg_def, diffOp3F3Neg_def, diffOp3F3Neg_def,
    deriv_fun_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
    iteratedDeriv_fun_add (n := 2) (hf.of_le (by decide)) (hg.of_le (by decide)),
    iteratedDeriv_fun_add (n := 3) (hf.of_le (by decide)) (hg.of_le (by decide)),
    iteratedDeriv_fun_add hf hg]
  ring

private lemma diffOp3F3Neg_congr_nhds (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hfg : f =ᶠ[𝓝 x] g) :
    diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ f x = diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ g x := by
  rw [diffOp3F3Neg_def, diffOp3F3Neg_def, hfg.eq_of_nhds, hfg.deriv_eq,
    hfg.iteratedDeriv_eq 2, hfg.iteratedDeriv_eq 3, hfg.iteratedDeriv_eq 4]

/-- **Fourth-order `${}_3F_3$` differential equation for mixed type I functions**:
for `-1 < α, β, α + ν, β + ν`, `ν ∉ ℤ`, `α - β ∉ ℤ`, `n₂ ≤ n₁ + 1`, `n₁ + n₂ = m₁ + m₂ + 1`,
every `IsMixedTypeIMOP` pair `(A, B)` yields a function `y = typeIFun ν A B` annihilated by
`diffOp3F3Neg (m₁ + α + 1) (m₂ + β + 1) (-n₂ - ν + 1) (α + 1) (β + 1) (-ν + 1)` on `(0, ∞)`
(covering both `1 ≤ n₂` and `n₂ = 0`). -/
theorem mixedTypeIFun_diff_eq {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hν : ∀ k : ℤ, ν ≠ k) (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n₁ n₂ m₁ m₂ : ℕ} (hn : n₂ ≤ n₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    {A B : ℝ[X]} (hAB : IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B) {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg ((m₁ : ℝ) + α + 1) ((m₂ : ℝ) + β + 1) (-(n₂ : ℝ) - ν + 1)
      (α + 1) (β + 1) (-ν + 1) (typeIFun ν A B) x = 0 := by
  set a₁ : ℝ := (m₁ : ℝ) + α + 1
  set a₂ : ℝ := (m₂ : ℝ) + β + 1
  set a₃ : ℝ := -(n₂ : ℝ) - ν + 1
  set b₁ : ℝ := α + 1
  set b₂ : ℝ := β + 1
  set b₃ : ℝ := -ν + 1
  have hα1 : ∀ k : ℕ, α + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβ1 : ∀ k : ℕ, β + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hαν1 : ∀ k : ℕ, α + ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hβν1 : ∀ k : ℕ, β + ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hν_add1 : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hν (-((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hneg_ν_add1 : ∀ k : ℕ, -ν + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hν (((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hν_neg : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
    hν (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
  obtain ⟨c, hc⟩ := realMellin_of_isMixedTypeIMOP hα hβ hαν hβν hαβ hn hnm hAB
  obtain ⟨A₀, B₀, -, hM₀⟩ := exists_isMixedTypeIMOP_realMellin hα hβ hαν hβν hν_neg hn hnm
  have heq_c : EqOn (typeIFun ν A B) (fun t ↦ c * typeIFun ν A₀ B₀ t) (Ioi 0) :=
    eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B)
      (continuousOn_const.mul (continuousOn_typeIFun ν A₀ B₀))
      (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
      (fun _ hs ↦ IntegrableOn.congr_fun
        ((integrableOn_typeIFun_mul_rpow ν A₀ B₀ hs).const_mul c)
        (fun _ _ ↦ by ring) measurableSet_Ioi)
      fun s hs ↦ by rw [hc s hs, realMellin_const_mul, hM₀ s hs]
  by_cases hn₂ : n₂ = 0
  · subst hn₂
    let g : ℝ → ℝ := fun t ↦
      (c * (-1 : ℝ) ^ (m₁ + m₂)) * ((multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t))
    have heq_g : EqOn (typeIFun ν A B) g (Ioi 0) :=
      eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B)
        (continuousOn_const.mul
          ((contDiff_poly_eval _).continuous.mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn)
        (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
        (fun s hs ↦ IntegrableOn.congr_fun
          ((integrableOn_multiLaguerreII_mul_exp_neg_rpow α β m₁ m₂
            ((le_max_left 0 (-ν)).trans_lt hs)).const_mul (c * (-1 : ℝ) ^ (m₁ + m₂)))
          (fun _ _ ↦ by simp only [g]; ring) measurableSet_Ioi)
        (fun s hs ↦ by
          have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
          have hsign : (-1 : ℝ) ^ (m₁ + m₂) * (-1 : ℝ) ^ (m₁ + m₂) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hc s hs, realMellin_const_mul, realMellin_def,
            mellin_multiLaguerreII_mul_exp_neg α β m₁ m₂ hs0, mixedTypeIMellin_def]
          simp only [ascPochhammer_zero, eval_one, div_one]
          have hres : Real.Gamma s * (ascPochhammer ℝ m₁).eval (α + 1 - s) *
              (ascPochhammer ℝ m₂).eval (β + 1 - s) =
              (Real.Gamma s * (ascPochhammer ℝ m₁).eval (α + 1 - s) *
                (ascPochhammer ℝ m₂).eval (β + 1 - s)) *
                ((-1 : ℝ) ^ (m₁ + m₂) * (-1 : ℝ) ^ (m₁ + m₂)) := by
            rw [hsign, mul_one]
          linear_combination c * hres)
    have hev : typeIFun ν A B =ᶠ[𝓝 x]
        fun t ↦ (c * ((ascPochhammer ℝ m₁).eval (α + 1) * (ascPochhammer ℝ m₂).eval (β + 1))) *
          hgSeries ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-t) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
      have ha₃ : a₃ = -ν + 1 := by dsimp [a₃]; ring
      rw [heq_g ht]
      dsimp only [g]
      rw [show (c * (-1 : ℝ) ^ (m₁ + m₂)) *
            ((multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t)) =
          c * ((-1 : ℝ) ^ (m₁ + m₂) *
            ((multiLaguerreII α β m₁ m₂).eval t * Real.exp (-t))) by ring,
        multiLaguerreII_mul_exp_neg_eq_2F2 hα hβ m₁ m₂ ht,
        ha₃, show b₃ = -ν + 1 from rfl,
        hgSeries_3_cancel_last (a₀ := a₁) (a₁ := a₂) (b₀ := b₁) (b₁ := b₂) hneg_ν_add1 (-t)]
      ring
    rw [diffOp3F3Neg_congr_nhds a₁ a₂ a₃ b₁ b₂ b₃ hev, diffOp3F3Neg_const_mul,
      diffOp3F3Neg_hgSeries a₁ a₂ a₃ b₁ b₂ b₃
        (fun k ↦ ⟨hα1 k, hβ1 k, hneg_ν_add1 k⟩) x, mul_zero]
  · have hn₂_pos : 1 ≤ n₂ := Nat.pos_of_ne_zero hn₂
    set k₁ : ℝ := mixedICoeffA α β ν n₂ m₁ m₂
    set k₂ : ℝ := mixedICoeffB α β ν n₂ m₁ m₂
    let f₁ : ℝ → ℝ := fun t ↦ hgSeries ![a₁, a₂, a₃] ![b₁, b₂, b₃] (-t)
    let f₂ : ℝ → ℝ := fun t ↦
      t ^ (1 - b₃) * hgSeries ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1]
        ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] (-t)
    have hev : typeIFun ν A B =ᶠ[𝓝 x] fun t ↦ c * (k₁ * f₁ t + k₂ * f₂ t) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
      rw [heq_c ht]
      dsimp only
      rw [mixedTypeIFun_eq_3F3 hα hβ hαν hβν hν hn₂_pos hM₀ ht]
      have hf2_eq : f₂ t = hgSeries ![-(n₂ : ℝ) + 1, (m₁ : ℝ) + α + ν + 1, (m₂ : ℝ) + β + ν + 1]
          ![ν + 1, α + ν + 1, β + ν + 1] (-t) * t ^ ν := by
        have ha_eq : ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1] =
            ![(m₁ : ℝ) + α + ν + 1, (m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] := by
          funext i; fin_cases i <;> simp [a₁, a₂, a₃, b₃]
        have hb_eq : ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] =
            ![α + ν + 1, β + ν + 1, ν + 1] := by
          funext j; fin_cases j <;> simp [b₁, b₂, b₃]; ring
        dsimp only [f₂]
        rw [show (1 : ℝ) - b₃ = ν by dsimp [b₃]; ring, ha_eq, hb_eq,
          hgSeries_cycle_3 ((m₁ : ℝ) + α + ν + 1) ((m₂ : ℝ) + β + ν + 1) (-(n₂ : ℝ) + 1)
            (α + ν + 1) (β + ν + 1) (ν + 1) (-t), mul_comm]
      dsimp only [k₁, k₂, f₁, a₁, a₂, a₃, b₁, b₂, b₃]; rw [hf2_eq]; ring
    have hcd1 : ContDiffAt ℝ 4 (fun t ↦ k₁ * f₁ t) x :=
      contDiffAt_const.mul (((contDiff_hgSeries (le_refl 3) (a := ![a₁, a₂, a₃])
        fun j k ↦ by
          fin_cases j
          · simpa [b₁] using hα1 k
          · simpa [b₂] using hβ1 k
          · simpa [b₃] using hneg_ν_add1 k).comp contDiff_neg).contDiffAt.of_le
        (by simp))
    have hcd2 : ContDiffAt ℝ 4 (fun t ↦ k₂ * f₂ t) x :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
        (((contDiff_hgSeries (le_refl 3) (a := ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1])
          fun j k ↦ by
            fin_cases j
            · simpa [b₁, b₃, show α + 1 - (-ν + 1) + 1 = α + ν + 1 by ring] using hαν1 k
            · simpa [b₂, b₃, show β + 1 - (-ν + 1) + 1 = β + ν + 1 by ring] using hβν1 k
            · simpa [b₃, show 2 - (-ν + 1) = ν + 1 by ring] using hν_add1 k).comp
          contDiff_neg).contDiffAt.of_le (by simp)))
    have h1 : diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ f₁ x = 0 :=
      diffOp3F3Neg_hgSeries a₁ a₂ a₃ b₁ b₂ b₃ (fun k ↦ ⟨hα1 k, hβ1 k, hneg_ν_add1 k⟩) x
    have h2 : diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ f₂ x = 0 :=
      diffOp3F3Neg_branch a₁ a₂ a₃ b₁ b₂ b₃
        (fun k ↦ ⟨by simpa [b₁, b₃, show α + 1 - (-ν + 1) + 1 = α + ν + 1 by ring] using hαν1 k,
          by simpa [b₂, b₃, show β + 1 - (-ν + 1) + 1 = β + ν + 1 by ring] using hβν1 k,
          by simpa [b₃, show 2 - (-ν + 1) = ν + 1 by ring] using hν_add1 k⟩) hx
    rw [diffOp3F3Neg_congr_nhds a₁ a₂ a₃ b₁ b₂ b₃ hev, diffOp3F3Neg_const_mul,
      diffOp3F3Neg_add a₁ a₂ a₃ b₁ b₂ b₃ hcd1 hcd2, diffOp3F3Neg_const_mul, diffOp3F3Neg_const_mul,
      h1, h2, mul_zero, mul_zero, add_zero, mul_zero]

private def stepA (A B : ℝ[X]) : ℝ[X] := X * A.derivative - X * A - B

private def stepB (ν : ℝ) (B : ℝ[X]) : ℝ[X] := X * B.derivative + C ν * B

private lemma thetaOp_typeIFun (ν : ℝ) (A B : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    thetaOp (typeIFun ν A B) t = typeIFun ν (stepA A B) (stepB ν B) t := by
  have hdA := (A.hasDerivAt t).mul (by simpa using (hasDerivAt_neg t).exp)
  have hdB := (B.hasDerivAt t).mul (hasDerivAt_expIntegral (ν + 1) ht)
  have hrec := expIntegral_recurrence ν ht
  have hfun : typeIFun ν A B =
      ((fun x ↦ A.eval x) * fun x ↦ Real.exp (-x)) +
        ((fun x ↦ B.eval x) * expIntegral (ν + 1)) :=
    funext (typeIFun_def ν A B)
  rw [thetaOp_apply, hfun, (hdA.add hdB).deriv, typeIFun_def]
  simp only [stepA, stepB, eval_sub, eval_add, eval_mul, eval_X, eval_C, add_sub_cancel_right]
  linear_combination -(B.eval t * hrec)

private lemma thetaOp_rpow_mul_poly (ν : ℝ) (P : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    thetaOp (fun u : ℝ ↦ u ^ ν * P.eval u) t = t ^ ν * (stepB ν P).eval t := by
  have hd := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl ht.ne')).mul (P.hasDerivAt t)
  have hpow : t * t ^ (ν - 1) = t ^ ν := by
    conv_rhs => rw [show ν = 1 + (ν - 1) by ring]
    rw [Real.rpow_add ht, Real.rpow_one]
  have hfun : (fun u : ℝ ↦ u ^ ν * P.eval u) =
      (fun x : ℝ ↦ x ^ ν) * fun x ↦ P.eval x := rfl
  rw [thetaOp_apply, hfun, hd.deriv]
  simp only [stepB, eval_add, eval_mul, eval_X, eval_C]
  linear_combination ν * P.eval t * hpow

private lemma contDiffAt_deriv_of_succ_local {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  simpa only [contDiffWithinAt_univ, derivWithin_univ] using
    (hf.contDiffWithinAt (s := Set.univ)).derivWithin uniqueDiffOn_univ le_rfl (Set.mem_univ x)

private lemma thetaOp_iter_eq_derivs_local {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 4 y x) :
    thetaOp y x = x * deriv y x ∧
    thetaOp (thetaOp y) x = x * deriv y x + x ^ 2 * iteratedDeriv 2 y x ∧
    thetaOp (thetaOp (thetaOp y)) x =
      x * deriv y x + 3 * x ^ 2 * iteratedDeriv 2 y x + x ^ 3 * iteratedDeriv 3 y x ∧
    thetaOp (thetaOp (thetaOp (thetaOp y))) x =
      x * deriv y x + 7 * x ^ 2 * iteratedDeriv 2 y x +
        6 * x ^ 3 * iteratedDeriv 3 y x + x ^ 4 * iteratedDeriv 4 y x := by
  have hcd1 : ContDiffAt ℝ 3 (deriv y) x := contDiffAt_deriv_of_succ_local hy
  have hcd2 : ContDiffAt ℝ 2 (iteratedDeriv 2 y) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact contDiffAt_deriv_of_succ_local hcd1
  have hcd3 : ContDiffAt ℝ 1 (iteratedDeriv 3 y) x := by
    rw [iteratedDeriv_succ]; exact contDiffAt_deriv_of_succ_local hcd2
  have hd_y1 : DifferentiableAt ℝ (deriv y) x := hcd1.differentiableAt (by decide)
  have hd_y2 : DifferentiableAt ℝ (iteratedDeriv 2 y) x := hcd2.differentiableAt (by decide)
  have hd_y3 : DifferentiableAt ℝ (iteratedDeriv 3 y) x := hcd3.differentiableAt (by decide)
  have ht2 : thetaOp (thetaOp y) =ᶠ[𝓝 x] fun t ↦ t * deriv y t + t ^ 2 * iteratedDeriv 2 y t := by
    filter_upwards [hy.eventually (by decide)] with t ht
    have hdt1 : DifferentiableAt ℝ (deriv y) t :=
      (contDiffAt_deriv_of_succ_local ht).differentiableAt (by decide)
    have hd : HasDerivAt (fun s : ℝ ↦ s * deriv y s)
        (1 * deriv y t + t * deriv (deriv y) t) t :=
      (hasDerivAt_id t).mul hdt1.hasDerivAt
    rw [thetaOp_apply, thetaOp_def, hd.deriv, ← iteratedDeriv_one (f := y), ← iteratedDeriv_succ,
      iteratedDeriv_one]
    ring
  have ht3 : thetaOp (thetaOp (thetaOp y)) =ᶠ[𝓝 x]
      fun t ↦ t * deriv y t + 3 * t ^ 2 * iteratedDeriv 2 y t + t ^ 3 * iteratedDeriv 3 y t := by
    filter_upwards [ht2.eventuallyEq_nhds, hy.eventually (by decide)] with t ht2t ht
    have hct1 : ContDiffAt ℝ 3 (deriv y) t := contDiffAt_deriv_of_succ_local ht
    have hct2 : ContDiffAt ℝ 2 (iteratedDeriv 2 y) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact contDiffAt_deriv_of_succ_local hct1
    have hdt1 : DifferentiableAt ℝ (deriv y) t := hct1.differentiableAt (by decide)
    have hdt2 : DifferentiableAt ℝ (iteratedDeriv 2 y) t := hct2.differentiableAt (by decide)
    rw [thetaOp_apply, ht2t.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ s * deriv y s + s ^ 2 * iteratedDeriv 2 y s)
        ((1 * deriv y t + t * deriv (deriv y) t) +
          (((2 : ℕ) : ℝ) * t ^ (2 - 1) * iteratedDeriv 2 y t +
            t ^ 2 * deriv (iteratedDeriv 2 y) t)) t :=
      ((hasDerivAt_id t).mul hdt1.hasDerivAt).add ((hasDerivAt_pow 2 t).mul hdt2.hasDerivAt)
    rw [hd.deriv, ← iteratedDeriv_succ (n := 2), ← iteratedDeriv_one (f := y),
      ← iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    ring
  have ht4 : thetaOp (thetaOp (thetaOp (thetaOp y))) x =
      x * deriv y x + 7 * x ^ 2 * iteratedDeriv 2 y x +
        6 * x ^ 3 * iteratedDeriv 3 y x + x ^ 4 * iteratedDeriv 4 y x := by
    rw [thetaOp_apply, ht3.deriv_eq]
    have hd : HasDerivAt
        (fun s : ℝ ↦ s * deriv y s + 3 * s ^ 2 * iteratedDeriv 2 y s +
          s ^ 3 * iteratedDeriv 3 y s)
        (((1 * deriv y x + x * deriv (deriv y) x) +
          (3 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) * iteratedDeriv 2 y x +
            3 * x ^ 2 * deriv (iteratedDeriv 2 y) x)) +
          (((3 : ℕ) : ℝ) * x ^ (3 - 1) * iteratedDeriv 3 y x +
            x ^ 3 * deriv (iteratedDeriv 3 y) x)) x :=
      (((hasDerivAt_id x).mul hd_y1.hasDerivAt).add
        (((hasDerivAt_pow 2 x).const_mul 3).mul hd_y2.hasDerivAt)).add
        ((hasDerivAt_pow 3 x).mul hd_y3.hasDerivAt)
    rw [hd.deriv, ← iteratedDeriv_succ (n := 3), ← iteratedDeriv_succ (n := 2),
      ← iteratedDeriv_one (f := y), ← iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    ring
  exact ⟨rfl, ht2.eq_of_nhds, ht3.eq_of_nhds, ht4⟩

private lemma diffOp3F3Neg_eq_thetaOp_local (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 4 y x) :
    x * diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ y x =
      (thetaOp (thetaOp (thetaOp (thetaOp y))) x +
        (b₁ + b₂ + b₃ - 3) * thetaOp (thetaOp (thetaOp y)) x +
        ((b₁ - 1) * (b₂ - 1) + (b₁ - 1) * (b₃ - 1) + (b₂ - 1) * (b₃ - 1)) *
          thetaOp (thetaOp y) x +
        (b₁ - 1) * (b₂ - 1) * (b₃ - 1) * thetaOp y x) +
      x * (thetaOp (thetaOp (thetaOp y)) x +
        (a₁ + a₂ + a₃) * thetaOp (thetaOp y) x +
        (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) * thetaOp y x +
        a₁ * a₂ * a₃ * y x) := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := thetaOp_iter_eq_derivs_local hy
  rw [diffOp3F3Neg_def, ht1, ht2, ht3, ht4]
  ring

/-- **Explicit `${}_3F_3$` hypergeometric formula for `B_{\vec{n},\vec{m}}`**: for all `x : ℝ`
(covering both `n₂ = 0` and `1 ≤ n₂`), whenever `-1 < α, β, α + ν, β + ν`, `ν ∉ ℤ`, `α - β ∉ ℤ`,
`n₂ ≤ n₁ + 1`, `n₁ + n₂ = m₁ + m₂ + 1`, and `IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B`,
`B(x) = B(0) * ₃F₃(-n₂ + 1, m₁ + α + ν + 1, m₂ + β + ν + 1; ν + 1, α + ν + 1, β + ν + 1; -x)`.
-/
theorem mixedTypeI_B_eq_3F3 {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hν : ∀ k : ℤ, ν ≠ k) (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n₁ n₂ m₁ m₂ : ℕ} (hn : n₂ ≤ n₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    {A B : ℝ[X]} (hAB : IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B) (x : ℝ) :
    B.eval x = B.eval 0 *
      hgSeries ![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)]
        ![ν + 1, α + ν + 1, β + ν + 1] (-x) := by
  by_cases hn₂ : n₂ = 0
  · subst hn₂
    have hB0 : B = 0 := by
      by_contra hne
      have hdeg := ((IsMixedTypeIMOP_def α β ν n₁ 0 m₁ m₂ A B).mp hAB).2.1
      rw [Polynomial.degree_eq_natDegree hne] at hdeg
      exact absurd hdeg (not_lt.mpr (Nat.cast_nonneg _))
    simp [hB0]
  · set a₁ : ℝ := (m₁ : ℝ) + α + 1
    set a₂ : ℝ := (m₂ : ℝ) + β + 1
    set a₃ : ℝ := -(n₂ : ℝ) - ν + 1
    set b₁ : ℝ := α + 1
    set b₂ : ℝ := β + 1
    set b₃ : ℝ := -ν + 1
    let A₁ : ℝ[X] := stepA A B
    let B₁ : ℝ[X] := stepB ν B
    let A₂ : ℝ[X] := stepA A₁ B₁
    let B₂ : ℝ[X] := stepB ν B₁
    let A₃ : ℝ[X] := stepA A₂ B₂
    let B₃ : ℝ[X] := stepB ν B₂
    let A₄ : ℝ[X] := stepA A₃ B₃
    let B₄ : ℝ[X] := stepB ν B₃
    let c₃ : ℝ := b₁ + b₂ + b₃ - 3
    let c₂ : ℝ := (b₁ - 1) * (b₂ - 1) + (b₁ - 1) * (b₃ - 1) + (b₂ - 1) * (b₃ - 1)
    let c₁ : ℝ := (b₁ - 1) * (b₂ - 1) * (b₃ - 1)
    let d₂ : ℝ := a₁ + a₂ + a₃
    let d₁ : ℝ := a₁ * a₂ + a₁ * a₃ + a₂ * a₃
    let d₀ : ℝ := a₁ * a₂ * a₃
    let PA : ℝ[X] :=
      A₄ + C c₃ * A₃ + C c₂ * A₂ + C c₁ * A₁ + X * (A₃ + C d₂ * A₂ + C d₁ * A₁ + C d₀ * A)
    let PB : ℝ[X] :=
      B₄ + C c₃ * B₃ + C c₂ * B₂ + C c₁ * B₁ + X * (B₃ + C d₂ * B₂ + C d₁ * B₁ + C d₀ * B)
    have hPB_zero : PB = 0 := by
      have hcomb_zero : ∀ t : ℝ, 0 < t →
          PA.eval t * Real.exp (-t) + PB.eval t * expIntegral (ν + 1) t = 0 := by
        intro t ht
        have h1 : thetaOp (typeIFun ν A B) =ᶠ[𝓝 t] typeIFun ν A₁ B₁ :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ thetaOp_typeIFun ν A B hu
        have h2 : thetaOp (thetaOp (typeIFun ν A B)) =ᶠ[𝓝 t] typeIFun ν A₂ B₂ := by
          filter_upwards [Ioi_mem_nhds ht] with u hu
          have h1u : thetaOp (typeIFun ν A B) =ᶠ[𝓝 u] typeIFun ν A₁ B₁ :=
            Filter.eventually_of_mem (Ioi_mem_nhds hu) fun _ hw ↦ thetaOp_typeIFun ν A B hw
          rw [thetaOp_apply, h1u.deriv_eq, ← thetaOp_apply, thetaOp_typeIFun ν A₁ B₁ hu]
        have h3 : thetaOp (thetaOp (thetaOp (typeIFun ν A B))) =ᶠ[𝓝 t] typeIFun ν A₃ B₃ := by
          filter_upwards [Ioi_mem_nhds ht] with u hu
          have h2u : thetaOp (thetaOp (typeIFun ν A B)) =ᶠ[𝓝 u] typeIFun ν A₂ B₂ := by
            filter_upwards [Ioi_mem_nhds hu] with w hw
            have h1w : thetaOp (typeIFun ν A B) =ᶠ[𝓝 w] typeIFun ν A₁ B₁ :=
              Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ hz ↦ thetaOp_typeIFun ν A B hz
            rw [thetaOp_apply, h1w.deriv_eq, ← thetaOp_apply, thetaOp_typeIFun ν A₁ B₁ hw]
          rw [thetaOp_apply, h2u.deriv_eq, ← thetaOp_apply, thetaOp_typeIFun ν A₂ B₂ hu]
        have h4 : thetaOp (thetaOp (thetaOp (thetaOp (typeIFun ν A B)))) t =
            typeIFun ν A₄ B₄ t := by
          rw [thetaOp_apply, h3.deriv_eq, ← thetaOp_apply, thetaOp_typeIFun ν A₃ B₃ ht]
        have hode := mixedTypeIFun_diff_eq hα hβ hαν hβν hν hαβ hn hnm hAB ht
        have htheta := diffOp3F3Neg_eq_thetaOp_local a₁ a₂ a₃ b₁ b₂ b₃
          (contDiffAt_typeIFun ν A B 4 ht)
        rw [hode, mul_zero, h1.eq_of_nhds, h2.eq_of_nhds, h3.eq_of_nhds, h4] at htheta
        have hrew : (typeIFun ν A₄ B₄ t + c₃ * typeIFun ν A₃ B₃ t +
              c₂ * typeIFun ν A₂ B₂ t + c₁ * typeIFun ν A₁ B₁ t) +
              t * (typeIFun ν A₃ B₃ t + d₂ * typeIFun ν A₂ B₂ t +
                d₁ * typeIFun ν A₁ B₁ t + d₀ * typeIFun ν A B t) =
            PA.eval t * Real.exp (-t) + PB.eval t * expIntegral (ν + 1) t := by
          simp only [PA, PB, typeIFun_def, eval_add, eval_mul, eval_C, eval_X]
          ring
        linarith
      have hν_neg : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
        hν (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
      exact (linearIndependent_exp_expIntegral_over_poly hν_neg hcomb_zero).2
    have hode_B : ∀ t : ℝ, 0 < t →
        diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun u : ℝ ↦ u ^ (1 - b₃) * B.eval u) t = 0 := by
      intro t ht
      have hcdB : ContDiffAt ℝ 4 (fun u : ℝ ↦ u ^ ν * B.eval u) t :=
        (Real.contDiffAt_rpow_const_of_ne ht.ne').mul ((contDiff_poly_eval B).contDiffAt.of_le
          (by simp))
      have h1 : thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u) =ᶠ[𝓝 t] fun u ↦ u ^ ν * B₁.eval u :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ thetaOp_rpow_mul_poly ν B hu
      have h2 : thetaOp (thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u)) =ᶠ[𝓝 t]
          fun u ↦ u ^ ν * B₂.eval u := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        have h1u : thetaOp (fun w : ℝ ↦ w ^ ν * B.eval w) =ᶠ[𝓝 u] fun w ↦ w ^ ν * B₁.eval w :=
          Filter.eventually_of_mem (Ioi_mem_nhds hu) fun _ hw ↦ thetaOp_rpow_mul_poly ν B hw
        rw [thetaOp_apply, h1u.deriv_eq, ← thetaOp_apply, thetaOp_rpow_mul_poly ν B₁ hu]
      have h3 : thetaOp (thetaOp (thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u))) =ᶠ[𝓝 t]
          fun u ↦ u ^ ν * B₃.eval u := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        have h2u : thetaOp (thetaOp (fun w : ℝ ↦ w ^ ν * B.eval w)) =ᶠ[𝓝 u]
            fun w ↦ w ^ ν * B₂.eval w := by
          filter_upwards [Ioi_mem_nhds hu] with w hw
          have h1w : thetaOp (fun z : ℝ ↦ z ^ ν * B.eval z) =ᶠ[𝓝 w] fun z ↦ z ^ ν * B₁.eval z :=
            Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ hz ↦ thetaOp_rpow_mul_poly ν B hz
          rw [thetaOp_apply, h1w.deriv_eq, ← thetaOp_apply, thetaOp_rpow_mul_poly ν B₁ hw]
        rw [thetaOp_apply, h2u.deriv_eq, ← thetaOp_apply, thetaOp_rpow_mul_poly ν B₂ hu]
      have h4 : thetaOp (thetaOp (thetaOp (thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u)))) t =
          t ^ ν * B₄.eval t := by
        rw [thetaOp_apply, h3.deriv_eq, ← thetaOp_apply, thetaOp_rpow_mul_poly ν B₃ ht]
      have htheta := diffOp3F3Neg_eq_thetaOp_local a₁ a₂ a₃ b₁ b₂ b₃ hcdB
      rw [h1.eq_of_nhds, h2.eq_of_nhds, h3.eq_of_nhds, h4] at htheta
      have hmul : t * diffOp3F3Neg a₁ a₂ a₃ b₁ b₂ b₃ (fun u : ℝ ↦ u ^ ν * B.eval u) t = 0 := by
        rw [htheta]
        have hrew : (t ^ ν * B₄.eval t + c₃ * (t ^ ν * B₃.eval t) +
              c₂ * (t ^ ν * B₂.eval t) + c₁ * (t ^ ν * B₁.eval t)) +
              t * (t ^ ν * B₃.eval t + d₂ * (t ^ ν * B₂.eval t) +
                d₁ * (t ^ ν * B₁.eval t) + d₀ * (t ^ ν * B.eval t)) =
            t ^ ν * PB.eval t := by
          simp only [PB, eval_add, eval_mul, eval_C, eval_X]
          ring
        rw [hrew, hPB_zero, eval_zero, mul_zero]
      rw [show (1 : ℝ) - b₃ = ν by dsimp [b₃]; ring]
      exact (mul_eq_zero.mp hmul).resolve_left ht.ne'
    have hαν1 : ∀ k : ℕ, b₁ - b₃ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
      rw [show b₁ - b₃ + 1 + (k : ℝ) = α + ν + 1 + (k : ℝ) by dsimp [b₁, b₃]; ring]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hβν1 : ∀ k : ℕ, b₂ - b₃ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
      rw [show b₂ - b₃ + 1 + (k : ℝ) = β + ν + 1 + (k : ℝ) by dsimp [b₂, b₃]; ring]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hν1 : ∀ k : ℕ, 2 - b₃ + (k : ℝ) ≠ 0 := fun k h ↦
      hν (-((k + 1 : ℕ) : ℤ)) (by dsimp [b₃] at h; push_cast; linarith)
    have hB := eq_const_mul_hgSeries_of_diffOp3F3Neg_rpow_mul_poly
      a₁ a₂ a₃ b₁ b₂ b₃ B hαν1 hβν1 hν1 hode_B x
    have ha_eq : ![a₁ - b₃ + 1, a₂ - b₃ + 1, a₃ - b₃ + 1] =
        ![(m₁ : ℝ) + α + ν + 1, (m₂ : ℝ) + β + ν + 1, -(n₂ : ℝ) + 1] := by
      funext i; fin_cases i <;> simp [a₁, a₂, a₃, b₃]
    have hb_eq : ![b₁ - b₃ + 1, b₂ - b₃ + 1, 2 - b₃] = ![α + ν + 1, β + ν + 1, ν + 1] := by
      funext j; fin_cases j <;> simp [b₁, b₂, b₃]; ring
    rw [ha_eq, hb_eq,
      hgSeries_cycle_3 ((m₁ : ℝ) + α + ν + 1) ((m₂ : ℝ) + β + ν + 1) (-(n₂ : ℝ) + 1)
        (α + ν + 1) (β + ν + 1) (ν + 1) (-x)] at hB
    exact hB

/-- Terminating polynomial form of `mixedTypeI_B_eq_3F3` when `1 ≤ n₂`. -/
theorem mixedTypeI_B_eq_terminatingGeneralized {α β ν : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαν : -1 < α + ν) (hβν : -1 < β + ν) (hν : ∀ k : ℤ, ν ≠ k) (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n₁ n₂ m₁ m₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁ + 1) (hnm : n₁ + n₂ = m₁ + m₂ + 1)
    {A B : ℝ[X]} (hAB : IsMixedTypeIMOP α β ν n₁ n₂ m₁ m₂ A B) (x : ℝ) :
    B.eval x = B.eval 0 *
      Hypergeometric.terminatingGeneralized (n₂ - 1)
        ![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)]
        ![ν + 1, α + ν + 1, β + ν + 1] (-x) := by
  have ha : (![-(n₂ : ℝ) + 1, ((m₁ : ℝ) + α + ν + 1), ((m₂ : ℝ) + β + ν + 1)] :
      Fin 3 → ℝ) 0 = -((n₂ - 1 : ℕ) : ℝ) := by
    simp only [Matrix.cons_val_zero]
    rw [Nat.cast_sub hn₂, Nat.cast_one]
    ring
  rw [mixedTypeI_B_eq_3F3 hα hβ hαν hβν hν hαβ hn hnm hAB x,
    hgSeries_eq_terminatingGeneralized (i₀ := 0) (m := n₂ - 1)
      ![ν + 1, α + ν + 1, β + ν + 1] (-x) ha]

/-- Third linearly independent Frobenius solution (`x^{-α}` branch) of the fourth-order `${}_3F_3`
differential equation for the mixed type I multiple orthogonal function. -/
theorem mixedTypeI_diff_eq_branch1 (α β ν : ℝ) (n₂ m₁ m₂ : ℕ)
    (h1 : ∀ k : ℕ, -α - ν + 1 + (k : ℝ) ≠ 0)
    (h2 : ∀ k : ℕ, -α + 1 + (k : ℝ) ≠ 0)
    (h3 : ∀ k : ℕ, β - α + 1 + (k : ℝ) ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg ((m₁ : ℝ) + α + 1) ((m₂ : ℝ) + β + 1) (-(n₂ : ℝ) - ν + 1)
      (α + 1) (β + 1) (-ν + 1)
      (fun t ↦ t ^ (-α) *
        hgSeries ![-(n₂ : ℝ) - α - ν + 1, (m₁ : ℝ) + 1, (m₂ : ℝ) + β - α + 1]
          ![-α - ν + 1, -α + 1, β - α + 1] (-t)) x = 0 := by
  have hb : ∀ k : ℕ, 2 - (α + 1) + (k : ℝ) ≠ 0 ∧ (β + 1) - (α + 1) + 1 + (k : ℝ) ≠ 0 ∧
      (-ν + 1) - (α + 1) + 1 + (k : ℝ) ≠ 0 := fun k ↦
    ⟨by convert h2 k using 1; ring,
     by convert h3 k using 1; ring,
     by convert h1 k using 1; ring⟩
  have h := diffOp3F3Neg_branch1 ((m₁ : ℝ) + α + 1) ((m₂ : ℝ) + β + 1) (-(n₂ : ℝ) - ν + 1)
    (α + 1) (β + 1) (-ν + 1) hb hx
  have hfun : (fun t : ℝ ↦ t ^ (1 - (α + 1)) *
      hgSeries ![((m₁ : ℝ) + α + 1) - (α + 1) + 1, ((m₂ : ℝ) + β + 1) - (α + 1) + 1,
          (-(n₂ : ℝ) - ν + 1) - (α + 1) + 1]
        ![2 - (α + 1), (β + 1) - (α + 1) + 1, (-ν + 1) - (α + 1) + 1] (-t)) =
      fun t : ℝ ↦ t ^ (-α) *
        hgSeries ![-(n₂ : ℝ) - α - ν + 1, (m₁ : ℝ) + 1, (m₂ : ℝ) + β - α + 1]
          ![-α - ν + 1, -α + 1, β - α + 1] (-t) := by
    funext t
    rw [show (1 : ℝ) - (α + 1) = -α by ring, hgSeries_cycle_3]
    congr 2
    · funext i; fin_cases i <;> simp; ring
    · funext j; fin_cases j <;> simp <;> ring
  rwa [hfun] at h

/-- Fourth linearly independent Frobenius solution (`x^{-β}` branch) of the fourth-order `${}_3F_3`
differential equation for the mixed type I multiple orthogonal function, with the corrected first
upper parameter `-n₂ - β - ν + 1`. -/
theorem mixedTypeI_diff_eq_branch2 (α β ν : ℝ) (n₂ m₁ m₂ : ℕ)
    (h1 : ∀ k : ℕ, -β - ν + 1 + (k : ℝ) ≠ 0)
    (h2 : ∀ k : ℕ, α - β + 1 + (k : ℝ) ≠ 0)
    (h3 : ∀ k : ℕ, -β + 1 + (k : ℝ) ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    diffOp3F3Neg ((m₁ : ℝ) + α + 1) ((m₂ : ℝ) + β + 1) (-(n₂ : ℝ) - ν + 1)
      (α + 1) (β + 1) (-ν + 1)
      (fun t ↦ t ^ (-β) *
        hgSeries ![-(n₂ : ℝ) - β - ν + 1, (m₁ : ℝ) + α - β + 1, (m₂ : ℝ) + 1]
          ![-β - ν + 1, α - β + 1, -β + 1] (-t)) x = 0 := by
  have hb : ∀ k : ℕ, (α + 1) - (β + 1) + 1 + (k : ℝ) ≠ 0 ∧ 2 - (β + 1) + (k : ℝ) ≠ 0 ∧
      (-ν + 1) - (β + 1) + 1 + (k : ℝ) ≠ 0 := fun k ↦
    ⟨by convert h2 k using 1; ring,
     by convert h3 k using 1; ring,
     by convert h1 k using 1; ring⟩
  have h := diffOp3F3Neg_branch2 ((m₁ : ℝ) + α + 1) ((m₂ : ℝ) + β + 1) (-(n₂ : ℝ) - ν + 1)
    (α + 1) (β + 1) (-ν + 1) hb hx
  have hfun : (fun t : ℝ ↦ t ^ (1 - (β + 1)) *
      hgSeries ![((m₁ : ℝ) + α + 1) - (β + 1) + 1, ((m₂ : ℝ) + β + 1) - (β + 1) + 1,
          (-(n₂ : ℝ) - ν + 1) - (β + 1) + 1]
        ![(α + 1) - (β + 1) + 1, 2 - (β + 1), (-ν + 1) - (β + 1) + 1] (-t)) =
      fun t : ℝ ↦ t ^ (-β) *
        hgSeries ![-(n₂ : ℝ) - β - ν + 1, (m₁ : ℝ) + α - β + 1, (m₂ : ℝ) + 1]
          ![-β - ν + 1, α - β + 1, -β + 1] (-t) := by
    funext t
    rw [show (1 : ℝ) - (β + 1) = -β by ring, hgSeries_cycle_3]
    congr 2
    · funext i; fin_cases i <;> simp; ring
    · funext j; fin_cases j <;> simp <;> ring
  rwa [hfun] at h

private lemma hgSeries_eq_one_of_zero_first (a₁ a₂ b₀ b₁ b₂ z : ℝ) :
    hgSeries ![(0 : ℝ), a₁, a₂] ![b₀, b₁, b₂] z = 1 := by
  rw [hgSeries_def, tsum_eq_single 0]
  · simp [Hypergeometric.generalizedCoeff_def]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three]
    simp [ascPochhammer_succ_left]

private lemma thetaOp_const_mul_rpow (c γ : ℝ) {t : ℝ} (ht : 0 < t) :
    thetaOp (fun u : ℝ ↦ c * u ^ γ) t = c * γ * t ^ γ := by
  have h := thetaOp_rpow_mul_poly γ (C c) ht
  simp only [eval_C, stepB, derivative_C, mul_zero, zero_add, eval_mul] at h
  have hfun : (fun u : ℝ ↦ c * u ^ γ) = fun u : ℝ ↦ u ^ γ * c := funext fun u ↦ mul_comm c _
  rw [hfun, h]
  ring

/-- Counterexample showing that the literal fourth solution formula with first upper parameter
`-n₂ - α - ν + 1` (instead of `-n₂ - β - ν + 1`) fails to satisfy the fourth-order `${}_3F_3`
differential equation even under all standing parameter and non-resonance hypotheses. -/
theorem mixedTypeI_diff_eq_branch2_literal_counterexample :
    ∃ (α β ν : ℝ) (n₁ n₂ m₁ m₂ : ℕ) (x : ℝ),
      -1 < α ∧ -1 < β ∧ -1 < ν ∧ -1 < α + ν ∧ -1 < β + ν ∧
      (∀ k : ℤ, ν ≠ k) ∧ (∀ k : ℤ, α - β ≠ k) ∧
      (∀ k : ℕ, -β - ν + 1 + (k : ℝ) ≠ 0) ∧
      (∀ k : ℕ, α - β + 1 + (k : ℝ) ≠ 0) ∧
      (∀ k : ℕ, -β + 1 + (k : ℝ) ≠ 0) ∧
      n₂ ≤ n₁ + 1 ∧ 1 ≤ n₂ ∧ n₁ + n₂ = m₁ + m₂ + 1 ∧ 0 < x ∧
      diffOp3F3Neg ((m₁ : ℝ) + α + 1) ((m₂ : ℝ) + β + 1) (-(n₂ : ℝ) - ν + 1)
        (α + 1) (β + 1) (-ν + 1)
        (fun t ↦ t ^ (-β) *
          hgSeries ![-(n₂ : ℝ) - α - ν + 1, (m₁ : ℝ) + α - β + 1, (m₂ : ℝ) + 1]
            ![-β - ν + 1, α - β + 1, -β + 1] (-t)) x ≠ 0 := by
  refine ⟨1 / 2, 1 / 4, -(1 / 2), 1, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, one_pos, ?_⟩
  · intro k hk
    rcases le_or_gt k (-1) with hle | hgt
    · have : (k : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast hle
      linarith
    · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
      linarith
  · intro k hk
    rcases le_or_gt k 0 with hle | hgt
    · have : (k : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hle
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
  · intro k; linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro k; linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro k; linarith [Nat.cast_nonneg (α := ℝ) k]
  · set γ : ℝ := -(1 / 4 : ℝ)
    have hfun : (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ)) *
        hgSeries ![-(1 : ℕ) - (1 / 2 : ℝ) - (-(1 / 2 : ℝ)) + 1,
            (1 : ℕ) + (1 / 2 : ℝ) - (1 / 4 : ℝ) + 1, (0 : ℕ) + 1]
          ![-(1 / 4 : ℝ) - (-(1 / 2 : ℝ)) + 1, (1 / 2 : ℝ) - (1 / 4 : ℝ) + 1,
            -(1 / 4 : ℝ) + 1] (-t)) =
        fun t : ℝ ↦ t ^ γ := by
      funext t
      have ha0 : (-(1 : ℕ) : ℝ) - (1 / 2 : ℝ) - (-(1 / 2 : ℝ)) + 1 = 0 := by norm_num
      rw [ha0, hgSeries_eq_one_of_zero_first, mul_one]
    rw [hfun]
    have h1 : thetaOp (fun u : ℝ ↦ u ^ γ) =ᶠ[𝓝 (1 : ℝ)] fun u ↦ γ * u ^ γ :=
      Filter.eventually_of_mem (Ioi_mem_nhds one_pos) fun u hu ↦ by
        simpa using thetaOp_const_mul_rpow 1 γ hu
    have h2 : thetaOp (thetaOp (fun u : ℝ ↦ u ^ γ)) =ᶠ[𝓝 (1 : ℝ)] fun u ↦ γ ^ 2 * u ^ γ := by
      filter_upwards [Ioi_mem_nhds one_pos] with u hu
      have h1u : thetaOp (fun w : ℝ ↦ w ^ γ) =ᶠ[𝓝 u] fun w ↦ γ * w ^ γ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu) fun w hw ↦ by
          simpa using thetaOp_const_mul_rpow 1 γ hw
      rw [thetaOp_apply, h1u.deriv_eq, ← thetaOp_apply, thetaOp_const_mul_rpow γ γ hu]
      ring
    have h3 : thetaOp (thetaOp (thetaOp (fun u : ℝ ↦ u ^ γ))) =ᶠ[𝓝 (1 : ℝ)]
        fun u ↦ γ ^ 3 * u ^ γ := by
      filter_upwards [Ioi_mem_nhds one_pos] with u hu
      have h2u : thetaOp (thetaOp (fun w : ℝ ↦ w ^ γ)) =ᶠ[𝓝 u] fun w ↦ γ ^ 2 * w ^ γ := by
        filter_upwards [Ioi_mem_nhds hu] with w hw
        have h1w : thetaOp (fun z : ℝ ↦ z ^ γ) =ᶠ[𝓝 w] fun z ↦ γ * z ^ γ :=
          Filter.eventually_of_mem (Ioi_mem_nhds hw) fun z hz ↦ by
            simpa using thetaOp_const_mul_rpow 1 γ hz
        rw [thetaOp_apply, h1w.deriv_eq, ← thetaOp_apply, thetaOp_const_mul_rpow γ γ hw]
        ring
      rw [thetaOp_apply, h2u.deriv_eq, ← thetaOp_apply, thetaOp_const_mul_rpow (γ ^ 2) γ hu]
      ring
    have h4 : thetaOp (thetaOp (thetaOp (thetaOp (fun u : ℝ ↦ u ^ γ)))) 1 = γ ^ 4 := by
      rw [thetaOp_apply, h3.deriv_eq, ← thetaOp_apply, thetaOp_const_mul_rpow (γ ^ 3) γ one_pos,
        Real.one_rpow]
      ring
    have htheta := diffOp3F3Neg_eq_thetaOp_local
      (((1 : ℕ) : ℝ) + 1 / 2 + 1) (((0 : ℕ) : ℝ) + 1 / 4 + 1) (-((1 : ℕ) : ℝ) - (-(1 / 2)) + 1)
      (1 / 2 + 1) (1 / 4 + 1) (-( -(1 / 2 : ℝ)) + 1)
      (Real.contDiffAt_rpow_const_of_ne (x := (1 : ℝ)) (p := γ) one_ne_zero)
    rw [one_mul, h1.eq_of_nhds, h2.eq_of_nhds, h3.eq_of_nhds, h4, Real.one_rpow] at htheta
    rw [htheta]
    norm_num [γ]

end DiffEqAndPolyB

end Papers.arxiv_2211_04858

end
