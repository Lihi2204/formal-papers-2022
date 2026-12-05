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
public import Papers.arxiv_2211_04858.TypeIConvolution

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
# Type I Multiple Orthogonal Polynomials: `${}_2F_2$` Representations and Differential Equation

Formalizes Section 2.2 of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials
associated with the exponential integral"* (`arXiv:2211.04858`), proved under standard Lean axioms:

1. **Weight hypergeometric expansions**: proves `e^{-x} = {}_0F_0(-; -; -x)` (`exp_neg_eq_0F0`)
   and `E_{ν + 1}(x) = Γ(-ν) x^ν + (1 / ν) {}_1F_1(-ν; -ν + 1; -x)` for `ν ∉ ℕ` and `0 < x`
   (`expIntegral_add_one_eq_1F1`).
2. **Hypergeometric `${}_2F_2$` representation (`\label{I_2F2}`)**: derives the two-term `${}_2F_2$`
   representation of the unnormalized type I convolution function `typeIConvFun` (and normalized /
   general type I functions) from the Rodrigues formula `typeIConvFun_rodrigues`, the Kummer–Gamma
   expansion of `E_{ν + 1}`, DLMF 16.3.2 iterated fractional-power differentiation, and Kummer's
   first transformation.
3. **Third-order differential equation (`\label{I_diff_eq}`)**: proves that every type I function
   (covering both `1 ≤ m` and `m = 0`) satisfies the third-order `${}_2F_2$` differential equation
   `diffOp2F2Neg (n + m + α) (-m - ν + 1) (α + 1) (-ν + 1)`.
4. **Hypergeometric representation of `B_{n,m}` (`\label{IB_2F2}`)**: propagates the third-order
   Euler operator `thetaOp` onto `(A, B)`, extracts the `E_{ν + 1}` polynomial component via
   `linearIndependent_exp_expIntegral_over_poly`, and identifies `B_{n,m}` with a terminating
   `${}_2F_2$` series via Frobenius-polynomial uniqueness.

## Main declarations

* `exp_neg_eq_0F0`, `expIntegral_add_one_eq_1F1`.
* `typeIConvFun_eq_2F2`, `typeIFun_eq_2F2_of_isNormalizedTypeIMOP`,
  `typeIFun_eq_const_mul_2F2_of_isTypeIMOP`.
* `typeIFun_diff_eq`.
* `typeI_B_eq_2F2`, `typeI_B_eq_terminatingGeneralized`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 2.2, Theorem `\label{I_2F2}` (lines 269–288): `typeIConvFun_eq_2F2`,
    `typeIFun_eq_2F2_of_isNormalizedTypeIMOP`, `typeIFun_eq_const_mul_2F2_of_isTypeIMOP`.
  - Section 2.2, weight hypergeometric expansions (line 292): `exp_neg_eq_0F0`,
    `expIntegral_add_one_eq_1F1`.
  - Section 2.2, Proposition `\label{I_diff_eq}` (lines 298–315): `typeIFun_diff_eq`.
  - Section 2.2, Proposition `\label{IB_2F2}` (lines 319–325): `typeI_B_eq_2F2`,
    `typeI_B_eq_terminatingGeneralized`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Hypergeometric Series Helpers and Theorem `\label{I_2F2}` -/

section Hypergeometric2F2

private lemma ascPochhammer_eval_one (n : ℕ) : (ascPochhammer ℝ n).eval 1 = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring

private lemma hgSeries_swap2 (a₀ a₁ b₀ b₁ x : ℝ) :
    hgSeries ![a₀, a₁] ![b₀, b₁] x = hgSeries ![a₁, a₀] ![b₁, b₀] x := by
  have ha : (![a₀, a₁] : Fin 2 → ℝ) = ![a₁, a₀] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  have hb : (![b₀, b₁] : Fin 2 → ℝ) = ![b₁, b₀] ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> rfl
  rw [hgSeries_def, hgSeries_def, ha, hb]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_comp_perm_upper,
    Hypergeometric.generalizedCoeff_comp_perm_lower]

private lemma hgSeries_cons_cancel {a₀ c b₀ : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (x : ℝ) :
    hgSeries ![a₀, c] ![c, b₀] x = hgSeries ![a₀] ![b₀] x := by
  rw [hgSeries_def, hgSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne : (ascPochhammer ℝ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero hc k
  field_simp [hne]

private lemma hgSeries_snoc_cancel {a₀ c b₀ : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (x : ℝ) :
    hgSeries ![a₀, c] ![b₀, c] x = hgSeries ![a₀] ![b₀] x := by
  rw [hgSeries_def, hgSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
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
    have hhg : Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ) = ((hgSeries ![a] ![b] t : ℝ) : ℂ) := by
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
      rw [h1, h2, h3, Complex.Gamma_ofReal, hhg1, ← Complex.ofReal_cpow ht.le,
        hgSeries_empty_eq_exp]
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
      rw [mul_sub, hsub, ← Complex.ofReal_exp]
      push_cast; ring
    rw [hsplit, Complex.ofReal_re]
  rw [hL, hR] at hre
  exact hre

/-- Hypergeometric `${}_0F_0$` expansion of `exp (-x)`:
`e^{-x} = {}_0F_0(-; -; -x)` for all `x : ℝ`. -/
theorem exp_neg_eq_0F0 (x : ℝ) :
    Real.exp (-x) = hgSeries ![] ![] (-x) :=
  (hgSeries_empty_eq_exp (-x)).symm

/-- Hypergeometric `${}_1F_1$` expansion of `E_{ν + 1}(x)` for `ν ∉ ℕ` and `0 < x`:
`E_{ν + 1}(x) = Γ(-ν) x^ν + (1 / ν) {}_1F_1(-ν; -ν + 1; -x)`. -/
theorem expIntegral_add_one_eq_1F1 {ν x : ℝ} (hν : ∀ k : ℕ, ν ≠ (k : ℝ)) (hx : 0 < x) :
    expIntegral (ν + 1) x =
      Real.Gamma (-ν) * x ^ ν + (1 / ν) * hgSeries ![-ν] ![-ν + 1] (-x) := by
  rw [expIntegral_add_one_eq_Gamma_sub_tsum hν hx, hgSeries_def, ← tsum_mul_left,
    sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero]
  have hpoch : (ascPochhammer ℝ k).eval (-ν) * (-ν + (k : ℝ)) =
      (-ν) * (ascPochhammer ℝ k).eval (-ν + 1) := by
    have h1 : (ascPochhammer ℝ (k + 1)).eval (-ν) =
        (ascPochhammer ℝ k).eval (-ν) * (-ν + (k : ℝ)) := by
      rw [ascPochhammer_succ_eval]
    have h2 : (ascPochhammer ℝ (k + 1)).eval (-ν) =
        (-ν) * (ascPochhammer ℝ k).eval (-ν + 1) := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
    exact h1.symm.trans h2
  have hν0 : ν ≠ 0 := by simpa using hν 0
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hkν : (k : ℝ) - ν ≠ 0 := sub_ne_zero.mpr (hν k).symm
  have hden : (ascPochhammer ℝ k).eval (-ν + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero (fun j h ↦ hν (j + 1) (by push_cast; linarith)) k
  have hrat : (ascPochhammer ℝ k).eval (-ν) / (ascPochhammer ℝ k).eval (-ν + 1) =
      (-ν) / ((k : ℝ) - ν) := by
    rw [div_eq_div_iff hden hkν]
    linarith [hpoch]
  calc -((-x) ^ k / ((k ! : ℝ) * ((k : ℝ) - ν)))
      = (1 / ν) * (((-ν) / ((k : ℝ) - ν)) / (k ! : ℝ) * (-x) ^ k) := by
          field_simp [hν0, hkf, hkν]
    _ = (1 / ν) * (((ascPochhammer ℝ k).eval (-ν) / (ascPochhammer ℝ k).eval (-ν + 1)) /
          (k ! : ℝ) * (-x) ^ k) := by rw [hrat]
    _ = (1 / ν) * ((ascPochhammer ℝ k).eval (-ν) * (-x) ^ k /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval (-ν + 1))) := by ring

/-- **Theorem `\label{I_2F2}`**: two-term `${}_2F_2$` hypergeometric representation of the
type I convolution function `((n + m - 1)! / (m - 1)!) * typeIConvFun α ν n m x` on `(0, ∞)`
for `1 ≤ m`, `-1 < α`, `-1 < α + ν`, and `ν ∉ ℤ`. -/
theorem typeIConvFun_eq_2F2 {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ((n + m - 1)! : ℝ) / ((m - 1)! : ℝ) * typeIConvFun α ν n m x =
      (ascPochhammer ℝ (n + m - 1)).eval (α + 1) / (ascPochhammer ℝ m).eval ν *
        hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x) +
      (ascPochhammer ℝ (n + m - 1)).eval (α + ν + 1) * Real.Gamma (-ν) / ((m - 1)! : ℝ) *
        hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x) * x ^ ν := by
  set N : ℕ := n + m - 1 with hN_def
  set M : ℕ := m - 1 with hM_def
  have hM1 : M + 1 = m := Nat.sub_add_cancel hm
  have hN1 : N + 1 = n + m := Nat.sub_add_cancel (by omega)
  have hM_cast : (M : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hM1
  have hN_cast : (N : ℝ) + 1 = ((n + m : ℕ) : ℝ) := by exact_mod_cast hN1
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
  have hαν1 : ∀ k : ℕ, α + ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrod := typeIConvFun_rodrigues α ν n m hν_neg hx
  have hinner : (fun t : ℝ ↦ t ^ N * gammaWeight α t *
        iteratedDeriv M (fun u ↦ u ^ M * (expIntWeight α ν u / gammaWeight α u)) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦
        Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
          (t ^ ((N : ℝ) + α + ν) * hgSeries ![-(m : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * t)) +
        ν⁻¹ * (M ! : ℝ) *
          (t ^ ((N : ℝ) + α) * hgSeries ![-(m : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * t)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hsplit_u : (fun u : ℝ ↦ u ^ M * (expIntWeight α ν u / gammaWeight α u)) =ᶠ[𝓝 t]
        fun u : ℝ ↦
          Real.Gamma (-ν) * (u ^ (ν + (M : ℝ)) * hgSeries ![] ![] u) +
          ν⁻¹ * (u ^ (M : ℝ) * hgSeries ![1] ![1 - ν] u) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      have hrat : expIntWeight α ν u / gammaWeight α u = Real.exp u * expIntegral (ν + 1) u := by
        rw [expIntWeight_def, gammaWeight_def,
          mul_div_mul_left _ _ (Real.rpow_pos_of_pos hu α).ne',
          div_eq_mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
      have hpow1 : u ^ (M : ℝ) * u ^ ν = u ^ (ν + (M : ℝ)) := by
        rw [← Real.rpow_add hu, add_comm]
      have hpow2 : (u ^ M : ℝ) = u ^ (M : ℝ) := (Real.rpow_natCast u M).symm
      rw [hrat, exp_mul_expIntegral_eq_hgSeries hν hu, mul_add, hpow2]
      calc u ^ (M : ℝ) * (Real.Gamma (-ν) * (u ^ ν * hgSeries ![] ![] u)) +
            u ^ (M : ℝ) * (ν⁻¹ * hgSeries ![1] ![1 - ν] u)
          = Real.Gamma (-ν) * ((u ^ (M : ℝ) * u ^ ν) * hgSeries ![] ![] u) +
            ν⁻¹ * (u ^ (M : ℝ) * hgSeries ![1] ![1 - ν] u) := by ring
        _ = Real.Gamma (-ν) * (u ^ (ν + (M : ℝ)) * hgSeries ![] ![] u) +
            ν⁻¹ * (u ^ (M : ℝ) * hgSeries ![1] ![1 - ν] u) := by rw [hpow1]
    have hcd_hg0 : ContDiff ℝ (⊤ : ℕ∞) (hgSeries ![] ![] : ℝ → ℝ) :=
      contDiff_hgSeries (le_refl 0) fun j ↦ j.elim0
    have hcd_hg1 : ContDiff ℝ (⊤ : ℕ∞) (hgSeries ![1] ![1 - ν]) :=
      contDiff_hgSeries (le_refl 1) fun j k ↦ by fin_cases j; simpa using h1_sub_ν k
    have hcd1 : ContDiffAt ℝ M
        (fun u : ℝ ↦ Real.Gamma (-ν) * (u ^ (ν + (M : ℝ)) * hgSeries ![] ![] u)) t :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne ht.ne').mul
        (hcd_hg0.contDiffAt.of_le (by simp)))
    have hcd2 : ContDiffAt ℝ M (fun u : ℝ ↦ ν⁻¹ * (u ^ (M : ℝ) * hgSeries ![1] ![1 - ν] u)) t :=
      contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne ht.ne').mul
        (hcd_hg1.contDiffAt.of_le (by simp)))
    have hder1 : iteratedDeriv M
        (fun u : ℝ ↦ Real.Gamma (-ν) * (u ^ (ν + (M : ℝ)) * hgSeries ![] ![] u)) t =
        Real.Gamma (-ν) * ((ascPochhammer ℝ M).eval (ν + 1) * t ^ ν *
          hgSeries ![ν + (m : ℝ)] ![ν + 1] t) := by
      rw [iteratedDeriv_const_mul_field]
      have hd1 := iteratedDeriv_rpow_mul_hgSeries (le_refl 0) (ν + (M : ℝ)) M
        (a := ![]) (b := ![]) (fun j ↦ j.elim0)
        (fun k ↦ by
          rw [show ν + (M : ℝ) + 1 - (M : ℝ) + (k : ℝ) = ν + 1 + (k : ℝ) by ring]
          exact hν_add1 k) ht
      have hcons_a1 : (Fin.cons (ν + (M : ℝ) + 1) ![] : Fin 1 → ℝ) = ![ν + (m : ℝ)] := by
        funext i; fin_cases i; simp [← hM_cast]; ring
      have hcons_b1 : (Fin.cons (ν + (M : ℝ) + 1 - (M : ℝ)) ![] : Fin 1 → ℝ) = ![ν + 1] := by
        funext j; fin_cases j; simp; ring
      rw [hd1, add_sub_cancel_right, hcons_a1, hcons_b1]
    have hder2 : iteratedDeriv M (fun u : ℝ ↦ ν⁻¹ * (u ^ (M : ℝ) * hgSeries ![1] ![1 - ν] u)) t =
        ν⁻¹ * ((M ! : ℝ) * hgSeries ![(m : ℝ)] ![1 - ν] t) := by
      rw [iteratedDeriv_const_mul_field]
      have hd2 := iteratedDeriv_rpow_mul_hgSeries (le_refl 1) (M : ℝ) M
        (a := ![1]) (b := ![1 - ν]) (fun j k ↦ by fin_cases j; simpa using h1_sub_ν k)
        (fun k ↦ by
          rw [show (M : ℝ) + 1 - (M : ℝ) + (k : ℝ) = 1 + (k : ℝ) by ring]
          positivity) ht
      have hcons_a2 : (Fin.cons ((M : ℝ) + 1) ![1] : Fin 2 → ℝ) = ![(m : ℝ), 1] := by
        funext i; fin_cases i <;> simp [hM_cast]
      have hcons_b2 : (Fin.cons ((M : ℝ) + 1 - (M : ℝ)) ![1 - ν] : Fin 2 → ℝ) = ![1, 1 - ν] := by
        funext j; fin_cases j <;> simp
      rw [hd2, sub_self, zero_add, Real.rpow_zero, mul_one, ascPochhammer_eval_one, hcons_a2,
        hcons_b2, hgSeries_cons_cancel (fun k ↦ by positivity)]
    rw [hsplit_u.iteratedDeriv_eq M, iteratedDeriv_fun_add hcd1 hcd2, hder1, hder2]
    have hk1 := exp_neg_mul_hgSeries_1F1 (ν + (m : ℝ)) hν_add1 t
    have hk2 := exp_neg_mul_hgSeries_1F1 (m : ℝ) h1_sub_ν t
    rw [show (ν + 1) - (ν + (m : ℝ)) = -(m : ℝ) + 1 by ring] at hk1
    rw [show (1 - ν) - (m : ℝ) = -(m : ℝ) - ν + 1 by ring,
      show (1 - ν : ℝ) = -ν + 1 by ring] at hk2
    have hpow_a : (t ^ N : ℝ) * gammaWeight α t * t ^ ν =
        t ^ ((N : ℝ) + α + ν) * Real.exp (-t) := by
      rw [gammaWeight_def, ← Real.rpow_natCast t N]
      have h1 : t ^ (N : ℝ) * (t ^ α * Real.exp (-t)) * t ^ ν =
          (t ^ (N : ℝ) * t ^ α * t ^ ν) * Real.exp (-t) := by ring
      rw [h1, ← Real.rpow_add ht, ← Real.rpow_add ht]
    have hpow_b : (t ^ N : ℝ) * gammaWeight α t = t ^ ((N : ℝ) + α) * Real.exp (-t) := by
      rw [gammaWeight_def, ← Real.rpow_natCast t N, ← mul_assoc, ← Real.rpow_add ht]
    have hres1 : (t ^ N : ℝ) * gammaWeight α t *
          (Real.Gamma (-ν) * ((ascPochhammer ℝ M).eval (ν + 1) * t ^ ν *
            hgSeries ![ν + (m : ℝ)] ![ν + 1] t)) =
        Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
          (t ^ ((N : ℝ) + α + ν) * hgSeries ![-(m : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * t)) := by
      rw [neg_one_mul]
      calc (t ^ N : ℝ) * gammaWeight α t *
            (Real.Gamma (-ν) * ((ascPochhammer ℝ M).eval (ν + 1) * t ^ ν *
              hgSeries ![ν + (m : ℝ)] ![ν + 1] t))
          = Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
              (((t ^ N : ℝ) * gammaWeight α t * t ^ ν) *
                hgSeries ![ν + (m : ℝ)] ![ν + 1] t) := by ring
        _ = Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
              (t ^ ((N : ℝ) + α + ν) * (Real.exp (-t) *
                hgSeries ![ν + (m : ℝ)] ![ν + 1] t)) := by rw [hpow_a]; ring
        _ = _ := by rw [hk1]
    have hres2 : (t ^ N : ℝ) * gammaWeight α t *
          (ν⁻¹ * ((M ! : ℝ) * hgSeries ![(m : ℝ)] ![1 - ν] t)) =
        ν⁻¹ * (M ! : ℝ) *
          (t ^ ((N : ℝ) + α) * hgSeries ![-(m : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * t)) := by
      rw [neg_one_mul, show (1 - ν : ℝ) = -ν + 1 by ring]
      calc (t ^ N : ℝ) * gammaWeight α t *
            (ν⁻¹ * ((M ! : ℝ) * hgSeries ![(m : ℝ)] ![-ν + 1] t))
          = ν⁻¹ * (M ! : ℝ) *
              (((t ^ N : ℝ) * gammaWeight α t) * hgSeries ![(m : ℝ)] ![-ν + 1] t) := by ring
        _ = ν⁻¹ * (M ! : ℝ) *
              (t ^ ((N : ℝ) + α) * (Real.exp (-t) * hgSeries ![(m : ℝ)] ![-ν + 1] t)) := by
            rw [hpow_b]; ring
        _ = _ := by rw [hk2]
    rw [mul_add, hres1, hres2]
  have hcd_f1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ hgSeries ![-(m : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * t)) :=
    (contDiff_hgSeries (le_refl 1) fun j k ↦ by fin_cases j; simpa using hν_add1 k).comp
      (contDiff_const.mul contDiff_id)
  have hcd_f2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ hgSeries ![-(m : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * t)) :=
    (contDiff_hgSeries (le_refl 1) fun j k ↦ by fin_cases j; simpa using hneg_ν_add1 k).comp
      (contDiff_const.mul contDiff_id)
  have hcd_T1 : ContDiffAt ℝ N (fun t : ℝ ↦
      Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
        (t ^ ((N : ℝ) + α + ν) * hgSeries ![-(m : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * t))) x :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      (hcd_f1.contDiffAt.of_le (by simp)))
  have hcd_T2 : ContDiffAt ℝ N (fun t : ℝ ↦
      ν⁻¹ * (M ! : ℝ) *
        (t ^ ((N : ℝ) + α) * hgSeries ![-(m : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * t))) x :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
      (hcd_f2.contDiffAt.of_le (by simp)))
  have hd_outer1 := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 1) ((N : ℝ) + α + ν) (-1) N
    (a := ![-(m : ℝ) + 1]) (b := ![ν + 1])
    (fun j k ↦ by fin_cases j; simpa using hν_add1 k)
    (fun k ↦ by
      rw [show (N : ℝ) + α + ν + 1 - (N : ℝ) + (k : ℝ) = α + ν + 1 + (k : ℝ) by ring]
      exact hαν1 k) hx
  have hd_outer2 := iteratedDeriv_rpow_mul_hgSeries_mul (le_refl 1) ((N : ℝ) + α) (-1) N
    (a := ![-(m : ℝ) - ν + 1]) (b := ![-ν + 1])
    (fun j k ↦ by fin_cases j; simpa using hneg_ν_add1 k)
    (fun k ↦ by
      rw [show (N : ℝ) + α + 1 - (N : ℝ) + (k : ℝ) = α + 1 + (k : ℝ) by ring]
      exact hα1 k) hx
  have houter : iteratedDeriv N
        (fun t : ℝ ↦ t ^ N * gammaWeight α t *
          iteratedDeriv M (fun u ↦ u ^ M * (expIntWeight α ν u / gammaWeight α u)) t) x =
      Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
        ((ascPochhammer ℝ N).eval (α + ν + 1) * x ^ (α + ν) *
          hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x)) +
      ν⁻¹ * (M ! : ℝ) *
        ((ascPochhammer ℝ N).eval (α + 1) * x ^ α *
          hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x)) := by
    have houter1 : iteratedDeriv N (fun t : ℝ ↦
          Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
            (t ^ ((N : ℝ) + α + ν) * hgSeries ![-(m : ℝ) + 1] ![ν + 1] ((-1 : ℝ) * t))) x =
        Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
          ((ascPochhammer ℝ N).eval (α + ν + 1) * x ^ (α + ν) *
            hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x)) := by
      have ha1 : (Fin.cons ((N : ℝ) + α + ν + 1) ![-(m : ℝ) + 1] : Fin 2 → ℝ) =
          ![((n + m : ℕ) : ℝ) + α + ν, -(m : ℝ) + 1] := by
        funext i; fin_cases i
        · change (N : ℝ) + α + ν + 1 = ((n + m : ℕ) : ℝ) + α + ν; rw [← hN_cast]; ring
        · rfl
      have hb1 : (Fin.cons ((N : ℝ) + α + ν + 1 - (N : ℝ)) ![ν + 1] : Fin 2 → ℝ) =
          ![α + ν + 1, ν + 1] := by
        funext j; fin_cases j <;> simp; ring
      rw [iteratedDeriv_const_mul_field, hd_outer1, ha1, hb1, neg_one_mul,
        hgSeries_swap2 (((n + m : ℕ) : ℝ) + α + ν) (-(m : ℝ) + 1) (α + ν + 1) (ν + 1) (-x),
        show (N : ℝ) + α + ν - (N : ℝ) + 1 = α + ν + 1 by ring,
        show (N : ℝ) + α + ν - (N : ℝ) = α + ν by ring]
    have houter2 : iteratedDeriv N (fun t : ℝ ↦
          ν⁻¹ * (M ! : ℝ) *
            (t ^ ((N : ℝ) + α) * hgSeries ![-(m : ℝ) - ν + 1] ![-ν + 1] ((-1 : ℝ) * t))) x =
        ν⁻¹ * (M ! : ℝ) *
          ((ascPochhammer ℝ N).eval (α + 1) * x ^ α *
            hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x)) := by
      have ha2 : (Fin.cons ((N : ℝ) + α + 1) ![-(m : ℝ) - ν + 1] : Fin 2 → ℝ) =
          ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] := by
        funext i; fin_cases i
        · change (N : ℝ) + α + 1 = ((n + m : ℕ) : ℝ) + α; rw [← hN_cast]; ring
        · rfl
      have hb2 : (Fin.cons ((N : ℝ) + α + 1 - (N : ℝ)) ![-ν + 1] : Fin 2 → ℝ) =
          ![α + 1, -ν + 1] := by
        funext j; fin_cases j <;> simp; ring
      rw [iteratedDeriv_const_mul_field, hd_outer2, ha2, hb2, neg_one_mul,
        show (N : ℝ) + α - (N : ℝ) + 1 = α + 1 by ring,
        show (N : ℝ) + α - (N : ℝ) = α by ring]
    rw [hinner.iteratedDeriv_eq N, iteratedDeriv_fun_add hcd_T1 hcd_T2, houter1, houter2]
  rw [← hN_def, ← hM_def] at hrod
  rw [hrod, houter]
  have hNf : (N ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hMf : (M ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
  have hpoch_M : (ascPochhammer ℝ M).eval (ν + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero hν_add1 M
  have hpoch_m : (ascPochhammer ℝ m).eval ν = ν * (ascPochhammer ℝ M).eval (ν + 1) := by
    rw [← hM1, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  have hν_ne : ν ≠ 0 := by simpa using hν 0
  have hx_a : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hx_av : x ^ (-α) * x ^ (α + ν) = x ^ ν := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hpoch_m]
  calc (N ! : ℝ) / (M ! : ℝ) *
        (x ^ (-α) / ((N ! : ℝ) * (ascPochhammer ℝ M).eval (ν + 1)) *
          (Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
            ((ascPochhammer ℝ N).eval (α + ν + 1) * x ^ (α + ν) *
              hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x)) +
          ν⁻¹ * (M ! : ℝ) *
            ((ascPochhammer ℝ N).eval (α + 1) * x ^ α *
              hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x))))
      = ((N ! : ℝ) / (M ! : ℝ) / ((N ! : ℝ) * (ascPochhammer ℝ M).eval (ν + 1)) *
          (ν⁻¹ * (M ! : ℝ) * ((ascPochhammer ℝ N).eval (α + 1) *
            hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x))) *
          (x ^ (-α) * x ^ α)) +
        ((N ! : ℝ) / (M ! : ℝ) / ((N ! : ℝ) * (ascPochhammer ℝ M).eval (ν + 1)) *
          (Real.Gamma (-ν) * (ascPochhammer ℝ M).eval (ν + 1) *
            ((ascPochhammer ℝ N).eval (α + ν + 1) *
              hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν]
                ![ν + 1, α + ν + 1] (-x))) *
          (x ^ (-α) * x ^ (α + ν))) := by ring
    _ = _ := by rw [hx_a, hx_av]; field_simp [hNf, hMf, hpoch_M, hν_ne]

/-- **Normalized type I `${}_2F_2$` representation**: explicit two-term `${}_2F_2$` formula for
any normalized type I function (`1 ≤ m`, `m ≤ n + 1`, `-1 < α`, `-1 < α + ν`, `ν ∉ ℤ`). -/
theorem typeIFun_eq_2F2_of_isNormalizedTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) {A B : ℝ[X]}
    (hAB : IsNormalizedTypeIMOP α ν n m A B) {x : ℝ} (hx : 0 < x) :
    typeIFun ν A B x = typeINormConst α ν n m *
      ((ascPochhammer ℝ (n + m - 1)).eval (α + 1) / (ascPochhammer ℝ m).eval ν *
        hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x) +
      (ascPochhammer ℝ (n + m - 1)).eval (α + ν + 1) * Real.Gamma (-ν) / ((m - 1)! : ℝ) *
        hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x) * x ^ ν) := by
  rw [typeIFun_eq_typeIConvFun hα hαν hm hmn hAB hx,
    ← typeIConvFun_eq_2F2 hα hαν hν hm hx]
  ring

/-- **General type I `${}_2F_2$` representation**: every type I function (`1 ≤ m`, `m ≤ n + 1`) is
a scalar multiple of the two-term `${}_2F_2$` combination from Theorem `\label{I_2F2}`. -/
theorem typeIFun_eq_const_mul_2F2_of_isTypeIMOP {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) {A B : ℝ[X]}
    (hAB : IsTypeIMOP α ν n m A B) :
    ∃ c : ℝ, ∀ x : ℝ, 0 < x →
      typeIFun ν A B x = c *
        ((ascPochhammer ℝ (n + m - 1)).eval (α + 1) / (ascPochhammer ℝ m).eval ν *
          hgSeries ![((n + m : ℕ) : ℝ) + α, -(m : ℝ) - ν + 1] ![α + 1, -ν + 1] (-x) +
        (ascPochhammer ℝ (n + m - 1)).eval (α + ν + 1) * Real.Gamma (-ν) / ((m - 1)! : ℝ) *
          hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x) *
          x ^ ν) := by
  obtain ⟨c, hc⟩ := typeIFun_eq_const_mul_typeIConvFun hα hαν hm hmn hAB
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [hc x hx, typeIConvFun_eq_2F2 hα hαν hν hm hx]

end Hypergeometric2F2

/-! ### 2. Third-Order Differential Equation `\label{I_diff_eq}` and `B_{n,m}` Formula -/

section DiffEqAndPolyB

private lemma contDiffAt_typeIFun (ν : ℝ) (A B : ℝ[X]) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ k (typeIFun ν A B) x := by
  have hfun : typeIFun ν A B =
      fun t ↦ A.eval t * Real.exp (-t) + B.eval t * expIntegral (ν + 1) t :=
    funext fun t ↦ typeIFun_def ν A B t
  rw [hfun]
  have hcdA : ContDiffAt ℝ k (fun t ↦ A.eval t) x :=
    (contDiff_poly_eval A).contDiffAt.of_le (by simp)
  have hcdB : ContDiffAt ℝ k (fun t ↦ B.eval t) x :=
    (contDiff_poly_eval B).contDiffAt.of_le (by simp)
  have hcdExp : ContDiffAt ℝ k (fun t ↦ Real.exp (-t)) x :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  exact (hcdA.mul hcdExp).add (hcdB.mul (contDiffAt_expIntegral (ν + 1) k hx))

private lemma diffOp2F2Neg_const_mul (a₁ a₂ b₁ b₂ c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ c * f t) x = c * diffOp2F2Neg a₁ a₂ b₁ b₂ f x := by
  rw [diffOp2F2Neg_def, diffOp2F2Neg_def, deriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]
  ring

private lemma diffOp2F2Neg_add (a₁ a₂ b₁ b₂ : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g x) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ (fun t ↦ f t + g t) x =
      diffOp2F2Neg a₁ a₂ b₁ b₂ f x + diffOp2F2Neg a₁ a₂ b₁ b₂ g x := by
  rw [diffOp2F2Neg_def, diffOp2F2Neg_def, diffOp2F2Neg_def,
    deriv_fun_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
    iteratedDeriv_fun_add (n := 2) (hf.of_le (by decide)) (hg.of_le (by decide)),
    iteratedDeriv_fun_add (n := 3) hf hg]
  ring

private lemma diffOp2F2Neg_congr_nhds (a₁ a₂ b₁ b₂ : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hfg : f =ᶠ[𝓝 x] g) :
    diffOp2F2Neg a₁ a₂ b₁ b₂ f x = diffOp2F2Neg a₁ a₂ b₁ b₂ g x := by
  rw [diffOp2F2Neg_def, diffOp2F2Neg_def, hfg.eq_of_nhds, hfg.deriv_eq,
    hfg.iteratedDeriv_eq 2, hfg.iteratedDeriv_eq 3]

/-- **Proposition `\label{I_diff_eq}`**: every type I function `y = typeIFun ν A B` satisfies
the third-order `${}_2F_2$` differential equation on `(0, ∞)` (covering both `1 ≤ m` and
`m = 0`). -/
theorem typeIFun_diff_eq {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m)
    {A B : ℝ[X]} (hAB : IsTypeIMOP α ν n m A B) {x : ℝ} (hx : 0 < x) :
    diffOp2F2Neg (((n + m : ℕ) : ℝ) + α) (-(m : ℝ) - ν + 1) (α + 1) (-ν + 1)
      (typeIFun ν A B) x = 0 ∧
      x ^ 2 * iteratedDeriv 3 (typeIFun ν A B) x +
        x * (α - ν + 3 + x) * iteratedDeriv 2 (typeIFun ν A B) x +
        ((α + 1) * (-ν + 1) + x * ((n : ℝ) + α - ν + 2)) * deriv (typeIFun ν A B) x +
        (((n + m : ℕ) : ℝ) + α) * (-(m : ℝ) - ν + 1) * typeIFun ν A B x = 0 := by
  set a₁ : ℝ := ((n + m : ℕ) : ℝ) + α
  set a₂ : ℝ := -(m : ℝ) - ν + 1
  set b₁ : ℝ := α + 1
  set b₂ : ℝ := -ν + 1
  have hα1 : ∀ k : ℕ, α + 1 + (k : ℝ) ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hαν1 : ∀ k : ℕ, α + ν + 1 + (k : ℝ) ≠ 0 := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hν_add1 : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hν (-((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hneg_ν_add1 : ∀ k : ℕ, -ν + 1 + (k : ℝ) ≠ 0 := fun k h ↦
    hν (((k + 1 : ℕ) : ℤ)) (by push_cast; linarith)
  have hop : diffOp2F2Neg a₁ a₂ b₁ b₂ (typeIFun ν A B) x = 0 := by
    by_cases hm : m = 0
    · subst hm
      have hn : 1 ≤ n := by omega
      obtain ⟨c, hc⟩ := realMellin_typeIFun_of_isTypeIMOP hα hαν hmn hnm hAB
      let g : ℝ → ℝ := fun t ↦
        (c * ((n - 1)! : ℝ)) * ((genLaguerre ℝ α (n - 1)).eval t * Real.exp (-t))
      have heq_on : EqOn (typeIFun ν A B) g (Ioi 0) :=
        eqOn_Ioi_of_realMellin_eq (continuousOn_typeIFun ν A B)
          (continuousOn_const.mul
            ((contDiff_poly_eval _).continuous.mul
              (Real.continuous_exp.comp continuous_neg)).continuousOn)
          (fun _ hs ↦ integrableOn_typeIFun_mul_rpow ν A B hs)
          (fun s hs ↦ IntegrableOn.congr_fun
            ((integrableOn_genLaguerre_mul_exp_neg_rpow α (n - 1)
              ((le_max_left 0 (-ν)).trans_lt hs)).const_mul (c * ((n - 1)! : ℝ)))
            (fun _ _ ↦ by simp only [g]; ring) measurableSet_Ioi)
          (fun s hs ↦ by
            have hs0 : 0 < s := (le_max_left 0 (-ν)).trans_lt hs
            rw [hc s hs, realMellin_const_mul, realMellin_def,
              mellin_genLaguerre_mul_exp_neg α (n - 1) hs0, typeIMellin_def]
            simp only [add_zero, ascPochhammer_zero, eval_one, div_one]
            field_simp [Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero])
      have hev : typeIFun ν A B =ᶠ[𝓝 x] g :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦ heq_on ht
      have hg_eq : g = fun t : ℝ ↦
          (c * (ascPochhammer ℝ (n - 1)).eval (α + 1)) *
            hgSeries ![((n + 0 : ℕ) : ℝ) + α, -(0 : ℝ) - ν + 1] ![α + 1, -ν + 1] (-t) := by
        funext t
        have hlag := genLaguerre_eq_1F1 α (n - 1) hα1 t
        rw [← hgSeries_eq_terminatingGeneralized (i₀ := 0) (m := n - 1)
          (a := ![-((n - 1 : ℕ) : ℝ)]) ![α + 1] t rfl] at hlag
        have hkm := exp_neg_mul_hgSeries_1F1 (-((n - 1 : ℕ) : ℝ)) hα1 t
        have hcast_n : ((n + 0 : ℕ) : ℝ) + α = (α + 1) - (-((n - 1 : ℕ) : ℝ)) := by
          have : n - 1 + 1 = n := Nat.sub_add_cancel hn
          have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
          simp only [add_zero]; linarith
        rw [hcast_n, show -(0 : ℝ) - ν + 1 = -ν + 1 by ring,
          hgSeries_snoc_cancel hneg_ν_add1 (-t)]
        dsimp only [g]
        have hnf : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero
        calc c * ((n - 1)! : ℝ) * ((genLaguerre ℝ α (n - 1)).eval t * Real.exp (-t))
            = c * ((n - 1)! : ℝ) * ((ascPochhammer ℝ (n - 1)).eval (α + 1) / ((n - 1)! : ℝ) *
                (Real.exp (-t) * hgSeries ![-((n - 1 : ℕ) : ℝ)] ![α + 1] t)) := by
              rw [hlag]; ring
          _ = c * (ascPochhammer ℝ (n - 1)).eval (α + 1) *
                (Real.exp (-t) * hgSeries ![-((n - 1 : ℕ) : ℝ)] ![α + 1] t) := by
              field_simp [hnf]
          _ = _ := by rw [hkm]
      have h0 := diffOp2F2Neg_hgSeries a₁ a₂ b₁ b₂ (fun k ↦ ⟨hα1 k, hneg_ν_add1 k⟩) x
      dsimp only [a₁, a₂, b₁, b₂] at h0 ⊢
      simp only [Nat.cast_zero] at h0 ⊢
      rw [diffOp2F2Neg_congr_nhds _ _ _ _ hev, hg_eq, diffOp2F2Neg_const_mul, h0, mul_zero]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      obtain ⟨c, hc⟩ := typeIFun_eq_const_mul_2F2_of_isTypeIMOP hα hαν hν hm1 hmn hAB
      set k₁ : ℝ := (ascPochhammer ℝ (n + m - 1)).eval (α + 1) / (ascPochhammer ℝ m).eval ν
      set k₂ : ℝ := (ascPochhammer ℝ (n + m - 1)).eval (α + ν + 1) * Real.Gamma (-ν) /
        ((m - 1)! : ℝ)
      let f₁ : ℝ → ℝ := fun t ↦ hgSeries ![a₁, a₂] ![b₁, b₂] (-t)
      let f₂ : ℝ → ℝ := fun t ↦
        t ^ (1 - b₂) * hgSeries ![a₁ - b₂ + 1, a₂ - b₂ + 1] ![b₁ - b₂ + 1, 2 - b₂] (-t)
      have hev : typeIFun ν A B =ᶠ[𝓝 x] fun t ↦ c * (k₁ * f₁ t + k₂ * f₂ t) := by
        filter_upwards [eventually_gt_nhds hx] with t ht
        rw [hc t ht]
        have hf2_eq : f₂ t = hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν]
            ![ν + 1, α + ν + 1] (-t) * t ^ ν := by
          have ha_eq : ![a₁ - b₂ + 1, a₂ - b₂ + 1] =
              ![((n + m : ℕ) : ℝ) + α + ν, -(m : ℝ) + 1] := by
            funext i; fin_cases i
            · simp [a₁, a₂, b₂]; ring
            · simp [a₁, a₂, b₂]
          have hb_eq : ![b₁ - b₂ + 1, 2 - b₂] = ![α + ν + 1, ν + 1] := by
            funext j; fin_cases j
            · simp [b₁, b₂]
            · simp [b₁, b₂]; ring
          dsimp only [f₂]
          rw [show (1 : ℝ) - b₂ = ν by dsimp [b₂]; ring, ha_eq, hb_eq,
            hgSeries_swap2 (((n + m : ℕ) : ℝ) + α + ν) (-(m : ℝ) + 1) (α + ν + 1) (ν + 1) (-t),
            mul_comm]
        rw [hf2_eq]
        dsimp only [f₁, a₁, a₂, b₁, b₂]
        ring
      have hcd1 : ContDiffAt ℝ 3 (fun t ↦ k₁ * f₁ t) x :=
        contDiffAt_const.mul (((contDiff_hgSeries (le_refl 2) (a := ![a₁, a₂])
          fun j k ↦ by
            fin_cases j
            · change α + 1 + (k : ℝ) ≠ 0; exact hα1 k
            · change -ν + 1 + (k : ℝ) ≠ 0; exact hneg_ν_add1 k).comp
          contDiff_neg).contDiffAt.of_le (by simp))
      have hcd2 : ContDiffAt ℝ 3 (fun t ↦ k₂ * f₂ t) x :=
        contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx.ne').mul
          (((contDiff_hgSeries (le_refl 2) (a := ![a₁ - b₂ + 1, a₂ - b₂ + 1])
            fun j k ↦ by
              fin_cases j
              · simpa [b₁, b₂, show α + 1 - (-ν + 1) + 1 = α + ν + 1 by ring] using hαν1 k
              · simpa [b₂, show 2 - (-ν + 1) = ν + 1 by ring] using hν_add1 k).comp
            contDiff_neg).contDiffAt.of_le (by simp)))
      have h1 : diffOp2F2Neg a₁ a₂ b₁ b₂ f₁ x = 0 :=
        diffOp2F2Neg_hgSeries a₁ a₂ b₁ b₂ (fun k ↦ ⟨hα1 k, hneg_ν_add1 k⟩) x
      have h2 : diffOp2F2Neg a₁ a₂ b₁ b₂ f₂ x = 0 :=
        diffOp2F2Neg_branch2 a₁ a₂ b₁ b₂
          (fun k ↦ ⟨by simpa [b₁, b₂, show α + 1 - (-ν + 1) + 1 = α + ν + 1 by ring] using hαν1 k,
            by simpa [b₂, show 2 - (-ν + 1) = ν + 1 by ring] using hν_add1 k⟩) hx
      rw [diffOp2F2Neg_congr_nhds a₁ a₂ b₁ b₂ hev, diffOp2F2Neg_const_mul,
        diffOp2F2Neg_add a₁ a₂ b₁ b₂ hcd1 hcd2, diffOp2F2Neg_const_mul, diffOp2F2Neg_const_mul,
        h1, h2, mul_zero, mul_zero, add_zero, mul_zero]
  refine ⟨hop, Eq.trans ?_ hop⟩
  rw [diffOp2F2Neg_def]
  dsimp only [a₁, a₂, b₁, b₂]
  push_cast
  ring

private def stepA (A B : ℝ[X]) : ℝ[X] := X * A.derivative - X * A - B

private def stepB (ν : ℝ) (B : ℝ[X]) : ℝ[X] := X * B.derivative + C ν * B

private lemma thetaOp_typeIFun (ν : ℝ) (A B : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    thetaOp (typeIFun ν A B) t = typeIFun ν (stepA A B) (stepB ν B) t := by
  have hdA := (A.hasDerivAt t).mul (by simpa using (hasDerivAt_neg t).exp)
  have hdB := (B.hasDerivAt t).mul (hasDerivAt_expIntegral (ν + 1) ht)
  have hd : HasDerivAt (typeIFun ν A B)
      ((A.derivative.eval t * Real.exp (-t) + A.eval t * -Real.exp (-t)) +
        (B.derivative.eval t * expIntegral (ν + 1) t +
          B.eval t * -expIntegral (ν + 1 - 1) t)) t := by
    rw [funext (typeIFun_def ν A B)]
    exact hdA.add hdB
  have hrec := expIntegral_recurrence ν ht
  rw [thetaOp_apply, hd.deriv, typeIFun_def]
  simp only [stepA, stepB, eval_sub, eval_add, eval_mul, eval_X, eval_C, add_sub_cancel_right]
  linear_combination -B.eval t * hrec

private lemma thetaOp_rpow_mul_poly (ν : ℝ) (P : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    thetaOp (fun u : ℝ ↦ u ^ ν * P.eval u) t = t ^ ν * (stepB ν P).eval t := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ ν * P.eval u)
      (ν * t ^ (ν - 1) * P.eval t + t ^ ν * P.derivative.eval t) t :=
    (Real.hasDerivAt_rpow_const (p := ν) (Or.inl ht.ne')).mul (P.hasDerivAt t)
  have hpow : t * t ^ (ν - 1) = t ^ ν := by
    conv_rhs => rw [show ν = 1 + (ν - 1) by ring]
    rw [Real.rpow_add ht, Real.rpow_one]
  rw [thetaOp_apply, hd.deriv]
  simp only [stepB, eval_add, eval_mul, eval_X, eval_C]
  linear_combination ν * P.eval t * hpow

private lemma thetaOp_iter_eq_derivs_local {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    thetaOp y x = x * deriv y x ∧
    thetaOp (thetaOp y) x = x * deriv y x + x ^ 2 * iteratedDeriv 2 y x ∧
    thetaOp (thetaOp (thetaOp y)) x =
      x * deriv y x + 3 * x ^ 2 * iteratedDeriv 2 y x + x ^ 3 * iteratedDeriv 3 y x := by
  have hderiv_cd : ∀ {k : ℕ} {f : ℝ → ℝ} {t : ℝ},
      ContDiffAt ℝ (k + 1) f t → ContDiffAt ℝ k (deriv f) t := fun hf ↦ by
    simpa only [contDiffWithinAt_univ, derivWithin_univ] using
      (hf.contDiffWithinAt (s := Set.univ)).derivWithin uniqueDiffOn_univ le_rfl (Set.mem_univ _)
  have hcd1 : ContDiffAt ℝ 2 (deriv y) x := hderiv_cd hy
  have hcd2 : ContDiffAt ℝ 1 (iteratedDeriv 2 y) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hderiv_cd hcd1
  have ht2 : thetaOp (thetaOp y) =ᶠ[𝓝 x] fun t ↦ t * deriv y t + t ^ 2 * iteratedDeriv 2 y t := by
    filter_upwards [hy.eventually (by decide)] with t ht
    have hdt1 : DifferentiableAt ℝ (deriv y) t := (hderiv_cd ht).differentiableAt (by decide)
    have hd : HasDerivAt (fun s : ℝ ↦ s * deriv y s)
        (1 * deriv y t + t * deriv (deriv y) t) t :=
      (hasDerivAt_id t).mul hdt1.hasDerivAt
    rw [thetaOp_apply, thetaOp_def, hd.deriv, ← iteratedDeriv_one (f := y), ← iteratedDeriv_succ,
      iteratedDeriv_one]
    ring
  have ht3 : thetaOp (thetaOp (thetaOp y)) x =
      x * deriv y x + 3 * x ^ 2 * iteratedDeriv 2 y x + x ^ 3 * iteratedDeriv 3 y x := by
    rw [thetaOp_apply, ht2.deriv_eq]
    have hdt1 : DifferentiableAt ℝ (deriv y) x := hcd1.differentiableAt (by decide)
    have hdt2 : DifferentiableAt ℝ (iteratedDeriv 2 y) x := hcd2.differentiableAt (by decide)
    have hd : HasDerivAt (fun s : ℝ ↦ s * deriv y s + s ^ 2 * iteratedDeriv 2 y s)
        ((1 * deriv y x + x * deriv (deriv y) x) +
          (((2 : ℕ) : ℝ) * x ^ (2 - 1) * iteratedDeriv 2 y x +
            x ^ 2 * deriv (iteratedDeriv 2 y) x)) x :=
      ((hasDerivAt_id x).mul hdt1.hasDerivAt).add ((hasDerivAt_pow 2 x).mul hdt2.hasDerivAt)
    rw [hd.deriv, ← iteratedDeriv_succ (n := 2), ← iteratedDeriv_one (f := y),
      ← iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    ring
  exact ⟨rfl, ht2.eq_of_nhds, ht3⟩

private lemma diffOp2F2Neg_eq_thetaOp_local (a₁ a₂ b₁ b₂ : ℝ) {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 3 y x) :
    x * diffOp2F2Neg a₁ a₂ b₁ b₂ y x =
      (thetaOp (thetaOp (thetaOp y)) x +
        (b₁ + b₂ - 2) * thetaOp (thetaOp y) x +
        (b₁ - 1) * (b₂ - 1) * thetaOp y x) +
      x * (thetaOp (thetaOp y) x + (a₁ + a₂) * thetaOp y x + a₁ * a₂ * y x) := by
  obtain ⟨ht1, ht2, ht3⟩ := thetaOp_iter_eq_derivs_local hy
  rw [diffOp2F2Neg_def, ht1, ht2, ht3]
  ring

/-- **Proposition `\label{IB_2F2}`**: explicit `${}_2F_2$` hypergeometric formula for the second
type I polynomial `B_{n,m}(x)` for all `x : ℝ`, whenever `m ≤ n + 1`, `1 ≤ n + m`, `-1 < α`,
`-1 < α + ν`, and `ν ∉ ℤ`. -/
theorem typeI_B_eq_2F2 {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n m : ℕ} (hmn : m ≤ n + 1) (hnm : 1 ≤ n + m)
    {A B : ℝ[X]} (hAB : IsTypeIMOP α ν n m A B) (x : ℝ) :
    B.eval x = B.eval 0 *
      hgSeries ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x) := by
  by_cases hm : m = 0
  · subst hm
    have hB0 : B = 0 := by
      by_contra hne
      have hdeg := ((IsTypeIMOP_def _ _ _ _ _ _).mp hAB).2.1
      rw [Polynomial.degree_eq_natDegree hne] at hdeg
      exact absurd hdeg (not_lt.mpr (Nat.cast_nonneg _))
    simp [hB0]
  · set a₁ : ℝ := ((n + m : ℕ) : ℝ) + α
    set a₂ : ℝ := -(m : ℝ) - ν + 1
    set b₁ : ℝ := α + 1
    set b₂ : ℝ := -ν + 1
    let A₁ : ℝ[X] := stepA A B
    let B₁ : ℝ[X] := stepB ν B
    let A₂ : ℝ[X] := stepA A₁ B₁
    let B₂ : ℝ[X] := stepB ν B₁
    let A₃ : ℝ[X] := stepA A₂ B₂
    let B₃ : ℝ[X] := stepB ν B₂
    let PA : ℝ[X] :=
      A₃ + C (b₁ + b₂ - 2) * A₂ + C ((b₁ - 1) * (b₂ - 1)) * A₁ +
        X * (A₂ + C (a₁ + a₂) * A₁ + C (a₁ * a₂) * A)
    let PB : ℝ[X] :=
      B₃ + C (b₁ + b₂ - 2) * B₂ + C ((b₁ - 1) * (b₂ - 1)) * B₁ +
        X * (B₂ + C (a₁ + a₂) * B₁ + C (a₁ * a₂) * B)
    have hθ_typeI : ∀ P Q : ℝ[X], ∀ {t : ℝ}, 0 < t →
        thetaOp (typeIFun ν P Q) t = typeIFun ν (stepA P Q) (stepB ν Q) t :=
      fun P Q _ ht ↦ thetaOp_typeIFun ν P Q ht
    have hθ_rpow : ∀ P : ℝ[X], ∀ {t : ℝ}, 0 < t →
        thetaOp (fun u : ℝ ↦ u ^ ν * P.eval u) t = t ^ ν * (stepB ν P).eval t :=
      fun P _ ht ↦ thetaOp_rpow_mul_poly ν P ht
    have hPB_zero : PB = 0 := by
      have hcomb_zero : ∀ t : ℝ, 0 < t →
          PA.eval t * Real.exp (-t) + PB.eval t * expIntegral (ν + 1) t = 0 := by
        intro t ht
        have h1 : thetaOp (typeIFun ν A B) =ᶠ[𝓝 t] typeIFun ν A₁ B₁ :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ hθ_typeI A B hu
        have h2 : thetaOp (thetaOp (typeIFun ν A B)) =ᶠ[𝓝 t] typeIFun ν A₂ B₂ := by
          filter_upwards [Ioi_mem_nhds ht] with u hu
          have h1u : thetaOp (typeIFun ν A B) =ᶠ[𝓝 u] typeIFun ν A₁ B₁ :=
            Filter.eventually_of_mem (Ioi_mem_nhds hu) fun _ hw ↦ hθ_typeI A B hw
          rw [thetaOp_apply, h1u.deriv_eq, ← thetaOp_apply, hθ_typeI A₁ B₁ hu]
        have h3 : thetaOp (thetaOp (thetaOp (typeIFun ν A B))) t = typeIFun ν A₃ B₃ t := by
          have h2t : thetaOp (thetaOp (typeIFun ν A B)) =ᶠ[𝓝 t] typeIFun ν A₂ B₂ := h2
          rw [thetaOp_apply, h2t.deriv_eq, ← thetaOp_apply, hθ_typeI A₂ B₂ ht]
        have hode := (typeIFun_diff_eq hα hαν hν hmn hnm hAB ht).1
        have htheta := diffOp2F2Neg_eq_thetaOp_local a₁ a₂ b₁ b₂ (contDiffAt_typeIFun ν A B 3 ht)
        rw [hode, mul_zero, h1.eq_of_nhds, h2.eq_of_nhds, h3] at htheta
        have hrew : (typeIFun ν A₃ B₃ t + (b₁ + b₂ - 2) * typeIFun ν A₂ B₂ t +
              (b₁ - 1) * (b₂ - 1) * typeIFun ν A₁ B₁ t) +
              t * (typeIFun ν A₂ B₂ t + (a₁ + a₂) * typeIFun ν A₁ B₁ t +
                a₁ * a₂ * typeIFun ν A B t) =
            PA.eval t * Real.exp (-t) + PB.eval t * expIntegral (ν + 1) t := by
          simp only [PA, PB, typeIFun_def, eval_add, eval_mul, eval_C, eval_X]
          ring
        linarith
      have hν_neg : ∀ k : ℕ, ν ≠ -((k + 1 : ℕ) : ℝ) := fun k h ↦
        hν (-((k + 1 : ℕ) : ℤ)) (by simpa using h)
      exact (linearIndependent_exp_expIntegral_over_poly hν_neg hcomb_zero).2
    have hode_B : ∀ t : ℝ, 0 < t →
        diffOp2F2Neg a₁ a₂ b₁ b₂ (fun u : ℝ ↦ u ^ (1 - b₂) * B.eval u) t = 0 := by
      intro t ht
      have hcdB : ContDiffAt ℝ 3 (fun u : ℝ ↦ u ^ ν * B.eval u) t :=
        (Real.contDiffAt_rpow_const_of_ne ht.ne').mul ((contDiff_poly_eval B).contDiffAt.of_le
          (by simp))
      have h1 : thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u) =ᶠ[𝓝 t] fun u ↦ u ^ ν * B₁.eval u :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hu ↦ hθ_rpow B hu
      have h2 : thetaOp (thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u)) =ᶠ[𝓝 t]
          fun u ↦ u ^ ν * B₂.eval u := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        have h1u : thetaOp (fun w : ℝ ↦ w ^ ν * B.eval w) =ᶠ[𝓝 u] fun w ↦ w ^ ν * B₁.eval w :=
          Filter.eventually_of_mem (Ioi_mem_nhds hu) fun _ hw ↦ hθ_rpow B hw
        rw [thetaOp_apply, h1u.deriv_eq, ← thetaOp_apply, hθ_rpow B₁ hu]
      have h3 : thetaOp (thetaOp (thetaOp (fun u : ℝ ↦ u ^ ν * B.eval u))) t =
          t ^ ν * B₃.eval t := by
        rw [thetaOp_apply, h2.deriv_eq, ← thetaOp_apply, hθ_rpow B₂ ht]
      have htheta := diffOp2F2Neg_eq_thetaOp_local a₁ a₂ b₁ b₂ hcdB
      rw [h1.eq_of_nhds, h2.eq_of_nhds, h3] at htheta
      have hmul : t * diffOp2F2Neg a₁ a₂ b₁ b₂ (fun u : ℝ ↦ u ^ ν * B.eval u) t = 0 := by
        rw [htheta]
        have hrew : (t ^ ν * B₃.eval t + (b₁ + b₂ - 2) * (t ^ ν * B₂.eval t) +
              (b₁ - 1) * (b₂ - 1) * (t ^ ν * B₁.eval t)) +
              t * (t ^ ν * B₂.eval t + (a₁ + a₂) * (t ^ ν * B₁.eval t) +
                a₁ * a₂ * (t ^ ν * B.eval t)) =
            t ^ ν * PB.eval t := by
          simp only [PB, eval_add, eval_mul, eval_C, eval_X]
          ring
        rw [hrew, hPB_zero, eval_zero, mul_zero]
      rw [show (1 : ℝ) - b₂ = ν by dsimp [b₂]; ring]
      exact (mul_eq_zero.mp hmul).resolve_left ht.ne'
    have hαν1 : ∀ k : ℕ, b₁ - b₂ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
      rw [show b₁ - b₂ + 1 + (k : ℝ) = α + ν + 1 + (k : ℝ) by dsimp [b₁, b₂]; ring]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hν1 : ∀ k : ℕ, 2 - b₂ + (k : ℝ) ≠ 0 := fun k h ↦
      hν (-((k + 1 : ℕ) : ℤ)) (by dsimp [b₂] at h; push_cast; linarith)
    have hB := eq_const_mul_hgSeries_of_diffOp2F2Neg_rpow_mul_poly a₁ a₂ b₁ b₂ B hαν1 hν1 hode_B x
    have ha_eq : ![a₁ - b₂ + 1, a₂ - b₂ + 1] =
        ![((n + m : ℕ) : ℝ) + α + ν, -(m : ℝ) + 1] := by
      funext i; fin_cases i
      · simp [a₁, a₂, b₂]; ring
      · simp [a₁, a₂, b₂]
    have hb_eq : ![b₁ - b₂ + 1, 2 - b₂] = ![α + ν + 1, ν + 1] := by
      funext j; fin_cases j
      · simp [b₁, b₂]
      · simp [b₁, b₂]; ring
    rw [ha_eq, hb_eq,
      hgSeries_swap2 (((n + m : ℕ) : ℝ) + α + ν) (-(m : ℝ) + 1) (α + ν + 1) (ν + 1) (-x)] at hB
    exact hB

/-- Terminating polynomial form of Proposition `\label{IB_2F2}` when `1 ≤ m`. -/
theorem typeI_B_eq_terminatingGeneralized {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (hν : ∀ k : ℤ, ν ≠ k) {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    {A B : ℝ[X]} (hAB : IsTypeIMOP α ν n m A B) (x : ℝ) :
    B.eval x = B.eval 0 *
      Hypergeometric.terminatingGeneralized (m - 1)
        ![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] ![ν + 1, α + ν + 1] (-x) := by
  have ha : (![-(m : ℝ) + 1, ((n + m : ℕ) : ℝ) + α + ν] : Fin 2 → ℝ) 0 = -((m - 1 : ℕ) : ℝ) := by
    simp only [Matrix.cons_val_zero]
    rw [Nat.cast_sub hm, Nat.cast_one]
    ring
  rw [typeI_B_eq_2F2 hα hαν hν hmn (by omega) hAB x,
    hgSeries_eq_terminatingGeneralized (i₀ := 0) (m := m - 1) ![ν + 1, α + ν + 1] (-x) ha]

end DiffEqAndPolyB

end Papers.arxiv_2211_04858

end
