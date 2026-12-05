module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Gosper's algorithm
   and Bell numbers", arXiv:2210.13520 (v1), https://arxiv.org/abs/2210.13520v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.RingTheory.PowerSeries.PCurvature
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Exponential Generating Functions for Bell Numbers and Hypergeometric Terms

This module formalizes the formal power series differential equations, uniqueness theorems,
recurrences, Bell-number factorizations, and real/complex analytic bridges for the exponential
generating functions $B(x) = \exp(\exp(x) - 1)$,
$f_{a, z}(x) = \exp(-z - (a - 1)x + z \exp(x))$, and
$g_{a, z}(x) = \exp(z^{-1} - a x - z^{-1} \exp(-x))$ studied in Robert Dougherty-Bliss,
"Gosper's algorithm and Bell numbers" (`arXiv:2210.13520v1`), proved under standard Lean axioms.

## Main declarations

- `expSubst_neg_mul_expSubst`, `isUnit_expSubst`, `expSubst_zsmul`,
  `eq_C_mul_expSubst_of_derivative_eq_mul`: exponential inverse, unit, integer-power, and
  first-order linear formal differential equation uniqueness $C' = W C$ built on
  `PowerSeries.integralZero`, `PowerSeries.eq_C_of_derivative_eq_zero`, and
  `PowerSeries.subst_exp_add`.
- `bellSeries`, `bellSeries_eq_completeBellSeries`, `coeff_bellSeries`,
  `bell_succ_eq_sum_choose`: formal exponential generating series of the Bell numbers, its
  identification with `PowerSeries.completeBellSeries`, its coefficient formula $\frac{b(d)}{d!}$,
  and the binomial Bell recurrence.
- `egfF`, `derivative_egfF`, `eq_neg_egfF_of_ode`, `factorial_mul_coeff_egfF_succ`: formal
  exponential generating series $f_{a, z}$, its differential equation
  $f_{a, z}' = ((1 - a) + z \exp(X)) f_{a, z}$, ODE uniqueness for $C = -f_{a, z}$, and its
  binomial coefficient recurrence.
- `egfG`, `derivative_egfG`, `prop3_egf_ode`, `eq_neg_egfG_of_ode`,
  `factorial_mul_coeff_egfG_rec`, `factorial_mul_coeff_egfG_lhs_rec`,
  `erratum_prop3_rec_lhs_counterexample`, `not_prop3_rec_lhs`,
  `erratum_prop3_unscaled_ode_counterexample`, `not_prop3_unscaled_ode`: formal exponential
  generating series $g_{a, z}$, its differential equation, its cleared-exponential ODE
  $C = z \exp(X) (a C + C')$, ODE uniqueness for $C = -g_{a, z}$, its coefficient recurrences,
  and concrete counterexamples and general characteristic-zero refutations for the unscaled ODE
  and omitted-term LHS recurrence display.
- `egfF_eq_exp_mul_bellSeries_pow`, `egfF_eq_exp_mul_bellSeries_zpow`,
  `egfG_inv_eq_exp_mul_bellSeries_neg_zpow`, `egfF_one_one`, `egfF_one_two`, `egfG_one_neg_one`,
  `factorial_mul_coeff_egfG_one_neg_one`: integer-parameter factorizations of $f_{a, z}$ and
  $g_{a, z^{-1}}$ in terms of $B(X)$ and $B(-X)$.
- `real_egfF_zpow_eq`, `complex_egfF_zpow_eq`, `real_egfG_inv_zpow_eq`, `complex_egfG_inv_zpow_eq`,
  `iteratedDeriv_real_egfF_eq`, `iteratedDeriv_complex_egfF_eq`, `iteratedDeriv_real_egfG_eq`,
  `iteratedDeriv_complex_egfG_eq`: real and complex pointwise identities for $f_{a, z}$ and
  $g_{a, 1/z}$, and agreement of $d$-th derivatives at $0$ with $d! [X^d] f_{a, z}$ and
  $d! [X^d] g_{a, z}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2210.13520v1`):

- Section 2:
  - Proposition 1: `bellSeries`, `bellSeries_eq_completeBellSeries`,
    `coeff_bellSeries`, `bell_succ_eq_sum_choose`.
  - Proposition 2: `egfF`, `derivative_egfF`, `eq_neg_egfF_of_ode`,
    `factorial_mul_coeff_egfF_succ`, `eq_C_mul_expSubst_of_derivative_eq_mul`,
    `iteratedDeriv_real_egfF_eq`, `iteratedDeriv_complex_egfF_eq`.
  - Proposition 3: `egfG`, `derivative_egfG`, `prop3_egf_ode`, `eq_neg_egfG_of_ode`,
    `factorial_mul_coeff_egfG_rec`, `factorial_mul_coeff_egfG_lhs_rec`,
    `erratum_prop3_rec_lhs_counterexample`, `not_prop3_rec_lhs`,
    `erratum_prop3_unscaled_ode_counterexample`, `not_prop3_unscaled_ode`,
    `iteratedDeriv_real_egfG_eq`, `iteratedDeriv_complex_egfG_eq`.
- Section 4:
  - Equation `\eqref{feqn}`: `egfF_eq_exp_mul_bellSeries_pow`, `egfF_eq_exp_mul_bellSeries_zpow`,
    `egfF_one_one`, `egfF_one_two`, `real_egfF_zpow_eq`, `complex_egfF_zpow_eq`.
  - Equation `\eqref{geqn}`: `egfG_inv_eq_exp_mul_bellSeries_neg_zpow`, `egfG_one_neg_one`,
    `factorial_mul_coeff_egfG_one_neg_one`, `real_egfG_inv_zpow_eq`, `complex_egfG_inv_zpow_eq`.

## Formalization notes

In the proof of Proposition 3 in `main.tex` (`arXiv:2210.13520v1`),
two intermediate displays contain typographical omissions:

1. On `main.tex:291`, rearranging the recurrence
   $z c(d + 1) = c(d) - z \sum_{0 \le j \le d} \bigl(a \binom{d}{j} + \binom{d}{j - 1}\bigr) c(j)$
   prints $c(d) = z \sum_j \bigl(a \binom{d}{j} + \binom{d}{j - 1}\bigr) c(j)$, omitting the
   $z c(d + 1)$ term on the right-hand side. The formalization proves the exact identity
   (`factorial_mul_coeff_egfG_lhs_rec`), together with a counterexample at $a = 2, z = 1, d = 0$
   over `ℚ` (`erratum_prop3_rec_lhs_counterexample`) and a general characteristic-zero refutation
   under all standing hypotheses (`not_prop3_rec_lhs`).
2. On `main.tex:296`, the displayed differential equation for
   $C(x) = -\exp(z^{-1} - a x - z^{-1} e^{-x})$ appears as $C(x) = z (e^x C(x) + e^x C'(x))$,
   omitting the factor $a$ multiplying $C(x)$ that arises when differentiating
   $C'(x) = (-a + z^{-1} e^{-x}) C(x)$. The formalization proves the scaled relation
   $C(x) = z e^x (a C(x) + C'(x))$ (`prop3_egf_ode`) and its uniqueness (`eq_neg_egfG_of_ode`),
   which yield the coefficient recurrence in Proposition 3 (`factorial_mul_coeff_egfG_rec`),
   together with the counterexample at $a = 2, z = 1$
   (`erratum_prop3_unscaled_ode_counterexample`) and the general characteristic-zero refutation
   under all standing hypotheses (`not_prop3_unscaled_ode`) for the unscaled display.
-/

@[expose] public section

namespace Papers.arxiv_2210_13520

open Finset
open scoped PowerSeries

/-! ### Formal power series integration and linear first-order ODE uniqueness -/

section PowerSeriesODE

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma eq_C_of_deriv_eq_zero {H : A⟦X⟧} (hH : PowerSeries.derivative H = 0) :
    H = PowerSeries.C (PowerSeries.constantCoeff H) := by
  have : HasUniqueDiv A := .of_module_rat A
  exact PowerSeries.derivative.ext (by rw [hH, PowerSeries.derivative_C]) (by simp)

/-- Multiplicative inverse identity $\exp(F) \exp(-F) = 1$ for any formal power series `F` with
zero constant coefficient over a commutative $\mathbb{Q}$-algebra `A`. -/
theorem expSubst_neg_mul_expSubst {F : A⟦X⟧} (hF : PowerSeries.constantCoeff F = 0) :
    (PowerSeries.exp A).subst F * (PowerSeries.exp A).subst (-F) = 1 := by
  rw [← PowerSeries.subst_exp_add hF (by simp [hF]), add_neg_cancel,
    PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one, map_one]

/-- Invertibility of $\exp(F)$ for any formal power series `F` with zero constant coefficient over
a commutative $\mathbb{Q}$-algebra `A`. -/
theorem isUnit_expSubst {F : A⟦X⟧} (hF : PowerSeries.constantCoeff F = 0) :
    IsUnit ((PowerSeries.exp A).subst F) :=
  isUnit_iff_exists_inv.mpr ⟨(PowerSeries.exp A).subst (-F), expSubst_neg_mul_expSubst hF⟩

private lemma val_inv_unit_expSubst {F : A⟦X⟧} (hF : PowerSeries.constantCoeff F = 0) :
    (((isUnit_expSubst hF).unit⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) = (PowerSeries.exp A).subst (-F) := by
  symm
  rw [← Units.mul_eq_one_iff_eq_inv, mul_comm, IsUnit.unit_spec]
  exact expSubst_neg_mul_expSubst hF

/-- Integer scalar multiples in the exponent become integer powers of the unit $\exp(F)$:
$\exp(n F) = \exp(F)^n$ for all $n \in \mathbb{Z}$. -/
theorem expSubst_zsmul {F : A⟦X⟧} (hF : PowerSeries.constantCoeff F = 0) (n : ℤ) :
    (PowerSeries.exp A).subst (n • F) =
      (((isUnit_expSubst hF).unit ^ n : (A⟦X⟧)ˣ) : A⟦X⟧) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, PowerSeries.subst_exp_nsmul hF m, zpow_natCast,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  | negSucc m =>
    rw [negSucc_zsmul, ← smul_neg, PowerSeries.subst_exp_nsmul (by simp [hF]) (m + 1),
      zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_unit_expSubst hF]

/-- Uniqueness for the first-order linear formal differential equation $C' = W C$ over a
commutative $\mathbb{Q}$-algebra `A`: any solution `C` equals
$C(0) \exp\!\left(\int_0^X W(t)\,dt\right)$. -/
theorem eq_C_mul_expSubst_of_derivative_eq_mul {C W : A⟦X⟧}
    (hC : PowerSeries.derivative C = W * C) :
    C = PowerSeries.C (PowerSeries.constantCoeff C) *
      (PowerSeries.exp A).subst (PowerSeries.integralZero W) := by
  set I : A⟦X⟧ := PowerSeries.integralZero W
  have hI : PowerSeries.constantCoeff I = 0 := PowerSeries.constantCoeff_integralZero W
  have hI' : PowerSeries.derivative I = W := PowerSeries.derivative_integralZero W
  have hsubNegI : PowerSeries.HasSubst (-I) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hI])
  set H : A⟦X⟧ := C * (PowerSeries.exp A).subst (-I)
  have hderiv : PowerSeries.derivative H = 0 := by
    simp only [H, Derivation.leibniz, PowerSeries.derivative_subst hsubNegI,
      PowerSeries.derivative_exp, map_neg, hI', hC, smul_eq_mul]
    ring
  have hconst : PowerSeries.constantCoeff H = PowerSeries.constantCoeff C := by
    rw [map_mul, PowerSeries.constantCoeff_subst_exp (by simp [hI]), mul_one]
  have hH : H = PowerSeries.C (PowerSeries.constantCoeff C) := by
    rw [eq_C_of_deriv_eq_zero hderiv, hconst]
  calc
    C = C * ((PowerSeries.exp A).subst (-I) * (PowerSeries.exp A).subst I) := by
      rw [mul_comm ((PowerSeries.exp A).subst (-I)), expSubst_neg_mul_expSubst hI, mul_one]
    _ = H * (PowerSeries.exp A).subst I := by simp only [H]; ring
    _ = PowerSeries.C (PowerSeries.constantCoeff C) * (PowerSeries.exp A).subst I := by rw [hH]

end PowerSeriesODE

/-! ### Canonical Bell and hypergeometric exponential generating series -/

section GeneratingSeries

/-- The formal exponential generating series
$B(X) = \exp(\exp(X) - 1) = \sum_{d \ge 0} \frac{b(d)}{d!} X^d$ of the Bell numbers over a
commutative $\mathbb{Q}$-algebra `K`. -/
noncomputable def bellSeries (K : Type*) [CommRing K] [Algebra ℚ K] : K⟦X⟧ :=
  (PowerSeries.exp K).subst (PowerSeries.exp K - 1)

/-- Definitional unfolding of `bellSeries`. -/
theorem bellSeries_def (K : Type*) [CommRing K] [Algebra ℚ K] :
    bellSeries K = (PowerSeries.exp K).subst (PowerSeries.exp K - 1) := rfl

/-- Constant term of `bellSeries K` equals `1`. -/
@[simp]
theorem constantCoeff_bellSeries (K : Type*) [CommRing K] [Algebra ℚ K] :
    PowerSeries.constantCoeff (bellSeries K) = 1 := by
  rw [bellSeries_def, PowerSeries.constantCoeff_subst_exp (by simp)]

/-- `bellSeries K` is a unit in `K⟦X⟧`. -/
theorem isUnit_bellSeries (K : Type*) [CommRing K] [Algebra ℚ K] : IsUnit (bellSeries K) := by
  rw [bellSeries_def]
  exact isUnit_expSubst (by simp)

/-- `PowerSeries.evalNegHom (bellSeries K)` is a unit in `K⟦X⟧`. -/
theorem isUnit_bellSeries_neg (K : Type*) [CommRing K] [Algebra ℚ K] :
    IsUnit (PowerSeries.evalNegHom (bellSeries K)) :=
  (isUnit_bellSeries K).map PowerSeries.evalNegHom

/-- `bellSeries K` equals the canonical complete Bell generating series
`PowerSeries.completeBellSeries (fun _ ↦ (1 : K))`. -/
theorem bellSeries_eq_completeBellSeries (K : Type*) [CommRing K] [Algebra ℚ K] :
    bellSeries K = PowerSeries.completeBellSeries (fun _ ↦ (1 : K)) := by
  have hexp : PowerSeries.expGenSeries (fun _ ↦ (1 : K)) = PowerSeries.exp K - 1 := by
    ext m
    cases m with
    | zero => simp
    | succ m => simp [one_div]
  rw [bellSeries_def, ← hexp, PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries]

/-- The $d$-th coefficient of `bellSeries K` is $\frac{b(d)}{d!}$, where $b(d)$ is the $d$-th Bell
number. -/
theorem coeff_bellSeries (K : Type*) [CommRing K] [Algebra ℚ K] (d : ℕ) :
    PowerSeries.coeff d (bellSeries K) =
      algebraMap ℚ K (d.factorial : ℚ)⁻¹ * (Nat.bell d : K) := by
  rw [bellSeries_eq_completeBellSeries, PowerSeries.coeff_completeBellSeries,
    Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
    Combinatorics.touchardBellPoly_def, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  simp

private lemma factorial_mul_coeff_exp_mul {K : Type*} [CommRing K] [Algebra ℚ K]
    (H : K⟦X⟧) (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (PowerSeries.exp K * H) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j H) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, Nat.sub_sub_self hjd, PowerSeries.coeff_exp]
  have hch_q : (d.factorial : ℚ) * (1 / ((d - j).factorial : ℚ)) =
      (d.choose j : ℚ) * (j.factorial : ℚ) := by
    have hch : (d.choose j : ℚ) * (j.factorial : ℚ) * ((d - j).factorial : ℚ) =
        (d.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjd
    have hnj0 : ((d - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - j))
    field_simp
    linarith
  have hd_cast : (d.factorial : K) = algebraMap ℚ K (d.factorial : ℚ) := by simp
  have hj_cast : (j.factorial : K) = algebraMap ℚ K (j.factorial : ℚ) := by simp
  have hch_cast : (d.choose j : K) = algebraMap ℚ K (d.choose j : ℚ) := by simp
  calc
    (d.factorial : K) * (algebraMap ℚ K (1 / ((d - j).factorial : ℚ)) * PowerSeries.coeff j H)
      = algebraMap ℚ K ((d.factorial : ℚ) * (1 / ((d - j).factorial : ℚ))) *
          PowerSeries.coeff j H := by rw [hd_cast, map_mul, mul_assoc]
    _ = algebraMap ℚ K ((d.choose j : ℚ) * (j.factorial : ℚ)) * PowerSeries.coeff j H := by
        rw [hch_q]
    _ = (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j H) := by
        rw [map_mul, ← hch_cast, ← hj_cast, mul_assoc]

/-- The hypergeometric exponential generating series
$f_{a, z}(X) = \exp((1 - a) X + z (\exp(X) - 1))$ over a commutative $\mathbb{Q}$-algebra `K`. -/
noncomputable def egfF {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) : K⟦X⟧ :=
  (PowerSeries.exp K).subst
    (PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C z * (PowerSeries.exp K - 1))

/-- Definitional unfolding of `egfF`. -/
theorem egfF_def {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) :
    egfF a z = (PowerSeries.exp K).subst
      (PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C z * (PowerSeries.exp K - 1)) := rfl

private lemma constantCoeff_egfF_arg {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) :
    PowerSeries.constantCoeff
      (PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C z * (PowerSeries.exp K - 1)) = 0 := by
  simp

/-- Constant term of `egfF a z` equals `1`. -/
@[simp]
theorem constantCoeff_egfF {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) :
    PowerSeries.constantCoeff (egfF a z) = 1 := by
  rw [egfF_def, PowerSeries.constantCoeff_subst_exp (constantCoeff_egfF_arg a z)]

/-- First-order linear differential equation satisfied by `egfF a z`:
$f_{a, z}'(X) = ((1 - a) + z \exp(X)) f_{a, z}(X)$. -/
theorem derivative_egfF {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) :
    PowerSeries.derivative (egfF a z) =
      (PowerSeries.C (1 - a) + PowerSeries.C z * PowerSeries.exp K) * egfF a z := by
  have hsub : PowerSeries.HasSubst
      (PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C z * (PowerSeries.exp K - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_egfF_arg a z)
  rw [egfF_def, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
  have hd : PowerSeries.derivative
      (PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C z * (PowerSeries.exp K - 1)) =
      PowerSeries.C (1 - a) + PowerSeries.C z * PowerSeries.exp K := by
    simp [Derivation.leibniz, PowerSeries.derivative_exp]
  rw [hd, mul_comm]

/-- ODE uniqueness for Proposition 2 (`main.tex:243-246`): any formal power series `C` over a
commutative $\mathbb{Q}$-algebra `K` satisfying $C' = ((1 - a) + z \exp(X)) C$ and $C(0) = -1$
equals `-egfF a z`. -/
theorem eq_neg_egfF_of_ode {K : Type*} [CommRing K] [Algebra ℚ K] (a z : K) {C : K⟦X⟧}
    (hC : PowerSeries.derivative C =
      (PowerSeries.C (1 - a) + PowerSeries.C z * PowerSeries.exp K) * C)
    (hC0 : PowerSeries.constantCoeff C = -1) :
    C = -egfF a z := by
  have hint : PowerSeries.integralZero
      (PowerSeries.C (1 - a) + PowerSeries.C z * PowerSeries.exp K) =
      PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C z * (PowerSeries.exp K - 1) := by
    refine (PowerSeries.eq_integralZero_of_derivative_eq ?_ (by simp)).symm
    simp [Derivation.leibniz, PowerSeries.derivative_exp]
  rw [eq_C_mul_expSubst_of_derivative_eq_mul hC, hC0, hint, egfF_def, map_neg, map_one,
    neg_one_mul]

/-- Binomial recurrence for the factorial-scaled coefficients $c(d) = d! [X^d] f_{a, z}(X)$:
$c(d + 1) = (1 - a) c(d) + z \sum_{j = 0}^d \binom{d}{j} c(j)$. -/
theorem factorial_mul_coeff_egfF_succ {K : Type*} [CommRing K] [Algebra ℚ K]
    (a z : K) (d : ℕ) :
    ((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfF a z) =
      (1 - a) * ((d.factorial : K) * PowerSeries.coeff d (egfF a z)) +
        z * ∑ j ∈ Finset.range (d + 1),
          (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j (egfF a z)) := by
  have hcoeff := congrArg (PowerSeries.coeff d) (derivative_egfF a z)
  rw [PowerSeries.coeff_derivative, add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc,
    PowerSeries.coeff_C_mul] at hcoeff
  have hmul := congrArg (fun r : K ↦ (d.factorial : K) * r) hcoeff
  have hL : (d.factorial : K) * (PowerSeries.coeff (d + 1) (egfF a z) * ((d : K) + 1)) =
      ((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfF a z) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hL, mul_add, ← mul_assoc (d.factorial : K) (1 - a), mul_comm (d.factorial : K) (1 - a),
    mul_assoc (1 - a), ← mul_assoc (d.factorial : K) z, mul_comm (d.factorial : K) z,
    mul_assoc z, factorial_mul_coeff_exp_mul] at hmul
  exact hmul

/-- Binomial recurrence for the Bell numbers:
$b(d + 1) = \sum_{j = 0}^d \binom{d}{j} b(j)$ for all $d \in \mathbb{N}$. -/
theorem bell_succ_eq_sum_choose (d : ℕ) :
    Nat.bell (d + 1) = ∑ j ∈ Finset.range (d + 1), d.choose j * Nat.bell j := by
  have hegf : egfF (1 : ℚ) 1 = bellSeries ℚ := by
    rw [egfF_def, bellSeries_def, sub_self, map_zero, zero_mul, zero_add, map_one, one_mul]
  have hrec := factorial_mul_coeff_egfF_succ (1 : ℚ) 1 d
  rw [hegf] at hrec
  have hc : ∀ n : ℕ, (n.factorial : ℚ) * PowerSeries.coeff n (bellSeries ℚ) = (Nat.bell n : ℚ) := by
    intro n
    rw [coeff_bellSeries]
    simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  rw [hc (d + 1), hc d, sub_self, zero_mul, zero_add, one_mul] at hrec
  have hsum : (∑ j ∈ Finset.range (d + 1), (d.choose j : ℚ) * (Nat.bell j : ℚ)) =
      ((∑ j ∈ Finset.range (d + 1), d.choose j * Nat.bell j : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [hc j], hsum] at hrec
  exact_mod_cast hrec

private lemma evalNegHom_eq_subst {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.evalNegHom f = f.subst (-PowerSeries.X) := by
  have h1 : PowerSeries.evalNegHom f = PowerSeries.rescale (-1 : R) f := rfl
  rw [h1, PowerSeries.rescale_eq_subst, neg_one_smul]

private lemma constantCoeff_evalNegHom {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.evalNegHom f) = PowerSeries.constantCoeff f := by
  rw [evalNegHom_eq_subst]
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (by simp : PowerSeries.constantCoeff (-PowerSeries.X : R⟦X⟧) = 0) f
  rwa [Algebra.algebraMap_self_apply] at h

private lemma constantCoeff_evalNegHom_exp_sub_one {K : Type*} [CommRing K] [Algebra ℚ K] :
    PowerSeries.constantCoeff (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) = 0 := by
  rw [map_sub, constantCoeff_evalNegHom, PowerSeries.constantCoeff_exp, map_one, sub_self]

private lemma derivative_evalNegHom {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.derivative (PowerSeries.evalNegHom f) =
      -PowerSeries.evalNegHom (PowerSeries.derivative f) := by
  rw [evalNegHom_eq_subst,
    PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    map_neg, PowerSeries.derivative_X, mul_neg_one, ← evalNegHom_eq_subst]

/-- The hypergeometric exponential generating series
$g_{a, z}(X) = \exp(-a X - z^{-1} (\exp(-X) - 1))$ over a characteristic-zero field `K`. -/
noncomputable def egfG {K : Type*} [Field K] [CharZero K] (a z : K) : K⟦X⟧ :=
  (PowerSeries.exp K).subst (-PowerSeries.C a * PowerSeries.X -
    PowerSeries.C z⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1))

/-- Definitional unfolding of `egfG`. -/
theorem egfG_def {K : Type*} [Field K] [CharZero K] (a z : K) :
    egfG a z = (PowerSeries.exp K).subst (-PowerSeries.C a * PowerSeries.X -
      PowerSeries.C z⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1)) := rfl

private lemma constantCoeff_egfG_arg {K : Type*} [Field K] [CharZero K] (a z : K) :
    PowerSeries.constantCoeff (-PowerSeries.C a * PowerSeries.X -
      PowerSeries.C z⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1)) = 0 := by
  rw [map_sub, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_sub, map_mul,
    constantCoeff_evalNegHom_exp_sub_one, mul_zero, neg_zero]

/-- Constant term of `egfG a z` equals `1`. -/
@[simp]
theorem constantCoeff_egfG {K : Type*} [Field K] [CharZero K] (a z : K) :
    PowerSeries.constantCoeff (egfG a z) = 1 := by
  rw [egfG_def, PowerSeries.constantCoeff_subst_exp (constantCoeff_egfG_arg a z)]

/-- First-order linear differential equation satisfied by `egfG a z`:
$g_{a, z}'(X) = (-a + z^{-1} \exp(-X)) g_{a, z}(X)$. -/
theorem derivative_egfG {K : Type*} [Field K] [CharZero K] (a z : K) :
    PowerSeries.derivative (egfG a z) =
      (-PowerSeries.C a + PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K)) *
        egfG a z := by
  have hsub : PowerSeries.HasSubst (-PowerSeries.C a * PowerSeries.X -
      PowerSeries.C z⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_egfG_arg a z)
  rw [egfG_def, PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
  have hd : PowerSeries.derivative (-PowerSeries.C a * PowerSeries.X -
      PowerSeries.C z⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1)) =
      -PowerSeries.C a + PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K) := by
    simp only [map_sub, Derivation.leibniz, map_neg, PowerSeries.derivative_C,
      PowerSeries.derivative_X, smul_eq_mul, mul_one, PowerSeries.derivative_one, sub_zero,
      derivative_evalNegHom, PowerSeries.derivative_exp]
    ring
  rw [hd, mul_comm]

/-- Cleared-exponential linear differential equation satisfied by $C = -g_{a, z}$ for $z \ne 0$:
$C = z \exp(X) (a C + C')$. -/
theorem prop3_egf_ode {K : Type*} [Field K] [CharZero K] (a z : K) (hz : z ≠ 0) :
    let C : K⟦X⟧ := -egfG a z
    C = PowerSeries.C z * PowerSeries.exp K * (PowerSeries.C a * C + PowerSeries.derivative C) := by
  intro C
  have hderiv : PowerSeries.derivative C =
      (-PowerSeries.C a + PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K)) * C := by
    simp only [C, map_neg, derivative_egfG]
    ring
  have hsum : PowerSeries.C a * C + PowerSeries.derivative C =
      PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K) * C := by
    rw [hderiv]
    ring
  rw [hsum]
  calc
    C = (PowerSeries.C z * PowerSeries.C z⁻¹) *
          (PowerSeries.exp K * PowerSeries.evalNegHom (PowerSeries.exp K)) * C := by
      rw [← map_mul, mul_inv_cancel₀ hz, map_one, PowerSeries.exp_mul_exp_neg_eq_one, one_mul,
        one_mul]
    _ = PowerSeries.C z * PowerSeries.exp K *
          (PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K) * C) := by ring

/-- ODE uniqueness for Proposition 3 (`main.tex:298-299`): for $z \ne 0$, any formal power series
`C` over a characteristic-zero field `K` satisfying $C = z \exp(X) (a C + C')$ and $C(0) = -1$
equals `-egfG a z`. -/
theorem eq_neg_egfG_of_ode {K : Type*} [Field K] [CharZero K] (a z : K) (hz : z ≠ 0)
    {C : K⟦X⟧}
    (hC : C = PowerSeries.C z * PowerSeries.exp K *
      (PowerSeries.C a * C + PowerSeries.derivative C))
    (hC0 : PowerSeries.constantCoeff C = -1) :
    C = -egfG a z := by
  have hmul := congrArg
    (fun s : K⟦X⟧ ↦ PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K) * s) hC
  have hinv : PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K) *
      (PowerSeries.C z * PowerSeries.exp K *
        (PowerSeries.C a * C + PowerSeries.derivative C)) =
      PowerSeries.C a * C + PowerSeries.derivative C := by
    calc
      PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K) *
          (PowerSeries.C z * PowerSeries.exp K *
            (PowerSeries.C a * C + PowerSeries.derivative C))
        = (PowerSeries.C z * PowerSeries.C z⁻¹) *
            (PowerSeries.exp K * PowerSeries.evalNegHom (PowerSeries.exp K)) *
            (PowerSeries.C a * C + PowerSeries.derivative C) := by ring
      _ = PowerSeries.C a * C + PowerSeries.derivative C := by
          rw [← map_mul, mul_inv_cancel₀ hz, map_one, PowerSeries.exp_mul_exp_neg_eq_one,
            one_mul, one_mul]
  rw [hinv] at hmul
  have hderiv : PowerSeries.derivative C =
      (-PowerSeries.C a + PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K)) * C := by
    linear_combination -hmul
  have hint : PowerSeries.integralZero
      (-PowerSeries.C a + PowerSeries.C z⁻¹ * PowerSeries.evalNegHom (PowerSeries.exp K)) =
      -PowerSeries.C a * PowerSeries.X -
        PowerSeries.C z⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) := by
    refine (PowerSeries.eq_integralZero_of_derivative_eq ?_ ?_).symm
    · simp only [map_sub, Derivation.leibniz, map_neg, PowerSeries.derivative_C,
        PowerSeries.derivative_X, smul_eq_mul, mul_one, PowerSeries.derivative_one, sub_zero,
        derivative_evalNegHom, PowerSeries.derivative_exp]
      ring
    · rw [map_sub, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_sub, map_mul,
        constantCoeff_evalNegHom_exp_sub_one, mul_zero, neg_zero]
  rw [eq_C_mul_expSubst_of_derivative_eq_mul hderiv, hC0, hint, egfG_def, map_neg, map_one,
    neg_one_mul]

private lemma sum_choose_mul_add_succ {R : Type*} [CommRing R] (a : R) (f : ℕ → R) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (d.choose j : R) * (a * f j + f (j + 1)) =
      f (d + 1) + ∑ j ∈ Finset.range (d + 1),
        (a * (d.choose j : R) + (if j = 0 then 0 else (d.choose (j - 1) : R))) * f j := by
  have hsplit : ∑ j ∈ Finset.range (d + 1), (d.choose j : R) * (a * f j + f (j + 1)) =
      (∑ j ∈ Finset.range (d + 1), a * (d.choose j : R) * f j) +
        (∑ j ∈ Finset.range (d + 1), (d.choose j : R) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hshift : ∑ j ∈ Finset.range (d + 1),
      (if j = 0 then 0 else (d.choose (j - 1) : R)) * f j =
      ∑ j ∈ Finset.range d, (d.choose j : R) * f (j + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hsucc : ∑ j ∈ Finset.range (d + 1), (d.choose j : R) * f (j + 1) =
      f (d + 1) + ∑ j ∈ Finset.range d, (d.choose j : R) * f (j + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, add_comm]
  have hrhs : ∑ j ∈ Finset.range (d + 1),
      (a * (d.choose j : R) + (if j = 0 then 0 else (d.choose (j - 1) : R))) * f j =
      (∑ j ∈ Finset.range (d + 1), a * (d.choose j : R) * f j) +
        (∑ j ∈ Finset.range (d + 1), (if j = 0 then 0 else (d.choose (j - 1) : R)) * f j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hsucc, hrhs, hshift]
  ring

/-- Binomial recurrence for the factorial-scaled coefficients $e(d) = d! [X^d] g_{a, z}(X)$ when
$z \ne 0$:
$z e(d + 1) = e(d) - z \sum_{j = 0}^d \left(a \binom{d}{j} + \binom{d}{j - 1}\right) e(j)$. -/
theorem factorial_mul_coeff_egfG_rec {K : Type*} [Field K] [CharZero K] {a z : K} (hz : z ≠ 0)
    (d : ℕ) :
    let e : ℕ → K := fun n ↦ (n.factorial : K) * PowerSeries.coeff n (egfG a z)
    z * e (d + 1) = e d - z * ∑ j ∈ Finset.range (d + 1),
      (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) * e j := by
  intro e
  have hode := congrArg Neg.neg (prop3_egf_ode a z hz)
  rw [map_neg] at hode
  have hode' : egfG a z =
      PowerSeries.C z * (PowerSeries.exp K *
        (PowerSeries.C a * egfG a z + PowerSeries.derivative (egfG a z))) := by
    linear_combination hode
  have hcoeff := congrArg (fun s : K⟦X⟧ ↦ (d.factorial : K) * PowerSeries.coeff d s) hode'
  rw [PowerSeries.coeff_C_mul, ← mul_assoc (d.factorial : K) z, mul_comm (d.factorial : K) z,
    mul_assoc z, factorial_mul_coeff_exp_mul] at hcoeff
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (j.factorial : K) *
          PowerSeries.coeff j (PowerSeries.C a * egfG a z + PowerSeries.derivative (egfG a z)) =
        a * e j + e (j + 1) := by
    intro j _
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
    have hj1 : (j.factorial : K) * (PowerSeries.coeff (j + 1) (egfG a z) * ((j : K) + 1)) =
        e (j + 1) := by
      simp only [e, Nat.factorial_succ]
      push_cast
      ring
    rw [mul_add, ← mul_assoc (j.factorial : K) a, mul_comm (j.factorial : K) a, mul_assoc a, hj1]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj],
    sum_choose_mul_add_succ a e d] at hcoeff
  linear_combination -hcoeff

/-- Corrected LHS-rearranged recurrence (`main.tex:291`) for the negated factorial-scaled
coefficients $c(d) = -d! [X^d] g_{a, z}(X)$ when $z \ne 0$:
$$c(d) = z c(d + 1) + z \sum_{j = 0}^d \left(a \binom{d}{j} + \binom{d}{j - 1}\right) c(j)
  = z \sum_{j = 0}^d \binom{d}{j} (a c(j) + c(j + 1)).$$ -/
theorem factorial_mul_coeff_egfG_lhs_rec {K : Type*} [Field K] [CharZero K] {a z : K}
    (hz : z ≠ 0) (d : ℕ) :
    let c : ℕ → K := fun n ↦ -((n.factorial : K) * PowerSeries.coeff n (egfG a z))
    c d = z * c (d + 1) + z * ∑ j ∈ Finset.range (d + 1),
      (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) * c j ∧
      c d = z * ∑ j ∈ Finset.range (d + 1), (d.choose j : K) * (a * c j + c (j + 1)) := by
  intro c
  have hrec := factorial_mul_coeff_egfG_rec (a := a) hz d
  dsimp only at hrec
  set S : K := ∑ j ∈ Finset.range (d + 1),
      (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) *
        ((j.factorial : K) * PowerSeries.coeff j (egfG a z))
  have hc_sum : ∑ j ∈ Finset.range (d + 1),
      (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) * c j = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c]
    ring
  have h1 : c d = z * c (d + 1) + z * ∑ j ∈ Finset.range (d + 1),
      (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) * c j := by
    rw [hc_sum]
    change -((d.factorial : K) * PowerSeries.coeff d (egfG a z)) =
      z * -(((d + 1).factorial : K) * PowerSeries.coeff (d + 1) (egfG a z)) + z * -S
    linear_combination hrec
  refine ⟨h1, ?_⟩
  rw [h1, sum_choose_mul_add_succ a c d, mul_add]

/-- Counterexample showing that at $a = 2, z = 1, d = 0$ (satisfying both $z \ne 0$ and
$\forall m \in \mathbb{N},\; a \ne -m$), the omitted-term recurrence display on `main.tex:291`
fails for $c(d) = -d! [X^d] g_{2, 1}(X)$, yielding $c(0) = -1$ whereas the right-hand side equals
$-2$. -/
theorem erratum_prop3_rec_lhs_counterexample :
    let a : ℚ := 2
    let z : ℚ := 1
    let c : ℕ → ℚ := fun n ↦ -((n.factorial : ℚ) * PowerSeries.coeff n (egfG a z))
    z ≠ 0 ∧ (∀ m : ℕ, a ≠ -(m : ℚ)) ∧
      c 0 ≠ z * ∑ j ∈ Finset.range (0 + 1),
        (a * ((0 : ℕ).choose j : ℚ) +
          (if j = 0 then 0 else ((0 : ℕ).choose (j - 1) : ℚ))) * c j := by
  intro a z c
  refine ⟨one_ne_zero, fun m hm ↦ ?_, ?_⟩
  · have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    linarith
  · have hc0 : c 0 = -1 := by simp [c]
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, ↓reduceIte, add_zero, hc0, a, z]
    norm_num

/-- Over any characteristic-zero field `K`, the omitted-term LHS recurrence display on
`main.tex:291` does not hold under the standing Proposition 3 hypotheses $z \ne 0$ and
$\forall m \in \mathbb{N},\; a \ne -m$ (witnessed at $a = 2, z = 1, d = 0$). -/
theorem not_prop3_rec_lhs {K : Type*} [Field K] [CharZero K] :
    ¬ ∀ (a z : K), z ≠ 0 → (∀ m : ℕ, a ≠ -(m : K)) → ∀ d : ℕ,
      let c : ℕ → K := fun n ↦ -((n.factorial : K) * PowerSeries.coeff n (egfG a z))
      c d = z * ∑ j ∈ Finset.range (d + 1),
        (a * (d.choose j : K) + (if j = 0 then 0 else (d.choose (j - 1) : K))) * c j := by
  intro h
  have ha : ∀ m : ℕ, (2 : K) ≠ -(m : K) := by
    intro m hm
    have hq : ((2 + m : ℕ) : K) = 0 := by
      push_cast
      linear_combination hm
    rw [Nat.cast_eq_zero] at hq
    omega
  have hbad := h 2 1 one_ne_zero ha 0
  dsimp only at hbad
  rw [Finset.range_one, Finset.sum_singleton] at hbad
  simp only [Nat.choose_self, Nat.cast_one, mul_one, ↓reduceIte, add_zero, Nat.factorial_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_egfG, one_mul, mul_neg] at hbad
  have h10 : (1 : K) = 0 := by linear_combination hbad
  exact one_ne_zero h10

/-- Counterexample showing that at $a = 2, z = 1$ (satisfying both $z \ne 0$ and
$\forall m \in \mathbb{N},\; a \ne -m$), the series $C = -g_{2, 1}$ does not satisfy the
unscaled differential equation $C = z (\exp(X) C + \exp(X) C')$ (since its constant term is $-1$,
whereas the right-hand side has constant term $0$). -/
theorem erratum_prop3_unscaled_ode_counterexample :
    let a : ℚ := 2
    let z : ℚ := 1
    let C : ℚ⟦X⟧ := -egfG a z
    z ≠ 0 ∧ (∀ m : ℕ, a ≠ -(m : ℚ)) ∧
      C ≠ PowerSeries.C z *
        (PowerSeries.exp ℚ * C + PowerSeries.exp ℚ * PowerSeries.derivative C) := by
  intro a z C
  refine ⟨one_ne_zero, fun m hm ↦ ?_, ?_⟩
  · have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    linarith
  · intro hbad
    have hgood := congrArg PowerSeries.constantCoeff (prop3_egf_ode a z one_ne_zero)
    change PowerSeries.constantCoeff C = _ at hgood
    have hC0 : PowerSeries.constantCoeff C = -1 := by simp [C]
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, map_add,
      hC0, a, z] at hgood
    have hderiv0 : PowerSeries.constantCoeff (PowerSeries.derivative C) = 1 := by linarith
    have hbad0 := congrArg PowerSeries.constantCoeff hbad
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, map_add,
      hC0, hderiv0, z] at hbad0
    norm_num at hbad0

/-- Over any characteristic-zero field `K`, the unscaled differential equation
$C = z (\exp(X) C + \exp(X) C')$ does not hold under the standing Proposition 3 hypotheses
$z \ne 0$ and $\forall m \in \mathbb{N},\; a \ne -m$ for $C = -g_{a, z}$ (witnessed at
$a = 2, z = 1$). -/
theorem not_prop3_unscaled_ode {K : Type*} [Field K] [CharZero K] :
    ¬ ∀ (a z : K), z ≠ 0 → (∀ m : ℕ, a ≠ -(m : K)) →
      let C : K⟦X⟧ := -egfG a z
      C = PowerSeries.C z *
        (PowerSeries.exp K * C + PowerSeries.exp K * PowerSeries.derivative C) := by
  intro h
  have ha : ∀ m : ℕ, (2 : K) ≠ -(m : K) := by
    intro m hm
    have hq : ((2 + m : ℕ) : K) = 0 := by
      push_cast
      linear_combination hm
    rw [Nat.cast_eq_zero] at hq
    omega
  have hbad := h 2 1 one_ne_zero ha
  dsimp only at hbad
  have hgood := congrArg PowerSeries.constantCoeff (prop3_egf_ode (2 : K) 1 one_ne_zero)
  have hC0 : PowerSeries.constantCoeff (-egfG (2 : K) 1) = -1 := by simp
  simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, map_add,
    hC0] at hgood
  have hbad0 := congrArg PowerSeries.constantCoeff hbad
  simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp, map_add,
    hC0] at hbad0
  have h10 : (1 : K) = 0 := by linear_combination hgood - hbad0
  exact one_ne_zero h10

end GeneratingSeries

/-! ### Connections with Bell numbers -/

section BellConnections

/-- For any natural number $n \in \mathbb{N}$, $f_{a, n}(X) = \exp((1 - a) X) B(X)^n$. -/
theorem egfF_eq_exp_mul_bellSeries_pow {K : Type*} [CommRing K] [Algebra ℚ K]
    (a : K) (n : ℕ) :
    egfF a (n : K) =
      (PowerSeries.exp K).subst (PowerSeries.C (1 - a) * PowerSeries.X) * bellSeries K ^ n := by
  have harg :
      PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C (n : K) * (PowerSeries.exp K - 1) =
        PowerSeries.C (1 - a) * PowerSeries.X + n • (PowerSeries.exp K - 1) := by
    rw [nsmul_eq_mul, map_natCast]
  rw [egfF_def, harg, PowerSeries.subst_exp_add (by simp) (by simp),
    PowerSeries.subst_exp_nsmul (by simp) n, bellSeries_def]

/-- For any integer $z \in \mathbb{Z}$, $f_{a, z}(X) = \exp((1 - a) X) B(X)^z$. -/
theorem egfF_eq_exp_mul_bellSeries_zpow {K : Type*} [CommRing K] [Algebra ℚ K]
    (a : K) (z : ℤ) :
    egfF a (z : K) =
      (PowerSeries.exp K).subst (PowerSeries.C (1 - a) * PowerSeries.X) *
        (((isUnit_bellSeries K).unit ^ z : (K⟦X⟧)ˣ) : K⟦X⟧) := by
  have harg :
      PowerSeries.C (1 - a) * PowerSeries.X + PowerSeries.C (z : K) * (PowerSeries.exp K - 1) =
        PowerSeries.C (1 - a) * PowerSeries.X + z • (PowerSeries.exp K - 1) := by
    rw [zsmul_eq_mul, map_intCast]
  rw [egfF_def, harg, PowerSeries.subst_exp_add (by simp) (by simp), expSubst_zsmul (by simp) z]
  rfl

private lemma evalNegHom_bellSeries_eq {K : Type*} [CommRing K] [Algebra ℚ K] :
    PowerSeries.evalNegHom (bellSeries K) =
      (PowerSeries.exp K).subst (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) := by
  rw [bellSeries_def, evalNegHom_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))]
  rw [PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    PowerSeries.subst_one, ← evalNegHom_eq_subst]

/-- For any nonzero integer $z \in \mathbb{Z}$, $g_{a, z^{-1}}(X) = \exp(-a X) B(-X)^{-z}$. -/
theorem egfG_inv_eq_exp_mul_bellSeries_neg_zpow {K : Type*} [Field K] [CharZero K]
    (a : K) (z : ℤ) (hz : z ≠ 0) :
    egfG a (z : K)⁻¹ =
      (PowerSeries.exp K).subst (-PowerSeries.C a * PowerSeries.X) *
        (((isUnit_bellSeries_neg K).unit ^ (-z) : (K⟦X⟧)ˣ) : K⟦X⟧) := by
  have hinv : ((z : K)⁻¹)⁻¹ = (z : K) :=
    inv_eq_of_mul_eq_one_right (inv_mul_cancel₀ (Int.cast_ne_zero.mpr hz))
  have harg : -PowerSeries.C a * PowerSeries.X -
      PowerSeries.C ((z : K)⁻¹)⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) =
      -PowerSeries.C a * PowerSeries.X +
        (-z) • (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) := by
    rw [hinv, neg_smul, zsmul_eq_mul, map_intCast, sub_eq_add_neg]
  have hsub : PowerSeries.constantCoeff (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) = 0 :=
    constantCoeff_evalNegHom_exp_sub_one
  rw [egfG_def, harg, PowerSeries.subst_exp_add (by simp) (by simp [hsub]),
    expSubst_zsmul hsub (-z)]
  congr 1
  have hu : (isUnit_expSubst hsub).unit = (isUnit_bellSeries_neg K).unit := by
    ext1
    exact evalNegHom_bellSeries_eq.symm
  rw [hu]

/-- Specialization at $a = 1, z = 1$: $f_{1, 1}(X) = B(X)$. -/
theorem egfF_one_one {K : Type*} [CommRing K] [Algebra ℚ K] :
    egfF (1 : K) 1 = bellSeries K := by
  rw [egfF_def, bellSeries_def, sub_self, map_zero, zero_mul, zero_add, map_one, one_mul]

/-- Specialization at $a = 1, z = 2$: $f_{1, 2}(X) = B(X)^2$. -/
theorem egfF_one_two {K : Type*} [CommRing K] [Algebra ℚ K] :
    egfF (1 : K) 2 = bellSeries K ^ 2 := by
  rw [show (2 : K) = ((2 : ℕ) : K) by norm_num, egfF_eq_exp_mul_bellSeries_pow, sub_self,
    map_zero, zero_mul, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp,
    map_one, map_one, one_mul]

/-- Specialization at $a = 1, z = -1$: $g_{1, -1}(X) = B'(-X)$. -/
theorem egfG_one_neg_one {K : Type*} [Field K] [CharZero K] :
    egfG (1 : K) (-1) = PowerSeries.evalNegHom (PowerSeries.derivative (bellSeries K)) := by
  have hderiv : PowerSeries.derivative (bellSeries K) = PowerSeries.exp K * bellSeries K := by
    rw [bellSeries_def,
      PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
      PowerSeries.derivative_exp, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one,
      sub_zero, mul_comm]
  rw [hderiv, map_mul]
  have harg : -PowerSeries.C (1 : K) * PowerSeries.X -
      PowerSeries.C (-1 : K)⁻¹ * (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) =
      -PowerSeries.X + (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) := by
    simp only [map_one, inv_neg, inv_one, map_neg, neg_mul, one_mul, sub_neg_eq_add]
  have hsub : PowerSeries.constantCoeff (PowerSeries.evalNegHom (PowerSeries.exp K) - 1) = 0 :=
    constantCoeff_evalNegHom_exp_sub_one
  rw [egfG_def, harg, PowerSeries.subst_exp_add (by simp) hsub, ← evalNegHom_eq_subst,
    ← evalNegHom_bellSeries_eq]

/-- Factorial-scaled coefficients of $g_{1, -1}(X)$ equal $(-1)^d b(d + 1)$. -/
theorem factorial_mul_coeff_egfG_one_neg_one {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfG (1 : K) (-1)) =
      (-1 : K) ^ d * (Nat.bell (d + 1) : K) := by
  rw [egfG_one_neg_one]
  have hresc : PowerSeries.evalNegHom (PowerSeries.derivative (bellSeries K)) =
      PowerSeries.rescale (-1 : K) (PowerSeries.derivative (bellSeries K)) := rfl
  rw [hresc, PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, coeff_bellSeries]
  have hq : (d.factorial : ℚ) * ((d + 1).factorial : ℚ)⁻¹ * ((d : ℚ) + 1) = 1 := by
    rw [Nat.factorial_succ]
    push_cast
    have hd0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hn0 : ((d : ℚ) + 1) ≠ 0 := by positivity
    rw [mul_inv_rev]
    calc
      (d.factorial : ℚ) * ((d.factorial : ℚ)⁻¹ * ((d : ℚ) + 1)⁻¹) * ((d : ℚ) + 1)
        = ((d.factorial : ℚ) * (d.factorial : ℚ)⁻¹) *
            (((d : ℚ) + 1)⁻¹ * ((d : ℚ) + 1)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hd0, inv_mul_cancel₀ hn0, mul_one]
  have h2 : (d.factorial : K) *
      (algebraMap ℚ K ((d + 1).factorial : ℚ)⁻¹ * ((d : K) + 1)) = 1 := by
    have hd_cast : (d.factorial : K) = algebraMap ℚ K (d.factorial : ℚ) := by simp
    have hn_cast : ((d : K) + 1) = algebraMap ℚ K ((d : ℚ) + 1) := by simp
    rw [hd_cast, hn_cast, ← mul_assoc, ← map_mul, ← map_mul, hq, map_one]
  calc
    (d.factorial : K) *
        ((-1 : K) ^ d * (algebraMap ℚ K ((d + 1).factorial : ℚ)⁻¹ * (Nat.bell (d + 1) : K) *
          ((d : K) + 1)))
      = (-1 : K) ^ d * (Nat.bell (d + 1) : K) *
          ((d.factorial : K) *
            (algebraMap ℚ K ((d + 1).factorial : ℚ)⁻¹ * ((d : K) + 1))) := by ring
    _ = (-1 : K) ^ d * (Nat.bell (d + 1) : K) := by rw [h2, mul_one]

end BellConnections

/-! ### Real and complex analytic bridges -/

section AnalyticBridges

private lemma iteratedDeriv_rexp_mul_zero {g : ℝ → ℝ} (hg : ∀ n : ℕ, ContDiff ℝ n g) (d : ℕ) :
    iteratedDeriv d (fun x ↦ Real.exp x * g x) 0 =
      ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * iteratedDeriv j g 0 := by
  have hmul : iteratedDeriv d (Real.exp * g) 0 = ∑ i ∈ Finset.range (d + 1),
      (d.choose i : ℝ) * iteratedDeriv i Real.exp 0 * iteratedDeriv (d - i) g 0 :=
    iteratedDeriv_mul Real.contDiff_exp.contDiffAt (hg d).contDiffAt
  change iteratedDeriv d (Real.exp * g) 0 = _
  rw [hmul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero, mul_one,
    Nat.choose_symm hjd, Nat.sub_sub_self hjd]

private lemma iteratedDeriv_cexp_mul_zero {g : ℂ → ℂ} (hg : ∀ n : ℕ, ContDiff ℂ n g) (d : ℕ) :
    iteratedDeriv d (fun x ↦ Complex.exp x * g x) 0 =
      ∑ j ∈ Finset.range (d + 1), (d.choose j : ℂ) * iteratedDeriv j g 0 := by
  have hmul : iteratedDeriv d (Complex.exp * g) 0 = ∑ i ∈ Finset.range (d + 1),
      (d.choose i : ℂ) * iteratedDeriv i Complex.exp 0 * iteratedDeriv (d - i) g 0 :=
    iteratedDeriv_mul Complex.contDiff_exp.contDiffAt (hg d).contDiffAt
  change iteratedDeriv d (Complex.exp * g) 0 = _
  rw [hmul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero, mul_one,
    Nat.choose_symm hjd, Nat.sub_sub_self hjd]

/-- Real analytic bridge for `egfF`: the $d$-th derivative at $0$ of
$x \mapsto \exp(-z - (a - 1) x + z e^x)$ equals $d! [X^d] f_{a, z}(X)$. -/
theorem iteratedDeriv_real_egfF_eq (a z : ℝ) (d : ℕ) :
    iteratedDeriv d (fun x : ℝ ↦ Real.exp (-z - (a - 1) * x + z * Real.exp x)) 0 =
      (d.factorial : ℝ) * PowerSeries.coeff d (egfF a z) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-z - (a - 1) * x + z * Real.exp x)
  have hderiv : deriv φ = fun x ↦ (1 - a) * φ x + z * (Real.exp x * φ x) := by
    ext x
    have hu : HasDerivAt (fun t : ℝ ↦ -z - (a - 1) * t + z * Real.exp t)
        (0 - (a - 1) * 1 + z * Real.exp x) x :=
      ((hasDerivAt_const x (-z)).sub ((hasDerivAt_id x).const_mul (a - 1))).add
        ((Real.hasDerivAt_exp x).const_mul z)
    have hφ : HasDerivAt φ ((1 - a) * φ x + z * (Real.exp x * φ x)) x := by
      convert hu.exp using 1
      ring
    exact hφ.deriv
  have hφ_smooth : ∀ n : ℕ, ContDiff ℝ n φ := fun n ↦ by fun_prop
  have hrec (n : ℕ) :
      iteratedDeriv (n + 1) φ 0 =
        (1 - a) * iteratedDeriv n φ 0 +
          z * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * iteratedDeriv j φ 0 := by
    rw [iteratedDeriv_succ', hderiv,
      iteratedDeriv_fun_add (contDiff_const.mul (hφ_smooth n)).contDiffAt
        (contDiff_const.mul (Real.contDiff_exp.mul (hφ_smooth n))).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_rexp_mul_zero hφ_smooth n]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      rw [hrec d, factorial_mul_coeff_egfF_succ a z d, ih d (Nat.lt_succ_self d)]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_range.mp hj)]

/-- Complex analytic bridge for `egfF`: the $d$-th complex derivative at $0$ of
$x \mapsto \exp(-z - (a - 1) x + z e^x)$ equals $d! [X^d] f_{a, z}(X)$. -/
theorem iteratedDeriv_complex_egfF_eq (a z : ℂ) (d : ℕ) :
    iteratedDeriv d (fun x : ℂ ↦ Complex.exp (-z - (a - 1) * x + z * Complex.exp x)) 0 =
      (d.factorial : ℂ) * PowerSeries.coeff d (egfF a z) := by
  let φ : ℂ → ℂ := fun x ↦ Complex.exp (-z - (a - 1) * x + z * Complex.exp x)
  have hderiv : deriv φ = fun x ↦ (1 - a) * φ x + z * (Complex.exp x * φ x) := by
    ext x
    have hu : HasDerivAt (fun t : ℂ ↦ -z - (a - 1) * t + z * Complex.exp t)
        (0 - (a - 1) * 1 + z * Complex.exp x) x :=
      ((hasDerivAt_const x (-z)).sub ((hasDerivAt_id x).const_mul (a - 1))).add
        ((Complex.hasDerivAt_exp x).const_mul z)
    have hφ : HasDerivAt φ ((1 - a) * φ x + z * (Complex.exp x * φ x)) x := by
      convert hu.cexp using 1
      ring
    exact hφ.deriv
  have hφ_smooth : ∀ n : ℕ, ContDiff ℂ n φ := fun n ↦ by fun_prop
  have hrec (n : ℕ) :
      iteratedDeriv (n + 1) φ 0 =
        (1 - a) * iteratedDeriv n φ 0 +
          z * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * iteratedDeriv j φ 0 := by
    rw [iteratedDeriv_succ', hderiv,
      iteratedDeriv_fun_add (contDiff_const.mul (hφ_smooth n)).contDiffAt
        (contDiff_const.mul (Complex.contDiff_exp.mul (hφ_smooth n))).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_cexp_mul_zero hφ_smooth n]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      rw [hrec d, factorial_mul_coeff_egfF_succ a z d, ih d (Nat.lt_succ_self d)]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_range.mp hj)]

/-- Real analytic bridge for `egfG`: for $z \ne 0$, the $d$-th derivative at $0$ of
$x \mapsto \exp(z^{-1} - a x - z^{-1} e^{-x})$ equals $d! [X^d] g_{a, z}(X)$. -/
theorem iteratedDeriv_real_egfG_eq (a z : ℝ) (hz : z ≠ 0) (d : ℕ) :
    iteratedDeriv d (fun x : ℝ ↦ Real.exp (z⁻¹ - a * x - z⁻¹ * Real.exp (-x))) 0 =
      (d.factorial : ℝ) * PowerSeries.coeff d (egfG a z) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (z⁻¹ - a * x - z⁻¹ * Real.exp (-x))
  have hderiv : ∀ x : ℝ, deriv ψ x = ψ x * (-a + z⁻¹ * Real.exp (-x)) := by
    intro x
    have hneg : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have hu : HasDerivAt (fun t : ℝ ↦ z⁻¹ - a * t - z⁻¹ * Real.exp (-t))
        (0 - a * 1 - z⁻¹ * (Real.exp (-x) * (-1))) x :=
      ((hasDerivAt_const x z⁻¹).sub ((hasDerivAt_id x).const_mul a)).sub (hneg.const_mul z⁻¹)
    have hψ : HasDerivAt ψ (ψ x * (-a + z⁻¹ * Real.exp (-x))) x := by
      convert hu.exp using 1
      ring
    exact hψ.deriv
  have hode : ψ = fun x ↦ z * (Real.exp x * (a * ψ x + deriv ψ x)) := by
    ext x
    rw [hderiv x]
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      ψ x = (z * z⁻¹) * (Real.exp x * Real.exp (-x)) * ψ x := by
        rw [mul_inv_cancel₀ hz, hexp, one_mul, one_mul]
      _ = z * (Real.exp x * (a * ψ x + ψ x * (-a + z⁻¹ * Real.exp (-x)))) := by ring
  have hψ_smooth : ∀ n : ℕ, ContDiff ℝ n ψ := fun n ↦ by fun_prop
  have hderiv_eq : deriv ψ = fun x ↦ ψ x * (-a + z⁻¹ * Real.exp (-x)) := funext hderiv
  have hg_smooth : ∀ n : ℕ, ContDiff ℝ n (fun x ↦ a * ψ x + deriv ψ x) := by
    intro n
    rw [hderiv_eq]
    fun_prop
  have hrec (n : ℕ) :
      z * iteratedDeriv (n + 1) ψ 0 = iteratedDeriv n ψ 0 -
        z * ∑ j ∈ Finset.range (n + 1),
          (a * (n.choose j : ℝ) + (if j = 0 then 0 else (n.choose (j - 1) : ℝ))) *
            iteratedDeriv j ψ 0 := by
    have h1 : iteratedDeriv n ψ 0 =
        z * iteratedDeriv n (fun x ↦ Real.exp x * (a * ψ x + deriv ψ x)) 0 := by
      conv_lhs => rw [hode]
      rw [iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_rexp_mul_zero hg_smooth n] at h1
    have hterm : ∀ j ∈ Finset.range (n + 1),
        iteratedDeriv j (fun x ↦ a * ψ x + deriv ψ x) 0 =
          a * iteratedDeriv j ψ 0 + iteratedDeriv (j + 1) ψ 0 := by
      intro j _
      have hds : ContDiffAt ℝ j (deriv ψ) 0 := by
        rw [hderiv_eq]
        fun_prop
      rw [iteratedDeriv_fun_add (contDiff_const.mul (hψ_smooth j)).contDiffAt hds,
        iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj],
      sum_choose_mul_add_succ a (fun m ↦ iteratedDeriv m ψ 0) n] at h1
    linear_combination -h1
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      apply mul_left_cancel₀ hz
      rw [hrec d, factorial_mul_coeff_egfG_rec hz d, ih d (Nat.lt_succ_self d)]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_range.mp hj)]

/-- Complex analytic bridge for `egfG`: for $z \ne 0$, the $d$-th complex derivative at $0$ of
$x \mapsto \exp(z^{-1} - a x - z^{-1} e^{-x})$ equals $d! [X^d] g_{a, z}(X)$. -/
theorem iteratedDeriv_complex_egfG_eq (a z : ℂ) (hz : z ≠ 0) (d : ℕ) :
    iteratedDeriv d (fun x : ℂ ↦ Complex.exp (z⁻¹ - a * x - z⁻¹ * Complex.exp (-x))) 0 =
      (d.factorial : ℂ) * PowerSeries.coeff d (egfG a z) := by
  let ψ : ℂ → ℂ := fun x ↦ Complex.exp (z⁻¹ - a * x - z⁻¹ * Complex.exp (-x))
  have hderiv : ∀ x : ℂ, deriv ψ x = ψ x * (-a + z⁻¹ * Complex.exp (-x)) := by
    intro x
    have hneg : HasDerivAt (fun t : ℂ ↦ Complex.exp (-t)) (Complex.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).cexp
    have hu : HasDerivAt (fun t : ℂ ↦ z⁻¹ - a * t - z⁻¹ * Complex.exp (-t))
        (0 - a * 1 - z⁻¹ * (Complex.exp (-x) * (-1))) x :=
      ((hasDerivAt_const x z⁻¹).sub ((hasDerivAt_id x).const_mul a)).sub (hneg.const_mul z⁻¹)
    have hψ : HasDerivAt ψ (ψ x * (-a + z⁻¹ * Complex.exp (-x))) x := by
      convert hu.cexp using 1
      ring
    exact hψ.deriv
  have hode : ψ = fun x ↦ z * (Complex.exp x * (a * ψ x + deriv ψ x)) := by
    ext x
    rw [hderiv x]
    have hexp : Complex.exp x * Complex.exp (-x) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      ψ x = (z * z⁻¹) * (Complex.exp x * Complex.exp (-x)) * ψ x := by
        rw [mul_inv_cancel₀ hz, hexp, one_mul, one_mul]
      _ = z * (Complex.exp x * (a * ψ x + ψ x * (-a + z⁻¹ * Complex.exp (-x)))) := by ring
  have hψ_smooth : ∀ n : ℕ, ContDiff ℂ n ψ := fun n ↦ by fun_prop
  have hderiv_eq : deriv ψ = fun x ↦ ψ x * (-a + z⁻¹ * Complex.exp (-x)) := funext hderiv
  have hg_smooth : ∀ n : ℕ, ContDiff ℂ n (fun x ↦ a * ψ x + deriv ψ x) := by
    intro n
    rw [hderiv_eq]
    fun_prop
  have hrec (n : ℕ) :
      z * iteratedDeriv (n + 1) ψ 0 = iteratedDeriv n ψ 0 -
        z * ∑ j ∈ Finset.range (n + 1),
          (a * (n.choose j : ℂ) + (if j = 0 then 0 else (n.choose (j - 1) : ℂ))) *
            iteratedDeriv j ψ 0 := by
    have h1 : iteratedDeriv n ψ 0 =
        z * iteratedDeriv n (fun x ↦ Complex.exp x * (a * ψ x + deriv ψ x)) 0 := by
      conv_lhs => rw [hode]
      rw [iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_cexp_mul_zero hg_smooth n] at h1
    have hterm : ∀ j ∈ Finset.range (n + 1),
        iteratedDeriv j (fun x ↦ a * ψ x + deriv ψ x) 0 =
          a * iteratedDeriv j ψ 0 + iteratedDeriv (j + 1) ψ 0 := by
      intro j _
      have hds : ContDiffAt ℂ j (deriv ψ) 0 := by
        rw [hderiv_eq]
        fun_prop
      rw [iteratedDeriv_fun_add (contDiff_const.mul (hψ_smooth j)).contDiffAt hds,
        iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj],
      sum_choose_mul_add_succ a (fun m ↦ iteratedDeriv m ψ 0) n] at h1
    linear_combination -h1
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      simp
    | succ d =>
      apply mul_left_cancel₀ hz
      rw [hrec d, factorial_mul_coeff_egfG_rec hz d, ih d (Nat.lt_succ_self d)]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ih j (Finset.mem_range.mp hj)]

private lemma real_exp_int_mul (u : ℝ) (z : ℤ) : Real.exp ((z : ℝ) * u) = (Real.exp u) ^ z := by
  cases z with
  | ofNat n => simp [Real.exp_nat_mul]
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Real.exp_neg, zpow_negSucc]
    congr 1
    exact_mod_cast Real.exp_nat_mul u (n + 1)

/-- Real pointwise analytic factorization for equation `\eqref{feqn}`:
$f_{a, z}(x) = e^{(1 - a) x} B(x)^z$ for $z \in \mathbb{Z}$. -/
theorem real_egfF_zpow_eq (a : ℝ) (z : ℤ) (x : ℝ) :
    Real.exp (-(z : ℝ) - (a - 1) * x + (z : ℝ) * Real.exp x) =
      Real.exp ((1 - a) * x) * (Real.exp (Real.exp x - 1)) ^ z := by
  rw [← real_exp_int_mul, ← Real.exp_add]
  congr 1
  ring

/-- Complex pointwise analytic factorization for equation `\eqref{feqn}`:
$f_{a, z}(x) = e^{(1 - a) x} B(x)^z$ for $z \in \mathbb{Z}$. -/
theorem complex_egfF_zpow_eq (a : ℂ) (z : ℤ) (x : ℂ) :
    Complex.exp (-(z : ℂ) - (a - 1) * x + (z : ℂ) * Complex.exp x) =
      Complex.exp ((1 - a) * x) * (Complex.exp (Complex.exp x - 1)) ^ z := by
  rw [← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  ring

/-- Real pointwise analytic factorization for equation `\eqref{geqn}`:
$g_{a, 1/z}(x) = e^{-a x} B(-x)^{-z}$ for nonzero $z \in \mathbb{Z}$. -/
theorem real_egfG_inv_zpow_eq (a : ℝ) {z : ℤ} (hz : z ≠ 0) (x : ℝ) :
    Real.exp (((z : ℝ)⁻¹)⁻¹ - a * x - ((z : ℝ)⁻¹)⁻¹ * Real.exp (-x)) =
      Real.exp (-a * x) * (Real.exp (Real.exp (-x) - 1)) ^ (-z) := by
  have hinv : ((z : ℝ)⁻¹)⁻¹ = (z : ℝ) :=
    inv_eq_of_mul_eq_one_right (inv_mul_cancel₀ (Int.cast_ne_zero.mpr hz))
  rw [hinv, ← real_exp_int_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Complex pointwise analytic factorization for equation `\eqref{geqn}`:
$g_{a, 1/z}(x) = e^{-a x} B(-x)^{-z}$ for nonzero $z \in \mathbb{Z}$. -/
theorem complex_egfG_inv_zpow_eq (a : ℂ) {z : ℤ} (hz : z ≠ 0) (x : ℂ) :
    Complex.exp (((z : ℂ)⁻¹)⁻¹ - a * x - ((z : ℂ)⁻¹)⁻¹ * Complex.exp (-x)) =
      Complex.exp (-a * x) * (Complex.exp (Complex.exp (-x) - 1)) ^ (-z) := by
  have hinv : ((z : ℂ)⁻¹)⁻¹ = (z : ℂ) :=
    inv_eq_of_mul_eq_one_right (inv_mul_cancel₀ (Int.cast_ne_zero.mpr hz))
  rw [hinv, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end AnalyticBridges

end Papers.arxiv_2210_13520
