module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Laguerre and Type II Multiple Laguerre Polynomials of the First Kind

Formalizes the Laguerre and type II multiple Laguerre infrastructure needed for multiple
orthogonal polynomials associated with the exponential integral (`arXiv:2211.04858`):

1. **Generalized Laguerre polynomials**: Rodrigues formula, `${}_1F_1$` terminating hypergeometric
   representation, three-term recurrence relation, and half-line Mellin transform.
2. **Type II multiple Laguerre polynomials of the first kind** (`L_{n₁,n₂}^{(II | α, β)}`):
   algebraic Rodrigues ladder construction, monicity and exact degree `n₁ + n₂`, reduction to
   generalized Laguerre polynomials when `n₂ = 0` or `n₁ = 0`, nested Rodrigues formula,
   half-line Mellin transform, dual Gamma-weight orthogonality, canonical `MultipleOrthogonal`
   bridges (`Polynomial.IsMonicTypeIIOn` and `Polynomial.IsTypeIIMultipleOrthogonalOn`), and a
   counterexample to the literal `x^s` exponent typo in the statement of Lemma `LaguerreII_transf`.

## Main declarations

* `laguerreStepOp`, `laguerreRodriguesOp`,
  `genLaguerre_rodrigues`, `genLaguerre_eq_1F1`,
  `laguerre_three_term_recurrence`,
  `integrableOn_genLaguerre_mul_exp_neg_rpow`,
  `mellin_genLaguerre_mul_exp_neg`.
* `multiLaguerreII`, `multiLaguerreII_monic`,
  `natDegree_multiLaguerreII`, `multiLaguerreII_zero_right`,
  `multiLaguerreII_zero_left`, `multiLaguerreII_rodrigues`,
  `integrableOn_multiLaguerreII_mul_exp_neg_rpow`,
  `mellin_multiLaguerreII_mul_exp_neg`,
  `multiLaguerreII_orth_first`,
  `multiLaguerreII_orth_second`,
  `isTypeIIMultipleOrthogonalOn_multiLaguerreII`,
  `isMonicTypeIIOn_multiLaguerreII`,
  `laguerreII_transf_literal_counterexample`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 2.1, Lemma `\label{Laguerre_transf}` & `\eqref{Laguerre_Rodr}` (lines 193–207):
    `genLaguerre_rodrigues`, `integrableOn_genLaguerre_mul_exp_neg_rpow`,
    `mellin_genLaguerre_mul_exp_neg`.
  - Section 2.3, `\eqref{Laguerre_RR}` (line 338): `laguerre_three_term_recurrence`.
  - Section 3.2 (line 512): `genLaguerre_eq_1F1`.
  - Section 3.4 (lines 608–611) & Section 4.1, `\eqref{LaguerreII_Rodr}` (lines 842–844):
    `multiLaguerreII`, `multiLaguerreII_monic`, `natDegree_multiLaguerreII`,
    `multiLaguerreII_zero_right`, `multiLaguerreII_rodrigues`, `multiLaguerreII_orth_first`,
    `multiLaguerreII_orth_second`, `isTypeIIMultipleOrthogonalOn_multiLaguerreII`,
    `isMonicTypeIIOn_multiLaguerreII`.
  - Section 4.1.1, Lemma `\label{LaguerreII_transf}` (lines 866–877):
    `mellin_multiLaguerreII_mul_exp_neg`, `laguerreII_transf_literal_counterexample`.

## Formalization notes

* In Section 4.1.1, Lemma `\label{LaguerreII_transf}` (line 868), the displayed integrand carries
  `$x^s$` instead of the Mellin-transform factor `$x^{s-1}$` used in its proof (line 873) and
  subsequent citation (line 890). `laguerreII_transf_literal_counterexample` refutes the literal
  `$x^s$` identity under all standing assumptions, and `mellin_multiLaguerreII_mul_exp_neg` proves
  the corrected `$x^{s-1}$` formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### Private Algebraic and Analytic Helpers -/

section Helpers

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_add (r : ℝ) (a b : ℕ) :
    (ascPochhammer ℝ (a + b)).eval r =
      (ascPochhammer ℝ a).eval r * (ascPochhammer ℝ b).eval (r + a) := by
  have h := congrArg (Polynomial.eval r) (ascPochhammer_mul ℝ a b)
  rw [eval_mul, show (X + (a : ℝ[X])) = (X + (a : ℕ[X])).map (algebraMap ℕ ℝ) by simp,
    ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast] at h
  exact h.symm

private lemma choose_succ_mul_eq (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose r (k + 1) = (r - k) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (show k ≤ k + 1 from Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma ascPochhammer_eval_neg_eq_choose (r : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (-r) = (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hstep := choose_succ_mul_eq r k
    push_cast
    linear_combination (-1 : ℝ) ^ k * (k ! : ℝ) * hstep

private lemma ascPochhammer_eval_neg_natCast_of_le {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_choose (n : ℝ) k, Ring.choose_natCast]
  have hbin : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hnk : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [eq_div_iff hnk]
  linear_combination (-1 : ℝ) ^ k * hbin

private lemma ascPochhammer_eval_ne_zero_of_forall {r : ℝ} (hr : ∀ k : ℕ, r + (k : ℝ) ≠ 0)
    (n : ℕ) : (ascPochhammer ℝ n).eval r ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  exact hr k (by linarith)

private lemma integrableOn_poly_mul_exp_neg_rpow (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
  (Polynomial.integrableOn_poly_mul_laguerreWeight (α := s - 1) (by linarith) P).congr_fun
    (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi

private lemma integrableOn_pow_mul_exp_neg_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) := by
  simpa using integrableOn_poly_mul_exp_neg_rpow (X ^ k) hs

private lemma integral_pow_mul_exp_neg_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) * x ^ (s - 1) = Real.Gamma (s + k) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := s + k) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos
  rw [div_one, Real.one_rpow, one_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have he : s + (k : ℝ) - 1 = (s - 1) + (k : ℝ) := by ring
  rw [one_mul, he, Real.rpow_add hx, Real.rpow_natCast]
  ring

end Helpers

/-! ### Section 1: Laguerre Rodrigues Operators and Generalized Laguerre Formulas -/

section LaguerreFormulas

/-- First-order polynomial differential operator `P ↦ c P + X P' - X P` representing the
conjugated derivative `e^x x^{-(c - 1)} d/dx (x^c e^{-x} P(x))`. -/
def laguerreStepOp (c : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C c * P + X * P.derivative - X * P

/-- Definitional expansion of `laguerreStepOp`. -/
theorem laguerreStepOp_def (c : ℝ) (P : ℝ[X]) :
    laguerreStepOp c P = C c * P + X * P.derivative - X * P := by
  unfold laguerreStepOp; rfl

private lemma laguerreStepOp_add (c : ℝ) (P Q : ℝ[X]) :
    laguerreStepOp c (P + Q) = laguerreStepOp c P + laguerreStepOp c Q := by
  simp only [laguerreStepOp_def, derivative_add]; ring

private lemma laguerreStepOp_C_mul (c a : ℝ) (P : ℝ[X]) :
    laguerreStepOp c (C a * P) = C a * laguerreStepOp c P := by
  simp only [laguerreStepOp_def, derivative_mul, derivative_C, zero_mul, zero_add]; ring

private lemma laguerreStepOp_X_pow (c : ℝ) (k : ℕ) :
    laguerreStepOp c (X ^ k) = C (c + k) * X ^ k - X ^ (k + 1) := by
  rw [laguerreStepOp_def, derivative_X_pow]
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, map_add, mul_left_comm X, ← pow_succ']
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← pow_succ']
    ring

private lemma degree_laguerreStepOp_of_ne_zero (c : ℝ) {P : ℝ[X]} (hP : P ≠ 0) :
    (laguerreStepOp c P).degree = P.degree + 1 ∧
      (laguerreStepOp c P).leadingCoeff = -P.leadingCoeff := by
  have h1 : (C c * P + X * P.derivative).degree ≤ P.degree := by
    refine (degree_add_le _ _).trans (max_le ?_ ?_)
    · exact (degree_mul_le _ _).trans
        ((add_le_add_left (degree_C_le (a := c)) P.degree).trans_eq (zero_add P.degree))
    · refine (degree_mul_le _ _).trans ?_
      rw [degree_X]
      rcases eq_or_ne P.derivative 0 with hd | hd
      · simp [hd]
      · have hpos : 1 ≤ P.natDegree := by
          by_contra hlt
          exact hd (by rw [eq_C_of_natDegree_eq_zero (p := P) (by omega), derivative_C])
        rw [degree_eq_natDegree hd, degree_eq_natDegree hP]
        have hle := natDegree_derivative_le P
        have hsum : 1 + P.derivative.natDegree ≤ P.natDegree := by omega
        exact_mod_cast hsum
  have h2 : (-X * P).degree = P.degree + 1 := by
    rw [neg_mul, degree_neg, degree_mul, degree_X, add_comm]
  have hlt : (C c * P + X * P.derivative).degree < (-X * P).degree := by
    refine lt_of_le_of_lt h1 ?_
    rw [h2, degree_eq_natDegree hP]
    exact_mod_cast Nat.lt_succ_self P.natDegree
  have hrew : laguerreStepOp c P = (C c * P + X * P.derivative) + (-X * P) := by
    rw [laguerreStepOp_def]; ring
  rw [hrew]
  refine ⟨by rw [degree_add_eq_right_of_degree_lt hlt, h2], ?_⟩
  rw [leadingCoeff_add_of_degree_lt hlt, neg_mul, leadingCoeff_neg, leadingCoeff_mul,
    leadingCoeff_X, one_mul]

/-- Iterated Laguerre Rodrigues operator on polynomials: `laguerreRodriguesOp γ k P` represents
`e^x x^{-γ} d^k/dx^k (x^{k + γ} e^{-x} P(x))`. -/
def laguerreRodriguesOp (γ : ℝ) : ℕ → ℝ[X] → ℝ[X]
  | 0, P => P
  | k + 1, P => laguerreStepOp (γ + 1) (laguerreRodriguesOp (γ + 1) k P)

/-- Zero-step evaluation `laguerreRodriguesOp γ 0 P = P`. -/
@[simp, grind =]
theorem laguerreRodriguesOp_zero (γ : ℝ) (P : ℝ[X]) : laguerreRodriguesOp γ 0 P = P := by
  rw [laguerreRodriguesOp]

/-- Step recursion for `laguerreRodriguesOp` at `k + 1`. -/
@[simp, grind =]
theorem laguerreRodriguesOp_succ (γ : ℝ) (k : ℕ) (P : ℝ[X]) :
    laguerreRodriguesOp γ (k + 1) P =
      laguerreStepOp (γ + 1) (laguerreRodriguesOp (γ + 1) k P) := by
  rw [laguerreRodriguesOp]

private lemma degree_laguerreRodriguesOp_of_ne_zero (γ : ℝ) (k : ℕ) {P : ℝ[X]} (hP : P ≠ 0) :
    laguerreRodriguesOp γ k P ≠ 0 ∧
      (laguerreRodriguesOp γ k P).natDegree = P.natDegree + k ∧
      (laguerreRodriguesOp γ k P).leadingCoeff = (-1 : ℝ) ^ k * P.leadingCoeff := by
  induction k generalizing γ with
  | zero => simp [hP]
  | succ k ih =>
    obtain ⟨hne, hdeg, hlc⟩ := ih (γ + 1)
    obtain ⟨hd, hl⟩ := degree_laguerreStepOp_of_ne_zero (γ + 1) hne
    have hne' : laguerreRodriguesOp γ (k + 1) P ≠ 0 := by
      intro hz
      rw [laguerreRodriguesOp_succ] at hz
      rw [hz, degree_zero, degree_eq_natDegree hne] at hd
      exact WithBot.bot_ne_coe hd
    have hnat : (laguerreRodriguesOp γ (k + 1) P).natDegree = P.natDegree + (k + 1) := by
      rw [laguerreRodriguesOp_succ] at hne' ⊢
      have hd' : ((laguerreStepOp (γ + 1) (laguerreRodriguesOp (γ + 1) k P)).natDegree :
          WithBot ℕ) = ((P.natDegree + k + 1 : ℕ) : WithBot ℕ) := by
        rw [← degree_eq_natDegree hne', hd, degree_eq_natDegree hne, hdeg]; norm_cast
      exact_mod_cast hd'
    refine ⟨hne', hnat, ?_⟩
    rw [laguerreRodriguesOp_succ, hl, hlc, pow_succ]; ring

/-- Applying `laguerreRodriguesOp α n` to the constant polynomial `1` recovers
`n! * L_n^{(α)}`. -/
theorem laguerreRodriguesOp_one (α : ℝ) (n : ℕ) :
    laguerreRodriguesOp α n 1 = C (n ! : ℝ) * genLaguerre ℝ α n := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [laguerreRodriguesOp_succ, ih (α + 1), laguerreStepOp_C_mul]
    have hstep : laguerreStepOp (α + 1) (genLaguerre ℝ (α + 1) n) =
        C ((n : ℝ) + 1) * genLaguerre ℝ α (n + 1) := by
      rw [laguerreStepOp_def, ← X_mul_derivative_genLaguerre_add_mul ℝ α n]
      simp only [map_add, map_one]; ring
    rw [hstep, Nat.factorial_succ, Nat.cast_mul, map_mul]; push_cast; ring

private lemma hasDerivAt_rpow_mul_exp_neg_mul_eval (c : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ c * Real.exp (-t) * P.eval t)
      (x ^ (c - 1) * Real.exp (-x) * (laguerreStepOp c P).eval x) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (p := c) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  refine ((hd_pow.mul hd_exp).mul (P.hasDerivAt x)).congr_deriv ?_
  have hpow : x ^ c = x * x ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  simp only [laguerreStepOp_def, Pi.mul_apply, eval_sub, eval_add, eval_mul, eval_C, eval_X, hpow]
  ring

/-- Iterated differentiation formula on `(0, ∞)` connecting `iteratedDeriv` to
`laguerreRodriguesOp`:
`d^k/dx^k [x^{k + γ} e^{-x} P(x)] = x^γ e^{-x} (laguerreRodriguesOp γ k P)(x)`. -/
theorem iteratedDeriv_rpow_mul_exp_neg_mul_eval (γ : ℝ) (k : ℕ) (P : ℝ[X]) {x : ℝ}
    (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ ((k : ℝ) + γ) * Real.exp (-t) * P.eval t) x =
      x ^ γ * Real.exp (-x) * (laguerreRodriguesOp γ k P).eval x := by
  induction k generalizing γ x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k
          (fun t : ℝ ↦ t ^ (((k + 1 : ℕ) : ℝ) + γ) * Real.exp (-t) * P.eval t) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t ^ (γ + 1) * Real.exp (-t) * (laguerreRodriguesOp (γ + 1) k P).eval t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      have hexp : (((k + 1 : ℕ) : ℝ) + γ) = (k : ℝ) + (γ + 1) := by push_cast; ring
      simpa only [hexp] using ih (γ + 1) ht
    rw [hev.deriv_eq, laguerreRodriguesOp_succ]
    have hd := hasDerivAt_rpow_mul_exp_neg_mul_eval (γ + 1) (laguerreRodriguesOp (γ + 1) k P) hx
    rw [add_sub_cancel_right] at hd
    exact hd.deriv

/-- **Rodrigues formula for generalized Laguerre polynomials**: for `0 < x`,
`L_n^{(α)}(x) = x^{-α} e^x / n! * d^n/dx^n [x^{n + α} e^{-x}]`. -/
theorem genLaguerre_rodrigues (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (genLaguerre ℝ α n).eval x =
      x ^ (-α) * Real.exp x / (n ! : ℝ) *
        iteratedDeriv n (fun t ↦ t ^ ((n : ℝ) + α) * Real.exp (-t)) x := by
  have h := iteratedDeriv_rpow_mul_exp_neg_mul_eval α n 1 hx
  simp only [eval_one, mul_one, laguerreRodriguesOp_one, eval_mul, eval_C] at h
  rw [h]
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrpow : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  calc (genLaguerre ℝ α n).eval x
      = (x ^ (-α) * x ^ α) * (Real.exp x * Real.exp (-x)) *
          ((n ! : ℝ) / (n ! : ℝ)) * (genLaguerre ℝ α n).eval x := by
        rw [hrpow, hexp, div_self hnf]; ring
    _ = x ^ (-α) * Real.exp x / (n ! : ℝ) *
          (x ^ α * Real.exp (-x) * ((n ! : ℝ) * (genLaguerre ℝ α n).eval x)) := by ring

/-- Terminating `${}_1F_1$` hypergeometric representation of generalized Laguerre polynomials:
`L_n^{(α)}(x) = ((α + 1)_n / n!) * {}_1F_1(-n; α + 1; x)` whenever `α + 1 + k ≠ 0` for all `k`. -/
theorem genLaguerre_eq_1F1 (α : ℝ) (n : ℕ) (hα : ∀ k : ℕ, α + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (genLaguerre ℝ α n).eval x =
      (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) *
        Hypergeometric.terminatingGeneralized n ![-(n : ℝ)] ![α + 1] x := by
  rw [genLaguerre_def, eval_finsetSum, Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_one, Matrix.cons_val_zero]
  have hpoch_k : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall hα k
  have hpoch_split : (ascPochhammer ℝ n).eval (α + 1) =
      (ascPochhammer ℝ k).eval (α + 1) *
        (((n - k)! : ℝ) * Ring.choose (α + n) (n - k)) := by
    have h1 := ascPochhammer_eval_add (α + 1) k (n - k)
    rw [Nat.add_sub_of_le hkn] at h1
    rw [h1, ← factorial_mul_choose_eq_ascPochhammer (α + 1 + k) (n - k),
      show α + 1 + (k : ℝ) + ((n - k : ℕ) : ℝ) - 1 = α + (n : ℝ) by rw [Nat.cast_sub hkn]; ring]
  have hneg := ascPochhammer_eval_neg_natCast_of_le hkn
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [hpoch_split, hneg]
  field_simp [hpoch_k, hnf, hkf, hnkf]

/-- **Three-term recurrence relation** for generalized Laguerre polynomials for `1 ≤ n`:
`-x L_n^{(α)}(x) = (n + 1) L_{n+1}^{(α)}(x) - (2n + α + 1) L_n^{(α)}(x) + (n + α) L_{n-1}^{(α)}(x)`.
-/
theorem laguerre_three_term_recurrence (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    -x * (genLaguerre ℝ α n).eval x =
      ((n : ℝ) + 1) * (genLaguerre ℝ α (n + 1)).eval x -
        (2 * (n : ℝ) + α + 1) * (genLaguerre ℝ α n).eval x +
        ((n : ℝ) + α) * (genLaguerre ℝ α (n - 1)).eval x := by
  have h := congrArg (eval x) (genLaguerre_mul_succ_of_one_le ℝ α hn)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at h
  linear_combination h.symm

/-- Integrability of `L_n^{(α)}(x) e^{-x} x^{s-1}` on `(0, ∞)` for `0 < s`. -/
theorem integrableOn_genLaguerre_mul_exp_neg_rpow (α : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun x : ℝ ↦ (genLaguerre ℝ α n).eval x * Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
  integrableOn_poly_mul_exp_neg_rpow (genLaguerre ℝ α n) hs

private lemma mellin_laguerreStepOp (c : ℝ) (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), (laguerreStepOp c P).eval x * Real.exp (-x) * x ^ (s - 1) =
      (c - s) * ∫ x in Set.Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ (s - 1) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hp := integrableOn_poly_mul_exp_neg_rpow (laguerreStepOp c p) hs
    have hq := integrableOn_poly_mul_exp_neg_rpow (laguerreStepOp c q) hs
    have hp0 := integrableOn_poly_mul_exp_neg_rpow p hs
    have hq0 := integrableOn_poly_mul_exp_neg_rpow q hs
    have hL : ∫ x in Set.Ioi (0 : ℝ),
        (laguerreStepOp c (p + q)).eval x * Real.exp (-x) * x ^ (s - 1) =
        (∫ x in Set.Ioi (0 : ℝ), (laguerreStepOp c p).eval x * Real.exp (-x) * x ^ (s - 1)) +
        ∫ x in Set.Ioi (0 : ℝ), (laguerreStepOp c q).eval x * Real.exp (-x) * x ^ (s - 1) := by
      rw [← integral_add hp hq]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [laguerreStepOp_add, eval_add]; ring
    have hR : ∫ x in Set.Ioi (0 : ℝ), (p + q).eval x * Real.exp (-x) * x ^ (s - 1) =
        (∫ x in Set.Ioi (0 : ℝ), p.eval x * Real.exp (-x) * x ^ (s - 1)) +
        ∫ x in Set.Ioi (0 : ℝ), q.eval x * Real.exp (-x) * x ^ (s - 1) := by
      rw [← integral_add hp0 hq0]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [eval_add]; ring
    rw [hL, hR, ihp, ihq]; ring
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, laguerreStepOp_C_mul, laguerreStepOp_X_pow]
    have h1 := (integrableOn_pow_mul_exp_neg_rpow k hs).const_mul (a * (c + k))
    have h2 := (integrableOn_pow_mul_exp_neg_rpow (k + 1) hs).const_mul a
    have hL : ∫ x in Set.Ioi (0 : ℝ),
        (C a * (C (c + k) * X ^ k - X ^ (k + 1))).eval x * Real.exp (-x) * x ^ (s - 1) =
        (a * (c + k)) * Real.Gamma (s + k) - a * Real.Gamma (s + (k + 1 : ℕ)) := by
      rw [← integral_pow_mul_exp_neg_rpow k hs, ← integral_pow_mul_exp_neg_rpow (k + 1) hs,
        ← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [eval_mul, eval_sub, eval_C, eval_pow, eval_X]; ring
    have hR : ∫ x in Set.Ioi (0 : ℝ),
        (C a * X ^ k).eval x * Real.exp (-x) * x ^ (s - 1) = a * Real.Gamma (s + k) := by
      rw [← integral_pow_mul_exp_neg_rpow k hs, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
    have hΓ : Real.Gamma (s + (k + 1 : ℕ)) = (s + k) * Real.Gamma (s + k) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    rw [hL, hR, hΓ]; ring

private lemma mellin_laguerreRodriguesOp (γ : ℝ) (k : ℕ) (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), (laguerreRodriguesOp γ k P).eval x * Real.exp (-x) * x ^ (s - 1) =
      (ascPochhammer ℝ k).eval (γ + 1 - s) *
        ∫ x in Set.Ioi (0 : ℝ), P.eval x * Real.exp (-x) * x ^ (s - 1) := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih =>
    rw [laguerreRodriguesOp_succ, mellin_laguerreStepOp (γ + 1) _ hs, ih (γ + 1)]
    have hpoch : (ascPochhammer ℝ (k + 1)).eval (γ + 1 - s) =
        (γ + 1 - s) * (ascPochhammer ℝ k).eval (γ + 1 + 1 - s) := by
      rw [ascPochhammer_succ_left, eval_mul, eval_X,
        show (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) by simp,
        ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_one]
      congr 2; ring
    rw [hpoch, mul_assoc]

/-- **Mellin transform of `L_n^{(α)}(x) e^{-x}`**: for `0 < s`,
`∫_0^∞ L_n^{(α)}(x) e^{-x} x^{s-1} dx = Γ(s) * (α + 1 - s)_n / n!`. -/
theorem mellin_genLaguerre_mul_exp_neg (α : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ α n).eval x * Real.exp (-x) * x ^ (s - 1) =
      Real.Gamma s * (ascPochhammer ℝ n).eval (α + 1 - s) / (n ! : ℝ) := by
  have h := mellin_laguerreRodriguesOp α n 1 hs
  rw [laguerreRodriguesOp_one] at h
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 : ℝ[X]).eval x * Real.exp (-x) * x ^ (s - 1) =
      Real.Gamma s := by
    simpa using integral_pow_mul_exp_neg_rpow 0 hs
  have hL : ∫ x in Set.Ioi (0 : ℝ),
      (C (n ! : ℝ) * genLaguerre ℝ α n).eval x * Real.exp (-x) * x ^ (s - 1) =
      (n ! : ℝ) * ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ α n).eval x * Real.exp (-x) * x ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [eval_mul, eval_C]; ring
  rw [hL, h1] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  linear_combination h

end LaguerreFormulas

/-! ### Section 2: Type II Multiple Laguerre Polynomials of the First Kind -/

section TypeIIMultipleLaguerre

/-- Monic type II multiple Laguerre polynomial of the first kind `L_{n₁, n₂}^{(II | α, β)}`,
defined via the nested algebraic Laguerre Rodrigues operators. -/
def multiLaguerreII (α β : ℝ) (n₁ n₂ : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ (n₁ + n₂)) * laguerreRodriguesOp α n₁ (laguerreRodriguesOp β n₂ 1)

/-- Definitional expansion of `multiLaguerreII`. -/
theorem multiLaguerreII_def (α β : ℝ) (n₁ n₂ : ℕ) :
    multiLaguerreII α β n₁ n₂ =
      C ((-1 : ℝ) ^ (n₁ + n₂)) * laguerreRodriguesOp α n₁ (laguerreRodriguesOp β n₂ 1) := by
  rw [multiLaguerreII]

/-- The type II multiple Laguerre polynomial `L_{n₁, n₂}^{(II | α, β)}` has exact degree
`n₁ + n₂`. -/
theorem natDegree_multiLaguerreII (α β : ℝ) (n₁ n₂ : ℕ) :
    (multiLaguerreII α β n₁ n₂).natDegree = n₁ + n₂ := by
  obtain ⟨hne₂, hdeg₂, -⟩ :=
    degree_laguerreRodriguesOp_of_ne_zero β n₂ (one_ne_zero : (1 : ℝ[X]) ≠ 0)
  obtain ⟨-, hdeg₁, -⟩ := degree_laguerreRodriguesOp_of_ne_zero α n₁ hne₂
  rw [multiLaguerreII_def, natDegree_C_mul (pow_ne_zero _ (by norm_num)), hdeg₁, hdeg₂,
    natDegree_one, zero_add, add_comm]

/-- The type II multiple Laguerre polynomial `L_{n₁, n₂}^{(II | α, β)}` is monic. -/
theorem multiLaguerreII_monic (α β : ℝ) (n₁ n₂ : ℕ) :
    (multiLaguerreII α β n₁ n₂).Monic := by
  obtain ⟨hne₂, -, hlc₂⟩ :=
    degree_laguerreRodriguesOp_of_ne_zero β n₂ (one_ne_zero : (1 : ℝ[X]) ≠ 0)
  obtain ⟨-, -, hlc₁⟩ := degree_laguerreRodriguesOp_of_ne_zero α n₁ hne₂
  rw [Monic, multiLaguerreII_def, leadingCoeff_mul, leadingCoeff_C, hlc₁, hlc₂, leadingCoeff_one,
    mul_one, ← mul_assoc, ← pow_add, ← pow_add,
    show n₁ + n₂ + n₁ + n₂ = (n₁ + n₂) + (n₁ + n₂) by omega, pow_add]
  exact neg_one_pow_sq (n₁ + n₂)

/-- Reduction to monic generalized Laguerre polynomials when `n₂ = 0`. -/
theorem multiLaguerreII_zero_right (α β : ℝ) (n₁ : ℕ) :
    multiLaguerreII α β n₁ 0 =
      C ((-1 : ℝ) ^ n₁ * (n₁ ! : ℝ)) * genLaguerre ℝ α n₁ := by
  rw [multiLaguerreII_def, add_zero, laguerreRodriguesOp_zero, laguerreRodriguesOp_one, map_mul,
    mul_assoc]

/-- Reduction to monic generalized Laguerre polynomials when `n₁ = 0`. -/
theorem multiLaguerreII_zero_left (α β : ℝ) (n₂ : ℕ) :
    multiLaguerreII α β 0 n₂ =
      C ((-1 : ℝ) ^ n₂ * (n₂ ! : ℝ)) * genLaguerre ℝ β n₂ := by
  rw [multiLaguerreII_def, zero_add, laguerreRodriguesOp_zero, laguerreRodriguesOp_one, map_mul,
    mul_assoc]

/-- **Rodrigues formula for type II multiple Laguerre polynomials of the first kind**:
for `0 < x`,
`L_{n₁,n₂}^{(II | α,β)}(x)` equals
`(-1)^{n₁+n₂} e^x x^{-α} d^{n₁}/dx^{n₁}[x^{n₁+α-β} d^{n₂}/dx^{n₂}[x^{n₂+β} e^{-x}]]`. -/
theorem multiLaguerreII_rodrigues (α β : ℝ) (n₁ n₂ : ℕ) {x : ℝ} (hx : 0 < x) :
    (multiLaguerreII α β n₁ n₂).eval x =
      (-1 : ℝ) ^ (n₁ + n₂) * Real.exp x * x ^ (-α) *
        iteratedDeriv n₁ (fun t ↦ t ^ ((n₁ : ℝ) + α - β) *
          iteratedDeriv n₂ (fun u ↦ u ^ ((n₂ : ℝ) + β) * Real.exp (-u)) t) x := by
  let Q := laguerreRodriguesOp β n₂ 1
  have hinner : (fun t : ℝ ↦ t ^ ((n₁ : ℝ) + α - β) *
        iteratedDeriv n₂ (fun u ↦ u ^ ((n₂ : ℝ) + β) * Real.exp (-u)) t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ t ^ ((n₁ : ℝ) + α) * Real.exp (-t) * Q.eval t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have h2 := iteratedDeriv_rpow_mul_exp_neg_mul_eval β n₂ 1 ht
    simp only [eval_one, mul_one] at h2
    rw [h2, ← mul_assoc, ← mul_assoc, ← Real.rpow_add ht, sub_add_cancel]
  rw [hinner.iteratedDeriv_eq n₁, iteratedDeriv_rpow_mul_exp_neg_mul_eval α n₁ Q hx]
  simp only [multiLaguerreII_def, Q, eval_mul, eval_C]
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrpow : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  calc (-1 : ℝ) ^ (n₁ + n₂) * (laguerreRodriguesOp α n₁ (laguerreRodriguesOp β n₂ 1)).eval x
      = (-1 : ℝ) ^ (n₁ + n₂) * (Real.exp x * Real.exp (-x)) * (x ^ (-α) * x ^ α) *
          (laguerreRodriguesOp α n₁ (laguerreRodriguesOp β n₂ 1)).eval x := by
        rw [hexp, hrpow]; ring
    _ = _ := by ring

/-- Integrability of `L_{n₁, n₂}^{(II | α, β)}(x) e^{-x} x^{s-1}` on `(0, ∞)` for `0 < s`. -/
theorem integrableOn_multiLaguerreII_mul_exp_neg_rpow (α β : ℝ) (n₁ n₂ : ℕ) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn
      (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ (s - 1))
      (Set.Ioi 0) :=
  integrableOn_poly_mul_exp_neg_rpow (multiLaguerreII α β n₁ n₂) hs

/-- **Mellin transform of `L_{n₁, n₂}^{(II | α, β)}(x) e^{-x}`** (repaired exponent `x^{s-1}`):
for `0 < s`, `∫_0^∞ L_{n₁,n₂}^{(II | α,β)}(x) e^{-x} x^{s-1} dx` equals
`(-1)^{n₁+n₂} Γ(s) (α+1-s)_{n₁} (β+1-s)_{n₂}`. -/
theorem mellin_multiLaguerreII_mul_exp_neg (α β : ℝ) (n₁ n₂ : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ (s - 1) =
      (-1 : ℝ) ^ (n₁ + n₂) * Real.Gamma s *
        (ascPochhammer ℝ n₁).eval (α + 1 - s) * (ascPochhammer ℝ n₂).eval (β + 1 - s) := by
  have hstep : ∫ x in Set.Ioi (0 : ℝ),
      (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ (s - 1) =
      (-1 : ℝ) ^ (n₁ + n₂) * ∫ x in Set.Ioi (0 : ℝ),
        (laguerreRodriguesOp α n₁ (laguerreRodriguesOp β n₂ 1)).eval x *
          Real.exp (-x) * x ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [multiLaguerreII_def, eval_mul, eval_C]; ring
  rw [hstep, mellin_laguerreRodriguesOp α n₁ _ hs, mellin_laguerreRodriguesOp β n₂ 1 hs]
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 : ℝ[X]).eval x * Real.exp (-x) * x ^ (s - 1) =
      Real.Gamma s := by
    simpa using integral_pow_mul_exp_neg_rpow 0 hs
  rw [h1]; ring

/-- Orthogonality of `L_{n₁, n₂}^{(II | α, β)}` against `e^{-x} x^{k + α}` for `k < n₁` when
`-1 < α`. -/
theorem multiLaguerreII_orth_first {α : ℝ} (hα : -1 < α) (β : ℝ) (n₁ n₂ : ℕ) :
    ∀ k < n₁, ∫ x in Set.Ioi (0 : ℝ),
      (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ ((k : ℝ) + α) = 0 := by
  intro k hk
  have hs : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := mellin_multiLaguerreII_mul_exp_neg α β n₁ n₂ hs
  rw [add_sub_cancel_right] at h
  rw [h, show α + 1 - ((k : ℝ) + α + 1) = -(k : ℝ) by ring,
    ascPochhammer_eval_neg_natCast_of_lt hk, mul_zero, zero_mul]

/-- Orthogonality of `L_{n₁, n₂}^{(II | α, β)}` against `e^{-x} x^{k + β}` for `k < n₂` when
`-1 < β`. -/
theorem multiLaguerreII_orth_second (α : ℝ) {β : ℝ} (hβ : -1 < β) (n₁ n₂ : ℕ) :
    ∀ k < n₂, ∫ x in Set.Ioi (0 : ℝ),
      (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ ((k : ℝ) + β) = 0 := by
  intro k hk
  have hs : 0 < (k : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := mellin_multiLaguerreII_mul_exp_neg α β n₁ n₂ hs
  rw [add_sub_cancel_right] at h
  rw [h, show β + 1 - ((k : ℝ) + β + 1) = -(k : ℝ) by ring,
    ascPochhammer_eval_neg_natCast_of_lt hk, mul_zero]

/-- Counterexample refuting the literal `$x^s$` exponent in Lemma `LaguerreII_transf` (line 868)
under all standing parameter assumptions (`-1 < α`, `-1 < β`, `α - β ∉ ℤ`, `1 ≤ n₁`, `1 ≤ n₂`,
`0 < s`): at `α = 0, β = 1/2, n₁ = 1, n₂ = 1, s = 2`, the integral equals `6` whereas the right-hand
side equals `1/2`. -/
theorem laguerreII_transf_literal_counterexample :
    ∃ α β : ℝ, ∃ n₁ n₂ : ℕ, ∃ s : ℝ,
      -1 < α ∧ -1 < β ∧ (∀ k : ℤ, α - β ≠ k) ∧ 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 0 < s ∧
      ∫ x in Set.Ioi (0 : ℝ),
        (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ s ≠
      (-1 : ℝ) ^ (n₁ + n₂) * Real.Gamma s *
        (ascPochhammer ℝ n₁).eval (α + 1 - s) * (ascPochhammer ℝ n₂).eval (β + 1 - s) := by
  refine ⟨0, 1 / 2, 1, 1, 2, by norm_num, by norm_num, ?_, le_rfl, le_rfl, by norm_num, ?_⟩
  · intro k hk
    have h2 : (2 : ℝ) * (k : ℝ) = -1 := by linarith
    have h2z : (2 : ℤ) * k = -1 := by exact_mod_cast h2
    omega
  · have h3 := mellin_multiLaguerreII_mul_exp_neg (0 : ℝ) (1 / 2 : ℝ) 1 1 (s := 3) (by norm_num)
    rw [show (3 : ℝ) - 1 = 2 by norm_num] at h3
    rw [h3]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := Real.Gamma_two
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    simp only [ascPochhammer_one, eval_X, hG2, hG3]
    norm_num

/-- Canonical `Polynomial.IsMonicTypeIIOn` bridge for the type II multiple Laguerre polynomial
`multiLaguerreII α β n₁ n₂` on `(0, ∞)` with weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]`. -/
theorem isMonicTypeIIOn_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    Polynomial.IsMonicTypeIIOn (Set.Ioi (0 : ℝ))
      ![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]
      ![n₁, n₂] (multiLaguerreII α β n₁ n₂) where
  monic := multiLaguerreII_monic α β n₁ n₂
  natDegree := by
    simp [Polynomial.multiIndexNorm_fin_two, natDegree_multiLaguerreII]
  ortho := fun j k hk ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hk ⊢
      have hint : IntegrableOn
          (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ ((k : ℝ) + α))
          (Set.Ioi 0) := by
        have h0 := integrableOn_poly_mul_exp_neg_rpow (multiLaguerreII α β n₁ n₂)
          (s := (k : ℝ) + α + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        simpa only [add_sub_cancel_right] using h0
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ ((k : ℝ) + α))
          (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * x ^ k * (x ^ α * Real.exp (-x)))
          (Set.Ioi 0) := by
        intro x hx
        dsimp only
        rw [Real.rpow_add hx, Real.rpow_natCast]
        ring
      refine ⟨hint.congr_fun hcongr measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hcongr hx).symm]
      exact multiLaguerreII_orth_first hα β n₁ n₂ k hk
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hk ⊢
      have hint : IntegrableOn
          (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ ((k : ℝ) + β))
          (Set.Ioi 0) := by
        have h0 := integrableOn_poly_mul_exp_neg_rpow (multiLaguerreII α β n₁ n₂)
          (s := (k : ℝ) + β + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        simpa only [add_sub_cancel_right] using h0
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * Real.exp (-x) * x ^ ((k : ℝ) + β))
          (fun x : ℝ ↦ (multiLaguerreII α β n₁ n₂).eval x * x ^ k * (x ^ β * Real.exp (-x)))
          (Set.Ioi 0) := by
        intro x hx
        dsimp only
        rw [Real.rpow_add hx, Real.rpow_natCast]
        ring
      refine ⟨hint.congr_fun hcongr measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hcongr hx).symm]
      exact multiLaguerreII_orth_second α hβ n₁ n₂ k hk

/-- Canonical `Polynomial.IsTypeIIMultipleOrthogonalOn` bridge for the type II multiple Laguerre
polynomial `multiLaguerreII α β n₁ n₂` on `(0, ∞)` with weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]`. -/
theorem isTypeIIMultipleOrthogonalOn_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n₁ n₂ : ℕ) :
    Polynomial.IsTypeIIMultipleOrthogonalOn (Set.Ioi (0 : ℝ))
      ![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]
      ![n₁, n₂] (multiLaguerreII α β n₁ n₂) :=
  (isMonicTypeIIOn_multiLaguerreII hα hβ n₁ n₂).isTypeIIMultipleOrthogonalOn

end TypeIIMultipleLaguerre

end Papers.arxiv_2211_04858
