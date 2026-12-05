module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13305.FourThreeAnalytic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import PaperLib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import PaperLib.Analysis.SpecialFunctions.CentralBinom

/-!
# Harmonic Ramanujan-Like Series via Term-by-Term Differentiation

This module formalizes the harmonic-type sequences, digamma identities, Pochhammer quotient
differentiation, term-by-term differentiation of Levrie's generalized identity at `b = 1`, and the
unconditional proof under standard Lean axioms of Theorem `\label{newRamanujan}` (Equation
`\label{20211214947PM1A}`) from John M. Campbell, *"Applications of a class of transformations of
complex sequences"* (`arXiv:2212.13305`).

## Main declarations

* `Papers.arxiv_2212_13305.altHarmonic`: alternating harmonic numbers
  `H'_n = ∑_{k<n} (-1)^k / (k + 1)`, with algebraic relations to `harmonic` and
  `Harmonic.oddHarmonic`.
* `Papers.arxiv_2212_13305.digamma_eq_series`: Equation `\label{psidef}`, the series expansion
  `ψ(z) = -γ + ∑' n, (z - 1) / ((n + 1) * (n + z))`.
* `Papers.arxiv_2212_13305.digamma_nat_add_half`,
  `Papers.arxiv_2212_13305.real_digamma_nat_add_half`,
  `Papers.arxiv_2212_13305.real_digamma_nat_add_one`: half-integer and integer evaluations of
  `Complex.digamma` and `Real.digamma`.
* `Papers.arxiv_2212_13305.hasDerivAt_pochhammer_quotient_b`,
  `Papers.arxiv_2212_13305.hasDerivAt_fourThreeTerm_b_at_one`: differentiation of
  `(3/2 - b)_i / (b)_i` and of `fourThreeTerm (1/2) b (-1/2) i` at `b = 1`.
* `Papers.arxiv_2212_13305.hasDerivAt_levrie_rhs_at_one`,
  `Papers.arxiv_2212_13305.hasSum_pair_harmonic_term`: rigorous term-by-term differentiation of
  `levrie_generalization_pairSum_complex` at `b = 1`.
* `Papers.arxiv_2212_13305.sum_oddHarmonic_add_harmonic_eq`,
  `Papers.arxiv_2212_13305.theorem_newRamanujan`: intermediate `(2 O_i + H_i)` evaluation and
  Theorem `\label{newRamanujan}` / Equation `\label{20211214947PM1A}`,
  `∑_{i=0}^∞ (-1/64)^i * (2i).choose i ^ 3 * (4i + 1) * H_{2i} = -2 ln 2 / π`.

## Source correspondence

Formalizes `ComplexV8.tex` (`arXiv:2212.13305`), Equation
`\label{20211214947PM1A}`, Equation `\label{psidef}`, and Theorem `\label{newRamanujan}` with
its complete proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology Metric Set

/-! ### 1. Odd and Alternating Harmonic Numbers -/

/-- The `n`-th alternating harmonic number `H'_n = 1 - 1/2 + ⋯ + (-1)^{n+1}/n`. -/
noncomputable def altHarmonic (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1)

/-- Definitional expansion of `altHarmonic`. -/
theorem altHarmonic_def (n : ℕ) :
    altHarmonic n = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by rfl

@[simp]
theorem altHarmonic_zero : altHarmonic 0 = 0 := by
  simp [altHarmonic_def]

/-- One-step recurrence for `altHarmonic`. -/
theorem altHarmonic_succ (n : ℕ) :
    altHarmonic (n + 1) = altHarmonic n + (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
  simp only [altHarmonic_def, Finset.sum_range_succ]

/-- Relation `O_n = H_{2n} - (1/2) H_n` between `Harmonic.oddHarmonic` and harmonic numbers. -/
theorem oddHarmonic_eq_harmonic_two_mul_sub (n : ℕ) :
    Harmonic.oddHarmonic n 1 = (harmonic (2 * n) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ) := by
  have h := Harmonic.genHarmonic_two_mul n 1
  rw [Harmonic.genHarmonic_one, Harmonic.genHarmonic_one, Real.rpow_neg_one] at h
  linarith

/-- Equivalent form `2 O_n + H_n = 2 H_{2n}` used in the proof of Theorem `\label{newRamanujan}`. -/
theorem two_mul_oddHarmonic_add_harmonic (n : ℕ) :
    2 * Harmonic.oddHarmonic n 1 + (harmonic n : ℝ) = 2 * (harmonic (2 * n) : ℝ) := by
  linarith [oddHarmonic_eq_harmonic_two_mul_sub n]

/-- Relation `H'_{2n} = H_{2n} - H_n` for even-indexed alternating harmonic numbers. -/
theorem altHarmonic_two_mul_eq (n : ℕ) :
    altHarmonic (2 * n) = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      altHarmonic_succ (2 * n + 1), altHarmonic_succ (2 * n), ih,
      harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n]
    have heven : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
    have hodd : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [heven, hodd]
    push_cast
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 1 + 1) = 2 * ((n : ℝ) + 1) := by ring
    rw [h3]
    field_simp [h1, h2]
    ring

/-! ### 2. Digamma Series and Special-Value Identities -/

/-- **Equation `\label{psidef}`**: Gauss's series expansion of the complex digamma function
`ψ(z) = -γ + ∑' n, (z - 1) / ((n + 1) * (n + z))` away from non-positive integers. -/
theorem digamma_eq_series {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) +
      ∑' n : ℕ, (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
  rw [Complex.digamma_eq_gaussSeries hz]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hn1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  have hnz : (n : ℂ) + z ≠ 0 := fun h ↦ hz n (by linear_combination h)
  have hzn : z + (n : ℂ) ≠ 0 := by rwa [add_comm]
  field_simp [hn1, hnz, hzn]
  ring

/-- Complex half-integer digamma evaluation `ψ(i + 1/2) = 2 O_i - γ - 2 ln 2`. -/
theorem digamma_nat_add_half (i : ℕ) :
    Complex.digamma ((i : ℂ) + 1 / 2) =
      2 * (Harmonic.oddHarmonic i 1 : ℂ) - (Real.eulerMascheroniConstant : ℂ) -
        2 * (Real.log 2 : ℂ) := by
  have hne : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [add_comm (i : ℂ) (1 / 2 : ℂ), Complex.digamma_apply_add_nat hne i, Complex.digamma_one_half]
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num)]
  have hodd : Harmonic.oddHarmonic i 1 = ∑ k ∈ Finset.range i, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
    simpa only [Nat.cast_one, pow_one] using Harmonic.oddHarmonic_natCast_eq_sum_range i 1
  have hsum : ∑ k ∈ Finset.range i, ((1 / 2 : ℂ) + (k : ℂ))⁻¹ =
      2 * (Harmonic.oddHarmonic i 1 : ℂ) := by
    rw [hodd, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    have hk : 2 * (k : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.zero_re,
        zero_mul, sub_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : (1 / 2 : ℂ) + (k : ℂ) = (2 * (k : ℂ) + 1) / 2 := by ring
    rw [hk2]
    field_simp [hk]
  rw [hlog2, hsum]
  ring

/-- Real half-integer digamma evaluation `ψ(i + 1/2) = 2 O_i - γ - 2 ln 2`. -/
theorem real_digamma_nat_add_half (i : ℕ) :
    Real.digamma ((i : ℝ) + 1 / 2) =
      2 * Harmonic.oddHarmonic i 1 - Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  have h := digamma_nat_add_half i
  have hcast : ((i : ℂ) + 1 / 2) = (((i : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.digamma_ofReal] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact hre

/-- Real positive-integer digamma evaluation `ψ(i + 1) = H_i - γ`. -/
theorem real_digamma_nat_add_one (i : ℕ) :
    Real.digamma ((i : ℝ) + 1) = (harmonic i : ℝ) - Real.eulerMascheroniConstant := by
  have h := Complex.digamma_nat_add_one i
  have hcast : ((i : ℂ) + 1) = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.digamma_ofReal] at h
  have hre := congrArg Complex.re h
  simpa using hre

/-! ### 3. Derivative of `(3/2 - b)_i / (b)_i` and of `fourThreeTerm` at `b = 1` -/

/-- Derivative of the Pochhammer quotient `(3/2 - b)_i / (b)_i` with respect to `b`, matching
the formula in the proof of Theorem `\label{newRamanujan}`. -/
theorem hasDerivAt_pochhammer_quotient_b {b : ℂ}
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (hb32 : ∀ m : ℕ, 3 / 2 - b ≠ -(m : ℂ)) (i : ℕ) :
    HasDerivAt (fun z : ℂ ↦ (ascPochhammer ℂ i).eval (3 / 2 - z) / (ascPochhammer ℂ i).eval z)
      (-((ascPochhammer ℂ i).eval (3 / 2 - b) / (ascPochhammer ℂ i).eval b) *
          (Complex.digamma ((i : ℂ) + 3 / 2 - b) - Complex.digamma (3 / 2 - b)) -
       ((Complex.digamma ((i : ℂ) + b) - Complex.digamma b) / (ascPochhammer ℂ i).eval b) *
          (ascPochhammer ℂ i).eval (3 / 2 - b)) b := by
  induction i with
  | zero =>
    simpa using hasDerivAt_const b (1 : ℂ)
  | succ i ih =>
    have hfun : (fun z : ℂ ↦ (ascPochhammer ℂ (i + 1)).eval (3 / 2 - z) /
          (ascPochhammer ℂ (i + 1)).eval z) =
        fun z : ℂ ↦ ((ascPochhammer ℂ i).eval (3 / 2 - z) / (ascPochhammer ℂ i).eval z) *
          ((3 / 2 - z + (i : ℂ)) / (z + (i : ℂ))) := by
      funext z
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
    rw [hfun]
    have hbi_ne : b + (i : ℂ) ≠ 0 := fun h ↦ hb i (by linear_combination h)
    have hb32i_ne : 3 / 2 - b + (i : ℂ) ≠ 0 := fun h ↦ hb32 i (by linear_combination h)
    have hpoch_b_ne : (ascPochhammer ℂ i).eval b ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero
        (fun m hm ↦ hb m (by linear_combination hm)) i
    have hnum : HasDerivAt (fun z : ℂ ↦ 3 / 2 - z + (i : ℂ)) (-1 : ℂ) b :=
      (((hasDerivAt_const b (3 / 2 : ℂ)).sub (hasDerivAt_id b)).add_const (i : ℂ)).congr_deriv
        (by ring)
    have hden : HasDerivAt (fun z : ℂ ↦ z + (i : ℂ)) (1 : ℂ) b :=
      (hasDerivAt_id b).add_const (i : ℂ)
    have hstep : HasDerivAt (fun z : ℂ ↦ (3 / 2 - z + (i : ℂ)) / (z + (i : ℂ)))
        ((-1 * (b + (i : ℂ)) - (3 / 2 - b + (i : ℂ)) * 1) / (b + (i : ℂ)) ^ 2) b :=
      hnum.div hden hbi_ne
    have hprod := ih.mul hstep
    have hpsi1 : Complex.digamma (((i + 1 : ℕ) : ℂ) + 3 / 2 - b) =
        Complex.digamma ((i : ℂ) + 3 / 2 - b) + ((i : ℂ) + 3 / 2 - b)⁻¹ := by
      have hne1 : ∀ m : ℕ, (i : ℂ) + 3 / 2 - b ≠ -(m : ℂ) := fun m hm ↦
        hb32 (i + m) (by push_cast; linear_combination hm)
      rw [show (((i + 1 : ℕ) : ℂ) + 3 / 2 - b) = ((i : ℂ) + 3 / 2 - b) + 1 by push_cast; ring]
      exact Complex.digamma_apply_add_one _ hne1
    have hpsi2 : Complex.digamma (((i + 1 : ℕ) : ℂ) + b) =
        Complex.digamma ((i : ℂ) + b) + ((i : ℂ) + b)⁻¹ := by
      have hne2 : ∀ m : ℕ, (i : ℂ) + b ≠ -(m : ℂ) := fun m hm ↦
        hb (i + m) (by push_cast; linear_combination hm)
      rw [show (((i + 1 : ℕ) : ℂ) + b) = ((i : ℂ) + b) + 1 by push_cast; ring]
      exact Complex.digamma_apply_add_one _ hne2
    refine hprod.congr_deriv ?_
    rw [show (i : ℂ) + 3 / 2 - b = 3 / 2 - b + (i : ℂ) by ring] at hpsi1 ⊢
    rw [show (i : ℂ) + b = b + (i : ℂ) by ring] at hpsi2 ⊢
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, hpsi1, hpsi2]
    set x := 3 / 2 - b + (i : ℂ)
    field_simp
    ring

private lemma ascPochhammer_five_fourths_eq (i : ℕ) :
    (ascPochhammer ℂ i).eval (5 / 4 : ℂ) =
      (4 * (i : ℂ) + 1) * (ascPochhammer ℂ i).eval (1 / 4 : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma ascPochhammer_one_eq_factorial (i : ℕ) :
    (ascPochhammer ℂ i).eval (1 : ℂ) = (i.factorial : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_half_div_factorial (i : ℕ) :
    (ascPochhammer ℂ i).eval (1 / 2 : ℂ) / (i.factorial : ℂ) =
      ((Real.centralBinomHalf i : ℝ) : ℂ) := by
  have hcast : (((ascPochhammer ℝ i).eval (1 / 2 : ℝ) : ℝ) : ℂ) =
      (ascPochhammer ℂ i).eval (1 / 2 : ℂ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
      push_cast; rfl
  have hreal := Real.centralBinomHalf_eq_ascPochhammer_div_factorial i
  rw [hreal, Complex.ofReal_div, hcast, Complex.ofReal_natCast]

private lemma centralBinomHalf_cube_eq (i : ℕ) :
    (Real.centralBinomHalf i) ^ 3 =
      (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, div_pow, ← pow_mul,
    mul_comm i 3, pow_mul]
  norm_num
  rw [div_eq_inv_mul, ← inv_pow, one_div]

/-- Factorization of `fourThreeTerm (1/2) b (-1/2) i` separating the `b`-dependent Pochhammer
quotient `(3/2 - b)_i / (b)_i` from the `b`-independent prefactor. -/
theorem fourThreeTerm_levrie_eq (b : ℂ) (i : ℕ) :
    fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i =
      (((Nat.choose (2 * i) i : ℝ) / 4 ^ i : ℝ) : ℂ) ^ 2 * (4 * (i : ℂ) + 1) *
        ((ascPochhammer ℂ i).eval (3 / 2 - b) / (ascPochhammer ℂ i).eval b) := by
  rw [fourThreeTerm_def, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four,
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, neg_neg]
  rw [show (1 / 2 : ℂ) / 2 + 1 = 5 / 4 by ring, show (1 / 2 : ℂ) / 2 = 1 / 4 by ring,
    show (1 / 2 : ℂ) - b + 1 = 3 / 2 - b by ring,
    show (1 : ℂ) + (1 / 2 : ℂ) + -(1 / 2 : ℂ) = 1 by ring,
    ascPochhammer_five_fourths_eq, ascPochhammer_one_eq_factorial]
  have hq_ne : (ascPochhammer ℂ i).eval (1 / 4 : ℂ) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_of_forall_add_nat_ne_zero (fun m hm ↦ ?_) i
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfac_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hcb : (((Nat.choose (2 * i) i : ℝ) / 4 ^ i : ℝ) : ℂ) =
      (ascPochhammer ℂ i).eval (1 / 2 : ℂ) / (i.factorial : ℂ) := by
    rw [ascPochhammer_half_div_factorial, Real.centralBinomHalf_def,
      Nat.centralBinom_eq_two_mul_choose]
  rw [hcb]
  by_cases hb0 : (ascPochhammer ℂ i).eval b = 0
  · simp [hb0]
  · field_simp [hq_ne, hfac_ne, hb0]

/-- Derivative of `fourThreeTerm (1/2) b (-1/2) i` at `b = 1` in terms of `Complex.digamma`. -/
theorem hasDerivAt_fourThreeTerm_b_at_one_digamma (i : ℕ) :
    HasDerivAt (fun b : ℂ ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i)
      (-((((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) : ℝ) : ℂ) *
        (Complex.digamma ((i : ℂ) + 1 / 2) + 2 * (Real.eulerMascheroniConstant : ℂ) +
          2 * (Real.log 2 : ℂ) + Complex.digamma ((i : ℂ) + 1)))) 1 := by
  have hb : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb32 : ∀ m : ℕ, (3 / 2 : ℂ) - 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.one_re,
      Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfun : (fun b : ℂ ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i) =
      fun b ↦ ((((Nat.choose (2 * i) i : ℝ) / 4 ^ i : ℝ) : ℂ) ^ 2 * (4 * (i : ℂ) + 1)) *
        ((ascPochhammer ℂ i).eval (3 / 2 - b) / (ascPochhammer ℂ i).eval b) := by
    funext b; exact fourThreeTerm_levrie_eq b i
  rw [hfun]
  refine ((hasDerivAt_pochhammer_quotient_b hb hb32 i).const_mul _).congr_deriv ?_
  rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by ring, show (i : ℂ) + 3 / 2 - 1 = (i : ℂ) + 1 / 2 by ring,
    ascPochhammer_one_eq_factorial, Complex.digamma_one, Complex.digamma_one_half]
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num)]
  rw [hlog2, ascPochhammer_half_div_factorial]
  have hcb_eq : (((Nat.choose (2 * i) i : ℝ) / 4 ^ i : ℝ) : ℂ) =
      ((Real.centralBinomHalf i : ℝ) : ℂ) := by
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  rw [hcb_eq]
  have hfac_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hpoch_eq : (ascPochhammer ℂ i).eval (1 / 2 : ℂ) =
      ((Real.centralBinomHalf i : ℝ) : ℂ) * (i.factorial : ℂ) := by
    rw [← ascPochhammer_half_div_factorial, div_mul_cancel₀ _ hfac_ne]
  rw [hpoch_eq]
  have hcube : ((Real.centralBinomHalf i : ℝ) : ℂ) ^ 3 =
      (((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, centralBinomHalf_cube_eq]
  rw [Complex.ofReal_mul, ← hcube]
  push_cast
  field_simp [hfac_ne]
  ring

/-- Derivative of `fourThreeTerm (1/2) b (-1/2) i` at `b = 1` in terms of `2 O_i + H_i`. -/
theorem hasDerivAt_fourThreeTerm_b_at_one_oddHarmonic (i : ℕ) :
    HasDerivAt (fun b : ℂ ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i)
      (-(((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (2 * Harmonic.oddHarmonic i 1 + (harmonic i : ℝ)) : ℝ) : ℂ)) 1 := by
  refine (hasDerivAt_fourThreeTerm_b_at_one_digamma i).congr_deriv ?_
  rw [digamma_nat_add_half i, Complex.digamma_nat_add_one i]
  push_cast
  ring

/-- Derivative of `fourThreeTerm (1/2) b (-1/2) i` at `b = 1` in terms of `H_{2i}`. -/
theorem hasDerivAt_fourThreeTerm_b_at_one (i : ℕ) :
    HasDerivAt (fun b : ℂ ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i)
      (-2 * (((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (harmonic (2 * i) : ℝ) : ℝ) : ℂ)) 1 := by
  refine (hasDerivAt_fourThreeTerm_b_at_one_oddHarmonic i).congr_deriv ?_
  rw [two_mul_oddHarmonic_add_harmonic i]
  push_cast
  ring

/-- Closed-form evaluation of `deriv (fun b ↦ fourThreeTerm (1/2) b (-1/2) i) 1`. -/
theorem deriv_fourThreeTerm_b_at_one (i : ℕ) :
    deriv (fun b : ℂ ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i) 1 =
      -2 * (((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (harmonic (2 * i) : ℝ) : ℝ) : ℂ) :=
  (hasDerivAt_fourThreeTerm_b_at_one i).deriv

/-! ### 4. Term-by-Term Differentiation of Levrie's Generalized Identity at `b = 1` -/

/-- Derivative of the right-hand side `2 * Γ(b) / (√π * Γ(b - 1/2))` of
`levrie_generalization_pairSum_complex` at `b = 1`, equal to `4 ln 2 / π`. -/
theorem hasDerivAt_levrie_rhs_at_one :
    HasDerivAt
      (fun b : ℂ ↦ 2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2)))
      ((4 * Real.log 2 / Real.pi : ℝ) : ℂ) 1 := by
  have hne1 : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hne_half : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_half : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hdG1 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
    have hdiff := (Complex.differentiableAt_Gamma 1 hne1).hasDerivAt
    have hlog := congrFun Complex.digamma_def 1
    rw [logDeriv_apply, Complex.Gamma_one, div_one, Complex.digamma_one] at hlog
    exact hdiff.congr_deriv hlog.symm
  have hdG_half : HasDerivAt Complex.Gamma
      ((-2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ)) * (Real.sqrt Real.pi : ℂ))
      (1 / 2 : ℂ) := by
    have hdiff := (Complex.differentiableAt_Gamma (1 / 2 : ℂ) hne_half).hasDerivAt
    have hlog := congrFun Complex.digamma_def (1 / 2 : ℂ)
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num)]
    rw [logDeriv_apply, Complex.digamma_one_half, hlog2, hG_half] at hlog
    have hderiv : deriv Complex.Gamma (1 / 2 : ℂ) =
        (-2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ)) * (Real.sqrt Real.pi : ℂ) :=
      (div_eq_iff hsqrt_ne).mp hlog.symm
    exact hdiff.congr_deriv hderiv
  have hnum : HasDerivAt (fun b : ℂ ↦ 2 * Complex.Gamma b)
      (2 * -(Real.eulerMascheroniConstant : ℂ)) 1 :=
    hdG1.const_mul 2
  have hsub : HasDerivAt (fun b : ℂ ↦ b - (1 / 2 : ℂ)) 1 1 :=
    (hasDerivAt_id (1 : ℂ)).sub_const (1 / 2 : ℂ)
  have hcomp : HasDerivAt (fun b : ℂ ↦ Complex.Gamma (b - 1 / 2))
      ((-2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ)) *
        (Real.sqrt Real.pi : ℂ)) 1 := by
    rw [show (1 / 2 : ℂ) = (1 : ℂ) - 1 / 2 by ring] at hdG_half
    exact (hdG_half.comp (1 : ℂ) hsub).congr_deriv (by ring)
  have hden : HasDerivAt (fun b : ℂ ↦ (Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2))
      ((Real.sqrt Real.pi : ℂ) *
        ((-2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ)) * (Real.sqrt Real.pi : ℂ)))
      1 :=
    hcomp.const_mul (Real.sqrt Real.pi : ℂ)
  have hden_ne : (Real.sqrt Real.pi : ℂ) * Complex.Gamma ((1 : ℂ) - 1 / 2) ≠ 0 := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, hG_half]
    exact mul_ne_zero hsqrt_ne hsqrt_ne
  refine (hnum.div hden hden_ne).congr_deriv ?_
  rw [Complex.Gamma_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, hG_half]
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  push_cast
  field_simp [hsqrt_ne, hpi_ne]
  rw [hsq]
  ring

private lemma harmonicTerm_re_eq (i : ℕ) :
    (deriv (fun b : ℂ ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) i) 1).re =
      -2 * (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (harmonic (2 * i) : ℝ) := by
  rw [deriv_fourThreeTerm_b_at_one]
  simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Paired-sum identity obtained by term-by-term differentiation of
`levrie_generalization_pairSum_complex` at `b = 1` via `Complex.hasSum_deriv_of_summable_norm`. -/
theorem hasSum_pair_harmonic_term :
    let c : ℕ → ℝ := fun i ↦
      -2 * (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (harmonic (2 * i) : ℝ)
    HasSum (fun j : ℕ ↦ c (2 * j) - c (2 * j + 1)) (4 * Real.log 2 / Real.pi) := by
  intro c
  let U : Set ℂ := Metric.ball (1 : ℂ) (1 / 8)
  let Kb : Set ℂ := Metric.closedBall (1 : ℂ) (1 / 8)
  let K : Set (ℂ × ℂ × ℂ) := (fun b : ℂ ↦ ((1 / 2 : ℂ), b, -(1 / 2 : ℂ))) '' Kb
  have hre_ge : ∀ b ∈ Kb, (7 / 8 : ℝ) ≤ b.re := by
    intro b hb
    have hdist : ‖b - 1‖ ≤ 1 / 8 := by simpa [Kb, dist_eq_norm] using mem_closedBall.mp hb
    have habs : |b.re - 1| ≤ 1 / 8 := by
      simpa [Complex.sub_re, Complex.one_re] using (Complex.abs_re_le_norm (b - 1)).trans hdist
    linarith [(abs_le.mp habs).1]
  have hK : IsCompact K := (isCompact_closedBall (1 : ℂ) (1 / 8)).image
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hb_ne_K : ∀ p ∈ K, ∀ m : ℕ, p.2.1 + (m : ℂ) ≠ 0 := by
    rintro _ ⟨b, hb, rfl⟩ m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [hre_ge b hb, Nat.cast_nonneg (α := ℝ) m]
  have ha2_ne : ∀ m : ℕ, (1 / 2 : ℂ) / 2 + (m : ℂ) ≠ 0 := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have han_ne : ∀ m : ℕ, 1 + (1 / 2 : ℂ) + -(1 / 2 : ℂ) + (m : ℂ) ≠ 0 := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hconv_K : ∀ p ∈ K, (1 / 4 : ℝ) ≤ (2 * p.2.1 - p.1 + 2 * p.2.2).re := by
    rintro _ ⟨b, hb, rfl⟩
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith [hre_ge b hb]
  obtain ⟨C, _, hbound⟩ := exists_norm_fourThreePairTerm_le_on_compact hK
    (by norm_num : (0 : ℝ) < 1 / 4) hb_ne_K (by rintro _ ⟨_, _, rfl⟩; exact ha2_ne)
    (by rintro _ ⟨_, _, rfl⟩; exact han_ne) hconv_K
  have hu_sum : Summable (fun j : ℕ ↦ C * ((j : ℝ) + 1) ^ (-1 - (1 / 4 : ℝ))) := by
    have h1 : Summable (fun j : ℕ ↦ ((j : ℝ)) ^ (-1 - (1 / 4 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have h2 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ)) ^ (-1 - (1 / 4 : ℝ))) :=
      h1.comp_injective Nat.succ_injective
    exact (h2.mul_left C).congr fun j ↦ by push_cast; rfl
  have hterm_diff : ∀ j : ℕ,
      DifferentiableOn ℂ (fun b : ℂ ↦ fourThreePairTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) j) U := by
    intro j
    have hb_U : ∀ b ∈ U, ∀ m : ℕ, b + (m : ℂ) ≠ 0 := fun b hb m ↦
      hb_ne_K (1 / 2, b, -(1 / 2)) ⟨b, ball_subset_closedBall hb, rfl⟩ m
    have heq : (fun b : ℂ ↦ fourThreePairTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) j) =
        fun b ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) (2 * j) -
          fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) (2 * j + 1) := by
      funext b; exact fourThreePairTerm_def _ _ _ _
    rw [heq]
    exact (differentiableOn_fourThreeTerm_b _ _ hb_U ha2_ne han_ne (2 * j)).sub
      (differentiableOn_fourThreeTerm_b _ _ hb_U ha2_ne han_ne (2 * j + 1))
  have hF_le : ∀ (j : ℕ) (b : ℂ), b ∈ U →
      ‖fourThreePairTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) j‖ ≤
        C * ((j : ℝ) + 1) ^ (-1 - (1 / 4 : ℝ)) :=
    fun j b hb ↦ hbound (1 / 2, b, -(1 / 2)) ⟨b, ball_subset_closedBall hb, rfl⟩ j
  have hhasSum := Complex.hasSum_deriv_of_summable_norm hu_sum hterm_diff isOpen_ball hF_le
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))
  have hEqOn : (fun b : ℂ ↦ ∑' j : ℕ, fourThreePairTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) j) =ᶠ[𝓝 1]
      fun b : ℂ ↦ 2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))] with b hb
    rw [← fourThreePairSum_def]
    exact levrie_generalization_pairSum_complex (by linarith [hre_ge b (ball_subset_closedBall hb)])
  rw [hEqOn.deriv_eq, hasDerivAt_levrie_rhs_at_one.deriv] at hhasSum
  have hre_sum := Complex.hasSum_re hhasSum
  rw [Complex.ofReal_re] at hre_sum
  refine hre_sum.congr_fun fun j ↦ ?_
  have hpair_deriv :
      HasDerivAt (fun b : ℂ ↦ fourThreePairTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) j)
        (-2 * (((1 / 64 : ℝ) ^ (2 * j) * ((Nat.choose (2 * (2 * j)) (2 * j) : ℝ) ^ 3) *
            (4 * ((2 * j : ℕ) : ℝ) + 1) * (harmonic (2 * (2 * j)) : ℝ) : ℝ) : ℂ) -
         -2 * (((1 / 64 : ℝ) ^ (2 * j + 1) * ((Nat.choose (2 * (2 * j + 1)) (2 * j + 1) : ℝ) ^ 3) *
            (4 * ((2 * j + 1 : ℕ) : ℝ) + 1) * (harmonic (2 * (2 * j + 1)) : ℝ) : ℝ) : ℂ)) 1 := by
    have heq : (fun b : ℂ ↦ fourThreePairTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) j) =
        fun b ↦ fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) (2 * j) -
          fourThreeTerm (1 / 2 : ℂ) b (-(1 / 2 : ℂ)) (2 * j + 1) := by
      funext b; exact fourThreePairTerm_def _ _ _ _
    rw [heq]
    exact (hasDerivAt_fourThreeTerm_b_at_one (2 * j)).sub
      (hasDerivAt_fourThreeTerm_b_at_one (2 * j + 1))
  rw [hpair_deriv.deriv]
  simp only [c, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-! ### 5. Harmonic Growth Bound, Term Decay, and Theorem `\label{newRamanujan}` -/

private lemma harmonic_succ_le_one_add_log (m : ℕ) :
    (harmonic (m + 1) : ℝ) ≤ 1 + Real.log ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    simp [harmonic_succ]
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
    rw [Real.log_div hm1.ne' hm2.ne'] at hlog
    have hstep : ((m : ℝ) + 1 + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1 + 1) - Real.log ((m : ℝ) + 1) := by
      have hrhs : ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) - 1 = -((m : ℝ) + 1 + 1)⁻¹ := by
        field_simp [hm2.ne']
        ring
      linarith
    linarith

/-- Elementary logarithmic upper bound `H_m ≤ 1 + ln (m + 1)` for all `m : ℕ`. -/
theorem harmonic_le_one_add_log (m : ℕ) :
    (harmonic m : ℝ) ≤ 1 + Real.log ((m : ℝ) + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 := harmonic_succ_le_one_add_log m
    have h2 : Real.log ((m : ℝ) + 1) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith

/-- Decay to zero of the unsigned summands of Theorem `\label{newRamanujan}`:
`-2 * (1/64)^i * (2i).choose i ^ 3 * (4i + 1) * H_{2i} → 0` as `i → ∞`. -/
theorem tendsto_harmonic_cubed_term_zero :
    Tendsto (fun i : ℕ ↦
      -2 * (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (harmonic (2 * i) : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ i : ℕ,
      ‖-2 * (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
          (harmonic (2 * i) : ℝ)‖ ≤
        4 * ((2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ)) +
          4 * (Real.log (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
    intro i
    have hpos : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 * (i : ℝ) + 1) := Real.sqrt_pos.mpr hpos
    have hharm_nn : (0 : ℝ) ≤ (harmonic (2 * i) : ℝ) := by
      rw [harmonic]
      positivity
    have hcb_le := Real.centralBinomHalf_le_inv_sqrt i
    have hcb_nn : 0 ≤ Real.centralBinomHalf i := (Real.centralBinomHalf_pos i).le
    have hcb3 : (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) ≤
        1 / ((2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) := by
      rw [← centralBinomHalf_cube_eq]
      calc (Real.centralBinomHalf i) ^ 3
          ≤ (1 / Real.sqrt (2 * (i : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hcb_nn hcb_le 3
        _ = 1 / ((Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) *
              Real.sqrt (2 * (i : ℝ) + 1)) := by ring
        _ = 1 / ((2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) := by
            rw [Real.mul_self_sqrt hpos.le]
    have hprod_le : (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) ≤
        2 / Real.sqrt (2 * (i : ℝ) + 1) := by
      have h4i : 4 * (i : ℝ) + 1 ≤ 2 * (2 * (i : ℝ) + 1) := by linarith
      calc (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1)
          ≤ (1 / ((2 * (i : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1))) * (2 * (2 * (i : ℝ) + 1)) :=
            mul_le_mul hcb3 h4i (by positivity) (by positivity)
        _ = 2 / Real.sqrt (2 * (i : ℝ) + 1) := by field_simp [hpos.ne', hsqrt_pos.ne']
    have hharm_le : (harmonic (2 * i) : ℝ) ≤ 1 + Real.log (2 * (i : ℝ) + 1) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using harmonic_le_one_add_log (2 * i)
    have hnorm_eq :
        ‖-2 * (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
            (harmonic (2 * i) : ℝ)‖ =
          2 * ((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1)) *
            (harmonic (2 * i) : ℝ) := by
      rw [Real.norm_eq_abs, show -2 * (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) *
          (4 * (i : ℝ) + 1) * (harmonic (2 * i) : ℝ) =
        -(2 * ((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1)) *
          (harmonic (2 * i) : ℝ)) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [hnorm_eq]
    have h1 : 2 * ((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1)) *
          (harmonic (2 * i) : ℝ) ≤
        2 * (2 / Real.sqrt (2 * (i : ℝ) + 1)) * (1 + Real.log (2 * (i : ℝ) + 1)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) hharm_le hharm_nn
        (by positivity)
    have hsqrt_rpow : Real.sqrt (2 * (i : ℝ) + 1) = (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      Real.sqrt_eq_rpow _
    have hinv_rpow : ((2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ))⁻¹ = (2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le]
    calc 2 * ((1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1)) *
          (harmonic (2 * i) : ℝ)
        ≤ 2 * (2 / Real.sqrt (2 * (i : ℝ) + 1)) * (1 + Real.log (2 * (i : ℝ) + 1)) := h1
      _ = 4 * ((2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ)) +
          4 * (Real.log (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
          rw [hsqrt_rpow, mul_add, mul_one]
          have h1' : 2 * (2 / (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ)) =
              4 * ((2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, hinv_rpow]
            ring
          have h2' : Real.log (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ) =
              Real.log (2 * (i : ℝ) + 1) * ((2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, hinv_rpow]
          rw [h1', h2']
          ring
  have h2i : Tendsto (fun i : ℕ ↦ 2 * (i : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
  have ht1 : Tendsto (fun i : ℕ ↦ 4 * ((2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h2i
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at h
    simpa [mul_zero] using h.const_mul 4
  have ht2 : Tendsto (fun i : ℕ ↦
      4 * (Real.log (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp h2i
    simpa [mul_zero] using h.const_mul 4
  have hsum_lim : Tendsto (fun i : ℕ ↦
      4 * ((2 * (i : ℝ) + 1) ^ (-1 / 2 : ℝ)) +
        4 * (Real.log (2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 1) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [add_zero] using ht1.add ht2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound)

/-- Legendre-duplication identity rewriting `Γ(i + 1/2)^3 / (π^(3/2) * (i!)^3)` as
`(1/64)^i * (2i).choose i ^ 3`. -/
theorem gamma_half_cube_div_pi_rpow_eq (i : ℕ) :
    Real.Gamma ((i : ℝ) + 1 / 2) ^ 3 / (Real.pi ^ (3 / 2 : ℝ) * (i.factorial : ℝ) ^ 3) =
      (1 / 64 : ℝ) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) := by
  have h1 : Real.Gamma ((i : ℝ) + 1 / 2) / (Real.sqrt Real.pi * (i.factorial : ℝ)) =
      Real.centralBinomHalf i := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one,
        mul_one, Real.centralBinomHalf_zero]
      exact div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'
    | succ i ih =>
      rw [Nat.cast_add, Nat.cast_one, show (i : ℝ) + 1 + 1 / 2 = ((i : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity), Nat.factorial_succ, Real.centralBinomHalf_succ]
      push_cast
      rw [← ih]
      have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hsqrt, hfac, hi1]
  have hpi : Real.sqrt Real.pi ^ 3 = Real.pi ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  rw [← centralBinomHalf_cube_eq, ← h1, div_pow, mul_pow, hpi]

/-- Intermediate Gamma-function series from the proof of Theorem `\label{newRamanujan}`:
`∑_{i=0}^∞ (-1)^{i+1} * (2 O_i + H_i) * (4i + 1) * Γ(i + 1/2)^3 / (π^(3/2) * (i!)^3) = 4 ln 2 / π`.
-/
theorem sum_oddHarmonic_gamma_eq :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
      (-1 : ℝ) ^ (i + 1) * (2 * Harmonic.oddHarmonic i 1 + (harmonic i : ℝ)) *
        (4 * (i : ℝ) + 1) *
        (Real.Gamma ((i : ℝ) + 1 / 2) ^ 3 / (Real.pi ^ (3 / 2 : ℝ) * (i.factorial : ℝ) ^ 3)))
      atTop (𝓝 (4 * Real.log 2 / Real.pi)) := by
  have h := tendsto_sum_range_neg_one_pow_of_pair hasSum_pair_harmonic_term
    tendsto_harmonic_cubed_term_zero
  refine h.congr fun N ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, gamma_half_cube_div_pi_rpow_eq, two_mul_oddHarmonic_add_harmonic, pow_succ]
  ring

/-- Intermediate cubed-central-binomial series from the proof of Theorem `\label{newRamanujan}`:
`∑_{i=0}^∞ (-1/64)^i * (2i).choose i ^ 3 * (4i + 1) * (2 O_i + H_i) = -4 ln 2 / π`. -/
theorem sum_oddHarmonic_add_harmonic_eq :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
      (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (2 * Harmonic.oddHarmonic i 1 + (harmonic i : ℝ)))
      atTop (𝓝 (-(4 * Real.log 2 / Real.pi))) := by
  have h := (tendsto_sum_range_neg_one_pow_of_pair hasSum_pair_harmonic_term
    tendsto_harmonic_cubed_term_zero).const_mul (-1 : ℝ)
  rw [neg_one_mul] at h
  refine h.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_mul, two_mul_oddHarmonic_add_harmonic,
    show (-(1 / 64 : ℝ)) = (-1 : ℝ) * (1 / 64 : ℝ) by ring, mul_pow]
  ring

/-- **Theorem `\label{newRamanujan}` / Equation `\label{20211214947PM1A}`**:
`∑_{i=0}^∞ (-1/64)^i * (2i).choose i ^ 3 * (4i + 1) * H_{2i} = -2 ln 2 / π`. -/
theorem theorem_newRamanujan :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
      (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        (harmonic (2 * i) : ℝ))
      atTop (𝓝 (-(2 * Real.log 2 / Real.pi))) := by
  have h := sum_oddHarmonic_add_harmonic_eq.const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * -(4 * Real.log 2 / Real.pi) = -(2 * Real.log 2 / Real.pi) by ring] at h
  refine h.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [two_mul_oddHarmonic_add_harmonic]
  ring

/-- Finite partial-sum decomposition for the `H'_{2i}` remark following Theorem
`\label{newRamanujan}` in Section 3.2, expressing partial sums with weight `H'_{2i}` in terms of
partial sums with `H_{2i}` (evaluated by `theorem_newRamanujan`) and `H_i`. -/
theorem sum_range_altHarmonic_two_mul_eq (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        altHarmonic (2 * i)) =
      (∑ i ∈ Finset.range N,
        (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
          (harmonic (2 * i) : ℝ)) -
      (∑ i ∈ Finset.range N,
        (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
          (harmonic i : ℝ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [altHarmonic_two_mul_eq]
  ring

/-- Finite partial-sum decomposition for the `O_i` remark following Theorem `\label{newRamanujan}`
in Section 3.2, expressing partial sums with weight `O_i` in terms of partial sums with `H_{2i}`
and `H_i`. -/
theorem sum_range_oddHarmonic_eq (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
        Harmonic.oddHarmonic i 1) =
      (∑ i ∈ Finset.range N,
        (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
          (harmonic (2 * i) : ℝ)) -
      (1 / 2 : ℝ) * ∑ i ∈ Finset.range N,
        (-(1 / 64 : ℝ)) ^ i * ((Nat.choose (2 * i) i : ℝ) ^ 3) * (4 * (i : ℝ) + 1) *
          (harmonic i : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [oddHarmonic_eq_harmonic_two_mul_sub]
  ring

end Papers.arxiv_2212_13305
