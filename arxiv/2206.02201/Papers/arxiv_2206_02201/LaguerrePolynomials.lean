module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Fractional
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import Papers.arxiv_2206_02201.Defs
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Generalized Laguerre Polynomials and Gamma Orthogonality

This module develops the generalized Laguerre polynomials `genLaguerre β n` (`Lₙ(X | β)`) as an
abbreviation for `Polynomial.genLaguerre K (β - 1) n`, their orthonormalizations
`normGenLaguerre β n` (`lₙ(x | β)`) bridged to `Polynomial.orthonormalLaguerrePoly β 1 n`, their
rising-factorial coefficient and evaluation expansions, monomial-inversion and translation
expansions, and their orthogonality and moment identities under the unit-rate Gamma law
`ProbabilityTheory.gammaMeasure β 1` for Paweł J. Szabłowski, *Polynomial identities that involve
binomial coefficients, double and rising factorials and their probabilistic interpretations and
proofs* (`arXiv:2206.02201`, Section 3.1, Case 2), in Lean with standard Lean axioms.

## Main declarations

* `genLaguerre`, `genLaguerre_def`, `coeff_genLaguerre`, `genLaguerre_eval`,
  `genLaguerre_zero`, `genLaguerre_one`, `genLaguerre_eval_zero`,
  `genLaguerre_one_eq_map_laguerre`, `degree_genLaguerre`, `natDegree_genLaguerre`:
  generalized Laguerre polynomial `Lₙ(X | β) = Polynomial.genLaguerre K (β - 1) n` over a
  characteristic-zero field `K`, coefficient and evaluation APIs, and specialization to
  `Polynomial.laguerre` at `β = 1`.
* `ring_choose_add_sub_one_eq_ascPochhammer_div`, `coeff_genLaguerre_eq_ascPochhammer`,
  `genLaguerre_eq_sum_ascPochhammer`, `genLaguerre_eval_eq_sum_ascPochhammer`,
  `genLaguerre_eval_zero_eq_ascPochhammer_div`: bridge from `Ring.choose (β - 1 + n) (n - k)`
  to Szabłowski's rising-factorial formula `(β)^{(n)} / ((n - k)! * (β)^{(k)} * k!)`.
* `normGenLaguerre`, `normGenLaguerre_def`, `normGenLaguerre_zero`,
  `normGenLaguerre_eq_neg_one_pow_mul_orthonormalLaguerrePoly`:
  orthonormal generalized Laguerre function `lₙ(x | β) = √(n! / (β)^{(n)}) Lₙ(x | β)` on `ℝ` and
  its sign-adjusted identity with `Polynomial.orthonormalLaguerrePoly β 1 n`.
* `pow_eq_sum_genLaguerre`: inversion formula expressing `x ^ j` as a linear combination of
  `Lₖ(x | β)` (`0 ≤ k ≤ j`).
* `genLaguerre_add`, `genLaguerre_add_eq_sum_sub`, `genLaguerre_one_eval_one_ne_literal_add`:
  translation / addition identity `Lₙ(y | β) = ∑ j ≤ n, (-1) ^ j Lₙ₋ⱼ(x | β + j) (y - x) ^ j / j!`,
  its `(x - y) ^ j` form, and a witness distinguishing it from the unsigned display in the source.
* `gammaPDFReal_one_of_pos`, `integral_pow_gammaMeasure_one`,
  `setIntegral_Ioi_pow_mul_gammaPDFReal_one`: unit-rate Gamma density bridge and raw moment
  formula `∫ x, x ^ n ∂(gammaMeasure β 1) = (β)^{(n)}`.
* `integral_pow_mul_genLaguerre_gammaMeasure_one`,
  `integral_pow_mul_normGenLaguerre_gammaMeasure_one`,
  `integral_genLaguerre_mul_genLaguerre_gammaMeasure_one`,
  `integral_normGenLaguerre_mul_normGenLaguerre_gammaMeasure_one`,
  `setIntegral_Ioi_normGenLaguerre_mul_normGenLaguerre_gammaPDFReal_one`:
  monomial–Laguerre cross-moments and orthogonality / orthonormality under `gammaMeasure β 1`
  and against `gammaPDFReal β 1` on `(0, ∞)`.

## Source correspondence

* `main.tex`:
  * Section 3.1, line 445: `gammaPDFReal_one_of_pos`.
  * Section 3.1, `\label{defL}` (lines 489–496): `genLaguerre`, `genLaguerre_eq_sum_ascPochhammer`,
    `normGenLaguerre`, `normGenLaguerre_eq_neg_one_pow_mul_orthonormalLaguerrePoly`,
    `genLaguerre_one_eq_map_laguerre`.
  * Section 3.1, `\label{ortL}` (lines 500–503):
    `integral_genLaguerre_mul_genLaguerre_gammaMeasure_one`,
    `integral_normGenLaguerre_mul_normGenLaguerre_gammaMeasure_one`,
    `setIntegral_Ioi_normGenLaguerre_mul_normGenLaguerre_gammaPDFReal_one`.
  * Section 3.1, Case 2, `\label{momG}` (lines 612–615): `integral_pow_gammaMeasure_one`,
    `setIntegral_Ioi_pow_mul_gammaPDFReal_one`.
  * Section 3.1, Case 2, `\label{xL}` & `\label{HjnG}` (lines 630–637):
    `pow_eq_sum_genLaguerre`, `integral_pow_mul_genLaguerre_gammaMeasure_one`,
    `integral_pow_mul_normGenLaguerre_gammaMeasure_one`.
  * Section 3.1, Case 2, line 660: `genLaguerre_add`, `genLaguerre_add_eq_sum_sub`,
    `genLaguerre_one_eval_one_ne_literal_add`.

## Formalization notes

* Formalization note on Section 3.1, Case 2, line 660: the translation display is printed without
  the alternating sign `(-1) ^ j` as
  `Lₙ(y | β) = ∑ j ≤ n, Lₙ₋ⱼ(x | β + j) (y - x) ^ j / j!` (although the author subsequently
  inserts `(-1) ^ j` in lines 666 and 674 when substituting `y / (1 - t)` and `y`). At `β = 1`,
  `n = 1`, `x = 0`, `y = 1`, the left-hand side `L₁(1 | 1)` equals `0` whereas the unsigned
  right-hand side equals `2` (`genLaguerre_one_eval_one_ne_literal_add`); including `(-1) ^ j`
  (equivalently `(x - y) ^ j / j!`) yields `genLaguerre_add` and `genLaguerre_add_eq_sum_sub`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_02201

open MeasureTheory Polynomial ProbabilityTheory Set

open scoped Nat

/-! ### 1. Generalized Laguerre polynomials `genLaguerre` -/

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The `n`-th generalized Laguerre polynomial `Lₙ(X | β) ∈ K[X]`, defined over a
characteristic-zero field `K` as `Polynomial.genLaguerre K (β - 1) n`. -/
abbrev genLaguerre (β : K) (n : ℕ) : K[X] :=
  Polynomial.genLaguerre K (β - 1) n

/-- Definitional expansion of `genLaguerre β n` in terms of `Ring.choose`. -/
theorem genLaguerre_def (β : K) (n : ℕ) :
    genLaguerre β n =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : K) ^ k * Ring.choose (β - 1 + n) (n - k) / (k.factorial : K)) * X ^ k :=
  rfl

/-- The `k`-th coefficient of `genLaguerre β n`. -/
theorem coeff_genLaguerre (β : K) (n k : ℕ) :
    (genLaguerre β n).coeff k =
      if k ≤ n then (-1 : K) ^ k * Ring.choose (β - 1 + n) (n - k) / (k.factorial : K) else 0 :=
  Polynomial.coeff_genLaguerre K (β - 1) n k

/-- Evaluation of `genLaguerre β n` at `x : K` as a `Ring.choose` finite sum. -/
theorem genLaguerre_eval (β : K) (n : ℕ) (x : K) :
    (genLaguerre β n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * Ring.choose (β - 1 + n) (n - k) / (k.factorial : K) * x ^ k := by
  rw [genLaguerre_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- The degree-`0` generalized Laguerre polynomial is `1`. -/
theorem genLaguerre_zero (β : K) : genLaguerre β 0 = 1 :=
  Polynomial.genLaguerre_zero K (β - 1)

/-- The degree-`1` generalized Laguerre polynomial is `C β - X`. -/
theorem genLaguerre_one (β : K) : genLaguerre β 1 = C β - X := by
  rw [genLaguerre, Polynomial.genLaguerre_one, sub_add_cancel]

/-- Evaluating `genLaguerre β n` at `0` gives `Ring.choose (β - 1 + n) n`. -/
theorem genLaguerre_eval_zero (β : K) (n : ℕ) :
    (genLaguerre β n).eval 0 = Ring.choose (β - 1 + n) n :=
  Polynomial.eval_zero_genLaguerre K (β - 1) n

section
open PaperLib

/-- At `β = 1` over a characteristic-zero field `K`, `genLaguerre 1 n` coincides with the scalar
extension of `Polynomial.laguerre n` from `ℚ[X]` to `K[X]`. -/
theorem genLaguerre_one_eq_map_laguerre (n : ℕ) :
    genLaguerre (1 : K) n = (Polynomial.laguerre n).map (algebraMap ℚ K) := by
  rw [genLaguerre, sub_self, Polynomial.genLaguerre_zero_param]

end

/-- The degree of `genLaguerre β n` in `WithBot ℕ` is `n`. -/
theorem degree_genLaguerre (β : K) (n : ℕ) : (genLaguerre β n).degree = n :=
  Polynomial.degree_genLaguerre K (β - 1) n

/-- The natural degree of `genLaguerre β n` is `n`. -/
theorem natDegree_genLaguerre (β : K) (n : ℕ) : (genLaguerre β n).natDegree = n :=
  Polynomial.natDegree_genLaguerre K (β - 1) n

private lemma factorial_mul_ring_choose_eq_descPochhammer (a : K) (m : ℕ) :
    (m.factorial : K) * Ring.choose a m = (descPochhammer K m).eval a := by
  have hsmeval : (descPochhammer ℤ m).smeval a = (descPochhammer K m).eval a := by
    rw [eval_eq_smeval, ← descPochhammer_map (Int.castRingHom K)]
    induction (descPochhammer ℤ m) using Polynomial.induction_on' with
    | add p q hp hq => simp [smeval_add, hp, hq]
    | monomial r c => simp [Polynomial.map_monomial, smeval_monomial, zsmul_eq_mul]
  rw [← hsmeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- Bridge between `Ring.choose (β - 1 + n) (n - k)` and the rising-factorial quotient
`(β)^{(n)} / ((n - k)! * (β)^{(k)})` whenever `k ≤ n` and `(β)^{(k)} ≠ 0`. -/
theorem ring_choose_add_sub_one_eq_ascPochhammer_div (β : K) (n k : ℕ) (hk : k ≤ n)
    (hβ : (ascPochhammer K k).eval β ≠ 0) :
    Ring.choose (β - 1 + n) (n - k) =
      (ascPochhammer K n).eval β / (((n - k).factorial : K) * (ascPochhammer K k).eval β) := by
  have hnkf : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hden : ((n - k).factorial : K) * (ascPochhammer K k).eval β ≠ 0 :=
    mul_ne_zero hnkf hβ
  have harg : (β - 1 + (n : K)) - ((n - k : ℕ) : K) + 1 = β + (k : K) := by
    rw [Nat.cast_sub hk]
    ring
  have hdesc :
      ((n - k).factorial : K) * Ring.choose (β - 1 + n) (n - k) =
        (ascPochhammer K (n - k)).eval (β + k) := by
    rw [factorial_mul_ring_choose_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer, harg]
  have hsplit :
      (ascPochhammer K n).eval β =
        (ascPochhammer K k).eval β * (ascPochhammer K (n - k)).eval (β + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, ascPochhammer_eval_add_right]
  rw [eq_div_iff hden, hsplit]
  calc
    Ring.choose (β - 1 + n) (n - k) * (((n - k).factorial : K) * (ascPochhammer K k).eval β)
      = (ascPochhammer K k).eval β *
          (((n - k).factorial : K) * Ring.choose (β - 1 + n) (n - k)) := by ring
    _ = (ascPochhammer K k).eval β * (ascPochhammer K (n - k)).eval (β + k) := by rw [hdesc]

/-- Rising-factorial form of the `k`-th coefficient of `genLaguerre β n` when `(β)^{(m)} ≠ 0`
for all `m ≤ n`. -/
theorem coeff_genLaguerre_eq_ascPochhammer (β : K) (n k : ℕ)
    (hβ : ∀ m ≤ n, (ascPochhammer K m).eval β ≠ 0) :
    (genLaguerre β n).coeff k =
      if k ≤ n then
        (-1 : K) ^ k * ((ascPochhammer K n).eval β /
          (((n - k).factorial : K) * (ascPochhammer K k).eval β * (k.factorial : K)))
      else 0 := by
  rw [coeff_genLaguerre]
  split_ifs with hkn
  · rw [ring_choose_add_sub_one_eq_ascPochhammer_div β n k hkn (hβ k hkn)]
    ring
  · rfl

/-- Rising-factorial polynomial expansion of `genLaguerre β n` when
`(β)^{(k)} ≠ 0` for all `k ≤ n`. -/
theorem genLaguerre_eq_sum_ascPochhammer (β : K) (n : ℕ)
    (hβ : ∀ k ≤ n, (ascPochhammer K k).eval β ≠ 0) :
    genLaguerre β n =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : K) ^ k * ((ascPochhammer K n).eval β /
          (((n - k).factorial : K) * (ascPochhammer K k).eval β * (k.factorial : K)))) * X ^ k := by
  rw [genLaguerre_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ring_choose_add_sub_one_eq_ascPochhammer_div β n k hkn (hβ k hkn)]
  congr 2
  ring

/-- Rising-factorial evaluation expansion of `genLaguerre β n` at `x : K` when `(β)^{(k)} ≠ 0`
for all `k ≤ n`. -/
theorem genLaguerre_eval_eq_sum_ascPochhammer (β : K) (n : ℕ) (x : K)
    (hβ : ∀ k ≤ n, (ascPochhammer K k).eval β ≠ 0) :
    (genLaguerre β n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * ((ascPochhammer K n).eval β /
          (((n - k).factorial : K) * (ascPochhammer K k).eval β * (k.factorial : K))) * x ^ k := by
  rw [genLaguerre_eq_sum_ascPochhammer β n hβ, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Evaluating `genLaguerre β n` at `0` gives `(β)^{(n)} / n!`. -/
theorem genLaguerre_eval_zero_eq_ascPochhammer_div (β : K) (n : ℕ) :
    (genLaguerre β n).eval 0 = (ascPochhammer K n).eval β / (n.factorial : K) := by
  have h := ring_choose_add_sub_one_eq_ascPochhammer_div β n 0 (Nat.zero_le n) (by simp)
  simpa [genLaguerre_eval_zero] using h

end Field

/-! ### 2. Orthonormal generalized Laguerre functions `normGenLaguerre` -/

/-- The `n`-th orthonormal generalized Laguerre function `lₙ(x | β)` (lines 489–490), defined by
`√(n! / (β)^{(n)}) * Lₙ(x | β)`. -/
def normGenLaguerre (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) * (genLaguerre β n).eval x

/-- Definitional unfolding of `normGenLaguerre β n x`. -/
theorem normGenLaguerre_def (β : ℝ) (n : ℕ) (x : ℝ) :
    normGenLaguerre β n x =
      Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) * (genLaguerre β n).eval x :=
  rfl

/-- For `n = 0`, `normGenLaguerre β 0 x` is identically `1`. -/
@[simp, grind =]
theorem normGenLaguerre_zero (β : ℝ) (x : ℝ) : normGenLaguerre β 0 x = 1 := by
  rw [normGenLaguerre_def, genLaguerre_zero]
  simp

/-! ### 3. Monomial inversion and translation identities -/

private lemma sum_range_sum_range_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (k + 1), f k m) =
      ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - m + 1), f (m + r) m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ _ (n + 1), Nat.sub_self, Finset.sum_range_one, add_zero, ← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : n + 1 - m = (n - m) + 1 := by omega
    have hadd : m + (n - m + 1) = n + 1 := by omega
    rw [hsub, Finset.sum_range_succ _ (n - m + 1), hadd]

section Expansions

variable {K : Type*} [Field K]

private lemma sum_range_neg_one_pow_mul_choose (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), (-1 : K) ^ r * (N.choose r : K) = if N = 0 then 1 else 0 := by
  have h := add_pow (-1 : K) 1 N
  simp only [one_pow, mul_one] at h
  rw [← h]
  cases N with
  | zero => simp
  | succ m =>
    rw [show (-1 : K) + 1 = 0 by ring, zero_pow (Nat.succ_ne_zero m),
      ite_eq_right (Nat.succ_ne_zero m)]

private lemma choose_eq_factorial_div [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : K) = (n.factorial : K) / (((n - k).factorial : K) * (k.factorial : K)) := by
  have hchoose : ((n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K)) =
      (n.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [eq_div_iff (mul_ne_zero hnkf hkf), ← hchoose]
  ring

private lemma neg_one_pow_add_mul_neg_one_pow (m r : ℕ) :
    (-1 : K) ^ (m + r) * (-1 : K) ^ m = (-1 : K) ^ r := by
  calc
    (-1 : K) ^ (m + r) * (-1 : K) ^ m
      = ((-1 : K) ^ m * (-1 : K) ^ m) * (-1 : K) ^ r := by rw [pow_add]; ring
    _ = (-1 : K) ^ r := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Monomial expansion in generalized Laguerre polynomials (`\label{xL}`, lines 630–631).**
For any `x : K`, `j : ℕ`, and `β : K` with `(β)^{(k)} ≠ 0` for all `k ≤ j`,
`x ^ j = j! * ∑ k ≤ j, (-1) ^ k * ((β)^{(j)} / ((j - k)! * (β)^{(k)})) * Lₖ(x | β)`. -/
theorem pow_eq_sum_genLaguerre [CharZero K] (x : K) (j : ℕ) {β : K}
    (hβ : ∀ k ≤ j, (ascPochhammer K k).eval β ≠ 0) :
    x ^ j =
      (j.factorial : K) *
        ∑ k ∈ Finset.range (j + 1),
          (-1 : K) ^ k *
            ((ascPochhammer K j).eval β /
              (((j - k).factorial : K) * (ascPochhammer K k).eval β)) *
            (genLaguerre β k).eval x := by
  have heval :
      (∑ k ∈ Finset.range (j + 1),
          (-1 : K) ^ k *
            ((ascPochhammer K j).eval β /
              (((j - k).factorial : K) * (ascPochhammer K k).eval β)) *
            (genLaguerre β k).eval x) =
        ∑ k ∈ Finset.range (j + 1),
          (-1 : K) ^ k *
            ((ascPochhammer K j).eval β /
              (((j - k).factorial : K) * (ascPochhammer K k).eval β)) *
            ∑ m ∈ Finset.range (k + 1),
              (-1 : K) ^ m * ((ascPochhammer K k).eval β /
                (((k - m).factorial : K) * (ascPochhammer K m).eval β *
                  (m.factorial : K))) * x ^ m := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [genLaguerre_eval_eq_sum_ascPochhammer β k x fun m hm ↦ hβ m (hm.trans hkj)]
  rw [heval]
  simp_rw [Finset.mul_sum]
  rw [sum_range_sum_range_swap]
  have hterm :
      ∀ m ∈ Finset.range (j + 1),
        (∑ r ∈ Finset.range (j - m + 1),
          (j.factorial : K) *
            ((-1 : K) ^ (m + r) *
              ((ascPochhammer K j).eval β /
                (((j - (m + r)).factorial : K) * (ascPochhammer K (m + r)).eval β)) *
              ((-1 : K) ^ m *
                ((ascPochhammer K (m + r)).eval β /
                  (((m + r - m).factorial : K) * (ascPochhammer K m).eval β *
                    (m.factorial : K))) * x ^ m))) =
          if m = j then x ^ j else 0 := by
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hinner :
        (∑ r ∈ Finset.range (j - m + 1),
          (j.factorial : K) *
            ((-1 : K) ^ (m + r) *
              ((ascPochhammer K j).eval β /
                (((j - (m + r)).factorial : K) * (ascPochhammer K (m + r)).eval β)) *
              ((-1 : K) ^ m *
                ((ascPochhammer K (m + r)).eval β /
                  (((m + r - m).factorial : K) * (ascPochhammer K m).eval β *
                    (m.factorial : K))) * x ^ m))) =
          (j.choose m : K) * ((ascPochhammer K j).eval β / (ascPochhammer K m).eval β) *
            x ^ m * ∑ r ∈ Finset.range (j - m + 1), (-1 : K) ^ r * ((j - m).choose r : K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrjm : r ≤ j - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hPmr : (ascPochhammer K (m + r)).eval β ≠ 0 := hβ (m + r) (by omega)
      have hPm : (ascPochhammer K m).eval β ≠ 0 := hβ m hmj
      have hjmf : ((j - m).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - m))
      have hjmr_f : (((j - m) - r).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ((j - m) - r))
      have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [show j - (m + r) = (j - m) - r by omega, Nat.add_sub_cancel_left,
        choose_eq_factorial_div hmj, choose_eq_factorial_div hrjm]
      have hsign : (-1 : K) ^ (m + r) * (-1 : K) ^ m = (-1 : K) ^ r :=
        neg_one_pow_add_mul_neg_one_pow m r
      field_simp
      rw [← hsign]
      ring
    rw [hinner, sum_range_neg_one_pow_mul_choose]
    by_cases hmj_eq : m = j
    · subst hmj_eq
      simp [div_self (hβ m le_rfl)]
    · rw [ite_eq_right (by omega : j - m ≠ 0), ite_eq_right hmj_eq, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (j + 1)) j,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self j))]

/-- **Translation / addition identity for generalized Laguerre polynomials (line 660, repaired
sign).** Unconditionally for all `β x y : K` and `n : ℕ`,
`Lₙ(y | β) = ∑ j ∈ Finset.range (n + 1), (-1) ^ j * Lₙ₋ⱼ(x | β + j) * ((y - x) ^ j / j!)`. -/
theorem genLaguerre_add [CharZero K] (β x y : K) (n : ℕ) :
    (genLaguerre β n).eval y =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * (genLaguerre (β + j) (n - j)).eval x *
          ((y - x) ^ j / (j.factorial : K)) := by
  have hy : y = x + (y - x) := by ring
  conv_lhs => rw [hy]
  rw [genLaguerre, Polynomial.eval_genLaguerre_add K (β - 1) n x (y - x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [genLaguerre, show β - 1 + (j : K) = β + (j : K) - 1 by ring, mul_div_assoc]

/-- Unconditional translation identity written in terms of `(x - y) ^ j / j!`. -/
theorem genLaguerre_add_eq_sum_sub [CharZero K] (β x y : K) (n : ℕ) :
    (genLaguerre β n).eval y =
      ∑ j ∈ Finset.range (n + 1),
        (genLaguerre (β + j) (n - j)).eval x * ((x - y) ^ j / (j.factorial : K)) := by
  rw [genLaguerre_add β x y n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hxy : x - y = (-1 : K) * (y - x) := by ring
  rw [hxy, mul_pow]
  ring

/-- Counterexample witness at `β = 1`, `n = 1`, `x = 0`, `y = 1` showing that omitting `(-1) ^ j`
in line 660 of `main.tex` yields `2` instead of `L₁(1 | 1) = 0`. -/
theorem genLaguerre_one_eval_one_ne_literal_add [CharZero K] :
    (genLaguerre (1 : K) 1).eval 1 ≠
      ∑ j ∈ Finset.range 2,
        (genLaguerre (1 + (j : K)) (1 - j)).eval 0 * ((1 - 0 : K) ^ j / (j.factorial : K)) := by
  rw [genLaguerre_one, eval_sub, eval_C, eval_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp [genLaguerre_one]
  norm_num

end Expansions

/-! ### 4. Unit-rate Gamma density bridge and raw moments -/

/-- For `0 < x`, the unit-rate Gamma density `gammaPDFReal β 1 x` equals
`x ^ (β - 1) * Real.exp (-x) / Real.Gamma β` (line 445). -/
theorem gammaPDFReal_one_of_pos (β : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaPDFReal β 1 x = x ^ (β - 1) * Real.exp (-x) / Real.Gamma β := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, Real.one_rpow, one_mul]
  ring

/-- For `0 < β` and `n : ℕ`, `(ascPochhammer ℝ n).eval β = Real.Gamma (β + n) / Real.Gamma β`. -/
theorem ascPochhammer_eval_eq_Gamma_div_real {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (ascPochhammer ℝ n).eval β = Real.Gamma (β + n) / Real.Gamma β := by
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  induction n with
  | zero => simp [div_self hGβ]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity : β + n ≠ 0)]
    ring

/-- For `0 < β` and `n : ℕ`, `(ascPochhammer ℝ n).eval β > 0`. -/
theorem ascPochhammer_eval_pos_of_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval β := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

/-- Connection between `normGenLaguerre β n x` and the canonical PaperLib orthonormal
Laguerre polynomial `Polynomial.orthonormalLaguerrePoly β 1 n`:
`normGenLaguerre β n x = (-1) ^ n * (Polynomial.orthonormalLaguerrePoly β 1 n).eval x`. -/
theorem normGenLaguerre_eq_neg_one_pow_mul_orthonormalLaguerrePoly {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (x : ℝ) :
    normGenLaguerre β n x = (-1 : ℝ) ^ n * (Polynomial.orthonormalLaguerrePoly β 1 n).eval x := by
  have hP : 0 < (ascPochhammer ℝ n).eval β := ascPochhammer_eval_pos_of_pos hβ n
  have hchoose : Ring.choose ((n : ℝ) + β - 1) n =
      (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) := by
    have h := ring_choose_add_sub_one_eq_ascPochhammer_div β n 0 (Nat.zero_le n) (by simp)
    simp only [ascPochhammer_zero, eval_one, mul_one] at h
    rw [show (n : ℝ) + β - 1 = β - 1 + (n : ℝ) by ring]
    exact h
  have hsqrt : Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) =
      1 / Real.sqrt (Ring.choose ((n : ℝ) + β - 1) n) := by
    rw [hchoose, one_div, ← Real.sqrt_inv, inv_div]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [normGenLaguerre_def, Polynomial.orthonormalLaguerrePoly_def]
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_mul]
  rw [hsqrt]
  calc
    (1 / Real.sqrt (Ring.choose ((n : ℝ) + β - 1) n)) * (genLaguerre β n).eval x
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (1 / Real.sqrt (Ring.choose ((n : ℝ) + β - 1) n)) * (genLaguerre β n).eval x := by
        rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ n *
          ((-1 : ℝ) ^ n / Real.sqrt (Ring.choose ((n : ℝ) + β - 1) n) *
            (genLaguerre β n).eval x) := by
        ring

/-- **Raw moments of the unit-rate Gamma law (`\label{momG}`, lines 613–614).** For `0 < β` and
`n : ℕ`, `∫ x, x ^ n ∂(gammaMeasure β 1) = (β)^{(n)}`. -/
theorem integral_pow_gammaMeasure_one {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ x, x ^ n ∂(gammaMeasure β 1) = (ascPochhammer ℝ n).eval β := by
  rw [TauCeti.Probability.integral_pow_gammaMeasure hβ zero_lt_one n, one_pow, mul_one,
    ascPochhammer_eval_eq_Gamma_div_real hβ n]

/-- Explicit `(0, ∞)` Lebesgue integral form of `integral_pow_gammaMeasure_one`. -/
theorem setIntegral_Ioi_pow_mul_gammaPDFReal_one {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ n * gammaPDFReal β 1 x = (ascPochhammer ℝ n).eval β := by
  rw [← integral_pow_gammaMeasure_one hβ n,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hβ zero_lt_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, smul_eq_mul, mul_comm]

/-! ### 5. Cross-moments and orthogonality under `gammaMeasure β 1` -/

/-- Every real polynomial evaluation is integrable under `gammaMeasure β 1` for `0 < β`. -/
theorem integrable_poly_eval_gammaMeasure_one {β : ℝ} (hβ : 0 < β) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x) (gammaMeasure β 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun x : ℝ ↦ (p + q).eval x) = fun x : ℝ ↦ p.eval x + q.eval x := by
      ext x
      simp
    rw [hfun]
    exact hp.add hq
  | monomial k c =>
    simpa only [eval_monomial] using
      (TauCeti.Probability.integrable_pow_gammaMeasure hβ zero_lt_one k).const_mul c

/-- **Monomial–Laguerre cross-moments.** For `0 < β` and `j, n : ℕ`,
`∫ x, x ^ j * Lₙ(x | β) ∂(gammaMeasure β 1) = (-1) ^ n * j.choose n * (β)^{(j)}`. -/
theorem integral_pow_mul_genLaguerre_gammaMeasure_one {β : ℝ} (hβ : 0 < β) (j n : ℕ) :
    ∫ x, x ^ j * (genLaguerre β n).eval x ∂(gammaMeasure β 1) =
      (-1 : ℝ) ^ n * (j.choose n : ℝ) * (ascPochhammer ℝ j).eval β := by
  have hrewrite :
      (fun x : ℝ ↦ x ^ j * (genLaguerre β n).eval x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
            (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) *
            x ^ (j + k) := by
    ext x
    rw [genLaguerre_eval_eq_sum_ascPochhammer β n x fun k _ ↦
        (ascPochhammer_eval_pos_of_pos hβ k).ne',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  rw [hrewrite, integral_finsetSum]
  · have hterm :
        ∀ k ∈ Finset.range (n + 1),
          (∫ x, (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
              (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) *
              x ^ (j + k) ∂(gammaMeasure β 1)) =
            ((ascPochhammer ℝ n).eval β / (n.factorial : ℝ)) *
              ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (ascPochhammer ℝ j).eval (β + k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [integral_const_mul, integral_pow_gammaMeasure_one hβ (j + k), Nat.add_comm j k,
        ascPochhammer_eval_add_right β k j]
      have hPk : (ascPochhammer ℝ k).eval β ≠ 0 := (ascPochhammer_eval_pos_of_pos hβ k).ne'
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hnkf : ((n - k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [choose_eq_factorial_div hkn]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, div_mul_eq_mul_div,
      ascPochhammer_mul_sum_neg_one_pow_choose_mul_ascPochhammer_shift β j n,
      mul_comm ((-1 : ℝ) ^ n) (n.factorial : ℝ), mul_assoc (n.factorial : ℝ),
      mul_assoc (n.factorial : ℝ),
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  · intro k _
    exact (TauCeti.Probability.integrable_pow_gammaMeasure hβ zero_lt_one (j + k)).const_mul _

/-- **Orthonormal cross-moments `H_{j,n}` (`\label{HjnG}`, line 635).** For `0 < β` and `j, n : ℕ`,
`∫ x, x ^ j * lₙ(x | β) ∂(gammaMeasure β 1)` equals
`(-1) ^ n * j.choose n * (β)^{(j)} * √(n! / (β)^{(n)})`. -/
theorem integral_pow_mul_normGenLaguerre_gammaMeasure_one {β : ℝ} (hβ : 0 < β) (j n : ℕ) :
    ∫ x, x ^ j * normGenLaguerre β n x ∂(gammaMeasure β 1) =
      (-1 : ℝ) ^ n * (j.choose n : ℝ) * (ascPochhammer ℝ j).eval β *
        Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) := by
  simp_rw [normGenLaguerre_def, ← mul_assoc, mul_comm (_ ^ j), mul_assoc]
  rw [integral_const_mul, integral_pow_mul_genLaguerre_gammaMeasure_one hβ j n]
  ring

/-- **Orthogonality of generalized Laguerre polynomials (`\label{ortL}`, lines 501–502).**
For `0 < β` and `n, m : ℕ`,
`∫ x, Lₙ(x | β) * Lₘ(x | β) ∂(gammaMeasure β 1) = if n = m then (β)^{(n)} / n! else 0`. -/
theorem integral_genLaguerre_mul_genLaguerre_gammaMeasure_one {β : ℝ} (hβ : 0 < β) (n m : ℕ) :
    ∫ x, (genLaguerre β n).eval x * (genLaguerre β m).eval x ∂(gammaMeasure β 1) =
      if n = m then (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) else 0 := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hβ zero_lt_one]
  have hcongr :
      EqOn
        (fun x : ℝ ↦ (1 ^ β / Real.Gamma β * x ^ (β - 1) * Real.exp (-(1 * x))) •
          ((genLaguerre β n).eval x * (genLaguerre β m).eval x))
        (fun x : ℝ ↦ (1 / Real.Gamma β) *
          ((genLaguerre β n).eval x * (genLaguerre β m).eval x *
            (x ^ (β - 1) * Real.exp (-x))))
        (Ioi (0 : ℝ)) := by
    intro x _
    simp only [smul_eq_mul, Real.one_rpow, one_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Polynomial.integral_genLaguerre_mul (by linarith : -1 < β - 1) n m]
  split_ifs with hnm
  · subst hnm
    rw [show β - 1 + (n : ℝ) + 1 = β + (n : ℝ) by ring, ascPochhammer_eval_eq_Gamma_div_real hβ n]
    ring
  · ring

/-- **Orthonormality of normalized generalized Laguerre functions (`\label{ortL}`,
lines 501–502).** For `0 < β` and `n, m : ℕ`,
`∫ x, lₙ(x | β) * lₘ(x | β) ∂(gammaMeasure β 1) = if n = m then 1 else 0`. -/
theorem integral_normGenLaguerre_mul_normGenLaguerre_gammaMeasure_one
    {β : ℝ} (hβ : 0 < β) (n m : ℕ) :
    ∫ x, normGenLaguerre β n x * normGenLaguerre β m x ∂(gammaMeasure β 1) =
      if n = m then 1 else 0 := by
  simp_rw [normGenLaguerre_eq_neg_one_pow_mul_orthonormalLaguerrePoly hβ,
    mul_mul_mul_comm ((-1 : ℝ) ^ n)]
  rw [integral_const_mul,
    Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure hβ zero_lt_one n m]
  split_ifs with hnm
  · subst hnm
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  · ring

/-- Explicit `(0, ∞)` Lebesgue integral form of orthonormality against `gammaPDFReal β 1`
(`\label{ortL}`, lines 501–502). -/
theorem setIntegral_Ioi_normGenLaguerre_mul_normGenLaguerre_gammaPDFReal_one
    {β : ℝ} (hβ : 0 < β) (n m : ℕ) :
    ∫ x in Ioi (0 : ℝ),
        normGenLaguerre β n x * normGenLaguerre β m x * gammaPDFReal β 1 x =
      if n = m then 1 else 0 := by
  rw [← integral_normGenLaguerre_mul_normGenLaguerre_gammaMeasure_one hβ n m,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hβ zero_lt_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, smul_eq_mul, mul_comm]

end Papers.arxiv_2206_02201
