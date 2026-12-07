module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Imai, "Differential and Integral
   Calculus of Sequence", arXiv:2203.13676 (v4), https://arxiv.org/abs/2203.13676. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13676.Defs
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Combinatorics.Enumerative.DegenerateStirling
import PaperLib.Combinatorics.Enumerative.ExponentialBell
import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Sequence Duals of Factorials and Bell Numbers (`FactorialBell`)

Formalization of the introductory modular theorems (Wilson's theorem and Touchard's congruence)
and Section 9 (*Factorial and Bell number*) of Yusuke Imai, *Differential and Integral Calculus
of Sequence* (`arXiv:2203.13676v4`).

## Main declarations

* `Papers.arxiv_2203_13676.intro_Wilson`, `Papers.arxiv_2203_13676.intro_Wilson_iff`,
  `Papers.arxiv_2203_13676.intro_Wilson_one_degenerate`: Wilson's theorem, its biconditional
  characterization for `p ≠ 1`, and `ZMod 1` degeneracy at `p = 1`.
* `Papers.arxiv_2203_13676.intro_Bell`: Touchard's congruence for Bell numbers modulo a prime.
* `Papers.arxiv_2203_13676.seqDualFact`, `Papers.arxiv_2203_13676.hasSum_seqDualFact`,
  `Papers.arxiv_2203_13676.summable_seqDualFact`,
  `Papers.arxiv_2203_13676.seqDualFact_eq_two_mul_orderedBell`,
  `Papers.arxiv_2203_13676.seqDualFact_eq_two_mul_sum_stirlingSecond`,
  `Papers.arxiv_2203_13676.prop_factorial_Stirling_counterexample`,
  `Papers.arxiv_2203_13676.seqDualFact_values`: sequence dual of factorials, evaluation as
  twice the ordered Bell numbers, off-by-one shift erratum counterexample, and first ten terms.
* `Papers.arxiv_2203_13676.factorial_mul_stirlingSecond_mod_prime`,
  `Papers.arxiv_2203_13676.sum_factorial_mul_stirlingSecond_dvd_prime`,
  `Papers.arxiv_2203_13676.sum_factorial_mul_stirlingSecond_two_not_dvd`,
  `Papers.arxiv_2203_13676.seqDualFact_prime_dvd`,
  `Papers.arxiv_2203_13676.orderedBell_odd`,
  `Papers.arxiv_2203_13676.two_mul_orderedBell_twentyFour_dvd`,
  `Papers.arxiv_2203_13676.not_dvd_two_mul_orderedBell_of_four_dvd`,
  `Papers.arxiv_2203_13676.not_dvd_orderedBell_of_even`,
  `Papers.arxiv_2203_13676.two_dvd_two_mul_orderedBell_one`: sequence dual of Wilson's theorem,
  `p = 2` sum counterexample, and composite/even remarks.
* `Papers.arxiv_2203_13676.bell_recurrence_counterexample`,
  `Papers.arxiv_2203_13676.bell_eq_sum_choose_sub_one`, `Papers.arxiv_2203_13676.bell_values`,
  `Papers.arxiv_2203_13676.bell_eq_sum_stirlingSecond`,
  `Papers.arxiv_2203_13676.factorial_eq_sum_stirlingFirst`: Bell and factorial Stirling
  representations and repaired Bell recurrence.
* `Papers.arxiv_2203_13676.seqDualBell`, `Papers.arxiv_2203_13676.egf_seqDualBell`,
  `Papers.arxiv_2203_13676.egf_seqDualBell_eq`,
  `Papers.arxiv_2203_13676.seqDualBell_eq_sum_factorial_mul_choose_sq`,
  `Papers.arxiv_2203_13676.seqDualBell_values`,
  `Papers.arxiv_2203_13676.seqDualBell_hasSum_egf`, `Papers.arxiv_2203_13676.seqDualBell_rec`,
  `Papers.arxiv_2203_13676.seqDualBell_mod_self`,
  `Papers.arxiv_2203_13676.seqDualBell_succ_mod_self`,
  `Papers.arxiv_2203_13676.seqDualBell_succ_sub_one_mod_counterexample`,
  `Papers.arxiv_2203_13676.seqDualBell_mod_eq`: sequence dual of Bell numbers, formal and
  analytic EGFs, second-order recurrence, and modular periodicity.
-/

namespace Papers.arxiv_2203_13676

public section

open scoped Polynomial PowerSeries

/-! ### Introduction: Wilson's Theorem and Touchard's Congruence -/

/-- Wilson's theorem: for any prime `p`, `(p - 1)! ≡ -1` in `ZMod p`. -/
theorem intro_Wilson {p : ℕ} (hp : p.Prime) : ((p - 1).factorial : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.wilsons_lemma p

/-- Biconditional form of Wilson's theorem for `p ≠ 1`. -/
theorem intro_Wilson_iff {p : ℕ} (hp : p ≠ 1) : p.Prime ↔ ((p - 1).factorial : ZMod p) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one hp

/-- Degeneracy at `p = 1` in `ZMod 1`: `(1 - 1)! = -1` holds in the trivial ring `ZMod 1`
even though `1` is not prime (explaining why `intro_Wilson_iff` requires `p ≠ 1`). -/
theorem intro_Wilson_one_degenerate : (((1 - 1).factorial : ZMod 1) = -1) ∧ ¬ Nat.Prime 1 :=
  ⟨Subsingleton.elim _ _, Nat.not_prime_one⟩

private noncomputable def bellEval (p : ℕ) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  Polynomial.lsum fun m ↦ (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p).smulRight (m.bell : ZMod p)

private lemma bellEval_X_pow (p m : ℕ) :
    bellEval p ((Polynomial.X : (ZMod p)[X]) ^ m) = (m.bell : ZMod p) := by
  rw [bellEval, Polynomial.lsum_apply, ← one_mul ((Polynomial.X : (ZMod p)[X]) ^ m),
    ← Polynomial.C_1, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
  · simp
  · simp

private lemma bellEval_descPochhammer (p r : ℕ) :
    bellEval p (descPochhammer (ZMod p) r) = 1 := by
  have hinv := (Nat.stirling_inversion_iff (fun _ ↦ (1 : ℤ)) (fun n ↦ (n.bell : ℤ))).mp
    (fun n ↦ by simp [Nat.bell_eq_sum_stirlingSecond]) r
  have hcast : (∑ k ∈ Finset.range (r + 1),
      (Nat.signedStirlingFirst r k : ZMod p) * (k.bell : ZMod p)) = 1 := by
    have hz := congrArg (Int.cast (R := ZMod p)) hinv
    simpa [zsmul_eq_mul] using hz.symm
  rw [descPochhammer_eq_sum_C_signedStirlingFirst, map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcast
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, bellEval_X_pow, smul_eq_mul]

private lemma descPochhammer_eq_prod_range (R : Type*) [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ i ∈ Finset.range n, (Polynomial.X - (i : R[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammer_succ_right, Finset.prod_range_succ, ih]

private lemma descPochhammer_ZMod_prime {p : ℕ} (hp : p.Prime) :
    descPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hdeg : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow p
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hp1
  have hmonic : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    rw [Polynomial.degree_X]
    exact_mod_cast hp1
  have hroots : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots = Finset.univ.val := by
    have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [ZMod.card p] at h
  have hcard : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots.card =
      (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).natDegree := by
    rw [hroots, hdeg]
    simp
  have hprod : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]) =
      ∏ a : ZMod p, (Polynomial.X - Polynomial.C a) := by
    have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
    rw [hroots] at h
    exact h.symm
  rw [hprod, descPochhammer_eq_prod_range]
  refine Finset.prod_bij (fun i _ ↦ (i : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    have hval := congrArg ZMod.val hij
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hval
  · intro a _
    refine ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ?_⟩
    exact ZMod.natCast_zmod_val a
  · intro i _
    simp

private lemma descPochhammer_ZMod_add (p k : ℕ) :
    descPochhammer (ZMod p) p * descPochhammer (ZMod p) k = descPochhammer (ZMod p) (p + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ← mul_assoc, ih, ← Nat.add_assoc, descPochhammer_succ_right]
    have hcast : ((p + k : ℕ) : (ZMod p)[X]) = (k : (ZMod p)[X]) := by
      have hp0 : ((p : ZMod p)) = 0 := ZMod.natCast_self p
      rw [Nat.cast_add, show ((p : ℕ) : (ZMod p)[X]) = Polynomial.C (p : ZMod p) by simp,
        hp0, map_zero, zero_add]
    rw [hcast]

/-- Touchard's congruence: for any prime `p` and `n : ℕ`,
`Nat.bell (n + p) ≡ Nat.bell n + Nat.bell (n + 1) [MOD p]`. -/
theorem intro_Bell {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.bell (n + p) ≡ Nat.bell n + Nat.bell (n + 1) [MOD p] := by
  have hpoly : (Polynomial.X : (ZMod p)[X]) ^ (n + p) - Polynomial.X ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n k : ZMod p) • descPochhammer (ZMod p) (p + k) := by
    calc
      (Polynomial.X : (ZMod p)[X]) ^ (n + p) - Polynomial.X ^ (n + 1)
          = Polynomial.X ^ n * (Polynomial.X ^ p - Polynomial.X) := by
            rw [mul_sub, ← pow_add, pow_succ]
      _ = Polynomial.X ^ n * descPochhammer (ZMod p) p := by
            rw [descPochhammer_ZMod_prime hp]
      _ = (∑ k ∈ Finset.range (n + 1),
              (Nat.stirlingSecond n k : ZMod p) • descPochhammer (ZMod p) k) *
            descPochhammer (ZMod p) p := by
            rw [X_pow_eq_sum_stirlingSecond_descPochhammer]
      _ = ∑ k ∈ Finset.range (n + 1),
              (Nat.stirlingSecond n k : ZMod p) •
                (descPochhammer (ZMod p) p * descPochhammer (ZMod p) k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_mul_assoc, mul_comm (descPochhammer (ZMod p) k)]
      _ = ∑ k ∈ Finset.range (n + 1),
              (Nat.stirlingSecond n k : ZMod p) • descPochhammer (ZMod p) (p + k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [descPochhammer_ZMod_add]
  have hev := congrArg (bellEval p) hpoly
  rw [map_sub, bellEval_X_pow, bellEval_X_pow, map_sum] at hev
  have hrhs : (∑ k ∈ Finset.range (n + 1),
      bellEval p ((Nat.stirlingSecond n k : ZMod p) • descPochhammer (ZMod p) (p + k))) =
      (Nat.bell n : ZMod p) := by
    simp only [LinearMap.map_smul, bellEval_descPochhammer, smul_eq_mul, mul_one,
      Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  rw [hrhs] at hev
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  linear_combination hev

/-! ### Section 9.1: Sequence Dual of Factorials -/

/-- Sequence dual of the factorials: `seqDualFact n = ∑' k : ℕ, (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k`. -/
noncomputable def seqDualFact (n : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k

/-- Function-valued definitional unfolding of `seqDualFact`. -/
theorem seqDualFact_def :
    seqDualFact = fun n : ℕ ↦ ∑' k : ℕ, (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k := by
  rfl

/-- Pointwise evaluation of `seqDualFact`. -/
@[simp]
theorem seqDualFact_apply (n : ℕ) :
    seqDualFact n = ∑' k : ℕ, (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k := by
  rfl

/-- `HasSum` identity for `seqDualFact` in terms of `Nat.orderedBell`. -/
theorem hasSum_seqDualFact (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k) (2 * (Nat.orderedBell n : ℝ)) := by
  have h2 : |(2 : ℝ)⁻¹| < 1 := by norm_num
  have hs := Real.hasSum_degenerateDescFactorial_mul_pow (0 : ℝ) n h2
  have hfn : (fun k : ℕ ↦ degenerateDescFactorial (0 : ℝ) (k : ℝ) n * (2 : ℝ)⁻¹ ^ k) =
      fun k : ℕ ↦ (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k := by
    ext k
    rw [degenerateDescFactorial_zero_left]
  have hlim : (1 - (2 : ℝ)⁻¹)⁻¹ * degenerateFubiniPoly (0 : ℝ) ((2 : ℝ)⁻¹ / (1 - (2 : ℝ)⁻¹)) n =
      2 * (Nat.orderedBell n : ℝ) := by
    have hinv : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
    have hdiv : (2 : ℝ)⁻¹ / (1 - (2 : ℝ)⁻¹) = 1 := by norm_num
    rw [hinv, hdiv, degenerateFubiniPoly_zero_left, fubiniPoly_one_right]
  rw [hfn, hlim] at hs
  exact hs

/-- Summability of the defining series of `seqDualFact n`. -/
theorem summable_seqDualFact (n : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ n * (2 : ℝ)⁻¹ ^ k) :=
  (hasSum_seqDualFact n).summable

/-- Evaluation of `seqDualFact n` as `2 * Nat.orderedBell n`. -/
theorem seqDualFact_eq_two_mul_orderedBell (n : ℕ) :
    seqDualFact n = 2 * (Nat.orderedBell n : ℝ) :=
  (hasSum_seqDualFact n).tsum_eq

/-- Natural-number cast evaluation of `seqDualFact n`. -/
theorem seqDualFact_eq_natCast_two_mul_orderedBell (n : ℕ) :
    seqDualFact n = ((2 * Nat.orderedBell n : ℕ) : ℝ) := by
  rw [seqDualFact_eq_two_mul_orderedBell]
  push_cast
  rfl

/-- Repaired Stirling-transform identity for `seqDualFact`:
`seqDualFact n = 2 * ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k * k.factorial : ℝ)`. -/
theorem seqDualFact_eq_two_mul_sum_stirlingSecond (n : ℕ) :
    seqDualFact n =
      2 * ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k * k.factorial : ℝ) := by
  rw [seqDualFact_eq_two_mul_orderedBell, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond,
    Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.mul_comm, Nat.cast_mul]

/-- Counterexample showing the shifted statement `shift 1 seqDualFact` fails at `n = 1`
(`6 ≠ 2`). -/
theorem prop_factorial_Stirling_counterexample :
    (shift 1 seqDualFact) 1 ≠
      2 * ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k * k.factorial : ℝ) := by
  rw [shift_apply, seqDualFact_eq_two_mul_orderedBell, Nat.orderedBell_two]
  simp [Finset.sum_range_succ, Nat.stirlingSecond_self]

/-- First ten values of `seqDualFact` (`n = 0, ..., 9`). -/
theorem seqDualFact_values :
    (List.ofFn fun i : Fin 10 ↦ seqDualFact i.1) =
      [2, 2, 6, 26, 150, 1082, 9366, 94586, 1091670, 14174522] := by
  have h0 : Nat.orderedBell 0 = 1 := Nat.orderedBell_zero
  have h1 : Nat.orderedBell 1 = 1 := Nat.orderedBell_one
  have h2 : Nat.orderedBell 2 = 3 := Nat.orderedBell_two
  have h3 : Nat.orderedBell 3 = 13 := Nat.orderedBell_three
  have h4 : Nat.orderedBell 4 = 75 := Nat.orderedBell_four
  have h5 : Nat.orderedBell 5 = 541 := by
    rw [Nat.orderedBell_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2, h3, h4]; decide
  have h6 : Nat.orderedBell 6 = 4683 := by
    rw [Nat.orderedBell_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2, h3, h4, h5]; decide
  have h7 : Nat.orderedBell 7 = 47293 := by
    rw [Nat.orderedBell_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4, h5, h6]; decide
  have h8 : Nat.orderedBell 8 = 545835 := by
    rw [Nat.orderedBell_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2, h3, h4, h5, h6, h7]; decide
  have h9 : Nat.orderedBell 9 = 7087261 := by
    rw [Nat.orderedBell_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]; decide
  simp_rw [seqDualFact_eq_two_mul_orderedBell]
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num

/-- Congruence lemma for the sequence dual of Wilson's theorem: for prime `p` and `1 ≤ k ≤ p - 1`,
`(k! * S(p - 1, k) : ZMod p) = -((-1 : ZMod p) ^ k)`. -/
theorem factorial_mul_stirlingSecond_mod_prime {p k : ℕ} (hp : p.Prime)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    ((k.factorial * Nat.stirlingSecond (p - 1) k : ℕ) : ZMod p) = -((-1 : ZMod p) ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  have halt := congrArg (Int.cast (R := ZMod p))
    (Nat.factorial_mul_stirlingSecond_eq_alternating_sum (p - 1) k)
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at halt
  rw [halt, Finset.sum_range_succ']
  have hp_sub : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hzero : (-1 : ZMod p) ^ (k - 0) * (k.choose 0 : ZMod p) * ((0 : ℕ) : ZMod p) ^ (p - 1) =
      0 := by
    simp [zero_pow hp_sub]
  rw [hzero, add_zero]
  have hfermat : ∀ j ∈ Finset.range k,
      (-1 : ZMod p) ^ (k - (j + 1)) * (k.choose (j + 1) : ZMod p) *
          ((j + 1 : ℕ) : ZMod p) ^ (p - 1) =
        (-1 : ZMod p) ^ (k - (j + 1)) * (k.choose (j + 1) : ZMod p) := by
    intro j hj
    have hj_lt : j + 1 < p := by have := Finset.mem_range.mp hj; omega
    have hj_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ j + 1 := (ZMod.natCast_eq_zero_iff (j + 1) p).mp h0
      exact absurd (Nat.le_of_dvd (Nat.succ_pos j) hdvd) (not_le_of_gt hj_lt)
    rw [ZMod.pow_card_sub_one_eq_one hj_ne, mul_one]
  rw [Finset.sum_congr rfl hfermat]
  have hbinom : (∑ j ∈ Finset.range (k + 1),
      (-1 : ZMod p) ^ (k - j) * (k.choose j : ZMod p)) = 0 := by
    have hpow := add_pow (1 : ZMod p) (-1 : ZMod p) k
    rw [add_neg_cancel, zero_pow (Nat.ne_of_gt hk1)] at hpow
    rw [hpow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, one_mul, mul_comm]
  rw [Finset.sum_range_succ'] at hbinom
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbinom
  exact eq_neg_of_add_eq_zero_left hbinom

private lemma sum_Icc_neg_one_pow_even (R : Type*) [Ring R] (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : R) ^ k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1), ih, zero_add]
    have h1 : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have h2 : (-1 : R) ^ (2 * m + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
    rw [h1, h2, neg_add_cancel]

/-- For every odd prime `p`, `p` divides `∑ k ∈ Finset.Icc 1 (p - 1), k! * S(p - 1, k)`. -/
theorem sum_factorial_mul_stirlingSecond_dvd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    p ∣ ∑ k ∈ Finset.Icc 1 (p - 1), k.factorial * Nat.stirlingSecond (p - 1) k := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have hterm : ∑ k ∈ Finset.Icc 1 (p - 1),
        ((k.factorial * Nat.stirlingSecond (p - 1) k : ℕ) : ZMod p) =
      ∑ k ∈ Finset.Icc 1 (p - 1), -((-1 : ZMod p) ^ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    exact factorial_mul_stirlingSecond_mod_prime hp hk1 hkp
  rw [hterm, Finset.sum_neg_distrib]
  obtain ⟨m, rfl⟩ := hodd
  have hsub : 2 * m + 1 - 1 = 2 * m := Nat.add_sub_cancel _ 1
  rw [hsub, sum_Icc_neg_one_pow_even, neg_zero]

/-- Counterexample at `p = 2`: `∑ k ∈ Finset.Icc 1 (2 - 1), k! * S(2 - 1, k) = 1`, which is not
divisible by `2` (explaining why `sum_factorial_mul_stirlingSecond_dvd_prime` assumes `Odd p`,
even though `2 ∣ 2 * Nat.orderedBell 1` still holds in `seqDualFact_prime_dvd`). -/
theorem sum_factorial_mul_stirlingSecond_two_not_dvd :
    ¬ (2 ∣ ∑ k ∈ Finset.Icc 1 (2 - 1), k.factorial * Nat.stirlingSecond (2 - 1) k) := by
  decide

/-- Sequence dual of Wilson's theorem: if `n + 1` is prime, then `n + 1` divides
`2 * Nat.orderedBell n`. -/
theorem seqDualFact_prime_dvd {n : ℕ} (hp : (n + 1).Prime) :
    (n + 1) ∣ 2 * Nat.orderedBell n := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · have : n = 0 := by omega
    subst this
    exact absurd hp Nat.not_prime_one
  · exact dvd_mul_right 2 (Nat.orderedBell 1)
  · have hodd : Odd (n + 1) := hp.odd_of_ne_two (by omega)
    have h0 : n.stirlingSecond 0 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      exact Nat.stirlingSecond_succ_zero m
    have hsum : Nat.orderedBell n =
        ∑ k ∈ Finset.Icc 1 ((n + 1) - 1), k.factorial * Nat.stirlingSecond ((n + 1) - 1) k := by
      rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Finset.sum_range_succ', h0, mul_zero,
        add_zero, Nat.add_sub_cancel]
      refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro k hk
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_range.mpr (by omega)
      · intro _ _; omega
      · intro k hk; obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk; omega
      · intro _ _; rfl
    rw [hsum]
    exact dvd_mul_of_dvd_right (sum_factorial_mul_stirlingSecond_dvd_prime hp hodd) 2

/-- Analytic form of `seqDualFact_prime_dvd`: when `n + 1` is prime, `seqDualFact n` is an
integer multiple of `n + 1` in `ℝ`. -/
theorem seqDualFact_prime_exists_mul {n : ℕ} (hp : (n + 1).Prime) :
    ∃ m : ℕ, seqDualFact n = (((n + 1) * m : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := seqDualFact_prime_dvd hp
  exact ⟨m, by rw [seqDualFact_eq_natCast_two_mul_orderedBell, hm]⟩

/-- Every ordered Bell number is odd. -/
theorem orderedBell_odd (n : ℕ) : Odd (Nat.orderedBell n) := by
  cases n with
  | zero =>
    rw [Nat.orderedBell_zero]
    exact odd_one
  | succ m =>
    rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Finset.sum_range_succ',
      Nat.stirlingSecond_succ_zero, mul_zero, add_zero, Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.factorial_one, Nat.stirlingSecond_one_right, mul_one]
    have heven : Even (∑ k ∈ Finset.range m,
        (k + 1 + 1).factorial * (m + 1).stirlingSecond (k + 1 + 1)) := by
      refine Finset.sum_induction _ (fun a ↦ Even a) (fun _ _ ↦ Even.add) Even.zero fun x _ ↦ ?_
      refine Even.mul_right (even_iff_two_dvd.mpr ?_) _
      exact Nat.dvd_factorial (by omega) (by omega)
    exact heven.add_odd odd_one

/-- Composite divisibility example: `25 ∣ 2 * Nat.orderedBell 24`. -/
theorem two_mul_orderedBell_twentyFour_dvd : 25 ∣ 2 * Nat.orderedBell 24 := by
  suffices h : 25 ∣ Nat.orderedBell 24 from dvd_mul_of_dvd_right h 2
  rw [← ZMod.natCast_eq_zero_iff, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond,
    show 24 + 1 = 10 + 15 by rfl, Finset.sum_range_add, Nat.cast_add]
  have htail : ((∑ x ∈ Finset.range 15,
      (10 + x).factorial * (24 : ℕ).stirlingSecond (10 + x) : ℕ) : ZMod 25) = 0 := by
    rw [Nat.cast_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h10 : ((10 : ℕ).factorial : ZMod 25) = 0 := by decide
    have hdvd : (10 : ℕ).factorial ∣ (10 + x).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have h0 : ((10 + x).factorial : ZMod 25) = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, h10, zero_mul]
    rw [Nat.cast_mul, h0, zero_mul]
  have hhead : ((∑ k ∈ Finset.range 10, k.factorial * (24 : ℕ).stirlingSecond k : ℕ) : ZMod 25) =
      0 := by
    rw [Nat.cast_sum]
    have hcast : ∀ k ∈ Finset.range 10,
        ((k.factorial * (24 : ℕ).stirlingSecond k : ℕ) : ZMod 25) =
          ∑ i ∈ Finset.range (k + 1),
            (-1 : ZMod 25) ^ (k - i) * (k.choose i : ZMod 25) * (i : ZMod 25) ^ 24 := by
      intro k _
      have halt := congrArg (Int.cast (R := ZMod 25))
        (Nat.factorial_mul_stirlingSecond_eq_alternating_sum 24 k)
      simpa using halt
    rw [Finset.sum_congr rfl hcast]
    decide
  rw [hhead, htail, add_zero]

/-- For every multiple `m` of `4`, `m` does not divide `2 * Nat.orderedBell (m - 1)`. -/
theorem not_dvd_two_mul_orderedBell_of_four_dvd {m : ℕ} (hm : 4 ∣ m) :
    ¬ m ∣ 2 * Nat.orderedBell (m - 1) := by
  intro hdvd
  have h4 : 4 ∣ 2 * Nat.orderedBell (m - 1) := hm.trans hdvd
  have h2 : 2 ∣ Nat.orderedBell (m - 1) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl] at h4
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h4
  exact (Nat.not_even_iff_odd.mpr (orderedBell_odd (m - 1))) (even_iff_two_dvd.mpr h2)

/-- For every even natural number `m`, `m` does not divide `Nat.orderedBell (m - 1)`
(the underlying reason noted in the remark for why `m ∣ ∑ k, k! * S(m - 1, k)` fails). -/
theorem not_dvd_orderedBell_of_even {m : ℕ} (hm : Even m) :
    ¬ m ∣ Nat.orderedBell (m - 1) := by
  intro hdvd
  exact (Nat.not_even_iff_odd.mpr (orderedBell_odd (m - 1)))
    (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hm).trans hdvd))

/-- Notice that at the even prime `m = 2`, `2` does divide `seqDualFact 1 = 2 * Nat.orderedBell 1`
(a caveat to the remark at `m = 2`). -/
theorem two_dvd_two_mul_orderedBell_one : 2 ∣ 2 * Nat.orderedBell 1 :=
  dvd_mul_right 2 _

/-! ### Section 9.2: Bell Numbers and Sequence Dual of Bell Numbers -/

private lemma bell_two_eq : Nat.bell 2 = 2 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.bell_zero, Nat.bell_one]

/-- Counterexample showing `B_n = ∑_{k=0}^{n-1} C(n, k) B_k` fails at `n = 2` (`2 ≠ 3`). -/
theorem bell_recurrence_counterexample :
    Nat.bell 2 ≠ ∑ k ∈ Finset.range 2, Nat.choose 2 k * Nat.bell k := by
  rw [bell_two_eq, Finset.sum_range_succ, Finset.sum_range_one, Nat.bell_zero, Nat.bell_one]
  decide

/-- Repaired recurrence for Bell numbers (`1 ≤ n`):
`Nat.bell n = ∑ k ∈ Finset.range n, (n - 1).choose k * Nat.bell k`. -/
theorem bell_eq_sum_choose_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.bell n = ∑ k ∈ Finset.range n, (n - 1).choose k * Nat.bell k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_nbij' (fun k ↦ m - k) (fun k ↦ m - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro k hk; have := Finset.mem_range.mp hk; omega
  · intro k hk; have := Finset.mem_range.mp hk; omega
  · intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hkm]

/-- First ten Bell numbers (`n = 0, ..., 9`). -/
theorem bell_values :
    (List.ofFn fun i : Fin 10 ↦ Nat.bell i.1) = [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147] := by
  have hb : ∀ n, Nat.bell (n + 1) = ∑ i ∈ Finset.range (n + 1), n.choose i * (n - i).bell :=
    fun n ↦ by rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  have h0 : Nat.bell 0 = 1 := Nat.bell_zero
  have h1 : Nat.bell 1 = 1 := Nat.bell_one
  have h2 : Nat.bell 2 = 2 := bell_two_eq
  have h3 : Nat.bell 3 = 5 := by
    rw [hb 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    decide
  have h4 : Nat.bell 4 = 15 := by
    rw [hb 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2, h3]
    decide
  have h5 : Nat.bell 5 = 52 := by
    rw [hb 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4]
    decide
  have h6 : Nat.bell 6 = 203 := by
    rw [hb 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4, h5]
    decide
  have h7 : Nat.bell 7 = 877 := by
    rw [hb 6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2, h3, h4, h5, h6]
    decide
  have h8 : Nat.bell 8 = 4140 := by
    rw [hb 7, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2, h3, h4, h5, h6, h7]
    decide
  have h9 : Nat.bell 9 = 21147 := by
    rw [hb 8, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4, h5, h6, h7, h8]
    decide
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Bell number expressed as the row sum of Stirling numbers of the second kind. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k :=
  Nat.bell_eq_sum_stirlingSecond n

/-- Factorial expressed as the row sum of unsigned Stirling numbers of the first kind. -/
theorem factorial_eq_sum_stirlingFirst (n : ℕ) :
    n.factorial = ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k :=
  (Nat.sum_stirlingFirst n).symm

/-- Sequence dual of the Bell numbers:
`seqDualBell n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k * Nat.bell (k + 1)`. -/
def seqDualBell (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k * Nat.bell (k + 1)

/-- Function-valued definitional unfolding of `seqDualBell`. -/
theorem seqDualBell_def :
    seqDualBell = fun n : ℕ ↦
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k * Nat.bell (k + 1) := by
  rfl

/-- Pointwise evaluation of `seqDualBell`. -/
@[simp]
theorem seqDualBell_apply (n : ℕ) :
    seqDualBell n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k * Nat.bell (k + 1) := by
  rfl

/-- Formal exponential generating series of `seqDualBell` in `ℚ⟦X⟧`. -/
noncomputable def egf_seqDualBell : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (seqDualBell n : ℚ) / (n.factorial : ℚ)

/-- Definitional unfolding of `egf_seqDualBell`. -/
theorem egf_seqDualBell_def :
    egf_seqDualBell = PowerSeries.mk fun n ↦ (seqDualBell n : ℚ) / (n.factorial : ℚ) := by
  rfl

/-- Coefficient of `X^n` in `egf_seqDualBell`. -/
@[simp]
theorem coeff_egf_seqDualBell (n : ℕ) :
    PowerSeries.coeff n egf_seqDualBell = (seqDualBell n : ℚ) / (n.factorial : ℚ) := by
  rw [egf_seqDualBell_def, PowerSeries.coeff_mk]

private lemma inv_one_sub_X_eq :
    (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ = (PowerSeries.invOneSubPow ℚ 1).val := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  have h := (PowerSeries.invOneSubPow ℚ 1).val_inv
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h

/-- Formal exponential generating series identity:
`egf_seqDualBell = (1 - X)⁻¹ * (PowerSeries.exp ℚ).subst (X * (1 - X)⁻¹)`. -/
theorem egf_seqDualBell_eq :
    egf_seqDualBell =
      (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ *
        (PowerSeries.exp ℚ).subst (PowerSeries.X * (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹) := by
  let L : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ * (1 : ℚ) ^ n
  have hL_cc : PowerSeries.constantCoeff L = 0 := by simp [L]
  have hL_subst : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL_cc
  have hL_exp : (PowerSeries.exp ℚ).subst L = (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ := by
    rw [eq_comm, PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    simpa [L, nsmul_eq_mul] using PowerSeries.subst_exp_mul_one_sub_C_mul_X (1 : ℚ)
  have hL_pow : ∀ k : ℕ, L ^ k = (k.factorial : ℚ) •
      PowerSeries.mk fun n ↦ (Nat.stirlingFirst n k : ℚ) / (n.factorial : ℚ) := by
    intro k
    have hL_res : L = -(PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)) := by
      ext n
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hL_cc, map_neg,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
        simp
      | succ n =>
        simp only [L, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_rescale,
          PowerSeries.coeff_log, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hsq : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hpow :
            -((-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (n + 1 + 1) / ((n : ℚ) + 1))) =
              ((n : ℚ) + 1)⁻¹ := by
          rw [pow_succ (-1 : ℚ) (n + 1)]
          calc
            -((-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ (n + 1) * -1 / ((n : ℚ) + 1)))
                = ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1)) / ((n : ℚ) + 1) := by ring
            _ = ((n : ℚ) + 1)⁻¹ := by rw [hsq, one_div]
        simpa [Nat.cast_add_one] using hpow.symm
    have hneg : ((-1 : ℚ⟦X⟧) ^ k) = PowerSeries.C ((-1 : ℚ) ^ k) := by
      rw [map_pow, map_neg, map_one]
    have hfac : PowerSeries.rescale (-1 : ℚ) (PowerSeries.C (k.factorial : ℚ)) =
        PowerSeries.C (k.factorial : ℚ) := by
      ext m
      simp
    rw [hL_res, neg_pow, ← map_pow, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
      PowerSeries.smul_eq_C_mul, map_mul, hfac, hneg]
    ext n
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_stirlingFirstPow, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_mk, eq_ratCast, Rat.cast_id]
    by_cases hkn : k ≤ n
    · rw [Nat.signedStirlingFirst_def]
      push_cast
      have hsign : (-1 : ℚ) ^ k * ((-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n - k) * (n.stirlingFirst k : ℚ))) =
          (n.stirlingFirst k : ℚ) := by
        have hadd : (-1 : ℚ) ^ k * ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k)) = 1 := by
          rw [← pow_add, ← pow_add, show k + (n + (n - k)) = 2 * n by omega, pow_mul]
          norm_num
        linear_combination (n.stirlingFirst k : ℚ) * hadd
      calc
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) * ((-1 : ℚ) ^ n *
            (((-1 : ℚ) ^ (n - k) * (n.stirlingFirst k : ℚ)) / (n.factorial : ℚ))))
            = (k.factorial : ℚ) *
                ((-1 : ℚ) ^ k * ((-1 : ℚ) ^ n * ((-1 : ℚ) ^ (n - k) * (n.stirlingFirst k : ℚ)))) /
                (n.factorial : ℚ) := by ring
        _ = (k.factorial : ℚ) * ((n.stirlingFirst k : ℚ) / (n.factorial : ℚ)) := by
            rw [hsign]; ring
    · have hlt : n < k := by omega
      simp [Nat.stirlingFirst_eq_zero_of_lt hlt, Nat.signedStirlingFirst_eq_zero_of_lt hlt]
  let B0 : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (Nat.bell n : ℚ) / (n.factorial : ℚ)
  let B1 : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (Nat.bell (n + 1) : ℚ) / (n.factorial : ℚ)
  have hB0_eq : B0 = (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
    have hexp1 : PowerSeries.expGenSeries (fun _ ↦ (1 : ℚ)) = PowerSeries.exp ℚ - 1 := by
      ext m
      cases m with
      | zero => simp [PowerSeries.constantCoeff_exp]
      | succ m => simp
    have hcb : PowerSeries.completeBellSeries (fun _ ↦ (1 : ℚ)) = B0 := by
      ext n
      rw [PowerSeries.coeff_completeBellSeries,
        Combinatorics.completeBellPoly_const_eq_touchardBellPoly,
        Combinatorics.touchardBellPoly_def]
      simp [B0, Nat.bell_eq_sum_stirlingSecond, div_eq_inv_mul]
    rw [← hcb, ← PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, hexp1]
  have hB1_deriv : PowerSeries.derivative (R := ℚ) B0 = B1 := by
    ext n
    rw [PowerSeries.coeff_derivative]
    simp only [B0, B1, PowerSeries.coeff_mk, Nat.factorial_succ]
    push_cast
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hn1]
  have hB1_eq : B1 = (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) * PowerSeries.exp ℚ := by
    rw [← hB1_deriv, hB0_eq, PowerSeries.derivative_subst PowerSeries.HasSubst.exp_sub_one,
      PowerSeries.derivative_exp, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one,
      sub_zero]
  have hsub_L : egf_seqDualBell = B1.subst L := by
    ext n
    rw [coeff_egf_seqDualBell, PowerSeries.coeff_subst_eq_sum_range _ hL_cc n, seqDualBell_apply,
      Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [B1, PowerSeries.coeff_mk, hL_pow k, PowerSeries.coeff_smul, smul_eq_mul,
      Nat.cast_mul]
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk0]
  rw [hsub_L, hB1_eq, PowerSeries.subst_mul hL_subst,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hL_subst,
    PowerSeries.subst_sub hL_subst, PowerSeries.subst_one, hL_exp]
  have hinv_sub : (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ - 1 =
      PowerSeries.X * (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ := by
    have hmul : (1 - PowerSeries.X : ℚ⟦X⟧) * (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    linear_combination hmul
  rw [hinv_sub, mul_comm]

/-- Explicit binomial-factorial formula for `seqDualBell`:
`seqDualBell n = ∑ k ∈ Finset.range (n + 1), k.factorial * (n.choose k) ^ 2`. -/
theorem seqDualBell_eq_sum_factorial_mul_choose_sq (n : ℕ) :
    seqDualBell n = ∑ k ∈ Finset.range (n + 1), k.factorial * (n.choose k) ^ 2 := by
  have hcoeff := congrArg (PowerSeries.coeff n) egf_seqDualBell_eq
  rw [coeff_egf_seqDualBell] at hcoeff
  let u : ℚ⟦X⟧ := (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹
  have hu_cc : PowerSeries.constantCoeff (PowerSeries.X * u) = 0 := by simp [u]
  have hprod_coeff : PowerSeries.coeff n (u * (PowerSeries.exp ℚ).subst (PowerSeries.X * u)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) / (k.factorial : ℚ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i u *
        PowerSeries.coeff j ((PowerSeries.exp ℚ).subst (PowerSeries.X * u))) n]
    have hsub_term : ∀ p ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - p) u *
            PowerSeries.coeff p ((PowerSeries.exp ℚ).subst (PowerSeries.X * u)) =
          PowerSeries.coeff (n - p) u * ∑ k ∈ Finset.range (n + 1),
            (1 / (k.factorial : ℚ)) * PowerSeries.coeff p ((PowerSeries.X * u) ^ k) := by
      intro p hp
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [PowerSeries.coeff_subst_eq_sum_range _ hu_cc p]
      have heq :
          (∑ k ∈ Finset.range (p + 1),
              PowerSeries.coeff k (PowerSeries.exp ℚ) •
                PowerSeries.coeff p ((PowerSeries.X * u) ^ k)) =
            ∑ k ∈ Finset.range (p + 1),
              (1 / (k.factorial : ℚ)) * PowerSeries.coeff p ((PowerSeries.X * u) ^ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PowerSeries.coeff_exp, eq_ratCast, Rat.cast_id, smul_eq_mul, one_div]
      rw [heq]
      congr 1
      refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hpn 1)) fun k _ hkp ↦ ?_
      have hpk : p < k := by simp only [Finset.mem_range, not_lt] at hkp; omega
      have hpow0 : PowerSeries.coeff p ((PowerSeries.X * u) ^ k) = 0 := by
        rw [mul_pow, PowerSeries.coeff_X_pow_mul']
        simp [Nat.not_le_of_gt hpk]
      rw [hpow0, mul_zero]
    have hflip :
        (∑ p ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - p) u *
            PowerSeries.coeff p ((PowerSeries.exp ℚ).subst (PowerSeries.X * u))) =
          ∑ p ∈ Finset.range (n + 1),
            PowerSeries.coeff (n - p) u * ∑ k ∈ Finset.range (n + 1),
              (1 / (k.factorial : ℚ)) * PowerSeries.coeff p ((PowerSeries.X * u) ^ k) :=
      Finset.sum_congr rfl fun p hp ↦ hsub_term p hp
    have hswap :
        (∑ p ∈ Finset.range (n + 1),
          PowerSeries.coeff p u *
            PowerSeries.coeff (n - p) ((PowerSeries.exp ℚ).subst (PowerSeries.X * u))) =
          ∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℚ)) *
            PowerSeries.coeff n (u * (PowerSeries.X * u) ^ k) := by
      have hrev :
          (∑ p ∈ Finset.range (n + 1),
            PowerSeries.coeff p u *
              PowerSeries.coeff (n - p) ((PowerSeries.exp ℚ).subst (PowerSeries.X * u))) =
            ∑ p ∈ Finset.range (n + 1),
              PowerSeries.coeff (n - p) u *
                PowerSeries.coeff p ((PowerSeries.exp ℚ).subst (PowerSeries.X * u)) := by
        refine Finset.sum_nbij' (fun p ↦ n - p) (fun p ↦ n - p) ?_ ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
        · intro p hp; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
        · intro p hp; have := Finset.mem_range.mp hp; omega
        · intro p hp; have := Finset.mem_range.mp hp; omega
        · intro p hp
          have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [Nat.sub_sub_self hpn]
      rw [hrev, hflip]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i u * PowerSeries.coeff j ((PowerSeries.X * u) ^ k)) n]
      have hrev2 :
          (∑ p ∈ Finset.range (n + 1),
            PowerSeries.coeff p u * PowerSeries.coeff (n - p) ((PowerSeries.X * u) ^ k)) =
            ∑ p ∈ Finset.range (n + 1),
              PowerSeries.coeff (n - p) u * PowerSeries.coeff p ((PowerSeries.X * u) ^ k) := by
        refine Finset.sum_nbij' (fun p ↦ n - p) (fun p ↦ n - p) ?_ ?_ ?_ ?_ ?_
        · intro p hp; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
        · intro p hp; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
        · intro p hp; have := Finset.mem_range.mp hp; omega
        · intro p hp; have := Finset.mem_range.mp hp; omega
        · intro p hp
          have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [Nat.sub_sub_self hpn]
      rw [hrev2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : u * (PowerSeries.X * u) ^ k =
        PowerSeries.X ^ k * (PowerSeries.invOneSubPow ℚ (k + 1)).val := by
      rw [mul_pow, show u = (PowerSeries.invOneSubPow ℚ 1).val from inv_one_sub_X_eq,
        mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        show PowerSeries.invOneSubPow ℚ 1 * PowerSeries.invOneSubPow ℚ 1 ^ k =
          PowerSeries.invOneSubPow ℚ (k + 1) by
          rw [← pow_succ', PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
            PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one]]
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show k + (n - k) = n by omega, one_div, inv_mul_eq_div]
  rw [hprod_coeff] at hcoeff
  have hreflect : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) / (k.factorial : ℚ)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) / ((n - k).factorial : ℚ) := by
    refine Finset.sum_nbij' (fun k ↦ n - k) (fun k ↦ n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]
  rw [hreflect] at hcoeff
  have hmul := congrArg (fun x : ℚ ↦ (n.factorial : ℚ) * x) hcoeff
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_div_cancel₀ _ hn0, Finset.mul_sum] at hmul
  have hsum : (∑ k ∈ Finset.range (n + 1),
        (n.factorial : ℚ) * ((n.choose k : ℚ) / ((n - k).factorial : ℚ))) =
      ((∑ k ∈ Finset.range (n + 1), k.factorial * (n.choose k) ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [← hch]
    push_cast
    field_simp [hnk0]
  rw [hsum] at hmul
  exact_mod_cast hmul

/-- First ten values of `seqDualBell` (`n = 0, ..., 9`). -/
theorem seqDualBell_values :
    (List.ofFn fun i : Fin 10 ↦ seqDualBell i.1) =
      [1, 2, 7, 34, 209, 1546, 13327, 130922, 1441729, 17572114] := by
  simp_rw [seqDualBell_eq_sum_factorial_mul_choose_sq]
  decide

/-- Analytic exponential generating function for `seqDualBell` on `|α| < 1`:
`HasSum (fun n ↦ (seqDualBell n : ℝ) * α ^ n / n!) ((1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹))`. -/
theorem seqDualBell_hasSum_egf {α : ℝ} (hα : |α| < 1) :
    HasSum (fun n : ℕ ↦ (seqDualBell n : ℝ) * α ^ n / (n.factorial : ℝ))
      ((1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    (((p.1 + p.2).choose p.1 : ℝ) / (p.1.factorial : ℝ)) * α ^ (p.1 + p.2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    (((p.1 + p.2).choose p.1 : ℝ) / (p.1.factorial : ℝ)) * |α| ^ (p.1 + p.2)
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg α) _)
  have hf_col : ∀ j : ℕ, HasSum (fun m : ℕ ↦ f (j, m))
      ((1 - α)⁻¹ * ((α * (1 - α)⁻¹) ^ j / (j.factorial : ℝ))) := by
    intro j
    have hm := (Real.hasSum_choose_add_mul_pow j hα).mul_left (α ^ j / (j.factorial : ℝ))
    refine (hm.congr_fun fun m ↦ ?_).trans_eq (congrArg nhds ?_)
    · dsimp only [f]
      rw [Nat.add_comm j m, Nat.choose_symm_add, pow_add]
      ring
    · rw [pow_succ', mul_pow]
      ring
  have hg_col : ∀ j : ℕ, HasSum (fun m : ℕ ↦ g (j, m))
      ((1 - |α|)⁻¹ * ((|α| * (1 - |α|)⁻¹) ^ j / (j.factorial : ℝ))) := by
    intro j
    have hα_abs : |(|α|)| < 1 := by simpa using hα
    have hm :=
      (Real.hasSum_choose_add_mul_pow j hα_abs).mul_left (|α| ^ j / (j.factorial : ℝ))
    refine (hm.congr_fun fun m ↦ ?_).trans_eq (congrArg nhds ?_)
    · dsimp only [g]
      rw [Nat.add_comm j m, Nat.choose_symm_add, pow_add]
      ring
    · rw [pow_succ', mul_pow]
      ring
  have hg_outer : HasSum (fun j : ℕ ↦ ∑' m : ℕ, g (j, m))
      ((1 - |α|)⁻¹ * Real.exp (|α| * (1 - |α|)⁻¹)) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (|α| * (1 - |α|)⁻¹)).mul_left (1 - |α|)⁻¹
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun j ↦ (hg_col j).tsum_eq
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun j ↦ (hg_col j).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_outer : HasSum (fun j : ℕ ↦ ∑' m : ℕ, f (j, m))
      ((1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹)) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (α * (1 - α)⁻¹)).mul_left (1 - α)⁻¹
    rw [← Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun j ↦ (hf_col j).tsum_eq
  have hf_prod_hasSum : HasSum f ((1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹)) := by
    have hts : ∑' p : ℕ × ℕ, f p = (1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹) := by
      rw [hf_sum.tsum_prod]
      exact hf_outer.tsum_eq
    exact hts ▸ hf_sum.hasSum
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.2.1, p.1 - p.2.1)
      invFun := fun q ↦ ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
      left_inv := fun ⟨n, k⟩ ↦ by
        have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
        have h1 : k.1 + (n - k.1) = n := Nat.add_sub_cancel' hk
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun ⟨j, m⟩ ↦ by ext <;> dsimp only; omega }
  have hsig : HasSum (fun p : Σ n : ℕ, Fin (n + 1) ↦ f (e p))
      ((1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹)) :=
    (Equiv.hasSum_iff e).mpr hf_prod_hasSum
  have hfib : HasSum (fun n : ℕ ↦ ∑ k : Fin (n + 1), f (e ⟨n, k⟩))
      ((1 - α)⁻¹ * Real.exp (α * (1 - α)⁻¹)) :=
    hsig.sigma fun n ↦ hasSum_fintype _
  refine hfib.congr_fun fun n ↦ ?_
  rw [show (∑ k : Fin (n + 1), f (e ⟨n, k⟩)) = ∑ k : Fin (n + 1), f (k.1, n - k.1) from rfl,
    Fin.sum_univ_eq_sum_range (fun k ↦ f (k, n - k))]
  have hrew : (∑ k ∈ Finset.range (n + 1), f (k, n - k)) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) / ((n - k).factorial : ℝ)) * α ^ n := by
    refine Finset.sum_nbij' (fun k ↦ n - k) (fun k ↦ n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [Nat.add_sub_cancel' hkn, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  rw [hrew, seqDualBell_eq_sum_factorial_mul_choose_sq, Nat.cast_sum, Finset.sum_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp [hnk0, hn0]
  rw [← hch]
  ring

/-- Recurrence for `seqDualBell`:
`seqDualBell (n + 2) + (n + 1) ^ 2 * seqDualBell n = 2 * (n + 2) * seqDualBell (n + 1)`. -/
theorem seqDualBell_rec (n : ℕ) :
    seqDualBell (n + 2) + (n + 1) ^ 2 * seqDualBell n = 2 * (n + 2) * seqDualBell (n + 1) := by
  cases n with
  | zero =>
    simp_rw [seqDualBell_eq_sum_factorial_mul_choose_sq]
    decide
  | succ m =>
    let u : ℚ⟦X⟧ := (1 - PowerSeries.X : ℚ⟦X⟧)⁻¹
    let E : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst (PowerSeries.X * u)
    let F : ℚ⟦X⟧ := u * E
    have hu_mul : (1 - PowerSeries.X : ℚ⟦X⟧) * u = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    have hu_deriv : (1 - PowerSeries.X : ℚ⟦X⟧) * PowerSeries.derivative (R := ℚ) u = u := by
      have hd := congrArg (PowerSeries.derivative (R := ℚ)) hu_mul
      rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
        zero_sub] at hd
      simp only [smul_eq_mul] at hd
      linear_combination hd
    have hXu_deriv : (1 - PowerSeries.X : ℚ⟦X⟧) *
        PowerSeries.derivative (R := ℚ) (PowerSeries.X * u) = u := by
      rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one]
      have h1 : (1 - PowerSeries.X : ℚ⟦X⟧) * (PowerSeries.X * PowerSeries.derivative u + u) =
          (1 - PowerSeries.X) * u +
            PowerSeries.X * ((1 - PowerSeries.X) * PowerSeries.derivative u) := by
        ring
      rw [h1, hu_mul, hu_deriv]
      linear_combination -hu_mul
    have hE_deriv : (1 - PowerSeries.X : ℚ⟦X⟧) * PowerSeries.derivative (R := ℚ) E = F := by
      have hsub : PowerSeries.HasSubst (PowerSeries.X * u) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
      dsimp only [E, F]
      rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
      calc
        (1 - PowerSeries.X) * ((PowerSeries.exp ℚ).subst (PowerSeries.X * u) *
            PowerSeries.derivative (PowerSeries.X * u))
            = (PowerSeries.exp ℚ).subst (PowerSeries.X * u) *
                ((1 - PowerSeries.X) * PowerSeries.derivative (PowerSeries.X * u)) := by ring
        _ = (PowerSeries.exp ℚ).subst (PowerSeries.X * u) * u := by rw [hXu_deriv]
        _ = u * (PowerSeries.exp ℚ).subst (PowerSeries.X * u) := mul_comm _ _
    have hode : (1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 * PowerSeries.derivative (R := ℚ) F =
        (2 - PowerSeries.X : ℚ⟦X⟧) * F := by
      have hF : PowerSeries.derivative (R := ℚ) F =
          PowerSeries.derivative u * E + u * PowerSeries.derivative E := by
        dsimp only [F]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm E, add_comm]
      calc
        (1 - PowerSeries.X) ^ 2 * PowerSeries.derivative F
            = (1 - PowerSeries.X) * ((1 - PowerSeries.X) * PowerSeries.derivative u) * E +
                ((1 - PowerSeries.X) * u) * ((1 - PowerSeries.X) * PowerSeries.derivative E) := by
              rw [hF]; ring
        _ = (1 - PowerSeries.X) * u * E + 1 * F := by rw [hu_deriv, hu_mul, hE_deriv]
        _ = (1 - PowerSeries.X) * F + F := by simp [F, mul_assoc]
        _ = (2 - PowerSeries.X) * F := by ring
    have hF_eq : F = egf_seqDualBell := egf_seqDualBell_eq.symm
    rw [hF_eq] at hode
    have hcoeff := congrArg (PowerSeries.coeff (m + 2)) hode
    have hlhs : PowerSeries.coeff (m + 2)
          ((1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 * PowerSeries.derivative (R := ℚ) egf_seqDualBell) =
        PowerSeries.coeff (m + 2) (PowerSeries.derivative (R := ℚ) egf_seqDualBell) -
          2 * PowerSeries.coeff (m + 1) (PowerSeries.derivative (R := ℚ) egf_seqDualBell) +
          PowerSeries.coeff m (PowerSeries.derivative (R := ℚ) egf_seqDualBell) := by
      have hsq : (1 - PowerSeries.X : ℚ⟦X⟧) ^ 2 =
          1 - PowerSeries.C (2 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 := by
        rw [map_ofNat (PowerSeries.C (R := ℚ)) 2]
        ring
      rw [hsq, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
      simp [show (2 : ℕ) ≤ m + 2 by omega]
    have hrhs : PowerSeries.coeff (m + 2) ((2 - PowerSeries.X : ℚ⟦X⟧) * egf_seqDualBell) =
        2 * PowerSeries.coeff (m + 2) egf_seqDualBell -
          PowerSeries.coeff (m + 1) egf_seqDualBell := by
      rw [sub_mul, map_sub, ← map_ofNat (PowerSeries.C (R := ℚ)) 2, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul]
    rw [hlhs, hrhs] at hcoeff
    have hd : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative (R := ℚ) egf_seqDualBell) =
        (seqDualBell (k + 1) : ℚ) / (k.factorial : ℚ) := fun k ↦ by
      rw [PowerSeries.coeff_derivative, coeff_egf_seqDualBell, Nat.factorial_succ]
      push_cast
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hk1]
    rw [hd (m + 2), hd (m + 1), hd m, coeff_egf_seqDualBell, coeff_egf_seqDualBell] at hcoeff
    have hm_mul := congrArg (fun x : ℚ ↦ ((m + 2).factorial : ℚ) * x) hcoeff
    have hfac1 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ (m + 1)]; push_cast; ring
    have hfac2 : ((m + 2).factorial : ℚ) =
        ((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hm2 : ((m + 2).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
    have hnat_eq : ((seqDualBell (m + 1 + 2) + (m + 1 + 1) ^ 2 * seqDualBell (m + 1) : ℕ) : ℚ) =
        ((2 * (m + 1 + 2) * seqDualBell (m + 1 + 1) : ℕ) : ℚ) := by
      rw [mul_sub, mul_add, mul_sub] at hm_mul
      have h1 : ((m + 2).factorial : ℚ) * ((seqDualBell (m + 3) : ℚ) / ((m + 2).factorial : ℚ)) =
          (seqDualBell (m + 3) : ℚ) := by field_simp [hm2]
      have h2 : ((m + 2).factorial : ℚ) *
            (2 * ((seqDualBell (m + 2) : ℚ) / ((m + 1).factorial : ℚ))) =
          2 * ((m : ℚ) + 2) * (seqDualBell (m + 2) : ℚ) := by
        rw [hfac1]; field_simp [hm1]
      have h3 : ((m + 2).factorial : ℚ) * ((seqDualBell (m + 1) : ℚ) / (m.factorial : ℚ)) =
          ((m : ℚ) + 2) * ((m : ℚ) + 1) * (seqDualBell (m + 1) : ℚ) := by
        rw [hfac2]; field_simp [hm0]
      have h4 : ((m + 2).factorial : ℚ) *
            (2 * ((seqDualBell (m + 2) : ℚ) / ((m + 2).factorial : ℚ))) =
          2 * (seqDualBell (m + 2) : ℚ) := by field_simp [hm2]
      have h5 : ((m + 2).factorial : ℚ) * ((seqDualBell (m + 1) : ℚ) / ((m + 1).factorial : ℚ)) =
          ((m : ℚ) + 2) * (seqDualBell (m + 1) : ℚ) := by
        rw [hfac1]; field_simp [hm1]
      rw [h1, h2, h3, h4, h5] at hm_mul
      push_cast
      linarith
    exact_mod_cast hnat_eq

/-- Base congruence `seqDualBell m ≡ 1 [MOD m]`. -/
theorem seqDualBell_mod_self (m : ℕ) : seqDualBell m ≡ 1 [MOD m] := by
  cases m with
  | zero =>
    rw [seqDualBell_eq_sum_factorial_mul_choose_sq]
    decide
  | succ m =>
    rw [← ZMod.natCast_eq_natCast_iff, seqDualBell_eq_sum_factorial_mul_choose_sq,
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.factorial_zero, one_mul, one_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_sum]
    have hzero : (∑ k ∈ Finset.range (m + 1),
        (((k + 1).factorial * ((m + 1).choose (k + 1)) ^ 2 : ℕ) : ZMod (m + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hdvd : (m + 1) ∣ (k + 1).factorial * ((m + 1).choose (k + 1)) ^ 2 := by
        have hch : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
          rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
        refine ⟨k.factorial * m.choose k * (m + 1).choose (k + 1), ?_⟩
        calc
          (k + 1).factorial * ((m + 1).choose (k + 1)) ^ 2
              = k.factorial * ((k + 1) * (m + 1).choose (k + 1)) * (m + 1).choose (k + 1) := by
                rw [Nat.factorial_succ]; ring
          _ = k.factorial * ((m + 1) * m.choose k) * (m + 1).choose (k + 1) := by rw [hch]
          _ = (m + 1) * (k.factorial * m.choose k * (m + 1).choose (k + 1)) := by ring
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hzero, zero_add]

/-- Second base congruence `seqDualBell (m + 1) ≡ 2 [MOD m]`. -/
theorem seqDualBell_succ_mod_self (m : ℕ) : seqDualBell (m + 1) ≡ 2 [MOD m] := by
  cases m with
  | zero =>
    rw [seqDualBell_eq_sum_factorial_mul_choose_sq]
    decide
  | succ m =>
    have hrec := congrArg (Nat.cast (R := ZMod (m + 1))) (seqDualBell_rec m)
    have hbase := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (seqDualBell_mod_self (m + 1))
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hrec ⊢
    have hm0 : ((m : ZMod (m + 1)) + 1) = 0 := by
      exact_mod_cast ZMod.natCast_self (m + 1)
    rw [hm0, zero_pow (by decide), zero_mul, add_zero, hbase, Nat.cast_one, mul_one] at hrec
    have hm2 : ((m : ZMod (m + 1)) + 2) = 1 := by
      calc
        ((m : ZMod (m + 1)) + 2) = ((m : ZMod (m + 1)) + 1) + 1 := by ring
        _ = 1 := by rw [hm0, zero_add]
    rw [hm2, mul_one] at hrec
    exact hrec

/-- Counterexample to the literal subtraction printed at `main.tex:2125`
($a_{m+1}\langle B_n\rangle - a_1\langle B_n\rangle \equiv 2 \pmod m$): at `m = 3`,
`seqDualBell 4 - seqDualBell 1 = 209 - 2 = 207 ≡ 0 ≢ 2 [MOD 3]`. -/
theorem seqDualBell_succ_sub_one_mod_counterexample :
    ¬ (seqDualBell (3 + 1) - seqDualBell 1 ≡ 2 [MOD 3]) := by
  rw [seqDualBell_eq_sum_factorial_mul_choose_sq, seqDualBell_eq_sum_factorial_mul_choose_sq]
  decide

/-- Sequence dual of modular periodicity of Bell numbers:
for all natural numbers `n` and `m`, `seqDualBell (n + m) ≡ seqDualBell n [MOD m]`. -/
theorem seqDualBell_mod_eq (n m : ℕ) : seqDualBell (n + m) ≡ seqDualBell n [MOD m] := by
  have hpair : ∀ k : ℕ,
      (seqDualBell (k + m) : ZMod m) = (seqDualBell k : ZMod m) ∧
        (seqDualBell (k + 1 + m) : ZMod m) = (seqDualBell (k + 1) : ZMod m) := by
    intro k
    induction k with
    | zero =>
      have h0 : (seqDualBell (0 + m) : ZMod m) = (seqDualBell 0 : ZMod m) := by
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (seqDualBell_mod_self m)
        have h00 : seqDualBell 0 = 1 := by
          rw [seqDualBell_eq_sum_factorial_mul_choose_sq]; decide
        rw [Nat.zero_add, h00]
        exact h1
      have h1 : (seqDualBell (0 + 1 + m) : ZMod m) = (seqDualBell (0 + 1) : ZMod m) := by
        have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (seqDualBell_succ_mod_self m)
        have h01 : seqDualBell 1 = 2 := by
          rw [seqDualBell_eq_sum_factorial_mul_choose_sq]; decide
        rw [Nat.zero_add, Nat.add_comm 1 m, h01]
        exact h2
      exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec1 := congrArg (Nat.cast (R := ZMod m)) (seqDualBell_rec k)
      have hrec2 := congrArg (Nat.cast (R := ZMod m)) (seqDualBell_rec (k + m))
      have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
        at hrec1 hrec2
      rw [show k + m + 2 = k + 2 + m by omega, show k + m + 1 = k + 1 + m by omega,
        hm0, add_zero, ih.1, ih.2] at hrec2
      rw [show k + 1 + 1 + m = k + 2 + m by omega, show k + 1 + 1 = k + 2 by omega]
      linear_combination hrec2 - hrec1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hpair n).1

end

end Papers.arxiv_2203_13676
