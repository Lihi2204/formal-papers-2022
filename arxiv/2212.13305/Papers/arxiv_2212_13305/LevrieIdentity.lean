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
import PaperLib.Analysis.SpecialFunctions.CentralBinom

/-!
# Levrie's Identity and Its Real-Parameter `₄F₃(-1)` Generalization

This module formalizes Section 3.1 of John M. Campbell, *"Applications of a class of
transformations of complex sequences"* (`arXiv:2212.13305`):

1. **Equation `\label{Levriegeneralization}`**: setting `a = 1 / 2` and `n = -1 / 2` in
   Theorem `\label{threereal}` yields the one-parameter hypergeometric evaluation
   `₄F₃[1/2, 1/2, 5/4, 3/2 - b; 1/4, 1, b; -1] = 2 * Γ(b) / (√π * Γ(b - 1/2))`
   for `3 / 4 < Re(b)` (conditional partial-sum convergence) and unconditionally (`HasSum` and
   `Hypergeometric.generalized`) for `5 / 4 < Re(b)`.
2. **Equation `\label{bPochhammerquotient}`**: for positive integers `b = k + 1` and `i : ℕ`,
   the Pochhammer quotient `(3/2 - b)_i / (b)_i` factors cleanly into
   `(-1)^k * ((2k)! / 2^k) / (∏_{j < k} (2i - (2j + 1)) * ∏_{j < k} (i + j + 1)) * C(2i, i) / 4^i`.
3. **Theorem `\label{theoremLevrie2010}`**: substituting `b = k + 1` into Equation
   `\label{Levriegeneralization}` and applying Equation `\label{bPochhammerquotient}` recovers
   Levrie's 2010 Ramanujan-like series family for all `k : ℕ` (conditionally convergent at `k = 0`,
   where it specializes to Ramanujan's formula `2 / π`, and unconditionally `HasSum`-convergent
   for all `1 ≤ k`).

## Main declarations

* `Papers.arxiv_2212_13305.levrie_generalization_complex`,
  `Papers.arxiv_2212_13305.levrie_generalization_real`: partial-sum forms of Equation
  `\label{Levriegeneralization}` for `3 / 4 < Re(b)` and `3 / 4 < b`.
* `Papers.arxiv_2212_13305.levrie_generalization_hasSum_complex`,
  `Papers.arxiv_2212_13305.levrie_generalization_generalized_complex`,
  `Papers.arxiv_2212_13305.levrie_generalization_hasSum_real`,
  `Papers.arxiv_2212_13305.levrie_generalization_generalized_real`: absolute-convergence
  (`HasSum` and `Hypergeometric.generalized`) forms for `5 / 4 < Re(b)` and `5 / 4 < b`.
* `Papers.arxiv_2212_13305.bPochhammerquotient_eq`,
  `Papers.arxiv_2212_13305.bPochhammerquotient_eq_of_one_le`: Equation
  `\label{bPochhammerquotient}` for `b = k + 1` and for `1 ≤ b`.
* `Papers.arxiv_2212_13305.levrie_generalizedCoeff_eq`: termwise rewriting of the `₄F₃(-1)`
  summand at `b = k + 1` into Levrie's summand.
* `Papers.arxiv_2212_13305.theorem_levrie2010`,
  `Papers.arxiv_2212_13305.theorem_levrie2010_hasSum`,
  `Papers.arxiv_2212_13305.theorem_levrie2010_tsum`,
  `Papers.arxiv_2212_13305.theorem_levrie2010_zero`: Theorem `\label{theoremLevrie2010}` for all
  `k : ℕ`, unconditional `HasSum`/`tsum` forms for `1 ≤ k`, and the `k = 0` Ramanujan limit.

## Source correspondence

Formalizes `ComplexV8.tex` (`arXiv:2212.13305`), Section 3.1:
Equation `\label{Levriegeneralization}`, Equation `\label{bPochhammerquotient}`, and
Theorem `\label{theoremLevrie2010}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology

/-! ### 1. Equation `\label{Levriegeneralization}` -/

private lemma generalizedCoeff_levrie_eq {K : Type*} [Field K] [CharZero K] (b : K) (i : ℕ) :
    Hypergeometric.generalizedCoeff
        ![(1 / 2 : K), -(-(1 / 2 : K)), (1 / 2 : K) / 2 + 1, (1 / 2 : K) - b + 1]
        ![b, (1 / 2 : K) / 2, 1 + (1 / 2 : K) + -(1 / 2 : K)] (-1 : K) i =
      Hypergeometric.generalizedCoeff
        ![(1 / 2 : K), 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : K) i := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show -(-(1 / 2 : K)) = 1 / 2 by ring,
    show (1 / 2 : K) / 2 + 1 = 5 / 4 by norm_num,
    show (1 / 2 : K) - b + 1 = 3 / 2 - b by ring,
    show (1 / 2 : K) / 2 = 1 / 4 by norm_num,
    show 1 + (1 / 2 : K) + -(1 / 2 : K) = 1 by ring]
  ring

private lemma levrie_rhs_complex_eq (b : ℂ) :
    Complex.Gamma ((1 / 2 : ℂ) + 1 + -(1 / 2 : ℂ)) * Complex.Gamma b /
        (Complex.Gamma ((1 / 2 : ℂ) + 1) * Complex.Gamma (b + -(1 / 2 : ℂ))) =
      2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2)) := by
  rw [show (1 / 2 : ℂ) + 1 + -(1 / 2 : ℂ) = 1 by ring, Complex.Gamma_one, one_mul,
    show b + -(1 / 2 : ℂ) = b - 1 / 2 by ring]
  have hg32 : Complex.Gamma ((1 / 2 : ℂ) + 1) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    push_cast; ring
  rw [hg32]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma levrie_rhs_real_eq (b : ℝ) :
    Real.Gamma ((1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) * Real.Gamma b /
        (Real.Gamma ((1 / 2 : ℝ) + 1) * Real.Gamma (b + -(1 / 2 : ℝ))) =
      2 * Real.Gamma b / (Real.sqrt Real.pi * Real.Gamma (b - 1 / 2)) := by
  rw [show (1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 1 by ring, Real.Gamma_one, one_mul,
    show b + -(1 / 2 : ℝ) = b - 1 / 2 by ring,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma levrie_nonres_complex {b : ℂ} (hb : (3 / 4 : ℝ) < b.re) :
    (∀ m : ℕ, b + (m : ℂ) ≠ 0) ∧
    (∀ m : ℕ, (1 / 2 : ℂ) / 2 + (m : ℂ) ≠ 0) ∧
    (∀ m : ℕ, 1 + (1 / 2 : ℂ) + -(1 / 2 : ℂ) + (m : ℂ) ≠ 0) := by
  refine ⟨fun m h ↦ ?_, fun m h ↦ ?_, fun m h ↦ ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma levrie_conv_re_eq (b : ℂ) :
    (2 * b - (1 / 2 : ℂ) + 2 * -(1 / 2 : ℂ)).re = 2 * b.re - 3 / 2 := by
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  ring

private lemma ascPochhammer_ofReal_levrie (x : ℝ) (i : ℕ) :
    (((ascPochhammer ℝ i).eval x : ℝ) : ℂ) = (ascPochhammer ℂ i).eval (x : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast; rfl

private lemma levrie_coeff_ofReal (b : ℝ) (i : ℕ) :
    Hypergeometric.generalizedCoeff
        ![(1 / 2 : ℂ), 1 / 2, 5 / 4, 3 / 2 - (b : ℂ)] ![1 / 4, 1, (b : ℂ)] (-1 : ℂ) i =
      ((Hypergeometric.generalizedCoeff
        ![(1 / 2 : ℝ), 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℝ) i : ℝ) : ℂ) := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  simp only [ascPochhammer_ofReal_levrie]
  push_cast; rfl

/-- **Equation `\label{Levriegeneralization}` (complex partial-sum form)**: setting `a = 1 / 2`
and `n = -1 / 2` in Theorem `\label{threereal}` gives, for `3 / 4 < b.re`,
`₄F₃[1/2, 1/2, 5/4, 3/2 - b; 1/4, 1, b; -1] = 2 * Γ(b) / (√π * Γ(b - 1/2))`. -/
theorem levrie_generalization_complex {b : ℂ} (hb : (3 / 4 : ℝ) < b.re) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ range N,
      Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℂ) i)
      atTop
      (𝓝 (2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2)))) := by
  obtain ⟨hb_ne, ha2_ne, han_ne⟩ := levrie_nonres_complex hb
  have hconv : 0 < (2 * b - (1 / 2 : ℂ) + 2 * -(1 / 2 : ℂ)).re := by
    rw [levrie_conv_re_eq]; linarith
  have h := theorem_threereal_complex hb_ne ha2_ne han_ne hconv
  rw [levrie_rhs_complex_eq] at h
  exact h.congr fun N ↦ sum_congr rfl fun i _ ↦ generalizedCoeff_levrie_eq b i

/-- **Equation `\label{Levriegeneralization}` (real partial-sum form)**: for real `b` with
`3 / 4 < b`, the partial sums of `₄F₃[1/2, 1/2, 5/4, 3/2 - b; 1/4, 1, b; -1]` converge to
`2 * Γ(b) / (√π * Γ(b - 1/2)) = 2 * (b - 1/2)_{1/2} / √π`. -/
theorem levrie_generalization_real {b : ℝ} (hb : (3 / 4 : ℝ) < b) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ range N,
      Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℝ) i)
      atTop
      (𝓝 (2 * Real.Gamma b / (Real.sqrt Real.pi * Real.Gamma (b - 1 / 2)))) := by
  have hb_ne : ∀ m : ℕ, b + (m : ℝ) ≠ 0 := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha2_ne : ∀ m : ℕ, (1 / 2 : ℝ) / 2 + (m : ℝ) ≠ 0 := fun m ↦ by positivity
  have han_ne : ∀ m : ℕ, 1 + (1 / 2 : ℝ) + -(1 / 2 : ℝ) + (m : ℝ) ≠ 0 := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := theorem_threereal_real hb_ne ha2_ne han_ne (by linarith)
  rw [levrie_rhs_real_eq] at h
  exact h.congr fun N ↦ sum_congr rfl fun i _ ↦ generalizedCoeff_levrie_eq b i

/-- **Equation `\label{Levriegeneralization}` (complex `HasSum` form)**: for `5 / 4 < b.re`,
the `₄F₃(-1)` series converges unconditionally to `2 * Γ(b) / (√π * Γ(b - 1/2))`. -/
theorem levrie_generalization_hasSum_complex {b : ℂ} (hb : (5 / 4 : ℝ) < b.re) :
    HasSum
      (Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℂ))
      (2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2))) := by
  obtain ⟨hb_ne, ha2_ne, han_ne⟩ := levrie_nonres_complex (b := b) (by linarith)
  have hconv : 1 < (2 * b - (1 / 2 : ℂ) + 2 * -(1 / 2 : ℂ)).re := by
    rw [levrie_conv_re_eq]; linarith
  have h := theorem_threereal_hasSum hb_ne ha2_ne han_ne hconv
  rw [levrie_rhs_complex_eq] at h
  exact h.congr_fun fun i ↦ (generalizedCoeff_levrie_eq b i).symm

/-- **Equation `\label{Levriegeneralization}` (complex `Hypergeometric.generalized` form)**: for
`5 / 4 < b.re`, `Hypergeometric.generalized ![1/2, 1/2, 5/4, 3/2 - b] ![1/4, 1, b] (-1)` equals
`2 * Γ(b) / (√π * Γ(b - 1/2))`. -/
theorem levrie_generalization_generalized_complex {b : ℂ} (hb : (5 / 4 : ℝ) < b.re) :
    Hypergeometric.generalized
        ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℂ) =
      2 * Complex.Gamma b / ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (b - 1 / 2)) := by
  rw [Hypergeometric.generalized_def]
  exact (levrie_generalization_hasSum_complex hb).tsum_eq

/-- **Equation `\label{Levriegeneralization}` (real `HasSum` form)**: for real `b` with
`5 / 4 < b`, the `₄F₃(-1)` series converges unconditionally to
`2 * Γ(b) / (√π * Γ(b - 1/2))`. -/
theorem levrie_generalization_hasSum_real {b : ℝ} (hb : (5 / 4 : ℝ) < b) :
    HasSum
      (Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℝ))
      (2 * Real.Gamma b / (Real.sqrt Real.pi * Real.Gamma (b - 1 / 2))) := by
  have hc := levrie_generalization_hasSum_complex (b := (b : ℂ)) (by simpa using hb)
  have hre := Complex.reCLM.hasSum hc
  have hlim :
      Complex.reCLM
        (2 * Complex.Gamma (b : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((b : ℂ) - 1 / 2))) =
        2 * Real.Gamma b / (Real.sqrt Real.pi * Real.Gamma (b - 1 / 2)) := by
    change (2 * Complex.Gamma (b : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((b : ℂ) - 1 / 2))).re = _
    rw [show (b : ℂ) - 1 / 2 = ((b - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    norm_cast
  rw [hlim] at hre
  exact hre.congr_fun fun i ↦ by
    change _ = (Hypergeometric.generalizedCoeff
      ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - (b : ℂ)] ![1 / 4, 1, (b : ℂ)] (-1 : ℂ) i).re
    rw [levrie_coeff_ofReal, Complex.ofReal_re]

/-- **Equation `\label{Levriegeneralization}` (real `Hypergeometric.generalized` form)**: for
real `b` with `5 / 4 < b`,
`Hypergeometric.generalized ![1/2, 1/2, 5/4, 3/2 - b] ![1/4, 1, b] (-1) =
  2 * Γ(b) / (√π * Γ(b - 1/2))`. -/
theorem levrie_generalization_generalized_real {b : ℝ} (hb : (5 / 4 : ℝ) < b) :
    Hypergeometric.generalized
        ![1 / 2, 1 / 2, 5 / 4, 3 / 2 - b] ![1 / 4, 1, b] (-1 : ℝ) =
      2 * Real.Gamma b / (Real.sqrt Real.pi * Real.Gamma (b - 1 / 2)) := by
  rw [Hypergeometric.generalized_def]
  exact (levrie_generalization_hasSum_real hb).tsum_eq

/-! ### 2. Equation `\label{bPochhammerquotient}` -/

private lemma odd_diff_ne_zero (i j : ℕ) : (2 * (i : ℝ) - (2 * (j : ℝ) + 1)) ≠ 0 := by
  have h : (2 * (i : ℤ) - (2 * (j : ℤ) + 1) : ℤ) ≠ 0 := by omega
  exact_mod_cast h

private lemma prod_odd_diff_ne_zero (k i : ℕ) :
    (∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ odd_diff_ne_zero i j

private lemma prod_shift_succ_ne_zero (k i : ℕ) :
    (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity

private lemma ascPochhammer_pos_of_pos {x : ℝ} (hx : 0 < x) (i : ℕ) :
    0 < (ascPochhammer ℝ i).eval x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) i])

private lemma prod_odd_diff_zero (k : ℕ) :
    (∏ j ∈ range k, (2 * ((0 : ℕ) : ℝ) - (2 * (j : ℝ) + 1))) =
      (-1 : ℝ) ^ k * ∏ j ∈ range k, (2 * (j : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ih, pow_succ]
    ring

private lemma prod_shift_succ_zero (k : ℕ) :
    (∏ j ∈ range k, (((0 : ℕ) : ℝ) + (j : ℝ) + 1)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    push_cast; ring

private lemma factorial_two_mul_div_two_pow (k : ℕ) :
    ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k =
      (∏ j ∈ range k, (2 * (j : ℝ) + 1)) * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, prod_range_succ, Nat.factorial_succ]
    push_cast
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [show ((2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))) /
          ((2 : ℝ) ^ k * 2) =
        ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k) by
      field_simp; ring]
    rw [ih]
    ring

private lemma prod_odd_diff_succ (k i : ℕ) :
    (2 * (i : ℝ) + 1 - 2 * (k : ℝ)) *
        (∏ j ∈ range k, (2 * ((i + 1 : ℕ) : ℝ) - (2 * (j : ℝ) + 1))) =
      (2 * (i : ℝ) + 1) * (∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ]
    push_cast
    calc
      (2 * (i : ℝ) + 1 - 2 * ((k : ℝ) + 1)) *
          ((∏ j ∈ range k, (2 * ((i : ℝ) + 1) - (2 * (j : ℝ) + 1))) *
            (2 * ((i : ℝ) + 1) - (2 * (k : ℝ) + 1)))
        = (2 * (i : ℝ) + 1 - 2 * ((k : ℝ) + 1)) *
            ((2 * (i : ℝ) + 1 - 2 * (k : ℝ)) *
              ∏ j ∈ range k, (2 * ((i + 1 : ℕ) : ℝ) - (2 * (j : ℝ) + 1))) := by
          push_cast; ring
      _ = (2 * (i : ℝ) + 1 - 2 * ((k : ℝ) + 1)) *
            ((2 * (i : ℝ) + 1) * ∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) := by
          rw [ih]
      _ = (2 * (i : ℝ) + 1) *
            ((∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
              (2 * (i : ℝ) - (2 * (k : ℝ) + 1))) := by
          ring

private lemma prod_shift_succ_succ (k i : ℕ) :
    ((i : ℝ) + 1) * (∏ j ∈ range k, (((i + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) =
      ((i : ℝ) + (k : ℝ) + 1) * (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ]
    push_cast
    calc
      ((i : ℝ) + 1) *
          ((∏ j ∈ range k, ((i : ℝ) + 1 + (j : ℝ) + 1)) * ((i : ℝ) + 1 + (k : ℝ) + 1))
        = (((i : ℝ) + 1) * ∏ j ∈ range k, (((i + 1 : ℕ) : ℝ) + (j : ℝ) + 1)) *
            ((i : ℝ) + (k : ℝ) + 2) := by
          push_cast; ring
      _ = (((i : ℝ) + (k : ℝ) + 1) * ∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)) *
            ((i : ℝ) + (k : ℝ) + 2) := by
          rw [ih]
      _ = ((i : ℝ) + ((k : ℝ) + 1) + 1) *
            ((∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)) * ((i : ℝ) + (k : ℝ) + 1)) := by
          ring

/-- **Equation `\label{bPochhammerquotient}` (`b = k + 1` form)**: for every `k i : ℕ`,
`(3/2 - (k + 1))_i / (k + 1)_i` factors as
`(-1)^k * ((2k)! / 2^k) / (∏_{j < k} (2i - (2j + 1)) * ∏_{j < k} (i + j + 1)) * C(2i, i) / 4^i`.
-/
theorem bPochhammerquotient_eq (k i : ℕ) :
    (ascPochhammer ℝ i).eval ((3 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)) /
        (ascPochhammer ℝ i).eval ((k + 1 : ℕ) : ℝ) =
      (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k) /
        ((∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
         (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1))) *
        ((Nat.choose (2 * i) i : ℝ) / (4 : ℝ) ^ i) := by
  have hcb : ∀ m : ℕ, (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m = Real.centralBinomHalf m :=
    fun m ↦ by rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  rw [hcb i]
  induction i with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one, div_one, Real.centralBinomHalf_zero,
      mul_one, prod_odd_diff_zero, prod_shift_succ_zero, factorial_two_mul_div_two_pow]
    have hprod : (∏ j ∈ range k, (2 * (j : ℝ) + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih,
      Real.centralBinomHalf_succ]
    set P₀ : ℝ := ∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))
    set P₁ : ℝ := ∏ j ∈ range k, (2 * ((i + 1 : ℕ) : ℝ) - (2 * (j : ℝ) + 1))
    set Q₀ : ℝ := ∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)
    set Q₁ : ℝ := ∏ j ∈ range k, (((i + 1 : ℕ) : ℝ) + (j : ℝ) + 1)
    have hP₀ : P₀ ≠ 0 := prod_odd_diff_ne_zero k i
    have hP₁ : P₁ ≠ 0 := prod_odd_diff_ne_zero k (i + 1)
    have hQ₀ : Q₀ ≠ 0 := prod_shift_succ_ne_zero k i
    have hQ₁ : Q₁ ≠ 0 := prod_shift_succ_ne_zero k (i + 1)
    have hP_rel : (2 * (i : ℝ) + 1 - 2 * (k : ℝ)) * P₁ = (2 * (i : ℝ) + 1) * P₀ :=
      prod_odd_diff_succ k i
    have hQ_rel : ((i : ℝ) + 1) * Q₁ = ((i : ℝ) + (k : ℝ) + 1) * Q₀ :=
      prod_shift_succ_succ k i
    have hki : ((k + 1 : ℕ) : ℝ) + (i : ℝ) ≠ 0 := by positivity
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hnum_eq : (3 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ) + (i : ℝ) =
        (2 * (i : ℝ) + 1 - 2 * (k : ℝ)) / 2 := by push_cast; ring
    have hden_eq : ((k + 1 : ℕ) : ℝ) + (i : ℝ) = (i : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [hnum_eq, hden_eq]
    have hki' : (i : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    have key : (2 * (i : ℝ) + 1 - 2 * (k : ℝ)) * P₁ * (Q₁ * ((i : ℝ) + 1)) =
        (2 * (i : ℝ) + 1) * P₀ * (Q₀ * ((i : ℝ) + (k : ℝ) + 1)) := by
      calc (2 * (i : ℝ) + 1 - 2 * (k : ℝ)) * P₁ * (Q₁ * ((i : ℝ) + 1))
          = ((2 * (i : ℝ) + 1 - 2 * (k : ℝ)) * P₁) * (((i : ℝ) + 1) * Q₁) := by ring
        _ = ((2 * (i : ℝ) + 1) * P₀) * (((i : ℝ) + (k : ℝ) + 1) * Q₀) := by rw [hP_rel, hQ_rel]
        _ = (2 * (i : ℝ) + 1) * P₀ * (Q₀ * ((i : ℝ) + (k : ℝ) + 1)) := by ring
    field_simp
    linear_combination Real.centralBinomHalf i * key

/-- **Equation `\label{bPochhammerquotient}` (`1 ≤ b` form)**: for every positive integer `b` and
`i : ℕ`, `(3/2 - b)_i / (b)_i` equals the product factorization of Equation
`\label{bPochhammerquotient}` with sign `(-1)^(b + 1)`. -/
theorem bPochhammerquotient_eq_of_one_le {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    (ascPochhammer ℝ i).eval ((3 / 2 : ℝ) - (b : ℝ)) /
        (ascPochhammer ℝ i).eval (b : ℝ) =
      (-1 : ℝ) ^ (b + 1) * (((2 * (b - 1)).factorial : ℝ) / (2 : ℝ) ^ (b - 1)) /
        ((∏ j ∈ range (b - 1), (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
         (∏ j ∈ range (b - 1), ((i : ℝ) + (j : ℝ) + 1))) *
        ((Nat.choose (2 * i) i : ℝ) / (4 : ℝ) ^ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hsign : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
    rw [pow_succ, pow_succ]; ring
  simpa only [Nat.add_sub_cancel, hsign] using bPochhammerquotient_eq k i

/-! ### 3. Theorem `\label{theoremLevrie2010}` -/

private lemma ascPochhammer_eval_one_real (i : ℕ) :
    (ascPochhammer ℝ i).eval (1 : ℝ) = (i.factorial : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast; ring

private lemma ascPochhammer_five_fourth_div_one_fourth (i : ℕ) :
    (ascPochhammer ℝ i).eval (5 / 4 : ℝ) / (ascPochhammer ℝ i).eval (1 / 4 : ℝ) =
      4 * (i : ℝ) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpos : (0 : ℝ) < (ascPochhammer ℝ i).eval (1 / 4 : ℝ) :=
      ascPochhammer_pos_of_pos (by norm_num) i
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih]
    have hden : (1 / 4 : ℝ) + (i : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast; ring

private lemma ascPochhammer_half_div_factorial (i : ℕ) :
    (ascPochhammer ℝ i).eval (1 / 2 : ℝ) / (i.factorial : ℝ) =
      (Nat.choose (2 * i) i : ℝ) / (4 : ℝ) ^ i := by
  rw [← Nat.centralBinom_eq_two_mul_choose, ← Real.centralBinomHalf_def]
  induction i with
  | zero => simp [Real.centralBinomHalf_zero]
  | succ i ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Real.centralBinomHalf_succ, ← ih]
    push_cast
    have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring

private lemma gamma_nat_add_half_eq_pochhammer (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) =
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ascPochhammer_zero,
      Polynomial.eval_one, one_mul]
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity : (k : ℝ) + 1 / 2 ≠ 0), ih, ascPochhammer_succ_eval]
    ring

private lemma factorial_two_mul_div_two_pow_eq_pochhammer (k : ℕ) :
    ((2 * k).factorial : ℝ) / (2 : ℝ) ^ k =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
  have h := ascPochhammer_half_div_factorial k
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ 2 * k),
    show 2 * k - k = k by omega] at h
  have hdvd : k.factorial * k.factorial ∣ (2 * k).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at hmul
    exact ⟨Nat.choose (2 * k) k, by linarith⟩
  rw [Nat.cast_div hdvd (by positivity)] at h
  push_cast at h
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  rw [h4k] at h
  field_simp at h ⊢
  nlinarith

/-- Termwise rewriting of the `₄F₃(-1)` summand in Equation `\label{Levriegeneralization}` at
`b = k + 1` into `(-1)^k * ((2k)! / 2^k)` times the summand of Theorem `\label{theoremLevrie2010}`.
-/
theorem levrie_generalizedCoeff_eq (k i : ℕ) :
    Hypergeometric.generalizedCoeff
        ![(1 / 2 : ℝ), 1 / 2, 5 / 4, 3 / 2 - ((k + 1 : ℕ) : ℝ)]
        ![1 / 4, 1, ((k + 1 : ℕ) : ℝ)] (-1 : ℝ) i =
      ((-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k)) *
        ((-1 : ℝ) ^ i * (((ascPochhammer ℝ i).eval (1 / 2 : ℝ)) ^ 3 / ((i.factorial : ℝ) ^ 3)) *
          ((4 * (i : ℝ) + 1) /
            ((∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
             (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1))))) := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h14 : (ascPochhammer ℝ i).eval (1 / 4 : ℝ) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) i).ne'
  have hk1 : (ascPochhammer ℝ i).eval ((k + 1 : ℕ) : ℝ) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by positivity) i).ne'
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h1 : (ascPochhammer ℝ i).eval (1 : ℝ) = (i.factorial : ℝ) :=
    ascPochhammer_eval_one_real i
  have h54 := ascPochhammer_five_fourth_div_one_fourth i
  have hbq := bPochhammerquotient_eq k i
  rw [← ascPochhammer_half_div_factorial i] at hbq
  have hsplit :
      (ascPochhammer ℝ i).eval (1 / 2 : ℝ) * (ascPochhammer ℝ i).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ i).eval (5 / 4 : ℝ) *
          (ascPochhammer ℝ i).eval (3 / 2 - ((k + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ i /
          ((i.factorial : ℝ) *
            ((ascPochhammer ℝ i).eval (1 / 4 : ℝ) * (ascPochhammer ℝ i).eval (1 : ℝ) *
              (ascPochhammer ℝ i).eval ((k + 1 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ i * (((ascPochhammer ℝ i).eval (1 / 2 : ℝ)) ^ 2 / ((i.factorial : ℝ) ^ 2)) *
          ((ascPochhammer ℝ i).eval (5 / 4 : ℝ) / (ascPochhammer ℝ i).eval (1 / 4 : ℝ)) *
          ((ascPochhammer ℝ i).eval (3 / 2 - ((k + 1 : ℕ) : ℝ)) /
            (ascPochhammer ℝ i).eval ((k + 1 : ℕ) : ℝ)) := by
    rw [h1]
    field_simp
  rw [hsplit, h54, hbq]
  have hP : (∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) ≠ 0 := prod_odd_diff_ne_zero k i
  have hQ : (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)) ≠ 0 := prod_shift_succ_ne_zero k i
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

private lemma levrie_scale_ne_zero (k : ℕ) :
    ((-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k)) ≠ 0 := by
  have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  exact mul_ne_zero hsign (div_ne_zero hfac h2k)

private lemma levrie_rhs_div_scale (k : ℕ) :
    ((-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k))⁻¹ *
        (2 * Real.Gamma ((k + 1 : ℕ) : ℝ) /
          (Real.sqrt Real.pi * Real.Gamma (((k + 1 : ℕ) : ℝ) - 1 / 2))) =
      (-1 : ℝ) ^ k *
        (1 / ((2 : ℝ) ^ ((k : ℤ) - 1) * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) ^ 2)) *
        (1 / Real.pi) := by
  rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
    show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring,
    gamma_nat_add_half_eq_pochhammer, factorial_two_mul_div_two_pow_eq_pochhammer,
    zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hsign_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpoch : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) k).ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsign_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hden : Real.sqrt Real.pi * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) * Real.sqrt Real.pi) =
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * Real.pi := by
    calc
      Real.sqrt Real.pi * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) * Real.sqrt Real.pi)
        = (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
      _ = (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * Real.pi := by rw [hpi]
  rw [hden, mul_inv, inv_eq_of_mul_eq_one_left hsign_sq]
  field_simp

/-- **Theorem `\label{theoremLevrie2010}` (Levrie, 2010)**: for every natural number `k : ℕ`,
```
∑_{i=0}^{∞} (-1)^i * ((1/2)_i^3 / (i!)^3) *
  (4i + 1) / (∏_{j=0}^{k-1} (2i - (2j + 1)) * ∏_{j=0}^{k-1} (i + j + 1))
= (-1)^k * (1 / (2^(k - 1) * (1/2)_k^2)) * (1 / π).
```
Note that the exponent `k - 1` is taken in `ℤ` so that at `k = 0` it evaluates to `2^(-1) = 1/2`,
recovering Ramanujan's formula `2 / π` with conditional convergence. -/
theorem theorem_levrie2010 (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ range N,
      (-1 : ℝ) ^ i * (((ascPochhammer ℝ i).eval (1 / 2 : ℝ)) ^ 3 / ((i.factorial : ℝ) ^ 3)) *
        ((4 * (i : ℝ) + 1) /
          ((∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
           (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)))))
      atTop
      (𝓝 ((-1 : ℝ) ^ k *
        (1 / ((2 : ℝ) ^ ((k : ℤ) - 1) * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) ^ 2)) *
        (1 / Real.pi))) := by
  set c : ℝ := (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k)
  have hc : c ≠ 0 := levrie_scale_ne_zero k
  have hb : (3 / 4 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := (levrie_generalization_real hb).const_mul c⁻¹
  rw [levrie_rhs_div_scale k] at h
  refine h.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [levrie_generalizedCoeff_eq k i, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **Theorem `\label{theoremLevrie2010}` (unconditional `HasSum` form for `1 ≤ k`)**: for every
positive integer `k`, the Levrie series converges unconditionally (`HasSum`) to
`(-1)^k * (1 / (2^(k - 1) * (1/2)_k^2)) * (1 / π)`. -/
theorem theorem_levrie2010_hasSum {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun i : ℕ ↦
      (-1 : ℝ) ^ i * (((ascPochhammer ℝ i).eval (1 / 2 : ℝ)) ^ 3 / ((i.factorial : ℝ) ^ 3)) *
        ((4 * (i : ℝ) + 1) /
          ((∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
           (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1)))))
      ((-1 : ℝ) ^ k *
        (1 / ((2 : ℝ) ^ ((k : ℤ) - 1) * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) ^ 2)) *
        (1 / Real.pi)) := by
  set c : ℝ := (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (2 : ℝ) ^ k)
  have hc : c ≠ 0 := levrie_scale_ne_zero k
  have hb : (5 / 4 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  have h := (levrie_generalization_hasSum_real hb).mul_left c⁻¹
  rw [levrie_rhs_div_scale k] at h
  refine h.congr_fun fun i ↦ ?_
  rw [levrie_generalizedCoeff_eq k i, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **Theorem `\label{theoremLevrie2010}` (`tsum` form for `1 ≤ k`)**: unconditional `tsum`
evaluation of Levrie's series for all `1 ≤ k`. -/
theorem theorem_levrie2010_tsum {k : ℕ} (hk : 1 ≤ k) :
    (∑' i : ℕ,
      (-1 : ℝ) ^ i * (((ascPochhammer ℝ i).eval (1 / 2 : ℝ)) ^ 3 / ((i.factorial : ℝ) ^ 3)) *
        ((4 * (i : ℝ) + 1) /
          ((∏ j ∈ range k, (2 * (i : ℝ) - (2 * (j : ℝ) + 1))) *
           (∏ j ∈ range k, ((i : ℝ) + (j : ℝ) + 1))))) =
      (-1 : ℝ) ^ k *
        (1 / ((2 : ℝ) ^ ((k : ℤ) - 1) * ((ascPochhammer ℝ k).eval (1 / 2 : ℝ)) ^ 2)) *
        (1 / Real.pi) :=
  (theorem_levrie2010_hasSum hk).tsum_eq

/-- Specializing Theorem `\label{theoremLevrie2010}` to `k = 0` recovers Ramanujan's formula
`∑_{i=0}^{∞} (-1)^i ((1/2)_i / i!)^3 (4i + 1) = 2 / π`. -/
theorem theorem_levrie2010_zero :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ range N,
      (-1 : ℝ) ^ i * (((ascPochhammer ℝ i).eval (1 / 2 : ℝ)) ^ 3 / ((i.factorial : ℝ) ^ 3)) *
        (4 * (i : ℝ) + 1))
      atTop (𝓝 (2 / Real.pi)) := by
  have h := theorem_levrie2010 0
  have hlim :
      (-1 : ℝ) ^ 0 *
          (1 / ((2 : ℝ) ^ (((0 : ℕ) : ℤ) - 1) * ((ascPochhammer ℝ 0).eval (1 / 2 : ℝ)) ^ 2)) *
          (1 / Real.pi) =
        2 / Real.pi := by
    simp only [pow_zero, CharP.cast_eq_zero, zero_sub, zpow_neg, zpow_one, ascPochhammer_zero,
      Polynomial.eval_one, one_pow, mul_one, one_mul, one_div, inv_inv]
    ring
  rw [hlim] at h
  exact h.congr fun N ↦ sum_congr rfl fun i _ ↦ by simp

end Papers.arxiv_2212_13305
