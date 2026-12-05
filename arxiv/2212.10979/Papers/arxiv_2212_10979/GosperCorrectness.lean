module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Gosper-Karaji
   algebraic Identities", arXiv:2212.10979, https://arxiv.org/abs/2212.10979. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Algorithm
public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Decomposition
public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Defs

/-!
# Correctness of Gosper's Algorithm (Lemma 2.4 and Theorem 2.5)

This module formalizes Lemma 2.4 (`\label{keyLemmaGos}`, Eq. (7), lines 362–380) and Theorem 2.5
(lines 384–404) from Section 2 (*Gosper Decision Algorithm*) of Hossein Teimoori Faal,
*On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`), connecting the paper's presentation to
`PaperLib.Algebra.GosperSummation`:

1. **Gosper decomposition (Lemma 2.4, Eq. (7))**: existence and explicit unpacked shift-coprime
   factorization `a / b = (p * q) / (p(X - 1) * r)` for real polynomial ratios (`b ≠ 0`),
   expressing `gcd(q(n), r(n + j)) = 1` for all `j : ℕ` algebraically via
   `Polynomial.IsShiftCoprime q r` (`lemma24_gosper_decomposition`,
   `lemma24_gosper_decomposition_explicit`).
2. **Erratum 5 counterexamples (Theorem 2.5)**:
   - Rational-function counterexamples (`erratum5_literal_thm25_counterexample`) refuting
     `f = p / q(X + 1)` both for `t n = n` (`(p, q, r) = (X, 1, 1)`) and for `t n = n⁻¹`
     (`(p, q, r) = (1, X - 1, X)`).
   - Pointwise real-sequence counterexamples (`erratum5_literal_thm25_pointwise_counterexample`)
     refuting the literal evaluation `fSeq n := t n * p(n) / (q(n + 1) * t n)` in both cases.
3. **Repaired Theorem 2.5 and joint-hypothesis witness**:
   - Polynomiality of `f = (p / q(X + 1)) * (w(X - 1) / (w(X - 1) - 1))` from a hypergeometric
     antidifference `s` (`thm25_gosper_polynomiality_of_antidifference`).
   - Unconditional joint-hypothesis instantiation witness over `ℝ` with `t n = n` and
     `s n = n * (n + 1) / 2` (`thm25_gosper_polynomiality_witness_id`).
   - Bidirectional correctness theorem on `ℕ → ℝ` (`thm25_gosper_correctness`).

## Main declarations

- **Lemma 2.4**: `Papers.arxiv_2212_10979.lemma24_gosper_decomposition`,
  `Papers.arxiv_2212_10979.lemma24_gosper_decomposition_explicit`
- **Theorem 2.5 and Erratum 5**:
  `Papers.arxiv_2212_10979.erratum5_literal_thm25_counterexample`,
  `Papers.arxiv_2212_10979.erratum5_literal_thm25_pointwise_counterexample`,
  `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_of_antidifference`,
  `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_witness_id`,
  `Papers.arxiv_2212_10979.thm25_gosper_correctness`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 2 (lines 362–404):
  - Lemma 2.4 (`\label{keyLemmaGos}`, Eq. (7), lines 362–380):
    `Papers.arxiv_2212_10979.lemma24_gosper_decomposition`,
    `Papers.arxiv_2212_10979.lemma24_gosper_decomposition_explicit`
  - Theorem 2.5 (lines 384–404):
    `Papers.arxiv_2212_10979.erratum5_literal_thm25_counterexample`,
    `Papers.arxiv_2212_10979.erratum5_literal_thm25_pointwise_counterexample`,
    `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_of_antidifference`,
    `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_witness_id`,
    `Papers.arxiv_2212_10979.thm25_gosper_correctness`

## Formalization Notes

- Erratum 5 (Theorem 2.5, lines 384–404): Theorem 2.5 omits the assumption that `t` has a
  hypergeometric antidifference `s` and prints `f(n) = t(n) * p(n) / (q(n + 1) * t(n))` (with
  `t(n)` in place of `s(n)` in the numerator), which simplifies to `p(n) / q(n + 1)`. Both the
  rational-function reading (`Papers.arxiv_2212_10979.erratum5_literal_thm25_counterexample`)
  and the pointwise real-sequence reading
  (`Papers.arxiv_2212_10979.erratum5_literal_thm25_pointwise_counterexample`) fail when an
  antidifference exists (`t n = n`, `(p, q, r) = (X, 1, 1)`, where `f = X` fails the Gosper
  equation at `n = 2`: `2 ≠ 1`) and when none exists (`t n = n⁻¹`, `(p, q, r) = (1, X - 1, X)`,
  where `f = X⁻¹` / `n⁻¹` is neither a polynomial nor a solution of the Gosper equation at
  `n = 2`: `1 ≠ -1`). Replacing the numerator `t(n)` by a hypergeometric antidifference `s(n)`
  yields the repaired theorems
  (`Papers.arxiv_2212_10979.thm25_gosper_polynomiality_of_antidifference`,
  `Papers.arxiv_2212_10979.thm25_gosper_correctness`), instantiated jointly on `t n = n` in
  `Papers.arxiv_2212_10979.thm25_gosper_polynomiality_witness_id`.
-/

public section

namespace Papers.arxiv_2212_10979

open PaperLib
open scoped Polynomial RatFunc Topology

/-! ### 1. Gosper Decomposition (Lemma 2.4) -/

/-- Existence of a Gosper decomposition for any rational function `a / b` over `ℝ` (`b ≠ 0`).
Here `Polynomial.IsShiftCoprime q r` is the exact algebraic formulation of the condition
`gcd(q(n), r(n + j)) = 1` for all `j : ℕ` in `ℝ[X]`. -/
theorem lemma24_gosper_decomposition (a b : ℝ[X]) (hb : b ≠ 0) :
    ∃ p q r : ℝ[X], Polynomial.IsGosperDecomposition a b p q r := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨1, 0, 1, ?_⟩
    rw [Polynomial.isGosperDecomposition_iff]
    refine ⟨one_ne_zero, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_right 0⟩
    simp
  · obtain ⟨p, q, r, h, -⟩ := Polynomial.exists_gosperDecomposition_of_ne_zero ha hb
    exact ⟨p, q, r, h⟩

/-- Explicit unpacked Gosper decomposition for `a / b` (`b ≠ 0`): there exist `p, q, r : ℝ[X]` with
`p ≠ 0`, `r ≠ 0`, `a / b = (p * q) / (p(X - 1) * r)`, and
`IsCoprime q (r.comp (Polynomial.X + Polynomial.C (j : ℝ)))` for all `j : ℕ`, which is the exact
algebraic formulation of `gcd(q(n), r(n + j)) = 1` in `ℝ[X]`. -/
theorem lemma24_gosper_decomposition_explicit (a b : ℝ[X]) (hb : b ≠ 0) :
    ∃ p q r : ℝ[X], p ≠ 0 ∧ r ≠ 0 ∧
      algebraMap ℝ[X] ℝ⟮X⟯ a / algebraMap ℝ[X] ℝ⟮X⟯ b =
        algebraMap ℝ[X] ℝ⟮X⟯ (p * q) / algebraMap ℝ[X] ℝ⟮X⟯ (p.comp (Polynomial.X - 1) * r) ∧
      ∀ j : ℕ, IsCoprime q (r.comp (Polynomial.X + Polynomial.C (j : ℝ))) := by
  obtain ⟨p, q, r, h⟩ := lemma24_gosper_decomposition a b hb
  rw [Polynomial.isGosperDecomposition_iff, Polynomial.isShiftCoprime_iff] at h
  exact ⟨p, q, r, h⟩

/-! ### 2. Correctness of Gosper's Algorithm and Erratum 5 (Theorem 2.5) -/

/-- Counterexamples refuting the literal printed formula `f(n) = t(n) * p(n) / (q(n + 1) * t(n))`
(`= p / q(X + 1)`):
(a) For `t n = n`, `(p, q, r) = (X, 1, 1)` is a Gosper decomposition of `X / (X - 1)`, yet
    `f = X` fails `Polynomial.IsGosperPolySolution X 1 1 X`;
(b) For `t n = n⁻¹`, `(p, q, r) = (1, X - 1, X)` is a Gosper decomposition of `(X - 1) / X`, yet
    `f = p / q(X + 1) = X⁻¹` is neither a polynomial nor a solution of
    `RatFunc.IsGosperEquationSolution 1 (X - 1) X f`. -/
theorem erratum5_literal_thm25_counterexample :
    (let t : ℕ → ℝ := fun n ↦ (n : ℝ)
    let z : ℝ⟮X⟯ := (RatFunc.X + 1) / RatFunc.X
    let p : ℝ[X] := Polynomial.X
    let q : ℝ[X] := 1
    let r : ℝ[X] := 1
    let f : ℝ[X] := Polynomial.X
    Seq.HasRationalRatioFrom t 1 z ∧
      RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r ∧
      Polynomial.IsGosperDecomposition Polynomial.X (Polynomial.X - 1) p q r ∧
      algebraMap ℝ[X] ℝ⟮X⟯ p / algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1)) =
        algebraMap ℝ[X] ℝ⟮X⟯ f ∧
      ¬ Polynomial.IsGosperPolySolution p q r f) ∧
    (let t : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹
    let z : ℝ⟮X⟯ := RatFunc.X / (RatFunc.X + 1)
    let p : ℝ[X] := 1
    let q : ℝ[X] := Polynomial.X - 1
    let r : ℝ[X] := Polynomial.X
    let f : ℝ⟮X⟯ :=
      algebraMap ℝ[X] ℝ⟮X⟯ p / algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1))
    Seq.HasRationalRatioFrom t 1 z ∧
      RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r ∧
      Polynomial.IsGosperDecomposition (Polynomial.X - 1) Polynomial.X p q r ∧
      f = (RatFunc.X : ℝ⟮X⟯)⁻¹ ∧
      (¬ ∃ fPoly : ℝ[X], f = algebraMap ℝ[X] ℝ⟮X⟯ fPoly) ∧
      ¬ RatFunc.IsGosperEquationSolution p q r f) := by
  constructor
  · dsimp only
    have ht : Seq.HasRationalRatioFrom (fun n : ℕ ↦ (n : ℝ)) 1 ((RatFunc.X + 1) / RatFunc.X) := by
      have hz : ((RatFunc.X + 1 : ℝ⟮X⟯) / RatFunc.X) =
          algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X + 1) / algebraMap ℝ[X] ℝ⟮X⟯ Polynomial.X := by
        simp
      rw [hz]
      refine Seq.hasRationalRatioFrom_of_rec
        (fun n hn ↦ Nat.cast_ne_zero.mpr (by omega))
        (fun n hn ↦ by simpa using (by omega : n ≠ 0))
        (fun n _ ↦ by simp [Nat.cast_add, Nat.cast_one]; ring)
    have htr : RatFunc.translationAut (-1 : ℝ) ((RatFunc.X + 1) / RatFunc.X) =
        RatFunc.X / (RatFunc.X - 1) := by
      rw [map_div₀, map_add, map_one, RatFunc.translationAut_X, map_neg, map_one]
      have hnum : (RatFunc.X + (-1 : ℝ⟮X⟯) + 1) = RatFunc.X := by ring
      have hden : (RatFunc.X + (-1 : ℝ⟮X⟯)) = RatFunc.X - 1 := by ring
      rw [hnum, hden]
    have hdecomp_rf : RatFunc.IsGosperDecomposition
        (RatFunc.translationAut (-1 : ℝ) ((RatFunc.X + 1) / RatFunc.X)) Polynomial.X 1 1 := by
      rw [htr, RatFunc.isGosperDecomposition_iff]
      refine ⟨Polynomial.X_ne_zero, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left 1⟩
      simp
    have hdecomp_poly :
        Polynomial.IsGosperDecomposition (Polynomial.X : ℝ[X]) (Polynomial.X - 1)
          Polynomial.X 1 1 := by
      rw [Polynomial.isGosperDecomposition_iff]
      refine ⟨Polynomial.X_ne_zero, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left 1⟩
      simp
    refine ⟨ht, hdecomp_rf, hdecomp_poly, by simp, fun hsol ↦ ?_⟩
    rw [Polynomial.isGosperPolySolution_iff] at hsol
    have hev := congrArg (Polynomial.eval (0 : ℝ)) hsol
    simp at hev
  · dsimp only
    have ht : Seq.HasRationalRatioFrom (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (RatFunc.X / (RatFunc.X + 1)) := by
      have hz : (RatFunc.X : ℝ⟮X⟯) / (RatFunc.X + 1) =
          algebraMap ℝ[X] ℝ⟮X⟯ Polynomial.X / algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X + 1) := by
        simp
      rw [hz]
      refine Seq.hasRationalRatioFrom_of_rec
        (fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))
        (fun n _ ↦ by
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          simpa [Nat.cast_add, Nat.cast_one] using hn1)
        (fun n hn ↦ by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
            Nat.cast_add, Nat.cast_one]
          rw [mul_inv_cancel₀ hn1, mul_inv_cancel₀ hn0])
    have htr : RatFunc.translationAut (-1 : ℝ) (RatFunc.X / (RatFunc.X + 1)) =
        (RatFunc.X - 1) / RatFunc.X := by
      rw [map_div₀, map_add, map_one, RatFunc.translationAut_X, map_neg, map_one]
      have hnum : (RatFunc.X + (-1 : ℝ⟮X⟯)) = RatFunc.X - 1 := by ring
      have hden : (RatFunc.X + (-1 : ℝ⟮X⟯) + 1) = RatFunc.X := by ring
      rw [hden, hnum]
    have hdecomp_rf : RatFunc.IsGosperDecomposition
        (RatFunc.translationAut (-1 : ℝ) (RatFunc.X / (RatFunc.X + 1)))
        1 (Polynomial.X - 1) Polynomial.X := by
      rw [htr]
      exact RatFunc.isGosperDecomposition_X_sub_one_div_X
    have hdecomp_poly : Polynomial.IsGosperDecomposition
        (Polynomial.X - 1 : ℝ[X]) Polynomial.X 1 (Polynomial.X - 1) Polynomial.X := by
      rw [Polynomial.isGosperDecomposition_iff]
      refine ⟨one_ne_zero, Polynomial.X_ne_zero, ?_, Polynomial.isShiftCoprime_X_sub_one_X⟩
      simp
    have hf_eq : algebraMap ℝ[X] ℝ⟮X⟯ (1 : ℝ[X]) /
        algebraMap ℝ[X] ℝ⟮X⟯ ((Polynomial.X - 1 : ℝ[X]).comp (Polynomial.X + 1)) =
        (RatFunc.X : ℝ⟮X⟯)⁻¹ := by
      have hcomp : (Polynomial.X - 1 : ℝ[X]).comp (Polynomial.X + 1) = Polynomial.X := by
        simp
      rw [hcomp, map_one, RatFunc.algebraMap_X, one_div]
    refine ⟨ht, hdecomp_rf, hdecomp_poly, hf_eq, ?_, ?_⟩
    · rintro ⟨fPoly, hfPoly⟩
      rw [hf_eq] at hfPoly
      have hX_ne : (RatFunc.X : ℝ⟮X⟯) ≠ 0 := by
        simpa using RatFunc.algebraMap_ne_zero (K := ℝ) Polynomial.X_ne_zero
      have hmul_rf : (1 : ℝ⟮X⟯) = algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X * fPoly) := by
        rw [map_mul, RatFunc.algebraMap_X, ← hfPoly, mul_inv_cancel₀ hX_ne]
      have hmul_poly : (1 : ℝ[X]) = Polynomial.X * fPoly :=
        RatFunc.algebraMap_injective ℝ (by simpa using hmul_rf)
      have hev := congrArg (Polynomial.eval (0 : ℝ)) hmul_poly
      simp at hev
    · intro hsol
      rw [RatFunc.isGosperEquationSolution_iff, hf_eq] at hsol
      have hcomp : (Polynomial.X - 1 : ℝ[X]).comp (Polynomial.X + 1) = Polynomial.X := by
        simp
      have htr_inv : RatFunc.translationAut (-1 : ℝ) (RatFunc.X : ℝ⟮X⟯)⁻¹ =
          (RatFunc.X - 1 : ℝ⟮X⟯)⁻¹ := by
        rw [map_inv₀, RatFunc.translationAut_X, map_neg, map_one, sub_eq_add_neg]
      have hX_ne : (RatFunc.X : ℝ⟮X⟯) ≠ 0 := by
        simpa using RatFunc.algebraMap_ne_zero (K := ℝ) Polynomial.X_ne_zero
      have hXm1_ne : (RatFunc.X - 1 : ℝ⟮X⟯) ≠ 0 := by
        have hpoly_ne : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := by
          intro h0
          have hc := congrArg (fun u : ℝ[X] ↦ u.coeff 1) h0
          simp [Polynomial.coeff_one] at hc
        simpa using RatFunc.algebraMap_ne_zero (K := ℝ) hpoly_ne
      rw [hcomp, RatFunc.algebraMap_X, map_one, htr_inv, mul_inv_cancel₀ hX_ne] at hsol
      have hzero : RatFunc.X * (RatFunc.X - 1 : ℝ⟮X⟯)⁻¹ = 0 := by linear_combination -hsol
      exact (mul_ne_zero hX_ne (inv_ne_zero hXm1_ne)) hzero

/-- Pointwise real-sequence counterexamples refuting the literal printed formula
`f(n) = t(n) * p(n) / (q(n + 1) * t(n))` of Theorem 2.5:
(a) For `t n = n` and `(p, q, r) = (X, 1, 1)`, `fSeq n = Polynomial.X.eval (n : ℝ)` for all
    `n ≥ 1`, yet the pointwise Gosper equation fails at `n = 2` (`2 ≠ 1`);
(b) For `t n = n⁻¹` and `(p, q, r) = (1, X - 1, X)`, `fSeq n = (n : ℝ)⁻¹` for `n ≥ 1` agrees with
    no polynomial `fPoly : ℝ[X]`, and the pointwise Gosper equation fails at `n = 2` (`1 ≠ -1`). -/
theorem erratum5_literal_thm25_pointwise_counterexample :
    (let t : ℕ → ℝ := fun n ↦ (n : ℝ)
    let z : ℝ⟮X⟯ := (RatFunc.X + 1) / RatFunc.X
    let p : ℝ[X] := Polynomial.X
    let q : ℝ[X] := 1
    let r : ℝ[X] := 1
    let fSeq : ℕ → ℝ := fun n ↦ t n * p.eval (n : ℝ) / (q.eval ((n : ℝ) + 1) * t n)
    Seq.HasRationalRatioFrom t 1 z ∧
      RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r ∧
      (∀ n : ℕ, 1 ≤ n → fSeq n = Polynomial.X.eval (n : ℝ)) ∧
      p.eval (2 : ℝ) ≠ q.eval (2 + 1 : ℝ) * fSeq 2 - r.eval (2 : ℝ) * fSeq (2 - 1)) ∧
    (let t : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹
    let z : ℝ⟮X⟯ := RatFunc.X / (RatFunc.X + 1)
    let p : ℝ[X] := 1
    let q : ℝ[X] := Polynomial.X - 1
    let r : ℝ[X] := Polynomial.X
    let fSeq : ℕ → ℝ := fun n ↦ t n * p.eval (n : ℝ) / (q.eval ((n : ℝ) + 1) * t n)
    Seq.HasRationalRatioFrom t 1 z ∧
      RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r ∧
      (¬ ∃ fPoly : ℝ[X], ∀ n : ℕ, 1 ≤ n → fSeq n = fPoly.eval (n : ℝ)) ∧
      p.eval (2 : ℝ) ≠ q.eval (2 + 1 : ℝ) * fSeq 2 - r.eval (2 : ℝ) * fSeq (2 - 1)) := by
  obtain ⟨⟨ht₁, hdecomp₁, _⟩, ⟨ht₂, hdecomp₂, _⟩⟩ := erratum5_literal_thm25_counterexample
  refine ⟨⟨ht₁, hdecomp₁, fun n hn ↦ ?_, ?_⟩, ⟨ht₂, hdecomp₂, ?_, ?_⟩⟩
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn0]
  · simp only [Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  · have hfSeq_eq : ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * (1 : ℝ[X]).eval (n : ℝ) /
          ((Polynomial.X - 1 : ℝ[X]).eval ((n : ℝ) + 1) * (n : ℝ)⁻¹) = (n : ℝ)⁻¹ := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, add_sub_cancel_right]
      rw [mul_one, mul_inv_cancel₀ hn0, div_one]
    rintro ⟨fPoly, hfPoly⟩
    have hevt : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (Polynomial.X * fPoly - 1).eval (n : ℝ) / (1 : ℝ[X]).eval (n : ℝ) = 0 := by
      refine ⟨1, fun n hn ↦ ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfeq : fPoly.eval (n : ℝ) = (n : ℝ)⁻¹ := (hfPoly n hn).symm.trans (hfSeq_eq n hn)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        div_one, hfeq, mul_inv_cancel₀ hn0, sub_self]
    have hzero : Polynomial.X * fPoly - 1 = 0 :=
      RatFunc.eq_zero_of_eventually_nat_eval_eq_zero one_ne_zero hevt
    have hev := congrArg (Polynomial.eval (0 : ℝ)) (sub_eq_zero.mp hzero)
    simp at hev
  · simp only [Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X]
    norm_num

private lemma exists_nat_eval_ne_zero_real {g : ℝ[X]} (hg : g ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g.eval (n : ℝ) ≠ 0 := by
  have hfin : {m : ℕ | g.IsRoot (m : ℝ)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hg).preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  exact ⟨M + 1, fun n hn hr ↦ absurd (hM hr) (Nat.not_le_of_gt (by omega))⟩

/-- Repaired polynomiality theorem for a hypergeometric antidifference: given rational-ratio
certificates `ht` for `t` and `hw` for an antidifference `s` (`s n - s (n - 1) = t n` eventually),
and a Gosper decomposition `(p, q, r)` of `z(X - 1)`, the rational function
`f = (p / q(X + 1)) * (w(X - 1) / (w(X - 1) - 1))` is a polynomial `fPoly` solving
`Polynomial.IsGosperPolySolution p q r fPoly` and satisfying
`fPoly.eval (n : ℝ) = s n * (p.eval (n : ℝ) / (q.eval ((n : ℝ) + 1) * t n))` for all
sufficiently large `n`. -/
theorem thm25_gosper_polynomiality_of_antidifference {t s : ℕ → ℝ} {k₀ k₁ : ℕ} {z w : ℝ⟮X⟯}
    (ht : Seq.HasRationalRatioFrom t k₀ z) (hw : Seq.HasRationalRatioFrom s k₁ w)
    (hdiff : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n) {p q r : ℝ[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r) :
    let wPrev : ℝ⟮X⟯ := RatFunc.translationAut (-1 : ℝ) w
    let u : ℝ⟮X⟯ := wPrev / (wPrev - 1)
    let f : ℝ⟮X⟯ :=
      (algebraMap ℝ[X] ℝ⟮X⟯ p / algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1))) * u
    ∃ fPoly : ℝ[X], f = algebraMap ℝ[X] ℝ⟮X⟯ fPoly ∧
      Polynomial.IsGosperPolySolution p q r fPoly ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        s n ≠ 0 ∧ t n ≠ 0 ∧ q.eval ((n : ℝ) + 1) ≠ 0 ∧
          fPoly.eval (n : ℝ) = s n * (p.eval (n : ℝ) / (q.eval ((n : ℝ) + 1) * t n)) := by
  intro wPrev u f
  obtain ⟨N₀, hN₀⟩ := hdiff
  have hne : ∀ n : ℕ, max k₀ N₀ ≤ n → s n ≠ s (n - 1) := by
    intro n hn heq
    have h0 : s n - s (n - 1) = 0 := sub_eq_zero.mpr heq
    rw [hN₀ n ((le_max_right _ _).trans hn)] at h0
    exact ht.ne_zero_of_le ((le_max_left _ _).trans hn) h0
  have hdiff_ratio := hw.diff_sub_prev hne
  have ht_diff_ratio : Seq.HasRationalRatioFrom (fun n ↦ s n - s (n - 1)) (max k₀ N₀) z :=
    (ht.mono (le_max_left k₀ N₀)).congr_from fun n hn ↦
      (hN₀ n ((le_max_right k₀ N₀).trans hn)).symm
  have hz_eq : z = wPrev * (w - 1) / (wPrev - 1) := ht_diff_ratio.unique hdiff_ratio
  have hz_ne : z ≠ 0 := ht.ratio_ne_zero
  have hwPrev_sub_ne : wPrev - 1 ≠ 0 := fun h0 ↦ hz_ne (by rw [hz_eq, h0, div_zero])
  let wPrev₂ : ℝ⟮X⟯ := RatFunc.translationAut (-1 : ℝ) wPrev
  have hwPrev_ne : wPrev ≠ 0 :=
    ((RatFunc.translationAut (-1 : ℝ)).injective.ne_iff' (map_zero _)).mpr hw.ratio_ne_zero
  have hwPrev₂_ne : wPrev₂ ≠ 0 :=
    ((RatFunc.translationAut (-1 : ℝ)).injective.ne_iff' (map_zero _)).mpr hwPrev_ne
  have hwPrev₂_sub_ne : wPrev₂ - 1 ≠ 0 := by
    have htr : wPrev₂ - 1 = RatFunc.translationAut (-1 : ℝ) (wPrev - 1) := by
      simp [wPrev₂]
    rw [htr]
    exact ((RatFunc.translationAut (-1 : ℝ)).injective.ne_iff' (map_zero _)).mpr hwPrev_sub_ne
  have htrz_eq : RatFunc.translationAut (-1 : ℝ) z = wPrev₂ * (wPrev - 1) / (wPrev₂ - 1) := by
    conv_lhs => rw [hz_eq]
    simp [wPrev, wPrev₂]
  have hu_eq : u - (RatFunc.translationAut (-1 : ℝ) z)⁻¹ *
      RatFunc.translationAut (-1 : ℝ) u = 1 := by
    have htru : RatFunc.translationAut (-1 : ℝ) u = wPrev₂ / (wPrev₂ - 1) := by
      simp [u, wPrev₂]
    rw [htrz_eq, htru]
    dsimp only [u]
    field_simp [hwPrev_sub_ne, hwPrev₂_ne, hwPrev₂_sub_ne]
  have htrz_ne : RatFunc.translationAut (-1 : ℝ) z ≠ 0 :=
    ((RatFunc.translationAut (-1 : ℝ)).injective.ne_iff' (map_zero _)).mpr hz_ne
  have hq_ne : q ≠ 0 := hdecomp.ne_zero_iff_q_ne_zero.mp htrz_ne
  have hq_shift_ne : q.comp (Polynomial.X + 1) ≠ 0 := by
    have hneq := ((Polynomial.algEquivAevalXAddC (1 : ℝ)).injective.ne_iff' (map_zero _)).mpr hq_ne
    simpa [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval, Polynomial.C_1] using
      hneq
  have hq_rf : algebraMap ℝ[X] ℝ⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq_ne
  have hq_shift_rf : algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hq_shift_ne
  have hp_rf : algebraMap ℝ[X] ℝ⟮X⟯ p ≠ 0 := RatFunc.algebraMap_ne_zero hdecomp.p_ne_zero
  have hf_sol : RatFunc.IsGosperEquationSolution p q r f := by
    rw [RatFunc.isGosperEquationSolution_iff]
    have htr_f : RatFunc.translationAut (-1 : ℝ) f =
        (algebraMap ℝ[X] ℝ⟮X⟯ (p.comp (Polynomial.X - 1)) / algebraMap ℝ[X] ℝ⟮X⟯ q) *
          RatFunc.translationAut (-1 : ℝ) u := by
      have hq_back : (q.comp (Polynomial.X + 1)).comp (Polynomial.X + (-1 : ℝ[X])) = q := by
        simp [Polynomial.comp_assoc]
      have hp_back : p.comp (Polynomial.X + (-1 : ℝ[X])) = p.comp (Polynomial.X - 1) := by
        rw [sub_eq_add_neg]
      simp [f, map_mul, map_div₀, RatFunc.translationAut_algebraMap, hq_back, hp_back]
    have htr_z_inv : (RatFunc.translationAut (-1 : ℝ) z)⁻¹ =
        algebraMap ℝ[X] ℝ⟮X⟯ (p.comp (Polynomial.X - 1) * r) /
          algebraMap ℝ[X] ℝ⟮X⟯ (p * q) := by
      rw [hdecomp.eq_div, inv_div]
    rw [htr_f]
    calc algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1)) * f -
          algebraMap ℝ[X] ℝ⟮X⟯ r *
            ((algebraMap ℝ[X] ℝ⟮X⟯ (p.comp (Polynomial.X - 1)) / algebraMap ℝ[X] ℝ⟮X⟯ q) *
              RatFunc.translationAut (-1 : ℝ) u)
        = algebraMap ℝ[X] ℝ⟮X⟯ p *
            (u - (RatFunc.translationAut (-1 : ℝ) z)⁻¹ *
              RatFunc.translationAut (-1 : ℝ) u) := by
            rw [htr_z_inv, map_mul, map_mul]
            dsimp only [f]
            field_simp [hq_shift_rf, hq_rf, hp_rf]
      _ = algebraMap ℝ[X] ℝ⟮X⟯ p := by rw [hu_eq, mul_one]
  obtain ⟨fPoly, hfPoly_eq, hfPoly_sol⟩ :=
    RatFunc.isPolynomial_of_gosperEquation hdecomp.isShiftCoprime hf_sol
  let wn : ℝ[X] := w.num.comp (Polynomial.X - 1)
  let wd : ℝ[X] := w.denom.comp (Polynomial.X - 1)
  have hwPrev_frac : wPrev = algebraMap ℝ[X] ℝ⟮X⟯ wn / algebraMap ℝ[X] ℝ⟮X⟯ wd := by
    dsimp only [wPrev]
    conv_lhs => rw [← w.num_div_denom]
    rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap]
    simp [wn, wd, sub_eq_add_neg]
  have hwd_ne : wd ≠ 0 := by
    have hneq := ((Polynomial.algEquivAevalXAddC (-1 : ℝ)).injective.ne_iff' (map_zero _)).mpr
      w.denom_ne_zero
    simpa [wd, Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval, sub_eq_add_neg]
      using hneq
  have hwd_rf : algebraMap ℝ[X] ℝ⟮X⟯ wd ≠ 0 := RatFunc.algebraMap_ne_zero hwd_ne
  have hwnd_ne : wn - wd ≠ 0 := by
    intro h0
    apply hwPrev_sub_ne
    rw [hwPrev_frac, sub_eq_zero, div_eq_one_iff_eq hwd_rf,
      (RatFunc.algebraMap_injective ℝ).eq_iff]
    exact sub_eq_zero.mp h0
  have hwnd_rf : algebraMap ℝ[X] ℝ⟮X⟯ (wn - wd) ≠ 0 := RatFunc.algebraMap_ne_zero hwnd_ne
  have hpoly_cross : fPoly * (q.comp (Polynomial.X + 1) * (wn - wd)) = p * wn := by
    refine RatFunc.algebraMap_injective ℝ ?_
    have hf_frac : f = algebraMap ℝ[X] ℝ⟮X⟯ (p * wn) /
        algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1) * (wn - wd)) := by
      dsimp only [f, u]
      rw [hwPrev_frac, map_mul, map_mul, map_sub]
      field_simp [hq_shift_rf, hwd_rf, hwnd_rf]
    have hmul := congrArg (· * algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1) * (wn - wd)))
      (hfPoly_eq.symm.trans hf_frac)
    rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (mul_ne_zero hq_shift_ne hwnd_ne)),
      ← map_mul] at hmul
    exact hmul
  obtain ⟨Nq, hNq⟩ := exists_nat_eval_ne_zero_real hq_ne
  refine ⟨fPoly, hfPoly_eq, hfPoly_sol, max (max k₀ (k₁ + 1)) (max N₀ Nq), fun n hn ↦ ?_⟩
  have hk₀_le : k₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hk₁_le : k₁ + 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hN₀_le : N₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hNq_le : Nq ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hsn_ne : s n ≠ 0 := hw.ne_zero_of_le (by omega)
  have hsprev_ne : s (n - 1) ≠ 0 := hw.ne_zero_of_le (by omega)
  have htn_ne : t n ≠ 0 := ht.ne_zero_of_le hk₀_le
  have hqn1_ne : q.eval ((n : ℝ) + 1) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using hNq (n + 1) (hNq_le.trans (Nat.le_succ n))
  refine ⟨hsn_ne, htn_ne, hqn1_ne, ?_⟩
  have hcast_prev : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hwd_eval_ne : wd.eval (n : ℝ) ≠ 0 := by
    simpa [wd, Polynomial.eval_comp, hcast_prev] using hw.denom_eval_ne_zero (by omega : k₁ ≤ n - 1)
  have hratio_w := hw.num_denom_eq (by omega : k₁ ≤ n - 1)
  rw [show (n - 1) + 1 = n by omega] at hratio_w
  have hwn_wd : wn.eval (n : ℝ) * s (n - 1) = s n * wd.eval (n : ℝ) := by
    have heq := (div_eq_div_iff hsprev_ne (hw.denom_eval_ne_zero (by omega : k₁ ≤ n - 1))).mp
      hratio_w
    simpa [wn, wd, Polynomial.eval_comp, hcast_prev] using heq.symm
  have hdiff_n : s n - s (n - 1) = t n := hN₀ n hN₀_le
  have hwnd_eval_eq : (wn.eval (n : ℝ) - wd.eval (n : ℝ)) * s (n - 1) = t n * wd.eval (n : ℝ) := by
    linear_combination hwn_wd + wd.eval (n : ℝ) * hdiff_n
  have hwnd_eval_ne : wn.eval (n : ℝ) - wd.eval (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hwnd_eval_eq
    exact (mul_ne_zero htn_ne hwd_eval_ne) hwnd_eval_eq.symm
  have hev_cross := congrArg (Polynomial.eval (n : ℝ)) hpoly_cross
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hev_cross
  field_simp [hqn1_ne, htn_ne]
  refine mul_right_cancel₀ hwnd_eval_ne ?_
  refine mul_right_cancel₀ hsprev_ne ?_
  calc fPoly.eval (n : ℝ) * q.eval ((n : ℝ) + 1) * t n *
        (wn.eval (n : ℝ) - wd.eval (n : ℝ)) * s (n - 1)
      = (fPoly.eval (n : ℝ) * (q.eval ((n : ℝ) + 1) * (wn.eval (n : ℝ) - wd.eval (n : ℝ)))) *
          (t n * s (n - 1)) := by ring
    _ = (p.eval (n : ℝ) * wn.eval (n : ℝ)) * (t n * s (n - 1)) := by rw [hev_cross]
    _ = p.eval (n : ℝ) * (wn.eval (n : ℝ) * s (n - 1)) * t n := by ring
    _ = p.eval (n : ℝ) * (s n * wd.eval (n : ℝ)) * t n := by rw [hwn_wd]
    _ = s n * p.eval (n : ℝ) * (t n * wd.eval (n : ℝ)) := by ring
    _ = s n * p.eval (n : ℝ) * ((wn.eval (n : ℝ) - wd.eval (n : ℝ)) * s (n - 1)) := by
          rw [← hwnd_eval_eq]
    _ = s n * p.eval (n : ℝ) * (wn.eval (n : ℝ) - wd.eval (n : ℝ)) * s (n - 1) := by ring

/-- Unconditional joint-hypothesis non-vacuity witness for
`thm25_gosper_polynomiality_of_antidifference` over `ℝ`: for `t n = n` and its hypergeometric
antidifference `s n = n * (n + 1) / 2` with `(z, w) = ((X + 1) / X, (X + 2) / X)` and Gosper
decomposition `(p, q, r) = (X, 1, 1)` of `z(X - 1)`, all hypotheses hold jointly and yield
`fPoly = Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (Polynomial.X + 1)`. -/
theorem thm25_gosper_polynomiality_witness_id :
    let t : ℕ → ℝ := fun n ↦ (n : ℝ)
    let s : ℕ → ℝ := fun n ↦ (n : ℝ) * ((n : ℝ) + 1) / 2
    let z : ℝ⟮X⟯ := (RatFunc.X + 1) / RatFunc.X
    let w : ℝ⟮X⟯ := (RatFunc.X + 2) / RatFunc.X
    let p : ℝ[X] := Polynomial.X
    let q : ℝ[X] := 1
    let r : ℝ[X] := 1
    let wPrev : ℝ⟮X⟯ := RatFunc.translationAut (-1 : ℝ) w
    let u : ℝ⟮X⟯ := wPrev / (wPrev - 1)
    let f : ℝ⟮X⟯ :=
      (algebraMap ℝ[X] ℝ⟮X⟯ p / algebraMap ℝ[X] ℝ⟮X⟯ (q.comp (Polynomial.X + 1))) * u
    let fPoly : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (Polynomial.X + 1)
    Seq.HasRationalRatioFrom t 1 z ∧
      Seq.HasRationalRatioFrom s 1 w ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n) ∧
      RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r ∧
      f = algebraMap ℝ[X] ℝ⟮X⟯ fPoly ∧
      Polynomial.IsGosperPolySolution p q r fPoly ∧
      ∀ n : ℕ, 1 ≤ n →
        s n ≠ 0 ∧ t n ≠ 0 ∧ q.eval ((n : ℝ) + 1) ≠ 0 ∧
          fPoly.eval (n : ℝ) = s n * (p.eval (n : ℝ) / (q.eval ((n : ℝ) + 1) * t n)) := by
  intro t s z w p q r wPrev u f fPoly
  obtain ⟨⟨ht, hdecomp, _⟩, _⟩ := erratum5_literal_thm25_counterexample
  have hw : Seq.HasRationalRatioFrom s 1 w := by
    have hw_rat : w =
        algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X + 2) / algebraMap ℝ[X] ℝ⟮X⟯ Polynomial.X := by
      simp [w, map_ofNat]
    rw [hw_rat]
    refine Seq.hasRationalRatioFrom_of_rec (fun n hn ↦ ?_) (fun n hn ↦ ?_) (fun n _ ↦ ?_)
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      exact div_ne_zero (mul_ne_zero hn0 hn1) two_ne_zero
    · simp
      omega
    · dsimp only [s]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
        Nat.cast_add, Nat.cast_one]
      ring
  have hdiff : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n := by
    refine ⟨0, fun n _ ↦ ?_⟩
    cases n with
    | zero => simp [s, t]
    | succ m =>
      dsimp only [s, t]
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      ring
  obtain ⟨fPoly', hf_eq', hsol', _⟩ :=
    thm25_gosper_polynomiality_of_antidifference ht hw hdiff hdecomp
  have hwPrev : wPrev = (RatFunc.X + 1) / (RatFunc.X - 1) := by
    dsimp only [wPrev, w]
    rw [map_div₀, map_add, map_ofNat, RatFunc.translationAut_X, map_neg, map_one]
    congr 1 <;> ring
  have hX_sub_1 : (RatFunc.X - 1 : ℝ⟮X⟯) ≠ 0 := by
    have hpoly : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun u : ℝ[X] ↦ u.coeff 1) h0
      simp [Polynomial.coeff_one] at hc
    simpa using RatFunc.algebraMap_ne_zero (K := ℝ) hpoly
  have hu_eq : u = (RatFunc.X + 1) / 2 := by
    dsimp only [u]
    rw [hwPrev]
    field_simp [hX_sub_1, two_ne_zero]
    ring
  have hf_eq : f = algebraMap ℝ[X] ℝ⟮X⟯ fPoly := by
    dsimp only [f, p, q, fPoly]
    rw [hu_eq, Polynomial.one_comp, map_one, div_one]
    simp only [map_mul, map_add, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [map_div₀, map_one, map_ofNat]
    ring
  have hfPoly_eq : fPoly' = fPoly := RatFunc.algebraMap_injective ℝ (hf_eq'.symm.trans hf_eq)
  have hsol : Polynomial.IsGosperPolySolution p q r fPoly := hfPoly_eq ▸ hsol'
  refine ⟨ht, hw, hdiff, hdecomp, hf_eq, hsol, fun n hn ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨div_ne_zero (mul_ne_zero hn0 hn1) two_ne_zero, hn0, by simp [q], ?_⟩
  dsimp only [fPoly, s, p, q, t]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_one]
  field_simp [hn0]

/-- Repaired correctness theorem for Gosper's algorithm on `ℕ → ℝ`:
1. `t` admits a hypergeometric antidifference `s` if and only if the polynomial Gosper equation
   associated with a Gosper decomposition `(p, q, r)` of `z(X - 1)` has a polynomial solution
   `fPoly`.
2. Any polynomial solution `fPoly` constructs an explicit hypergeometric antidifference
   `s n = (q(n + 1) * fPoly(n) / p(n)) * t n`. -/
theorem thm25_gosper_correctness {t : ℕ → ℝ} {k₀ : ℕ} {z : ℝ⟮X⟯}
    (ht : Seq.HasRationalRatioFrom t k₀ z) {p q r : ℝ[X]}
    (hdecomp : RatFunc.IsGosperDecomposition (RatFunc.translationAut (-1 : ℝ) z) p q r) :
    ((∃ s : ℕ → ℝ, Seq.IsHypergeometric s ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → s n - s (n - 1) = t n) ↔
      ∃ fPoly : ℝ[X], Polynomial.IsGosperPolySolution p q r fPoly) ∧
      (∀ fPoly : ℝ[X], Polynomial.IsGosperPolySolution p q r fPoly →
        let s : ℕ → ℝ := fun n ↦
          (q.eval ((n : ℝ) + 1) * fPoly.eval (n : ℝ) / p.eval (n : ℝ)) * t n
        Seq.IsHypergeometric s ∧
          ∀ n : ℕ, k₀ + 1 ≤ n → p.eval (n : ℝ) ≠ 0 → p.eval ((n - 1 : ℕ) : ℝ) ≠ 0 →
            q.eval (n : ℝ) ≠ 0 → s n - s (n - 1) = t n) :=
  ⟨Seq.exists_hypergeometric_antidifference_iff_exists_gosperPoly ht hdecomp,
    fun _ hsol ↦ Seq.antidifference_eq_of_gosperPoly ht hdecomp hsol⟩

end Papers.arxiv_2212_10979

end
