module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Uysal, Ilker Inam, Engin Ozkan, "A
   Short Note on the Pell-Lucas-Eisenstein Series", arXiv:2207.06762,
   https://arxiv.org/abs/2207.06762, DOI: https://doi.org/10.1142/S1793557122502199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

/-!
# Pell–Lucas Numbers and Their Two-Sided Integer Recurrence

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the arithmetic and algebraic theory of the Pell–Lucas sequence $(Q_n)$ used in Mine Uysal,
Ilker Inam, and Engin Özkan, *A Short Note on the Pell-Lucas-Eisenstein Series*
(`arXiv:2207.06762v1`, `main.tex`), reusing the canonical carriers
`Nat.pellLucas` and `Int.pellLucas`:

1. **Nonnegative Pell–Lucas numbers**: transparent abbreviation `pellLucasNat` for
   `Nat.pellLucas` ($Q_0 = 2$, $Q_1 = 2$, $Q_{n + 2} = 2 Q_{n + 1} + Q_n$), shifted subtraction
   recurrence, and ring-cast identification with `LucasSequence.lucasV 2 (-1)`.
2. **Two-sided integer Pell–Lucas numbers**: transparent abbreviation `pellLucas` for
   `Int.pellLucas`, shifted recurrence $Q_n = 2 Q_{n - 1} + Q_{n - 2}$, two-sided uniqueness, and
   field-cast identification with `LucasSequence.lucasVZ 2 (-1)`.
3. **Reflection identity and Binet formulas**: reflection law $Q_{-n} = (-1)^n Q_n$ on $\mathbb{N}$,
   $\mathbb{Z}$, and arbitrary division rings, together with the real and complex Binet formulas
   $Q_n = (1 + \sqrt{2})^n + (1 - \sqrt{2})^n$.
4. **Positivity and growth bounds**: monotonicity on $\mathbb{N}$, uniform non-vanishing
   $|Q_n| \ge 2$, linear growth $|n| \le |Q_n|$, and the consecutive ratio estimate
   $|Q_{j - 1}| < 4 |Q_j|$ for all $j \in \mathbb{Z}$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2207.06762v1`):

* Section 1, Definition 1.1 (`main.tex:464–467`): `pellLucasNat`,
  `pellLucasNat_eq_two_mul_sub_add_sub`, `cast_pellLucasNat_eq_lucasV`.
* Section 1, Definition 1.2 (`main.tex:471–475`) and Section 2 concrete expansion
  (`main.tex:518–525`): `pellLucas`, `pellLucas_eq_two_mul_sub_one_add_sub_two`,
  `eq_pellLucas_of_rec`, `cast_pellLucas_eq_lucasVZ`.
* Section 1, Theorem 1.4 (`main.tex:487–489`): `pellLucas_neg_natCast`, `pellLucas_neg`,
  `cast_pellLucas_neg`.
* Binet formulas and arithmetic bounds supporting Theorem 1.3 (`main.tex:478–483`) and Theorem 1.5
  (`main.tex:492–587`): `cast_pellLucas_real`, `cast_pellLucas_complex`, `two_le_pellLucasNat`,
  `pellLucasNat_le_succ`, `natAbs_pellLucas`, `abs_pellLucas`, `two_le_abs_pellLucas`,
  `pellLucas_ne_zero`, `natAbs_le_natAbs_pellLucas`, `abs_pellLucas_sub_one_lt_four_mul`.

## Formalization notes

* Statement discrepancy in Definition 1.1 (`main.tex:464–467`): the paper states $Q_0 = 2$,
  $Q_1 = 2$, and $Q_n = 2 Q_{n - 1} + Q_{n - 2}$ for $n \ge 3$, omitting $n = 2$, whereas the
  explicit series expansion in Section 2 (`main.tex:519`) evaluates $Q_2 = 6 = 2 Q_1 + Q_0$,
  $Q_3 = 14$, $Q_4 = 34$, and $Q_{-1} = -2$, $Q_{-2} = 6$, $Q_{-3} = -14$, $Q_{-4} = 34$. The
  theorem `exists_seq_rec_ge_three_ne_pellLucas` exhibits a sequence satisfying $f(0) = 2$,
  $f(1) = 2$, and $f(n) = 2 f(n - 1) + f(n - 2)$ for all $n \ge 3$ with $f(2) \ne Q_2$.
-/

public section

namespace LucasSequence

/-- Companion Lucas sequence `lucasV` on `ℕ`, backed by `LinearRecurrence.lucasV`. -/
abbrev lucasV {R : Type*} [CommRing R] (P Q : R) (n : ℕ) : R :=
  LinearRecurrence.lucasV P Q n

/-- Integer-indexed companion Lucas sequence `lucasVZ` over a field `K`. -/
def lucasVZ {K : Type*} [Field K] (P Q : K) : ℤ → K
  | Int.ofNat m => LinearRecurrence.lucasV P Q m
  | Int.negSucc m => Q ^ (-((m + 1 : ℕ) : ℤ)) * LinearRecurrence.lucasV P Q (m + 1)

end LucasSequence

namespace Papers.arxiv_2207_06762

/-! ### Nonnegative Pell–Lucas numbers -/

/-- Nonnegative Pell–Lucas sequence $(Q_n)_{n \in \mathbb{N}}$, recalled from `Nat.pellLucas`
with $Q_0 = 2$, $Q_1 = 2$, and $Q_{n + 2} = 2 Q_{n + 1} + Q_n$. -/
abbrev pellLucasNat : ℕ → ℕ := Nat.pellLucas

/-- Two-sided integer Pell–Lucas sequence $(Q_n)_{n \in \mathbb{Z}}$, recalled from `Int.pellLucas`
with $Q_0 = 2$, $Q_1 = 2$, and $Q_{n + 2} = 2 Q_{n + 1} + Q_n$ for all $n \in \mathbb{Z}$. -/
abbrev pellLucas : ℤ → ℤ := Int.pellLucas

/-- Subtraction-indexed recurrence $Q_n = 2 Q_{n - 1} + Q_{n - 2}$ for all $n \ge 2$. -/
theorem pellLucasNat_eq_two_mul_sub_add_sub {n : ℕ} (hn : 2 ≤ n) :
    pellLucasNat n = 2 * pellLucasNat (n - 1) + pellLucasNat (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact Nat.pellLucas_add_two k

/-- Over any commutative ring $R$, the cast of `pellLucasNat n` coincides with the companion
Lucas sequence `LucasSequence.lucasV 2 (-1) n`. -/
theorem cast_pellLucasNat_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (pellLucasNat n : R) = LucasSequence.lucasV 2 (-1) n := by
  dsimp only [LucasSequence.lucasV, pellLucasNat]
  rw [← Polynomial.eval_two_lucasPoly R n, Polynomial.eval_lucasPoly_eq_lucasV]

/-! ### Two-sided integer Pell–Lucas numbers -/

/-- Shifted two-step recurrence $Q_n = 2 Q_{n - 1} + Q_{n - 2}$ for all $n \in \mathbb{Z}$. -/
theorem pellLucas_eq_two_mul_sub_one_add_sub_two (n : ℤ) :
    pellLucas n = 2 * pellLucas (n - 1) + pellLucas (n - 2) := by
  have h := Int.pellLucas_add_one (n - 1)
  rwa [sub_add_cancel, sub_sub, one_add_one_eq_two] at h

private lemma orderTwo_int_eq {R : Type*} [Ring R] {f g : ℤ → R}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ n : ℤ, f (n + 2) = 2 * f (n + 1) + f n)
    (hg : ∀ n : ℤ, g (n + 2) = 2 * g (n + 1) + g n) :
    ∀ n : ℤ, f n = g n := by
  have hnat : ∀ m : ℕ, f m = g m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simpa using h1
    | more k ih0 ih1 =>
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        hf, hg, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, ih0, ih1]
  have hneg : ∀ m : ℕ, f (-(m : ℤ)) = g (-(m : ℤ)) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simpa using h0
    | one =>
      have hf1 := eq_sub_of_add_eq' (hf (-1)).symm
      have hg1 := eq_sub_of_add_eq' (hg (-1)).symm
      rw [show (-1 : ℤ) + 2 = 1 by omega, show (-1 : ℤ) + 1 = 0 by omega] at hf1 hg1
      simpa [h0, h1, hg1] using hf1
    | more k ih0 ih1 =>
      have hfk := eq_sub_of_add_eq' (hf (-((k + 2 : ℕ) : ℤ))).symm
      have hgk := eq_sub_of_add_eq' (hg (-((k + 2 : ℕ) : ℤ))).symm
      have heq2 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by omega
      have heq1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
      rw [heq2, heq1] at hfk hgk
      rw [hfk, hgk, ih0, ih1]
  intro n
  cases n with
  | ofNat m => exact hnat m
  | negSucc k =>
    simpa only [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl] using hneg (k + 1)

/-- Uniqueness of the two-sided Pell–Lucas recurrence on $\mathbb{Z}$: any sequence
$f : \mathbb{Z} \to \mathbb{Z}$ with $f(0) = 2$, $f(1) = 2$, and
$f(n + 2) = 2 f(n + 1) + f(n)$ for all $n \in \mathbb{Z}$ equals `pellLucas`. -/
theorem eq_pellLucas_of_rec {f : ℤ → ℤ} (h0 : f 0 = 2) (h1 : f 1 = 2)
    (hrec : ∀ n : ℤ, f (n + 2) = 2 * f (n + 1) + f n) (n : ℤ) :
    f n = pellLucas n :=
  orderTwo_int_eq (h0.trans Int.pellLucas_zero.symm) (h1.trans Int.pellLucas_one.symm) hrec
    Int.pellLucas_add_two n

/-- Over any field $K$, the cast of `pellLucas n` coincides with the integer-indexed companion
Lucas sequence `LucasSequence.lucasVZ 2 (-1) n`. -/
theorem cast_pellLucas_eq_lucasVZ {K : Type*} [Field K] (n : ℤ) :
    (pellLucas n : K) = LucasSequence.lucasVZ 2 (-1) n := by
  have hnat : ∀ m : ℕ, (Nat.pellLucas m : K) = LinearRecurrence.lucasV (2 : K) (-1) m := by
    intro m
    rw [← Polynomial.eval_two_lucasPoly K m, Polynomial.eval_lucasPoly_eq_lucasV]
  cases n with
  | ofNat m =>
    dsimp only [pellLucas, LucasSequence.lucasVZ]
    rw [Int.ofNat_eq_natCast, Int.pellLucas_natCast, Int.cast_natCast, hnat m]
  | negSucc m =>
    dsimp only [pellLucas, LucasSequence.lucasVZ]
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl,
      Int.pellLucas_neg_natCast (m + 1), Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, hnat (m + 1)]
    congr 1
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

/-! ### Reflection law $Q_{-n} = (-1)^n Q_n$ -/

/-- Reflection law for nonnegative indices: $Q_{-n} = (-1)^n Q_n$ for all $n \in \mathbb{N}$. -/
theorem pellLucas_neg_natCast (n : ℕ) :
    pellLucas (-(n : ℤ)) = (-1) ^ n * pellLucas n :=
  Int.pellLucas_neg_natCast n

/-- Two-sided integer reflection law: $Q_{-n} = (-1)^n Q_n$ for all $n \in \mathbb{Z}$, expressed
over $\mathbb{Z}$ via `Int.negOnePow`. -/
theorem pellLucas_neg (n : ℤ) :
    pellLucas (-n) = (n.negOnePow : ℤ) * pellLucas n :=
  Int.pellLucas_neg n

/-- Over any division ring $K$, $Q_{-n} = (-1)^n Q_n$ for all $n \in \mathbb{Z}$. -/
theorem cast_pellLucas_neg {K : Type*} [DivisionRing K] (n : ℤ) :
    (pellLucas (-n) : K) = (-1) ^ n * (pellLucas n : K) := by
  rw [pellLucas_neg, Int.cast_mul, Int.cast_negOnePow]

/-! ### Binet formulas over $\mathbb{R}$ and $\mathbb{C}$ -/

/-- Real Binet formula for the integer-indexed Pell–Lucas sequence:
$Q_n = (1 + \sqrt{2})^n + (1 - \sqrt{2})^n$ for all $n \in \mathbb{Z}$. -/
theorem cast_pellLucas_real (n : ℤ) :
    (pellLucas n : ℝ) = (1 + Real.sqrt 2) ^ n + (1 - Real.sqrt 2) ^ n := by
  let α : ℝ := 1 + Real.sqrt 2
  let β : ℝ := 1 - Real.sqrt 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα : α ^ 2 = 2 * α + 1 := by dsimp [α]; linear_combination hsq
  have hβ : β ^ 2 = 2 * β + 1 := by dsimp [β]; linear_combination hsq
  have hα0 : α ≠ 0 := by positivity
  have hβ0 : β ≠ 0 := by
    intro h
    have h1 : Real.sqrt 2 = 1 := by dsimp [β] at h; linarith
    rw [h1] at hsq
    norm_num at hsq
  apply orderTwo_int_eq (f := fun m ↦ (pellLucas m : ℝ)) (g := fun m ↦ α ^ m + β ^ m)
  · simp [Int.pellLucas_zero]; norm_num
  · simp [Int.pellLucas_one, α, β]; ring
  · intro m
    dsimp only [pellLucas]
    rw [Int.pellLucas_add_two, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  · intro m
    have hm2 : α ^ (m + 2) = α ^ m * α ^ 2 := by
      rw [zpow_add₀ hα0, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hm1 : α ^ (m + 1) = α ^ m * α := by rw [zpow_add₀ hα0, zpow_one]
    have hn2 : β ^ (m + 2) = β ^ m * β ^ 2 := by
      rw [zpow_add₀ hβ0, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    have hn1 : β ^ (m + 1) = β ^ m * β := by rw [zpow_add₀ hβ0, zpow_one]
    rw [hm2, hm1, hn2, hn1, hα, hβ]
    ring

/-- Complex Binet formula for the integer-indexed Pell–Lucas sequence:
$Q_n = (1 + \sqrt{2})^n + (1 - \sqrt{2})^n$ in $\mathbb{C}$ for all $n \in \mathbb{Z}$. -/
theorem cast_pellLucas_complex (n : ℤ) :
    (pellLucas n : ℂ) =
      ((1 + Real.sqrt 2 : ℝ) : ℂ) ^ n + ((1 - Real.sqrt 2 : ℝ) : ℂ) ^ n := by
  rw [← Complex.ofReal_intCast, cast_pellLucas_real, Complex.ofReal_add, Complex.ofReal_zpow,
    Complex.ofReal_zpow]

/-! ### Positivity and growth bounds -/

/-- Uniform lower bound $2 \le Q_n$ for all $n \in \mathbb{N}$. -/
theorem two_le_pellLucasNat (n : ℕ) : 2 ≤ pellLucasNat n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.pellLucas_zero]
  | one => simp [Nat.pellLucas_one]
  | more k ih0 ih1 =>
    dsimp only [pellLucasNat] at ih0 ih1 ⊢
    rw [Nat.pellLucas_add_two]
    omega

/-- Monotonicity $Q_n \le Q_{n + 1}$ for `pellLucasNat` on $\mathbb{N}$. -/
theorem pellLucasNat_le_succ (n : ℕ) : pellLucasNat n ≤ pellLucasNat (n + 1) := by
  cases n with
  | zero => simp [Nat.pellLucas_zero, Nat.pellLucas_one]
  | succ k =>
    dsimp only [pellLucasNat]
    rw [Nat.pellLucas_add_two]
    omega

/-- Absolute value of `pellLucas n` as a natural number equals `pellLucasNat n.natAbs`. -/
theorem natAbs_pellLucas (n : ℤ) : (pellLucas n).natAbs = pellLucasNat n.natAbs := by
  dsimp only [pellLucas, pellLucasNat]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.pellLucas_natCast, Int.natAbs_natCast]
  | negSucc k =>
    rw [Int.natAbs_negSucc, Nat.succ_eq_add_one,
      show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl,
      Int.pellLucas_neg_natCast (k + 1), Int.natAbs_mul, Int.natAbs_pow]
    simp

/-- Integer absolute value identity $|Q_n| = Q_{|n|}$ for all $n \in \mathbb{Z}$. -/
theorem abs_pellLucas (n : ℤ) : |pellLucas n| = pellLucasNat n.natAbs := by
  rw [← Int.natCast_natAbs, natAbs_pellLucas]

/-- Uniform lower bound $2 \le |Q_n|$ for all $n \in \mathbb{Z}$. -/
theorem two_le_abs_pellLucas (n : ℤ) : 2 ≤ |pellLucas n| := by
  rw [abs_pellLucas]
  exact_mod_cast two_le_pellLucasNat n.natAbs

/-- Every integer-indexed Pell–Lucas number is nonzero. -/
theorem pellLucas_ne_zero (n : ℤ) : pellLucas n ≠ 0 := by
  intro h
  have hle := two_le_abs_pellLucas n
  simp [h] at hle

private lemma le_pellLucasNat (m : ℕ) : m ≤ pellLucasNat m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [Nat.pellLucas_one]
  | more k ih0 ih1 =>
    have h2 := two_le_pellLucasNat k
    dsimp only [pellLucasNat] at ih0 ih1 h2 ⊢
    rw [Nat.pellLucas_add_two]
    omega

/-- Linear growth lower bound $|n| \le |Q_n|$ in `ℕ` for all $n \in \mathbb{Z}$. -/
theorem natAbs_le_natAbs_pellLucas (n : ℤ) : n.natAbs ≤ (pellLucas n).natAbs := by
  rw [natAbs_pellLucas]
  exact le_pellLucasNat n.natAbs

/-- Consecutive absolute-value bound $|Q_{j - 1}| < 4 |Q_j|$ for all $j \in \mathbb{Z}$. -/
theorem abs_pellLucas_sub_one_lt_four_mul (j : ℤ) :
    |pellLucas (j - 1)| < 4 * |pellLucas j| := by
  rw [abs_pellLucas, abs_pellLucas]
  cases j with
  | ofNat m =>
    cases m with
    | zero =>
      simp [Nat.pellLucas_zero, Nat.pellLucas_one]
    | succ k =>
      have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [Int.ofNat_eq_natCast, hk1, Int.natAbs_natCast, Int.natAbs_natCast]
      have hle := pellLucasNat_le_succ k
      have hpos := two_le_pellLucasNat (k + 1)
      omega
  | negSucc k =>
    have hk1 : (Int.negSucc k - 1).natAbs = k + 2 := by omega
    rw [hk1, Int.natAbs_negSucc, Nat.succ_eq_add_one]
    have hle := pellLucasNat_le_succ k
    have hpos := two_le_pellLucasNat (k + 1)
    dsimp only [pellLucasNat] at hle hpos ⊢
    rw [Nat.pellLucas_add_two]
    omega

/-! ### Counterexample for the $n \ge 3$ recurrence domain -/

private def pellLucasGapSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | 2 => 0
  | n + 3 => 2 * pellLucasGapSeq (n + 2) + pellLucasGapSeq (n + 1)

/-- Restricting the Pell–Lucas recurrence $f(n) = 2 f(n - 1) + f(n - 2)$ to indices $n \ge 3$
does not determine $f(2)$: there exists a sequence $f : \mathbb{N} \to \mathbb{Z}$ with
$f(0) = 2$, $f(1) = 2$, and $f(n) = 2 f(n - 1) + f(n - 2)$ for all $n \ge 3$ such that
$f(2) \ne Q_2$ and $f(2) \ne 2 f(1) + f(0)$. -/
theorem exists_seq_rec_ge_three_ne_pellLucas :
    ∃ f : ℕ → ℤ,
      f 0 = 2 ∧ f 1 = 2 ∧
      (∀ n : ℕ, 3 ≤ n → f n = 2 * f (n - 1) + f (n - 2)) ∧
      f 2 ≠ pellLucas 2 ∧ f 2 ≠ 2 * f 1 + f 0 := by
  refine ⟨pellLucasGapSeq, rfl, rfl, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rfl
  · dsimp only [pellLucas]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.pellLucas_natCast 2, Nat.pellLucas_two]
    decide
  · decide

end Papers.arxiv_2207_06762

end
