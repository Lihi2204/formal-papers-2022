module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import Mathlib.Data.Int.ModEq

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Continuants and Finite Continued Fractions (Appendix A, Part I)

Formalization of the finite continued-fraction and Euler continuant identities of Appendix A of
Markus Perling, *Unfocused notes on the Markoff equation and
T-Singularities* (`arXiv:2210.12982v1`), built on `GenContFract.continuant`,
`GenContFract.continuantMatrix`, `GenContFract.finEvalList`, and `GenContFract.evalCF` in
`namespace Papers.arxiv_2210_12982` under standard Lean axioms.

## Main declarations

- **Ring-cast & positivity helpers**: `continuant_map_natCast`, `continuant_map_intCast`,
  `continuant_nat_pos_of_pos`, `continuant_tail_nat_pos_of_pos`.
- **Finite CFs**: `cfRat`, `cfReal`, `cfNat`, `IsCanonicalCF`, `canonicalCFNat`,
  `continuant_two`..`continuant_five`, `continuant_append_one`, `cfNat_append_one`,
  `cfNat_eq_finEvalList`, `cfNat_eq_evalCF`, `exists_isCanonicalCF_of_one_le`,
  `cfNat_inj_of_isCanonicalCF`.
- **Factorization & Cassini**: `continuant_factorization`, `continuant_cassini_matrix`,
  `continuant_cassini`, `continuant_cassini_special`.
- **Reverse congruence**: `cfNat_reverse_eq`, `continuant_tail_mul_dropLast_modEq`, `cfNat_reverse`.
- **Subtraction**: `negativecontfrac_forward`,
  `negativecontfrac_converse_aux`, `negativecontfrac_converse`,
  `negativecontfrac_converse_of_one_lt`, `exists_negativecontfrac_forward_literal_counterexample`,
  `negativecontfrac_converse_two_one_counterexample`.
- **Concatenation**: `continuant_concatenation`, `concatenationlaw`,
  `concatenationlaw_of_pos`.

## Source correspondence

- `markov_notes.tex` (`arXiv:2210.12982v1`), Appendix A
  (lines 2247–2340): Eq. (A.1) (`continuant_factorization`), Eqs. (A.2)–(A.4), Lemma A.1, and
  Proposition A.2 (`concatenationlaw`).
- Statement discrepancy (`arXiv:2210.12982v1`, line 2310): `q > q - p` swaps `q > p - q`
  (`(5, 2)` satisfies `2 > 2 - 5` with `5 / 3 = [1, 1, 2]`; see
  `exists_negativecontfrac_forward_literal_counterexample`).
- Statement discrepancy (`arXiv:2210.12982v1`, line 2311): converse `q > p - q` fails at `(2, 1)`
  (`[1, 1] = 2 / 1`; see `negativecontfrac_converse_two_one_counterexample`), restored by
  `2 ≤ a₁ ∨ rest ≠ []` or `1 < q`.
-/

public section

namespace Papers.arxiv_2210_12982

/-- Compatibility of `GenContFract.continuant` with casting `List ℕ` into a semiring `R`. -/
theorem continuant_map_natCast {R : Type*} [Semiring R] (l : List ℕ) :
    GenContFract.continuant (l.map (Nat.cast : ℕ → R)) =
      ((GenContFract.continuant l : ℕ) : R) := by
  simpa [Function.comp_def] using (GenContFract.map_continuant (Nat.castRingHom R) l).symm
/-- Compatibility of `GenContFract.continuant` with casting `List ℤ` into a ring `R`. -/
theorem continuant_map_intCast {R : Type*} [Ring R] (l : List ℤ) :
    GenContFract.continuant (l.map (Int.cast : ℤ → R)) =
      ((GenContFract.continuant l : ℤ) : R) := by
  simpa [Function.comp_def] using (GenContFract.map_continuant (Int.castRingHom R) l).symm

/-! ### 1. Low-Degree Continuants and Trailing-One Collapse -/

section LowDegreeAndCollapse
/-- Continuant of a two-element list `[x₁, x₂]`. -/
theorem continuant_two {R : Type*} [Semiring R] (x₁ x₂ : R) :
    GenContFract.continuant [x₁, x₂] = x₁ * x₂ + 1 := by simp
/-- Continuant of a three-element list `[x₁, x₂, x₃]`. -/
theorem continuant_three {R : Type*} [CommSemiring R] (x₁ x₂ x₃ : R) :
    GenContFract.continuant [x₁, x₂, x₃] = x₁ * x₂ * x₃ + x₁ + x₃ := by
  simp only [GenContFract.continuant_cons_cons, GenContFract.continuant_singleton,
    GenContFract.continuant_nil]; ring
/-- Continuant of a four-element list `[x₁, x₂, x₃, x₄]`. -/
theorem continuant_four {R : Type*} [CommSemiring R] (x₁ x₂ x₃ x₄ : R) :
    GenContFract.continuant [x₁, x₂, x₃, x₄] =
      x₁ * x₂ * x₃ * x₄ + x₁ * x₂ + x₁ * x₄ + x₃ * x₄ + 1 := by
  simp only [GenContFract.continuant_cons_cons, GenContFract.continuant_singleton,
    GenContFract.continuant_nil]; ring
/-- Continuant of a five-element list `[x₁, x₂, x₃, x₄, x₅]`. -/
theorem continuant_five {R : Type*} [CommSemiring R] (x₁ x₂ x₃ x₄ x₅ : R) :
    GenContFract.continuant [x₁, x₂, x₃, x₄, x₅] =
      x₁ * x₂ * x₃ * x₄ * x₅ + x₁ * x₂ * x₃ + x₁ * x₂ * x₅ +
        x₁ * x₄ * x₅ + x₃ * x₄ * x₅ + x₁ + x₃ + x₅ := by
  simp only [GenContFract.continuant_cons_cons, GenContFract.continuant_singleton,
    GenContFract.continuant_nil]; ring
/-- Unconditional trailing-one collapse `K(l ++ [a, 1]) = K(l ++ [a + 1])`. -/
theorem continuant_append_one {R : Type*} [Semiring R] (l : List R) (a : R) :
    GenContFract.continuant (l ++ [a, 1]) = GenContFract.continuant (l ++ [a + 1]) := by
  cases l with | nil => simp | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
    have hne' : (x :: xs) ++ [a] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [a]
    rw [show (x :: xs) ++ [a, 1] = ((x :: xs) ++ [a]) ++ [1] by simp [List.append_assoc],
      GenContFract.continuant_concat hne' 1, GenContFract.continuant_concat hne a, mul_one,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
      List.append_nil, GenContFract.continuant_concat hne (a + 1), mul_add, mul_one,
      add_right_comm]
end LowDegreeAndCollapse

/-! ### 2. Finite Continued Fractions (`cfRat`, `cfReal`, `cfNat`) and Canonical Uniqueness -/

section FiniteContinuedFractions
/-- Finite continued fraction evaluation `[l₀; l₁, ...]` on `List ℤ` as a rational number. -/
def cfRat (l : List ℤ) : ℚ :=
  ((GenContFract.continuant l : ℤ) : ℚ) / ((GenContFract.continuant l.tail : ℤ) : ℚ)
/-- Finite continued fraction evaluation `[l₀; l₁, ...]` on `List ℝ` as a real number. -/
noncomputable def cfReal (l : List ℝ) : ℝ :=
  GenContFract.continuant l / GenContFract.continuant l.tail
/-- Finite continued fraction evaluation `[l₀; l₁, ...]` on `List ℕ` as a rational number. -/
def cfNat (l : List ℕ) : ℚ :=
  ((GenContFract.continuant l : ℕ) : ℚ) / ((GenContFract.continuant l.tail : ℕ) : ℚ)
/-- Definitional quotient formula for `cfRat`. -/
theorem cfRat_def (l : List ℤ) : cfRat l =
    ((GenContFract.continuant l : ℤ) : ℚ) / ((GenContFract.continuant l.tail : ℤ) : ℚ) := by
  rfl
/-- Definitional quotient formula for `cfReal`. -/
theorem cfReal_def (l : List ℝ) :
    cfReal l = GenContFract.continuant l / GenContFract.continuant l.tail := by rfl
/-- Definitional quotient formula for `cfNat`. -/
theorem cfNat_def (l : List ℕ) : cfNat l =
    ((GenContFract.continuant l : ℕ) : ℚ) / ((GenContFract.continuant l.tail : ℕ) : ℚ) := by
  rfl
/-- Evaluation of `cfRat` on a singleton list `[a]`. -/
@[simp] theorem cfRat_singleton (a : ℤ) : cfRat [a] = (a : ℚ) := by simp [cfRat_def]
/-- Evaluation of `cfReal` on a singleton list `[a]`. -/
@[simp] theorem cfReal_singleton (a : ℝ) : cfReal [a] = a := by simp [cfReal_def]
/-- Evaluation of `cfNat` on a singleton list `[a]`. -/
@[simp] theorem cfNat_singleton (a : ℕ) : cfNat [a] = (a : ℚ) := by simp [cfNat_def]
/-- Step recurrence `cfRat (a :: b :: rest) = a + (cfRat (b :: rest))⁻¹` when `K(b :: rest) ≠ 0`. -/
@[simp] theorem cfRat_cons_cons (a : ℤ) {b : ℤ} {rest : List ℤ}
    (hne : GenContFract.continuant (b :: rest) ≠ 0) :
    cfRat (a :: b :: rest) = (a : ℚ) + (cfRat (b :: rest))⁻¹ := by
  rw [cfRat_def, cfRat_def, List.tail_cons, List.tail_cons, GenContFract.continuant_cons_cons,
    Int.cast_add, Int.cast_mul, inv_div, add_div,
    mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hne)]
/-- Step recurrence `cfReal (a :: b :: rest) = a + (cfReal (b :: rest))⁻¹` for nonzero tail. -/
@[simp] theorem cfReal_cons_cons (a : ℝ) {b : ℝ} {rest : List ℝ}
    (hne : GenContFract.continuant (b :: rest) ≠ 0) :
    cfReal (a :: b :: rest) = a + (cfReal (b :: rest))⁻¹ := by
  rw [cfReal_def, cfReal_def, List.tail_cons, List.tail_cons, GenContFract.continuant_cons_cons,
    inv_div, add_div, mul_div_cancel_right₀ _ hne]
/-- Step recurrence `cfNat (a :: b :: rest) = a + (cfNat (b :: rest))⁻¹` when `K(b :: rest) ≠ 0`. -/
@[simp] theorem cfNat_cons_cons (a : ℕ) {b : ℕ} {rest : List ℕ}
    (hne : GenContFract.continuant (b :: rest) ≠ 0) :
    cfNat (a :: b :: rest) = (a : ℚ) + (cfNat (b :: rest))⁻¹ := by
  rw [cfNat_def, cfNat_def, List.tail_cons, List.tail_cons, GenContFract.continuant_cons_cons,
    Nat.cast_add, Nat.cast_mul, inv_div, add_div,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hne)]
/-- Positivity of `GenContFract.continuant l` on a list of positive natural numbers. -/
theorem continuant_nat_pos_of_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    0 < GenContFract.continuant l := GenContFract.continuant_pos h
/-- Positivity of `GenContFract.continuant l.tail` on a list of positive natural numbers. -/
theorem continuant_tail_nat_pos_of_pos {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    0 < GenContFract.continuant l.tail :=
  continuant_nat_pos_of_pos fun x hx ↦ h x (List.mem_of_mem_tail hx)
/-- Step recurrence for `cfNat` on a list with positive tail entries. -/
theorem cfNat_cons_cons_of_pos (a : ℕ) {b : ℕ} {rest : List ℕ} (hb : 0 < b)
    (hrest : ∀ x ∈ rest, 0 < x) : cfNat (a :: b :: rest) = (a : ℚ) + (cfNat (b :: rest))⁻¹ :=
  cfNat_cons_cons a (continuant_nat_pos_of_pos fun x hx ↦
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hb) (hrest x)).ne'
/-- Step recurrence for `cfRat` on a list with positive tail entries. -/
theorem cfRat_cons_cons_of_pos (a : ℤ) {b : ℤ} {rest : List ℤ} (hb : 0 < b)
    (hrest : ∀ x ∈ rest, 0 < x) : cfRat (a :: b :: rest) = (a : ℚ) + (cfRat (b :: rest))⁻¹ :=
  cfRat_cons_cons a (GenContFract.continuant_pos fun x hx ↦
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hb) (hrest x)).ne'
/-- Step recurrence for `cfReal` on a list whose tail entries are at least `1`. -/
theorem cfReal_cons_cons_of_pos (a : ℝ) {b : ℝ} {rest : List ℝ} (hb : 1 ≤ b)
    (hrest : ∀ x ∈ rest, 1 ≤ x) : cfReal (a :: b :: rest) = a + (cfReal (b :: rest))⁻¹ :=
  cfReal_cons_cons a (GenContFract.continuant_pos fun x hx ↦
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hb) (hrest x)).ne'
/-- Compatibility of `cfRat` with casting `List ℕ` to `List ℤ`. -/
theorem cfRat_map_natCast (l : List ℕ) : cfRat (l.map (Nat.cast : ℕ → ℤ)) = cfNat l := by
  rw [cfRat_def, cfNat_def, continuant_map_natCast, ← List.map_tail, continuant_map_natCast]; simp
/-- Compatibility of `cfReal` with casting `List ℤ` to `List ℝ`. -/
theorem cfReal_map_intCast (l : List ℤ) : cfReal (l.map (Int.cast : ℤ → ℝ)) = (cfRat l : ℝ) := by
  rw [cfReal_def, cfRat_def, continuant_map_intCast, ← List.map_tail, continuant_map_intCast]; simp
/-- Compatibility of `cfReal` with casting `List ℕ` to `List ℝ`. -/
theorem cfReal_map_natCast (l : List ℕ) : cfReal (l.map (Nat.cast : ℕ → ℝ)) = (cfNat l : ℝ) := by
  rw [cfReal_def, cfNat_def, continuant_map_natCast, ← List.map_tail, continuant_map_natCast]; simp
/-- Strict inequality `K(l.tail) < K(l)` for positive lists of length at least `2`. -/
theorem continuant_tail_lt_continuant {l : List ℕ} (hlen : 2 ≤ l.length) (h : ∀ x ∈ l, 0 < x) :
    GenContFract.continuant l.tail < GenContFract.continuant l := by
  match l with
  | [] | [_] => simp at hlen
  | a :: b :: rest =>
    exact GenContFract.continuant_lt_cons (h a List.mem_cons_self) (List.cons_ne_nil b rest)
      fun x hx ↦ h x (List.mem_cons_of_mem a hx)
/-- Bézout coprimality of `K(l)` and `K(l.tail)` over `ℤ`. -/
theorem isCoprime_continuant_tail_int (l : List ℤ) :
    IsCoprime (GenContFract.continuant l) (GenContFract.continuant l.tail) := by
  cases l with | nil => simp [isCoprime_one_left] | cons a r =>
    exact GenContFract.isCoprime_continuant_cons a r
/-- Coprimality of `K(l)` and `K(l.tail)` over `ℕ`. -/
theorem coprime_continuant_tail (l : List ℕ) :
    Nat.Coprime (GenContFract.continuant l) (GenContFract.continuant l.tail) := by
  have hZ : IsCoprime ((GenContFract.continuant l : ℕ) : ℤ)
      ((GenContFract.continuant l.tail : ℕ) : ℤ) := by
    rw [← continuant_map_natCast (R := ℤ), ← continuant_map_natCast (R := ℤ), List.map_tail]
    exact isCoprime_continuant_tail_int (l.map Nat.cast)
  exact Int.isCoprime_iff_nat_coprime.mp hZ
/-- Positivity of `cfNat l` on a nonempty positive list. -/
theorem cfNat_pos {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l, 0 < x) : 0 < cfNat l := by
  cases l with | nil => exact absurd rfl hl | cons _ _ =>
    rw [cfNat_def]; exact div_pos (Nat.cast_pos.mpr (continuant_nat_pos_of_pos h))
      (Nat.cast_pos.mpr (continuant_tail_nat_pos_of_pos h))
/-- Lower bound `1 ≤ cfNat l` on a nonempty positive list. -/
theorem one_le_cfNat {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l, 0 < x) : 1 ≤ cfNat l := by
  cases l with | nil => exact absurd rfl hl | cons a rest =>
    rw [cfNat_def, List.tail_cons, one_le_div (Nat.cast_pos.mpr
      (continuant_nat_pos_of_pos fun x hx ↦ h x (List.mem_cons_of_mem a hx)))]
    exact_mod_cast GenContFract.continuant_le_cons (h a List.mem_cons_self) fun _ _ ↦ Nat.zero_le _
/-- Strict lower bound `a < cfNat (a :: rest)` when `rest` is nonempty and positive. -/
theorem head_lt_cfNat (a : ℕ) {rest : List ℕ} (hne : rest ≠ []) (h : ∀ x ∈ rest, 0 < x) :
    (a : ℚ) < cfNat (a :: rest) := by
  cases rest with | nil => exact absurd rfl hne | cons b tl =>
    rw [cfNat_cons_cons_of_pos a (h b List.mem_cons_self)
      fun x hx ↦ h x (List.mem_cons_of_mem b hx)]
    exact lt_add_of_pos_right _ (inv_pos.mpr (cfNat_pos (List.cons_ne_nil b tl) h))
/-- Strict lower bound `1 < cfNat l` for positive lists of length at least `2`. -/
theorem one_lt_cfNat_of_two_le_length {l : List ℕ} (hlen : 2 ≤ l.length) (h : ∀ x ∈ l, 0 < x) :
    1 < cfNat l := by
  match l with
  | [] | [_] => simp at hlen
  | a :: b :: rest =>
    exact lt_of_le_of_lt (by exact_mod_cast h a List.mem_cons_self : (1 : ℚ) ≤ a)
      (head_lt_cfNat a (List.cons_ne_nil b rest) fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma rat_num_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    ((p : ℚ) / q).num = (p : ℤ) ∧ ((p : ℚ) / q).den = q := by
  set r : ℚ := (p : ℚ) / q
  have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q))
  have hmulN : r.num.natAbs * q = p * r.den := by
    have hQ := (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_pos.ne')
      (Nat.cast_ne_zero.mpr hq.ne')).mp (Rat.num_div_den r)
    exact_mod_cast (by rw [Int.natAbs_of_nonneg hnn]; exact_mod_cast hQ :
      (r.num.natAbs : ℤ) * q = (p : ℤ) * r.den)
  have hnum_abs : r.num.natAbs = p := Nat.dvd_antisymm
    (r.reduced.dvd_of_dvd_mul_right ⟨q, by linarith⟩)
    (hcop.dvd_of_dvd_mul_right ⟨r.den, by linarith⟩)
  refine ⟨by rw [← Int.natAbs_of_nonneg hnn, hnum_abs], ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hq1 : q = 1 := by simpa using hcop
    have hr1 : r.den = 1 := by simp [r, hq1]
    omega
  · rw [hnum_abs] at hmulN; exact (Nat.mul_left_cancel hp hmulN).symm

/-- Reduced numerator of `cfNat l` equals `K(l)` when all tail entries are positive. -/
theorem cfNat_num_eq {l : List ℕ} (h : ∀ x ∈ l.tail, 0 < x) :
    (cfNat l).num = ((GenContFract.continuant l : ℕ) : ℤ) := by
  rw [cfNat_def]
  exact (rat_num_den_of_coprime (continuant_nat_pos_of_pos h) (coprime_continuant_tail l)).1
/-- Reduced denominator of `cfNat l` equals `K(l.tail)` when all tail entries are positive. -/
theorem cfNat_den_eq {l : List ℕ} (h : ∀ x ∈ l.tail, 0 < x) :
    (cfNat l).den = GenContFract.continuant l.tail := by
  rw [cfNat_def]
  exact (rat_num_den_of_coprime (continuant_nat_pos_of_pos h) (coprime_continuant_tail l)).2
/-- Identification of `cfNat l = p / q` for coprime `p, q` with `K(l) = p` and `K(l.tail) = q`. -/
theorem cfNat_eq_div_iff_continuant {l : List ℕ} (h : ∀ x ∈ l.tail, 0 < x) {p q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p q) : cfNat l = (p : ℚ) / q ↔
      GenContFract.continuant l = p ∧ GenContFract.continuant l.tail = q := by
  refine ⟨fun heq ↦ ?_, fun ⟨hp, hq'⟩ ↦ hp ▸ hq' ▸ cfNat_def l⟩
  have hnd := rat_num_den_of_coprime hq hcop
  have hnum : ((GenContFract.continuant l : ℕ) : ℤ) = (p : ℤ) := by
    rw [← cfNat_num_eq h, heq, hnd.1]
  exact ⟨by exact_mod_cast hnum, by rw [← cfNat_den_eq h, heq, hnd.2]⟩
/-- Trailing-one collapse `cfNat (l ++ [a, 1]) = cfNat (l ++ [a + 1])`. -/
theorem cfNat_append_one (l : List ℕ) (a : ℕ) : cfNat (l ++ [a, 1]) = cfNat (l ++ [a + 1]) := by
  rw [cfNat_def, cfNat_def, continuant_append_one]; cases l <;> simp [continuant_append_one]
/-- Trailing-one collapse `cfRat (l ++ [a, 1]) = cfRat (l ++ [a + 1])`. -/
theorem cfRat_append_one (l : List ℤ) (a : ℤ) : cfRat (l ++ [a, 1]) = cfRat (l ++ [a + 1]) := by
  rw [cfRat_def, cfRat_def, continuant_append_one]; cases l <;> simp [continuant_append_one]
/-- Trailing-one collapse `cfReal (l ++ [a, 1]) = cfReal (l ++ [a + 1])`. -/
theorem cfReal_append_one (l : List ℝ) (a : ℝ) : cfReal (l ++ [a, 1]) = cfReal (l ++ [a + 1]) := by
  rw [cfReal_def, cfReal_def, continuant_append_one]; cases l <;> simp [continuant_append_one]
/-- Identification of `cfRat` with `GenContFract.finEvalList` in `ℝ`. -/
theorem cfRat_eq_finEvalList (a : ℤ) {rest : List ℕ} (h : ∀ x ∈ rest, 0 < x) :
    (cfRat (a :: rest.map (Nat.cast : ℕ → ℤ)) : ℝ) = GenContFract.finEvalList a rest := by
  rw [GenContFract.finEvalList_eq_div_continuant a h, cfRat_def, List.tail_cons, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_intCast, ← continuant_map_intCast (R := ℝ),
    ← continuant_map_intCast (R := ℝ)]; simp [List.map_map, Function.comp_def]
/-- Identification of `cfNat` with `GenContFract.finEvalList` in `ℝ`. -/
theorem cfNat_eq_finEvalList {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l.tail, 0 < x) :
    (cfNat l : ℝ) = GenContFract.finEvalList (l.headD 0 : ℤ) l.tail := by
  cases l with | nil => exact absurd rfl hl | cons a rest =>
    rw [← cfRat_map_natCast (a :: rest), List.map_cons]; exact cfRat_eq_finEvalList (a : ℤ) h
/-- Identification of `cfRat` with `GenContFract.evalCF` in `ℚ`. -/
theorem cfRat_eq_evalCF (a : ℤ) {rest : List ℤ} (h : ∀ x ∈ rest, 0 < x) :
    cfRat (a :: rest) = GenContFract.evalCF ((a :: rest).map (Int.cast : ℤ → ℚ)) := by
  rw [cfRat_def, List.tail_cons, GenContFract.evalCF_map_intCast_eq_continuant_div a h]
/-- Identification of `cfNat` with `GenContFract.evalCF` in `ℚ`. -/
theorem cfNat_eq_evalCF {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l.tail, 0 < x) :
    cfNat l = GenContFract.evalCF (l.map (Nat.cast : ℕ → ℚ)) := by
  cases l with | nil => exact absurd rfl hl | cons a rest =>
    rw [← cfRat_map_natCast (a :: rest), List.map_cons, cfRat_eq_evalCF (a : ℤ) (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨n, hn, rfl⟩; exact Int.natCast_pos.mpr (h n hn))]
    simp [List.map_map, Function.comp_def]

/-- Canonical finite continued fraction expansions on `List ℕ`: nonempty, positive, and avoiding a
trailing `1` on lists of length at least `2`. -/
@[expose] def IsCanonicalCF (l : List ℕ) : Prop :=
  l ≠ [] ∧ (∀ x ∈ l, 0 < x) ∧ (l.length = 1 ∨ ∀ h : l ≠ [], 2 ≤ l.getLast h)
/-- Definitional characterization of `IsCanonicalCF`. -/
theorem isCanonicalCF_def (l : List ℕ) : IsCanonicalCF l ↔
    l ≠ [] ∧ (∀ x ∈ l, 0 < x) ∧ (l.length = 1 ∨ ∀ h : l ≠ [], 2 ≤ l.getLast h) := Iff.rfl
/-- A singleton `[a]` is a canonical continued fraction iff `0 < a`. -/
@[simp] theorem isCanonicalCF_singleton_iff (a : ℕ) : IsCanonicalCF [a] ↔ 0 < a := by
  simp [IsCanonicalCF]
/-- Dropping the head of `a :: b :: rest` preserves `IsCanonicalCF`. -/
theorem isCanonicalCF_tail_of_cons {a b : ℕ} {rest : List ℕ}
    (h : IsCanonicalCF (a :: b :: rest)) : IsCanonicalCF (b :: rest) := by
  refine ⟨List.cons_ne_nil b rest, fun x hx ↦ h.2.1 x (List.mem_cons_of_mem a hx), ?_⟩
  rcases h.2.2 with hlen | hlast
  · simp at hlen
  · right; intro hne; simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil a (b :: rest))

private lemma floor_cfNat_of_isCanonicalCF {a : ℕ} {rest : List ℕ}
    (h : IsCanonicalCF (a :: rest)) : ⌊cfNat (a :: rest)⌋ = (a : ℤ) := by
  cases rest with | nil => simp | cons b tl =>
    have h1 : 1 < cfNat (b :: tl) := by
      cases tl with
      | nil =>
        rcases h.2.2 with hlen | hlast
        · simp at hlen
        · simpa using (by exact_mod_cast (by simpa using hlast (List.cons_ne_nil a [b]) : 2 ≤ b) :
            (1 : ℚ) < b)
      | cons _ _ =>
        exact one_lt_cfNat_of_two_le_length (by simp) (isCanonicalCF_tail_of_cons h).2.1
    have hgt := head_lt_cfNat a (List.cons_ne_nil b tl)
      fun x hx ↦ h.2.1 x (List.mem_cons_of_mem a hx)
    have hlt : cfNat (a :: b :: tl) < (a : ℚ) + 1 := by
      rw [cfNat_cons_cons_of_pos a (h.2.1 b (by simp)) fun x hx ↦ h.2.1 x (by simp [hx])]
      linarith [(inv_lt_one₀ (zero_lt_one.trans h1)).mpr h1]
    exact Int.floor_eq_iff.mpr ⟨hgt.le, by push_cast; exact hlt⟩

/-- Uniqueness of canonical finite continued fraction expansions under `cfNat`. -/
theorem cfNat_inj_of_isCanonicalCF {l₁ l₂ : List ℕ} (h₁ : IsCanonicalCF l₁)
    (h₂ : IsCanonicalCF l₂) (heq : cfNat l₁ = cfNat l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with | nil => exact absurd rfl h₁.1 | cons a₁ r₁ ih =>
    cases l₂ with | nil => exact absurd rfl h₂.1 | cons a₂ r₂ =>
      have ha : a₁ = a₂ := by
        have hf1 := floor_cfNat_of_isCanonicalCF h₁
        rw [heq, floor_cfNat_of_isCanonicalCF h₂] at hf1; exact_mod_cast hf1.symm
      subst ha; cases r₁ with
      | nil => cases r₂ with | nil => rfl | cons b₂ t₂ =>
        have := head_lt_cfNat a₁ (List.cons_ne_nil b₂ t₂)
          fun x hx ↦ h₂.2.1 x (List.mem_cons_of_mem a₁ hx)
        simp only [cfNat_singleton] at heq; linarith
      | cons b₁ t₁ => cases r₂ with
        | nil =>
          have := head_lt_cfNat a₁ (List.cons_ne_nil b₁ t₁)
            fun x hx ↦ h₁.2.1 x (List.mem_cons_of_mem a₁ hx)
          simp only [cfNat_singleton] at heq; linarith
        | cons b₂ t₂ =>
          have htail : cfNat (b₁ :: t₁) = cfNat (b₂ :: t₂) := by
            rw [cfNat_cons_cons_of_pos a₁ (h₁.2.1 b₁ (by simp)) fun x hx ↦ h₁.2.1 x (by simp [hx]),
              cfNat_cons_cons_of_pos a₁ (h₂.2.1 b₂ (by simp)) fun x hx ↦ h₂.2.1 x (by simp [hx])]
              at heq; exact inv_inj.mp (add_left_cancel heq)
          congr 1; exact ih (isCanonicalCF_tail_of_cons h₁) (isCanonicalCF_tail_of_cons h₂) htail
/-- Equivalence `cfNat l₁ = cfNat l₂ ↔ l₁ = l₂` for canonical finite continued fraction lists. -/
theorem cfNat_eq_iff_of_canonical {l₁ l₂ : List ℕ} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (hpos₁ : ∀ a ∈ l₁, 0 < a) (hpos₂ : ∀ a ∈ l₂, 0 < a)
    (hlast₁ : l₁.length = 1 ∨ 2 ≤ l₁.getLast hl₁)
    (hlast₂ : l₂.length = 1 ∨ 2 ≤ l₂.getLast hl₂) : cfNat l₁ = cfNat l₂ ↔ l₁ = l₂ :=
  ⟨cfNat_inj_of_isCanonicalCF ⟨hl₁, hpos₁, Or.elim hlast₁ Or.inl fun h ↦ Or.inr fun _ ↦ h⟩
    ⟨hl₂, hpos₂, Or.elim hlast₂ Or.inl fun h ↦ Or.inr fun _ ↦ h⟩, fun h ↦ by rw [h]⟩

private lemma rat_inv_sub_floor_den_lt {q : ℚ} (hq : q - (⌊q⌋ : ℚ) ≠ 0) :
    (q - (⌊q⌋ : ℚ))⁻¹.den < q.den := by
  set r : ℚ := q - (⌊q⌋ : ℚ)
  have hr_pos : 0 < r :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le q) (Ne.symm (sub_ne_zero.mp hq)))
  have hr_lt : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q)
  have hden_le : r.den ≤ q.den := Nat.le_of_dvd q.den_pos (by simp [r])
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hnum_lt : r.num < (r.den : ℤ) := Int.cast_lt (R := ℚ).mp <| by
    have hlt := (div_lt_one (Nat.cast_pos.mpr r.den_pos)).mp (by rwa [Rat.num_div_den])
    simpa [Rat.num_div_den] using hlt
  have hinv_den : r⁻¹.den = r.num.natAbs := Rat.den_inv_of_ne_zero hq; omega

/-- Computable canonical finite continued fraction expansion of `q : ℚ` (faithful for `1 ≤ q`). -/
def canonicalCFNat (q : ℚ) : List ℕ :=
  if q - (⌊q⌋ : ℚ) = 0 then [⌊q⌋.toNat] else ⌊q⌋.toNat :: canonicalCFNat (q - (⌊q⌋ : ℚ))⁻¹
termination_by q.den
decreasing_by exact rat_inv_sub_floor_den_lt ‹_›
/-- Unfolding equation for `canonicalCFNat`. -/
theorem canonicalCFNat_def (q : ℚ) : canonicalCFNat q = if q - (⌊q⌋ : ℚ) = 0 then [⌊q⌋.toNat]
    else ⌊q⌋.toNat :: canonicalCFNat (q - (⌊q⌋ : ℚ))⁻¹ := by rw [canonicalCFNat]

private lemma canonicalCFNat_spec : ∀ n : ℕ, ∀ q : ℚ, q.den = n → 1 ≤ q →
    IsCanonicalCF (canonicalCFNat q) ∧ cfNat (canonicalCFNat q) = q ∧
      (1 < q → ∀ h : canonicalCFNat q ≠ [], 2 ≤ (canonicalCFNat q).getLast h) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro q hn hq1
  have hfl_one : (1 : ℤ) ≤ ⌊q⌋ := Int.le_floor.mpr (by exact_mod_cast hq1)
  have hfl_nat : (⌊q⌋.toNat : ℤ) = ⌊q⌋ := Int.toNat_of_nonneg (by omega)
  by_cases hr : q - (⌊q⌋ : ℚ) = 0
  · have hrc : canonicalCFNat q = [⌊q⌋.toNat] := by rw [canonicalCFNat_def, ite_eq_left hr]
    have hq_fl : (⌊q⌋.toNat : ℚ) = q := by
      have : (⌊q⌋ : ℚ) = q := by linarith
      rw [← this]; exact_mod_cast hfl_nat
    refine ⟨by rw [hrc, isCanonicalCF_singleton_iff]; omega, by simp [hrc, hq_fl],
      fun hq_gt _ ↦ ?_⟩
    simp only [hrc, List.getLast_singleton]
    have : (1 : ℤ) < ⌊q⌋.toNat := by exact_mod_cast (by linarith : (1 : ℚ) < ⌊q⌋.toNat)
    omega
  · have hrc : canonicalCFNat q = ⌊q⌋.toNat :: canonicalCFNat (q - (⌊q⌋ : ℚ))⁻¹ := by
      rw [canonicalCFNat_def, ite_eq_right hr]
    set r : ℚ := q - (⌊q⌋ : ℚ)
    have hr_inv_gt : 1 < r⁻¹ := (one_lt_inv₀ (sub_pos.mpr (lt_of_le_of_ne (Int.floor_le q)
      (Ne.symm (sub_ne_zero.mp hr))))).mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q))
    obtain ⟨hcan', heval', hlast'⟩ :=
      ih r⁻¹.den (hn ▸ rat_inv_sub_floor_den_lt hr) r⁻¹ rfl hr_inv_gt.le
    have hlast_tail := hlast' hr_inv_gt hcan'.1
    refine ⟨by rw [hrc, isCanonicalCF_def]; exact ⟨List.cons_ne_nil _ _, fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ by omega) (hcan'.2.1 x),
      Or.inr fun _ ↦ by simpa [List.getLast_cons hcan'.1] using hlast_tail⟩, ?_,
      fun _ _ ↦ by simpa [hrc, List.getLast_cons hcan'.1] using hlast_tail⟩
    rw [hrc]; cases htl : canonicalCFNat r⁻¹ with | nil => exact absurd htl hcan'.1 | cons y ys =>
      rw [cfNat_cons_cons_of_pos _ (hcan'.2.1 y (by rw [htl]; simp))
        (fun x hx ↦ hcan'.2.1 x (by rw [htl]; simp [hx])), ← htl, heval', inv_inv,
        (by exact_mod_cast hfl_nat : (⌊q⌋.toNat : ℚ) = ⌊q⌋)]; ring

/-- Existence of a canonical continued fraction expansion for any rational `q ≥ 1`. -/
theorem exists_isCanonicalCF_of_one_le {q : ℚ} (hq : 1 ≤ q) :
    ∃ l : List ℕ, IsCanonicalCF l ∧ cfNat l = q :=
  ⟨canonicalCFNat q, (canonicalCFNat_spec q.den q rfl hq).1,
    (canonicalCFNat_spec q.den q rfl hq).2.1⟩
end FiniteContinuedFractions

/-! ### 3. Factorization & Cassini -/

section FactorizationAndCassini
/-- Continuant factorization identity for a concatenation `u ++ v` of nonempty lists. -/
theorem continuant_factorization {R : Type*} [Semiring R] {u v : List R}
    (hu : u ≠ []) (hv : v ≠ []) : GenContFract.continuant (u ++ v) =
      GenContFract.continuant u * GenContFract.continuant v +
        GenContFract.continuant u.dropLast * GenContFract.continuant v.tail :=
  GenContFract.continuant_append_eq hu hv
/-- General matrix form of Cassini's identity over any commutative ring `R`. -/
theorem continuant_cassini_matrix {R : Type*} [CommRing R] (u v w : List R) :
    GenContFract.continuant (u ++ v ++ w) * GenContFract.continuant v =
      GenContFract.continuant (u ++ v) * GenContFract.continuant (v ++ w) + (-1 : R) ^ v.length *
        GenContFract.continuantMatrix u 0 1 * GenContFract.continuantMatrix w 1 0 := by
  set A := GenContFract.continuantMatrix u; set B := GenContFract.continuantMatrix v
  set C := GenContFract.continuantMatrix w
  rw [show GenContFract.continuant (u ++ v ++ w) = (A * B * C) 0 0 by
      rw [← GenContFract.continuantMatrix_zero_zero, GenContFract.continuantMatrix_append,
        GenContFract.continuantMatrix_append],
    show GenContFract.continuant (u ++ v) = (A * B) 0 0 by
      rw [← GenContFract.continuantMatrix_zero_zero, GenContFract.continuantMatrix_append],
    show GenContFract.continuant (v ++ w) = (B * C) 0 0 by
      rw [← GenContFract.continuantMatrix_zero_zero, GenContFract.continuantMatrix_append],
    ← GenContFract.continuantMatrix_zero_zero v, show (-1 : R) ^ v.length = B 0 0 * B 1 1 -
      B 0 1 * B 1 0 by rw [← Matrix.det_fin_two]; exact (GenContFract.det_continuantMatrix v).symm]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
/-- General Cassini identity for `K(u ++ v ++ w) * K(v)` with nonempty outer blocks `u` and `w`. -/
theorem continuant_cassini {R : Type*} [CommRing R] {u v w : List R}
    (hu : u ≠ []) (hw : w ≠ []) :
    GenContFract.continuant (u ++ v ++ w) * GenContFract.continuant v =
      GenContFract.continuant (u ++ v) * GenContFract.continuant (v ++ w) + (-1 : R) ^ v.length *
        GenContFract.continuant u.dropLast * GenContFract.continuant w.tail := by
  rw [continuant_cassini_matrix u v w, GenContFract.continuantMatrix_zero_one_eq_dropLast hu,
    GenContFract.continuantMatrix_one_zero_eq_tail hw]
/-- Special Cassini identity `K(a :: l ++ [z]) * K(l) = K(a :: l) * K(l ++ [z]) + (-1) ^ |l|`. -/
theorem continuant_cassini_special {R : Type*} [CommRing R] (a : R) (l : List R) (z : R) :
    GenContFract.continuant (a :: l ++ [z]) * GenContFract.continuant l =
      GenContFract.continuant (a :: l) * GenContFract.continuant (l ++ [z]) +
        (-1 : R) ^ l.length := by linear_combination GenContFract.continuant_mul_sub_mul a l z
end FactorizationAndCassini

/-! ### 4. Reverse Continued Fraction Congruence -/

section ReverseCongruence
/-- Reversal formula `cfNat l.reverse = K(l) / K(l.dropLast)` for nonempty `l : List ℕ`. -/
theorem cfNat_reverse_eq {l : List ℕ} (hl : l ≠ []) : cfNat l.reverse =
    ((GenContFract.continuant l : ℕ) : ℚ) / ((GenContFract.continuant l.dropLast : ℕ) : ℚ) := by
  rcases l.eq_nil_or_concat with rfl | ⟨r, z, rfl⟩
  · exact absurd rfl hl
  · rw [List.concat_eq_append, cfNat_def, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.tail_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil z []),
      List.dropLast_singleton, List.append_nil, ← GenContFract.continuant_reverse (r ++ [z]),
      ← GenContFract.continuant_reverse r, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
/-- Reverse continued fraction congruence:
`K(l.tail) * K(l.dropLast) ≡ (-1)^(l.length - 1) [ZMOD K(l)]`. -/
theorem continuant_tail_mul_dropLast_modEq {l : List ℕ} (hl : l ≠ []) :
    ((GenContFract.continuant l.tail * GenContFract.continuant l.dropLast : ℕ) : ℤ) ≡
      (-1 : ℤ) ^ (l.length - 1) [ZMOD ((GenContFract.continuant l : ℕ) : ℤ)] := by
  match l with
  | [] => exact absurd rfl hl
  | [a] => simp [Int.ModEq]
  | a :: b :: rest =>
    rcases (b :: rest).eq_nil_or_concat with hnil | ⟨m, z, hm⟩
    · exact absurd hnil (List.cons_ne_nil b rest)
    · rw [List.concat_eq_append] at hm
      have hcast_eq : ((GenContFract.continuant (a :: b :: rest) : ℕ) : ℤ) *
          ((GenContFract.continuant m : ℕ) : ℤ) - ((GenContFract.continuant (a :: m) : ℕ) : ℤ) *
          ((GenContFract.continuant (b :: rest) : ℕ) : ℤ) = (-1 : ℤ) ^ m.length := by
        rw [hm, ← List.cons_append, ← continuant_map_natCast (R := ℤ),
          ← continuant_map_natCast (R := ℤ), ← continuant_map_natCast (R := ℤ),
          ← continuant_map_natCast (R := ℤ)]
        simpa [List.length_map] using GenContFract.continuant_mul_sub_mul (a : ℤ) (m.map Nat.cast) z
      rw [show (a :: b :: rest).length - 1 = m.length + 1 by rw [hm]; simp,
        show (a :: b :: rest).dropLast = a :: m by
          rw [hm, ← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil z []),
            List.dropLast_singleton, List.append_nil], List.tail_cons, Int.modEq_iff_dvd]
      refine ⟨-((GenContFract.continuant m : ℕ) : ℤ), ?_⟩
      rw [pow_succ']; push_cast; linear_combination hcast_eq
/-- Reversed continued fraction evaluation, denominator bounds, and modular inverse relation. -/
theorem cfNat_reverse {l : List ℕ} (hl : l ≠ []) (hpos : ∀ a ∈ l, 0 < a) :
    let p := GenContFract.continuant l; let q := GenContFract.continuant l.tail
    let q' := GenContFract.continuant l.dropLast
    cfNat l.reverse = (p : ℚ) / q' ∧ 0 < q' ∧ (2 ≤ l.length → q' < p) ∧
      ((q * q' : ℤ) ≡ (-1 : ℤ) ^ (l.length - 1) [ZMOD p]) := by
  refine ⟨cfNat_reverse_eq hl,
    continuant_nat_pos_of_pos fun x hx ↦ hpos x (List.dropLast_subset l hx), fun hlen ↦ ?_,
    by simpa only [Nat.cast_mul] using continuant_tail_mul_dropLast_modEq hl⟩
  have hlt := continuant_tail_lt_continuant (by simpa using hlen)
    fun x hx ↦ hpos x (List.mem_reverse.mp hx)
  rcases l.eq_nil_or_concat with rfl | ⟨r, z, rfl⟩
  · exact absurd rfl hl
  · rw [List.concat_eq_append] at hlt ⊢
    rw [show (r ++ [z]).reverse.tail = r.reverse by simp, GenContFract.continuant_reverse,
      GenContFract.continuant_reverse] at hlt
    simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil z [])] using hlt
end ReverseCongruence

/-! ### 5. Continued-Fraction Subtraction -/

section NegativeContFrac
private lemma negativecontfrac_forward_of_two_le {p q a₁ : ℕ} {rest : List ℕ} (hq : 0 < q)
    (hqp : q < p) (heq : (p : ℚ) / ((p - q : ℕ) : ℚ) = cfNat (a₁ :: rest))
    (ha₁ : 2 ≤ a₁) (hrest : ∀ x ∈ rest, 0 < x) :
    (p : ℚ) / q = cfNat (1 :: (a₁ - 1) :: rest) := by
  have hpq_pos : (0 : ℚ) < ((p - q : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - q by omega)
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have ha₁_cast : ((a₁ - 1 : ℕ) : ℚ) = (a₁ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a₁), Nat.cast_one]
  have hsub : ((q : ℚ) / ((p - q : ℕ) : ℚ)) = cfNat ((a₁ - 1) :: rest) := by
    have hcf : cfNat (a₁ :: rest) - 1 = cfNat ((a₁ - 1) :: rest) := by
      cases rest with | nil => simp [ha₁_cast] | cons b tl =>
        rw [cfNat_cons_cons_of_pos a₁ (hrest b List.mem_cons_self)
            fun x hx ↦ hrest x (List.mem_cons_of_mem b hx),
          cfNat_cons_cons_of_pos (a₁ - 1) (hrest b List.mem_cons_self)
            fun x hx ↦ hrest x (List.mem_cons_of_mem b hx), ha₁_cast]; ring
    rw [(by exact_mod_cast (by omega : (q : ℤ) = (p : ℤ) - ((p - q : ℕ) : ℤ)) :
      (q : ℚ) = p - (p - q : ℕ)), sub_div, div_self hpq_pos.ne', heq, hcf]
  rw [cfNat_cons_cons_of_pos 1 (by omega : 0 < a₁ - 1) hrest, ← hsub, inv_div,
    (by exact_mod_cast (by omega : p = q + (p - q)) : (p : ℚ) = q + (p - q : ℕ)),
    add_div, div_self hq_pos.ne']; ring
/-- Subtraction identity expressing `p / q` as `cfNat (1 :: (a₁ - 1) :: rest)` when `0 < q < p`,
`p - q < q`, and `p / (p - q) = cfNat (a₁ :: rest)` with positive partial quotients. -/
theorem negativecontfrac_forward {p q a₁ : ℕ} {rest : List ℕ} (hq : 0 < q) (hqp : q < p)
    (hpq : p - q < q) (heq : (p : ℚ) / ((p - q : ℕ) : ℚ) = cfNat (a₁ :: rest))
    (ha₁ : 0 < a₁) (hrest : ∀ x ∈ rest, 0 < x) :
    (p : ℚ) / q = cfNat (1 :: (a₁ - 1) :: rest) := by
  have hpq_pos : (0 : ℚ) < ((p - q : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - q by omega)
  have hgt2 : (2 : ℚ) < cfNat (a₁ :: rest) := by
    rw [← heq, lt_div_iff₀ hpq_pos]; exact_mod_cast (show 2 * (p - q) < p by omega)
  have ha2 : 2 ≤ a₁ := by
    by_contra hlt; rw [show a₁ = 1 by omega] at hgt2
    cases rest with
    | nil => norm_num at hgt2
    | cons b tl =>
      rw [cfNat_cons_cons_of_pos 1 (hrest b List.mem_cons_self)
        fun x hx ↦ hrest x (List.mem_cons_of_mem b hx)] at hgt2
      linarith [inv_le_one_of_one_le₀ (one_le_cfNat (List.cons_ne_nil b tl) hrest)]
  exact negativecontfrac_forward_of_two_le hq hqp heq ha2 hrest

private lemma cfNat_one_cons_sub {p q a₁ : ℕ} {rest : List ℕ} (hq : 0 < q) (hqp : q < p)
    (heq : (p : ℚ) / q = cfNat (1 :: a₁ :: rest)) (ha₁ : 0 < a₁) (hrest : ∀ x ∈ rest, 0 < x) :
    ((p - q : ℕ) : ℚ) / q = (cfNat (a₁ :: rest))⁻¹ := by
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  rw [(by exact_mod_cast (by omega : ((p - q : ℕ) : ℤ) = (p : ℤ) - q) :
    ((p - q : ℕ) : ℚ) = p - q), sub_div, div_self hq_pos.ne', heq,
    cfNat_cons_cons_of_pos 1 ha₁ hrest]; push_cast; ring
/-- Unconditional inequality `p - q ≤ q` and shifted identity `p / (p - q) = cfNat ((a₁ + 1) :: _)`
whenever `p / q = cfNat (1 :: a₁ :: rest)` with positive entries. -/
theorem negativecontfrac_converse_aux {p q a₁ : ℕ} {rest : List ℕ} (hq : 0 < q) (hqp : q < p)
    (heq : (p : ℚ) / q = cfNat (1 :: a₁ :: rest)) (ha₁ : 0 < a₁) (hrest : ∀ x ∈ rest, 0 < x) :
    p - q ≤ q ∧ (p : ℚ) / ((p - q : ℕ) : ℚ) = cfNat ((a₁ + 1) :: rest) := by
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have hpq_pos : (0 : ℚ) < ((p - q : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - q by omega)
  have h1le : 1 ≤ cfNat (a₁ :: rest) := one_le_cfNat (List.cons_ne_nil a₁ rest) fun x hx ↦
    (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha₁) (hrest x)
  have hcf_inv := cfNat_one_cons_sub hq hqp heq ha₁ hrest
  have hleN : p - q ≤ q := by
    have hleQ : ((p - q : ℕ) : ℚ) / q ≤ 1 := by rw [hcf_inv]; exact inv_le_one_of_one_le₀ h1le
    rw [div_le_one hq_pos] at hleQ; exact_mod_cast hleQ
  have hq_div : (q : ℚ) / ((p - q : ℕ) : ℚ) = cfNat (a₁ :: rest) := by
    have h0 := congrArg Inv.inv hcf_inv; rwa [inv_div, inv_inv] at h0
  have hadd : (1 : ℚ) + cfNat (a₁ :: rest) = cfNat ((a₁ + 1) :: rest) := by
    cases rest with | nil => simp; ring | cons b tl =>
      rw [cfNat_cons_cons_of_pos a₁ (hrest b List.mem_cons_self)
          fun x hx ↦ hrest x (List.mem_cons_of_mem b hx),
        cfNat_cons_cons_of_pos (a₁ + 1) (hrest b List.mem_cons_self)
          fun x hx ↦ hrest x (List.mem_cons_of_mem b hx)]; push_cast; ring
  exact ⟨hleN,
    by rw [(by exact_mod_cast (by omega : p = (p - q) + q) : (p : ℚ) = (p - q : ℕ) + q),
      add_div, div_self hpq_pos.ne', hq_div, hadd]⟩
/-- Strict bound `p - q < q` and shifted identity `p / (p - q) = cfNat ((a₁ + 1) :: rest)` from
`p / q = cfNat (1 :: a₁ :: rest)` when `2 ≤ a₁ ∨ rest ≠ []`. -/
theorem negativecontfrac_converse {p q a₁ : ℕ} {rest : List ℕ} (hq : 0 < q) (hqp : q < p)
    (heq : (p : ℚ) / q = cfNat (1 :: a₁ :: rest)) (ha₁ : 0 < a₁) (hrest : ∀ x ∈ rest, 0 < x)
    (hcan : 2 ≤ a₁ ∨ rest ≠ []) :
    p - q < q ∧ (p : ℚ) / ((p - q : ℕ) : ℚ) = cfNat ((a₁ + 1) :: rest) := by
  refine ⟨?_, (negativecontfrac_converse_aux hq hqp heq ha₁ hrest).2⟩
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have h1lt : 1 < cfNat (a₁ :: rest) := by
    rcases hcan with ha2 | hne
    · cases rest with | nil => simpa using (by exact_mod_cast ha2 : (1 : ℚ) < a₁) | cons _ _ =>
        exact one_lt_cfNat_of_two_le_length (by simp) fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha₁) (hrest x)
    · cases rest with | nil => exact absurd rfl hne | cons _ _ =>
        exact one_lt_cfNat_of_two_le_length (by simp) fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha₁) (hrest x)
  have hltQ : ((p - q : ℕ) : ℚ) / q < 1 := by
    rw [cfNat_one_cons_sub hq hqp heq ha₁ hrest]; exact inv_lt_one_of_one_lt₀ h1lt
  rw [div_lt_one hq_pos] at hltQ; exact_mod_cast hltQ
/-- Strict bound `p - q < q` and shifted identity `p / (p - q) = cfNat ((a₁ + 1) :: rest)` for
coprime `p, q` with `1 < q < p` and `p / q = cfNat (1 :: a₁ :: rest)`. -/
theorem negativecontfrac_converse_of_one_lt {p q a₁ : ℕ} {rest : List ℕ}
    (hcop : Nat.Coprime p q) (hq : 1 < q) (hqp : q < p)
    (heq : (p : ℚ) / q = cfNat (1 :: a₁ :: rest)) (ha₁ : 0 < a₁) (hrest : ∀ x ∈ rest, 0 < x) :
    p - q < q ∧ (p : ℚ) / ((p - q : ℕ) : ℚ) = cfNat ((a₁ + 1) :: rest) := by
  have hcan : 2 ≤ a₁ ∨ rest ≠ [] := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨_, rfl⟩
    rw [show a₁ = 1 by omega] at heq
    have hp_eq : p = 2 * q := by
      exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr (by omega))).mp
        (by rw [heq]; norm_num [cfNat_def] : (p : ℚ) / q = 2)
    have hq_le : q ≤ 1 := Nat.le_of_dvd zero_lt_one
      (by rw [← hcop.gcd_eq_one, hp_eq]; exact Nat.dvd_gcd (dvd_mul_left q 2) dvd_rfl)
    omega
  exact negativecontfrac_converse (by omega) hqp heq ha₁ hrest hcan
/-- Existence of coprime integers `0 < q < p` satisfying `(q : ℤ) > (q : ℤ) - p` for which the
leading partial quotient `a₁` of `p / (p - q)` is strictly less than `2`. -/
theorem exists_negativecontfrac_forward_literal_counterexample :
    ∃ p q a₁ : ℕ, ∃ rest : List ℕ, Nat.Coprime p q ∧ 0 < q ∧ q < p ∧ (q : ℤ) > (q : ℤ) - p ∧
      (p : ℚ) / ((p - q : ℕ) : ℚ) = cfNat (a₁ :: rest) ∧ (∀ x ∈ rest, 0 < x) ∧ ¬ (2 ≤ a₁) := by
  refine ⟨5, 2, 1, [1, 2], by decide, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · norm_num [cfNat_def]
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
/-- At `(p, q) = (2, 1)`, `(2 : ℚ) / 1 = cfNat [1, 1]` holds while strict inequality `p - q < q`
fails. -/
theorem negativecontfrac_converse_two_one_counterexample :
    Nat.Coprime 2 1 ∧ (0 : ℕ) < 1 ∧ (1 : ℕ) < 2 ∧
      (2 : ℚ) / (1 : ℕ) = cfNat [1, 1] ∧ (0 : ℕ) < 1 ∧ ¬ (2 - 1 < 1) := by
  refine ⟨by decide, by omega, by omega, ?_, by omega, by omega⟩; norm_num [cfNat_def]
end NegativeContFrac

/-! ### 6. Concatenation Rule -/

section ConcatenationRule
/-- Continuant concatenation identities over an arbitrary semiring `R` for nonempty `a, b`. -/
theorem continuant_concatenation {R : Type*} [Semiring R] {a b : List R}
    (ha : a ≠ []) (hb : b ≠ []) :
    let P := GenContFract.continuant a; let Q := GenContFract.continuant a.tail
    let Q' := GenContFract.continuant a.dropLast
    let Q'' := if a.length ≤ 1 then (0 : R) else GenContFract.continuant a.tail.dropLast
    let U := GenContFract.continuant b; let V := GenContFract.continuant b.tail
    GenContFract.continuant (a ++ b) = P * U + Q' * V ∧
      GenContFract.continuant (a ++ b).tail = Q * U + Q'' * V := by
  refine ⟨continuant_factorization ha hb, ?_⟩
  cases a with | nil => exact absurd rfl ha | cons _ r =>
    simp only [List.cons_append, List.tail_cons, List.length_cons]
    cases r with | nil => simp | cons a₁ tl =>
      simp only [List.length_cons, show ¬ (tl.length + 1 + 1 ≤ 1) by omega, ite_false]
      exact continuant_factorization (List.cons_ne_nil a₁ tl) hb
/-- Concatenation rule expressing `K(a ++ b)`, `K((a ++ b).tail)`, and `cfNat (a ++ b)` for
nonempty `a, b : List ℕ`. -/
theorem concatenationlaw {a b : List ℕ} (ha_ne : a ≠ []) (hb_ne : b ≠ []) :
    let P := GenContFract.continuant a; let Q := GenContFract.continuant a.tail
    let Q' := GenContFract.continuant a.dropLast
    let Q'' := if a.length ≤ 1 then 0 else GenContFract.continuant a.tail.dropLast
    let U := GenContFract.continuant b; let V := GenContFract.continuant b.tail
    GenContFract.continuant (a ++ b) = P * U + Q' * V ∧
      GenContFract.continuant (a ++ b).tail = Q * U + Q'' * V ∧
      ((P * U + Q' * V : ℕ) : ℚ) / (Q * U + Q'' * V : ℕ) = cfNat (a ++ b) := by
  obtain ⟨h1, h2⟩ := continuant_concatenation ha_ne hb_ne
  exact ⟨h1, h2, by rw [cfNat_def, h1, h2]⟩
/-- Concatenation rule with positivity of numerator and denominator for positive `a, b : List ℕ`. -/
theorem concatenationlaw_of_pos {a b : List ℕ} (ha_ne : a ≠ []) (ha_pos : ∀ x ∈ a, 0 < x)
    (hb_ne : b ≠ []) (hb_pos : ∀ x ∈ b, 0 < x) :
    let P := GenContFract.continuant a; let Q := GenContFract.continuant a.tail
    let Q' := GenContFract.continuant a.dropLast
    let Q'' := if a.length ≤ 1 then 0 else GenContFract.continuant a.tail.dropLast
    let U := GenContFract.continuant b; let V := GenContFract.continuant b.tail
    GenContFract.continuant (a ++ b) = P * U + Q' * V ∧
      GenContFract.continuant (a ++ b).tail = Q * U + Q'' * V ∧
      0 < P * U + Q' * V ∧ 0 < Q * U + Q'' * V ∧
      ((P * U + Q' * V : ℕ) : ℚ) / (Q * U + Q'' * V : ℕ) = cfNat (a ++ b) := by
  obtain ⟨h1, h2, h3⟩ := concatenationlaw ha_ne hb_ne
  have hpos_ab : ∀ x ∈ a ++ b, 0 < x := fun x hx ↦
    (List.mem_append.mp hx).elim (ha_pos x) (hb_pos x)
  exact ⟨h1, h2, h1 ▸ continuant_nat_pos_of_pos hpos_ab,
    h2 ▸ continuant_tail_nat_pos_of_pos hpos_ab, h3⟩
end ConcatenationRule

end Papers.arxiv_2210_12982
