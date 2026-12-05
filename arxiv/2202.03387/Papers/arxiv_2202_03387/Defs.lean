module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gandolfo, Michel Rouleux,
   "Generalized Pell-Fermat equations and Pascal triangle", arXiv:2202.03387,
   https://arxiv.org/abs/2202.03387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

/-!
# Foundations for Generalized Pell-Fermat Equations and Pascal Triangle

Core definitions, asymmetric Pascal binomial coefficients, Pell-type recurrences, Diophantine
approximation predicates, Appendix `(A.2)` algebraic curves, and exact algebraic reductions for
Daniel Gandolfo and Michel Rouleux, "Generalized Pell-Fermat equations and Pascal triangle"
(`arXiv:2202.03387`).

## Main declarations

- `Papers.arxiv_2202_03387.asymChoose`: asymmetric Pascal binomial coefficients `c_{n,k}^a`
  and their Pascal recurrence (`Section 1a`, `Section 6`).
- `Papers.arxiv_2202_03387.IsEqC2`, `IsEqQ1`, `IsEqQ3`, `IsEqC3`, `IsEqC4`, `IsEqC5`,
  `IsEqC6`, `IsEqCkNat`: median and quartile simplicial equations `(C2)-(C6)` and `(Q1), (Q3)`.
- `Papers.arxiv_2202_03387.IsEqQ13`, `IsEqQ33`, `IsEqQ14`, `IsEqQ34`, `IsEqQ16`, `IsEqQ36`:
  higher-order first and third quartile equations (`Section 4`).
- `Papers.arxiv_2202_03387.polyP2`, `polyQ2`, `polyP3`, `polyP4`, `polyP5`, `polyP6`,
  `polyC6Reduced`: generalized Pell-Fermat curve polynomials from `(A.2)` and `(3.17)`.
- `Papers.arxiv_2202_03387.IsDiophantineApprox`: Diophantine approximation predicate `(2.2)`.
- `Papers.arxiv_2202_03387.c2N`, `c2M`, `q3X`, `q3Y`: integer recurrences for `(2.1)` and `(2.4)`.

## Source correspondence

- `Rama_bis.tex` Section 1a–1c (L22–L88), Section 2 (L141–L183), Section 3 (L188–L330),
  Section 4 (L332–L399), Section 6 (L432–L455), and Appendix `(A.2)` (L473–L480).

## Formalization notes

- Detailed discrepancies in `Section 4` `(4.10)-(4.12)` are recorded in
  `README.md#formalization-notes` and proved in `SimplicialRadicals.lean`.
-/

namespace Papers.arxiv_2202_03387

public section

/-- Asymmetric Pascal binomial coefficient `{n \choose k}_a = {n \choose k} + a {n-1 \choose k-1}`
for `k ≥ 1`, and `1` for `k = 0`, over any binomial ring `R`. -/
def asymChoose {R : Type*} [Ring R] [BinomialRing R] (a n : R) : ℕ → R
  | 0 => 1
  | k + 1 => Ring.choose n (k + 1) + a * Ring.choose (n - 1) k

/-- Base case `k = 0` of `asymChoose`. -/
@[simp]
theorem asymChoose_zero {R : Type*} [Ring R] [BinomialRing R] (a n : R) :
    asymChoose a n 0 = 1 := by
  rw [asymChoose]

/-- Step formula `k + 1` of `asymChoose`. -/
@[simp]
theorem asymChoose_succ {R : Type*} [Ring R] [BinomialRing R] (a n : R) (k : ℕ) :
    asymChoose a n (k + 1) = Ring.choose n (k + 1) + a * Ring.choose (n - 1) k := by
  rw [asymChoose]

/-- Pascal recurrence for the asymmetric Pascal triangle `asymChoose`. -/
theorem asymChoose_pascal {R : Type*} [CommRing R] [BinomialRing R] (a n : R) (k : ℕ) :
    asymChoose a (n + 1) (k + 1) = asymChoose a n k + asymChoose a n (k + 1) := by
  cases k with
  | zero =>
    simp only [asymChoose_succ, asymChoose_zero, Ring.choose_zero_right, mul_one]
    have h1 := Ring.choose_succ_succ n 0
    simp only [Ring.choose_zero_right] at h1
    rw [h1]
    ring
  | succ k =>
    simp only [asymChoose_succ]
    have h1 := Ring.choose_succ_succ n (k + 1)
    have h2 := Ring.choose_succ_succ (n - 1) k
    have hn : (n + 1 : R) - 1 = (n - 1) + 1 := by ring
    rw [hn, h1, h2]
    ring

/-- Explicit formula for `Ring.choose x 2` over a characteristic-zero field. -/
@[simp]
theorem ringChoose_two {R : Type*} [Field R] [CharZero R] (x : R) :
    Ring.choose x 2 = x * (x - 1) / 2 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, smul_eq_mul]
  push_cast
  ring

/-- Explicit formula for `Ring.choose x 3` over a characteristic-zero field. -/
@[simp]
theorem ringChoose_three {R : Type*} [Field R] [CharZero R] (x : R) :
    Ring.choose x 3 = x * (x - 1) * (x - 2) / 6 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, smul_eq_mul]
  push_cast
  ring

/-- Explicit formula for `Ring.choose x 4` over a characteristic-zero field. -/
@[simp]
theorem ringChoose_four {R : Type*} [Field R] [CharZero R] (x : R) :
    Ring.choose x 4 = x * (x - 1) * (x - 2) * (x - 3) / 24 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, smul_eq_mul]
  push_cast
  ring

/-- Explicit formula for `Ring.choose x 5` over a characteristic-zero field. -/
@[simp]
theorem ringChoose_five {R : Type*} [Field R] [CharZero R] (x : R) :
    Ring.choose x 5 = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) / 120 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, smul_eq_mul]
  push_cast
  ring

/-- Explicit formula for `Ring.choose x 6` over a characteristic-zero field. -/
@[simp]
theorem ringChoose_six {R : Type*} [Field R] [CharZero R] (x : R) :
    Ring.choose x 6 = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) * (x - 5) / 720 := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, smul_eq_mul]
  push_cast
  ring

/-- Explicit column `k = 1` of the asymmetric Pascal triangle: `c_{n,1}^a = n + a`. -/
theorem asymChoose_one {R : Type*} [Field R] [CharZero R] (a n : R) :
    asymChoose a n 1 = n + a := by
  simp

/-- Explicit column `k = 2` of the asymmetric Pascal triangle. -/
theorem asymChoose_two {R : Type*} [Field R] [CharZero R] (a n : R) :
    asymChoose a n 2 = n * (n - 1) / 2 + a * (n - 1) := by
  simp

/-- Explicit column `k = 3` of the asymmetric Pascal triangle. -/
theorem asymChoose_three {R : Type*} [Field R] [CharZero R] (a n : R) :
    asymChoose a n 3 = n * (n - 1) * (n - 2) / 6 + a * ((n - 1) * (n - 2) / 2) := by
  have h21 : (2 + 1 : ℕ) = 3 := rfl
  rw [asymChoose_succ, h21, ringChoose_three, ringChoose_two]
  have hsub : n - 1 - 1 = n - 2 := by ring
  rw [hsub]

/-- Integer `k`-simplicial House of Ramanujan equation `(Ck)` over `ℕ`:
`{n+k-1 \choose k} = 2 {m+k-2 \choose k} + {m+k-2 \choose k-1}` (`k ≥ 2`). -/
def IsEqCkNat (k m n : ℕ) : Prop :=
  (n + k - 1).choose k = 2 * (m + k - 2).choose k + (m + k - 2).choose (k - 1)

theorem isEqCkNat_def (k m n : ℕ) :
    IsEqCkNat k m n ↔
      (n + k - 1).choose k = 2 * (m + k - 2).choose k + (m + k - 2).choose (k - 1) := by
  rw [IsEqCkNat]

/-- Generalized `(C2)` equation: `{n+1 \choose 2} = 2 {m \choose 2} + m`. -/
def IsEqC2 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 1) 2 = 2 * Ring.choose m 2 + m

/-- Generalized first quartile `(Q1)` of `C2`: `{n+1 \choose 2} = 4 {m \choose 2} + m`. -/
def IsEqQ1 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 1) 2 = 4 * Ring.choose m 2 + m

/-- Generalized third quartile `(Q3)` of `C2`: `{n+1 \choose 2} = (4/3) {m \choose 2} + m`. -/
def IsEqQ3 {R : Type*} [Field R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 1) 2 = (4 / 3 : R) * Ring.choose m 2 + m

/-- Generalized `(C3)` equation: `{n+2 \choose 3} = 2 {m+1 \choose 3} + {m+1 \choose 2}`. -/
def IsEqC3 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 2) 3 = 2 * Ring.choose (m + 1) 3 + Ring.choose (m + 1) 2

/-- Generalized `(C4)` equation: `{n+3 \choose 4} = 2 {m+2 \choose 4} + {m+2 \choose 3}`. -/
def IsEqC4 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 3) 4 = 2 * Ring.choose (m + 2) 4 + Ring.choose (m + 2) 3

/-- Generalized `(C5)` equation: `{n+4 \choose 5} = 2 {m+3 \choose 5} + {m+3 \choose 4}`. -/
def IsEqC5 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 4) 5 = 2 * Ring.choose (m + 3) 5 + Ring.choose (m + 3) 4

/-- Generalized `(C6)` equation: `{n+5 \choose 6} = 2 {m+4 \choose 6} + {m+4 \choose 5}`. -/
def IsEqC6 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 5) 6 = 2 * Ring.choose (m + 4) 6 + Ring.choose (m + 4) 5

/-- First quartile `(Q13)` for `C3`: `{n+2 \choose 3} = 4 {m+1 \choose 3} + {m+1 \choose 2}`. -/
def IsEqQ13 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 2) 3 = 4 * Ring.choose (m + 1) 3 + Ring.choose (m + 1) 2

/-- Third quartile `(Q33)` for `C3`: `{n+2 \choose 3} = (4/3){m+1 \choose 3} + {m+1 \choose 2}`. -/
def IsEqQ33 {R : Type*} [Field R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 2) 3 = (4 / 3 : R) * Ring.choose (m + 1) 3 + Ring.choose (m + 1) 2

/-- First quartile `(Q14)` for `C4`: `{n+3 \choose 4} = 4 {m+2 \choose 4} + {m+2 \choose 3}`. -/
def IsEqQ14 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 3) 4 = 4 * Ring.choose (m + 2) 4 + Ring.choose (m + 2) 3

/-- Third quartile `(Q34)` for `C4`: `{n+3 \choose 4} = (4/3){m+2 \choose 4} + {m+2 \choose 3}`. -/
def IsEqQ34 {R : Type*} [Field R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 3) 4 = (4 / 3 : R) * Ring.choose (m + 2) 4 + Ring.choose (m + 2) 3

/-- First quartile `(Q16)` for `C6`: `{n+5 \choose 6} = 4 {m+4 \choose 6} + {m+4 \choose 5}`. -/
def IsEqQ16 {R : Type*} [Ring R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 5) 6 = 4 * Ring.choose (m + 4) 6 + Ring.choose (m + 4) 5

/-- Third quartile `(Q36)` for `C6`: `{n+5 \choose 6} = (4/3){m+4 \choose 6} + {m+4 \choose 5}`. -/
def IsEqQ36 {R : Type*} [Field R] [BinomialRing R] (m n : R) : Prop :=
  Ring.choose (n + 5) 6 = (4 / 3 : R) * Ring.choose (m + 4) 6 + Ring.choose (m + 4) 5

@[simp] theorem isEqC2_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqC2 m n ↔ Ring.choose (n + 1) 2 = 2 * Ring.choose m 2 + m := by rw [IsEqC2]

@[simp] theorem isEqQ1_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqQ1 m n ↔ Ring.choose (n + 1) 2 = 4 * Ring.choose m 2 + m := by rw [IsEqQ1]

@[simp] theorem isEqQ3_iff {R : Type*} [Field R] [BinomialRing R] (m n : R) :
    IsEqQ3 m n ↔ Ring.choose (n + 1) 2 = (4 / 3 : R) * Ring.choose m 2 + m := by rw [IsEqQ3]

@[simp] theorem isEqC3_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqC3 m n ↔ Ring.choose (n + 2) 3 = 2 * Ring.choose (m + 1) 3 + Ring.choose (m + 1) 2 := by
  rw [IsEqC3]

@[simp] theorem isEqC4_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqC4 m n ↔ Ring.choose (n + 3) 4 = 2 * Ring.choose (m + 2) 4 + Ring.choose (m + 2) 3 := by
  rw [IsEqC4]

@[simp] theorem isEqC5_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqC5 m n ↔ Ring.choose (n + 4) 5 = 2 * Ring.choose (m + 3) 5 + Ring.choose (m + 3) 4 := by
  rw [IsEqC5]

@[simp] theorem isEqC6_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqC6 m n ↔ Ring.choose (n + 5) 6 = 2 * Ring.choose (m + 4) 6 + Ring.choose (m + 4) 5 := by
  rw [IsEqC6]

@[simp] theorem isEqQ13_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqQ13 m n ↔ Ring.choose (n + 2) 3 = 4 * Ring.choose (m + 1) 3 + Ring.choose (m + 1) 2 := by
  rw [IsEqQ13]

@[simp] theorem isEqQ33_iff {R : Type*} [Field R] [BinomialRing R] (m n : R) :
    IsEqQ33 m n ↔
      Ring.choose (n + 2) 3 = (4 / 3 : R) * Ring.choose (m + 1) 3 + Ring.choose (m + 1) 2 := by
  rw [IsEqQ33]

@[simp] theorem isEqQ14_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqQ14 m n ↔ Ring.choose (n + 3) 4 = 4 * Ring.choose (m + 2) 4 + Ring.choose (m + 2) 3 := by
  rw [IsEqQ14]

@[simp] theorem isEqQ34_iff {R : Type*} [Field R] [BinomialRing R] (m n : R) :
    IsEqQ34 m n ↔
      Ring.choose (n + 3) 4 = (4 / 3 : R) * Ring.choose (m + 2) 4 + Ring.choose (m + 2) 3 := by
  rw [IsEqQ34]

@[simp] theorem isEqQ16_iff {R : Type*} [Ring R] [BinomialRing R] (m n : R) :
    IsEqQ16 m n ↔ Ring.choose (n + 5) 6 = 4 * Ring.choose (m + 4) 6 + Ring.choose (m + 4) 5 := by
  rw [IsEqQ16]

@[simp] theorem isEqQ36_iff {R : Type*} [Field R] [BinomialRing R] (m n : R) :
    IsEqQ36 m n ↔
      Ring.choose (n + 5) 6 = (4 / 3 : R) * Ring.choose (m + 4) 6 + Ring.choose (m + 4) 5 := by
  rw [IsEqQ36]

/-- Bridge from `IsEqCkNat 2` to `IsEqC2` over a field of characteristic zero. -/
theorem isEqCkNat_two_iff {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    IsEqCkNat 2 m n ↔ IsEqC2 (m : R) (n : R) := by
  rw [isEqCkNat_def, isEqC2_iff, ← Nat.cast_inj (R := R)]
  have h1 : n + 2 - 1 = n + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  have h3 : 2 - 1 = 1 := rfl
  rw [h1, h2, h3]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [← Ring.choose_natCast (R := R), Ring.choose_one_right]
  push_cast
  rfl

/-- Bridge from `IsEqCkNat 3` to `IsEqC3` over a field of characteristic zero. -/
theorem isEqCkNat_three_iff {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    IsEqCkNat 3 m n ↔ IsEqC3 (m : R) (n : R) := by
  rw [isEqCkNat_def, isEqC3_iff, ← Nat.cast_inj (R := R)]
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : m + 3 - 2 = m + 1 := by omega
  have h3 : 3 - 1 = 2 := rfl
  rw [h1, h2, h3]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [← Ring.choose_natCast (R := R)]
  push_cast
  rfl

/-- Bridge from `IsEqCkNat 4` to `IsEqC4` over a field of characteristic zero. -/
theorem isEqCkNat_four_iff {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    IsEqCkNat 4 m n ↔ IsEqC4 (m : R) (n : R) := by
  rw [isEqCkNat_def, isEqC4_iff, ← Nat.cast_inj (R := R)]
  have h1 : n + 4 - 1 = n + 3 := by omega
  have h2 : m + 4 - 2 = m + 2 := by omega
  have h3 : 4 - 1 = 3 := rfl
  rw [h1, h2, h3]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [← Ring.choose_natCast (R := R)]
  push_cast
  rfl

/-- Bridge from `IsEqCkNat 5` to `IsEqC5` over a field of characteristic zero. -/
theorem isEqCkNat_five_iff {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    IsEqCkNat 5 m n ↔ IsEqC5 (m : R) (n : R) := by
  rw [isEqCkNat_def, isEqC5_iff, ← Nat.cast_inj (R := R)]
  have h1 : n + 5 - 1 = n + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  have h3 : 5 - 1 = 4 := rfl
  rw [h1, h2, h3]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [← Ring.choose_natCast (R := R)]
  push_cast
  rfl

/-- Bridge from `IsEqCkNat 6` to `IsEqC6` over a field of characteristic zero. -/
theorem isEqCkNat_six_iff {R : Type*} [Field R] [CharZero R] (m n : ℕ) :
    IsEqCkNat 6 m n ↔ IsEqC6 (m : R) (n : R) := by
  rw [isEqCkNat_def, isEqC6_iff, ← Nat.cast_inj (R := R)]
  have h1 : n + 6 - 1 = n + 5 := by omega
  have h2 : m + 6 - 2 = m + 4 := by omega
  have h3 : 6 - 1 = 5 := rfl
  rw [h1, h2, h3]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  simp only [← Ring.choose_natCast (R := R)]
  push_cast
  rfl

/-! ### Appendix `(A.2)` Curve Polynomials -/

/-- Polynomial `P_2(x, y) = x^2 - 8 y^2 - 1` from `(2.1)` and `(A.2)`. -/
def polyP2 {R : Type*} [Ring R] (x y : R) : R := x ^ 2 - 8 * y ^ 2 - 1

/-- Polynomial `Q_2(x, y) = x^2 - 3 y^2 + 2` from `(2.3)` and `(A.2)`. -/
def polyQ2 {R : Type*} [Ring R] (x y : R) : R := x ^ 2 - 3 * y ^ 2 + 2

/-- Polynomial `P_3(x, y) = 4 x^3 - y^3 - 4 x + y` from `(3.2)` and `(A.2)`. -/
def polyP3 {R : Type*} [Ring R] (x y : R) : R := 4 * x ^ 3 - y ^ 3 - 4 * x + y

/-- Polynomial `P_4(x, y) = x^4 - 32 y^4 + 32 y^2 - 10 x^2 + 9` from `(3.6)` and `(A.2)`. -/
def polyP4 {R : Type*} [Ring R] (x y : R) : R :=
  x ^ 4 - 32 * y ^ 4 + 32 * y ^ 2 - 10 * x ^ 2 + 9

/-- Polynomial `P_5(x, y) = 16 x^5 - y^5 + 10 y^3 - 80 x^3 + 64 x - 9 y` from `(A.2)`. -/
def polyP5 {R : Type*} [Ring R] (x y : R) : R :=
  16 * x ^ 5 - y ^ 5 + 10 * y ^ 3 - 80 * x ^ 3 + 64 * x - 9 * y

/-- Polynomial `P_6(x, y) = x^6 - 2 y^6 - 35 x^4 + 40 y^4 + 259 x^2 - 128 y^2 - 225`
from `(A.2)`. -/
def polyP6 {R : Type*} [Ring R] (x y : R) : R :=
  x ^ 6 - 2 * y ^ 6 - 35 * x ^ 4 + 40 * y ^ 4 + 259 * x ^ 2 - 128 * y ^ 2 - 225

/-- Degree-3 reduced polynomial `(3.17)`: `u^3 - 2 v^3 - 35 u^2 + 40 v^2 + 259 u - 128 v - 225`. -/
def polyC6Reduced {R : Type*} [Ring R] (u v : R) : R :=
  u ^ 3 - 2 * v ^ 3 - 35 * u ^ 2 + 40 * v ^ 2 + 259 * u - 128 * v - 225

@[simp] theorem polyP2_apply {R : Type*} [Ring R] (x y : R) :
    polyP2 x y = x ^ 2 - 8 * y ^ 2 - 1 := by rw [polyP2]

@[simp] theorem polyQ2_apply {R : Type*} [Ring R] (x y : R) :
    polyQ2 x y = x ^ 2 - 3 * y ^ 2 + 2 := by rw [polyQ2]

@[simp] theorem polyP3_apply {R : Type*} [Ring R] (x y : R) :
    polyP3 x y = 4 * x ^ 3 - y ^ 3 - 4 * x + y := by rw [polyP3]

@[simp] theorem polyP4_apply {R : Type*} [Ring R] (x y : R) :
    polyP4 x y = x ^ 4 - 32 * y ^ 4 + 32 * y ^ 2 - 10 * x ^ 2 + 9 := by rw [polyP4]

@[simp] theorem polyP5_apply {R : Type*} [Ring R] (x y : R) :
    polyP5 x y = 16 * x ^ 5 - y ^ 5 + 10 * y ^ 3 - 80 * x ^ 3 + 64 * x - 9 * y := by rw [polyP5]

@[simp] theorem polyP6_apply {R : Type*} [Ring R] (x y : R) :
    polyP6 x y = x ^ 6 - 2 * y ^ 6 - 35 * x ^ 4 + 40 * y ^ 4 + 259 * x ^ 2 - 128 * y ^ 2 - 225 := by
  rw [polyP6]

@[simp] theorem polyC6Reduced_apply {R : Type*} [Ring R] (u v : R) :
    polyC6Reduced u v = u ^ 3 - 2 * v ^ 3 - 35 * u ^ 2 + 40 * v ^ 2 + 259 * u - 128 * v - 225 := by
  rw [polyC6Reduced]

theorem polyP6_eq_polyC6Reduced {R : Type*} [CommRing R] (x y : R) :
    polyP6 x y = polyC6Reduced (x ^ 2) (y ^ 2) := by
  simp only [polyP6_apply, polyC6Reduced_apply]
  ring

/-- Every generalized Pell-Fermat polynomial `P_k(x, y)` (`k ∈ {2..6}`) contains only
monomials of the same parity as `k`: `P_k(-x, -y) = (-1)^k P_k(x, y)`. -/
theorem polyP_parity {R : Type*} [CommRing R] (x y : R) :
    polyP2 (-x) (-y) = polyP2 x y ∧
      polyP3 (-x) (-y) = -polyP3 x y ∧
      polyP4 (-x) (-y) = polyP4 x y ∧
      polyP5 (-x) (-y) = -polyP5 x y ∧
      polyP6 (-x) (-y) = polyP6 x y := by
  simp only [polyP2_apply, polyP3_apply, polyP4_apply, polyP5_apply, polyP6_apply]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Each `P_k(x, y)` (`k ∈ {2..6}`, swapping `(x, y)` with sign for `k = 3, 5`) equals
`x^k - D y^k` plus unmixed univariate remainders of degree `≤ k - 2` and parity `≡ k [MOD 2]`. -/
theorem polyP_unmixed_degree {R : Type*} [CommRing R] :
    (∃ rx ry : Polynomial ℤ, rx.natDegree ≤ 0 ∧ ry.natDegree ≤ 0 ∧
        (∀ d, rx.coeff d ≠ 0 → d % 2 = 0) ∧ (∀ d, ry.coeff d ≠ 0 → d % 2 = 0) ∧
        ∀ x y : R, polyP2 x y = x ^ 2 - 8 * y ^ 2 + (rx.aeval x - ry.aeval y)) ∧
      (∃ rx ry : Polynomial ℤ, rx.natDegree ≤ 1 ∧ ry.natDegree ≤ 1 ∧
        (∀ d, rx.coeff d ≠ 0 → d % 2 = 1) ∧ (∀ d, ry.coeff d ≠ 0 → d % 2 = 1) ∧
        ∀ x y : R, -polyP3 y x = x ^ 3 - 4 * y ^ 3 + (rx.aeval x - ry.aeval y)) ∧
      (∃ rx ry : Polynomial ℤ, rx.natDegree ≤ 2 ∧ ry.natDegree ≤ 2 ∧
        (∀ d, rx.coeff d ≠ 0 → d % 2 = 0) ∧ (∀ d, ry.coeff d ≠ 0 → d % 2 = 0) ∧
        ∀ x y : R, polyP4 x y = x ^ 4 - 32 * y ^ 4 + (rx.aeval x - ry.aeval y)) ∧
      (∃ rx ry : Polynomial ℤ, rx.natDegree ≤ 3 ∧ ry.natDegree ≤ 3 ∧
        (∀ d, rx.coeff d ≠ 0 → d % 2 = 1) ∧ (∀ d, ry.coeff d ≠ 0 → d % 2 = 1) ∧
        ∀ x y : R, -polyP5 y x = x ^ 5 - 16 * y ^ 5 + (rx.aeval x - ry.aeval y)) ∧
      (∃ rx ry : Polynomial ℤ, rx.natDegree ≤ 4 ∧ ry.natDegree ≤ 4 ∧
        (∀ d, rx.coeff d ≠ 0 → d % 2 = 0) ∧ (∀ d, ry.coeff d ≠ 0 → d % 2 = 0) ∧
        ∀ x y : R, polyP6 x y = x ^ 6 - 2 * y ^ 6 + (rx.aeval x - ry.aeval y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.monomial 0 (-1), 0, Polynomial.natDegree_monomial_le _, by simp,
        fun d hd ↦ ?_, fun d hd ↦ by simp at hd, fun x y ↦ ?_⟩
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> [omega; simp at hd]
    · simp [polyP2_apply]; ring
  · refine ⟨Polynomial.monomial 1 (-1), Polynomial.monomial 1 (-4),
        Polynomial.natDegree_monomial_le _, Polynomial.natDegree_monomial_le _,
        fun d hd ↦ ?_, fun d hd ↦ ?_, fun x y ↦ ?_⟩
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> [omega; simp at hd]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> [omega; simp at hd]
    · simp [polyP3_apply]; ring
  · refine ⟨Polynomial.monomial 2 (-10) + Polynomial.monomial 0 9, Polynomial.monomial 2 (-32),
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_monomial_le _)
            ((Polynomial.natDegree_monomial_le _).trans (by decide))),
        Polynomial.natDegree_monomial_le _, fun d hd ↦ ?_, fun d hd ↦ ?_, fun x y ↦ ?_⟩
    · simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> omega
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> omega
    · simp [polyP4_apply, map_ofNat]; ring
  · refine ⟨Polynomial.monomial 3 (-10) + Polynomial.monomial 1 9,
        Polynomial.monomial 3 (-80) + Polynomial.monomial 1 64,
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_monomial_le _)
            ((Polynomial.natDegree_monomial_le _).trans (by decide))),
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_monomial_le _)
            ((Polynomial.natDegree_monomial_le _).trans (by decide))),
        fun d hd ↦ ?_, fun d hd ↦ ?_, fun x y ↦ ?_⟩
    · simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> omega
    · simp [polyP5_apply]; ring
  · refine ⟨Polynomial.monomial 4 (-35) + Polynomial.monomial 2 259 + Polynomial.monomial 0 (-225),
        Polynomial.monomial 4 (-40) + Polynomial.monomial 2 128,
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_add_le _ _).trans
            (max_le (Polynomial.natDegree_monomial_le _)
              ((Polynomial.natDegree_monomial_le _).trans (by decide))))
            ((Polynomial.natDegree_monomial_le _).trans (by decide))),
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_monomial_le _)
            ((Polynomial.natDegree_monomial_le _).trans (by decide))),
        fun d hd ↦ ?_, fun d hd ↦ ?_, fun x y ↦ ?_⟩
    · simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply] at hd
      split_ifs at hd <;> omega
    · simp [polyP6_apply, map_ofNat]; ring

/-! ### Exact Algebraic Equivalence Reductions -/

/-- `(C2)` is equivalent to `n(n+1) = 2m^2` and to `(2n+1)^2 = 8m^2 + 1` `(2.1)`. -/
theorem isEqC2_iff_polyP2 {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqC2 m n ↔ polyP2 (2 * n + 1) m = 0 := by
  simp only [isEqC2_iff, ringChoose_two, polyP2_apply]
  constructor <;> intro h
  · linear_combination 8 * h
  · linear_combination (1 / 8 : R) * h

/-- `(Q1)` is equivalent to `(4m - 1)^2 = (2n + 1)^2`. -/
theorem isEqQ1_iff_sq {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqQ1 m n ↔ (4 * m - 1) ^ 2 = (2 * n + 1) ^ 2 := by
  simp only [isEqQ1_iff, ringChoose_two]
  constructor <;> intro h
  · linear_combination -8 * h
  · linear_combination (-1 / 8 : R) * h

/-- `(Q3)` is equivalent to `3n(n+1) = 2m(2m+1)` and to `(4m+1)^2 = 3(2n+1)^2 - 2` `(2.3)`. -/
theorem isEqQ3_iff_polyQ2 {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqQ3 m n ↔ polyQ2 (4 * m + 1) (2 * n + 1) = 0 := by
  simp only [isEqQ3_iff, ringChoose_two, polyQ2_apply]
  constructor <;> intro h
  · linear_combination -24 * h
  · linear_combination (-1 / 24 : R) * h

/-- `(C3)` is equivalent to `n(n+1)(n+2) = m(m+1)(2m+1)` and to `P_3(n+1, 2m+1) = 0` `(3.2)`. -/
theorem isEqC3_iff_polyP3 {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqC3 m n ↔ polyP3 (n + 1) (2 * m + 1) = 0 := by
  simp only [isEqC3_iff, ringChoose_two, ringChoose_three, polyP3_apply]
  constructor <;> intro h
  · linear_combination 24 * h
  · linear_combination (1 / 24 : R) * h

/-- Half-integer substitution `m + 1 = p + 1/2` transforms `(C3)` into `(3.4)`:
`4 n (n + 1) (n + 2) = (2p - 1) * (2p) * (2p + 1)`, i.e., `P_3(n + 1, 2p) = 0`. -/
theorem isEqC3_half_iff {R : Type*} [Field R] [CharZero R] (p n : R) :
    IsEqC3 (p - 1 / 2) n ↔ 4 * n * (n + 1) * (n + 2) = (2 * p - 1) * (2 * p) * (2 * p + 1) := by
  rw [isEqC3_iff_polyP3]
  simp only [polyP3_apply]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- `(C4)` is equivalent to `(3.6)`: `P_4(2n+3, m+1) = 0`. -/
theorem isEqC4_iff_polyP4 {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqC4 m n ↔ polyP4 (2 * n + 3) (m + 1) = 0 := by
  simp only [isEqC4_iff, ringChoose_three, ringChoose_four, polyP4_apply]
  constructor <;> intro h
  · linear_combination 384 * h
  · linear_combination (1 / 384 : R) * h

/-- `(3.6)` reduces to `(3.7)`: `((2n+3)^2 - 5)^2 = 8 (2(m+1)^2 - 1)^2 + 8`. -/
theorem polyP4_eq_zero_iff_pell {R : Type*} [CommRing R] (x y : R) :
    polyP4 x y = 0 ↔ (x ^ 2 - 5) ^ 2 = 8 * (2 * y ^ 2 - 1) ^ 2 + 8 := by
  simp only [polyP4_apply]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- `(C5)` is equivalent to `P_5(n+2, 2m+3) = 0`. -/
theorem isEqC5_iff_polyP5 {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqC5 m n ↔ polyP5 (n + 2) (2 * m + 3) = 0 := by
  simp only [isEqC5_iff, ringChoose_four, ringChoose_five, polyP5_apply]
  constructor <;> intro h
  · linear_combination 1920 * h
  · linear_combination (1 / 1920 : R) * h

/-- `(C6)` is equivalent to `P_6(2n+5, 2m+4) = 0` and `(3.17)`. -/
theorem isEqC6_iff_polyP6 {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqC6 m n ↔ polyP6 (2 * n + 5) (2 * m + 4) = 0 := by
  simp only [isEqC6_iff, ringChoose_five, ringChoose_six, polyP6_apply]
  constructor <;> intro h
  · linear_combination 46080 * h
  · linear_combination (1 / 46080 : R) * h

/-- Quartile `(Q13)` under `m + 1 = k + 1/4` is equivalent to `(4.1)`. -/
theorem isEqQ13_iff_four_one {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ13 (k - 3 / 4) n ↔
      8 * (n + 1) ^ 3 = 4 * (2 * k - 1) ^ 3 + 8 * (n + 1) - 7 * (2 * k - 1) + 3 := by
  simp only [isEqQ13_iff, ringChoose_two, ringChoose_three]
  constructor <;> intro h
  · linear_combination 48 * h
  · linear_combination (1 / 48 : R) * h

/-- Quartile `(Q33)` under `m + 1 = k - 1/4` is equivalent to `(4.2)`. -/
theorem isEqQ33_iff_four_two {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ33 (k - 5 / 4) n ↔
      24 * (n + 1) ^ 3 = 4 * (2 * k - 1) ^ 3 + 24 * (n + 1) - 7 * (2 * k - 1) - 3 := by
  simp only [isEqQ33_iff, ringChoose_two, ringChoose_three]
  constructor <;> intro h
  · linear_combination 144 * h
  · linear_combination (1 / 144 : R) * h

/-- Sharp algebraic reduction for `(Q14)` in terms of `z = 2m + 3/2` (correcting the
polynomial coefficients printed at `Rama_bis.tex:360`). -/
theorem isEqQ14_iff_repaired {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqQ14 m n ↔
      (2 * n + 3) ^ 4 - 10 * (2 * n + 3) ^ 2 + 9 =
        4 * (2 * m + 3 / 2) ^ 4 - 22 * (2 * m + 3 / 2) ^ 2 +
          12 * (2 * m + 3 / 2) + 45 / 4 := by
  simp only [isEqQ14_iff, ringChoose_three, ringChoose_four]
  constructor <;> intro h
  · linear_combination 384 * h
  · linear_combination (1 / 384 : R) * h

/-- Sharp algebraic reduction for `(Q34)` in terms of `z = 2m + 5/2` (correcting the constant
term `-27/8` printed at `Rama_bis.tex:369` to `45/16`). -/
theorem isEqQ34_iff_repaired {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqQ34 m n ↔
      3 * ((2 * n + 3) ^ 4 - 10 * (2 * n + 3) ^ 2 + 9) =
        4 * ((2 * m + 5 / 2) ^ 4 - (11 / 2) * (2 * m + 5 / 2) ^ 2 -
          3 * (2 * m + 5 / 2) + 45 / 16) := by
  simp only [isEqQ34_iff, ringChoose_three, ringChoose_four]
  constructor <;> intro h
  · linear_combination 1152 * h
  · linear_combination (1 / 1152 : R) * h

/-- Exact algebraic reduction for `(Q36)` in terms of `w = 2m + 8`. -/
theorem isEqQ36_iff_expanded {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqQ36 m n ↔
      3 * ((2 * n + 5) ^ 6 - 35 * (2 * n + 5) ^ 4 + 259 * (2 * n + 5) ^ 2 - 225) =
        4 * ((2 * m + 8) ^ 6 - 21 * (2 * m + 8) ^ 5 + 160 * (2 * m + 8) ^ 4 -
          540 * (2 * m + 8) ^ 3 + 784 * (2 * m + 8) ^ 2 - 384 * (2 * m + 8)) := by
  simp only [isEqQ36_iff, ringChoose_five, ringChoose_six]
  constructor <;> intro h
  · linear_combination 138240 * h
  · linear_combination (1 / 138240 : R) * h

/-- Under `m + 4 = k + 1/4` (`m = k - 15/4`, correcting the index shift `m + 8` printed at
`Rama_bis.tex:382,384` so `2m + 8 - 7/2 = 2k - 3`), `(Q36)` reduces to `(4.12)`. -/
theorem isEqQ36_iff_four_twelve {R : Type*} [Field R] [CharZero R] (k n : R) :
    IsEqQ36 (k - 15 / 4) n ↔
      3 * (2 * n + 5) ^ 6 - 105 * (2 * n + 5) ^ 4 + 777 * (2 * n + 5) ^ 2 =
        4 * (2 * k - 3) ^ 6 - 95 * (2 * k - 3) ^ 4 - 60 * (2 * k - 3) ^ 3 +
          (1939 / 4 : R) * (2 * k - 3) ^ 2 + (1500 / 4 : R) * (2 * k - 3) + 6075 / 16 := by
  rw [isEqQ36_iff_expanded]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-! ### Diophantine Approximation & Explicit Pell Sequences `(2.1)`, `(2.2)`, `(2.4)` -/

/-- Diophantine approximation `(2.2)`: `0 < q` and `|x - p/q| < 1/q^2`. -/
def IsDiophantineApprox (x : ℝ) (p q : ℤ) : Prop :=
  0 < q ∧ |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2

@[simp]
theorem isDiophantineApprox_iff (x : ℝ) (p q : ℤ) :
    IsDiophantineApprox x p q ↔ 0 < q ∧ |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  rw [IsDiophantineApprox]

/-- Sequence `(n_\alpha, m_\alpha)` of solutions to `(C2)` in `(2.1)` defined recursively. -/
def c2Pair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | α + 1 =>
    let (n, m) := c2Pair α
    (3 * n + 4 * m + 1, 2 * n + 3 * m + 1)

/-- The `n_\alpha` sequence from `(2.1)`. -/
def c2N (α : ℕ) : ℕ := (c2Pair α).1

/-- The `m_\alpha` sequence from `(2.1)`. -/
def c2M (α : ℕ) : ℕ := (c2Pair α).2

theorem c2N_def (α : ℕ) : c2N α = (c2Pair α).1 := by rw [c2N]
theorem c2M_def (α : ℕ) : c2M α = (c2Pair α).2 := by rw [c2M]

@[simp] theorem c2Pair_zero : c2Pair 0 = (0, 0) := by rw [c2Pair]
@[simp] theorem c2Pair_succ (α : ℕ) :
    c2Pair (α + 1) = (3 * c2N α + 4 * c2M α + 1, 2 * c2N α + 3 * c2M α + 1) := by
  rw [c2Pair, c2N_def, c2M_def]

@[simp] theorem c2N_zero : c2N 0 = 0 := by rw [c2N_def, c2Pair_zero]
@[simp] theorem c2M_zero : c2M 0 = 0 := by rw [c2M_def, c2Pair_zero]

@[simp] theorem c2N_succ (α : ℕ) : c2N (α + 1) = 3 * c2N α + 4 * c2M α + 1 := by
  rw [c2N_def, c2Pair_succ]

@[simp] theorem c2M_succ (α : ℕ) : c2M (α + 1) = 2 * c2N α + 3 * c2M α + 1 := by
  rw [c2M_def, c2Pair_succ]

/-- Every `(c2N α, c2M α)` satisfies the Pell equation `(2n + 1)^2 = 8m^2 + 1`. -/
theorem c2_pell_identity (α : ℕ) :
    (2 * (c2N α : ℤ) + 1) ^ 2 = 8 * (c2M α : ℤ) ^ 2 + 1 := by
  induction α with
  | zero => simp
  | succ α ih =>
    simp only [c2N_succ, c2M_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linear_combination ih

/-- Every `(c2N α, c2M α)` satisfies `(C2)`. -/
theorem isEqC2_c2Pair {R : Type*} [Field R] [CharZero R] (α : ℕ) :
    IsEqC2 (c2M α : R) (c2N α : R) := by
  rw [isEqC2_iff_polyP2, polyP2_apply]
  have h := congrArg (Int.cast (R := R)) (c2_pell_identity α)
  push_cast at h
  linear_combination h

/-- Sequence `(x_\alpha, y_\alpha)` of solutions to `y^2 = 3 x^2 - 2` from `(2.4)`
(indexed by `k = α - 1`, so `(q3X 0, q3Y 0) = (1, 1)` corresponds to `α = 1`). -/
def q3Pair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let (x, y) := q3Pair k
    (2 * x + y, 3 * x + 2 * y)

/-- The `x_\alpha` sequence (`q3X (α - 1)` for `α ≥ 1`) from `(2.4)`. -/
def q3X (k : ℕ) : ℕ := (q3Pair k).1

/-- The `y_\alpha` sequence (`q3Y (α - 1)` for `α ≥ 1`) from `(2.4)`. -/
def q3Y (k : ℕ) : ℕ := (q3Pair k).2

theorem q3X_def (k : ℕ) : q3X k = (q3Pair k).1 := by rw [q3X]
theorem q3Y_def (k : ℕ) : q3Y k = (q3Pair k).2 := by rw [q3Y]

@[simp] theorem q3Pair_zero : q3Pair 0 = (1, 1) := by rw [q3Pair]
@[simp] theorem q3Pair_succ (k : ℕ) :
    q3Pair (k + 1) = (2 * q3X k + q3Y k, 3 * q3X k + 2 * q3Y k) := by
  rw [q3Pair, q3X_def, q3Y_def]

@[simp] theorem q3X_zero : q3X 0 = 1 := by rw [q3X_def, q3Pair_zero]
@[simp] theorem q3Y_zero : q3Y 0 = 1 := by rw [q3Y_def, q3Pair_zero]
@[simp] theorem q3X_succ (k : ℕ) : q3X (k + 1) = 2 * q3X k + q3Y k := by
  rw [q3X_def, q3Pair_succ]
@[simp] theorem q3Y_succ (k : ℕ) : q3Y (k + 1) = 3 * q3X k + 2 * q3Y k := by
  rw [q3Y_def, q3Pair_succ]

/-- Every `(q3X k, q3Y k)` satisfies `y^2 = 3x^2 - 2`. -/
theorem q3_pell_identity (k : ℕ) :
    (q3Y k : ℤ) ^ 2 = 3 * (q3X k : ℤ) ^ 2 - 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [q3X_succ, q3Y_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination ih

end

end Papers.arxiv_2202_03387
