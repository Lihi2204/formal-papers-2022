module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "A Class of Fractions adding
   how Pupils wish", arXiv:2211.12844 (v1), https://arxiv.org/abs/2211.12844. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fraction Operations and Basic Algebraic Properties

Formalizes the classical and non-standard binary fraction operations introduced in Section 1 of
Martin Himmel, *A Class of Fractions adding how Pupils wish* (`arXiv:2211.12844v1`):

- Classical fraction addition `fracAdd`: `(a / b) + (α / β) = (a * β + α * b) / (b * β)`.
- Classical fraction multiplication `fracMul`: `(a / b) * (α / β) = (a * α) / (b * β)`.
- Dual multiplication (pupil fraction addition) `pupilAdd`: `(a + α) / (b + β)`.
- Dual addition of the first kind `dualAddFirst`: `(a + β * α + b) / (b + β)`.
- Dual addition of the second kind `dualAddSecond`: `((a + β) * (α + b)) / (b + β)`.

## Main declarations

- `Papers.arxiv_2211_12844.fracAdd`, `Papers.arxiv_2211_12844.fracMul`
- `Papers.arxiv_2211_12844.pupilAdd`, `Papers.arxiv_2211_12844.dualAddFirst`,
  `Papers.arxiv_2211_12844.dualAddSecond`
- `Papers.arxiv_2211_12844.pupilAdd_self`: idempotency of dual multiplication.
- `Papers.arxiv_2211_12844.dualAddSecond_comm`: unconditional commutativity of dual addition of
  the second kind.
- `Papers.arxiv_2211_12844.dualAddFirst_comm_iff`: characterization of commutativity for dual
  addition of the first kind.
- `Papers.arxiv_2211_12844.dualAddSecond_zero_num_eq_half_harmonicMean`: connection between
  `dualAddSecond` on zero-numerator fractions and `harmonicMean`.

## Source correspondence

- `Fractions.tex`, Section 1 (equations (1.1), (1.2), and the definitions and remarks on dual
  multiplication, dual addition of first and second kind, and harmonic means).
- In Section 1 (line 113), the source prints `x \oplus x = x` for the idempotency of dual
  multiplication `⊙` before `⊕` is introduced; here idempotency is proved as `pupilAdd_self`.
  Discrepancies in the commutativity and harmonic-mean remarks (lines 134–152) are documented in
  `Papers/arxiv_2211_12844/README.md` (`## Formalization Notes`, items 1–2).
-/

@[expose] public section

namespace Papers.arxiv_2211_12844

open NumericalAnalysis.DiscontinuousGalerkin

section FieldOperations

variable {K : Type*} [Field K]

/-- Classical addition of two fraction representations `(a, b)` and `(α, β)`:
`(a * β + α * b) / (b * β)`. -/
def fracAdd (a b α β : K) : K :=
  (a * β + α * b) / (b * β)

/-- Classical multiplication of two fraction representations `(a, b)` and `(α, β)`:
`(a * α) / (b * β)`. -/
def fracMul (a b α β : K) : K :=
  (a * α) / (b * β)

/-- Dual multiplication (pupil fraction addition) of `(a, b)` and `(α, β)`:
`(a + α) / (b + β)`. -/
def pupilAdd (a b α β : K) : K :=
  (a + α) / (b + β)

/-- Dual fraction addition of the first kind of `(a, b)` and `(α, β)`:
`(a + β * α + b) / (b + β)`. -/
def dualAddFirst (a b α β : K) : K :=
  (a + β * α + b) / (b + β)

/-- Dual fraction addition of the second kind of `(a, b)` and `(α, β)`:
`((a + β) * (α + b)) / (b + β)`. -/
def dualAddSecond (a b α β : K) : K :=
  ((a + β) * (α + b)) / (b + β)

@[simp]
theorem fracAdd_def (a b α β : K) :
    fracAdd a b α β = (a * β + α * b) / (b * β) :=
  rfl

@[simp]
theorem fracMul_def (a b α β : K) :
    fracMul a b α β = (a * α) / (b * β) :=
  rfl

@[simp]
theorem pupilAdd_def (a b α β : K) :
    pupilAdd a b α β = (a + α) / (b + β) :=
  rfl

@[simp]
theorem dualAddFirst_def (a b α β : K) :
    dualAddFirst a b α β = (a + β * α + b) / (b + β) :=
  rfl

@[simp]
theorem dualAddSecond_def (a b α β : K) :
    dualAddSecond a b α β = ((a + β) * (α + b)) / (b + β) :=
  rfl

/-- Classical fraction addition agrees with field addition `a / b + α / β` whenever `b ≠ 0` and
`β ≠ 0`. -/
theorem fracAdd_eq_div_add_div {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) :
    fracAdd a b α β = a / b + α / β := by
  simp only [fracAdd_def]
  field_simp [hb, hβ]

/-- Classical fraction multiplication agrees with field multiplication `(a / b) * (α / β)`. -/
theorem fracMul_eq_div_mul_div (a b α β : K) :
    fracMul a b α β = (a / b) * (α / β) := by
  simp only [fracMul_def]
  rw [div_mul_div_comm]

/-- Classical fraction addition is symmetric in the two representations `(a, b)` and `(α, β)`. -/
theorem fracAdd_comm (a b α β : K) :
    fracAdd a b α β = fracAdd α β a b := by
  simp only [fracAdd_def]
  ring

/-- Classical fraction multiplication is symmetric in the two representations `(a, b)` and
`(α, β)`. -/
theorem fracMul_comm (a b α β : K) :
    fracMul a b α β = fracMul α β a b := by
  simp only [fracMul_def]
  ring

/-- Dual multiplication (pupil fraction addition) is commutative in the representations. -/
theorem pupilAdd_comm (a b α β : K) :
    pupilAdd a b α β = pupilAdd α β a b := by
  simp only [pupilAdd_def, add_comm]

/-- Dual multiplication (pupil fraction addition) is idempotent: `(a / b) ⊙ (a / b) = a / b`
whenever `2 ≠ 0` in `K`. -/
theorem pupilAdd_self [NeZero (2 : K)] (a b : K) :
    pupilAdd a b a b = a / b := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  simp only [pupilAdd_def, ← two_mul]
  exact mul_div_mul_left a b h2

/-- Dual fraction addition of the second kind `⊞` is unconditionally symmetric in `(a, b)` and
`(α, β)`. -/
theorem dualAddSecond_comm (a b α β : K) :
    dualAddSecond a b α β = dualAddSecond α β a b := by
  simp only [dualAddSecond_def]
  ring

/-- Characterization of commutativity for dual fraction addition of the first kind `⊕`:
when `b + β ≠ 0`, `dualAddFirst a b α β = dualAddFirst α β a b` if and only if
`a * (b - 1) - b = α * (β - 1) - β`. -/
theorem dualAddFirst_comm_iff {a b α β : K} (hbβ : b + β ≠ 0) :
    dualAddFirst a b α β = dualAddFirst α β a b ↔
      a * (b - 1) - b = α * (β - 1) - β := by
  have hβb : β + b ≠ 0 := by rwa [add_comm]
  simp only [dualAddFirst_def]
  rw [div_eq_div_iff hbβ hβb]
  have hmul :
      (a + β * α + b) * (β + b) = (α + b * a + β) * (b + β) ↔
        a + β * α + b = α + b * a + β := by
    constructor
    · intro h
      exact mul_right_cancel₀ hβb (by simpa [add_comm] using h)
    · intro h
      rw [h, add_comm β b]
  rw [hmul]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Integer denominator specialization (`b = β = 1`): `a * (1 - 1) - 1 = α * (1 - 1) - 1` holds
identically for all numerators `a, α`, so `dualAddFirst a 1 α 1 = dualAddFirst α 1 a 1`. -/
theorem dualAddFirst_comm_one_den (a α : K) :
    dualAddFirst a 1 α 1 = dualAddFirst α 1 a 1 := by
  simp only [dualAddFirst_def]
  ring

/-- Unit-numerator specialization (`a = α = 1`): dual addition of the first kind `⊕` commutes
for all denominators `b, β`. -/
theorem dualAddFirst_comm_one_num (b β : K) :
    dualAddFirst 1 b 1 β = dualAddFirst 1 β 1 b := by
  simp only [dualAddFirst_def]
  ring

/-- Evaluating dual fraction addition of the second kind on zero numerators yields
`(b * β) / (b + β)`. -/
theorem dualAddSecond_zero_num (b β : K) :
    dualAddSecond (0 : K) b (0 : K) β = (b * β) / (b + β) := by
  simp only [dualAddSecond_def, zero_add]
  ring

end FieldOperations

section RealHarmonicMean

/-- Over `ℝ`, dual fraction addition of the second kind on zero numerators equals both
`1 / (1 / b + 1 / β)` (for `b, β ≠ 0`, `b + β ≠ 0`) and one-half of the harmonic mean
`harmonicMean b β = 2 * b * β / (b + β)`. -/
theorem dualAddSecond_zero_num_eq_inv_sum {b β : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    dualAddSecond 0 b 0 β = 1 / (1 / b + 1 / β) := by
  rw [dualAddSecond_zero_num]
  field_simp [hb, hβ, hbβ]
  rw [add_comm b β, div_self (by rwa [add_comm])]

/-- Over `ℝ`, `dualAddSecond 0 b 0 β` equals `harmonicMean b β / 2`. -/
theorem dualAddSecond_zero_num_eq_half_harmonicMean (b β : ℝ) :
    dualAddSecond 0 b 0 β = harmonicMean b β / 2 := by
  rw [dualAddSecond_zero_num, harmonicMean_def]
  ring

end RealHarmonicMean

end Papers.arxiv_2211_12844
