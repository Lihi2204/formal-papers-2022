module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.Polynomial.IntValued

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

/-!
# Integer-Valued Coefficient Polynomials and Explicit Character-Count Polynomials

This module establishes the polynomial algebra supporting the explicit counting formulas for
irreducible characters of degrees $q$, $q^2$, and $q^3$ in the upper unitriangular groups
$U_n(\mathbf{F}_q)$ from Maria Loukaki's paper (`arXiv:2201.07071v1`).

We first prove that any rational polynomial of degree at most $m$ taking integer values at $m + 1$
consecutive integers is integer-valued on all of $\mathbb{Z}$. Applying this criterion at
$n = 7, 8, 9, 10$ shows that the six rational coefficient polynomials $A_n, B_n, C_n, D_n, E_n, F_n$
appearing in the degree-$q^3$ formula are integer-valued, yielding well-defined integer sequences.
Finally, we define the explicit polynomials in $\mathbb{Z}[X]$ (verifying Lehrer's polynomiality
form for $e = 1, 2, 3$) together with their nonnegative-coefficient counterparts in $\mathbb{N}[X]$
evaluated at $q - 1$ (verifying Isaacs' shifted-positivity form for $e = 1, 2, 3$), and prove all
algebraic base evaluations and recurrence identities satisfied by these polynomials.

## Main declarations

* `Papers.arxiv_2201_07071.mem_intValuedInt_of_eval_consecutive` and
  `Papers.arxiv_2201_07071.exists_int_eval_of_eval_consecutive`: consecutive-integer criterion for
  membership
  in `Polynomial.intValuedInt`.
* `Papers.arxiv_2201_07071.degThreeCoeffA`, `Papers.arxiv_2201_07071.degThreeCoeffB`,
  `Papers.arxiv_2201_07071.degThreeCoeffC`,
  `Papers.arxiv_2201_07071.degThreeCoeffD`, `Papers.arxiv_2201_07071.degThreeCoeffE`,
  `Papers.arxiv_2201_07071.degThreeCoeffF`: the six
  rational coefficient polynomials in `ℚ[X]`, their membership in `Polynomial.intValuedInt`, and
  their integer-valued evaluations `Papers.arxiv_2201_07071.degThreeCoeffAInt` through
  `Papers.arxiv_2201_07071.degThreeCoeffFInt`.
* `Papers.arxiv_2201_07071.degOnePoly`, `Papers.arxiv_2201_07071.degTwoPoly`,
  `Papers.arxiv_2201_07071.degThreePoly`: explicit
  polynomials in `ℤ[X]` for the numbers of irreducible characters of $U_n(\mathbf{F}_q)$ of
  degrees $q$, $q^2$, and $q^3$.
* `Papers.arxiv_2201_07071.degOneShiftPoly`, `Papers.arxiv_2201_07071.degTwoShiftPoly`,
  `Papers.arxiv_2201_07071.degThreeShiftPoly`:
  explicit polynomials in `ℕ[X]` whose evaluations at $q - 1$ coincide with the evaluations of
  `degOnePoly`, `degTwoPoly`, and `degThreePoly` at $q$ for every $q \ge 1$.
* `Papers.arxiv_2201_07071.eval_degOnePoly_recurrence`,
  `Papers.arxiv_2201_07071.eval_degTwoPoly_recurrence`,
  `Papers.arxiv_2201_07071.eval_degTwoPoly_diff`,
  `Papers.arxiv_2201_07071.eval_degThreePoly_recurrence`: algebraic
  recurrence and difference identities for the character-count polynomials.

## Source correspondence

* `arXiv:2201.07071v1` (`main.tex`):
  * Acknowledgments (lines 171–174) -> `Papers.arxiv_2201_07071.degOneShiftPoly`,
    `Papers.arxiv_2201_07071.degTwoShiftPoly`,
    `Papers.arxiv_2201_07071.degThreeShiftPoly`,
    `Papers.arxiv_2201_07071.eval_degOneShiftPoly_eq_eval_degOnePoly`,
    `Papers.arxiv_2201_07071.eval_degTwoShiftPoly_eq_eval_degTwoPoly`,
    `Papers.arxiv_2201_07071.eval_degThreeShiftPoly_eq_eval_degThreePoly`.
  * Eq. (5.1) (lines 464–469) -> `Papers.arxiv_2201_07071.degOnePoly`,
    `Papers.arxiv_2201_07071.eval_degOnePoly_three`,
    `Papers.arxiv_2201_07071.eval_degOnePoly_four`,
    `Papers.arxiv_2201_07071.eval_degOnePoly_recurrence`.
  * Eq. (5.2), Eq. (5.3) (lines 472–481) -> `Papers.arxiv_2201_07071.degTwoPoly`,
    `Papers.arxiv_2201_07071.eval_degTwoPoly_four`,
    `Papers.arxiv_2201_07071.eval_degTwoPoly_five`,
    `Papers.arxiv_2201_07071.eval_degTwoPoly_recurrence`,
    `Papers.arxiv_2201_07071.eval_degTwoPoly_recurrence_degOne`.
  * Eq. (7.1), Eq. (7.3), Eq. (7.4), Eq. (7.5) (lines 580–620) ->
    `Papers.arxiv_2201_07071.degThreeCoeffA`–`Papers.arxiv_2201_07071.degThreeCoeffF`,
    `Papers.arxiv_2201_07071.degThreeCoeffAInt`–`Papers.arxiv_2201_07071.degThreeCoeffFInt`,
    `Papers.arxiv_2201_07071.degThreePoly`, `Papers.arxiv_2201_07071.eval_degTwoPoly_diff`,
    `Papers.arxiv_2201_07071.eval_degThreePoly_five`,
    `Papers.arxiv_2201_07071.eval_degThreePoly_six`,
    `Papers.arxiv_2201_07071.eval_degThreePoly_seven`,
    `Papers.arxiv_2201_07071.eval_degThreePoly_recurrence`,
    `Papers.arxiv_2201_07071.eval_degThreePoly_recurrence_degTwo`.
  * Lemma 1 (lines 623–643) ->
    `Papers.arxiv_2201_07071.mem_intValuedInt_of_eval_consecutive`,
    `Papers.arxiv_2201_07071.exists_int_eval_of_eval_consecutive`,
    `Papers.arxiv_2201_07071.degThreeCoeffA_mem_intValuedInt` through
    `Papers.arxiv_2201_07071.degThreeCoeffF_mem_intValuedInt`.
-/

@[expose] public section

namespace Papers.arxiv_2201_07071

open Polynomial

/-! ### Consecutive-integer criterion for integer-valued polynomials -/

section ConsecutiveCriterion

/-- A polynomial `P : ℚ[X]` of degree at most `m` that takes integer values at `m + 1`
consecutive integers `k, k + 1, …, k + m` belongs to `intValuedInt`. -/
theorem mem_intValuedInt_of_eval_consecutive (P : ℚ[X]) (m : ℕ) (hm : P.natDegree ≤ m)
    (k : ℤ) (hk : ∀ j : ℕ, j ≤ m → P.eval ((k + j : ℤ) : ℚ) ∈ Set.range (algebraMap ℤ ℚ)) :
    P ∈ intValuedInt := by
  let Q : ℚ[X] := P.comp (X + C (k : ℚ))
  have hQdeg : Q.natDegree ≤ m := by
    calc Q.natDegree
        ≤ P.natDegree * (X + C (k : ℚ)).natDegree := natDegree_comp_le
      _ ≤ m * 1 := by
        rw [natDegree_X_add_C]
        exact Nat.mul_le_mul_right 1 hm
      _ = m := mul_one m
  have hQmem : Q ∈ intValued ℤ ℚ := by
    refine ((mem_intValued_int_tfae ℚ Q).out 2 1).mp fun j hj ↦ ?_
    have hj' : j ≤ m := hj.trans hQdeg
    have heval : Q.eval (j : ℚ) = P.eval ((k + j : ℤ) : ℚ) := by
      simp [Q, add_comm]
    rw [heval]
    exact hk j hj'
  have hPeq : P = Q.comp (X + C (algebraMap ℤ ℚ (-k))) := by
    simp only [Q, comp_assoc, add_comp, X_comp, C_comp, eq_intCast, Int.cast_neg]
    have hlin : (X + C (-(k : ℚ)) + C (k : ℚ) : ℚ[X]) = X := by
      rw [add_assoc, ← C_add, neg_add_cancel, C_0, add_zero]
    rw [hlin, comp_X]
  rw [hPeq]
  exact comp_X_add_C_algebraMap_mem_intValued hQmem (-k)

/-- Under the hypotheses of `mem_intValuedInt_of_eval_consecutive`, the evaluation `P.eval (n : ℚ)`
is an integer for every `n : ℤ`. -/
theorem exists_int_eval_of_eval_consecutive (P : ℚ[X]) (m : ℕ) (hm : P.natDegree ≤ m)
    (k : ℤ) (hk : ∀ j : ℕ, j ≤ m → P.eval ((k + j : ℤ) : ℚ) ∈ Set.range (algebraMap ℤ ℚ))
    (n : ℤ) :
    ∃ z : ℤ, (z : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨z, hz⟩ := mem_intValuedInt_of_eval_consecutive P m hm k hk n
  exact ⟨z, by simpa only [eq_intCast] using hz⟩

end ConsecutiveCriterion

/-! ### The six rational coefficient polynomials for degree `q^3` -/

section DegThreeCoeffs

/-- The `q^5`-coefficient polynomial `A(X) = X - 7` in `ℚ[X]`. -/
noncomputable def degThreeCoeffA : ℚ[X] :=
  X - 7

/-- Definitional unfolding of `degThreeCoeffA`. -/
theorem degThreeCoeffA_def : degThreeCoeffA = X - 7 := rfl

/-- Evaluation formula for `degThreeCoeffA`. -/
@[grind =] theorem eval_degThreeCoeffA (x : ℚ) :
    degThreeCoeffA.eval x = x - 7 := by
  simp [degThreeCoeffA_def]

/-- The `q^4`-coefficient polynomial `B(X) = 3 + (X - 7)(X - 6)` in `ℚ[X]`. -/
noncomputable def degThreeCoeffB : ℚ[X] :=
  3 + (X - 7) * (X - 6)

/-- Definitional unfolding of `degThreeCoeffB`. -/
theorem degThreeCoeffB_def : degThreeCoeffB = 3 + (X - 7) * (X - 6) := rfl

/-- Evaluation formula for `degThreeCoeffB`. -/
@[grind =] theorem eval_degThreeCoeffB (x : ℚ) :
    degThreeCoeffB.eval x = 3 + (x - 7) * (x - 6) := by
  simp [degThreeCoeffB_def]

/-- The `q^3`-coefficient polynomial
`C(X) = 40(X - 7) - (17/4)(X + 8)(X - 7) + (1/12) X(X + 1)(2X + 1) - 64` in `ℚ[X]`. -/
noncomputable def degThreeCoeffC : ℚ[X] :=
  40 * (X - 7) - C (17 / 4 : ℚ) * (X + 8) * (X - 7) +
    C (1 / 12 : ℚ) * X * (X + 1) * (2 * X + 1) - 64

/-- Definitional unfolding of `degThreeCoeffC`. -/
theorem degThreeCoeffC_def :
    degThreeCoeffC =
      40 * (X - 7) - C (17 / 4 : ℚ) * (X + 8) * (X - 7) +
        C (1 / 12 : ℚ) * X * (X + 1) * (2 * X + 1) - 64 := rfl

/-- Evaluation formula for `degThreeCoeffC`. -/
@[grind =] theorem eval_degThreeCoeffC (x : ℚ) :
    degThreeCoeffC.eval x =
      40 * (x - 7) - (17 / 4 : ℚ) * (x + 8) * (x - 7) +
        (1 / 12 : ℚ) * x * (x + 1) * (2 * x + 1) - 64 := by
  simp [degThreeCoeffC_def]

/-- The `q^2`-coefficient polynomial
`D(X) = (X - 7)(7X + 3) - (1/6) X(X + 1)(2X + 1) + 138` in `ℚ[X]`. -/
noncomputable def degThreeCoeffD : ℚ[X] :=
  (X - 7) * (7 * X + 3) - C (1 / 6 : ℚ) * X * (X + 1) * (2 * X + 1) + 138

/-- Definitional unfolding of `degThreeCoeffD`. -/
theorem degThreeCoeffD_def :
    degThreeCoeffD =
      (X - 7) * (7 * X + 3) - C (1 / 6 : ℚ) * X * (X + 1) * (2 * X + 1) + 138 := rfl

/-- Evaluation formula for `degThreeCoeffD`. -/
@[grind =] theorem eval_degThreeCoeffD (x : ℚ) :
    degThreeCoeffD.eval x =
      (x - 7) * (7 * x + 3) - (1 / 6 : ℚ) * x * (x + 1) * (2 * x + 1) + 138 := by
  simp [degThreeCoeffD_def]

/-- The `q`-coefficient polynomial
`E(X) = (X - 7)(-(17/4) X - 1) + (1/12) X(X + 1)(2X + 1) - 75` in `ℚ[X]`. -/
noncomputable def degThreeCoeffE : ℚ[X] :=
  (X - 7) * (-C (17 / 4 : ℚ) * X - 1) +
    C (1 / 12 : ℚ) * X * (X + 1) * (2 * X + 1) - 75

/-- Definitional unfolding of `degThreeCoeffE`. -/
theorem degThreeCoeffE_def :
    degThreeCoeffE =
      (X - 7) * (-C (17 / 4 : ℚ) * X - 1) +
        C (1 / 12 : ℚ) * X * (X + 1) * (2 * X + 1) - 75 := rfl

/-- Evaluation formula for `degThreeCoeffE`. -/
@[grind =] theorem eval_degThreeCoeffE (x : ℚ) :
    degThreeCoeffE.eval x =
      (x - 7) * (-(17 / 4 : ℚ) * x - 1) +
        (1 / 12 : ℚ) * x * (x + 1) * (2 * x + 1) - 75 := by
  simp [degThreeCoeffE_def]

/-- The constant-term coefficient polynomial `F(X) = 1 + (1/2)(X - 7)(X - 4)` in `ℚ[X]`. -/
noncomputable def degThreeCoeffF : ℚ[X] :=
  1 + C (1 / 2 : ℚ) * (X - 7) * (X - 4)

/-- Definitional unfolding of `degThreeCoeffF`. -/
theorem degThreeCoeffF_def :
    degThreeCoeffF = 1 + C (1 / 2 : ℚ) * (X - 7) * (X - 4) := rfl

/-- Evaluation formula for `degThreeCoeffF`. -/
@[grind =] theorem eval_degThreeCoeffF (x : ℚ) :
    degThreeCoeffF.eval x = 1 + (1 / 2 : ℚ) * (x - 7) * (x - 4) := by
  simp [degThreeCoeffF_def]

private lemma mem_intValuedInt_of_natDegree_le_three_eval_seven (P : ℚ[X])
    (hdeg : P.natDegree ≤ 3) (z₇ z₈ z₉ z₁₀ : ℤ)
    (h₇ : P.eval 7 = z₇) (h₈ : P.eval 8 = z₈) (h₉ : P.eval 9 = z₉) (h₁₀ : P.eval 10 = z₁₀) :
    P ∈ intValuedInt := by
  refine mem_intValuedInt_of_eval_consecutive P 3 hdeg 7 fun j hj ↦ ?_
  interval_cases j
  · exact ⟨z₇, by simpa using h₇.symm⟩
  · exact ⟨z₈, by simpa using h₈.symm⟩
  · exact ⟨z₉, by simpa using h₉.symm⟩
  · exact ⟨z₁₀, by simpa using h₁₀.symm⟩

private lemma natDegree_degThreeCoeffA_le : degThreeCoeffA.natDegree ≤ 3 := by
  rw [degThreeCoeffA_def]
  compute_degree!

private lemma natDegree_degThreeCoeffB_le : degThreeCoeffB.natDegree ≤ 3 := by
  rw [degThreeCoeffB_def]
  compute_degree!

private lemma natDegree_degThreeCoeffC_le : degThreeCoeffC.natDegree ≤ 3 := by
  rw [degThreeCoeffC_def]
  compute_degree!

private lemma natDegree_degThreeCoeffD_le : degThreeCoeffD.natDegree ≤ 3 := by
  rw [degThreeCoeffD_def]
  compute_degree!

private lemma natDegree_degThreeCoeffE_le : degThreeCoeffE.natDegree ≤ 3 := by
  rw [degThreeCoeffE_def]
  compute_degree!

private lemma natDegree_degThreeCoeffF_le : degThreeCoeffF.natDegree ≤ 3 := by
  rw [degThreeCoeffF_def]
  compute_degree!

/-- The coefficient polynomial `degThreeCoeffA` is integer-valued on `ℤ`. -/
theorem degThreeCoeffA_mem_intValuedInt : degThreeCoeffA ∈ intValuedInt :=
  mem_intValuedInt_of_natDegree_le_three_eval_seven degThreeCoeffA natDegree_degThreeCoeffA_le
    0 1 2 3
    (by simp [eval_degThreeCoeffA]) (by simp [eval_degThreeCoeffA]; norm_num)
    (by simp [eval_degThreeCoeffA]; norm_num) (by simp [eval_degThreeCoeffA]; norm_num)

/-- The coefficient polynomial `degThreeCoeffB` is integer-valued on `ℤ`. -/
theorem degThreeCoeffB_mem_intValuedInt : degThreeCoeffB ∈ intValuedInt :=
  mem_intValuedInt_of_natDegree_le_three_eval_seven degThreeCoeffB natDegree_degThreeCoeffB_le
    3 5 9 15
    (by simp [eval_degThreeCoeffB]) (by simp [eval_degThreeCoeffB]; norm_num)
    (by simp [eval_degThreeCoeffB]; norm_num) (by simp [eval_degThreeCoeffB]; norm_num)

/-- The coefficient polynomial `degThreeCoeffC` is integer-valued on `ℤ`. -/
theorem degThreeCoeffC_mem_intValuedInt : degThreeCoeffC ∈ intValuedInt :=
  mem_intValuedInt_of_natDegree_le_three_eval_seven degThreeCoeffC natDegree_degThreeCoeffC_le
    6 10 14 19
    (by simp [eval_degThreeCoeffC]; norm_num) (by simp [eval_degThreeCoeffC]; norm_num)
    (by simp [eval_degThreeCoeffC]; norm_num) (by simp [eval_degThreeCoeffC]; norm_num)

/-- The coefficient polynomial `degThreeCoeffD` is integer-valued on `ℤ`. -/
theorem degThreeCoeffD_mem_intValuedInt : degThreeCoeffD ∈ intValuedInt :=
  mem_intValuedInt_of_natDegree_le_three_eval_seven degThreeCoeffD natDegree_degThreeCoeffD_le
    (-2) (-7) (-15) (-28)
    (by simp [eval_degThreeCoeffD]; norm_num) (by simp [eval_degThreeCoeffD]; norm_num)
    (by simp [eval_degThreeCoeffD]; norm_num) (by simp [eval_degThreeCoeffD]; norm_num)

/-- The coefficient polynomial `degThreeCoeffE` is integer-valued on `ℤ`. -/
theorem degThreeCoeffE_mem_intValuedInt : degThreeCoeffE ∈ intValuedInt :=
  mem_intValuedInt_of_natDegree_le_three_eval_seven degThreeCoeffE natDegree_degThreeCoeffE_le
    (-5) (-8) (-11) (-13)
    (by simp [eval_degThreeCoeffE]; norm_num) (by simp [eval_degThreeCoeffE]; norm_num)
    (by simp [eval_degThreeCoeffE]; norm_num) (by simp [eval_degThreeCoeffE]; norm_num)

/-- The coefficient polynomial `degThreeCoeffF` is integer-valued on `ℤ`. -/
theorem degThreeCoeffF_mem_intValuedInt : degThreeCoeffF ∈ intValuedInt :=
  mem_intValuedInt_of_natDegree_le_three_eval_seven degThreeCoeffF natDegree_degThreeCoeffF_le
    1 3 6 10
    (by simp [eval_degThreeCoeffF]) (by simp [eval_degThreeCoeffF]; norm_num)
    (by simp [eval_degThreeCoeffF]; norm_num) (by simp [eval_degThreeCoeffF]; norm_num)

/-- The integer evaluation of `degThreeCoeffA` at `n : ℤ`. -/
noncomputable def degThreeCoeffAInt (n : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffA, degThreeCoeffA_mem_intValuedInt⟩

/-- Definitional unfolding of `degThreeCoeffAInt`. -/
theorem degThreeCoeffAInt_def (n : ℤ) :
    degThreeCoeffAInt n =
      intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffA, degThreeCoeffA_mem_intValuedInt⟩ :=
  rfl

/-- Casting `degThreeCoeffAInt n` to `ℚ` recovers `degThreeCoeffA.eval (n : ℚ)`. -/
@[simp, grind =] theorem ratCast_degThreeCoeffAInt (n : ℤ) :
    (degThreeCoeffAInt n : ℚ) = degThreeCoeffA.eval (n : ℚ) := by
  rw [degThreeCoeffAInt_def]
  simpa only [eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective n
      ⟨degThreeCoeffA, degThreeCoeffA_mem_intValuedInt⟩

/-- The integer evaluation of `degThreeCoeffB` at `n : ℤ`. -/
noncomputable def degThreeCoeffBInt (n : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffB, degThreeCoeffB_mem_intValuedInt⟩

/-- Definitional unfolding of `degThreeCoeffBInt`. -/
theorem degThreeCoeffBInt_def (n : ℤ) :
    degThreeCoeffBInt n =
      intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffB, degThreeCoeffB_mem_intValuedInt⟩ :=
  rfl

/-- Casting `degThreeCoeffBInt n` to `ℚ` recovers `degThreeCoeffB.eval (n : ℚ)`. -/
@[simp, grind =] theorem ratCast_degThreeCoeffBInt (n : ℤ) :
    (degThreeCoeffBInt n : ℚ) = degThreeCoeffB.eval (n : ℚ) := by
  rw [degThreeCoeffBInt_def]
  simpa only [eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective n
      ⟨degThreeCoeffB, degThreeCoeffB_mem_intValuedInt⟩

/-- The integer evaluation of `degThreeCoeffC` at `n : ℤ`. -/
noncomputable def degThreeCoeffCInt (n : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffC, degThreeCoeffC_mem_intValuedInt⟩

/-- Definitional unfolding of `degThreeCoeffCInt`. -/
theorem degThreeCoeffCInt_def (n : ℤ) :
    degThreeCoeffCInt n =
      intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffC, degThreeCoeffC_mem_intValuedInt⟩ :=
  rfl

/-- Casting `degThreeCoeffCInt n` to `ℚ` recovers `degThreeCoeffC.eval (n : ℚ)`. -/
@[simp, grind =] theorem ratCast_degThreeCoeffCInt (n : ℤ) :
    (degThreeCoeffCInt n : ℚ) = degThreeCoeffC.eval (n : ℚ) := by
  rw [degThreeCoeffCInt_def]
  simpa only [eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective n
      ⟨degThreeCoeffC, degThreeCoeffC_mem_intValuedInt⟩

/-- The integer evaluation of `degThreeCoeffD` at `n : ℤ`. -/
noncomputable def degThreeCoeffDInt (n : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffD, degThreeCoeffD_mem_intValuedInt⟩

/-- Definitional unfolding of `degThreeCoeffDInt`. -/
theorem degThreeCoeffDInt_def (n : ℤ) :
    degThreeCoeffDInt n =
      intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffD, degThreeCoeffD_mem_intValuedInt⟩ :=
  rfl

/-- Casting `degThreeCoeffDInt n` to `ℚ` recovers `degThreeCoeffD.eval (n : ℚ)`. -/
@[simp, grind =] theorem ratCast_degThreeCoeffDInt (n : ℤ) :
    (degThreeCoeffDInt n : ℚ) = degThreeCoeffD.eval (n : ℚ) := by
  rw [degThreeCoeffDInt_def]
  simpa only [eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective n
      ⟨degThreeCoeffD, degThreeCoeffD_mem_intValuedInt⟩

/-- The integer evaluation of `degThreeCoeffE` at `n : ℤ`. -/
noncomputable def degThreeCoeffEInt (n : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffE, degThreeCoeffE_mem_intValuedInt⟩

/-- Definitional unfolding of `degThreeCoeffEInt`. -/
theorem degThreeCoeffEInt_def (n : ℤ) :
    degThreeCoeffEInt n =
      intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffE, degThreeCoeffE_mem_intValuedInt⟩ :=
  rfl

/-- Casting `degThreeCoeffEInt n` to `ℚ` recovers `degThreeCoeffE.eval (n : ℚ)`. -/
@[simp, grind =] theorem ratCast_degThreeCoeffEInt (n : ℤ) :
    (degThreeCoeffEInt n : ℚ) = degThreeCoeffE.eval (n : ℚ) := by
  rw [degThreeCoeffEInt_def]
  simpa only [eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective n
      ⟨degThreeCoeffE, degThreeCoeffE_mem_intValuedInt⟩

/-- The integer evaluation of `degThreeCoeffF` at `n : ℤ`. -/
noncomputable def degThreeCoeffFInt (n : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffF, degThreeCoeffF_mem_intValuedInt⟩

/-- Definitional unfolding of `degThreeCoeffFInt`. -/
theorem degThreeCoeffFInt_def (n : ℤ) :
    degThreeCoeffFInt n =
      intValuedEvalAlgHom Int.cast_injective n ⟨degThreeCoeffF, degThreeCoeffF_mem_intValuedInt⟩ :=
  rfl

/-- Casting `degThreeCoeffFInt n` to `ℚ` recovers `degThreeCoeffF.eval (n : ℚ)`. -/
@[simp, grind =] theorem ratCast_degThreeCoeffFInt (n : ℤ) :
    (degThreeCoeffFInt n : ℚ) = degThreeCoeffF.eval (n : ℚ) := by
  rw [degThreeCoeffFInt_def]
  simpa only [eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective n
      ⟨degThreeCoeffF, degThreeCoeffF_mem_intValuedInt⟩

end DegThreeCoeffs

/-! ### Explicit `ℤ[X]` and `ℕ[X]` character-count polynomials for `e = 1, 2, 3` -/

section CharacterCountPolys

private lemma ratCast_choose_two (m : ℕ) :
    ((m.choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

private lemma ratCast_choose_three (m : ℕ) :
    ((m.choose 3 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, ih, ratCast_choose_two]
    push_cast
    ring

/-- Explicit polynomial in `ℤ[X]` giving `N_q(U_n(q))` for every `n : ℕ`: zero for `n < 3` and
`q^(n - 3) * (q - 1) * ((n - 3) * q + 1)` for `n ≥ 3`. -/
noncomputable def degOnePoly (n : ℕ) : ℤ[X] :=
  if n < 3 then 0 else X ^ (n - 3) * (X - 1) * (C ((n - 3 : ℕ) : ℤ) * X + 1)

/-- Definitional unfolding of `degOnePoly`. -/
theorem degOnePoly_def (n : ℕ) :
    degOnePoly n =
      if n < 3 then 0 else X ^ (n - 3) * (X - 1) * (C ((n - 3 : ℕ) : ℤ) * X + 1) := rfl

/-- For `n < 3`, `degOnePoly n = 0`. -/
@[simp, grind =] theorem degOnePoly_of_lt_three {n : ℕ} (hn : n < 3) :
    degOnePoly n = 0 := by
  simp [degOnePoly_def, hn]

/-- Evaluation formula for `degOnePoly n` when `3 ≤ n`. -/
theorem eval_degOnePoly {n : ℕ} (hn : 3 ≤ n) (q : ℤ) :
    (degOnePoly n).eval q = q ^ (n - 3) * (q - 1) * (((n - 3 : ℕ) : ℤ) * q + 1) := by
  have hlt : ¬ n < 3 := Nat.not_lt.mpr hn
  simp [degOnePoly_def, hlt]

/-- Base evaluation of `degOnePoly` at `n = 3`. -/
theorem eval_degOnePoly_three (q : ℤ) :
    (degOnePoly 3).eval q = q - 1 := by
  rw [eval_degOnePoly (by omega)]
  ring

/-- Base evaluation of `degOnePoly` at `n = 4`. -/
theorem eval_degOnePoly_four (q : ℤ) :
    (degOnePoly 4).eval q = q * (q - 1) * (q + 1) := by
  rw [eval_degOnePoly (by omega)]
  ring

/-- Explicit polynomial in `ℕ[X]` in `t = q - 1` corresponding to `degOnePoly n`. -/
noncomputable def degOneShiftPoly (n : ℕ) : ℕ[X] :=
  if n < 3 then 0 else (X + 1) ^ (n - 3) * X * (C (n - 3) * X + C (n - 2))

/-- Definitional unfolding of `degOneShiftPoly`. -/
theorem degOneShiftPoly_def (n : ℕ) :
    degOneShiftPoly n =
      if n < 3 then 0 else (X + 1) ^ (n - 3) * X * (C (n - 3) * X + C (n - 2)) := rfl

/-- For `n < 3`, `degOneShiftPoly n = 0`. -/
@[simp, grind =] theorem degOneShiftPoly_of_lt_three {n : ℕ} (hn : n < 3) :
    degOneShiftPoly n = 0 := by
  simp [degOneShiftPoly_def, hn]

/-- Evaluating `degOneShiftPoly n` at `q - 1` agrees with evaluating `degOnePoly n` at `q` for
every `q ≥ 1`. -/
theorem eval_degOneShiftPoly_eq_eval_degOnePoly (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (((degOneShiftPoly n).eval (q - 1) : ℕ) : ℤ) = (degOnePoly n).eval (q : ℤ) := by
  by_cases hn : n < 3
  · simp [hn]
  · have h3 : 3 ≤ n := Nat.not_lt.mp hn
    have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Nat.cast_sub hq, Nat.cast_one]
    have hn2 : ((n - 2 : ℕ) : ℤ) = ((n - 3 : ℕ) : ℤ) + 1 := by omega
    rw [eval_degOnePoly h3]
    simp only [degOneShiftPoly_def, hn, ↓reduceIte, eval_mul, eval_pow, eval_add, eval_X,
      eval_one, eval_C]
    push_cast
    rw [hq', hn2]
    ring

/-- Recurrence satisfied by `degOnePoly` for all `n ≥ 4`. -/
theorem eval_degOnePoly_recurrence {n : ℕ} (hn : 4 ≤ n) (q : ℤ) :
    (degOnePoly n).eval q = q * (degOnePoly (n - 1)).eval q + q ^ (n - 2) * (q - 1) := by
  rw [eval_degOnePoly (by omega), eval_degOnePoly (by omega)]
  have hq3 : q ^ (n - 3) = q ^ (n - 4) * q := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ]
  have hq2 : q ^ (n - 2) = q ^ (n - 4) * q ^ 2 := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
  have h3 : n - 1 - 3 = n - 4 := by omega
  have h4 : ((n - 3 : ℕ) : ℤ) = ((n - 4 : ℕ) : ℤ) + 1 := by omega
  rw [h3, hq3, hq2, h4]
  ring

/-- Explicit polynomial in `ℤ[X]` giving `N_{q^2}(U_n(q))` for every `n : ℕ`: zero for `n < 4`,
`q * (q - 1)` for `n = 4`, and the closed degree-`(n - 1)` polynomial for `n ≥ 5`. -/
noncomputable def degTwoPoly (n : ℕ) : ℤ[X] :=
  if n < 4 then 0
  else if n = 4 then X * (X - 1)
  else
    X ^ (n - 4) * (X - 1) *
      (C ((n - 5 : ℕ) : ℤ) * X ^ 3 +
        C (((n - 4).choose 2 + 2 : ℕ) : ℤ) * X ^ 2 +
        C (1 - (((n - 5).choose 2 : ℕ) : ℤ)) * X -
        C ((n - 4 : ℕ) : ℤ))

/-- Definitional unfolding of `degTwoPoly`. -/
theorem degTwoPoly_def (n : ℕ) :
    degTwoPoly n =
      if n < 4 then 0
      else if n = 4 then X * (X - 1)
      else
        X ^ (n - 4) * (X - 1) *
          (C ((n - 5 : ℕ) : ℤ) * X ^ 3 +
            C (((n - 4).choose 2 + 2 : ℕ) : ℤ) * X ^ 2 +
            C (1 - (((n - 5).choose 2 : ℕ) : ℤ)) * X -
            C ((n - 4 : ℕ) : ℤ)) := rfl

/-- For `n < 4`, `degTwoPoly n = 0`. -/
@[simp, grind =] theorem degTwoPoly_of_lt_four {n : ℕ} (hn : n < 4) :
    degTwoPoly n = 0 := by
  simp [degTwoPoly_def, hn]

/-- Evaluation formula for `degTwoPoly n` when `5 ≤ n`. -/
theorem eval_degTwoPoly {n : ℕ} (hn : 5 ≤ n) (q : ℤ) :
    (degTwoPoly n).eval q =
      q ^ (n - 4) * (q - 1) *
        (((n - 5 : ℕ) : ℤ) * q ^ 3 +
          (((n - 4).choose 2 + 2 : ℕ) : ℤ) * q ^ 2 +
          (1 - (((n - 5).choose 2 : ℕ) : ℤ)) * q -
          ((n - 4 : ℕ) : ℤ)) := by
  have hlt : ¬ n < 4 := by omega
  have hne : n ≠ 4 := by omega
  simp [degTwoPoly_def, hlt, hne]

/-- Base evaluation of `degTwoPoly` at `n = 4`. -/
theorem eval_degTwoPoly_four (q : ℤ) :
    (degTwoPoly 4).eval q = q * (q - 1) := by
  simp [degTwoPoly_def]

/-- Base evaluation of `degTwoPoly` at `n = 5`. -/
theorem eval_degTwoPoly_five (q : ℤ) :
    (degTwoPoly 5).eval q = q * (q - 1) * (2 * q ^ 2 + q - 1) := by
  rw [eval_degTwoPoly (by omega)]
  norm_num

/-- Explicit polynomial in `ℕ[X]` in `t = q - 1` corresponding to `degTwoPoly n`. -/
noncomputable def degTwoShiftPoly (n : ℕ) : ℕ[X] :=
  if n < 4 then 0
  else if n = 4 then (X + 1) * X
  else
    (X + 1) ^ (n - 4) * X *
      (C (n - 5) * X ^ 3 +
        C ((n - 4).choose 2 + 3 * (n - 5) + 2) * X ^ 2 +
        C ((n - 4).choose 2 + 4 * (n - 5) + 5) * X +
        C (n - 3))

/-- Definitional unfolding of `degTwoShiftPoly`. -/
theorem degTwoShiftPoly_def (n : ℕ) :
    degTwoShiftPoly n =
      if n < 4 then 0
      else if n = 4 then (X + 1) * X
      else
        (X + 1) ^ (n - 4) * X *
          (C (n - 5) * X ^ 3 +
            C ((n - 4).choose 2 + 3 * (n - 5) + 2) * X ^ 2 +
            C ((n - 4).choose 2 + 4 * (n - 5) + 5) * X +
            C (n - 3)) := rfl

/-- For `n < 4`, `degTwoShiftPoly n = 0`. -/
@[simp, grind =] theorem degTwoShiftPoly_of_lt_four {n : ℕ} (hn : n < 4) :
    degTwoShiftPoly n = 0 := by
  simp [degTwoShiftPoly_def, hn]

/-- Evaluating `degTwoShiftPoly n` at `q - 1` agrees with evaluating `degTwoPoly n` at `q` for
every `q ≥ 1`. -/
theorem eval_degTwoShiftPoly_eq_eval_degTwoPoly (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (((degTwoShiftPoly n).eval (q - 1) : ℕ) : ℤ) = (degTwoPoly n).eval (q : ℤ) := by
  by_cases hn4 : n < 4
  · simp [hn4]
  · by_cases heq4 : n = 4
    · subst heq4
      have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
      rw [eval_degTwoPoly_four]
      simp only [degTwoShiftPoly_def, Nat.lt_irrefl, ↓reduceIte, eval_mul, eval_add, eval_X,
        eval_one]
      push_cast
      rw [hq']
      ring
    · have h5 : 5 ≤ n := by omega
      apply Int.cast_injective (α := ℚ)
      rw [eval_degTwoPoly h5]
      simp only [degTwoShiftPoly_def, hn4, heq4, ↓reduceIte, eval_mul, eval_pow, eval_add, eval_X,
        eval_one, eval_C]
      push_cast
      have hq' : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
      have hn3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hn4' : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hn5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub h5]; norm_num
      rw [ratCast_choose_two (n - 4), ratCast_choose_two (n - 5), hq', hn3, hn4', hn5]
      ring

/-- Recurrence satisfied by `degTwoPoly` for all `n ≥ 6`. -/
theorem eval_degTwoPoly_recurrence {n : ℕ} (hn : 6 ≤ n) (q : ℤ) :
    (degTwoPoly n).eval q =
      q * (degTwoPoly (n - 1)).eval q +
        q ^ (n - 4) * (q - 1) *
          (q ^ 3 + ((n - 5 : ℕ) : ℤ) * q ^ 2 - ((n - 6 : ℕ) : ℤ) * q - 1) := by
  apply Int.cast_injective (α := ℚ)
  rw [eval_degTwoPoly (by omega), eval_degTwoPoly (by omega)]
  have hp2 : n - 1 - 4 = n - 5 := by omega
  have hp3 : n - 1 - 5 = n - 6 := by omega
  rw [hp2, hp3]
  push_cast
  have hq4 : (q : ℚ) ^ (n - 4) = (q : ℚ) ^ (n - 5) * (q : ℚ) := by
    rw [show n - 4 = (n - 5) + 1 by omega, pow_succ]
  have hn4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub hn]; norm_num
  rw [ratCast_choose_two (n - 4), ratCast_choose_two (n - 5), ratCast_choose_two (n - 6),
    hq4, hn4, hn5, hn6]
  ring

/-- Recurrence expressing `(degTwoPoly n).eval q` in terms of `degTwoPoly (n - 1)`,
`degOnePoly (n - 1)`, `degOnePoly (n - 2)`, and `(q - 1)^2 * q^(n - 2)` for `n ≥ 6`. -/
theorem eval_degTwoPoly_recurrence_degOne {n : ℕ} (hn : 6 ≤ n) (q : ℤ) :
    (degTwoPoly n).eval q =
      q * (degTwoPoly (n - 1)).eval q +
        q * (degOnePoly (n - 1)).eval q -
        q * (degOnePoly (n - 2)).eval q +
        (q - 1) ^ 2 * q ^ (n - 2) := by
  rw [eval_degTwoPoly_recurrence hn, eval_degOnePoly (by omega), eval_degOnePoly (by omega)]
  have hp1 : n - 1 - 3 = n - 4 := by omega
  have hp2 : n - 2 - 3 = n - 5 := by omega
  have hq4 : q ^ (n - 4) = q ^ (n - 5) * q := by
    rw [show n - 4 = (n - 5) + 1 by omega, pow_succ]
  have hq2 : q ^ (n - 2) = q ^ (n - 5) * q ^ 3 := by
    rw [show n - 2 = (n - 5) + 3 by omega, pow_add]
  have h5 : ((n - 4 : ℕ) : ℤ) = ((n - 5 : ℕ) : ℤ) + 1 := by omega
  have h6 : ((n - 5 : ℕ) : ℤ) = ((n - 6 : ℕ) : ℤ) + 1 := by omega
  rw [hp1, hp2, hq4, hq2, h5, h6]
  ring

/-- Difference formula `(degTwoPoly (n - 1)).eval q - (degTwoPoly (n - 2)).eval q` for `n ≥ 8`. -/
theorem eval_degTwoPoly_diff {n : ℕ} (hn : 8 ≤ n) (q : ℤ) :
    (degTwoPoly (n - 1)).eval q - (degTwoPoly (n - 2)).eval q =
      q ^ (n - 6) * (q - 1) *
        (((n - 6 : ℕ) : ℤ) * q ^ 4 +
          ((((n - 5).choose 2 : ℕ) : ℤ) - ((n - 7 : ℕ) : ℤ) + 2) * q ^ 3 -
          (((n - 7) * (n - 6) + 1 : ℕ) : ℤ) * q ^ 2 +
          (4 - (n : ℤ) + (((n - 7).choose 2 : ℕ) : ℤ)) * q +
          ((n - 6 : ℕ) : ℤ)) := by
  apply Int.cast_injective (α := ℚ)
  rw [eval_degTwoPoly (by omega), eval_degTwoPoly (by omega)]
  have hp1 : n - 1 - 4 = n - 5 := by omega
  have hp2 : n - 2 - 4 = n - 6 := by omega
  have hp3 : n - 1 - 5 = n - 6 := by omega
  have hp4 : n - 2 - 5 = n - 7 := by omega
  rw [hp1, hp2, hp3, hp4]
  push_cast
  have hq5 : (q : ℚ) ^ (n - 5) = (q : ℚ) ^ (n - 6) * (q : ℚ) := by
    rw [show n - 5 = (n - 6) + 1 by omega, pow_succ]
  have hn5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [ratCast_choose_two (n - 5), ratCast_choose_two (n - 6), ratCast_choose_two (n - 7),
    hq5, hn5, hn6, hn7]
  ring

/-- Explicit polynomial in `ℤ[X]` giving `N_{q^3}(U_n(q))` for every `n : ℕ`: zero for `n < 5`,
explicit small-rank formulas for `n = 5, 6`, and the six-coefficient formula for `n ≥ 7`. -/
noncomputable def degThreePoly (n : ℕ) : ℤ[X] :=
  if n < 5 then 0
  else if n = 5 then X * (X - 1) * (2 * X - 1)
  else if n = 6 then X ^ 2 * (X - 1) * (4 * X ^ 2 + X - 3)
  else
    X ^ (n - 5) * (X - 1) *
      (C (degThreeCoeffAInt n) * X ^ 5 +
        C (degThreeCoeffBInt n) * X ^ 4 +
        C (degThreeCoeffCInt n) * X ^ 3 +
        C (degThreeCoeffDInt n) * X ^ 2 +
        C (degThreeCoeffEInt n) * X +
        C (degThreeCoeffFInt n))

/-- Definitional unfolding of `degThreePoly`. -/
theorem degThreePoly_def (n : ℕ) :
    degThreePoly n =
      if n < 5 then 0
      else if n = 5 then X * (X - 1) * (2 * X - 1)
      else if n = 6 then X ^ 2 * (X - 1) * (4 * X ^ 2 + X - 3)
      else
        X ^ (n - 5) * (X - 1) *
          (C (degThreeCoeffAInt n) * X ^ 5 +
            C (degThreeCoeffBInt n) * X ^ 4 +
            C (degThreeCoeffCInt n) * X ^ 3 +
            C (degThreeCoeffDInt n) * X ^ 2 +
            C (degThreeCoeffEInt n) * X +
            C (degThreeCoeffFInt n)) := rfl

/-- For `n < 5`, `degThreePoly n = 0`. -/
@[simp, grind =] theorem degThreePoly_of_lt_five {n : ℕ} (hn : n < 5) :
    degThreePoly n = 0 := by
  simp [degThreePoly_def, hn]

/-- Evaluation formula for `degThreePoly n` when `7 ≤ n`. -/
theorem eval_degThreePoly {n : ℕ} (hn : 7 ≤ n) (q : ℤ) :
    (degThreePoly n).eval q =
      q ^ (n - 5) * (q - 1) *
        (degThreeCoeffAInt n * q ^ 5 +
          degThreeCoeffBInt n * q ^ 4 +
          degThreeCoeffCInt n * q ^ 3 +
          degThreeCoeffDInt n * q ^ 2 +
          degThreeCoeffEInt n * q +
          degThreeCoeffFInt n) := by
  have hlt : ¬ n < 5 := by omega
  have hne5 : n ≠ 5 := by omega
  have hne6 : n ≠ 6 := by omega
  simp [degThreePoly_def, hlt, hne5, hne6]

/-- Base evaluation of `degThreePoly` at `n = 5`. -/
theorem eval_degThreePoly_five (q : ℤ) :
    (degThreePoly 5).eval q = q * (q - 1) * (2 * q - 1) := by
  simp [degThreePoly_def]

/-- Base evaluation of `degThreePoly` at `n = 6`. -/
theorem eval_degThreePoly_six (q : ℤ) :
    (degThreePoly 6).eval q = q ^ 2 * (q - 1) * (4 * q ^ 2 + q - 3) := by
  simp [degThreePoly_def]

/-- Base evaluation of `degThreePoly` at `n = 7`. -/
theorem eval_degThreePoly_seven (q : ℤ) :
    (degThreePoly 7).eval q =
      q ^ 2 * (q - 1) * (3 * q ^ 4 + 6 * q ^ 3 - 2 * q ^ 2 - 5 * q + 1) := by
  apply Int.cast_injective (α := ℚ)
  rw [eval_degThreePoly (by omega)]
  push_cast
  rw [ratCast_degThreeCoeffAInt, ratCast_degThreeCoeffBInt, ratCast_degThreeCoeffCInt,
    ratCast_degThreeCoeffDInt, ratCast_degThreeCoeffEInt, ratCast_degThreeCoeffFInt,
    eval_degThreeCoeffA, eval_degThreeCoeffB, eval_degThreeCoeffC,
    eval_degThreeCoeffD, eval_degThreeCoeffE, eval_degThreeCoeffF]
  ring

/-- Explicit polynomial in `ℕ[X]` in `t = q - 1` corresponding to `degThreePoly n`. -/
noncomputable def degThreeShiftPoly (n : ℕ) : ℕ[X] :=
  if n < 5 then 0
  else if n = 5 then (X + 1) * X * (2 * X + 1)
  else if n = 6 then (X + 1) ^ 2 * X * (4 * X ^ 2 + 9 * X + 2)
  else
    let m := n - 7
    (X + 1) ^ (n - 5) * X *
      (C m * X ^ 5 +
        C (m ^ 2 + 6 * m + 3) * X ^ 4 +
        C (m.choose 3 + 4 * m ^ 2 + 18 * m + 18) * X ^ 3 +
        C (m.choose 3 + 9 * m.choose 2 + 29 * m + 34) * X ^ 2 +
        C (m ^ 2 + 11 * m + 21) * X +
        C (m + 3))

/-- Definitional unfolding of `degThreeShiftPoly`. -/
theorem degThreeShiftPoly_def (n : ℕ) :
    degThreeShiftPoly n =
      if n < 5 then 0
      else if n = 5 then (X + 1) * X * (2 * X + 1)
      else if n = 6 then (X + 1) ^ 2 * X * (4 * X ^ 2 + 9 * X + 2)
      else
        let m := n - 7
        (X + 1) ^ (n - 5) * X *
          (C m * X ^ 5 +
            C (m ^ 2 + 6 * m + 3) * X ^ 4 +
            C (m.choose 3 + 4 * m ^ 2 + 18 * m + 18) * X ^ 3 +
            C (m.choose 3 + 9 * m.choose 2 + 29 * m + 34) * X ^ 2 +
            C (m ^ 2 + 11 * m + 21) * X +
            C (m + 3)) := rfl

/-- For `n < 5`, `degThreeShiftPoly n = 0`. -/
@[simp, grind =] theorem degThreeShiftPoly_of_lt_five {n : ℕ} (hn : n < 5) :
    degThreeShiftPoly n = 0 := by
  simp [degThreeShiftPoly_def, hn]

/-- Evaluating `degThreeShiftPoly n` at `q - 1` agrees with evaluating `degThreePoly n` at `q` for
every `q ≥ 1`. -/
theorem eval_degThreeShiftPoly_eq_eval_degThreePoly (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (((degThreeShiftPoly n).eval (q - 1) : ℕ) : ℤ) = (degThreePoly n).eval (q : ℤ) := by
  by_cases hn5 : n < 5
  · simp [hn5]
  · by_cases heq5 : n = 5
    · subst heq5
      have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
      rw [eval_degThreePoly_five]
      simp only [degThreeShiftPoly_def, Nat.lt_irrefl, ↓reduceIte, eval_mul, eval_add, eval_ofNat,
        eval_X, eval_one]
      push_cast
      rw [hq']
      ring
    · by_cases heq6 : n = 6
      · subst heq6
        have hq' : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
        rw [eval_degThreePoly_six]
        simp only [degThreeShiftPoly_def, hn5, heq5, ↓reduceIte, eval_mul, eval_pow, eval_add,
          eval_ofNat, eval_X, eval_one]
        push_cast
        rw [hq']
        ring
      · have h7 : 7 ≤ n := by omega
        apply Int.cast_injective (α := ℚ)
        rw [eval_degThreePoly h7]
        simp only [degThreeShiftPoly_def, hn5, heq5, heq6, ↓reduceIte, eval_mul, eval_pow,
          eval_add, eval_X, eval_one, eval_C]
        push_cast
        have hq' : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
        have hn7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by rw [Nat.cast_sub h7]; norm_num
        rw [ratCast_choose_three (n - 7), ratCast_choose_two (n - 7),
          ratCast_degThreeCoeffAInt, ratCast_degThreeCoeffBInt, ratCast_degThreeCoeffCInt,
          ratCast_degThreeCoeffDInt, ratCast_degThreeCoeffEInt, ratCast_degThreeCoeffFInt,
          eval_degThreeCoeffA, eval_degThreeCoeffB, eval_degThreeCoeffC,
          eval_degThreeCoeffD, eval_degThreeCoeffE, eval_degThreeCoeffF]
        push_cast
        rw [hq', hn7]
        ring

/-- Recurrence satisfied by `degThreePoly` for all `n ≥ 8`. -/
theorem eval_degThreePoly_recurrence {n : ℕ} (hn : 8 ≤ n) (q : ℤ) :
    (degThreePoly n).eval q =
      q * (degThreePoly (n - 1)).eval q +
        q ^ (n - 5) * (q - 1) *
          (q ^ 5 + (2 * (n : ℤ) - 14) * q ^ 4 +
            (25 - 3 * (n : ℤ) + (((n - 5).choose 2 : ℕ) : ℤ)) * q ^ 3 +
            ((n : ℤ) - 11 - (((n - 7) * (n - 6) : ℕ) : ℤ)) * q ^ 2 +
            (5 - (n : ℤ) + (((n - 7).choose 2 : ℕ) : ℤ)) * q +
            ((n - 6 : ℕ) : ℤ)) := by
  apply Int.cast_injective (α := ℚ)
  rw [eval_degThreePoly (by omega), eval_degThreePoly (by omega)]
  have hp2 : n - 1 - 5 = n - 6 := by omega
  rw [hp2]
  push_cast
  have hq5 : (q : ℚ) ^ (n - 5) = (q : ℚ) ^ (n - 6) * (q : ℚ) := by
    rw [show n - 5 = (n - 6) + 1 by omega, pow_succ]
  have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn7 : ((n - 7 : ℕ) : ℚ) = (n : ℚ) - 7 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [ratCast_choose_two (n - 5), ratCast_choose_two (n - 7),
    ratCast_degThreeCoeffAInt, ratCast_degThreeCoeffBInt, ratCast_degThreeCoeffCInt,
    ratCast_degThreeCoeffDInt, ratCast_degThreeCoeffEInt, ratCast_degThreeCoeffFInt,
    ratCast_degThreeCoeffAInt, ratCast_degThreeCoeffBInt, ratCast_degThreeCoeffCInt,
    ratCast_degThreeCoeffDInt, ratCast_degThreeCoeffEInt, ratCast_degThreeCoeffFInt,
    eval_degThreeCoeffA, eval_degThreeCoeffB, eval_degThreeCoeffC,
    eval_degThreeCoeffD, eval_degThreeCoeffE, eval_degThreeCoeffF,
    eval_degThreeCoeffA, eval_degThreeCoeffB, eval_degThreeCoeffC,
    eval_degThreeCoeffD, eval_degThreeCoeffE, eval_degThreeCoeffF]
  push_cast
  rw [hq5, hn1, hn5, hn6, hn7]
  ring

/-- Recurrence expressing `(degThreePoly n).eval q` in terms of `degThreePoly (n - 1)`,
`degTwoPoly (n - 1)`, `degTwoPoly (n - 2)`, and the character-count terms from `Q_{n-2, 1, 3}`,
`Q_{n-2, 2, 3}`, and `Q_{n-2, 1, 4}` for `n ≥ 8`. -/
theorem eval_degThreePoly_recurrence_degTwo {n : ℕ} (hn : 8 ≤ n) (q : ℤ) :
    (degThreePoly n).eval q =
      q * (degThreePoly (n - 1)).eval q +
        q * (degTwoPoly (n - 1)).eval q -
        q * (degTwoPoly (n - 2)).eval q +
        (q - 1) ^ 2 *
          (q ^ (n - 4) * (q - 1) * (q ^ 2 + ((n - 7 : ℕ) : ℤ) * q + 1) +
            q ^ (n - 3) + q ^ (n - 2)) := by
  have hdiff := eval_degTwoPoly_diff hn q
  have hrec := eval_degThreePoly_recurrence hn q
  have hq5 : q ^ (n - 5) = q ^ (n - 6) * q := by
    rw [show n - 5 = (n - 6) + 1 by omega, pow_succ]
  have hq4 : q ^ (n - 4) = q ^ (n - 6) * q ^ 2 := by
    rw [show n - 4 = (n - 6) + 2 by omega, pow_add]
  have hq3 : q ^ (n - 3) = q ^ (n - 6) * q ^ 3 := by
    rw [show n - 3 = (n - 6) + 3 by omega, pow_add]
  have hq2 : q ^ (n - 2) = q ^ (n - 6) * q ^ 4 := by
    rw [show n - 2 = (n - 6) + 4 by omega, pow_add]
  have hgrp :
      q * (degThreePoly (n - 1)).eval q + q * (degTwoPoly (n - 1)).eval q -
          q * (degTwoPoly (n - 2)).eval q =
        q * (degThreePoly (n - 1)).eval q +
          q * ((degTwoPoly (n - 1)).eval q - (degTwoPoly (n - 2)).eval q) := by ring
  rw [hrec, hgrp, hdiff, hq5, hq4, hq3, hq2]
  have hn6 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
  have hn7 : ((n - 7 : ℕ) : ℤ) = (n : ℤ) - 7 := by omega
  push_cast
  rw [hn6, hn7]
  ring

end CharacterCountPolys

end Papers.arxiv_2201_07071
