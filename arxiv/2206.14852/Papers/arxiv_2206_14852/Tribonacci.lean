module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "The Meta-C-finite
   Ansatz", arXiv:2206.14852 (v1), https://arxiv.org/abs/2206.14852. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14852.Perrin

/-!
# Tribonacci Meta-Recurrences and Six-Term Verification

This module formalizes the Tribonacci example and finite-horizon verification argument from
Section 2 (`\label{sec:uniform_recurrences}`) of Robert Dougherty-Bliss, *"The Meta-C-finite
Ansatz"* (`arXiv:2206.14852v1`). Everything is proved under standard Lean axioms.

## Main declarations

* `tribonacci`, `tribonacciRec`, `charPoly_tribonacciRec`, `isSolution_tribonacci`: the Tribonacci
  sequence `T_n` (`0, 0, 1, 1, 2, 4, ...`) and its third-order recurrence `X ^ 3 - X ^ 2 - X - 1`.
* `tribonacciCoeff₁`, `tribonacciCoeff₂`, `uniformRecCoeff_tribonacciRec_one`,
  `uniformRecCoeff_tribonacciRec_two`, `uniformRecCoeff_tribonacciRec_three`: the uniform
  Tribonacci meta-recurrence coefficient sequences `c₁(m)` and `c₂(m)` and their 6-term
  finite-horizon verification via the C-finite order bound `≤ 3`.
* `tribonacci_add_three_mul`, `tribonacci_mul_recurrence`,
  `tribonacci_mul_recurrence_one_to_six`: the general uniform Tribonacci recurrence for all strides
  `m : ℕ` and `3 ≤ n`, together with the six explicit instances for `m = 1, 2, 3, 4, 5, 6`.
* `tribonacci_unrepaired_counterexamples`: genuine counterexamples refuting the unrepaired
  repeated-index display and conflicting initial-value subscripts.

## Source correspondence

Anchored to `main.tex`:
* Section 2 (`\label{sec:uniform_recurrences}`), Example: Tribonacci (lines 211--244):
  `tribonacci`, `tribonacciRec`, `tribonacciCoeff₁`, `tribonacciCoeff₂`,
  `uniformRecCoeff_tribonacciRec_one`, `uniformRecCoeff_tribonacciRec_two`,
  `uniformRecCoeff_tribonacciRec_three`, `tribonacci_mul_recurrence`,
  `tribonacci_mul_recurrence_one_to_six`.
-/

public section

namespace Papers.arxiv_2206_14852

open Finset Polynomial LinearRecurrence

/-! ### Tribonacci Sequence and Companion Meta-Recurrence Coefficients -/

/-- The Tribonacci sequence `T_n`, defined by `tribonacci 0 = 0`, `tribonacci 1 = 0`,
`tribonacci 2 = 1`, and `tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) +
tribonacci n`. -/
def tribonacci : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

/-- Explicit pattern-matching characterization of `tribonacci`. -/
theorem tribonacci_def (n : ℕ) :
    tribonacci n =
      match n with
      | 0 => 0 | 1 => 0 | 2 => 1
      | k + 3 => tribonacci (k + 2) + tribonacci (k + 1) + tribonacci k := by
  rcases n with _ | _ | _ | k <;> rfl

/-- Evaluation of `tribonacci` at `0`. -/
@[simp, grind =] theorem tribonacci_zero : tribonacci 0 = 0 := by rfl

/-- Evaluation of `tribonacci` at `1`. -/
@[simp, grind =] theorem tribonacci_one : tribonacci 1 = 0 := by rfl

/-- Evaluation of `tribonacci` at `2`. -/
@[simp, grind =] theorem tribonacci_two : tribonacci 2 = 1 := by rfl

/-- Three-step recurrence for `tribonacci`. -/
@[simp, grind =] theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n := by rfl

/-- The third-order Tribonacci linear recurrence `u(n + 3) = u(n + 2) + u(n + 1) + u(n)` over
`ℤ`. -/
def tribonacciRec : LinearRecurrence ℤ := ⟨3, ![1, 1, 1]⟩

/-- Defining equation for `tribonacciRec`. -/
theorem tribonacciRec_def : tribonacciRec = ⟨3, ![1, 1, 1]⟩ := by rfl

/-- The Tribonacci linear recurrence has order `3`. -/
@[simp, grind =] theorem tribonacciRec_order : tribonacciRec.order = 3 := by rfl

/-- The characteristic polynomial of `tribonacciRec` is `X ^ 3 - X ^ 2 - X - 1`. -/
theorem charPoly_tribonacciRec :
    tribonacciRec.charPoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
  rw [tribonacciRec_def, charPoly_orderThree]; simp only [map_one, one_mul]

/-- The Tribonacci sequence `tribonacci` solves `tribonacciRec`. -/
theorem isSolution_tribonacci : tribonacciRec.IsSolution tribonacci := by
  rw [tribonacciRec_def, isSolution_orderThree_iff]
  intro n; rw [tribonacci_add_three]; ring

/-- The first uniform Tribonacci meta-recurrence coefficient sequence `c_1(m)`, defined by
`tribonacciCoeff₁ 0 = 3`, `tribonacciCoeff₁ 1 = 1`, `tribonacciCoeff₁ 2 = 3` (hence
`tribonacciCoeff₁ 3 = 7`), and the Tribonacci recurrence. -/
def tribonacciCoeff₁ : ℕ → ℤ
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | m + 3 => tribonacciCoeff₁ (m + 2) + tribonacciCoeff₁ (m + 1) + tribonacciCoeff₁ m

/-- Explicit pattern-matching characterization of `tribonacciCoeff₁`. -/
theorem tribonacciCoeff₁_def (m : ℕ) :
    tribonacciCoeff₁ m =
      match m with
      | 0 => 3 | 1 => 1 | 2 => 3
      | k + 3 => tribonacciCoeff₁ (k + 2) + tribonacciCoeff₁ (k + 1) + tribonacciCoeff₁ k := by
  rcases m with _ | _ | _ | k <;> rfl

/-- Evaluation of `tribonacciCoeff₁` at `0`. -/
@[simp, grind =] theorem tribonacciCoeff₁_zero : tribonacciCoeff₁ 0 = 3 := by rfl

/-- Evaluation of `tribonacciCoeff₁` at `1`. -/
@[simp, grind =] theorem tribonacciCoeff₁_one : tribonacciCoeff₁ 1 = 1 := by rfl

/-- Evaluation of `tribonacciCoeff₁` at `2`. -/
@[simp, grind =] theorem tribonacciCoeff₁_two : tribonacciCoeff₁ 2 = 3 := by rfl

/-- Three-step recurrence for `tribonacciCoeff₁`. -/
@[simp, grind =] theorem tribonacciCoeff₁_add_three (m : ℕ) :
    tribonacciCoeff₁ (m + 3) =
      tribonacciCoeff₁ (m + 2) + tribonacciCoeff₁ (m + 1) + tribonacciCoeff₁ m := by rfl

/-- The second uniform Tribonacci meta-recurrence coefficient sequence `c_2(m)`, defined by
`tribonacciCoeff₂ 0 = -3`, `tribonacciCoeff₂ 1 = 1`, `tribonacciCoeff₂ 2 = 1` (hence
`tribonacciCoeff₂ 3 = -5`), and
`tribonacciCoeff₂ (m + 3) = -tribonacciCoeff₂ (m + 2) - tribonacciCoeff₂ (m + 1) +
tribonacciCoeff₂ m`. -/
def tribonacciCoeff₂ : ℕ → ℤ
  | 0 => -3
  | 1 => 1
  | 2 => 1
  | m + 3 => -tribonacciCoeff₂ (m + 2) - tribonacciCoeff₂ (m + 1) + tribonacciCoeff₂ m

/-- Explicit pattern-matching characterization of `tribonacciCoeff₂`. -/
theorem tribonacciCoeff₂_def (m : ℕ) :
    tribonacciCoeff₂ m =
      match m with
      | 0 => -3 | 1 => 1 | 2 => 1
      | k + 3 => -tribonacciCoeff₂ (k + 2) - tribonacciCoeff₂ (k + 1) + tribonacciCoeff₂ k := by
  rcases m with _ | _ | _ | k <;> rfl

/-- Evaluation of `tribonacciCoeff₂` at `0`. -/
@[simp, grind =] theorem tribonacciCoeff₂_zero : tribonacciCoeff₂ 0 = -3 := by rfl

/-- Evaluation of `tribonacciCoeff₂` at `1`. -/
@[simp, grind =] theorem tribonacciCoeff₂_one : tribonacciCoeff₂ 1 = 1 := by rfl

/-- Evaluation of `tribonacciCoeff₂` at `2`. -/
@[simp, grind =] theorem tribonacciCoeff₂_two : tribonacciCoeff₂ 2 = 1 := by rfl

/-- Three-step recurrence for `tribonacciCoeff₂`. -/
@[simp, grind =] theorem tribonacciCoeff₂_add_three (m : ℕ) :
    tribonacciCoeff₂ (m + 3) =
      -tribonacciCoeff₂ (m + 2) - tribonacciCoeff₂ (m + 1) + tribonacciCoeff₂ m := by rfl

/-- The sequence `tribonacciCoeff₁` solves `tribonacciRec`. -/
theorem isSolution_tribonacciCoeff₁ : tribonacciRec.IsSolution tribonacciCoeff₁ := by
  rw [tribonacciRec_def, isSolution_orderThree_iff]
  intro m; rw [tribonacciCoeff₁_add_three]; ring

/-! ### Six-Term Finite-Horizon Verification and Uniform Meta-Recurrences -/

/-- The first uniform recurrence coefficient of `tribonacciRec` equals `tribonacciCoeff₁ m` for all
`m : ℕ`. -/
@[simp, grind =]
theorem uniformRecCoeff_tribonacciRec_one (m : ℕ) :
    uniformRecCoeff tribonacciRec 1 m = tribonacciCoeff₁ m := by
  have hd : 0 < tribonacciRec.order := by rw [tribonacciRec_order]; decide
  obtain ⟨h0, h1, h2⟩ := uniformRecCoeff_one_orderThree_init 1 1 1
  rw [← tribonacciRec_def] at h0 h1 h2
  exact congrFun
    (eq_of_isSolution_orderThree tribonacciRec_order (isSolution_uniformRecCoeff_one hd)
      isSolution_tribonacciCoeff₁ h0 h1 (by simpa using h2)) m

/-- **Six-term finite-horizon verification of `tribonacciCoeff₂`.** Because both
`uniformRecCoeff (tribonacciRec.map (Int.castRingHom ℚ)) 2` and `tribonacciCoeff₂` satisfy linear
recurrences of order at most `3`, checking `6` initial terms (`m = 0, ..., 5`) establishes
`uniformRecCoeff tribonacciRec 2 m = tribonacciCoeff₂ m` for every `m : ℕ`. -/
@[simp, grind =]
theorem uniformRecCoeff_tribonacciRec_two (m : ℕ) :
    uniformRecCoeff tribonacciRec 2 m = tribonacciCoeff₂ m := by
  have hF_sol : (⟨3, ![1, -1, -1]⟩ : LinearRecurrence ℤ).IsSolution tribonacciCoeff₂ := by
    rw [isSolution_orderThree_iff]; intro k; rw [tribonacciCoeff₂_add_three]; ring
  refine congrFun
    (eq_uniformRecCoeff_two_of_check_six tribonacciRec_order rfl hF_sol fun k hk ↦ ?_) m
  have hnewton := two_mul_uniformRecCoeff_two_of_order_three tribonacciRec_order k
  rw [uniformRecCoeff_tribonacciRec_one, uniformRecCoeff_tribonacciRec_one] at hnewton
  have hval : tribonacciCoeff₁ (2 * k) - tribonacciCoeff₁ k ^ 2 = 2 * tribonacciCoeff₂ k := by
    interval_cases k <;> decide
  omega

/-- The third uniform recurrence coefficient of `tribonacciRec` is identically `1`. -/
@[simp, grind =]
theorem uniformRecCoeff_tribonacciRec_three (m : ℕ) :
    uniformRecCoeff tribonacciRec 3 m = 1 :=
  uniformRecCoeff_three_of_order_three tribonacciRec_order (by rw [charPoly_tribonacciRec]; simp) m

/-- Shifted uniform Tribonacci meta-recurrence: for all `m, n : ℕ`,
`tribonacci ((n + 3) * m) = tribonacciCoeff₁ m * tribonacci ((n + 2) * m) +
tribonacciCoeff₂ m * tribonacci ((n + 1) * m) + tribonacci (n * m)`. -/
theorem tribonacci_add_three_mul (m n : ℕ) :
    tribonacci ((n + 3) * m) =
      tribonacciCoeff₁ m * tribonacci ((n + 2) * m) +
        tribonacciCoeff₂ m * tribonacci ((n + 1) * m) + tribonacci (n * m) := by
  simpa only [uniformRecCoeff_tribonacciRec_one, uniformRecCoeff_tribonacciRec_two,
    uniformRecCoeff_tribonacciRec_three, one_mul] using
    uniformRec_orderThree_add tribonacciRec_order isSolution_tribonacci m n

/-- **Repaired general Tribonacci meta-recurrence.** For every stride `m : ℕ` and index `3 ≤ n`,
`tribonacci (n * m) = tribonacciCoeff₁ m * tribonacci ((n - 1) * m) +
tribonacciCoeff₂ m * tribonacci ((n - 2) * m) + tribonacci ((n - 3) * m)`. -/
theorem tribonacci_mul_recurrence (m : ℕ) {n : ℕ} (hn : 3 ≤ n) :
    tribonacci (n * m) =
      tribonacciCoeff₁ m * tribonacci ((n - 1) * m) +
        tribonacciCoeff₂ m * tribonacci ((n - 2) * m) + tribonacci ((n - 3) * m) := by
  have h := tribonacci_add_three_mul m (n - 3)
  rwa [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega,
    show n - 3 + 1 = n - 2 by omega] at h

/-- **Explicit Tribonacci recurrences for strides `m = 1, 2, 3, 4, 5, 6`.** For every `3 ≤ n`, the
decimated subsequences `n ↦ tribonacci (m * n)` satisfy the six third-order recurrences with
coefficients `(1, 1, 1)`, `(3, 1, 1)`, `(7, -5, 1)`, `(11, 5, 1)`, `(21, 1, 1)`, and
`(39, -11, 1)`. -/
theorem tribonacci_mul_recurrence_one_to_six {n : ℕ} (hn : 3 ≤ n) :
    tribonacci n = tribonacci (n - 1) + tribonacci (n - 2) + tribonacci (n - 3) ∧
      tribonacci (2 * n) = 3 * tribonacci (2 * (n - 1)) + tribonacci (2 * (n - 2)) +
        tribonacci (2 * (n - 3)) ∧
      tribonacci (3 * n) = 7 * tribonacci (3 * (n - 1)) - 5 * tribonacci (3 * (n - 2)) +
        tribonacci (3 * (n - 3)) ∧
      tribonacci (4 * n) = 11 * tribonacci (4 * (n - 1)) + 5 * tribonacci (4 * (n - 2)) +
        tribonacci (4 * (n - 3)) ∧
      tribonacci (5 * n) = 21 * tribonacci (5 * (n - 1)) + tribonacci (5 * (n - 2)) +
        tribonacci (5 * (n - 3)) ∧
      tribonacci (6 * n) = 39 * tribonacci (6 * (n - 1)) - 11 * tribonacci (6 * (n - 2)) +
        tribonacci (6 * (n - 3)) := by
  have hm (m : ℕ) : tribonacci (m * n) = tribonacciCoeff₁ m * tribonacci (m * (n - 1)) +
      tribonacciCoeff₂ m * tribonacci (m * (n - 2)) + tribonacci (m * (n - 3)) := by
    simpa only [mul_comm m] using tribonacci_mul_recurrence m hn
  have hc : (tribonacciCoeff₁ 1 = 1 ∧ tribonacciCoeff₂ 1 = 1) ∧
      (tribonacciCoeff₁ 2 = 3 ∧ tribonacciCoeff₂ 2 = 1) ∧
      (tribonacciCoeff₁ 3 = 7 ∧ tribonacciCoeff₂ 3 = -5) ∧
      (tribonacciCoeff₁ 4 = 11 ∧ tribonacciCoeff₂ 4 = 5) ∧
      (tribonacciCoeff₁ 5 = 21 ∧ tribonacciCoeff₂ 5 = 1) ∧
      (tribonacciCoeff₁ 6 = 39 ∧ tribonacciCoeff₂ 6 = -11) := by decide
  refine ⟨by have h := hm 1; norm_num [hc.1] at h; exact h,
    by have h := hm 2; norm_num [hc.2.1] at h; linarith,
    by have h := hm 3; norm_num [hc.2.2.1] at h; linarith,
    by have h := hm 4; norm_num [hc.2.2.2.1] at h; linarith,
    by have h := hm 5; norm_num [hc.2.2.2.2.1] at h; linarith,
    by have h := hm 6; norm_num [hc.2.2.2.2.2] at h; linarith⟩

/-- Counterexamples for the unrepaired Tribonacci recurrence display and initial-value subscripts:
`tribonacciCoeff₁` and `tribonacciCoeff₂` refute the repeated-index formula at `m = 1, n = 3`; no
integer sequences `c₁, c₂ : ℕ → ℤ` satisfy `T_{nm} = c₁(m) T_{(n - 1)m} + c₂(m) T_{(n - 1)m} +
T_{(n - 2)m}` for all `m` and `3 ≤ n`; and no sequence `c₁` satisfies both `c₁ 2 = 3, c₁ 3 = 7`
and `c₁ 2 = 1, c₁ 3 = -5`. -/
theorem tribonacci_unrepaired_counterexamples :
    (tribonacci (3 * 1) ≠ tribonacciCoeff₁ 1 * tribonacci ((3 - 1) * 1) +
        tribonacciCoeff₂ 1 * tribonacci ((3 - 1) * 1) + tribonacci ((3 - 2) * 1)) ∧
      (¬ ∃ c₁ c₂ : ℕ → ℤ, ∀ m n : ℕ, 3 ≤ n →
        tribonacci (n * m) = c₁ m * tribonacci ((n - 1) * m) +
          c₂ m * tribonacci ((n - 1) * m) + tribonacci ((n - 2) * m)) ∧
      (¬ ∃ c₁ : ℕ → ℤ, (c₁ 2 = 3 ∧ c₁ 3 = 7) ∧ (c₁ 2 = 1 ∧ c₁ 3 = -5)) := by
  refine ⟨by decide, ?_, fun ⟨c₁, ⟨h2, _⟩, ⟨h2', _⟩⟩ ↦ by omega⟩
  rintro ⟨c₁, c₂, hrec⟩
  have h3 := hrec 1 3 (le_refl 3)
  have h5 := hrec 1 5 (by omega)
  have ht : tribonacci 1 = 0 ∧ tribonacci 2 = 1 ∧ tribonacci 3 = 1 ∧
      tribonacci 4 = 2 ∧ tribonacci 5 = 4 := by decide
  norm_num [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2] at h3 h5
  omega

end Papers.arxiv_2206_14852
