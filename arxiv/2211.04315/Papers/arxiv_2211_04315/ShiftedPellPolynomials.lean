module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04315.PellPolynomials

/-!
# Shifted Pell Polynomials `v_n(X)` and `m_n(X)`

This module formalizes the shifted Pell-Lucas polynomials `v_n(X) = u_n(2X + 1) ∈ ℤ[X]`,
the twin-smooth candidate polynomials `m_n(X) = (p_n(2X + 1) - 1) / 2 ∈ ℤ[X]`, their product
identity `m_n(X)(m_n(X) + 1) = X(X + 1) v_n(X)^2`, and their explicit factorizations for
`1 ≤ n ≤ 12` from Subsection 3.1 of Buzek, Hasan, Liu, Naehrig, and Vigil, *Finding twin smooth
integers by solving Pell equations* (`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.pellPolyV`: the shifted Pell-Lucas polynomial `v_n(X) = u_n(2X + 1)`.
* `Papers.arxiv_2211_04315.eval_pellPolyV_eq_pellLucasU`: evaluation
  `v_n(m) = pellLucasU (2m + 1) n`.
* `Papers.arxiv_2211_04315.pellTwinPolyM`: the twin-smooth candidate polynomial `m_n(X)` with
  `2 * pellTwinPolyM n + 1 = (pellPolyP n).comp (2 * X + 1)` (`two_mul_pellTwinPolyM_add_one`).
* `Papers.arxiv_2211_04315.pellTwinPolyM_mul_add_one`: product identity
  `m_n(X)(m_n(X) + 1) = X(X + 1) v_n(X)^2`.
* `Papers.arxiv_2211_04315.pellPolyV_one_eq`–`Papers.arxiv_2211_04315.pellPolyV_twelve_eq` and
  `Papers.arxiv_2211_04315.pellTwinPolyM_pair_one_eq`–
  `Papers.arxiv_2211_04315.pellTwinPolyM_pair_twelve_eq`: explicit polynomial factorizations for
  `1 ≤ n ≤ 12`.

## Source correspondence

* `pell-twins.tex`, Subsection `\label{sec:successive}` (lines
  317–341 and 354–372):
  * Shifted polynomial `v_n(x) = u_n(2x + 1)` and factorizations for `1 ≤ n ≤ 12` (lines
    317–333): `pellPolyV`, `eval_pellPolyV_eq_pellLucasU`, `pellPolyV_one_eq`–`pellPolyV_twelve_eq`.
  * Equations `\eqref{eqn:mn}` and `\eqref{eqn:mnmnp1}` (lines 335–341): `pellTwinPolyM`,
    `two_mul_pellTwinPolyM_add_one`, `eval_pellTwinPolyM_eq`, `eval_pellTwinPolyM_eq_nat`,
    `pellTwinPolyM_mul_add_one`, `pellTwinPolyM_mul_add_one_int`,
    `pellTwinPolyM_mul_add_one_nat`.
  * Explicit pairs `(m_n, m_n + 1)` for `1 ≤ n ≤ 12` (lines 354–372):
    `pellTwinPolyM_pair_one_eq`–`pellTwinPolyM_pair_twelve_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

open Polynomial

/-- The shifted Pell-Lucas polynomial `v_n(X) = u_n(2 * X + 1) ∈ ℤ[X]` expressing
`U_n(2 * m₁ + 1) = v_n(m₁)` in terms of `m₁`. -/
noncomputable def pellPolyV (n : ℕ) : Polynomial ℤ :=
  (pellPolyU n).comp (2 * Polynomial.X + 1)

/-- Definitional unfolding of `pellPolyV`. -/
theorem pellPolyV_def (n : ℕ) :
    pellPolyV n = (pellPolyU n).comp (2 * Polynomial.X + 1) := by
  rfl

/-- Base value `pellPolyV 0 = 0`. -/
@[simp, grind =]
theorem pellPolyV_zero : pellPolyV 0 = 0 := by
  simp [pellPolyV_def]

/-- Base value `pellPolyV 1 = 1`. -/
@[simp, grind =]
theorem pellPolyV_one : pellPolyV 1 = 1 := by
  simp [pellPolyV_def]

/-- Explicit value `pellPolyV 2 = 4 * X + 2`. -/
theorem pellPolyV_two : pellPolyV 2 = 4 * Polynomial.X + 2 := by
  rw [pellPolyV_def, pellPolyU_two]
  simp only [Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
  ring

/-- Two-step linear recurrence for `pellPolyV`. -/
@[simp]
theorem pellPolyV_add_two (n : ℕ) :
    pellPolyV (n + 2) = (4 * Polynomial.X + 2) * pellPolyV (n + 1) - pellPolyV n := by
  rw [pellPolyV_def, pellPolyU_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp,
    ← pellPolyV_def, ← pellPolyV_def]
  ring

/-- Evaluation of `pellPolyV n` at `m : ℤ` equals `pellLucasU (2 * m + 1) n`. -/
theorem eval_pellPolyV_eq_pellLucasU (n : ℕ) (m : ℤ) :
    (pellPolyV n).eval m = pellLucasU (2 * m + 1) n := by
  rw [pellPolyV_def, Polynomial.eval_comp, pellPolyU_eval]
  simp

/-- Two-step linear recurrence for evaluations of `pellPolyV n` at `m : ℤ`. -/
theorem eval_pellPolyV_add_two (n : ℕ) (m : ℤ) :
    (pellPolyV (n + 2)).eval m =
      (4 * m + 2) * (pellPolyV (n + 1)).eval m - (pellPolyV n).eval m := by
  rw [pellPolyV_add_two]
  simp

/-- The `n`-th twin-smooth candidate polynomial `m_n(X) ∈ ℤ[X]` satisfying
`2 * pellTwinPolyM n + 1 = (pellPolyP n).comp (2 * X + 1)`. -/
noncomputable def pellTwinPolyM : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => Polynomial.X
  | n + 2 =>
    (4 * Polynomial.X + 2) * pellTwinPolyM (n + 1) - pellTwinPolyM n + 2 * Polynomial.X

/-- Definitional unfolding of `pellTwinPolyM`. -/
theorem pellTwinPolyM_def (n : ℕ) :
    pellTwinPolyM n = match n with
      | 0 => 0
      | 1 => Polynomial.X
      | n + 2 =>
        (4 * Polynomial.X + 2) * pellTwinPolyM (n + 1) - pellTwinPolyM n + 2 * Polynomial.X := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base value `pellTwinPolyM 0 = 0`. -/
@[simp, grind =]
theorem pellTwinPolyM_zero : pellTwinPolyM 0 = 0 := by
  rfl

/-- Base value `pellTwinPolyM 1 = X`. -/
@[simp, grind =]
theorem pellTwinPolyM_one : pellTwinPolyM 1 = Polynomial.X := by
  rfl

/-- Two-step recurrence for `pellTwinPolyM`. -/
@[simp, grind =]
theorem pellTwinPolyM_add_two (n : ℕ) :
    pellTwinPolyM (n + 2) =
      (4 * Polynomial.X + 2) * pellTwinPolyM (n + 1) - pellTwinPolyM n + 2 * Polynomial.X := by
  rfl

/-- Explicit value `pellTwinPolyM 2 = 4 * X * (X + 1)`. -/
theorem pellTwinPolyM_two :
    pellTwinPolyM 2 = 4 * Polynomial.X * (Polynomial.X + 1) := by
  rw [pellTwinPolyM_add_two, pellTwinPolyM_one, pellTwinPolyM_zero]
  ring

/-- Polynomial relation `2 * pellTwinPolyM n + 1 = (pellPolyP n).comp (2 * X + 1)`. -/
theorem two_mul_pellTwinPolyM_add_one (n : ℕ) :
    2 * pellTwinPolyM n + 1 = (pellPolyP n).comp (2 * Polynomial.X + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [pellTwinPolyM_add_two, pellPolyP_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp, ← ih0, ← ih1]
    ring

/-- Evaluation relation `2 * (pellTwinPolyM n).eval m + 1 = (pellPolyP n).eval (2 * m + 1)`. -/
theorem two_mul_eval_pellTwinPolyM_add_one (n : ℕ) (m : ℤ) :
    2 * (pellTwinPolyM n).eval m + 1 = (pellPolyP n).eval (2 * m + 1) := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.eval m) (two_mul_pellTwinPolyM_add_one n)
  simpa [Polynomial.eval_comp] using h

/-- For any Pell solution `a₁` with `a₁.x = 2 * m₁ + 1` and `(a₁ ^ n).x = 2 * mₙ + 1`,
`(pellTwinPolyM n).eval m₁ = mₙ`. -/
theorem eval_pellTwinPolyM_eq {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) {m₁ mₙ : ℤ}
    (hx₁ : a₁.x = 2 * m₁ + 1) (hxₙ : (a₁ ^ n).x = 2 * mₙ + 1) :
    (pellTwinPolyM n).eval m₁ = mₙ := by
  have h := two_mul_eval_pellTwinPolyM_add_one n m₁
  rw [← hx₁, pellPolyP_eval_x, pellNthSol_def, hxₙ] at h
  omega

private lemma x_eq_two_mul_half_add_one {Δ : ℕ} {a : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha : 0 < a.x) :
    a.x = 2 * (((a.x.natAbs - 1) / 2 : ℕ) : ℤ) + 1 := by
  have hsq : a.x ^ 2 = 1 + 2 * ((Δ : ℤ) * a.y ^ 2) := by linear_combination a.prop
  have hx_odd : Odd a.x := by
    rcases Int.even_or_odd a.x with ⟨k, hk⟩ | hx
    · exfalso
      have h2 : (2 : ℤ) ∣ 1 :=
        ⟨2 * k ^ 2 - (Δ : ℤ) * a.y ^ 2, by rw [hk] at hsq; linear_combination -hsq⟩
      omega
    · exact hx
  obtain ⟨k, hk⟩ := hx_odd
  have hk_nonneg : 0 ≤ k := by omega
  have habs : a.x.natAbs = 2 * k.natAbs + 1 := by
    zify
    rw [abs_of_nonneg ha.le, abs_of_nonneg hk_nonneg, hk]
  have hdiv : (a.x.natAbs - 1) / 2 = k.natAbs := by omega
  rw [hdiv, Int.natAbs_of_nonneg hk_nonneg, hk]

/-- For any Pell solution `a₁` to `x ^ 2 - 2 * Δ * y ^ 2 = 1` with `0 < a₁.x`, evaluating
`pellTwinPolyM n` at `m₁ = (a₁.x.natAbs - 1) / 2` yields `mₙ = ((a₁ ^ n).x.natAbs - 1) / 2`. -/
theorem eval_pellTwinPolyM_eq_nat {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : 0 < a₁.x) (n : ℕ) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    (pellTwinPolyM n).eval (m₁ : ℤ) = (mₙ : ℤ) := by
  have hx₁ := x_eq_two_mul_half_add_one ha₁
  have hxn_pos : 0 < (a₁ ^ n).x := Pell.Solution₁.x_pow_pos ha₁ n
  have hxₙ := x_eq_two_mul_half_add_one hxn_pos
  exact eval_pellTwinPolyM_eq a₁ n hx₁ hxₙ

private theorem pellPolyP_succ_and_pellPolyU_succ (n : ℕ) :
    pellPolyP (n + 1) = Polynomial.X * pellPolyP n + (Polynomial.X ^ 2 - 1) * pellPolyU n ∧
      pellPolyU (n + 1) = pellPolyP n + Polynomial.X * pellPolyU n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [pellPolyP_add_two, ih.1, ih.2]
      ring
    · rw [pellPolyU_add_two, ih.1, ih.2]
      ring

private theorem pellPolyP_sq_sub (n : ℕ) :
    pellPolyP n ^ 2 - (Polynomial.X ^ 2 - 1) * pellPolyU n ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(pellPolyP_succ_and_pellPolyU_succ n).1, (pellPolyP_succ_and_pellPolyU_succ n).2]
    calc
      (Polynomial.X * pellPolyP n + (Polynomial.X ^ 2 - 1) * pellPolyU n) ^ 2 -
          (Polynomial.X ^ 2 - 1) * (pellPolyP n + Polynomial.X * pellPolyU n) ^ 2
        = pellPolyP n ^ 2 - (Polynomial.X ^ 2 - 1) * pellPolyU n ^ 2 := by ring
      _ = 1 := ih

/-- Polynomial product identity
`pellTwinPolyM n * (pellTwinPolyM n + 1) = X * (X + 1) * pellPolyV n ^ 2` in `ℤ[X]`. -/
theorem pellTwinPolyM_mul_add_one (n : ℕ) :
    pellTwinPolyM n * (pellTwinPolyM n + 1) =
      Polynomial.X * (Polynomial.X + 1) * pellPolyV n ^ 2 := by
  have hcomp := congrArg (fun p : Polynomial ℤ ↦ p.comp (2 * Polynomial.X + 1))
    (pellPolyP_sq_sub n)
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.one_comp, ← two_mul_pellTwinPolyM_add_one, ← pellPolyV_def] at hcomp
  have h4 : (4 : Polynomial ℤ) * (pellTwinPolyM n * (pellTwinPolyM n + 1)) =
      (4 : Polynomial ℤ) * (Polynomial.X * (Polynomial.X + 1) * pellPolyV n ^ 2) := by
    linear_combination hcomp
  exact mul_left_cancel₀ (by norm_num) h4

/-- Integer product identity `mₙ * (mₙ + 1) = m₁ * (m₁ + 1) * (pellPolyV n).eval m₁ ^ 2` for
any Pell solution `a₁` with `a₁.x = 2 * m₁ + 1` and `(a₁ ^ n).x = 2 * mₙ + 1`. -/
theorem pellTwinPolyM_mul_add_one_int {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) {m₁ mₙ : ℤ}
    (hx₁ : a₁.x = 2 * m₁ + 1) (hxₙ : (a₁ ^ n).x = 2 * mₙ + 1) :
    mₙ * (mₙ + 1) = m₁ * (m₁ + 1) * (pellPolyV n).eval m₁ ^ 2 := by
  have hm : (pellTwinPolyM n).eval m₁ = mₙ := eval_pellTwinPolyM_eq a₁ n hx₁ hxₙ
  have h := congrArg (fun p : Polynomial ℤ ↦ p.eval m₁) (pellTwinPolyM_mul_add_one n)
  simpa [hm] using h

/-- Natural-number product identity
`mₙ * (mₙ + 1) = m₁ * (m₁ + 1) * ((pellPolyV n).eval (m₁ : ℤ)).natAbs ^ 2` for any Pell
solution `a₁` to `x ^ 2 - 2 * Δ * y ^ 2 = 1` with `0 < a₁.x`. -/
theorem pellTwinPolyM_mul_add_one_nat {Δ : ℕ} {a₁ : Pell.Solution₁ (2 * (Δ : ℤ))}
    (ha₁ : 0 < a₁.x) (n : ℕ) :
    let m₁ := (a₁.x.natAbs - 1) / 2
    let mₙ := ((a₁ ^ n).x.natAbs - 1) / 2
    mₙ * (mₙ + 1) = m₁ * (m₁ + 1) * ((pellPolyV n).eval (m₁ : ℤ)).natAbs ^ 2 := by
  have hx₁ := x_eq_two_mul_half_add_one ha₁
  have hxₙ := x_eq_two_mul_half_add_one (Pell.Solution₁.x_pow_pos ha₁ n)
  have hint := pellTwinPolyM_mul_add_one_int a₁ n hx₁ hxₙ
  zify
  rw [sq_abs]
  exact hint

/-! ### Explicit Factorizations of `v_n(X)` and `(m_n(X), m_n(X) + 1)` (`1 ≤ n ≤ 12`) -/

section ExplicitFactorizations

/-- Explicit factorization `v_1(X) = 1`. -/
theorem pellPolyV_one_eq : pellPolyV 1 = 1 :=
  pellPolyV_one

/-- Explicit factorization `v_2(X) = 2 * (2 * X + 1)`. -/
theorem pellPolyV_two_eq : pellPolyV 2 = 2 * (2 * Polynomial.X + 1) := by
  rw [pellPolyV_two]
  ring

/-- Explicit factorization `v_3(X) = (4 * X + 1) * (4 * X + 3)`. -/
theorem pellPolyV_three_eq :
    pellPolyV 3 = (4 * Polynomial.X + 1) * (4 * Polynomial.X + 3) := by
  rw [show pellPolyV 3 = pellPolyV (1 + 2) from rfl, pellPolyV_add_two, pellPolyV_two_eq,
    pellPolyV_one_eq]
  ring

/-- Explicit factorization `v_4(X) = 4 * (2 * X + 1) * (8 * X^2 + 8 * X + 1)`. -/
theorem pellPolyV_four_eq :
    pellPolyV 4 = 4 * (2 * Polynomial.X + 1) * (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) := by
  rw [show pellPolyV 4 = pellPolyV (2 + 2) from rfl, pellPolyV_add_two, pellPolyV_three_eq,
    pellPolyV_two_eq]
  ring

/-- Explicit factorization `v_5(X) = (16 * X^2 + 12 * X + 1) * (16 * X^2 + 20 * X + 5)`. -/
theorem pellPolyV_five_eq :
    pellPolyV 5 =
      (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) *
        (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) := by
  rw [show pellPolyV 5 = pellPolyV (3 + 2) from rfl, pellPolyV_add_two, pellPolyV_four_eq,
    pellPolyV_three_eq]
  ring

/-- Explicit factorization
`v_6(X) = 2 * (2 * X + 1) * (4 * X + 1) * (4 * X + 3) * (16 * X^2 + 16 * X + 1)`. -/
theorem pellPolyV_six_eq :
    pellPolyV 6 =
      2 * (2 * Polynomial.X + 1) * (4 * Polynomial.X + 1) * (4 * Polynomial.X + 3) *
        (16 * Polynomial.X ^ 2 + 16 * Polynomial.X + 1) := by
  rw [show pellPolyV 6 = pellPolyV (4 + 2) from rfl, pellPolyV_add_two, pellPolyV_five_eq,
    pellPolyV_four_eq]
  ring

/-- Explicit factorization
`v_7(X) = (64 * X^3 + 80 * X^2 + 24 * X + 1) * (64 * X^3 + 112 * X^2 + 56 * X + 7)`. -/
theorem pellPolyV_seven_eq :
    pellPolyV 7 =
      (64 * Polynomial.X ^ 3 + 80 * Polynomial.X ^ 2 + 24 * Polynomial.X + 1) *
        (64 * Polynomial.X ^ 3 + 112 * Polynomial.X ^ 2 + 56 * Polynomial.X + 7) := by
  rw [show pellPolyV 7 = pellPolyV (5 + 2) from rfl, pellPolyV_add_two, pellPolyV_six_eq,
    pellPolyV_five_eq]
  ring

/-- Explicit factorization
`v_8(X) = 8 * (2 * X + 1) * (8 * X^2 + 8 * X + 1) *`
`(128 * X^4 + 256 * X^3 + 160 * X^2 + 32 * X + 1)`. -/
theorem pellPolyV_eight_eq :
    pellPolyV 8 =
      8 * (2 * Polynomial.X + 1) * (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) *
        (128 * Polynomial.X ^ 4 + 256 * Polynomial.X ^ 3 + 160 * Polynomial.X ^ 2 +
          32 * Polynomial.X + 1) := by
  rw [show pellPolyV 8 = pellPolyV (6 + 2) from rfl, pellPolyV_add_two, pellPolyV_seven_eq,
    pellPolyV_six_eq]
  ring

/-- Explicit factorization
`v_9(X) = (4 * X + 1) * (4 * X + 3) * (64 * X^3 + 96 * X^2 + 36 * X + 1) *`
`(64 * X^3 + 96 * X^2 + 36 * X + 3)`. -/
theorem pellPolyV_nine_eq :
    pellPolyV 9 =
      (4 * Polynomial.X + 1) * (4 * Polynomial.X + 3) *
        (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 1) *
        (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 3) := by
  rw [show pellPolyV 9 = pellPolyV (7 + 2) from rfl, pellPolyV_add_two, pellPolyV_eight_eq,
    pellPolyV_seven_eq]
  ring

/-- Explicit factorization
`v_{10}(X) = 2 * (2 * X + 1) * (16 * X^2 + 12 * X + 1) * (16 * X^2 + 20 * X + 5) *`
`(256 * X^4 + 512 * X^3 + 304 * X^2 + 48 * X + 1)`. -/
theorem pellPolyV_ten_eq :
    pellPolyV 10 =
      2 * (2 * Polynomial.X + 1) * (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) *
        (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) *
        (256 * Polynomial.X ^ 4 + 512 * Polynomial.X ^ 3 + 304 * Polynomial.X ^ 2 +
          48 * Polynomial.X + 1) := by
  rw [show pellPolyV 10 = pellPolyV (8 + 2) from rfl, pellPolyV_add_two, pellPolyV_nine_eq,
    pellPolyV_eight_eq]
  ring

/-- Explicit factorization
`v_{11}(X) = (1024 * X^5 + 2304 * X^4 + 1792 * X^3 + 560 * X^2 + 60 * X + 1) *`
`(1024 * X^5 + 2816 * X^4 + 2816 * X^3 + 1232 * X^2 + 220 * X + 11)`. -/
theorem pellPolyV_eleven_eq :
    pellPolyV 11 =
      (1024 * Polynomial.X ^ 5 + 2304 * Polynomial.X ^ 4 + 1792 * Polynomial.X ^ 3 +
          560 * Polynomial.X ^ 2 + 60 * Polynomial.X + 1) *
        (1024 * Polynomial.X ^ 5 + 2816 * Polynomial.X ^ 4 + 2816 * Polynomial.X ^ 3 +
          1232 * Polynomial.X ^ 2 + 220 * Polynomial.X + 11) := by
  rw [show pellPolyV 11 = pellPolyV (9 + 2) from rfl, pellPolyV_add_two, pellPolyV_ten_eq,
    pellPolyV_nine_eq]
  ring

/-- Explicit factorization
`v_{12}(X) = 4 * (2 * X + 1) * (4 * X + 1) * (4 * X + 3) * (8 * X^2 + 8 * X + 1) *`
`(16 * X^2 + 16 * X + 1) * (256 * X^4 + 512 * Polynomial.X^3 + 320 * X^2 + 64 * X + 1)`. -/
theorem pellPolyV_twelve_eq :
    pellPolyV 12 =
      4 * (2 * Polynomial.X + 1) * (4 * Polynomial.X + 1) * (4 * Polynomial.X + 3) *
        (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) *
        (16 * Polynomial.X ^ 2 + 16 * Polynomial.X + 1) *
        (256 * Polynomial.X ^ 4 + 512 * Polynomial.X ^ 3 + 320 * Polynomial.X ^ 2 +
          64 * Polynomial.X + 1) := by
  rw [show pellPolyV 12 = pellPolyV (10 + 2) from rfl, pellPolyV_add_two, pellPolyV_eleven_eq,
    pellPolyV_ten_eq]
  ring

/-- Explicit pair `(m_1(X), m_1(X) + 1)`. -/
theorem pellTwinPolyM_pair_one_eq :
    (pellTwinPolyM 1, pellTwinPolyM 1 + 1) = (Polynomial.X, Polynomial.X + 1) := by
  rfl

/-- Explicit pair `(m_2(X), m_2(X) + 1)`. -/
theorem pellTwinPolyM_pair_two_eq :
    (pellTwinPolyM 2, pellTwinPolyM 2 + 1) =
      (4 * Polynomial.X * (Polynomial.X + 1), (2 * Polynomial.X + 1) ^ 2) := by
  refine Prod.ext pellTwinPolyM_two ?_
  rw [pellTwinPolyM_two]
  ring

/-- Explicit pair `(m_3(X), m_3(X) + 1)`. -/
theorem pellTwinPolyM_pair_three_eq :
    (pellTwinPolyM 3, pellTwinPolyM 3 + 1) =
      (Polynomial.X * (4 * Polynomial.X + 3) ^ 2,
        (Polynomial.X + 1) * (4 * Polynomial.X + 1) ^ 2) := by
  have h2 : pellTwinPolyM 2 = 4 * Polynomial.X * (Polynomial.X + 1) :=
    congrArg Prod.fst pellTwinPolyM_pair_two_eq
  have h1 : pellTwinPolyM 3 = Polynomial.X * (4 * Polynomial.X + 3) ^ 2 := by
    rw [show pellTwinPolyM 3 = pellTwinPolyM (1 + 2) from rfl, pellTwinPolyM_add_two,
      h2, pellTwinPolyM_one]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_4(X), m_4(X) + 1)`. -/
theorem pellTwinPolyM_pair_four_eq :
    (pellTwinPolyM 4, pellTwinPolyM 4 + 1) =
      (16 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2,
        (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) ^ 2) := by
  have h2 : pellTwinPolyM 2 = 4 * Polynomial.X * (Polynomial.X + 1) :=
    congrArg Prod.fst pellTwinPolyM_pair_two_eq
  have h3 : pellTwinPolyM 3 = Polynomial.X * (4 * Polynomial.X + 3) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_three_eq
  have h1 : pellTwinPolyM 4 =
      16 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 := by
    rw [show pellTwinPolyM 4 = pellTwinPolyM (2 + 2) from rfl, pellTwinPolyM_add_two, h3, h2]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_5(X), m_5(X) + 1)`. -/
theorem pellTwinPolyM_pair_five_eq :
    (pellTwinPolyM 5, pellTwinPolyM 5 + 1) =
      (Polynomial.X * (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2,
        (Polynomial.X + 1) * (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) ^ 2) := by
  have h3 : pellTwinPolyM 3 = Polynomial.X * (4 * Polynomial.X + 3) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_three_eq
  have h4 : pellTwinPolyM 4 =
      16 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_four_eq
  have h1 : pellTwinPolyM 5 =
      Polynomial.X * (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2 := by
    rw [show pellTwinPolyM 5 = pellTwinPolyM (3 + 2) from rfl, pellTwinPolyM_add_two, h4, h3]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_6(X), m_6(X) + 1)`. -/
theorem pellTwinPolyM_pair_six_eq :
    (pellTwinPolyM 6, pellTwinPolyM 6 + 1) =
      (4 * Polynomial.X * (Polynomial.X + 1) * (4 * Polynomial.X + 1) ^ 2 *
          (4 * Polynomial.X + 3) ^ 2,
        (2 * Polynomial.X + 1) ^ 2 * (16 * Polynomial.X ^ 2 + 16 * Polynomial.X + 1) ^ 2) := by
  have h4 : pellTwinPolyM 4 =
      16 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_four_eq
  have h5 : pellTwinPolyM 5 =
      Polynomial.X * (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_five_eq
  have h1 : pellTwinPolyM 6 =
      4 * Polynomial.X * (Polynomial.X + 1) * (4 * Polynomial.X + 1) ^ 2 *
        (4 * Polynomial.X + 3) ^ 2 := by
    rw [show pellTwinPolyM 6 = pellTwinPolyM (4 + 2) from rfl, pellTwinPolyM_add_two, h5, h4]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_7(X), m_7(X) + 1)`. -/
theorem pellTwinPolyM_pair_seven_eq :
    (pellTwinPolyM 7, pellTwinPolyM 7 + 1) =
      (Polynomial.X * (64 * Polynomial.X ^ 3 + 112 * Polynomial.X ^ 2 + 56 * Polynomial.X + 7) ^ 2,
        (Polynomial.X + 1) *
          (64 * Polynomial.X ^ 3 + 80 * Polynomial.X ^ 2 + 24 * Polynomial.X + 1) ^ 2) := by
  have h5 : pellTwinPolyM 5 =
      Polynomial.X * (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_five_eq
  have h6 : pellTwinPolyM 6 =
      4 * Polynomial.X * (Polynomial.X + 1) * (4 * Polynomial.X + 1) ^ 2 *
        (4 * Polynomial.X + 3) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_six_eq
  have h1 : pellTwinPolyM 7 =
      Polynomial.X *
        (64 * Polynomial.X ^ 3 + 112 * Polynomial.X ^ 2 + 56 * Polynomial.X + 7) ^ 2 := by
    rw [show pellTwinPolyM 7 = pellTwinPolyM (5 + 2) from rfl, pellTwinPolyM_add_two, h6, h5]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_8(X), m_8(X) + 1)`. -/
theorem pellTwinPolyM_pair_eight_eq :
    (pellTwinPolyM 8, pellTwinPolyM 8 + 1) =
      (64 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 *
          (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) ^ 2,
        (128 * Polynomial.X ^ 4 + 256 * Polynomial.X ^ 3 + 160 * Polynomial.X ^ 2 +
          32 * Polynomial.X + 1) ^ 2) := by
  have h6 : pellTwinPolyM 6 =
      4 * Polynomial.X * (Polynomial.X + 1) * (4 * Polynomial.X + 1) ^ 2 *
        (4 * Polynomial.X + 3) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_six_eq
  have h7 : pellTwinPolyM 7 =
      Polynomial.X *
        (64 * Polynomial.X ^ 3 + 112 * Polynomial.X ^ 2 + 56 * Polynomial.X + 7) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_seven_eq
  have h1 : pellTwinPolyM 8 =
      64 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 *
        (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) ^ 2 := by
    rw [show pellTwinPolyM 8 = pellTwinPolyM (6 + 2) from rfl, pellTwinPolyM_add_two, h7, h6]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_9(X), m_9(X) + 1)`. -/
theorem pellTwinPolyM_pair_nine_eq :
    (pellTwinPolyM 9, pellTwinPolyM 9 + 1) =
      (Polynomial.X * (4 * Polynomial.X + 3) ^ 2 *
          (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 3) ^ 2,
        (Polynomial.X + 1) * (4 * Polynomial.X + 1) ^ 2 *
          (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 1) ^ 2) := by
  have h7 : pellTwinPolyM 7 =
      Polynomial.X *
        (64 * Polynomial.X ^ 3 + 112 * Polynomial.X ^ 2 + 56 * Polynomial.X + 7) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_seven_eq
  have h8 : pellTwinPolyM 8 =
      64 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 *
        (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_eight_eq
  have h1 : pellTwinPolyM 9 =
      Polynomial.X * (4 * Polynomial.X + 3) ^ 2 *
        (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 3) ^ 2 := by
    rw [show pellTwinPolyM 9 = pellTwinPolyM (7 + 2) from rfl, pellTwinPolyM_add_two, h8, h7]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_{10}(X), m_{10}(X) + 1)`. -/
theorem pellTwinPolyM_pair_ten_eq :
    (pellTwinPolyM 10, pellTwinPolyM 10 + 1) =
      (4 * Polynomial.X * (Polynomial.X + 1) *
          (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) ^ 2 *
          (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2,
        (2 * Polynomial.X + 1) ^ 2 *
          (256 * Polynomial.X ^ 4 + 512 * Polynomial.X ^ 3 + 304 * Polynomial.X ^ 2 +
            48 * Polynomial.X + 1) ^ 2) := by
  have h8 : pellTwinPolyM 8 =
      64 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 *
        (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_eight_eq
  have h9 : pellTwinPolyM 9 =
      Polynomial.X * (4 * Polynomial.X + 3) ^ 2 *
        (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 3) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_nine_eq
  have h1 : pellTwinPolyM 10 =
      4 * Polynomial.X * (Polynomial.X + 1) *
        (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) ^ 2 *
        (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2 := by
    rw [show pellTwinPolyM 10 = pellTwinPolyM (8 + 2) from rfl, pellTwinPolyM_add_two, h9, h8]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_{11}(X), m_{11}(X) + 1)`. -/
theorem pellTwinPolyM_pair_eleven_eq :
    (pellTwinPolyM 11, pellTwinPolyM 11 + 1) =
      (Polynomial.X *
          (1024 * Polynomial.X ^ 5 + 2816 * Polynomial.X ^ 4 + 2816 * Polynomial.X ^ 3 +
            1232 * Polynomial.X ^ 2 + 220 * Polynomial.X + 11) ^ 2,
        (Polynomial.X + 1) *
          (1024 * Polynomial.X ^ 5 + 2304 * Polynomial.X ^ 4 + 1792 * Polynomial.X ^ 3 +
            560 * Polynomial.X ^ 2 + 60 * Polynomial.X + 1) ^ 2) := by
  have h9 : pellTwinPolyM 9 =
      Polynomial.X * (4 * Polynomial.X + 3) ^ 2 *
        (64 * Polynomial.X ^ 3 + 96 * Polynomial.X ^ 2 + 36 * Polynomial.X + 3) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_nine_eq
  have h10 : pellTwinPolyM 10 =
      4 * Polynomial.X * (Polynomial.X + 1) *
        (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) ^ 2 *
        (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_ten_eq
  have h1 : pellTwinPolyM 11 =
      Polynomial.X *
        (1024 * Polynomial.X ^ 5 + 2816 * Polynomial.X ^ 4 + 2816 * Polynomial.X ^ 3 +
          1232 * Polynomial.X ^ 2 + 220 * Polynomial.X + 11) ^ 2 := by
    rw [show pellTwinPolyM 11 = pellTwinPolyM (9 + 2) from rfl, pellTwinPolyM_add_two, h10, h9]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

/-- Explicit pair `(m_{12}(X), m_{12}(X) + 1)`. -/
theorem pellTwinPolyM_pair_twelve_eq :
    (pellTwinPolyM 12, pellTwinPolyM 12 + 1) =
      (16 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 *
          (4 * Polynomial.X + 1) ^ 2 * (4 * Polynomial.X + 3) ^ 2 *
          (16 * Polynomial.X ^ 2 + 16 * Polynomial.X + 1) ^ 2,
        (8 * Polynomial.X ^ 2 + 8 * Polynomial.X + 1) ^ 2 *
          (256 * Polynomial.X ^ 4 + 512 * Polynomial.X ^ 3 + 320 * Polynomial.X ^ 2 +
            64 * Polynomial.X + 1) ^ 2) := by
  have h10 : pellTwinPolyM 10 =
      4 * Polynomial.X * (Polynomial.X + 1) *
        (16 * Polynomial.X ^ 2 + 12 * Polynomial.X + 1) ^ 2 *
        (16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_ten_eq
  have h11 : pellTwinPolyM 11 =
      Polynomial.X *
        (1024 * Polynomial.X ^ 5 + 2816 * Polynomial.X ^ 4 + 2816 * Polynomial.X ^ 3 +
          1232 * Polynomial.X ^ 2 + 220 * Polynomial.X + 11) ^ 2 :=
    congrArg Prod.fst pellTwinPolyM_pair_eleven_eq
  have h1 : pellTwinPolyM 12 =
      16 * Polynomial.X * (Polynomial.X + 1) * (2 * Polynomial.X + 1) ^ 2 *
        (4 * Polynomial.X + 1) ^ 2 * (4 * Polynomial.X + 3) ^ 2 *
        (16 * Polynomial.X ^ 2 + 16 * Polynomial.X + 1) ^ 2 := by
    rw [show pellTwinPolyM 12 = pellTwinPolyM (10 + 2) from rfl, pellTwinPolyM_add_two, h11, h10]
    ring
  exact Prod.ext h1 (by rw [h1]; ring)

end ExplicitFactorizations

end Papers.arxiv_2211_04315
