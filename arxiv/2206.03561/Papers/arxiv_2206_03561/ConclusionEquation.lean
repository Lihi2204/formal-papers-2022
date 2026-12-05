module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Specializations and Generalized Equation (`arXiv:2206.03561`)

This module formalizes Section 5 of Idir Sadani's *"Stability of a new generalized reciprocal type
functional equation"* (`arXiv:2206.03561`): both item 1 (`main.tex` line 629), showing that the
paper's equation `(\ref{eq0})` specializes at `l = 2, 4, 7, 8` to the quadratic `(\ref{reci2})`,
quartic `(\ref{reci5})`, corrected septic `(\ref{reci6})`, and octic `(\ref{reci7})` equations,
and item 2 (`main.tex` lines 630–632), formalizing the concluding generalized functional equation
`(\ref{eqnp})`.

## Main declarations

- `Papers.arxiv_2206_03561.eq0_l2_eq_reci2`,
  `Papers.arxiv_2206_03561.eq0_l4_eq_reci5`,
  `Papers.arxiv_2206_03561.eq0_l7_eq_reci6_corrected`,
  `Papers.arxiv_2206_03561.eq0_l8_eq_reci7`:
  explicit algebraic specializations of `diffOpReal l` at `l = 2, 4, 7, 8` matching Section 1
  equations `(\ref{reci2})`, `(\ref{reci5})`, corrected `(\ref{reci6})`, and `(\ref{reci7})`.
- `Papers.arxiv_2206_03561.counterexample_sec1_reci6_typo`:
  verifies that `S(x) = 1 / x^7` satisfies `IsReciprocalEqReal 7 S`, while the misprinted
  `128 S(x)` term in `(\ref{reci6})` (`main.tex` line 107) disagrees with `S(2x + y) + S(2x - y)`
  on valid non-singular inputs.
- `Papers.arxiv_2206_03561.diffOpSec5`:
  difference operator `f(2x + y) + f(x + 2y) - N_n(x, y) / D_n(x, y)^n` for the Section 5
  generalized reciprocal functional equation.
- `Papers.arxiv_2206_03561.IsReciprocalEqSec5`:
  global functional equation predicate on `ℝˣ` requiring `diffOpSec5 n f x y = 0` whenever all
  three denominators `2x + y`, `x + 2y`, and `D_n(x, y)` are nonzero.
- `Papers.arxiv_2206_03561.conclusion_eqnp_solution`:
  proves that for all `n ≥ 1` and `c > 0`, `f(x) = c / x^n` satisfies `diffOpSec5 n f x y = 0`
  on every same-sign pair `x, y : ℝˣ` (`0 < (x : ℝ) * (y : ℝ)`).
- `Papers.arxiv_2206_03561.conclusion_eqnp_solution_of_odd`:
  proves that when `n ≥ 1` is odd and `c ≠ 0`, `f(x) = c / x^n` is a global solution of
  `IsReciprocalEqSec5 n f` on all of `ℝˣ`.
- `Papers.arxiv_2206_03561.counterexample_sec5_eqnp_even`:
  proves that when `n ≥ 2` is even and `c > 0`, `f(x) = c / x^n` fails `IsReciprocalEqSec5 n f`
  on opposite-sign pairs such as `(x, y) = (-1, 3)`.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`):
  - Section 1, Eq. `(\ref{reci6})` (line 107) and Section 5, item 1 (line 629):
    `eq0_l2_eq_reci2`, `eq0_l4_eq_reci5`, `eq0_l7_eq_reci6_corrected`, `eq0_l8_eq_reci7`,
    `counterexample_sec1_reci6_typo`.
  - Section 5, item 2, Eq. `(\ref{eqnp})` (lines 630–632): `diffOpSec5`, `IsReciprocalEqSec5`,
    `conclusion_eqnp_solution`, `conclusion_eqnp_solution_of_odd`, `counterexample_sec5_eqnp_even`.

## Formalization notes

- Section 1, Eq. `(\ref{reci6})` (`main.tex` line 107) and Section 5, item 1 (`main.tex` line 629):
  The printed septic equation `(\ref{reci6})` writes `128 S(x)` where `(\ref{eq0})` at `l = 7`
  gives `128 S(y)`. `eq0_l7_eq_reci6_corrected` states the exact specialization and
  `counterexample_sec1_reci6_typo` exhibits the discrepancy for `S(x) = 1 / x^7` on valid
  non-singular inputs.
- Section 5, Eq. `(\ref{eqnp})` (`main.tex` lines 631–632):
  For even `n ≥ 2` and `c > 0`, `f(x) = c / x^n` has principal `n`-th root `c^(1/n) / |x|`,
  so `(\ref{eqnp})` holds for same-sign pairs `x * y > 0` (in particular on `(0, ∞)`),
  whereas it fails on opposite-sign pairs such as `(x, y) = (-1, 3)` for `n = 2`.
  See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2206_03561

/-- Difference operator for the Section 5 generalized reciprocal equation:
`f(2x + y) + f(x + 2y) - N_n(x, y) / D_n(x, y)^n`,
where `N_n(x, y) = f(x) f(y) ∑_{k=0}^n (2^(n-k) + 2^k) C(n, k) f(x)^(k/n) f(y)^((n-k)/n)`
and `D_n(x, y) = 2 f(x)^(2/n) + 5 f(x)^(1/n) f(y)^(1/n) + 2 f(y)^(2/n)`.
Returns `0` when any required denominator (`2x + y`, `x + 2y`, or `D_n(x, y)`) vanishes. -/
noncomputable def diffOpSec5 (n : ℕ) (f : ℝˣ → ℝ) (x y : ℝˣ) : ℝ :=
  if hp : 2 * (x : ℝ) + (y : ℝ) = 0 then 0
  else if hq : (x : ℝ) + 2 * (y : ℝ) = 0 then 0
  else
    let den : ℝ :=
      2 * realRatPow (f x) 2 n +
      5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
      2 * realRatPow (f y) 2 n
    if den = 0 then 0
    else
      let num : ℝ :=
        f x * f y * ∑ k ∈ Finset.range (n + 1),
          ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
            realRatPow (f x) k n * realRatPow (f y) (n - k) n
      f (nzReal (2 * (x : ℝ) + (y : ℝ)) hp) +
        f (nzReal ((x : ℝ) + 2 * (y : ℝ)) hq) - num / den ^ n

theorem diffOpSec5_def (n : ℕ) (f : ℝˣ → ℝ) (x y : ℝˣ) :
    diffOpSec5 n f x y =
      (if hp : 2 * (x : ℝ) + (y : ℝ) = 0 then 0
      else if hq : (x : ℝ) + 2 * (y : ℝ) = 0 then 0
      else
        let den : ℝ :=
          2 * realRatPow (f x) 2 n +
          5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
          2 * realRatPow (f y) 2 n
        if den = 0 then 0
        else
          let num : ℝ :=
            f x * f y * ∑ k ∈ Finset.range (n + 1),
              ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
                realRatPow (f x) k n * realRatPow (f y) (n - k) n
          f (nzReal (2 * (x : ℝ) + (y : ℝ)) hp) +
            f (nzReal ((x : ℝ) + 2 * (y : ℝ)) hq) - num / den ^ n) :=
  rfl

theorem diffOpSec5_eq_of_ne (n : ℕ) (f : ℝˣ → ℝ) {x y : ℝˣ}
    (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hq : (x : ℝ) + 2 * (y : ℝ) ≠ 0)
    (hden : 2 * realRatPow (f x) 2 n +
      5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
      2 * realRatPow (f y) 2 n ≠ 0) :
    diffOpSec5 n f x y =
      f (nzReal (2 * (x : ℝ) + (y : ℝ)) hp) +
        f (nzReal ((x : ℝ) + 2 * (y : ℝ)) hq) -
        (f x * f y * ∑ k ∈ Finset.range (n + 1),
          ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
            realRatPow (f x) k n * realRatPow (f y) (n - k) n) /
          (2 * realRatPow (f x) 2 n +
            5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
            2 * realRatPow (f y) 2 n) ^ n := by
  rw [diffOpSec5_def]
  simp only [dite_eq_right hp, dite_eq_right hq, ite_eq_right hden]

/-- Generalized reciprocal functional equation on `ℝˣ`: for all `x, y : ℝˣ` with `2x + y ≠ 0`,
`x + 2y ≠ 0`, and nonvanishing denominator
`2 f(x)^(2/n) + 5 f(x)^(1/n) f(y)^(1/n) + 2 f(y)^(2/n) ≠ 0`,
`diffOpSec5 n f x y = 0`. -/
def IsReciprocalEqSec5 (n : ℕ) (f : ℝˣ → ℝ) : Prop :=
  ∀ x y : ℝˣ,
    2 * (x : ℝ) + (y : ℝ) ≠ 0 →
    (x : ℝ) + 2 * (y : ℝ) ≠ 0 →
    2 * realRatPow (f x) 2 n +
      5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
      2 * realRatPow (f y) 2 n ≠ 0 →
    diffOpSec5 n f x y = 0

theorem isReciprocalEqSec5_def (n : ℕ) (f : ℝˣ → ℝ) :
    IsReciprocalEqSec5 n f ↔
      ∀ x y : ℝˣ,
        2 * (x : ℝ) + (y : ℝ) ≠ 0 →
        (x : ℝ) + 2 * (y : ℝ) ≠ 0 →
        2 * realRatPow (f x) 2 n +
          5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
          2 * realRatPow (f y) 2 n ≠ 0 →
        diffOpSec5 n f x y = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isReciprocalEqSec5_iff (n : ℕ) (f : ℝˣ → ℝ) :
    IsReciprocalEqSec5 n f ↔
      ∀ x y : ℝˣ,
        (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) →
        (hq : (x : ℝ) + 2 * (y : ℝ) ≠ 0) →
        (2 * realRatPow (f x) 2 n +
          5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
          2 * realRatPow (f y) 2 n ≠ 0) →
        f (nzReal (2 * (x : ℝ) + (y : ℝ)) hp) +
          f (nzReal ((x : ℝ) + 2 * (y : ℝ)) hq) =
          (f x * f y * ∑ k ∈ Finset.range (n + 1),
            ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
              realRatPow (f x) k n * realRatPow (f y) (n - k) n) /
            (2 * realRatPow (f x) 2 n +
              5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
              2 * realRatPow (f y) 2 n) ^ n := by
  constructor
  · intro h x y hp hq hden
    have hd := h x y hp hq hden
    rw [diffOpSec5_eq_of_ne n f hp hq hden, sub_eq_zero] at hd
    exact hd
  · intro h x y hp hq hden
    rw [diffOpSec5_eq_of_ne n f hp hq hden, sub_eq_zero]
    exact h x y hp hq hden

private theorem signedOddRootSec5 (c : ℝ) (hc : c ≠ 0) {n : ℕ} (hodd : Odd n) :
    ∃ r : ℝ, r ≠ 0 ∧ r ^ n = c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hodd.pos.ne'
  by_cases h : 0 ≤ c
  · refine ⟨c ^ (1 / (n : ℝ)),
      (Real.rpow_pos_of_pos (lt_of_le_of_ne h hc.symm) _).ne', ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul h]
    simp [hn0]
  · refine ⟨-((-c) ^ (1 / (n : ℝ))),
      neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr (lt_of_not_ge h)) _).ne', ?_⟩
    rw [hodd.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    simp [hn0]

private theorem rationalSec5_eq_add_of_pow {a b : ℝ} (n : ℕ)
    (h1 : 2 * b + a ≠ 0) (h2 : b + 2 * a ≠ 0) :
    (a ^ n * b ^ n * ∑ k ∈ Finset.range (n + 1),
      ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
        a ^ k * b ^ (n - k)) /
      (2 * a ^ 2 + 5 * a * b + 2 * b ^ 2) ^ n =
    (a * b / (2 * b + a)) ^ n + (a * b / (b + 2 * a)) ^ n := by
  have hsum1 : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a ^ k * (2 * b) ^ (n - k)) =
      (a + 2 * b) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum2 : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 * a) ^ k * b ^ (n - k)) =
      (2 * a + b) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) * a ^ k * b ^ (n - k)) =
      (2 * b + a) ^ n + (b + 2 * a) ^ n := by
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) * a ^ k * b ^ (n - k)) =
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * a ^ k * (2 * b) ^ (n - k)) +
          ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 * a) ^ k * b ^ (n - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, mul_pow]
      ring
    rw [hsplit, hsum1, hsum2, add_comm a (2 * b), add_comm (2 * a) b]
  have hden : 2 * a ^ 2 + 5 * a * b + 2 * b ^ 2 = (2 * b + a) * (b + 2 * a) := by ring
  rw [hsum, hden, mul_pow, div_pow, div_pow]
  have h1n : (2 * b + a) ^ n ≠ 0 := pow_ne_zero n h1
  have h2n : (b + 2 * a) ^ n ≠ 0 := pow_ne_zero n h2
  field_simp
  ring

private theorem div_add_two_div_ne {r x y : ℝ} (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : 2 * x + y ≠ 0) : 2 * (r / y) + r / x ≠ 0 := by
  have heq : 2 * (r / y) + r / x = r * (2 * x + y) / (x * y) := by
    field_simp
  rw [heq]
  exact div_ne_zero (mul_ne_zero hr hp) (mul_ne_zero hx hy)

private theorem div_mul_div_add_two {r x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : 2 * x + y ≠ 0) :
    (r / x) * (r / y) / (2 * (r / y) + r / x) = r / (2 * x + y) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hden := div_add_two_div_ne hr hx hy hp
    field_simp

private theorem sec5_eq_of_roots (n : ℕ) (f : ℝˣ → ℝ) (x y : ℝˣ) (a b : ℝ)
    (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hq : (x : ℝ) + 2 * (y : ℝ) ≠ 0)
    (h1 : 2 * b + a ≠ 0) (h2 : b + 2 * a ≠ 0)
    (hfx : f x = a ^ n) (hfy : f y = b ^ n)
    (hpx : ∀ k : ℕ, realRatPow (f x) k n = a ^ k)
    (hpy : ∀ k : ℕ, realRatPow (f y) k n = b ^ k)
    (hfp : f (nzReal (2 * (x : ℝ) + (y : ℝ)) hp) = (a * b / (2 * b + a)) ^ n)
    (hfq : f (nzReal ((x : ℝ) + 2 * (y : ℝ)) hq) = (a * b / (b + 2 * a)) ^ n) :
    diffOpSec5 n f x y = 0 := by
  have hden : 2 * realRatPow (f x) 2 n +
      5 * realRatPow (f x) 1 n * realRatPow (f y) 1 n +
      2 * realRatPow (f y) 2 n ≠ 0 := by
    rw [hpx 2, hpx 1, hpy 1, hpy 2]
    have hfac : 2 * a ^ 2 + 5 * a ^ 1 * b ^ 1 + 2 * b ^ 2 = (2 * b + a) * (b + 2 * a) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  rw [diffOpSec5_eq_of_ne n f hp hq hden, hfx, hfy, hfp, hfq]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
        realRatPow (a ^ n) k n * realRatPow (b ^ n) (n - k) n) =
      ∑ k ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) * a ^ k * b ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hfx, ← hfy, hpx k, hpy (n - k)]
  have hden_eq : 2 * realRatPow (a ^ n) 2 n +
      5 * realRatPow (a ^ n) 1 n * realRatPow (b ^ n) 1 n +
      2 * realRatPow (b ^ n) 2 n = 2 * a ^ 2 + 5 * a * b + 2 * b ^ 2 := by
    rw [← hfx, ← hfy, hpx 2, hpx 1, hpy 1, hpy 2]
    ring
  rw [hsum, hden_eq, rationalSec5_eq_add_of_pow n h1 h2, sub_self]

/-- On any same-sign pair `(x, y)` (`0 < (x : ℝ) * (y : ℝ)`), the reciprocal power function
`f(x) = c / x^n` (`n ≥ 1`, `c > 0`) satisfies `diffOpSec5 n f x y = 0`. -/
theorem conclusion_eqnp_solution {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∀ x y : ℝˣ, 0 < (x : ℝ) * (y : ℝ) →
      diffOpSec5 n (fun z : ℝˣ ↦ c / (z : ℝ) ^ n) x y = 0 := by
  intro x y hxy
  by_cases hp : 2 * (x : ℝ) + (y : ℝ) = 0
  · rw [diffOpSec5_def]
    exact dite_eq_left hp
  by_cases hq : (x : ℝ) + 2 * (y : ℝ) = 0
  · rw [diffOpSec5_def, dite_eq_right hp]
    exact dite_eq_left hq
  set r : ℝ := c ^ (1 / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrn : r ^ n = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    simp [hn0]
  rcases lt_trichotomy (x : ℝ) 0 with hxneg | hxzero | hxpos
  · have hyneg : (y : ℝ) < 0 := neg_of_mul_pos_right hxy hxneg.le
    by_cases hn_even : Even n
    · set a : ℝ := r / (-(x : ℝ))
      set b : ℝ := r / (-(y : ℝ))
      have ha_pos : 0 < a := div_pos hr_pos (neg_pos.mpr hxneg)
      have hb_pos : 0 < b := div_pos hr_pos (neg_pos.mpr hyneg)
      have h1 : 2 * b + a ≠ 0 := by positivity
      have h2 : b + 2 * a ≠ 0 := by positivity
      have hfx : c / (x : ℝ) ^ n = a ^ n := by rw [div_pow, hrn, hn_even.neg_pow]
      have hfy : c / (y : ℝ) ^ n = b ^ n := by rw [div_pow, hrn, hn_even.neg_pow]
      have hfp : c / ((nzReal (2 * (x : ℝ) + (y : ℝ)) hp : ℝˣ) : ℝ) ^ n =
          (a * b / (2 * b + a)) ^ n := by
        simp only [coe_nzReal]
        have hab : a * b / (2 * b + a) = r / (-(2 * (x : ℝ) + (y : ℝ))) := by
          have hneg : -(2 * (x : ℝ) + (y : ℝ)) = 2 * (-(x : ℝ)) + (-(y : ℝ)) := by ring
          rw [hneg]
          exact div_mul_div_add_two (neg_pos.mpr hxneg).ne' (neg_pos.mpr hyneg).ne'
            (by rw [← hneg]; exact neg_ne_zero.mpr hp)
        rw [hab, div_pow, hrn, hn_even.neg_pow]
      have hfq : c / ((nzReal ((x : ℝ) + 2 * (y : ℝ)) hq : ℝˣ) : ℝ) ^ n =
          (a * b / (b + 2 * a)) ^ n := by
        simp only [coe_nzReal]
        have hab : a * b / (b + 2 * a) = r / (-((x : ℝ) + 2 * (y : ℝ))) := by
          have hneg : -((x : ℝ) + 2 * (y : ℝ)) = 2 * (-(y : ℝ)) + (-(x : ℝ)) := by ring
          have hcomm : b + 2 * a = 2 * a + b := add_comm b (2 * a)
          have hmul : a * b = b * a := mul_comm a b
          rw [hneg, hcomm, hmul]
          exact div_mul_div_add_two (neg_pos.mpr hyneg).ne' (neg_pos.mpr hxneg).ne'
            (by rw [← hneg]; exact neg_ne_zero.mpr hq)
        rw [hab, div_pow, hrn, hn_even.neg_pow]
      exact sec5_eq_of_roots n (fun z : ℝˣ ↦ c / (z : ℝ) ^ n) x y a b hp hq h1 h2 hfx hfy
        (fun k ↦ hfx ▸ realRatPow_pow_of_nonneg ha_pos.le k n hn)
        (fun k ↦ hfy ▸ realRatPow_pow_of_nonneg hb_pos.le k n hn) hfp hfq
    · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_even
      have h4 : ¬ 4 ∣ n := fun ⟨k, hk⟩ ↦ hn_even ⟨2 * k, by omega⟩
      set a : ℝ := r / (x : ℝ)
      set b : ℝ := r / (y : ℝ)
      have h1 : 2 * b + a ≠ 0 := div_add_two_div_ne hr_pos.ne' hxneg.ne hyneg.ne hp
      have h2 : b + 2 * a ≠ 0 := by
        rw [add_comm b (2 * a)]
        exact div_add_two_div_ne hr_pos.ne' hyneg.ne hxneg.ne (by rwa [add_comm] at hq)
      have hfx : c / (x : ℝ) ^ n = a ^ n := by rw [div_pow, hrn]
      have hfy : c / (y : ℝ) ^ n = b ^ n := by rw [div_pow, hrn]
      have hfp : c / ((nzReal (2 * (x : ℝ) + (y : ℝ)) hp : ℝˣ) : ℝ) ^ n =
          (a * b / (2 * b + a)) ^ n := by
        simp only [coe_nzReal]
        rw [div_mul_div_add_two hxneg.ne hyneg.ne hp, div_pow, hrn]
      have hfq : c / ((nzReal ((x : ℝ) + 2 * (y : ℝ)) hq : ℝˣ) : ℝ) ^ n =
          (a * b / (b + 2 * a)) ^ n := by
        simp only [coe_nzReal]
        have hcomm : b + 2 * a = 2 * a + b := add_comm b (2 * a)
        have hmul : a * b = b * a := mul_comm a b
        have hq' : 2 * (y : ℝ) + (x : ℝ) ≠ 0 := by rwa [add_comm] at hq
        rw [hcomm, hmul, div_mul_div_add_two hyneg.ne hxneg.ne hq',
          add_comm (2 * (y : ℝ)) (x : ℝ), div_pow, hrn]
      exact sec5_eq_of_roots n (fun z : ℝˣ ↦ c / (z : ℝ) ^ n) x y a b hp hq h1 h2 hfx hfy
        (fun k ↦ hfx ▸ realRatPow_pow_of_not_four_dvd hn h4 (Or.inr hn_odd))
        (fun k ↦ hfy ▸ realRatPow_pow_of_not_four_dvd hn h4 (Or.inr hn_odd)) hfp hfq
  · exact False.elim (x.ne_zero hxzero)
  · have hypos : 0 < (y : ℝ) := pos_of_mul_pos_right hxy hxpos.le
    set a : ℝ := r / (x : ℝ)
    set b : ℝ := r / (y : ℝ)
    have ha_pos : 0 < a := div_pos hr_pos hxpos
    have hb_pos : 0 < b := div_pos hr_pos hypos
    have h1 : 2 * b + a ≠ 0 := by positivity
    have h2 : b + 2 * a ≠ 0 := by positivity
    have hfx : c / (x : ℝ) ^ n = a ^ n := by rw [div_pow, hrn]
    have hfy : c / (y : ℝ) ^ n = b ^ n := by rw [div_pow, hrn]
    have hfp : c / ((nzReal (2 * (x : ℝ) + (y : ℝ)) hp : ℝˣ) : ℝ) ^ n =
        (a * b / (2 * b + a)) ^ n := by
      simp only [coe_nzReal]
      rw [div_mul_div_add_two hxpos.ne' hypos.ne' hp, div_pow, hrn]
    have hfq : c / ((nzReal ((x : ℝ) + 2 * (y : ℝ)) hq : ℝˣ) : ℝ) ^ n =
        (a * b / (b + 2 * a)) ^ n := by
      simp only [coe_nzReal]
      have hcomm : b + 2 * a = 2 * a + b := add_comm b (2 * a)
      have hmul : a * b = b * a := mul_comm a b
      have hq' : 2 * (y : ℝ) + (x : ℝ) ≠ 0 := by rwa [add_comm] at hq
      rw [hcomm, hmul, div_mul_div_add_two hypos.ne' hxpos.ne' hq',
        add_comm (2 * (y : ℝ)) (x : ℝ), div_pow, hrn]
    exact sec5_eq_of_roots n (fun z : ℝˣ ↦ c / (z : ℝ) ^ n) x y a b hp hq h1 h2 hfx hfy
      (fun k ↦ hfx ▸ realRatPow_pow_of_nonneg ha_pos.le k n hn)
      (fun k ↦ hfy ▸ realRatPow_pow_of_nonneg hb_pos.le k n hn) hfp hfq

/-- When `n` is odd (`n ≥ 1`), `f(x) = c / x^n` (`c ≠ 0`) is a global solution of
`IsReciprocalEqSec5 n f` on all of `ℝˣ`. -/
theorem conclusion_eqnp_solution_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {c : ℝ} (hc : c ≠ 0) :
    IsReciprocalEqSec5 n (fun x : ℝˣ ↦ c / (x : ℝ) ^ n) := by
  obtain ⟨r, hr_ne, hrn⟩ := signedOddRootSec5 c hc hodd
  have h4 : ¬ 4 ∣ n := fun ⟨k, hk⟩ ↦ (Nat.not_even_iff_odd.mpr hodd) ⟨2 * k, by omega⟩
  rw [isReciprocalEqSec5_def]
  intro x y hp hq _
  set a : ℝ := r / (x : ℝ)
  set b : ℝ := r / (y : ℝ)
  have h1 : 2 * b + a ≠ 0 := div_add_two_div_ne hr_ne x.ne_zero y.ne_zero hp
  have h2 : b + 2 * a ≠ 0 := by
    rw [add_comm b (2 * a)]
    exact div_add_two_div_ne hr_ne y.ne_zero x.ne_zero (by rwa [add_comm] at hq)
  have hfx : c / (x : ℝ) ^ n = a ^ n := by rw [div_pow, hrn]
  have hfy : c / (y : ℝ) ^ n = b ^ n := by rw [div_pow, hrn]
  have hfp : c / ((nzReal (2 * (x : ℝ) + (y : ℝ)) hp : ℝˣ) : ℝ) ^ n =
      (a * b / (2 * b + a)) ^ n := by
    simp only [coe_nzReal]
    rw [div_mul_div_add_two x.ne_zero y.ne_zero hp, div_pow, hrn]
  have hfq : c / ((nzReal ((x : ℝ) + 2 * (y : ℝ)) hq : ℝˣ) : ℝ) ^ n =
      (a * b / (b + 2 * a)) ^ n := by
    simp only [coe_nzReal]
    have hcomm : b + 2 * a = 2 * a + b := add_comm b (2 * a)
    have hmul : a * b = b * a := mul_comm a b
    have hq' : 2 * (y : ℝ) + (x : ℝ) ≠ 0 := by rwa [add_comm] at hq
    rw [hcomm, hmul, div_mul_div_add_two y.ne_zero x.ne_zero hq',
      add_comm (2 * (y : ℝ)) (x : ℝ), div_pow, hrn]
  exact sec5_eq_of_roots n (fun z : ℝˣ ↦ c / (z : ℝ) ^ n) x y a b hp hq h1 h2 hfx hfy
    (fun k ↦ hfx ▸ realRatPow_pow_of_not_four_dvd hn h4 (Or.inr hodd))
    (fun k ↦ hfy ▸ realRatPow_pow_of_not_four_dvd hn h4 (Or.inr hodd)) hfp hfq

/-- When `n` is even (`n ≥ 2`) and `c > 0`, `f(x) = c / x^n` fails `IsReciprocalEqSec5 n f`
on opposite-sign inputs (`x = -1`, `y = 3`): `f(-1) = c = (-c^(1/n))^n` has positive `k/n`-th
roots matching `+1`, so the right-hand side evaluates to `c / 5^n + c / 7^n` whereas the
left-hand side is `f(1) + f(5) = c + c / 5^n`. -/
theorem counterexample_sec5_eqnp_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {c : ℝ} (hc : 0 < c) :
    ¬ IsReciprocalEqSec5 n (fun x : ℝˣ ↦ c / (x : ℝ) ^ n) := by
  intro hrec
  have hn1 : 1 ≤ n := by omega
  set x : ℝˣ := -1
  set y : ℝˣ := nzReal 3 (by norm_num)
  have hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0 := by
    simp only [x, y, Units.val_neg, Units.val_one, coe_nzReal]
    norm_num
  have hq : (x : ℝ) + 2 * (y : ℝ) ≠ 0 := by
    simp only [x, y, Units.val_neg, Units.val_one, coe_nzReal]
    norm_num
  set r : ℝ := c ^ (1 / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc _
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrn : r ^ n = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    simp [hn0]
  set b : ℝ := r / 3
  have hb_pos : 0 < b := div_pos hr_pos (by norm_num)
  have hfx : c / (x : ℝ) ^ n = r ^ n := by
    simp only [x, Units.val_neg, Units.val_one, heven.neg_pow, one_pow, div_one, hrn]
  have hfy : c / (y : ℝ) ^ n = b ^ n := by
    simp only [y, coe_nzReal, b, div_pow, hrn]
  have hpx : ∀ k : ℕ, realRatPow (c / (x : ℝ) ^ n) k n = r ^ k := fun k ↦
    hfx ▸ realRatPow_pow_of_nonneg hr_pos.le k n hn1
  have hpy : ∀ k : ℕ, realRatPow (c / (y : ℝ) ^ n) k n = b ^ k := fun k ↦
    hfy ▸ realRatPow_pow_of_nonneg hb_pos.le k n hn1
  have hden : 2 * realRatPow (c / (x : ℝ) ^ n) 2 n +
      5 * realRatPow (c / (x : ℝ) ^ n) 1 n * realRatPow (c / (y : ℝ) ^ n) 1 n +
      2 * realRatPow (c / (y : ℝ) ^ n) 2 n ≠ 0 := by
    rw [hpx 2, hpx 1, hpy 1, hpy 2]
    positivity
  have hdiff := hrec x y hp hq hden
  have h1 : 2 * b + r ≠ 0 := by positivity
  have h2 : b + 2 * r ≠ 0 := by positivity
  rw [diffOpSec5_eq_of_ne n (fun z : ℝˣ ↦ c / (z : ℝ) ^ n) hp hq hden, hfx, hfy] at hdiff
  have hsum : (∑ k ∈ Finset.range (n + 1),
      ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) *
        realRatPow (r ^ n) k n * realRatPow (b ^ n) (n - k) n) =
      ∑ k ∈ Finset.range (n + 1),
        ((2 : ℝ) ^ (n - k) + (2 : ℝ) ^ k) * (Nat.choose n k : ℝ) * r ^ k * b ^ (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hfx, ← hfy, hpx k, hpy (n - k)]
  have hden_eq : 2 * realRatPow (r ^ n) 2 n +
      5 * realRatPow (r ^ n) 1 n * realRatPow (b ^ n) 1 n +
      2 * realRatPow (b ^ n) 2 n = 2 * r ^ 2 + 5 * r * b + 2 * b ^ 2 := by
    rw [← hfx, ← hfy, hpx 2, hpx 1, hpy 1, hpy 2]
    ring
  rw [hsum, hden_eq, rationalSec5_eq_add_of_pow n h1 h2] at hdiff
  have hab1 : (r * b / (2 * b + r)) ^ n = c / (5 : ℝ) ^ n := by
    have hrat : r * b / (2 * b + r) = r / 5 := by
      simp only [b]
      field_simp
      ring
    rw [hrat, div_pow, hrn]
  have hab2 : (r * b / (b + 2 * r)) ^ n = c / (7 : ℝ) ^ n := by
    have hrat : r * b / (b + 2 * r) = r / 7 := by
      simp only [b]
      field_simp
      ring
    rw [hrat, div_pow, hrn]
  have hfp : c / ((nzReal (2 * (x : ℝ) + (y : ℝ)) hp : ℝˣ) : ℝ) ^ n = c := by
    simp only [coe_nzReal, x, y, Units.val_neg, Units.val_one]
    have hval : (2 : ℝ) * -1 + 3 = 1 := by norm_num
    rw [hval, one_pow, div_one]
  have hfq : c / ((nzReal ((x : ℝ) + 2 * (y : ℝ)) hq : ℝˣ) : ℝ) ^ n = c / (5 : ℝ) ^ n := by
    simp only [coe_nzReal, x, y, Units.val_neg, Units.val_one]
    have hval : (-1 : ℝ) + 2 * 3 = 5 := by norm_num
    rw [hval]
  rw [hab1, hab2, hfp, hfq] at hdiff
  have h7gt : (1 : ℝ) < (7 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have h7lt : c / (7 : ℝ) ^ n < c :=
    (div_lt_iff₀ (by positivity)).mpr (lt_mul_of_one_lt_right hc h7gt)
  linarith

/-! ### Section 5 Item 1: Specializations of `(\ref{eq0})` and the `(\ref{reci6})` Typo -/

private theorem realRatPow_eq_sqrt_of_pos {u : ℝ} (hu : 0 < u) (p q : ℕ)
    (hpq : (p : ℝ) / (q : ℝ) = 1 / 2) :
    realRatPow u p q = Real.sqrt u := by
  rw [realRatPow_of_pos hu, hpq, Real.sqrt_eq_rpow]

private theorem realRatPow_eq_of_pos_of_div_eq {u : ℝ} (hu : 0 < u) (p₁ q₁ p₂ q₂ : ℕ)
    (hdiv : (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ)) :
    realRatPow u p₁ q₁ = realRatPow u p₂ q₂ := by
  rw [realRatPow_of_pos hu, realRatPow_of_pos hu, hdiv]

/-- Specialization of `diffOpReal 2` (`\ref{eq0}` at `l = 2`) to the quadratic reciprocal
functional equation `(\ref{reci2})` (`main.tex` lines 83, 629). -/
theorem eq0_l2_eq_reci2 (f : ℝˣ → ℝ) {x y : ℝˣ}
    (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hm : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal 2 f x y =
      f (nzReal (2 * x + y) hp) + f (nzReal (2 * x - y) hm) -
        (2 * f x * f y * (4 * f y + f x)) / (4 * f y - f x) ^ 2 := by
  rw [diffOpReal_eq_of_ne 2 f hp hm]
  have heven : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [heven, Finset.sum_pair (by decide)]
  have h20 : 2 - 0 = 2 := rfl
  have h22 : 2 - 2 = 0 := rfl
  rw [h20, h22]
  simp only [realRatPow_zero_left _ (by decide : 0 < 2), realRatPow_two_two,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  ring

/-- Specialization of `diffOpReal 4` (`\ref{eq0}` at `l = 4`) to the quartic reciprocal
functional equation `(\ref{reci5})` (`main.tex` lines 102, 629) for `0 < f x` and `0 < f y`. -/
theorem eq0_l4_eq_reci5 (f : ℝˣ → ℝ) {x y : ℝˣ} (hfx : 0 < f x) (hfy : 0 < f y)
    (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hm : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal 4 f x y =
      f (nzReal (2 * x + y) hp) + f (nzReal (2 * x - y) hm) -
        (2 * f x * f y * (f x + 16 * f y + 24 * Real.sqrt (f x * f y))) /
          (4 * Real.sqrt (f y) - Real.sqrt (f x)) ^ 4 := by
  rw [diffOpReal_eq_of_ne 4 f hp hm]
  have heven : (Finset.range 5).filter Even = {0, 2, 4} := by decide
  rw [heven, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h40 : 4 - 0 = 4 := rfl
  have h42 : 4 - 2 = 2 := rfl
  have h44 : 4 - 4 = 0 := rfl
  have hc40 : Nat.choose 4 0 = 1 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc44 : Nat.choose 4 4 = 1 := by decide
  rw [h40, h42, h44, hc40, hc42, hc44,
    realRatPow_zero_left (f x) (by decide : 0 < 4),
    realRatPow_zero_left (f y) (by decide : 0 < 4),
    realRatPow_self (u := f x) (by decide : 0 < 4),
    realRatPow_self (u := f y) (by decide : 0 < 4),
    realRatPow_eq_sqrt_of_pos hfx 2 4 (by norm_num),
    realRatPow_eq_sqrt_of_pos hfy 2 4 (by norm_num),
    Real.sqrt_mul hfx.le (f y)]
  push_cast
  ring

/-- Specialization of `diffOpReal 7` (`\ref{eq0}` at `l = 7`) to the corrected septic
reciprocal functional equation (`main.tex` lines 107, 629), where the first bracketed term is
`128 * f y` rather than `128 * f x`. -/
theorem eq0_l7_eq_reci6_corrected (f : ℝˣ → ℝ) {x y : ℝˣ}
    (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hm : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal 7 f x y =
      f (nzReal (2 * x + y) hp) + f (nzReal (2 * x - y) hm) -
        (2 * f x * f y *
          (128 * f y +
            672 * realRatPow (f x) 2 7 * realRatPow (f y) 5 7 +
            280 * realRatPow (f x) 4 7 * realRatPow (f y) 3 7 +
            14 * realRatPow (f x) 6 7 * realRatPow (f y) 1 7)) /
          (4 * realRatPow (f y) 2 7 - realRatPow (f x) 2 7) ^ 7 := by
  rw [diffOpReal_eq_of_ne 7 f hp hm]
  have heven : (Finset.range 8).filter Even = {0, 2, 4, 6} := by decide
  rw [heven, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  have h70 : 7 - 0 = 7 := rfl
  have h72 : 7 - 2 = 5 := rfl
  have h74 : 7 - 4 = 3 := rfl
  have h76 : 7 - 6 = 1 := rfl
  have hc70 : Nat.choose 7 0 = 1 := by decide
  have hc72 : Nat.choose 7 2 = 21 := by decide
  have hc74 : Nat.choose 7 4 = 35 := by decide
  have hc76 : Nat.choose 7 6 = 7 := by decide
  rw [h70, h72, h74, h76, hc70, hc72, hc74, hc76,
    realRatPow_zero_left _ (by decide : 0 < 7), realRatPow_self (by decide : 0 < 7)]
  push_cast
  ring

/-- Specialization of `diffOpReal 8` (`\ref{eq0}` at `l = 8`) to the octic reciprocal
functional equation `(\ref{reci7})` (`main.tex` lines 110–115, 629) for `0 < f x` and
`0 < f y`. -/
theorem eq0_l8_eq_reci7 (f : ℝˣ → ℝ) {x y : ℝˣ} (hfx : 0 < f x) (hfy : 0 < f y)
    (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hm : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal 8 f x y =
      f (nzReal (2 * x + y) hp) + f (nzReal (2 * x - y) hm) -
        (2 * f x * f y *
          (f x +
            1792 * realRatPow (f x) 1 4 * realRatPow (f y) 3 4 +
            1120 * Real.sqrt (f x) * Real.sqrt (f y) +
            112 * realRatPow (f x) 3 4 * realRatPow (f y) 1 4 +
            256 * f y)) /
          (4 * realRatPow (f y) 1 4 - realRatPow (f x) 1 4) ^ 8 := by
  rw [diffOpReal_eq_of_ne 8 f hp hm]
  have heven : (Finset.range 9).filter Even = {0, 2, 4, 6, 8} := by decide
  rw [heven, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h80 : 8 - 0 = 8 := rfl
  have h82 : 8 - 2 = 6 := rfl
  have h84 : 8 - 4 = 4 := rfl
  have h86 : 8 - 6 = 2 := rfl
  have h88 : 8 - 8 = 0 := rfl
  have hc80 : Nat.choose 8 0 = 1 := by decide
  have hc82 : Nat.choose 8 2 = 28 := by decide
  have hc84 : Nat.choose 8 4 = 70 := by decide
  have hc86 : Nat.choose 8 6 = 28 := by decide
  have hc88 : Nat.choose 8 8 = 1 := by decide
  rw [h80, h82, h84, h86, h88, hc80, hc82, hc84, hc86, hc88,
    realRatPow_zero_left (f x) (by decide : 0 < 8),
    realRatPow_zero_left (f y) (by decide : 0 < 8),
    realRatPow_self (u := f x) (by decide : 0 < 8),
    realRatPow_self (u := f y) (by decide : 0 < 8),
    realRatPow_eq_of_pos_of_div_eq hfx 2 8 1 4 (by norm_num),
    realRatPow_eq_of_pos_of_div_eq hfy 2 8 1 4 (by norm_num),
    realRatPow_eq_sqrt_of_pos hfx 4 8 (by norm_num),
    realRatPow_eq_sqrt_of_pos hfy 4 8 (by norm_num),
    realRatPow_eq_of_pos_of_div_eq hfx 6 8 3 4 (by norm_num),
    realRatPow_eq_of_pos_of_div_eq hfy 6 8 3 4 (by norm_num)]
  push_cast
  ring

/-- Counterexample refuting the misprinted `128 S(x)` term in Section 1 Eq. `(\ref{reci6})`
(`main.tex:107`): the septic reciprocal function `S(x) = 1 / x^7` satisfies
`IsReciprocalEqReal 7 S`, yet there exist non-singular inputs `(x, y)` (witnessed by `(2, 1)`,
where `2x + y = 5 ≠ 0`, `2x - y = 3 ≠ 0`, and `4 S(y)^(2/7) - S(x)^(2/7) = 15/4 ≠ 0`) at which
`S(2x + y) + S(2x - y)` disagrees with the printed right-hand side containing `128 * S x` instead
of `128 * S y`. -/
theorem counterexample_sec1_reci6_typo :
    let S : ℝˣ → ℝ := fun z ↦ 1 / (z : ℝ) ^ 7
    IsReciprocalEqReal 7 S ∧
      ∃ (x y : ℝˣ) (hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hm : 2 * (x : ℝ) - (y : ℝ) ≠ 0),
        4 * realRatPow (S y) 2 7 - realRatPow (S x) 2 7 ≠ 0 ∧
        S (nzReal (2 * x + y) hp) + S (nzReal (2 * x - y) hm) ≠
          (2 * S x * S y *
            (128 * S x +
              672 * realRatPow (S x) 2 7 * realRatPow (S y) 5 7 +
              280 * realRatPow (S x) 4 7 * realRatPow (S y) 3 7 +
              14 * realRatPow (S x) 6 7 * realRatPow (S y) 1 7)) /
            (4 * realRatPow (S y) 2 7 - realRatPow (S x) 2 7) ^ 7 := by
  intro S
  have hrec : IsReciprocalEqReal 7 S :=
    isReciprocalEqReal_const_div_pow (by decide : 0 < 7) zero_lt_one
  refine ⟨hrec, ?_⟩
  set x : ℝˣ := nzReal 2 (by norm_num)
  set y : ℝˣ := 1
  have hp : 2 * (x : ℝ) + (y : ℝ) ≠ 0 := by
    simp only [x, y, coe_nzReal, Units.val_one]
    norm_num
  have hm : 2 * (x : ℝ) - (y : ℝ) ≠ 0 := by
    simp only [x, y, coe_nzReal, Units.val_one]
    norm_num
  have hSx : S x = (1 / 2 : ℝ) ^ 7 := by
    simp only [S, x, coe_nzReal]
    ring
  have hSy : S y = (1 : ℝ) ^ 7 := by
    simp only [S, y, Units.val_one]
    norm_num
  have hrpx : realRatPow (S x) 2 7 = 1 / 4 := by
    rw [hSx, realRatPow_pow_of_nonneg (by norm_num) 2 7 (by decide)]
    norm_num
  have hrpy : realRatPow (S y) 2 7 = 1 := by
    rw [hSy, realRatPow_pow_of_nonneg (by norm_num) 2 7 (by decide)]
    norm_num
  have hden : 4 * realRatPow (S y) 2 7 - realRatPow (S x) 2 7 ≠ 0 := by
    rw [hrpx, hrpy]
    norm_num
  refine ⟨x, y, hp, hm, hden, ?_⟩
  have hzero := hrec x y hp hm hden
  rw [eq0_l7_eq_reci6_corrected S hp hm, sub_eq_zero] at hzero
  intro hprinted
  have heq :
      (2 * S x * S y *
        (128 * S y +
          672 * realRatPow (S x) 2 7 * realRatPow (S y) 5 7 +
          280 * realRatPow (S x) 4 7 * realRatPow (S y) 3 7 +
          14 * realRatPow (S x) 6 7 * realRatPow (S y) 1 7)) /
        (4 * realRatPow (S y) 2 7 - realRatPow (S x) 2 7) ^ 7 =
      (2 * S x * S y *
        (128 * S x +
          672 * realRatPow (S x) 2 7 * realRatPow (S y) 5 7 +
          280 * realRatPow (S x) 4 7 * realRatPow (S y) 3 7 +
          14 * realRatPow (S x) 6 7 * realRatPow (S y) 1 7)) /
        (4 * realRatPow (S y) 2 7 - realRatPow (S x) 2 7) ^ 7 :=
    hzero.symm.trans hprinted
  have hden7 : (4 * realRatPow (S y) 2 7 - realRatPow (S x) 2 7) ^ 7 ≠ 0 :=
    pow_ne_zero 7 hden
  have hnum_eq :=
    mul_right_cancel₀ (inv_ne_zero hden7) (by simpa only [div_eq_mul_inv] using heq)
  have hSx_ne : S x ≠ 0 := by rw [hSx]; norm_num
  have hSy_ne : S y ≠ 0 := by rw [hSy]; norm_num
  have hcoef : 2 * S x * S y ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hSx_ne) hSy_ne
  have hbrack := mul_left_cancel₀ hcoef hnum_eq
  have hSxy : S y = S x := by linarith
  rw [hSx, hSy] at hSxy
  norm_num at hSxy

end Papers.arxiv_2206_03561
