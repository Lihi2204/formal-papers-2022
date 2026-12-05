module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2206_02201.Defs
public import Papers.arxiv_2206_02201.RisingIdentities

/-!
# Rising-Factorial Specializations and Vanishing Identities (Remarks 6–7)

This module formalizes Remarks 6 and 7 from Section 2 of Paweł J. Szabłowski, *Polynomial
identities that involve binomial coefficients, double and rising factorials and their
probabilistic interpretations and proofs* (`arXiv:2206.02201`), under standard Lean axioms.

## Main declarations

- **Remark 6 (specializations of `\label{Ex1}` at `β = 1` and `β = 1/2`)**:
  `remark6_i_nat`, `remark6_i`, `remark6_ii_nat`, `remark6_ii`.
- **Remark 7 (specializations of `\label{Ex1}` and `\label{Ex2}`, coefficient extraction, and
  sharp `1 ≤ n` vanishing at `ρ = 1`)**:
  `remark7_i`, `remark7_i_nat`, `remark7_ii`, `remark7_iii`, `remark7_iv`,
  `remark7_iv_zero_ne_zero`, `remark7_v`, `remark7_vi`, `remark7_vii`,
  `remark7_vii_zero_ne_zero`.

## Source correspondence

- `main.tex`:
  - Remark 6 (lines 241–254): `remark6_i_nat`, `remark6_i`, `remark6_ii_nat`, `remark6_ii`.
  - Remark 7 (lines 256–323): `remark7_i`, `remark7_i_nat`, `remark7_ii`,
    `remark7_iii`, `remark7_iv`, `remark7_iv_zero_ne_zero`, `remark7_v`, `remark7_vi`,
    `remark7_vii`, `remark7_vii_zero_ne_zero`.

## Formalization notes

- Section 2, Remark 7(i) (lines 257–262): the prose cites `(\ref{Ex2})` where the displayed
  identity specializes `(\ref{Ex1})` at `β = 1 / 2` and `m = n + k`. Writing `(n + k)! / k!` as
  `n! * Ring.choose (n + k) n` and `(2r - 1)!!` as `oddDoubleFactorial r` extends the identity
  smoothly to all integers `k : ℤ` (`remark7_i`), specializing on `ℕ` to `remark7_i_nat`.
- Section 2, Remark 7(iv) and 7(vii) (lines 286–291, 316–322): the vanishing identities at
  `ρ = 1` are stated for `n ≥ 0`, whereas at `n = 0` (`(1 - ρ)^0 = 1`) both sums evaluate to
  `1 ≠ 0` (`remark7_iv_zero_ne_zero`, `remark7_vii_zero_ne_zero`); vanishing holds sharply for
  `1 ≤ n` (`remark7_iv`, `remark7_vii`).
- Section 2, Remark 7(v) (lines 293–304): the inner sum is printed up to `m` relying on
  `1 / (n - m - k)! = 0` for `k > n - m`; in `ℕ`, summing over `Finset.range (min m (n - m) + 1)`
  avoids truncated subtraction (`remark7_v`).
-/

@[expose] public section

namespace Papers.arxiv_2206_02201

open Polynomial

open scoped Nat

/-! ### 1. Remark 6: Specializations of `\label{Ex1}` at `β = 1` and `β = 1/2` -/

/-- **Remark 6(i) for `k : ℕ`:** specialization of `\label{Ex1}` at `β = 1` over `ℚ`:
`∑ j ∈ range (n + 1), (-1)^j * n.choose j * (j + k).choose j = (-1)^n * k.choose n`. -/
theorem remark6_i_nat (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((j + k).choose j : ℚ) =
      (-1 : ℚ) ^ n * (k.choose n : ℚ) := by
  have hβ : (ascPochhammer ℂ n).eval (1 : ℂ) ≠ 0 := by
    rw [ascPochhammer_eval_one_eq_factorial]
    exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h := sum_neg_one_pow_choose_mul_ascPochhammer_div n k hβ
  simp only [ascPochhammer_eval_one_eq_factorial] at h
  have hq :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (n.choose j : ℚ) * (((j + k).factorial : ℚ) / (j.factorial : ℚ))) =
        (-1 : ℚ) ^ n * (n.factorial : ℚ) * (k.choose n : ℚ) *
          ((k.factorial : ℚ) / (n.factorial : ℚ)) :=
    Rat.cast_injective (α := ℂ) (by push_cast; exact h)
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hlhs :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (n.choose j : ℚ) * (((j + k).factorial : ℚ) / (j.factorial : ℚ))) =
        (k.factorial : ℚ) *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((j + k).choose j : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hch : ((j + k).choose j : ℚ) * (j.factorial : ℚ) * (k.factorial : ℚ) =
        ((j + k).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ j + k)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    field_simp [hjf]
    linear_combination -(n.choose j : ℚ) * hch
  rw [hlhs] at hq
  apply mul_left_cancel₀ hkf
  rw [hq]
  field_simp [hnf]

/-- **Remark 6(i) for `k : ℤ`:** polynomial continuation of `remark6_i_nat` to all integers `k : ℤ`
over `ℚ`:
`∑ j ∈ range (n + 1), (-1)^j * n.choose j * Ring.choose (j + k) j = (-1)^n * Ring.choose k n`. -/
theorem remark6_i (n : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j * (n.choose j : ℚ) * Ring.choose ((j : ℚ) + (k : ℚ)) j =
      (-1 : ℚ) ^ n * Ring.choose (k : ℚ) n := by
  let P : ℚ[X] := ∑ j ∈ Finset.range (n + 1),
    C ((-1 : ℚ) ^ j * (n.choose j : ℚ)) * (Ring.choose (C (j : ℚ) + X) j)
  let Q : ℚ[X] := C ((-1 : ℚ) ^ n) * Ring.choose X n
  have heval_choose (p : ℚ[X]) (x : ℚ) (m : ℕ) :
      (Ring.choose p m).eval x = Ring.choose (p.eval x) m :=
    Ring.map_choose (Polynomial.evalRingHom x) p m
  have heval_P : ∀ x : ℚ, P.eval x = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ j * (n.choose j : ℚ) * Ring.choose ((j : ℚ) + x) j := fun x ↦ by
    simp [P, eval_finsetSum, heval_choose, eval_X]
  have heval_Q : ∀ x : ℚ, Q.eval x = (-1 : ℚ) ^ n * Ring.choose x n := fun x ↦ by
    simp [Q, heval_choose, eval_X]
  have hinf : ((Nat.cast : ℕ → ℚ) '' Set.univ).Infinite :=
    Set.infinite_univ.image fun a _ b _ hab ↦ Nat.cast_injective hab
  have hsub : (Nat.cast : ℕ → ℚ) '' Set.univ ⊆ { x : ℚ | P.eval x = Q.eval x } := by
    rintro _ ⟨m, _, rfl⟩
    change P.eval (m : ℚ) = Q.eval (m : ℚ)
    rw [heval_P, heval_Q]
    have h := remark6_i_nat n m
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Nat.cast_add, Ring.choose_natCast]
    · rw [Ring.choose_natCast]
  have hpoly := Polynomial.eq_of_infinite_eval_eq P Q (hinf.mono hsub)
  simpa [heval_P, heval_Q] using congrArg (fun p : ℚ[X] ↦ p.eval (k : ℚ)) hpoly

/-- **Remark 6(ii) for `k : ℤ`:** specialization of `\label{Ex1}` at `β = 1 / 2` over `ℚ` using
`oddDoubleFactorial` and `Ring.choose`:
`∑ j ∈ range (n + 1), (-1)^j * (oddDoubleFactorial n * oddDoubleFactorial (j + k) / (j! * (n - j)! *
oddDoubleFactorial j)) = (-1)^n * 2^n * Ring.choose k n * oddDoubleFactorial k`. -/
theorem remark6_ii (n : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j *
          ((oddDoubleFactorial (n : ℤ) * oddDoubleFactorial ((j : ℤ) + k)) /
            ((j.factorial : ℚ) * ((n - j).factorial : ℚ) * oddDoubleFactorial (j : ℤ))) =
      (-1 : ℚ) ^ n * (2 : ℚ) ^ n * Ring.choose (k : ℚ) n * oddDoubleFactorial k := by
  have hβ : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 := by
    simpa [zPochhammer_natCast] using zPochhammer_one_half_ne_zero (K := ℂ) (n : ℤ)
  have hm : ∀ j ≤ n, ZNonpole ((1 / 2 : ℂ) + j) k :=
    fun j _ ↦ zNonpole_one_half_add_natCast j k
  have h := sum_neg_one_pow_choose_mul_zPochhammer_div n k hβ hm
  simp_rw [zPochhammer_one_half (K := ℂ)] at h
  have hch_cast : ((Ring.choose (k : ℚ) n : ℚ) : ℂ) = Ring.choose (k : ℂ) n := by
    simpa using Ring.map_choose (Rat.castHom ℂ) (k : ℚ) n
  have hq :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (n.choose j : ℚ) *
            ((oddDoubleFactorial ((j : ℤ) + k) / (2 : ℚ) ^ ((j : ℤ) + k)) /
              (oddDoubleFactorial (j : ℤ) / (2 : ℚ) ^ (j : ℤ)))) =
        (-1 : ℚ) ^ n * (n.factorial : ℚ) * Ring.choose (k : ℚ) n *
          ((oddDoubleFactorial k / (2 : ℚ) ^ k) /
            (oddDoubleFactorial (n : ℤ) / (2 : ℚ) ^ (n : ℤ))) :=
    Rat.cast_injective (α := ℂ) (by push_cast; rw [hch_cast]; exact h)
  have hscale := congrArg (fun x : ℚ ↦ x * ((2 : ℚ) ^ k * oddDoubleFactorial (n : ℤ) /
    (n.factorial : ℚ))) hq
  have h2k_ne : (2 : ℚ) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  have h2n_ne : (2 : ℚ) ^ (n : ℤ) ≠ 0 := zpow_ne_zero (n : ℤ) two_ne_zero
  have hodf_n : oddDoubleFactorial (n : ℤ) ≠ 0 := oddDoubleFactorial_ne_zero (n : ℤ)
  have hnf_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Finset.sum_mul] at hscale
  have hlhs :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (n.choose j : ℚ) *
            ((oddDoubleFactorial ((j : ℤ) + k) / (2 : ℚ) ^ ((j : ℤ) + k)) /
              (oddDoubleFactorial (j : ℤ) / (2 : ℚ) ^ (j : ℤ))) *
            ((2 : ℚ) ^ k * oddDoubleFactorial (n : ℤ) / (n.factorial : ℚ))) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j *
            ((oddDoubleFactorial (n : ℤ) * oddDoubleFactorial ((j : ℤ) + k)) /
              ((j.factorial : ℚ) * ((n - j).factorial : ℚ) * oddDoubleFactorial (j : ℤ))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h2j_ne : (2 : ℚ) ^ (j : ℤ) ≠ 0 := zpow_ne_zero (j : ℤ) two_ne_zero
    have hodf_j : oddDoubleFactorial (j : ℤ) ≠ 0 := oddDoubleFactorial_ne_zero (j : ℤ)
    have hjf_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hnjf_ne : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
    have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    rw [zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
    field_simp [h2j_ne, h2k_ne, hodf_j, hnf_ne, hjf_ne, hnjf_ne]
    linear_combination oddDoubleFactorial ((j : ℤ) + k) * hch
  rw [hlhs] at hscale
  rw [hscale, zpow_natCast]
  field_simp [h2k_ne, h2n_ne, hodf_n, hnf_ne]

/-- **Remark 6(ii) for `k : ℕ`:** specialization of `\label{Ex1}` at `β = 1 / 2` over `ℚ`:
`∑ j ∈ range (n + 1), (-1)^j * ((2n - 1)!! * (2j + 2k - 1)!! / (j! * (n - j)! * (2j - 1)!!))`
equals `(-1)^n * 2^n * k.choose n * (2k - 1)!!`. -/
theorem remark6_ii_nat (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ j *
          ((((2 * (n : ℤ) - 1).doubleFactorial : ℚ) *
              ((2 * (j : ℤ) + 2 * (k : ℤ) - 1).doubleFactorial : ℚ)) /
            ((j.factorial : ℚ) * ((n - j).factorial : ℚ) *
              ((2 * (j : ℤ) - 1).doubleFactorial : ℚ))) =
      (-1 : ℚ) ^ n * (2 : ℚ) ^ n * (k.choose n : ℚ) *
        ((2 * (k : ℤ) - 1).doubleFactorial : ℚ) := by
  have h := remark6_ii n (k : ℤ)
  simp only [← Int.natCast_add, Int.cast_natCast, oddDoubleFactorial_natCast,
    Ring.choose_natCast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : 2 * ((j + k : ℕ) : ℤ) - 1 = 2 * (j : ℤ) + 2 * (k : ℤ) - 1 := by push_cast; ring
  rw [heq]

/-! ### 2. Remark 7: Specializations of `\label{Ex1}` and `\label{Ex2}` and `1 ≤ n` vanishing -/

/-- **Remark 7(i) for `k : ℤ`:** specialization of `\label{Ex1}` at `β = 1 / 2` and `m = n + k`
over `ℚ` using `oddDoubleFactorial` and `Ring.choose`:
`∑ j ∈ range (n + 1), (-1)^(n - j) * n.choose j * (oddDoubleFactorial (n + k + j) /
oddDoubleFactorial j) = 2^n * ((n! * Ring.choose (n + k) n * oddDoubleFactorial (n + k)) /
oddDoubleFactorial n)`. For `0 ≤ k`, `n! * Ring.choose (n + k) n` equals `(n + k)! / k!`,
extending smoothly to all integers `k : ℤ`. -/
theorem remark7_i (n : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) *
          (oddDoubleFactorial ((n : ℤ) + k + (j : ℤ)) / oddDoubleFactorial (j : ℤ)) =
      (2 : ℚ) ^ n *
        (((n.factorial : ℚ) * Ring.choose ((n : ℚ) + (k : ℚ)) n *
            oddDoubleFactorial ((n : ℤ) + k)) /
          oddDoubleFactorial (n : ℤ)) := by
  have hβ : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 := by
    simpa [zPochhammer_natCast] using zPochhammer_one_half_ne_zero (K := ℂ) (n : ℤ)
  have hm : ∀ j ≤ n, ZNonpole ((1 / 2 : ℂ) + j) ((n : ℤ) + k) :=
    fun j _ ↦ zNonpole_one_half_add_natCast j ((n : ℤ) + k)
  have h := sum_neg_one_pow_choose_mul_zPochhammer_div n ((n : ℤ) + k) hβ hm
  simp_rw [zPochhammer_one_half (K := ℂ)] at h
  have hch_cast :
      ((Ring.choose ((n : ℚ) + (k : ℚ)) n : ℚ) : ℂ) =
        Ring.choose ((((n : ℤ) + k : ℤ) : ℂ)) n := by
    simpa [Int.cast_add, Int.cast_natCast] using
      Ring.map_choose (Rat.castHom ℂ) ((n : ℚ) + (k : ℚ)) n
  have hq :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ j * (n.choose j : ℚ) *
            ((oddDoubleFactorial ((j : ℤ) + ((n : ℤ) + k)) /
                (2 : ℚ) ^ ((j : ℤ) + ((n : ℤ) + k))) /
              (oddDoubleFactorial (j : ℤ) / (2 : ℚ) ^ (j : ℤ)))) =
        (-1 : ℚ) ^ n * (n.factorial : ℚ) * Ring.choose ((n : ℚ) + (k : ℚ)) n *
          ((oddDoubleFactorial ((n : ℤ) + k) / (2 : ℚ) ^ ((n : ℤ) + k)) /
            (oddDoubleFactorial (n : ℤ) / (2 : ℚ) ^ (n : ℤ))) :=
    Rat.cast_injective (α := ℂ) (by push_cast; rw [hch_cast]; exact h)
  have hscale :=
    congrArg (fun x : ℚ ↦ (-1 : ℚ) ^ n * (2 : ℚ) ^ ((n : ℤ) + k) * x) hq
  have h2nk : (2 : ℚ) ^ ((n : ℤ) + k) ≠ 0 := zpow_ne_zero ((n : ℤ) + k) two_ne_zero
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hodf_n : oddDoubleFactorial (n : ℤ) ≠ 0 := oddDoubleFactorial_ne_zero (n : ℤ)
  rw [Finset.mul_sum] at hscale
  have hlhs :
      (∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ n * (2 : ℚ) ^ ((n : ℤ) + k) *
            ((-1 : ℚ) ^ j * (n.choose j : ℚ) *
              ((oddDoubleFactorial ((j : ℤ) + ((n : ℤ) + k)) /
                  (2 : ℚ) ^ ((j : ℤ) + ((n : ℤ) + k))) /
                (oddDoubleFactorial (j : ℤ) / (2 : ℚ) ^ (j : ℤ))))) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) *
            (oddDoubleFactorial ((n : ℤ) + k + (j : ℤ)) / oddDoubleFactorial (j : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h2j : (2 : ℚ) ^ (j : ℤ) ≠ 0 := zpow_ne_zero (j : ℤ) two_ne_zero
    have hodf_j : oddDoubleFactorial (j : ℤ) ≠ 0 := oddDoubleFactorial_ne_zero (j : ℤ)
    have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ j = (-1 : ℚ) ^ (n - j) := by
      have hn : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      rw [hn, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hpow2 :
        (2 : ℚ) ^ ((n : ℤ) + k + (j : ℤ)) = (2 : ℚ) ^ ((n : ℤ) + k) * (2 : ℚ) ^ (j : ℤ) :=
      zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0) ((n : ℤ) + k) (j : ℤ)
    rw [show (j : ℤ) + ((n : ℤ) + k) = (n : ℤ) + k + (j : ℤ) by ring, hpow2]
    field_simp [h2nk, h2j, hodf_j]
    linear_combination (n.choose j : ℚ) * oddDoubleFactorial ((n : ℤ) + k + (j : ℤ)) * hsign
  have hneg1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hlhs] at hscale
  rw [hscale, zpow_natCast]
  field_simp [h2nk, h2n, hodf_n]
  linear_combination Ring.choose ((n : ℚ) + (k : ℚ)) n * oddDoubleFactorial ((n : ℤ) + k) * hneg1

/-- **Remark 7(i) for `k : ℕ`:** specialization of `\label{Ex1}` at `β = 1 / 2` and `m = n + k`
over `ℚ`:
`∑ j ∈ range (n + 1), (-1)^(n - j) * n.choose j * ((2 * (n + k + j) - 1)!! / (2 * j - 1)!!)`
equals `2^n * ((n + k)! * (2 * (n + k) - 1)!! / (k! * (2 * n - 1)!!))`. -/
theorem remark7_i_nat (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ) *
          (((2 * ((n + k + j : ℕ) : ℤ) - 1).doubleFactorial : ℚ) /
            ((2 * (j : ℤ) - 1).doubleFactorial : ℚ)) =
      (2 : ℚ) ^ n *
        ((((n + k).factorial : ℚ) * ((2 * ((n + k : ℕ) : ℤ) - 1).doubleFactorial : ℚ)) /
          ((k.factorial : ℚ) * ((2 * (n : ℤ) - 1).doubleFactorial : ℚ))) := by
  have h := remark7_i n (k : ℤ)
  simp only [Int.cast_natCast, ← Nat.cast_add, oddDoubleFactorial_natCast,
    Ring.choose_natCast] at h
  rw [h]
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2n_df : ((2 * (n : ℤ) - 1).doubleFactorial : ℚ) ≠ 0 := by
    simpa [oddDoubleFactorial_natCast] using oddDoubleFactorial_ne_zero (n : ℤ)
  have hch : ((n + k).choose n : ℚ) * (n.factorial : ℚ) * (k.factorial : ℚ) =
      ((n + k).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ n + k)
    rw [Nat.add_sub_cancel_left] at hnat
    exact_mod_cast hnat
  field_simp [hkf, h2n_df]
  linear_combination ((2 * ((n + k : ℕ) : ℤ) - 1).doubleFactorial : ℚ) * hch

/-- **Remark 7(ii):** specialization of `\label{Ex2}` at `β = 1`:
`∑ m ∈ range (n + 1), (-1)^m * ∑ k ∈ range (m + 1), m.choose k * (n - m).choose k * ρ^k`
vanishes for odd `n` and equals `(1 - ρ)^(n / 2)` for even `n`. -/
theorem remark7_ii (n : ℕ) (ρ : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ m *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k =
      if Odd n then 0 else (1 - ρ) ^ (n / 2) := by
  have h := sum_neg_one_pow_choose_ascPochhammer_mul_sum_div n 1 ρ
  simp only [ascPochhammer_eval_one_eq_factorial] at h
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hlhs :
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ m * (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) *
            ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
                (ρ ^ k * (k.factorial : ℂ) / (k.factorial : ℂ))) =
        (n.factorial : ℂ) *
          ∑ m ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ m *
              ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hch : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hinner :
        (∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
              (ρ ^ k * (k.factorial : ℂ) / (k.factorial : ℂ))) =
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    rw [hinner]
    linear_combination (-1 : ℂ) ^ m *
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * ((n - m).choose k : ℂ) * ρ ^ k) * hch
  rw [hlhs] at h
  apply mul_left_cancel₀ hnf
  rw [h]
  split_ifs with hodd
  · simp
  · field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n / 2))]

/-- **Remark 7(iii):** extracting coefficients of `ρ^k` in `\label{explr}` over `ℚ` gives
`∑ m ∈ Finset.Icc k n, (-1)^(m - k) * m.choose k * (n - m).choose k` equal to `0` for odd `n`
and `(n / 2).choose k` for even `n`. -/
theorem remark7_iii (n k : ℕ) :
    ∑ m ∈ Finset.Icc k n,
        (-1 : ℚ) ^ (m - k) * (m.choose k : ℚ) * ((n - m).choose k : ℚ) =
      if Odd n then 0 else ((n / 2).choose k : ℚ) := by
  let P : ℚ[X] := ∑ m ∈ Finset.range (n + 1),
    C ((-1 : ℚ) ^ m) *
      ∑ r ∈ Finset.range (m + 1), C ((m.choose r : ℚ) * ((n - m).choose r : ℚ)) * X ^ r
  let Q : ℚ[X] := if Odd n then 0 else (1 - X : ℚ[X]) ^ (n / 2)
  have heval_P : ∀ q : ℚ, P.eval q = ∑ m ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ m * ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℚ) * ((n - m).choose r : ℚ) * q ^ r := fun q ↦ by
    simp [P, eval_finsetSum, mul_assoc]
  have heval_Q : ∀ q : ℚ, Q.eval q = if Odd n then 0 else (1 - q) ^ (n / 2) := fun q ↦ by
    by_cases hodd : Odd n <;> simp [Q, hodd]
  have hinf : ((Nat.cast : ℕ → ℚ) '' Set.univ).Infinite :=
    Set.infinite_univ.image fun a _ b _ hab ↦ Nat.cast_injective hab
  have hsub : (Nat.cast : ℕ → ℚ) '' Set.univ ⊆ { q : ℚ | P.eval q = Q.eval q } := by
    rintro _ ⟨d, _, rfl⟩
    change P.eval (d : ℚ) = Q.eval (d : ℚ)
    rw [heval_P, heval_Q]
    have hC := remark7_ii n (d : ℂ)
    exact Rat.cast_injective (α := ℂ) (by push_cast; split_ifs at hC ⊢ <;> simp_all)
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff k)
    (Polynomial.eq_of_infinite_eval_eq P Q (hinf.mono hsub))
  have hP_coeff : P.coeff k =
      ∑ m ∈ Finset.Icc k n, (-1 : ℚ) ^ m * (m.choose k : ℚ) * ((n - m).choose k : ℚ) := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hsum_m :
        (∑ m ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ m *
              ∑ r ∈ Finset.range (m + 1), if k = r then (m.choose r : ℚ) * ((n - m).choose r : ℚ)
                else 0) =
          ∑ m ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ m * (m.choose k : ℚ) * ((n - m).choose k : ℚ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · ring
      · rw [Finset.mem_range, not_lt] at hmem
        simp [Nat.choose_eq_zero_of_lt hmem]
    rw [hsum_m]
    refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m hm_range hnot ↦ ?_)).symm
    · rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · have hm_le : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm_range)
      rw [Finset.mem_Icc, not_and] at hnot
      by_cases hkm : k ≤ m
      · exact absurd hm_le (hnot hkm)
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkm), Nat.cast_zero, mul_zero, zero_mul]
  have hQ_coeff : Q.coeff k =
      if Odd n then 0 else (-1 : ℚ) ^ k * ((n / 2).choose k : ℚ) := by
    by_cases hodd : Odd n
    · simp [Q, hodd]
    · simp only [Q, hodd, ↓reduceIte]
      have hrew : (1 - X : ℚ[X]) = C (-1 : ℚ) * (X + C (-1 : ℚ)) := by
        simp only [map_neg, map_one]; ring
      rw [hrew, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
      by_cases hkn2 : k ≤ n / 2
      · have hpow : (-1 : ℚ) ^ (n / 2) * (-1 : ℚ) ^ (n / 2 - k) = (-1 : ℚ) ^ k := by
          have h1 : (-1 : ℚ) ^ (n / 2) = (-1 : ℚ) ^ k * (-1 : ℚ) ^ (n / 2 - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkn2]
          rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        calc
          (-1 : ℚ) ^ (n / 2) * ((-1 : ℚ) ^ (n / 2 - k) * ((n / 2).choose k : ℚ))
            = ((-1 : ℚ) ^ (n / 2) * (-1 : ℚ) ^ (n / 2 - k)) * ((n / 2).choose k : ℚ) := by ring
          _ = (-1 : ℚ) ^ k * ((n / 2).choose k : ℚ) := by rw [hpow]
      · simp [Nat.choose_eq_zero_of_lt (not_le.mp hkn2)]
  rw [hP_coeff, hQ_coeff] at hcoeff
  have hscale := congrArg (fun x : ℚ ↦ (-1 : ℚ) ^ k * x) hcoeff
  rw [Finset.mul_sum] at hscale
  have hlhs :
      (∑ m ∈ Finset.Icc k n,
          (-1 : ℚ) ^ k * ((-1 : ℚ) ^ m * (m.choose k : ℚ) * ((n - m).choose k : ℚ))) =
        ∑ m ∈ Finset.Icc k n,
          (-1 : ℚ) ^ (m - k) * (m.choose k : ℚ) * ((n - m).choose k : ℚ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow : (-1 : ℚ) ^ k * (-1 : ℚ) ^ m = (-1 : ℚ) ^ (m - k) := by
      have hm_eq : (-1 : ℚ) ^ m = (-1 : ℚ) ^ k * (-1 : ℚ) ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hm_eq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    calc
      (-1 : ℚ) ^ k * ((-1 : ℚ) ^ m * (m.choose k : ℚ) * ((n - m).choose k : ℚ))
        = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ m) * (m.choose k : ℚ) * ((n - m).choose k : ℚ) := by ring
      _ = (-1 : ℚ) ^ (m - k) * (m.choose k : ℚ) * ((n - m).choose k : ℚ) := by rw [hpow]
  rw [hlhs] at hscale
  rw [hscale]
  split_ifs with hodd
  · simp
  · rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Remark 7(iv):** sharp `1 ≤ n` vanishing at `ρ = 1` in `\label{explr}` over `ℚ`:
`∑ m ∈ range (n + 1), (-1)^m * ∑ k ∈ range (m + 1), m.choose k * (n - m).choose k = 0`. -/
theorem remark7_iv {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ m *
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * ((n - m).choose k : ℚ) = 0 := by
  have hC := remark7_ii n 1
  simp only [sub_self] at hC
  have hq :
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ m *
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * ((n - m).choose k : ℚ)) =
        if Odd n then 0 else (0 : ℚ) ^ (n / 2) :=
    Rat.cast_injective (α := ℂ) (by push_cast; split_ifs at hC ⊢ <;> simp_all)
  rw [hq]
  split_ifs with hodd
  · rfl
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨r, hr_eq⟩
    have hr : r ≠ 0 := by omega
    rw [show n = 2 * r by omega, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact zero_pow hr

/-- **Counterexample at `n = 0` for Remark 7(iv):** at `n = 0` and `ρ = 1`, the sum in
`\label{explr}` evaluates to `1 ≠ 0`. -/
theorem remark7_iv_zero_ne_zero :
    (∑ m ∈ Finset.range (0 + 1),
        (-1 : ℚ) ^ m *
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * ((0 - m).choose k : ℚ)) = 1 ∧
      (∑ m ∈ Finset.range (0 + 1),
          (-1 : ℚ) ^ m *
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * ((0 - m).choose k : ℚ)) ≠ 0 := by
  have h : (∑ m ∈ Finset.range (0 + 1),
      (-1 : ℚ) ^ m *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * ((0 - m).choose k : ℚ)) = 1 := by simp
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Remark 7(v):** specialization of `\label{Ex2}` at `β = 1 / 2` and `x = 2 * ρ` (with inner sum
restricted to `Finset.range (min m (n - m) + 1)` to avoid truncated `ℕ` factorial subtraction):
`∑ m ∈ range (n + 1), (-1)^m * (2m - 1)!! * (2n - 2m - 1)!! *
∑ k ∈ range (min m (n - m) + 1), (1 / (k! * (m - k)! * (n - m - k)!)) * (x^k / (2k - 1)!!)`
vanishes for odd `n` and equals `((n - 1)!! / (n / 2)!) * (2 - x)^(n / 2)` for even `n`. -/
theorem remark7_v (n : ℕ) (x : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ m * ((2 * (m : ℤ) - 1).doubleFactorial : ℂ) *
          ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℂ) *
          ∑ k ∈ Finset.range (min m (n - m) + 1),
            (1 / ((k.factorial : ℂ) * ((m - k).factorial : ℂ) *
              ((n - m - k).factorial : ℂ))) *
              (x ^ k / ((2 * (k : ℤ) - 1).doubleFactorial : ℂ)) =
      if Odd n then 0
      else (((n : ℤ) - 1).doubleFactorial : ℂ) / ((n / 2).factorial : ℂ) *
        (2 - x) ^ (n / 2) := by
  have h := sum_neg_one_pow_choose_ascPochhammer_mul_sum_div n (1 / 2) (x / 2)
  simp only [ascPochhammer_eval_one_half] at h
  have hscale := congrArg (fun z : ℂ ↦ ((2 : ℂ) ^ n / (n.factorial : ℂ)) * z) h
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Finset.mul_sum] at hscale
  have hlhs :
      (∑ m ∈ Finset.range (n + 1),
          ((2 : ℂ) ^ n / (n.factorial : ℂ)) *
            ((-1 : ℂ) ^ m * (n.choose m : ℂ) *
              (((2 * (m : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ m) *
              (((2 * ((n - m : ℕ) : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ (n - m)) *
              ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
                  ((x / 2) ^ k * (k.factorial : ℂ) /
                    (((2 * (k : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ k)))) =
        ∑ m ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ m * ((2 * (m : ℤ) - 1).doubleFactorial : ℂ) *
            ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℂ) *
            ∑ k ∈ Finset.range (min m (n - m) + 1),
              (1 / ((k.factorial : ℂ) * ((m - k).factorial : ℂ) *
                ((n - m - k).factorial : ℂ))) *
                (x ^ k / ((2 * (k : ℤ) - 1).doubleFactorial : ℂ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have h2nm : (2 : ℂ) ^ (n - m) ≠ 0 := pow_ne_zero (n - m) two_ne_zero
    have h2pow : (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) = (2 : ℂ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    have hch_n : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
        (n.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hinner_sub :
        (∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
              ((x / 2) ^ k * (k.factorial : ℂ) /
                (((2 * (k : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ k))) =
          ∑ k ∈ Finset.range (min m (n - m) + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
              ((x / 2) ^ k * (k.factorial : ℂ) /
                (((2 * (k : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ k)) := by
      have hsub_sum :
          (∑ k ∈ Finset.range (min m (n - m) + 1),
              (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
                ((x / 2) ^ k * (k.factorial : ℂ) /
                  (((2 * (k : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ k))) =
            ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
                ((x / 2) ^ k * (k.factorial : ℂ) /
                  (((2 * (k : ℤ) - 1).doubleFactorial : ℂ) / (2 : ℂ) ^ k)) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        simp [Nat.choose_eq_zero_of_lt (by omega : n - m < k)]
      exact hsub_sum.symm
    rw [hinner_sub]
    conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_min := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hkm : k ≤ m := le_trans hk_min (Nat.min_le_left _ _)
    have hknm : k ≤ n - m := le_trans hk_min (Nat.min_le_right _ _)
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hmkf : ((m - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
    have hnmkf : ((n - m - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - m - k).factorial_ne_zero
    have h2k_df : ((2 * (k : ℤ) - 1).doubleFactorial : ℂ) ≠ 0 := by
      have hq : ((2 * (k : ℤ) - 1).doubleFactorial : ℚ) ≠ 0 := by
        simpa [oddDoubleFactorial_natCast] using oddDoubleFactorial_ne_zero (k : ℤ)
      exact Rat.cast_ne_zero.mpr hq
    have hch_m : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
        (m.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hch_nm : ((n - m).choose k : ℂ) * (k.factorial : ℂ) * ((n - m - k).factorial : ℂ) =
        ((n - m).factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hknm
    have hcomb :
        (2 : ℂ) ^ n * (n.choose m : ℂ) * (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
            (k.factorial : ℂ) ^ 2 * ((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ) =
          (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) * (n.factorial : ℂ) := by
      calc
        (2 : ℂ) ^ n * (n.choose m : ℂ) * (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
            (k.factorial : ℂ) ^ 2 * ((m - k).factorial : ℂ) * ((n - m - k).factorial : ℂ)
          = (2 : ℂ) ^ n *
              ((n.choose m : ℂ) *
                ((m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ)) *
                (((n - m).choose k : ℂ) * (k.factorial : ℂ) *
                  ((n - m - k).factorial : ℂ))) := by ring
        _ = (2 : ℂ) ^ n *
              ((n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ)) := by
              rw [hch_m, hch_nm]
        _ = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) * (n.factorial : ℂ) := by
              rw [hch_n, h2pow]
    rw [show 2 * ((n - m : ℕ) : ℤ) - 1 = 2 * (n : ℤ) - 2 * (m : ℤ) - 1 by omega, div_pow]
    field_simp [hnf, h2m, h2nm, h2k, h2k_df, hkf, hmkf, hnmkf]
    linear_combination ((2 * (m : ℤ) - 1).doubleFactorial : ℂ) *
      ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℂ) * x ^ k * hcomb
  rw [hlhs] at hscale
  rw [hscale]
  split_ifs with hodd
  · simp
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨r, hr_eq⟩
    have hn2 : n = 2 * r := by omega
    subst hn2
    have hhalf : 2 * r / 2 = r := by omega
    have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have h2r : (2 : ℂ) ^ r ≠ 0 := pow_ne_zero r two_ne_zero
    have h2r_pow : (2 : ℂ) ^ (2 * r) = (2 : ℂ) ^ r * (2 : ℂ) ^ r := by rw [← pow_add, two_mul]
    have hfac2r : ((2 * r).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero
    rw [hhalf, show ((2 * r : ℕ) : ℤ) = 2 * (r : ℤ) by push_cast; ring,
      show (1 - x / 2 : ℂ) = (2 - x) / 2 by ring, div_pow, h2r_pow]
    field_simp [hfac2r, hrf, h2r]

/-- **Remark 7(vi):** specializing Remark 7(v) at `x = 0` and multiplying by `n!` over `ℚ` gives
`∑ m ∈ range (n + 1), (-1)^m * n.choose m * (2m - 1)!! * (2n - 2m - 1)!!`
equal to `0` for odd `n` and `(n! * (n - 1)!! / (n / 2)!) * 2^(n / 2)` for even `n`. -/
theorem remark7_vi (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ m * (n.choose m : ℚ) *
          ((2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
          ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℚ) =
      if Odd n then 0
      else ((n.factorial : ℚ) * (((n : ℤ) - 1).doubleFactorial : ℚ) /
        ((n / 2).factorial : ℚ)) * (2 : ℚ) ^ (n / 2) := by
  have hC := remark7_v n 0
  have hq :
      (∑ m ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ m * ((2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
            ∑ k ∈ Finset.range (min m (n - m) + 1),
              (1 / ((k.factorial : ℚ) * ((m - k).factorial : ℚ) *
                ((n - m - k).factorial : ℚ))) *
                ((0 : ℚ) ^ k / ((2 * (k : ℤ) - 1).doubleFactorial : ℚ))) =
        if Odd n then 0
        else (((n : ℤ) - 1).doubleFactorial : ℚ) / ((n / 2).factorial : ℚ) *
          (2 - 0 : ℚ) ^ (n / 2) :=
    Rat.cast_injective (α := ℂ) (by push_cast; split_ifs at hC ⊢ <;> simp_all)
  have hscale := congrArg (fun z : ℚ ↦ (n.factorial : ℚ) * z) hq
  rw [Finset.mul_sum] at hscale
  have hlhs :
      (∑ m ∈ Finset.range (n + 1),
          (n.factorial : ℚ) *
            ((-1 : ℚ) ^ m * ((2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
              ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
              ∑ k ∈ Finset.range (min m (n - m) + 1),
                (1 / ((k.factorial : ℚ) * ((m - k).factorial : ℚ) *
                  ((n - m - k).factorial : ℚ))) *
                  ((0 : ℚ) ^ k / ((2 * (k : ℤ) - 1).doubleFactorial : ℚ)))) =
        ∑ m ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ m * (n.choose m : ℚ) *
            ((2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
            ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℚ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hnmf : ((n - m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.cast_zero, mul_zero, zero_sub, Int.doubleFactorial_neg_one, div_one, mul_one]
      field_simp [hmf, hnmf]
      linear_combination -((2 * (m : ℤ) - 1).doubleFactorial : ℚ) *
        ((2 * (n : ℤ) - 2 * (m : ℤ) - 1).doubleFactorial : ℚ) * hch
    · intro k _ hk0
      simp [zero_pow hk0]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hnot
  rw [hlhs] at hscale
  rw [hscale, sub_zero]
  split_ifs with hodd
  · simp
  · ring

/-- **Remark 7(vii):** sharp `1 ≤ n` vanishing at `ρ = 1` in `\label{Ex2}`, valid unconditionally
for all `β : ℂ` (in particular for `β ≠ 0`):
`∑ m ∈ range (n + 1), (-1)^m * n.choose m * (β)^{(m)} * (β)^{(n - m)} *
∑ k ∈ range (m + 1), m.choose k * (n - m).choose k * (k! / (β)^{(k)}) = 0`. -/
theorem remark7_vii {n : ℕ} (hn : 1 ≤ n) (β : ℂ) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ m * (n.choose m : ℂ) *
          (ascPochhammer ℂ m).eval β * (ascPochhammer ℂ (n - m)).eval β *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((n - m).choose k : ℂ) *
              ((k.factorial : ℂ) / (ascPochhammer ℂ k).eval β) = 0 := by
  have h := sum_neg_one_pow_choose_ascPochhammer_mul_sum_div n β 1
  simp only [one_pow, one_mul, sub_self] at h
  rw [h]
  split_ifs with hodd
  · rfl
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨r, hr_eq⟩
    have hr : r ≠ 0 := by omega
    rw [show n = 2 * r by omega, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      zero_pow hr, mul_zero]

/-- **Counterexample at `n = 0` for Remark 7(vii):** at `n = 0`, `ρ = 1`, and `β = 1 ≠ 0`, the
sum in `\label{Ex2}` evaluates to `1 ≠ 0`. -/
theorem remark7_vii_zero_ne_zero :
    (∑ m ∈ Finset.range (0 + 1),
        (-1 : ℂ) ^ m * ((0 : ℕ).choose m : ℂ) *
          (ascPochhammer ℂ m).eval (1 : ℂ) * (ascPochhammer ℂ (0 - m)).eval (1 : ℂ) *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℂ) * ((0 - m).choose k : ℂ) *
              ((k.factorial : ℂ) / (ascPochhammer ℂ k).eval (1 : ℂ))) = 1 ∧
      (∑ m ∈ Finset.range (0 + 1),
          (-1 : ℂ) ^ m * ((0 : ℕ).choose m : ℂ) *
            (ascPochhammer ℂ m).eval (1 : ℂ) * (ascPochhammer ℂ (0 - m)).eval (1 : ℂ) *
            ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℂ) * ((0 - m).choose k : ℂ) *
                ((k.factorial : ℂ) / (ascPochhammer ℂ k).eval (1 : ℂ))) ≠ 0 := by
  have h :
      (∑ m ∈ Finset.range (0 + 1),
          (-1 : ℂ) ^ m * ((0 : ℕ).choose m : ℂ) *
            (ascPochhammer ℂ m).eval (1 : ℂ) * (ascPochhammer ℂ (0 - m)).eval (1 : ℂ) *
            ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℂ) * ((0 - m).choose k : ℂ) *
                ((k.factorial : ℂ) / (ascPochhammer ℂ k).eval (1 : ℂ))) = 1 := by simp
  exact ⟨h, by rw [h]; norm_num⟩

end Papers.arxiv_2206_02201
