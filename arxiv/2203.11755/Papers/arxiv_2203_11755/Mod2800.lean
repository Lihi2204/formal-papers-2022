module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérsica Freitas, Jean Lelis, Elaine Silva,
   "A Jacobi Symbol Criterion Involving k-Fibonacci and k-Lucas numbers and Integer Points on
   Elliptic Curves", arXiv:2203.11755 (v2), https://arxiv.org/abs/2203.11755v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Data.Int.Lucas
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.LehmerSequence.RankOfAppearance
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Modular Sieve Modulo `2800`, `7`-adic Fibonacci Valuation, and Modulo-`7` Jacobi Evaluation

This module formalizes the Fibonacci–Lucas modular arithmetic and `7`-adic valuation results from
Section 3 of Gérsica Freitas, Jean Lelis, and Elaine Silva, *"A Jacobi Symbol Criterion Involving
k-Fibonacci and k-Lucas numbers and Integer Points on Elliptic Curves"* (`arXiv:2203.11755v2`).

Starting from McDaniel's bilateral congruence modulo `L_{2k}` (established upstream in
`PaperLib.Data.Int.Lucas`), we derive the Jacobi symbol reduction modulo `Nat.lucas (2 * k)` for
`4 * F_{2kg} + 9`, prove the five-stage modular periodicity sieve showing that `4 * F_n + 9` can be
a square only when `2800 ∣ n` (and hence `F_n = x * (x + 3)` implies `n ≡ 0 (mod 2800)`), prove the
`7`-adic valuation formula `ν_7(F_m) = ν_7(m) + 1` for `8 ∣ m`, and deduce `(±8 * F_m + 9 * L_m | 7)
= 1` whenever `m ≡ 0 (mod 16)`.

## Main declarations

* `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_one`,
  `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_three`,
  `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine`: Jacobi symbol reduction of
  `4 * F_{2kg} + 9` modulo `L_{2k}` for odd `g` according to `g mod 4`.
* `Nat.dvd_four_of_isSquare_four_mul_fib_add_nine`,
  `Nat.dvd_20_of_isSquare_four_mul_fib_add_nine`,
  `Nat.dvd_100_of_isSquare_four_mul_fib_add_nine`,
  `Nat.dvd_700_of_isSquare_four_mul_fib_add_nine`,
  `Nat.dvd_2800_of_isSquare_four_mul_fib_add_nine`: the five modular sieve stages proving
  `4 ∣ n`, `20 ∣ n`, `100 ∣ n`, `700 ∣ n`, and `2800 ∣ n` whenever `4 * F_n + 9` is an integer
  square.
* `Nat.dvd_2800_of_fib_eq_mul_add_three`, `Nat.mod_2800_eq_zero_of_fib_eq_mul_add_three`,
  `Nat.dvd_2800_of_fib_eq_mul_add_three_nat`: if `F_n = x * (x + 3)` (for `x : ℤ` or `x : ℕ`),
  then `2800 ∣ n` (`n % 2800 = 0`).
* `Nat.multiplicity_seven_fib_of_eight_dvd`, `Nat.emultiplicity_seven_fib_of_eight_dvd`,
  `Int.padicValInt_seven_fib_of_eight_dvd`: `7`-adic valuation formula `ν_7(F_m) = ν_7(m) + 1`
  when `8 ∣ m`.
* `Int.jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven`,
  `Int.jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven`,
  `Nat.jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven`,
  `Nat.jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven`: Jacobi symbol evaluation
  `(±8 * F_m + 9 * L_m | 7) = 1` whenever `m % 16 = 0`.

## Source correspondence

From `main.tex` (Section 3, `\label{section 3}`):
* Lemma 1 (`\label{lema1}`): formalized in full bilateral `ℤ` generality upstream by
  `Int.fib_two_mul_mul_add_modEq_of_emod_four_eq_one`,
  `Int.fib_two_mul_mul_add_modEq_of_emod_four_eq_three`, and
  `Int.fib_two_mul_mul_add_modEq_ite` in `PaperLib.Data.Int.Lucas`; specialized to the Jacobi
  symbol reduction of `4 * F_{2kg} + 9` modulo `L_{2k}` in
  `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_one`,
  `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_three`, and
  `Nat.jacobiSym_four_mul_fib_two_mul_mul_add_nine`.
* Lemma 2 (`\label{lema2}`) and Steps 1–5: `Nat.dvd_four_of_isSquare_four_mul_fib_add_nine`
  (Step 1), `Nat.dvd_20_of_isSquare_four_mul_fib_add_nine` (Step 2),
  `Nat.dvd_100_of_isSquare_four_mul_fib_add_nine` (Step 3),
  `Nat.dvd_700_of_isSquare_four_mul_fib_add_nine` (Step 4),
  `Nat.dvd_2800_of_isSquare_four_mul_fib_add_nine` (Step 5),
  `Nat.dvd_2800_of_fib_eq_mul_add_three`, `Nat.mod_2800_eq_zero_of_fib_eq_mul_add_three`, and
  `Nat.dvd_2800_of_fib_eq_mul_add_three_nat`.
* Section 3 `7`-adic valuation display (`ν_7(F_m) = ν_7(m) + 1` for `m ≡ 0 (mod 8)`):
  `Nat.multiplicity_seven_fib_of_eight_dvd`, `Nat.emultiplicity_seven_fib_of_eight_dvd`, and
  `Int.padicValInt_seven_fib_of_eight_dvd`.
* Lemma 3 (`\label{lema3}`): `Int.jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven`,
  `Int.jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven`,
  `Nat.jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven`, and
  `Nat.jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven`.
-/

@[expose] public section

namespace Papers.arxiv_2203_11755

namespace Nat

/-! ### Jacobi symbol reduction modulo `lucas (2 * k)` -/

/-- When `g % 4 = 1`, the Jacobi symbol `(4 * F_{2kg} + 9 | L_{2k})` reduces to
`(4 * F_{2k} + 9 | L_{2k})`. -/
theorem jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_one {k g : ℕ}
    (hg : g % 4 = 1) :
    jacobiSym (4 * (Nat.fib (2 * k * g) : ℤ) + 9) (Nat.lucas (2 * k)) =
      jacobiSym (4 * (Nat.fib (2 * k) : ℤ) + 9) (Nat.lucas (2 * k)) := by
  have hg_int : (g : ℤ) % 4 = 1 := by omega
  have hfib := Int.fib_two_mul_mul_add_modEq_of_emod_four_eq_one (k := (k : ℤ)) (m := 0) hg_int
  have hcast :
      (Nat.fib (2 * k * g) : ℤ) ≡ (Nat.fib (2 * k) : ℤ) [ZMOD (Nat.lucas (2 * k) : ℤ)] := by
    rw [add_zero, add_zero, show (2 : ℤ) * k * g = ((2 * k * g : ℕ) : ℤ) by push_cast; rfl,
      show (2 : ℤ) * k = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      Int.fib_natCast, Int.fib_natCast, Int.lucas_natCast] at hfib
    exact hfib
  exact jacobiSym.mod_left' (((hcast.mul_left 4).add_right 9).eq)

/-- When `g % 4 = 3`, the Jacobi symbol `(4 * F_{2kg} + 9 | L_{2k})` reduces to
`(-4 * F_{2k} + 9 | L_{2k})`. -/
theorem jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_three {k g : ℕ}
    (hg : g % 4 = 3) :
    jacobiSym (4 * (Nat.fib (2 * k * g) : ℤ) + 9) (Nat.lucas (2 * k)) =
      jacobiSym (-4 * (Nat.fib (2 * k) : ℤ) + 9) (Nat.lucas (2 * k)) := by
  have hg_int : (g : ℤ) % 4 = 3 := by omega
  have hfib := Int.fib_two_mul_mul_add_modEq_of_emod_four_eq_three (k := (k : ℤ)) (m := 0) hg_int
  have hcast :
      (Nat.fib (2 * k * g) : ℤ) ≡ -(Nat.fib (2 * k) : ℤ) [ZMOD (Nat.lucas (2 * k) : ℤ)] := by
    rw [add_zero, add_zero, show (2 : ℤ) * k * g = ((2 * k * g : ℕ) : ℤ) by push_cast; rfl,
      show (2 : ℤ) * k = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      Int.fib_natCast, Int.fib_natCast, Int.lucas_natCast] at hfib
    exact hfib
  have hlin := ((hcast.mul_left 4).add_right 9).eq
  rw [show 4 * -(Nat.fib (2 * k) : ℤ) + 9 = -4 * (Nat.fib (2 * k) : ℤ) + 9 by ring] at hlin
  exact jacobiSym.mod_left' hlin

/-- For every `k : ℕ` and odd `g : ℕ`, the Jacobi symbol `(4 * F_{2kg} + 9 | L_{2k})` equals
`(4 * F_{2k} + 9 | L_{2k})` if `g % 4 = 1` and `(-4 * F_{2k} + 9 | L_{2k})` otherwise. -/
theorem jacobiSym_four_mul_fib_two_mul_mul_add_nine {k g : ℕ} (hg : Odd g) :
    jacobiSym (4 * (Nat.fib (2 * k * g) : ℤ) + 9) (Nat.lucas (2 * k)) =
      if g % 4 = 1 then
        jacobiSym (4 * (Nat.fib (2 * k) : ℤ) + 9) (Nat.lucas (2 * k))
      else
        jacobiSym (-4 * (Nat.fib (2 * k) : ℤ) + 9) (Nat.lucas (2 * k)) := by
  split_ifs with hg1
  · exact jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_one hg1
  · obtain ⟨q, rfl⟩ := hg
    exact jacobiSym_four_mul_fib_two_mul_mul_add_nine_of_mod_four_eq_three (by omega)

/-! ### Fast modular Fibonacci periodicity and quadratic non-residue sieve modulo `2800` -/

private def fibPairModAux (Q : ℤ) : ℕ → ℕ → ℤ × ℤ
  | _, 0 => (0, 1 % Q)
  | 0, _ + 1 => (0, 1 % Q)
  | fuel + 1, n + 1 =>
    let p := fibPairModAux Q fuel ((n + 1) / 2)
    let c := p.1 * (2 * p.2 - p.1) % Q
    let d := (p.1 ^ 2 + p.2 ^ 2) % Q
    if (n + 1) % 2 = 0 then (c, d)
    else (d, (c + d) % Q)

private def fibPairMod (Q : ℤ) (n : ℕ) : ℤ × ℤ :=
  fibPairModAux Q n n

private lemma fibPairModAux_eq (Q : ℤ) :
    ∀ {fuel n : ℕ}, n ≤ fuel →
      fibPairModAux Q fuel n = ((Nat.fib n : ℤ) % Q, (Nat.fib (n + 1) : ℤ) % Q)
  | _, 0, _ => by simp [fibPairModAux]
  | 0, _ + 1, hle => by omega
  | fuel + 1, n + 1, hle => by
    unfold fibPairModAux
    set m := (n + 1) / 2
    have ihm := fibPairModAux_eq Q (fuel := fuel) (n := m) (by omega)
    have ha : (fibPairModAux Q fuel m).1 ≡ (Nat.fib m : ℤ) [ZMOD Q] := by
      rw [ihm]
      exact Int.emod_emod _ Q
    have hb : (fibPairModAux Q fuel m).2 ≡ (Nat.fib (m + 1) : ℤ) [ZMOD Q] := by
      rw [ihm]
      exact Int.emod_emod _ Q
    have hf_even : (Nat.fib (2 * m) : ℤ) =
        (Nat.fib m : ℤ) * (2 * (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ)) := by
      have h := Int.fib_two_mul (m : ℤ)
      rw [show (2 : ℤ) * m = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
        Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h
      exact h
    have hf_odd : (Nat.fib (2 * m + 1) : ℤ) =
        (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 := by
      have h := congrArg (Nat.cast (R := ℤ)) (Nat.fib_two_mul_add_one m)
      push_cast at h
      linarith
    have hf_even_succ : (Nat.fib (2 * m + 2) : ℤ) =
        (Nat.fib (2 * m) : ℤ) + (Nat.fib (2 * m + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * m)
    have hc : (fibPairModAux Q fuel m).1 *
        (2 * (fibPairModAux Q fuel m).2 - (fibPairModAux Q fuel m).1) % Q =
          (Nat.fib (2 * m) : ℤ) % Q := by
      rw [hf_even]
      exact (ha.mul ((hb.mul_left 2).sub ha)).eq
    have hd : ((fibPairModAux Q fuel m).1 ^ 2 + (fibPairModAux Q fuel m).2 ^ 2) % Q =
        (Nat.fib (2 * m + 1) : ℤ) % Q := by
      rw [hf_odd]
      exact ((ha.pow 2).add (hb.pow 2)).eq
    dsimp only
    split_ifs with hpar
    · have hn1 : n + 1 = 2 * m := by omega
      rw [hc, hd, hn1]
    · have hn1 : n + 1 = 2 * m + 1 := by omega
      have hcd : ((Nat.fib (2 * m) : ℤ) % Q + (Nat.fib (2 * m + 1) : ℤ) % Q) % Q =
          (Nat.fib (2 * m + 2) : ℤ) % Q := by
        rw [hf_even_succ]
        have h1 : (Nat.fib (2 * m) : ℤ) % Q ≡ (Nat.fib (2 * m) : ℤ) [ZMOD Q] :=
          Int.emod_emod _ Q
        have h2 : (Nat.fib (2 * m + 1) : ℤ) % Q ≡ (Nat.fib (2 * m + 1) : ℤ) [ZMOD Q] :=
          Int.emod_emod _ Q
        exact (h1.add h2).eq
      rw [hc, hd, hcd, hn1]

private lemma fibPairMod_eq (Q : ℤ) (n : ℕ) :
    fibPairMod Q n = ((Nat.fib n : ℤ) % Q, (Nat.fib (n + 1) : ℤ) % Q) :=
  fibPairModAux_eq Q le_rfl

private lemma fib_add_period_mod {Q : ℤ} {P : ℕ}
    (h0 : (Nat.fib P : ℤ) % Q = 0) (h1 : (Nat.fib (P + 1) : ℤ) % Q = 1 % Q) (n : ℕ) :
    (Nat.fib (n + P) : ℤ) % Q = (Nat.fib n : ℤ) % Q := by
  have hpred : Int.fib ((P : ℤ) - 1) = (Nat.fib (P + 1) : ℤ) - (Nat.fib P : ℤ) := by
    have hrec := Int.fib_add_two ((P : ℤ) - 1)
    rw [show (P : ℤ) - 1 + 2 = ((P + 1 : ℕ) : ℤ) by push_cast; ring,
      show (P : ℤ) - 1 + 1 = ((P : ℕ) : ℤ) by ring,
      Int.fib_natCast, Int.fib_natCast] at hrec
    linarith
  have hpred_mod : Int.fib ((P : ℤ) - 1) % Q = 1 % Q := by
    rw [hpred, Int.sub_emod, h1, h0, sub_zero, Int.emod_emod]
  have hadd : (Nat.fib (n + P) : ℤ) =
      Int.fib ((P : ℤ) - 1) * (Nat.fib n : ℤ) + (Nat.fib P : ℤ) * (Nat.fib (n + 1) : ℤ) := by
    have h := Int.fib_add (P : ℤ) (n : ℤ)
    rw [show (P : ℤ) + (n : ℤ) = ((n + P : ℕ) : ℤ) by push_cast; ring,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h
    exact h
  rw [hadd, Int.add_emod, Int.mul_emod (Int.fib _), hpred_mod, ← Int.mul_emod, one_mul,
    Int.mul_emod (Nat.fib P : ℤ), h0, zero_mul, Int.zero_emod, add_zero, Int.emod_emod]

private lemma fib_add_mul_period_mod {Q : ℤ} {P : ℕ}
    (h0 : (Nat.fib P : ℤ) % Q = 0) (h1 : (Nat.fib (P + 1) : ℤ) % Q = 1 % Q) (r : ℕ) :
    ∀ t : ℕ, (Nat.fib (r + P * t) : ℤ) % Q = (Nat.fib r : ℤ) % Q
  | 0 => by simp
  | t + 1 => by
    rw [show r + P * (t + 1) = (r + P * t) + P by ring, fib_add_period_mod h0 h1,
      fib_add_mul_period_mod h0 h1 r t]

private lemma fib_emod_eq_of_fibPairMod {Q : ℤ} {P : ℕ}
    (hP : fibPairMod Q P = (0, 1 % Q)) (n : ℕ) :
    (Nat.fib n : ℤ) % Q = (fibPairMod Q (n % P)).1 := by
  rw [fibPairMod_eq] at hP
  have h0 : (Nat.fib P : ℤ) % Q = 0 := (Prod.mk.inj hP).1
  have h1 : (Nat.fib (P + 1) : ℤ) % Q = 1 % Q := (Prod.mk.inj hP).2
  conv_lhs => rw [← Nat.mod_add_div n P]
  rw [fib_add_mul_period_mod h0 h1 (n % P) (n / P), fibPairMod_eq]

private lemma not_isSquare_of_jacobiSym_neg_one {u : ℤ} {Q : ℕ} (h : jacobiSym u Q = -1) :
    ¬ IsSquare u := by
  rintro ⟨r, rfl⟩
  have hsq : 0 ≤ jacobiSym r Q * jacobiSym r Q := mul_self_nonneg (jacobiSym r Q)
  rw [← jacobiSym.mul_left, h] at hsq
  omega

private lemma not_isSquare_of_fibPairMod {Q P n r : ℕ} {v : ℤ}
    (hP : fibPairMod Q P = (0, 1 % (Q : ℤ))) (hn : n % P = r)
    (hv : (fibPairMod Q r).1 = v) (hJ : jacobiSym (4 * v + 9) Q = -1) :
    ¬ IsSquare (4 * (Nat.fib n : ℤ) + 9) := by
  apply not_isSquare_of_jacobiSym_neg_one (Q := Q)
  have hf_mod : (Nat.fib n : ℤ) ≡ v [ZMOD (Q : ℤ)] := by
    change (Nat.fib n : ℤ) % (Q : ℤ) = v % (Q : ℤ)
    rw [fib_emod_eq_of_fibPairMod hP n, hn, ← hv, fibPairMod_eq, Int.emod_emod]
  rw [jacobiSym.mod_left' (((hf_mod.mul_left 4).add_right 9).eq)]
  exact hJ

private lemma sieve_contra {Q P n : ℕ}
    (hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9))
    (hP : fibPairMod Q P = (0, 1 % (Q : ℤ))) (r : ℕ) (v : ℤ)
    (hn : n % P = r) (hv : (fibPairMod Q r).1 = v)
    (hJ : jacobiSym (4 * v + 9) Q = -1) : False :=
  not_isSquare_of_fibPairMod hP hn hv hJ hsq

/-- **Step 1 of the modulo-`2800` sieve**: if `4 * F_n + 9` is an integer square, then `4 ∣ n`
(sieved modulo `3` of period `8` and modulo `7` of period `16`). -/
theorem dvd_four_of_isSquare_four_mul_fib_add_nine {n : ℕ}
    (hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9)) : 4 ∣ n := by
  have hP3 : fibPairMod 3 8 = (0, 1 % (3 : ℤ)) := rfl
  have hP7 : fibPairMod 7 16 = (0, 1 % (7 : ℤ)) := rfl
  have hr : n % 16 < 16 := Nat.mod_lt n (by decide)
  interval_cases h : n % 16
  · omega
  · exact (sieve_contra hsq hP7 1 1 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP7 2 1 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP3 3 2 (by omega) rfl (by norm_num)).elim
  · omega
  · exact (sieve_contra hsq hP3 5 2 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP3 6 2 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP7 7 6 (by omega) rfl (by norm_num)).elim
  · omega
  · exact (sieve_contra hsq hP7 9 6 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP7 10 6 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP3 3 2 (by omega) rfl (by norm_num)).elim
  · omega
  · exact (sieve_contra hsq hP7 13 2 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP7 14 6 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP7 15 1 (by omega) rfl (by norm_num)).elim

/-- **Step 2 of the modulo-`2800` sieve**: if `4 * F_n + 9` is an integer square, then `20 ∣ n`
(sieved modulo `5` of period `20` and modulo `11` of period `10`). -/
theorem dvd_20_of_isSquare_four_mul_fib_add_nine {n : ℕ}
    (hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9)) : 20 ∣ n := by
  obtain ⟨q, rfl⟩ := dvd_four_of_isSquare_four_mul_fib_add_nine hsq
  have hP11 : fibPairMod 11 10 = (0, 1 % (11 : ℤ)) := rfl
  have hP5 : fibPairMod 5 20 = (0, 1 % (5 : ℤ)) := rfl
  have hq : q % 5 < 5 := Nat.mod_lt q (by decide)
  interval_cases h : q % 5
  · omega
  · exact (sieve_contra hsq hP11 4 3 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP5 8 1 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP11 2 1 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP5 16 2 (by omega) rfl (by norm_num)).elim

/-- **Step 3 of the modulo-`2800` sieve**: if `4 * F_n + 9` is an integer square, then `100 ∣ n`
(sieved modulo `401` of period `200`, modulo `3001` of period `100`, and modulo `101` of period
`50`). -/
theorem dvd_100_of_isSquare_four_mul_fib_add_nine {n : ℕ}
    (hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9)) : 100 ∣ n := by
  obtain ⟨q, rfl⟩ := dvd_20_of_isSquare_four_mul_fib_add_nine hsq
  have hP401 : fibPairMod 401 200 = (0, 1 % (401 : ℤ)) := rfl
  have hP3001 : fibPairMod 3001 100 = (0, 1 % (3001 : ℤ)) := rfl
  have hP101 : fibPairMod 101 50 = (0, 1 % (101 : ℤ)) := rfl
  have hq : q % 10 < 10 := Nat.mod_lt q (by decide)
  interval_cases h : q % 10
  · omega
  · exact (sieve_contra hsq hP401 20 349 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP401 40 158 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP401 60 158 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP401 80 349 (by omega) rfl (by norm_num)).elim
  · omega
  · exact (sieve_contra hsq hP401 120 52 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP3001 40 55 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP101 10 55 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP401 180 52 (by omega) rfl (by norm_num)).elim

/-- **Step 4 of the modulo-`2800` sieve**: if `4 * F_n + 9` is an integer square, then `700 ∣ n`
(sieved modulo `13` of period `28`, modulo `29` of period `14`, modulo `2801` of period `1400`,
and modulo `281` of period `56`). -/
theorem dvd_700_of_isSquare_four_mul_fib_add_nine {n : ℕ}
    (hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9)) : 700 ∣ n := by
  obtain ⟨q, rfl⟩ := dvd_100_of_isSquare_four_mul_fib_add_nine hsq
  have hP13 : fibPairMod 13 28 = (0, 1 % (13 : ℤ)) := rfl
  have hP29 : fibPairMod 29 14 = (0, 1 % (29 : ℤ)) := rfl
  have hP281 : fibPairMod 281 56 = (0, 1 % (281 : ℤ)) := rfl
  have hP2801 : fibPairMod 2801 1400 = (0, 1 % (2801 : ℤ)) := rfl
  have hq : q % 14 < 14 := Nat.mod_lt q (by decide)
  interval_cases h : q % 14
  · omega
  · exact (sieve_contra hsq hP13 16 12 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP13 4 3 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP29 6 8 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP13 8 8 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP29 10 26 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP2801 600 2775 (by omega) rfl (by norm_num)).elim
  · omega
  · exact (sieve_contra hsq hP13 16 12 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP13 4 3 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP29 6 8 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP13 8 8 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP29 10 26 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP281 12 144 (by omega) rfl (by norm_num)).elim

/-- **Step 5 of the modulo-`2800` sieve**: if `4 * F_n + 9` is an integer square, then `2800 ∣ n`
(sieved modulo `47` of period `32` and modulo `1601` of period `160`). -/
theorem dvd_2800_of_isSquare_four_mul_fib_add_nine {n : ℕ}
    (hsq : IsSquare (4 * (Nat.fib n : ℤ) + 9)) : 2800 ∣ n := by
  obtain ⟨q, rfl⟩ := dvd_700_of_isSquare_four_mul_fib_add_nine hsq
  have hP47 : fibPairMod 47 32 = (0, 1 % (47 : ℤ)) := rfl
  have hP1601 : fibPairMod 1601 160 = (0, 1 % (1601 : ℤ)) := rfl
  have hq : q % 8 < 8 := Nat.mod_lt q (by decide)
  interval_cases h : q % 8
  · omega
  · exact (sieve_contra hsq hP47 28 44 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP47 24 26 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP47 20 44 (by omega) rfl (by norm_num)).elim
  · omega
  · exact (sieve_contra hsq hP1601 140 1240 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP47 8 21 (by omega) rfl (by norm_num)).elim
  · exact (sieve_contra hsq hP1601 100 1240 (by omega) rfl (by norm_num)).elim

/-- If a Fibonacci number `F_n` satisfies `(F_n : ℤ) = x * (x + 3)` for some integer `x : ℤ`, then
`2800 ∣ n`. -/
theorem dvd_2800_of_fib_eq_mul_add_three {n : ℕ} {x : ℤ}
    (h : (Nat.fib n : ℤ) = x * (x + 3)) : 2800 ∣ n := by
  apply dvd_2800_of_isSquare_four_mul_fib_add_nine
  refine ⟨2 * x + 3, ?_⟩
  rw [h]
  ring

/-- Congruence form of `Nat.dvd_2800_of_fib_eq_mul_add_three`: if `(F_n : ℤ) = x * (x + 3)` for
`x : ℤ`, then `n % 2800 = 0`. -/
theorem mod_2800_eq_zero_of_fib_eq_mul_add_three {n : ℕ} {x : ℤ}
    (h : (Nat.fib n : ℤ) = x * (x + 3)) : n % 2800 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_2800_of_fib_eq_mul_add_three h)

/-- Natural-number specialization: if `F_n = x * (x + 3)` for `n, x : ℕ`, then `n % 2800 = 0`. -/
theorem dvd_2800_of_fib_eq_mul_add_three_nat {n x : ℕ}
    (h : Nat.fib n = x * (x + 3)) : n % 2800 = 0 := by
  apply mod_2800_eq_zero_of_fib_eq_mul_add_three (x := (x : ℤ))
  exact_mod_cast h

/-! ### `7`-adic valuation of `F_m` when `8 ∣ m` -/

private lemma lehmerSeqInt_one_neg_one_eq_fib (n : ℕ) :
    lehmerSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lehmerSeqInt_add_two, Nat.fib_add_two, ih0, ih1]
    split_ifs <;> push_cast <;> ring

private lemma seven_dvd_lehmerSeqInt_eight : (7 : ℤ) ∣ lehmerSeqInt 1 (-1) 8 := by
  rw [lehmerSeqInt_one_neg_one_eq_fib]
  decide

private lemma padicValInt_seven_lehmerSeqInt_eight :
    padicValInt 7 (lehmerSeqInt 1 (-1) 8) = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf8 : lehmerSeqInt 1 (-1) 8 = (3 : ℤ) * ((7 : ℕ) : ℤ) := by
    rw [lehmerSeqInt_one_neg_one_eq_fib]
    decide
  rw [hf8, padicValInt.mul (by decide) (by decide),
    padicValInt.eq_zero_of_not_dvd (by decide), padicValInt.self (p := 7) (by decide), zero_add]

private lemma padicValInt_seven_lehmerSeqInt_pow_mul_eight :
    ∀ v : ℕ, padicValInt 7 (lehmerSeqInt 1 (-1) (7 ^ v * 8)) = v + 1
  | 0 => by simpa using padicValInt_seven_lehmerSeqInt_eight
  | v + 1 => by
    have h7 : Nat.Prime 7 := by decide
    have hd_pos : 1 ≤ 7 ^ v * 8 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    have hdvd : (7 : ℤ) ∣ lehmerSeqInt 1 (-1) (7 ^ v * 8) :=
      dvd_trans seven_dvd_lehmerSeqInt_eight
        (IsLehmerPair.lehmerSeqInt_dvd_of_dvd fibLehmerZeta fibLehmerEta
          (dvd_mul_left 8 (7 ^ v)))
    rw [show 7 ^ (v + 1) * 8 = 7 * (7 ^ v * 8) by ring,
      IsLehmerPair.padicValInt_lehmerSeqInt_prime_mul fibLehmerZeta fibLehmerEta h7
        (by decide) hd_pos hdvd,
      padicValInt_seven_lehmerSeqInt_pow_mul_eight v]

/-- **`7`-adic valuation of Fibonacci numbers at multiples of `8`**: for every `m > 0` with
`8 ∣ m`, `multiplicity 7 (Nat.fib m) = multiplicity 7 m + 1`. -/
theorem multiplicity_seven_fib_of_eight_dvd {m : ℕ} (hm0 : 0 < m) (hm8 : 8 ∣ m) :
    multiplicity 7 (Nat.fib m) = multiplicity 7 m + 1 := by
  have h7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨h7⟩
  obtain ⟨q, rfl⟩ := hm8
  have hq0 : q ≠ 0 := by omega
  obtain ⟨v, t, h7_ndvd_t, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0 7 (by decide)
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp at hq0
    · exact ht_pos
  have hcop : Nat.Coprime t 7 := (h7.coprime_iff_not_dvd.mpr h7_ndvd_t).symm
  have hd_pos : 1 ≤ 7 ^ v * 8 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have hdvd_base : (7 : ℤ) ∣ lehmerSeqInt 1 (-1) (7 ^ v * 8) :=
    dvd_trans seven_dvd_lehmerSeqInt_eight
      (IsLehmerPair.lehmerSeqInt_dvd_of_dvd fibLehmerZeta fibLehmerEta
        (dvd_mul_left 8 (7 ^ v)))
  have hval_fib : multiplicity 7 (Nat.fib (8 * (7 ^ v * t))) = v + 1 := by
    rw [← padicValInt.of_nat, ← lehmerSeqInt_one_neg_one_eq_fib,
      show 8 * (7 ^ v * t) = t * (7 ^ v * 8) by ring,
      IsLehmerPair.padicValInt_lehmerSeqInt_mul_of_coprime fibLehmerZeta fibLehmerEta
        h7 (by decide) hd_pos ht0 hcop hdvd_base,
      padicValInt_seven_lehmerSeqInt_pow_mul_eight]
  have h8t_ndvd : ¬ (7 : ℤ) ∣ ((8 * t : ℕ) : ℤ) := by
    intro hdvd_int
    have hdvd_nat : 7 ∣ 8 * t := Int.natCast_dvd_natCast.mp hdvd_int
    rcases h7.dvd_mul.mp hdvd_nat with h78 | h7t
    · exact absurd h78 (by decide)
    · exact h7_ndvd_t h7t
  have h8t_ne : ((8 * t : ℕ) : ℤ) ≠ 0 := by omega
  have h7pow_ne : (7 : ℤ) ^ v ≠ 0 := pow_ne_zero v (by decide)
  have hpow_val : ∀ k : ℕ, padicValInt 7 ((7 : ℤ) ^ k) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h7_val : padicValInt 7 (7 : ℤ) = 1 := padicValInt.self (p := 7) (by decide)
      rw [pow_succ, padicValInt.mul (pow_ne_zero k (by decide)) (by decide), ih, h7_val]
  have hval_m : multiplicity 7 (8 * (7 ^ v * t)) = v := by
    rw [← padicValInt.of_nat, show ((8 * (7 ^ v * t) : ℕ) : ℤ) =
        ((8 * t : ℕ) : ℤ) * (7 : ℤ) ^ v by push_cast; ring,
      padicValInt.mul h8t_ne h7pow_ne,
      padicValInt.eq_zero_of_not_dvd h8t_ndvd, zero_add, hpow_val]
  rw [hval_fib, hval_m]

/-- Extended `7`-adic valuation (`ℕ∞`-valued `emultiplicity`) of `Nat.fib m` for every `m : ℕ`
divisible by `8` (including `m = 0`): `emultiplicity 7 (Nat.fib m) = emultiplicity 7 m + 1`. -/
theorem emultiplicity_seven_fib_of_eight_dvd {m : ℕ} (hm8 : 8 ∣ m) :
    emultiplicity 7 (Nat.fib m) = emultiplicity 7 m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  · have hfm0 : 0 < Nat.fib m := Nat.fib_pos.mpr hm0
    have hfin_f : FiniteMultiplicity 7 (Nat.fib m) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, hfm0⟩
    have hfin_m : FiniteMultiplicity 7 m :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, hm0⟩
    rw [hfin_f.emultiplicity_eq_multiplicity, hfin_m.emultiplicity_eq_multiplicity,
      multiplicity_seven_fib_of_eight_dvd hm0 hm8, Nat.cast_add, Nat.cast_one]

end Nat

namespace Int

/-- Bilateral integer `7`-adic valuation formula for Fibonacci numbers: for every nonzero `m : ℤ`
with `8 ∣ m`, `padicValInt 7 (Int.fib m) = padicValInt 7 m + 1`. -/
theorem padicValInt_seven_fib_of_eight_dvd {m : ℤ} (hm0 : m ≠ 0) (hm8 : 8 ∣ m) :
    padicValInt 7 (Int.fib m) = padicValInt 7 m + 1 := by
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
  have hm8_nat : 8 ∣ m.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hm8)
  have hfib_abs : (Int.fib m).natAbs = Nat.fib m.natAbs := by
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · simp
    · rw [Int.fib_neg_natCast, Int.natAbs_mul, Int.natAbs_pow]
      simp
  change multiplicity 7 (Int.fib m).natAbs = multiplicity 7 m.natAbs + 1
  rw [hfib_abs]
  exact Nat.multiplicity_seven_fib_of_eight_dvd hm_pos hm8_nat

/-! ### Modulo-`7` Jacobi evaluation `(±8 * F_m + 9 * L_m | 7) = 1` for `16 ∣ m` -/

private lemma seven_dvd_fib_of_eight_dvd {k : ℤ} (hk : 8 ∣ k) : (7 : ℤ) ∣ Int.fib k := by
  have hf8 : (7 : ℤ) ∣ Int.fib 8 := by decide
  exact dvd_trans hf8 (Int.fib_dvd 8 k hk)

private lemma jacobiSym_lucas_seven_of_mod_sixteen_eq_zero {m : ℤ} (hm : m % 16 = 0) :
    jacobiSym (Int.lucas m) 7 = 1 := by
  set k : ℤ := 8 * (m / 16)
  have hm_eq : m = 2 * k := by omega
  have hk8 : (8 : ℤ) ∣ k := ⟨m / 16, rfl⟩
  have h7_fk : (7 : ℤ) ∣ Int.fib k := seven_dvd_fib_of_eight_dvd hk8
  have hk_even : Even k.natAbs := by
    have hev : Even k := ⟨4 * (m / 16), by dsimp [k]; ring⟩
    exact Int.natAbs_even.mpr hev
  have hnorm : Int.lucas k ^ 2 - 5 * Int.fib k ^ 2 = 4 := by
    rw [Int.lucas_sq_sub_five_mul_fib_sq, hk_even.neg_one_pow, mul_one]
  have hcop_lk : (Int.lucas k).gcd 7 = 1 := by
    have h7_prime : Nat.Prime 7 := by decide
    by_contra hne
    have hdvd7 : (Int.lucas k).gcd 7 ∣ 7 :=
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (Int.lucas k) (7 : ℤ))
    have hgcd_eq : (Int.lucas k).gcd 7 = 7 :=
      (Nat.dvd_prime h7_prime).mp hdvd7 |>.resolve_left hne
    have h7_lk : (7 : ℤ) ∣ Int.lucas k := by
      have h := Int.gcd_dvd_left (Int.lucas k) (7 : ℤ)
      rwa [hgcd_eq] at h
    have h7_4 : (7 : ℤ) ∣ 4 := by
      rw [← hnorm, sq, sq]
      exact dvd_sub (_root_.dvd_mul_of_dvd_left h7_lk _)
        (_root_.dvd_mul_of_dvd_right (_root_.dvd_mul_of_dvd_left h7_fk _) 5)
    exact absurd h7_4 (by decide)
  have hdouble := Int.two_mul_lucas_two_mul k
  have hmod2 : (2 * Int.lucas m) % 7 = (Int.lucas k ^ 2) % 7 := by
    rw [hm_eq, hdouble]
    obtain ⟨c, hc⟩ := h7_fk
    rw [hc, show 5 * (7 * c) ^ 2 + Int.lucas k ^ 2 = Int.lucas k ^ 2 + 7 * (35 * c ^ 2) by ring,
      Int.add_mul_emod_self_left]
  have hj2 : jacobiSym (2 * Int.lucas m) 7 = 1 := by
    rw [jacobiSym.mod_left' hmod2, jacobiSym.sq_one' hcop_lk]
  rw [jacobiSym.mul_left, show jacobiSym 2 7 = 1 by norm_num, one_mul] at hj2
  exact hj2

/-- For every integer `m : ℤ` with `m % 16 = 0`, `jacobiSym (8 * fib m + 9 * lucas m) 7 = 1`. -/
theorem jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven {m : ℤ} (hm : m % 16 = 0) :
    jacobiSym (8 * Int.fib m + 9 * Int.lucas m) 7 = 1 := by
  have hm8 : (8 : ℤ) ∣ m := by omega
  obtain ⟨c, hc⟩ := seven_dvd_fib_of_eight_dvd hm8
  have hmod : (8 * Int.fib m + 9 * Int.lucas m) % 7 = (9 * Int.lucas m) % 7 := by
    rw [hc, show 8 * (7 * c) + 9 * Int.lucas m = 9 * Int.lucas m + 7 * (8 * c) by ring,
      Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, show jacobiSym 9 7 = 1 by norm_num,
    jacobiSym_lucas_seven_of_mod_sixteen_eq_zero hm, mul_one]

/-- For every integer `m : ℤ` with `m % 16 = 0`, `jacobiSym (-8 * fib m + 9 * lucas m) 7 = 1`. -/
theorem jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven {m : ℤ} (hm : m % 16 = 0) :
    jacobiSym (-8 * Int.fib m + 9 * Int.lucas m) 7 = 1 := by
  have hm8 : (8 : ℤ) ∣ m := by omega
  obtain ⟨c, hc⟩ := seven_dvd_fib_of_eight_dvd hm8
  have hmod : (-8 * Int.fib m + 9 * Int.lucas m) % 7 = (9 * Int.lucas m) % 7 := by
    rw [hc, show -8 * (7 * c) + 9 * Int.lucas m = 9 * Int.lucas m + 7 * (-8 * c) by ring,
      Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, show jacobiSym 9 7 = 1 by norm_num,
    jacobiSym_lucas_seven_of_mod_sixteen_eq_zero hm, mul_one]

end Int

namespace Nat

/-- For every natural number `m : ℕ` with `m % 16 = 0`,
`jacobiSym (8 * F_m + 9 * L_m) 7 = 1`. -/
theorem jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven {m : ℕ} (hm : m % 16 = 0) :
    jacobiSym (8 * (Nat.fib m : ℤ) + 9 * (Nat.lucas m : ℤ)) 7 = 1 := by
  have hm_int : (m : ℤ) % 16 = 0 := by omega
  simpa [Int.lucas_natCast] using Int.jacobiSym_eight_mul_fib_add_nine_mul_lucas_seven hm_int

/-- For every natural number `m : ℕ` with `m % 16 = 0`,
`jacobiSym (-8 * F_m + 9 * L_m) 7 = 1`. -/
theorem jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven {m : ℕ} (hm : m % 16 = 0) :
    jacobiSym (-8 * (Nat.fib m : ℤ) + 9 * (Nat.lucas m : ℤ)) 7 = 1 := by
  have hm_int : (m : ℤ) % 16 = 0 := by omega
  simpa [Int.lucas_natCast] using Int.jacobiSym_neg_eight_mul_fib_add_nine_mul_lucas_seven hm_int

end Nat

end Papers.arxiv_2203_11755
