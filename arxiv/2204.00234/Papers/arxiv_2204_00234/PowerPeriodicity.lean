module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat and Joan-C. Lario,
   "Periodicity of power Fibonacci sequences modulus a Fibonacci number", arXiv:2204.00234 (v1),
   https://arxiv.org/abs/2204.00234v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00234.Defs

import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor
import Papers.arxiv_2204_00234.LinearResidues
import Papers.arxiv_2204_00234.SquareResidues

/-!
# Power Fibonacci Sequences Modulo a Fibonacci Number: General Exponent Periodicity

Formalization of Section 4 (`\label{s e=e}`, lines 421–601) of Josep M. Brunat and Joan-C. Lario,
*Periodicity of power Fibonacci sequences modulus a Fibonacci number* (`arXiv:2204.00234v1`,
`main.tex`).

## Main declarations

- **Special modulus $j = 6$ ($F_6 = 8$)**:
  - `fibPowMod_six_three_eq`, `fibPowMod_six_four_eq`,
    `fibPowMod_six_odd_ge_three_eq`, `fibPowMod_six_even_ge_four_eq`: explicit periodic
    blocks for $\mathcal{F}^e(F_6)$.
  - `fibMinPeriod_six_of_odd`, `fibMinPeriod_six_of_even_ge_four`,
    `fibMinPeriod_six_cases`: $\pi(F_6, e) = 12$ for odd $e \ge 1$, $\pi(F_6, 2) = 6$, and
    $\pi(F_6, e) = 3$ for even $e \ge 4$.
- **Carmichael's primitive divisor theorem for Fibonacci numbers**:
  - `carmichael_thm_six_counterexample`: witness at $j = 6$ showing that $F_6 = 8 = 2^3$ has
    sole prime factor $2 \mid F_3 = 2$.
  - `fib_carmichael_primitive_divisor`: for $j \ge 3$ with $j \ne 6$ and $j \ne 12$, there
    exists a prime $p \mid F_j$ such that $p \nmid F_i$ for all $1 \le i < j$.
- **Positions of $0$ in $\mathcal{F}^e(F_j)$ for $4 \le j \ne 6$**:
  - `fib_pow_dvd_iff_dvd`, `fibPowMod_eq_zero_iff`: $F_j \mid F_i^e$ (equivalently
    $\rho_i(F_j, e) = 0$) holds if and only if $j \mid i$.
  - `dvd_fibMinPeriod_of_four_le_ne_six`: $j \mid \pi(F_j, e)$ whenever $4 \le j \ne 6$ and
    $e \ge 1$.
- **General minimum period classification**:
  - `fibMinPeriod_of_even_of_even`, `fibMinPeriod_of_even_of_odd`,
    `fibMinPeriod_of_odd_of_four_dvd`, `fibMinPeriod_of_odd_of_mod_four_eq_two`,
    `fibMinPeriod_of_odd_of_odd`, `fibMinPeriod_of_four_le_ne_six`: exact minimum period
    $\pi(F_j, e)$ for all $j \ge 4$, $j \ne 6$, and $e \ge 1$.
  - `fibMinPeriod_classification`, `powerPeriodicity_intended_domain_witnesses`: unified
    classification across all $j \ge 0$ and $e \ge 1$, together with explicit witnesses in every
    regime.

## Source correspondence

Corresponds to Section 4 (`\label{s e=e}`, lines 421–601) of
`main.tex`:
- `\label{j=6}` (lines 426–460): `fibPowMod_six_three_eq`, `fibPowMod_six_four_eq`,
  `fibPowMod_six_odd_ge_three_eq`, `fibPowMod_six_even_ge_four_eq`,
  `fibMinPeriod_six_of_odd`, `fibMinPeriod_six_of_even_ge_four`,
  `fibMinPeriod_six_cases`.
- `\label{Carmichael}` (lines 464–467): `carmichael_thm_six_counterexample`,
  `fib_carmichael_primitive_divisor`.
- `\label{pos0, e>2}` (lines 469–500): `fib_pow_dvd_iff_dvd`, `fibPowMod_eq_zero_iff`,
  `dvd_fibMinPeriod_of_four_le_ne_six`.
- `\label{main}` (lines 502–601): `fibMinPeriod_of_even_of_even`,
  `fibMinPeriod_of_even_of_odd`, `fibMinPeriod_of_odd_of_four_dvd`,
  `fibMinPeriod_of_odd_of_mod_four_eq_two`, `fibMinPeriod_of_odd_of_odd`,
  `fibMinPeriod_of_four_le_ne_six`, `fibMinPeriod_classification`,
  `powerPeriodicity_intended_domain_witnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00234

/-! ### Special modulus `j = 6` (`F_6 = 8`) -/

/-- Explicit periodic residue table for `j = 6` and `e = 3`:
`[0, 1, 1, 0, 3, 5, 0, 5, 5, 0, 7, 1]`. -/
theorem fibPowMod_six_three_eq (i : ℕ) :
    fibPowMod 6 3 i = [0, 1, 1, 0, 3, 5, 0, 5, 5, 0, 7, 1].getD (i % 12) 0 := by
  have hper1 : Function.Periodic (fibPowMod 6 1) 12 :=
    periodic_fibPowMod_one_of_even (by decide) (by decide)
  have hper3 : Function.Periodic (fibPowMod 6 3) 12 := by
    simpa using periodic_fibPowMod_mul_exp (q := 3) hper1
  rw [← hper3.map_mod_nat i]
  have hlt : i % 12 < 12 := Nat.mod_lt i (by decide)
  generalize i % 12 = r at hlt ⊢
  interval_cases r <;> decide

/-- Explicit periodic residue table for `j = 6` and `e = 4`:
`[0, 1, 1]`. -/
theorem fibPowMod_six_four_eq (i : ℕ) :
    fibPowMod 6 4 i = [0, 1, 1].getD (i % 3) 0 := by
  have hper2 : Function.Periodic (fibPowMod 6 2) 6 := by
    have h6 := periodic_fibPowMod (j := 6) (by decide) 2
    rwa [fibMinPeriod_six_two] at h6
  have hper4_6 : Function.Periodic (fibPowMod 6 4) 6 := by
    simpa using periodic_fibPowMod_mul_exp (q := 2) hper2
  have hper4 : Function.Periodic (fibPowMod 6 4) 3 := by
    intro k
    have hk := hper4_6.map_mod_nat k
    have hk3 := hper4_6.map_mod_nat (k + 3)
    rw [← hk3, ← hk]
    have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
    have hmod_add : (k + 3) % 6 = (k % 6 + 3) % 6 := Nat.add_mod k 3 6
    rw [hmod_add]
    generalize k % 6 = r at hlt ⊢
    interval_cases r <;> decide
  rw [← hper4.map_mod_nat i]
  have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
  generalize i % 3 = r at hlt ⊢
  interval_cases r <;> decide

/-- For every `α ≥ 1`, `fibPowMod 6 (4 * α) i = [0, 1, 1].getD (i % 3) 0`. -/
private lemma fibPowMod_six_four_mul_eq {α : ℕ} (hα : 1 ≤ α) (i : ℕ) :
    fibPowMod 6 (4 * α) i = [0, 1, 1].getD (i % 3) 0 := by
  rw [← fibPowMod_mul_exp 6 4 α i, fibPowMod_six_four_eq i]
  have hfib6 : Nat.fib 6 = 8 := by decide
  rw [hfib6]
  have hlt : i % 3 < 3 := Nat.mod_lt i (by decide)
  generalize i % 3 = r at hlt ⊢
  interval_cases r
  · change 0 ^ α % 8 = 0
    rw [Nat.zero_pow (by omega)]
  · change 1 ^ α % 8 = 1
    simp
  · change 1 ^ α % 8 = 1
    simp

/-- For every odd exponent `e ≥ 3`, `fibPowMod 6 e` has periodic block
`[0, 1, 1, 0, 3, 5, 0, 5, 5, 0, 7, 1]`. -/
theorem fibPowMod_six_odd_ge_three_eq {e : ℕ} (he : 3 ≤ e) (heo : Odd e) (i : ℕ) :
    fibPowMod 6 e i = [0, 1, 1, 0, 3, 5, 0, 5, 5, 0, 7, 1].getD (i % 12) 0 := by
  obtain ⟨m, rfl⟩ := heo
  have hm1 : 1 ≤ m := by omega
  rcases Nat.even_or_odd m with ⟨α, rfl⟩ | ⟨α, rfl⟩
  · have hα1 : 1 ≤ α := by omega
    have he_eq : 2 * (α + α) + 1 = 4 * α + 1 := by omega
    rw [he_eq, ← fibPowMod_add_exp 6 (4 * α) 1 i, fibPowMod_six_four_mul_eq hα1 i,
      fibPowMod_six_one_eq i]
    have hfib6 : Nat.fib 6 = 8 := by decide
    have hmod3 : i % 3 = (i % 12) % 3 := (Nat.mod_mod_of_dvd i (by decide : 3 ∣ 12)).symm
    rw [hfib6, hmod3]
    have hlt : i % 12 < 12 := Nat.mod_lt i (by decide)
    generalize i % 12 = r at hlt ⊢
    interval_cases r <;> decide
  · rcases Nat.eq_zero_or_pos α with rfl | hα1
    · exact fibPowMod_six_three_eq i
    · have he_eq : 2 * (2 * α + 1) + 1 = 4 * α + 3 := by omega
      rw [he_eq, ← fibPowMod_add_exp 6 (4 * α) 3 i, fibPowMod_six_four_mul_eq hα1 i,
        fibPowMod_six_three_eq i]
      have hfib6 : Nat.fib 6 = 8 := by decide
      have hmod3 : i % 3 = (i % 12) % 3 := (Nat.mod_mod_of_dvd i (by decide : 3 ∣ 12)).symm
      rw [hfib6, hmod3]
      have hlt : i % 12 < 12 := Nat.mod_lt i (by decide)
      generalize i % 12 = r at hlt ⊢
      interval_cases r <;> decide

/-- For every even exponent `e ≥ 4`, `fibPowMod 6 e` has periodic block `[0, 1, 1]`. -/
theorem fibPowMod_six_even_ge_four_eq {e : ℕ} (he : 4 ≤ e) (hee : Even e) (i : ℕ) :
    fibPowMod 6 e i = [0, 1, 1].getD (i % 3) 0 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hee
  have hm2 : 2 ≤ m := by omega
  rcases Nat.even_or_odd m with ⟨α, rfl⟩ | ⟨α, rfl⟩
  · have hα1 : 1 ≤ α := by omega
    have he_eq : 2 * (α + α) = 4 * α := by omega
    rw [he_eq]
    exact fibPowMod_six_four_mul_eq hα1 i
  · have hα1 : 1 ≤ α := by omega
    have he_eq : 2 * (2 * α + 1) = 4 * α + 2 := by omega
    rw [he_eq, ← fibPowMod_add_exp 6 (4 * α) 2 i, fibPowMod_six_four_mul_eq hα1 i,
      fibPowMod_six_two_eq i]
    have hfib6 : Nat.fib 6 = 8 := by decide
    have hmod3 : i % 3 = (i % 6) % 3 := (Nat.mod_mod_of_dvd i (by decide : 3 ∣ 6)).symm
    rw [hfib6, hmod3]
    have hlt : i % 6 < 6 := Nat.mod_lt i (by decide)
    generalize i % 6 = r at hlt ⊢
    interval_cases r <;> decide

/-- For every odd integer `e ≥ 1`, the minimum period `fibMinPeriod 6 e` equals `12`. -/
theorem fibMinPeriod_six_of_odd {e : ℕ} (he : 1 ≤ e) (heo : Odd e) :
    fibMinPeriod 6 e = 12 := by
  rcases eq_or_ne e 1 with rfl | hne1
  · exact fibMinPeriod_six_one
  · have he3 : 3 ≤ e := by
      obtain ⟨k, rfl⟩ := heo
      omega
    refine fibMinPeriod_eq_of_periodic_of_forall_dvd (by decide) ?_ ?_
    · intro i
      rw [fibPowMod_six_odd_ge_three_eq he3 heo (i + 12), fibPowMod_six_odd_ge_three_eq he3 heo i,
        Nat.add_mod_right]
    · intro d hdvd hd1 hdlt hper
      have hval4 := hper 4
      rw [fibPowMod_six_odd_ge_three_eq he3 heo (4 + d),
        fibPowMod_six_odd_ge_three_eq he3 heo 4] at hval4
      interval_cases d <;>
        first
        | exact absurd hdvd (by decide)
        | exact absurd hval4 (by decide)

/-- For every even integer `e ≥ 4`, the minimum period `fibMinPeriod 6 e` equals `3`. -/
theorem fibMinPeriod_six_of_even_ge_four {e : ℕ} (he : 4 ≤ e) (hee : Even e) :
    fibMinPeriod 6 e = 3 := by
  rw [fibMinPeriod_eq_iff (by decide)]
  refine ⟨?_, ?_⟩
  · intro i
    rw [fibPowMod_six_even_ge_four_eq he hee (i + 3), fibPowMod_six_even_ge_four_eq he hee i,
      Nat.add_mod_right]
  · intro d hd1 hdlt hper
    interval_cases d
    · have h0 := hper 0
      rw [fibPowMod_six_even_ge_four_eq he hee 1, fibPowMod_six_even_ge_four_eq he hee 0] at h0
      exact absurd h0 (by decide)
    · have h1 := hper 1
      rw [fibPowMod_six_even_ge_four_eq he hee 3, fibPowMod_six_even_ge_four_eq he hee 1] at h1
      exact absurd h1 (by decide)

/-- Complete period summary at `j = 6` for `1 ≤ e`: `fibMinPeriod 6 e = 12` for odd `e`,
`fibMinPeriod 6 2 = 6`, and `fibMinPeriod 6 e = 3` for even `e ≥ 4`. -/
theorem fibMinPeriod_six_cases {e : ℕ} (he : 1 ≤ e) :
    (Odd e → fibMinPeriod 6 e = 12) ∧
      fibMinPeriod 6 2 = 6 ∧
      (4 ≤ e → Even e → fibMinPeriod 6 e = 3) :=
  ⟨fibMinPeriod_six_of_odd he, fibMinPeriod_six_two, fibMinPeriod_six_of_even_ge_four⟩

/-! ### Carmichael's theorem for Fibonacci numbers and `j = 6` exception -/

/-- At `j = 6`, we have `3 ≤ 6` and `6 ≠ 12`, yet `Nat.fib 6 = 8` has no prime divisor failing to
divide `Nat.fib i` for all `1 ≤ i < 6` (since `2 ∣ Nat.fib 3 = 2`). -/
theorem carmichael_thm_six_counterexample :
    3 ≤ 6 ∧ 6 ≠ 12 ∧
      ¬ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib 6 ∧ ∀ i : ℕ, 1 ≤ i → i < 6 → ¬ p ∣ Nat.fib i :=
  ⟨by decide, by decide, Nat.not_exists_prime_dvd_fib_six⟩

/-- Carmichael's primitive prime divisor theorem for Fibonacci numbers: for every integer `j ≥ 3`
with `j ≠ 6` and `j ≠ 12`, there exists a prime `p` such that `p ∣ Nat.fib j` and `¬ p ∣ Nat.fib i`
for all `1 ≤ i < j`. -/
theorem fib_carmichael_primitive_divisor {j : ℕ} (hj : 3 ≤ j) (hj6 : j ≠ 6) (hj12 : j ≠ 12) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib j ∧ ∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ Nat.fib i :=
  Nat.exists_prime_dvd_fib_and_forall_lt_not_dvd hj hj6 hj12

/-! ### Positions of `0` in `fibPowMod j e` (`4 ≤ j ≠ 6`) -/

/-- For `1 ≤ r < j` with `4 ≤ j` and `j ≠ 6`, `Nat.fib j` does not divide `Nat.fib r ^ e`. -/
private lemma not_fib_dvd_pow_of_lt {j r : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (hr1 : 1 ≤ r)
    (hrj : r < j) (e : ℕ) : ¬ Nat.fib j ∣ Nat.fib r ^ e := by
  by_cases hj12 : j = 12
  · subst hj12
    intro hdvd
    have h144 : 144 ∣ Nat.fib r ^ e := by simpa [show Nat.fib 12 = 144 by decide] using hdvd
    have h2_dvd : 2 ∣ Nat.fib r ^ e := dvd_trans (by decide : 2 ∣ 144) h144
    have h3_dvd : 3 ∣ Nat.fib r ^ e := dvd_trans (by decide : 3 ∣ 144) h144
    have h2 : 2 ∣ Nat.fib r := Nat.prime_two.dvd_of_dvd_pow h2_dvd
    have h3 : 3 ∣ Nat.fib r := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_dvd
    interval_cases r <;>
      first
      | exact absurd h2 (by decide)
      | exact absurd h3 (by decide)
  · obtain ⟨p, hp, hpj, hnot⟩ := fib_carmichael_primitive_divisor (by omega) hj6 hj12
    intro hdvd
    exact hnot r hr1 hrj (hp.dvd_of_dvd_pow (dvd_trans hpj hdvd))

/-- For `4 ≤ j ≠ 6` and `1 ≤ e`, `Nat.fib j ∣ Nat.fib i ^ e` holds if and only if `j ∣ i`. -/
theorem fib_pow_dvd_iff_dvd {j e i : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e) :
    Nat.fib j ∣ Nat.fib i ^ e ↔ j ∣ i := by
  constructor
  · intro hdvd
    by_contra hndvd
    set q : ℕ := i / j
    set r : ℕ := i % j
    have hr0 : r ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hrj : r < j := Nat.mod_lt i (by omega)
    have hi_eq : q * j + r = i := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i j
    rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
    · have hir : i = r := by
        rw [hq0, zero_mul, zero_add] at hi_eq
        exact hi_eq.symm
      rw [hir] at hdvd
      exact not_fib_dvd_pow_of_lt hj hj6 hr1 hrj e hdvd
    · have hqj_pos : 1 ≤ q * j := Nat.mul_pos hq_pos (by omega)
      have hrec : Nat.fib i =
          Nat.fib (q * j - 1) * Nat.fib r + Nat.fib (q * j) * Nat.fib (r + 1) := by
        rw [← hi_eq]
        exact fib_add_eq_pred_mul_add_mul_succ hqj_pos r
      have hdvd_qj : Nat.fib j ∣ Nat.fib (q * j) := Nat.fib_dvd j (q * j) (dvd_mul_left j q)
      have hmod : Nat.fib i ≡ Nat.fib (q * j - 1) * Nat.fib r [MOD Nat.fib j] := by
        rw [hrec]
        have h0 : Nat.fib (q * j) * Nat.fib (r + 1) ≡ 0 [MOD Nat.fib j] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd_qj _)
        simpa using h0.add_left (Nat.fib (q * j - 1) * Nat.fib r)
      have hmod_pow :
          Nat.fib i ^ e ≡ (Nat.fib (q * j - 1) ^ e) * (Nat.fib r ^ e) [MOD Nat.fib j] := by
        simpa [mul_pow] using hmod.pow e
      have hzero : (Nat.fib (q * j - 1) ^ e) * (Nat.fib r ^ e) ≡ 0 [MOD Nat.fib j] :=
        hmod_pow.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)
      have hdvd_prod : Nat.fib j ∣ (Nat.fib (q * j - 1) ^ e) * (Nat.fib r ^ e) :=
        Nat.modEq_zero_iff_dvd.mp hzero
      have hcop_idx : Nat.Coprime (q * j - 1) j := by
        have h1 : (q * j - 1) + 1 = q * j := by omega
        have hcop1 : Nat.Coprime (q * j - 1) (q * j) := by
          rw [← h1]
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        exact hcop1.coprime_dvd_right (dvd_mul_left j q)
      have hcop_fib : Nat.Coprime (Nat.fib j) (Nat.fib (q * j - 1)) := by
        rw [Nat.Coprime, ← Nat.fib_gcd, Nat.gcd_comm, hcop_idx.gcd_eq_one, Nat.fib_one]
      have hcop_pow : Nat.Coprime (Nat.fib j) (Nat.fib (q * j - 1) ^ e) := hcop_fib.pow_right e
      have hdvd_r : Nat.fib j ∣ Nat.fib r ^ e := hcop_pow.dvd_of_dvd_mul_left hdvd_prod
      exact not_fib_dvd_pow_of_lt hj hj6 hr1 hrj e hdvd_r
  · intro hdvd
    exact dvd_pow (Nat.fib_dvd j i hdvd) (by omega)

/-- For `4 ≤ j ≠ 6` and `1 ≤ e`, `fibPowMod j e i = 0` holds if and only if `j ∣ i`. -/
theorem fibPowMod_eq_zero_iff {j e i : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e) :
    fibPowMod j e i = 0 ↔ j ∣ i := by
  rw [fibPowMod_def, ← Nat.dvd_iff_mod_eq_zero]
  exact fib_pow_dvd_iff_dvd hj hj6 he

/-- For `4 ≤ j ≠ 6` and `1 ≤ e`, `j` divides the minimum period `fibMinPeriod j e`. -/
theorem dvd_fibMinPeriod_of_four_le_ne_six {j : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) {e : ℕ}
    (he : 1 ≤ e) : j ∣ fibMinPeriod j e := by
  have hper := periodic_fibPowMod (j := j) (by omega) e
  have h0 := hper 0
  rw [zero_add, fibPowMod_zero_index j he] at h0
  exact (fibPowMod_eq_zero_iff hj hj6 he).mp h0

/-! ### General minimum period theorem (`4 ≤ j ≠ 6`) -/

/-- For even `j ≥ 4` with `j ≠ 6` and even `e ≥ 1`, `fibMinPeriod j e = j`. -/
theorem fibMinPeriod_of_even_of_even {j e : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e)
    (hje : Even j) (hee : Even e) : fibMinPeriod j e = j := by
  obtain ⟨α, rfl⟩ := even_iff_two_dvd.mp hee
  have hdvd1 : j ∣ fibMinPeriod j (2 * α) := dvd_fibMinPeriod_of_four_le_ne_six hj hj6 he
  have hdvd2 : fibMinPeriod j (2 * α) ∣ j := by
    have h := fibMinPeriod_mul_exp_dvd j 2 α
    rwa [Nat.mul_comm α 2, fibMinPeriod_two_of_even hj hje] at h
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Helper: if `j ∣ d`, `1 ≤ d`, and `d < 2 * j`, then `d = j`. -/
private lemma eq_self_of_dvd_of_lt_two_mul {j d : ℕ} (hdvd : j ∣ d) (hd1 : 1 ≤ d)
    (hdlt : d < 2 * j) : d = j := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · exfalso
      have hge : 2 * j ≤ j * (k + 1 + 1) := by
        rw [Nat.mul_comm 2 j]
        exact Nat.mul_le_mul_left j (by omega)
      omega
  rw [hk1, mul_one]

/-- For even `j ≥ 4` with `j ≠ 6` and odd `e ≥ 1`, `fibMinPeriod j e = 2 * j`. -/
theorem fibMinPeriod_of_even_of_odd {j e : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e)
    (hje : Even j) (heo : Odd e) : fibMinPeriod j e = 2 * j := by
  have hj_dvd : j ∣ fibMinPeriod j e := dvd_fibMinPeriod_of_four_le_ne_six hj hj6 he
  obtain ⟨α, rfl⟩ := heo
  have hper_1 : Function.Periodic (fibPowMod j 1) (2 * j) :=
    periodic_fibPowMod_one_of_even hj hje
  have hper_e : Function.Periodic (fibPowMod j (2 * α + 1)) (2 * j) := by
    simpa using periodic_fibPowMod_mul_exp (q := 2 * α + 1) hper_1
  have hdvd_2j : fibMinPeriod j (2 * α + 1) ∣ 2 * j := fibMinPeriod_dvd_of_periodic hper_e
  have hpos : 1 ≤ fibMinPeriod j (2 * α + 1) := fibMinPeriod_pos (by omega) (2 * α + 1)
  have hle : fibMinPeriod j (2 * α + 1) ≤ 2 * j := Nat.le_of_dvd (by omega) hdvd_2j
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hmin_eq_j : fibMinPeriod j (2 * α + 1) = j :=
      eq_self_of_dvd_of_lt_two_mul hj_dvd hpos hlt
    have hper_j : Function.Periodic (fibPowMod j (2 * α + 1)) j := by
      have hp := periodic_fibPowMod (j := j) (by omega) (2 * α + 1)
      rwa [hmin_eq_j] at hp
    have h1 := hper_j 1
    rw [Nat.add_comm 1 j] at h1
    have hrhs : fibPowMod j (2 * α + 1) 1 = 1 := by
      have hfib_gt : 1 < Nat.fib j := by
        calc
          1 < Nat.fib 4 := by decide
          _ ≤ Nat.fib j := Nat.fib_mono hj
      rw [fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt hfib_gt]
    have hlhs : fibPowMod j (2 * α + 1) (j + 1) = Nat.fib (j - 1) := by
      rcases Nat.eq_zero_or_pos α with rfl | hα_pos
      · simpa using fibPowMod_one_succ_of_even hj hje
      · have hper_2a : Function.Periodic (fibPowMod j (2 * α)) j := by
          have hmin2a := fibMinPeriod_of_even_of_even hj hj6 (by omega) hje (even_two_mul α)
          have h := periodic_fibPowMod (j := j) (by omega) (2 * α)
          rwa [hmin2a] at h
        have h2a_j1 : fibPowMod j (2 * α) (j + 1) = 1 := by
          have hp := hper_2a 1
          rw [Nat.add_comm 1 j] at hp
          rw [hp]
          have hfib_gt : 1 < Nat.fib j := by
            calc
              1 < Nat.fib 4 := by decide
              _ ≤ Nat.fib j := Nat.fib_mono hj
          rw [fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt hfib_gt]
        rw [← fibPowMod_add_exp j (2 * α) 1 (j + 1), h2a_j1, one_mul,
          fibPowMod_one_succ_of_even hj hje]
        exact Nat.mod_eq_of_lt ((Nat.fib_lt_fib (by omega)).mpr (by omega))
    rw [hlhs, hrhs] at h1
    have hgt1 : 1 < Nat.fib (j - 1) := by
      calc
        1 < Nat.fib 3 := by decide
        _ ≤ Nat.fib (j - 1) := Nat.fib_mono (by omega)
    omega
  · exact heq

/-- For odd `j ≥ 4`, `fibPowMod j 4` is periodic with period `j`. -/
private lemma periodic_fibPowMod_four_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    Function.Periodic (fibPowMod j 4) j := by
  obtain ⟨t, rfl⟩ := hjo
  have ht2 : 2 ≤ t := by omega
  have hfib_pos : 0 < Nat.fib (2 * t + 1) := Nat.fib_pos.mpr (by omega)
  have h_mid : fibPowMod (2 * t + 1) 4 (t + 1) = fibPowMod (2 * t + 1) 4 t := by
    have hsum : Nat.fib (2 * t + 1) = Nat.fib (t + 1) ^ 2 + Nat.fib t ^ 2 :=
      Nat.fib_two_mul_add_one t
    have hlt1 : Nat.fib (t + 1) ^ 2 < Nat.fib (2 * t + 1) :=
      fib_succ_sq_lt_fib_two_mul_add_one ht2
    have hsub : Nat.fib (t + 1) ^ 2 = Nat.fib (2 * t + 1) - Nat.fib t ^ 2 := by omega
    have hlt0 : Nat.fib t ^ 2 < Nat.fib (2 * t + 1) := by
      have hpos_t1 : 0 < Nat.fib (t + 1) ^ 2 := pow_pos (Nat.fib_pos.mpr (by omega)) 2
      omega
    have hsq_mod :
        (Nat.fib (2 * t + 1) - Nat.fib t ^ 2) ^ 2 ≡
          (Nat.fib t ^ 2) ^ 2 [MOD Nat.fib (2 * t + 1)] := by
      rw [Nat.modEq_iff_dvd]
      push_cast [Nat.cast_sub hlt0.le]
      refine ⟨2 * (Nat.fib t : ℤ) ^ 2 - (Nat.fib (2 * t + 1) : ℤ), ?_⟩
      ring
    rw [← fibPowMod_mul_exp (2 * t + 1) 2 2 (t + 1), ← fibPowMod_mul_exp (2 * t + 1) 2 2 t]
    rw [fibPowMod_two_two_mul_add_one_le ht2 le_rfl,
      fibPowMod_two_two_mul_add_one_le ht2 (by omega), hsub]
    exact hsq_mod
  have h_symm : ∀ i : ℕ, i < 2 * t + 1 →
      fibPowMod (2 * t + 1) 4 i = fibPowMod (2 * t + 1) 4 (2 * t + 1 - i) := by
    have h_upper : ∀ k : ℕ, t + 2 ≤ k → k < 2 * t + 1 →
        fibPowMod (2 * t + 1) 4 k = fibPowMod (2 * t + 1) 4 (2 * t + 1 - k) := by
      intro k hk_lo hk_hi
      rw [← fibPowMod_mul_exp (2 * t + 1) 2 2 k,
        ← fibPowMod_mul_exp (2 * t + 1) 2 2 (2 * t + 1 - k)]
      rw [fibPowMod_two_two_mul_add_one_mid ht2 hk_lo hk_hi,
        fibPowMod_two_two_mul_add_one_le ht2 (by omega)]
      have hsq_lt : Nat.fib (2 * t + 1 - k) ^ 2 < Nat.fib (2 * t + 1) := by
        calc
          Nat.fib (2 * t + 1 - k) ^ 2 ≤ Nat.fib (t + 1) ^ 2 :=
            Nat.pow_le_pow_left (Nat.fib_mono (by omega)) 2
          _ < Nat.fib (2 * t + 1) := fib_succ_sq_lt_fib_two_mul_add_one ht2
      have hmod :
          (Nat.fib (2 * t + 1) - Nat.fib (2 * t + 1 - k) ^ 2) ^ 2 ≡
            (Nat.fib (2 * t + 1 - k) ^ 2) ^ 2 [MOD Nat.fib (2 * t + 1)] := by
        rw [Nat.modEq_iff_dvd]
        push_cast [Nat.cast_sub hsq_lt.le]
        refine ⟨2 * (Nat.fib (2 * t + 1 - k) : ℤ) ^ 2 - (Nat.fib (2 * t + 1) : ℤ), ?_⟩
        ring
      exact hmod
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp only [Nat.sub_zero, fibPowMod_zero_index _ (by decide : 1 ≤ 4)]
      rw [← fibPowMod_mul_exp (2 * t + 1) 2 2 (2 * t + 1),
        fibPowMod_two_of_odd_eq (by omega) ⟨t, rfl⟩]
      simp
    · by_cases h1 : t + 2 ≤ i
      · exact h_upper i h1 hi
      · by_cases h2 : i = t + 1
        · subst i
          rw [show 2 * t + 1 - (t + 1) = t by omega]
          exact h_mid
        · by_cases h3 : i = t
          · subst i
            rw [show 2 * t + 1 - t = t + 1 by omega]
            exact h_mid.symm
          · have hi_le : i ≤ t - 1 := by omega
            have hk_lo : t + 2 ≤ 2 * t + 1 - i := by omega
            have hk_hi : 2 * t + 1 - i < 2 * t + 1 := by omega
            have h := h_upper (2 * t + 1 - i) hk_lo hk_hi
            rw [show 2 * t + 1 - (2 * t + 1 - i) = i by omega] at h
            exact h.symm
  have hper_2j : Function.Periodic (fibPowMod (2 * t + 1) 4) (2 * (2 * t + 1)) := by
    have h2 : Function.Periodic (fibPowMod (2 * t + 1) 2) (2 * (2 * t + 1)) := by
      have hp := periodic_fibPowMod (j := 2 * t + 1) (by omega) 2
      rwa [fibMinPeriod_two_of_odd (by omega) ⟨t, rfl⟩] at hp
    simpa using periodic_fibPowMod_mul_exp (q := 2) h2
  have h_base : ∀ r : ℕ, r < 2 * t + 1 →
      fibPowMod (2 * t + 1) 4 (r + (2 * t + 1)) = fibPowMod (2 * t + 1) 4 r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [zero_add, fibPowMod_zero_index _ (by decide : 1 ≤ 4),
        ← fibPowMod_mul_exp (2 * t + 1) 2 2 (2 * t + 1),
        fibPowMod_two_of_odd_eq (by omega) ⟨t, rfl⟩]
      simp
    · rw [← fibPowMod_mul_exp (2 * t + 1) 2 2 (r + (2 * t + 1))]
      rw [fibPowMod_two_of_odd_refl (by omega) ⟨t, rfl⟩ (by omega) (by omega)]
      rw [fibPowMod_mul_exp (2 * t + 1) 2 2 (2 * (2 * t + 1) - (r + (2 * t + 1)))]
      rw [show 2 * (2 * t + 1) - (r + (2 * t + 1)) = 2 * t + 1 - r by omega]
      exact (h_symm r hr).symm
  intro i
  set J : ℕ := 2 * t + 1
  have h2J : 2 * J > 0 := by omega
  rw [← hper_2j.map_mod_nat (i + J), ← hper_2j.map_mod_nat i]
  set m : ℕ := i % (2 * J)
  have hm_lt : m < 2 * J := Nat.mod_lt i h2J
  have hmod_shift : (i + J) % (2 * J) = (m + J) % (2 * J) := by
    rw [Nat.add_mod i J (2 * J), Nat.mod_eq_of_lt (by omega : J < 2 * J)]
  rw [hmod_shift]
  rcases lt_or_ge m J with hltJ | hgeJ
  · have hlt2 : m + J < 2 * J := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    exact h_base m hltJ
  · have heq_mod : (m + J) % (2 * J) = m - J := by
      have hdiv : m + J = (m - J) + 1 * (2 * J) := by omega
      rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq_mod]
    have hm_eq : m = (m - J) + J := by omega
    conv_rhs => rw [hm_eq]
    exact (h_base (m - J) (by omega)).symm

/-- For odd `j ≥ 4` with `j ≠ 6` and `4 ∣ e` (`1 ≤ e`), `fibMinPeriod j e = j`. -/
theorem fibMinPeriod_of_odd_of_four_dvd {j e : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e)
    (hjo : Odd j) (he4 : 4 ∣ e) : fibMinPeriod j e = j := by
  obtain ⟨α, rfl⟩ := he4
  have hper_4 : Function.Periodic (fibPowMod j 4) j := periodic_fibPowMod_four_of_odd hj hjo
  have hper_4a : Function.Periodic (fibPowMod j (4 * α)) j := by
    rw [Nat.mul_comm 4 α]
    exact periodic_fibPowMod_mul_exp (q := α) hper_4
  have hdvd1 : fibMinPeriod j (4 * α) ∣ j := fibMinPeriod_dvd_of_periodic hper_4a
  have hdvd2 : j ∣ fibMinPeriod j (4 * α) := dvd_fibMinPeriod_of_four_le_ne_six hj hj6 he
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- For odd `j ≥ 4` with `j ≠ 6` and `e % 4 = 2` (`1 ≤ e`), `fibMinPeriod j e = 2 * j`. -/
theorem fibMinPeriod_of_odd_of_mod_four_eq_two {j e : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e)
    (hjo : Odd j) (he2 : e % 4 = 2) : fibMinPeriod j e = 2 * j := by
  set α : ℕ := e / 4
  have he_eq : e = 4 * α + 2 := by omega
  have he_two_mul : e = (2 * α + 1) * 2 := by omega
  have hdvd_2j : fibMinPeriod j e ∣ 2 * j := by
    rw [he_two_mul]
    have h := fibMinPeriod_mul_exp_dvd j 2 (2 * α + 1)
    rwa [fibMinPeriod_two_of_odd hj hjo] at h
  have hj_dvd : j ∣ fibMinPeriod j e := dvd_fibMinPeriod_of_four_le_ne_six hj hj6 he
  have hpos : 1 ≤ fibMinPeriod j e := fibMinPeriod_pos (by omega) e
  have hle : fibMinPeriod j e ≤ 2 * j := Nat.le_of_dvd (by omega) hdvd_2j
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hmin_eq_j : fibMinPeriod j e = j := eq_self_of_dvd_of_lt_two_mul hj_dvd hpos hlt
    have hper_j : Function.Periodic (fibPowMod j e) j := by
      have hp := periodic_fibPowMod (j := j) (by omega) e
      rwa [hmin_eq_j] at hp
    have h1 := hper_j 1
    rw [Nat.add_comm 1 j] at h1
    have hj5 : 5 ≤ j := by
      obtain ⟨t, rfl⟩ := hjo
      omega
    have hfib5 : 5 ≤ Nat.fib j := by
      calc
        5 = Nat.fib 5 := by decide
        _ ≤ Nat.fib j := Nat.fib_mono hj5
    have hrhs : fibPowMod j e 1 = 1 := by
      rw [fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt (by omega)]
    have hlhs : fibPowMod j e (j + 1) = Nat.fib j - 1 := by
      rw [he_eq]
      rcases Nat.eq_zero_or_pos α with hα0 | hα_pos
      · rw [hα0]
        simpa using fibPowMod_two_succ_of_odd hj hjo
      · have hper_4a : Function.Periodic (fibPowMod j (4 * α)) j := by
          have hmin4a := fibMinPeriod_of_odd_of_four_dvd hj hj6 (by omega) hjo ⟨α, rfl⟩
          have hp := periodic_fibPowMod (j := j) (by omega) (4 * α)
          rwa [hmin4a] at hp
        have h4a_j1 : fibPowMod j (4 * α) (j + 1) = 1 := by
          have hp := hper_4a 1
          rw [Nat.add_comm 1 j] at hp
          rw [hp, fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt (by omega)]
        rw [← fibPowMod_add_exp j (4 * α) 2 (j + 1), h4a_j1, one_mul,
          fibPowMod_two_succ_of_odd hj hjo, Nat.mod_eq_of_lt (by omega)]
    rw [hlhs, hrhs] at h1
    omega
  · exact heq

/-- Helper: evaluation of `fibPowMod j (4 * α) (m * j + 1)` for odd `j ≥ 4`. -/
private lemma fibPowMod_four_mul_mul_add_one_of_odd {j : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6)
    (hjo : Odd j) (α m : ℕ) : fibPowMod j (4 * α) (m * j + 1) = 1 := by
  have hj5 : 5 ≤ j := by obtain ⟨t, rfl⟩ := hjo; omega
  have hfib_gt : 1 < Nat.fib j := by
    calc
      1 < Nat.fib 5 := by decide
      _ ≤ Nat.fib j := Nat.fib_mono hj5
  rcases Nat.eq_zero_or_pos α with rfl | hα_pos
  · exact fibPowMod_zero_exp (by omega) _
  · have hper_j : Function.Periodic (fibPowMod j (4 * α)) j := by
      have hmin := fibMinPeriod_of_odd_of_four_dvd hj hj6 (by omega) hjo ⟨α, rfl⟩
      have hp := periodic_fibPowMod (j := j) (by omega) (4 * α)
      rwa [hmin] at hp
    have hper_mj : Function.Periodic (fibPowMod j (4 * α)) (m * j) := hper_j.nat_mul m
    have hp := hper_mj 1
    rw [Nat.add_comm 1 (m * j)] at hp
    rw [hp, fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt hfib_gt]

/-- Helper: evaluation of `fibPowMod j (4 * α + 2) (m * j + 1)` for odd `j ≥ 4` and `m ∈ {1, 3}`. -/
private lemma fibPowMod_four_mul_add_two_odd_shift {j : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6)
    (hjo : Odd j) (α : ℕ) :
    fibPowMod j (4 * α + 2) (j + 1) = Nat.fib j - 1 ∧
      fibPowMod j (4 * α + 2) (2 * j + 1) = 1 ∧
      fibPowMod j (4 * α + 2) (3 * j + 1) = Nat.fib j - 1 := by
  have hj5 : 5 ≤ j := by obtain ⟨t, rfl⟩ := hjo; omega
  have hfib5 : 5 ≤ Nat.fib j := by
    calc
      5 = Nat.fib 5 := by decide
      _ ≤ Nat.fib j := Nat.fib_mono hj5
  have hper_2j : Function.Periodic (fibPowMod j (4 * α + 2)) (2 * j) := by
    have hmin := fibMinPeriod_of_odd_of_mod_four_eq_two hj hj6 (by omega) hjo
      (by omega : (4 * α + 2) % 4 = 2)
    have hp := periodic_fibPowMod (j := j) (by omega) (4 * α + 2)
    rwa [hmin] at hp
  have hj1 : fibPowMod j (4 * α + 2) (j + 1) = Nat.fib j - 1 := by
    have h4a_1 : fibPowMod j (4 * α) (j + 1) = 1 := by
      simpa using fibPowMod_four_mul_mul_add_one_of_odd hj hj6 hjo α 1
    rw [← fibPowMod_add_exp j (4 * α) 2 (j + 1), h4a_1, one_mul,
      fibPowMod_two_succ_of_odd hj hjo, Nat.mod_eq_of_lt (by omega)]
  have h2j1 : fibPowMod j (4 * α + 2) (2 * j + 1) = 1 := by
    have hp := hper_2j 1
    rw [Nat.add_comm 1 (2 * j)] at hp
    rw [hp, fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt (by omega)]
  have h3j1 : fibPowMod j (4 * α + 2) (3 * j + 1) = Nat.fib j - 1 := by
    have hp := hper_2j (j + 1)
    rw [show j + 1 + 2 * j = 3 * j + 1 by omega, hj1] at hp
    exact hp
  exact ⟨hj1, h2j1, h3j1⟩

/-- For odd `j ≥ 4` with `j ≠ 6` and odd `e ≥ 1`, `fibMinPeriod j e = 4 * j`. -/
theorem fibMinPeriod_of_odd_of_odd {j e : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e)
    (hjo : Odd j) (heo : Odd e) : fibMinPeriod j e = 4 * j := by
  have hdvd_4j : fibMinPeriod j e ∣ 4 * j := by
    have h := fibMinPeriod_mul_exp_dvd j 1 e
    rwa [mul_one, fibMinPeriod_one_of_odd hj hjo] at h
  have hj_dvd : j ∣ fibMinPeriod j e := dvd_fibMinPeriod_of_four_le_ne_six hj hj6 he
  have hpos : 1 ≤ fibMinPeriod j e := fibMinPeriod_pos (by omega) e
  have hle : fibMinPeriod j e ≤ 4 * j := Nat.le_of_dvd (by omega) hdvd_4j
  obtain ⟨k, hk⟩ := hj_dvd
  have hk_range : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k
      · rw [mul_zero] at hk; omega
      · omega
    have hk_le4 : k ≤ 4 := by
      by_contra! hgt
      have : j * 5 ≤ j * k := Nat.mul_le_mul_left j hgt
      omega
    omega
  have hj5 : 5 ≤ j := by obtain ⟨t, rfl⟩ := hjo; omega
  have hfib5 : 5 ≤ Nat.fib j := by
    calc
      5 = Nat.fib 5 := by decide
      _ ≤ Nat.fib j := Nat.fib_mono hj5
  have he1 : fibPowMod j e 1 = 1 := by
    rw [fibPowMod_def, Nat.fib_one, one_pow, Nat.mod_eq_of_lt (by omega)]
  have hgt_jm1 : 1 < Nat.fib (j - 1) := by
    calc
      1 < Nat.fib 4 := by decide
      _ ≤ Nat.fib (j - 1) := Nat.fib_mono (by omega)
  have hlt_jm1 : Nat.fib (j - 1) < Nat.fib j := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have hrec_j : Nat.fib j = Nat.fib (j - 2) + Nat.fib (j - 1) := by
    have hj_eq : j = (j - 2) + 2 := by omega
    have hj1_eq : j - 1 = (j - 2) + 1 := by omega
    conv_lhs => rw [hj_eq]
    rw [hj1_eq, Nat.fib_add_two]
  have hgt_jm2 : 1 < Nat.fib (j - 2) := by
    calc
      1 < Nat.fib 3 := by decide
      _ ≤ Nat.fib (j - 2) := Nat.fib_mono (by omega)
  -- Evaluate `fibPowMod j e (m * j + 1)` for `m = 1, 2, 3` via `e = 4 * α + 1` or `e = 4 * α + 3`.
  have heval_not_one :
      fibPowMod j e (j + 1) ≠ 1 ∧
        fibPowMod j e (2 * j + 1) ≠ 1 ∧
        fibPowMod j e (3 * j + 1) ≠ 1 := by
    obtain ⟨m, rfl⟩ := heo
    rcases Nat.even_or_odd m with ⟨α, rfl⟩ | ⟨α, rfl⟩
    · have he_eq : 2 * (α + α) + 1 = 4 * α + 1 := by omega
      rw [he_eq]
      refine ⟨?_, ?_, ?_⟩
      · have h4a_1 : fibPowMod j (4 * α) (j + 1) = 1 := by
          simpa using fibPowMod_four_mul_mul_add_one_of_odd hj hj6 hjo α 1
        rw [← fibPowMod_add_exp j (4 * α) 1 (j + 1), h4a_1, one_mul,
          fibPowMod_one_add_one hj, Nat.mod_eq_of_lt hlt_jm1]
        omega
      · rw [← fibPowMod_add_exp j (4 * α) 1 (2 * j + 1),
          fibPowMod_four_mul_mul_add_one_of_odd hj hj6 hjo α 2, one_mul,
          fibPowMod_one_two_mul_add_one_of_odd hj hjo, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [← fibPowMod_add_exp j (4 * α) 1 (3 * j + 1),
          fibPowMod_four_mul_mul_add_one_of_odd hj hj6 hjo α 3, one_mul,
          fibPowMod_one_three_mul_add_one_of_odd hj hjo, Nat.mod_eq_of_lt (by omega)]
        omega
    · have he_eq : 2 * (2 * α + 1) + 1 = (4 * α + 2) + 1 := by omega
      rw [he_eq]
      obtain ⟨hs1, hs2, hs3⟩ := fibPowMod_four_mul_add_two_odd_shift hj hj6 hjo α
      have hneg_mul_mod : ∀ x : ℕ, 1 ≤ x → x < Nat.fib j →
          ((Nat.fib j - 1) * x) % Nat.fib j = Nat.fib j - x := by
        intro x hx1 hxj
        have hlt_sub : Nat.fib j - x < Nat.fib j := by omega
        have hmod : Nat.fib j - x ≡ (Nat.fib j - 1) * x [MOD Nat.fib j] := by
          rw [Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_sub hxj.le,
            Nat.cast_sub (by omega : 1 ≤ Nat.fib j)]
          refine ⟨(x : ℤ) - 1, ?_⟩
          push_cast
          ring
        rw [← hmod, Nat.mod_eq_of_lt hlt_sub]
      refine ⟨?_, ?_, ?_⟩
      · rw [← fibPowMod_add_exp j (4 * α + 2) 1 (j + 1), hs1, fibPowMod_one_add_one hj,
          hneg_mul_mod _ (by omega) hlt_jm1]
        omega
      · rw [← fibPowMod_add_exp j (4 * α + 2) 1 (2 * j + 1), hs2, one_mul,
          fibPowMod_one_two_mul_add_one_of_odd hj hjo, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [← fibPowMod_add_exp j (4 * α + 2) 1 (3 * j + 1), hs3,
          fibPowMod_one_three_mul_add_one_of_odd hj hjo,
          hneg_mul_mod _ (by omega) (by omega)]
        omega
  rcases hk_range with rfl | rfl | rfl | rfl
  · exfalso
    have hper : Function.Periodic (fibPowMod j e) j := by
      have hp := periodic_fibPowMod (j := j) (by omega) e
      rwa [hk, mul_one] at hp
    have h := hper 1
    rw [Nat.add_comm 1 j, he1] at h
    exact heval_not_one.1 h
  · exfalso
    have hper : Function.Periodic (fibPowMod j e) (2 * j) := by
      have hp := periodic_fibPowMod (j := j) (by omega) e
      rwa [hk, Nat.mul_comm j 2] at hp
    have h := hper 1
    rw [Nat.add_comm 1 (2 * j), he1] at h
    exact heval_not_one.2.1 h
  · exfalso
    have hper : Function.Periodic (fibPowMod j e) (3 * j) := by
      have hp := periodic_fibPowMod (j := j) (by omega) e
      rwa [hk, Nat.mul_comm j 3] at hp
    have h := hper 1
    rw [Nat.add_comm 1 (3 * j), he1] at h
    exact heval_not_one.2.2 h
  · rw [hk, Nat.mul_comm]

/-- Combined period theorem for all `j ≥ 4`, `j ≠ 6`, and `e ≥ 1`. -/
theorem fibMinPeriod_of_four_le_ne_six {j e : ℕ} (hj : 4 ≤ j) (hj6 : j ≠ 6) (he : 1 ≤ e) :
    fibMinPeriod j e =
      if Even j then
        if Even e then j else 2 * j
      else
        if 4 ∣ e then j else if e % 4 = 2 then 2 * j else 4 * j := by
  split_ifs with hje hee he4 he2
  · exact fibMinPeriod_of_even_of_even hj hj6 he hje hee
  · exact fibMinPeriod_of_even_of_odd hj hj6 he hje (Nat.not_even_iff_odd.mp hee)
  · exact fibMinPeriod_of_odd_of_four_dvd hj hj6 he (Nat.not_even_iff_odd.mp hje) he4
  · exact fibMinPeriod_of_odd_of_mod_four_eq_two hj hj6 he (Nat.not_even_iff_odd.mp hje) he2
  · have heo : Odd e := by
      rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ho
      · exfalso
        rcases Nat.even_or_odd k with ⟨α, rfl⟩ | ⟨α, rfl⟩
        · exact he4 ⟨α, by omega⟩
        · exact he2 (by omega)
      · exact ho
    exact fibMinPeriod_of_odd_of_odd hj hj6 he (Nat.not_even_iff_odd.mp hje) heo

/-- Complete classification of `fibMinPeriod j e` across all `j : ℕ` and `1 ≤ e`. -/
theorem fibMinPeriod_classification (j : ℕ) {e : ℕ} (he : 1 ≤ e) :
    fibMinPeriod j e =
      if j = 0 then 0
      else if j = 1 ∨ j = 2 then 1
      else if j = 3 then 3
      else if j = 6 then
        if Odd e then 12 else if e = 2 then 6 else 3
      else if Even j then
        if Even e then j else 2 * j
      else
        if 4 ∣ e then j else if e % 4 = 2 then 2 * j else 4 * j := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [fibMinPeriod_zero_of_pos he]
  · by_cases hj12 : j = 1 ∨ j = 2
    · rcases hj12 with rfl | rfl <;> simp
    · by_cases hj3 : j = 3
      · subst hj3
        simp [fibMinPeriod_three he]
      · by_cases hj6 : j = 6
        · subst hj6
          simp only [show (6 : ℕ) ≠ 0 by decide, show ¬ ((6 : ℕ) = 1 ∨ (6 : ℕ) = 2) by decide,
            show (6 : ℕ) ≠ 3 by decide, ↓reduceIte]
          split_ifs with heo he2
          · exact fibMinPeriod_six_of_odd he heo
          · subst he2
            exact fibMinPeriod_six_two
          · have hee : Even e := Nat.not_odd_iff_even.mp heo
            have he4 : 4 ≤ e := by
              obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hee
              omega
            exact fibMinPeriod_six_of_even_ge_four he4 hee
        · have hj4 : 4 ≤ j := by omega
          simp only [hj0, hj12, hj3, hj6, ↓reduceIte]
          exact fibMinPeriod_of_four_le_ne_six hj4 hj6 he

/-- Representative period witnesses exercising every periodicity regime, including the
exceptional modulus `j = 6` and the Carmichael-exception modulus `j = 12`. -/
theorem powerPeriodicity_intended_domain_witnesses :
    fibMinPeriod 4 3 = 8 ∧
      fibMinPeriod 5 4 = 5 ∧
      fibMinPeriod 5 6 = 10 ∧
      fibMinPeriod 5 3 = 20 ∧
      fibMinPeriod 6 4 = 3 ∧
      fibMinPeriod 6 5 = 12 ∧
      fibMinPeriod 12 6 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fibMinPeriod_of_even_of_odd (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fibMinPeriod_of_odd_of_four_dvd (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact fibMinPeriod_of_odd_of_mod_four_eq_two (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact fibMinPeriod_of_odd_of_odd (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact fibMinPeriod_six_of_even_ge_four (by decide) (by decide)
  · exact fibMinPeriod_six_of_odd (by decide) (by decide)
  · exact fibMinPeriod_of_even_of_even (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2204_00234
