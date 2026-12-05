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

import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.IntervalCases

/-!
# Power Fibonacci Sequences Modulo a Fibonacci Number: Linear Residues ($e = 1$)

Formalization of Section 2 (`\label{s e=1}`, lines 118–283) of Josep M. Brunat and Joan-C. Lario,
*Periodicity of power Fibonacci sequences modulus a Fibonacci number* (`arXiv:2204.00234v1`,
`main.tex`).

## Main declarations

- **Small-modulus examples $j \in \{4, 5, 6, 7\}$**:
  - `fibPowMod_four_one_eq`, `fibPowMod_five_one_eq`, `fibPowMod_six_one_eq`,
    `fibPowMod_seven_one_eq`, `fibPowMod_one_small_cases`: explicit periodic blocks for
    $\mathcal{F}(F_4)$, $\mathcal{F}(F_5)$, $\mathcal{F}(F_6)$, and $\mathcal{F}(F_7)$.
  - `fibMinPeriod_four_one`, `fibMinPeriod_five_one`, `fibMinPeriod_six_one`,
    `fibMinPeriod_seven_one`, `fibMinPeriod_one_small_cases`: exact minimum periods
    $\pi(F_4, 1) = 8$, $\pi(F_5, 1) = 20$, $\pi(F_6, 1) = 12$, and $\pi(F_7, 1) = 28$.
- **Linear residues and minimum period for even $j \ge 4$**:
  - `fibPowMod_one_of_even_lt`, `fibPowMod_one_of_even_eq`,
    `fibPowMod_one_of_even_odd`, `fibPowMod_one_of_even_even`,
    `fibPowMod_one_eq_of_even`: explicit normalized residues $\rho_i(F_j, 1)$ for
    $0 \le i < 2j$.
  - `periodic_fibPowMod_one_of_even`, `fibMinPeriod_one_of_even`: periodicity and exact
    minimum period $\pi(F_j, 1) = 2j$.
- **Linear residues and minimum period for odd $j \ge 4$**:
  - `fibPowMod_one_of_odd_lt`, `fibPowMod_one_of_odd_eq`,
    `fibPowMod_one_of_odd_mid_even`, `fibPowMod_one_of_odd_mid_odd`,
    `fibPowMod_one_of_odd_two_mul`, `fibPowMod_one_of_odd_two_to_three`,
    `fibPowMod_one_of_odd_three_mul`, `fibPowMod_one_of_odd_upper_even`,
    `fibPowMod_one_of_odd_upper_odd`, `fibPowMod_one_eq_of_odd`: explicit normalized
    residues $\rho_i(F_j, 1)$ for $0 \le i < 4j$.
  - `periodic_fibPowMod_one_of_odd`, `fibMinPeriod_one_of_odd`: periodicity and exact
    minimum period $\pi(F_j, 1) = 4j$.
- **Unified linear minimum period and shifted-index evaluations**:
  - `fibMinPeriod_one_of_four_le`: $\pi(F_j, 1) = 2j$ if $j$ is even and $4j$ if $j$ is odd for
    all $j \ge 4$.
  - `fibPowMod_one_add_one`, `fibPowMod_one_succ_of_even`,
    `fibPowMod_one_two_mul_add_one_of_odd`, `fibPowMod_one_three_mul_add_one_of_odd`:
    explicit evaluations at $j + 1$, $2j + 1$, and $3j + 1$ used in higher-exponent periodicity
    proofs.

## Source correspondence

Corresponds to Section 2 (`\label{s e=1}`, lines 118–283) of
`main.tex`:
- Equation `\eqref{j4567}` (`\label{j4567}`, lines 124–136): `fibPowMod_four_one_eq`,
  `fibPowMod_five_one_eq`, `fibPowMod_six_one_eq`, `fibPowMod_seven_one_eq`,
  `fibPowMod_one_small_cases`.
- Equation `\eqref{p4567}` (`\label{p4567}`, lines 139–142): `fibMinPeriod_four_one`,
  `fibMinPeriod_five_one`, `fibMinPeriod_six_one`, `fibMinPeriod_seven_one`,
  `fibMinPeriod_one_small_cases`.
- `\label{thm e=1}` (lines 144–282):
  - Part (i) and items (i.1)–(i.4): `fibMinPeriod_one_of_even`,
    `fibPowMod_one_of_even_lt`, `fibPowMod_one_of_even_eq`,
    `fibPowMod_one_of_even_odd`, `fibPowMod_one_of_even_even`,
    `fibPowMod_one_eq_of_even`.
  - Part (ii) and items (ii.1)–(ii.9): `fibMinPeriod_one_of_odd`,
    `fibPowMod_one_of_odd_lt`, `fibPowMod_one_of_odd_eq`,
    `fibPowMod_one_of_odd_mid_even`, `fibPowMod_one_of_odd_mid_odd`,
    `fibPowMod_one_of_odd_two_mul`, `fibPowMod_one_of_odd_two_to_three`,
    `fibPowMod_one_of_odd_three_mul`, `fibPowMod_one_of_odd_upper_even`,
    `fibPowMod_one_of_odd_upper_odd`, `fibPowMod_one_eq_of_odd`,
    `fibMinPeriod_one_of_four_le`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00234

/-! ### Internal congruence helpers for `e = 1` -/

/-- Forward two-step propagation of Fibonacci congruences from index `0` and index `1`. -/
private lemma fib_modEq_shift {p m : ℕ} (h0 : Nat.fib p ≡ 0 [MOD m])
    (h1 : Nat.fib (1 + p) ≡ 1 [MOD m]) :
    ∀ i : ℕ, Nat.fib (i + p) ≡ Nat.fib i [MOD m] := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more i ih0 ih1 =>
    have hstep : i + 2 + p = i + p + 2 := by omega
    rw [hstep, Nat.fib_add_two, Nat.fib_add_two]
    exact ih0.add (by simpa [Nat.add_assoc, Nat.add_comm 1 p] using ih1)

/-- In `ℤ`, `Nat.fib (j + r)` is congruent to `(-1)^(r + 1) * Nat.fib (j - r)` modulo `Nat.fib j`
for all `r ≤ j`. -/
private lemma int_fib_add_sub_dvd (j : ℕ) :
    ∀ r : ℕ, r ≤ j →
      (Nat.fib j : ℤ) ∣ (Nat.fib (j + r) : ℤ) - (-1 : ℤ) ^ (r + 1) * (Nat.fib (j - r) : ℤ) := by
  intro r hr
  induction r using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    have hj1 : 1 ≤ j := hr
    have hrec : Nat.fib (j + 1) = Nat.fib (j - 1) + Nat.fib j :=
      Nat.fib_add_one (by omega)
    rw [hrec]
    push_cast
    exact ⟨1, by ring⟩
  | more r ih0 ih1 =>
    have hr0 : r ≤ j := by omega
    have hr1 : r + 1 ≤ j := by omega
    obtain ⟨q0, hq0⟩ := ih0 hr0
    obtain ⟨q1, hq1⟩ := ih1 hr1
    have hrec1 : Nat.fib (j + (r + 2)) = Nat.fib (j + r) + Nat.fib (j + (r + 1)) := by
      rw [show j + (r + 2) = (j + r) + 2 by omega, show j + (r + 1) = (j + r) + 1 by omega]
      exact Nat.fib_add_two
    have hrec2 : Nat.fib (j - r) = Nat.fib (j - (r + 2)) + Nat.fib (j - (r + 1)) := by
      rw [show j - r = (j - (r + 2)) + 2 by omega, show j - (r + 1) = (j - (r + 2)) + 1 by omega]
      exact Nat.fib_add_two
    have hcast2 :
        (Nat.fib (j - (r + 2)) : ℤ) = (Nat.fib (j - r) : ℤ) - (Nat.fib (j - (r + 1)) : ℤ) := by
      have hc : (Nat.fib (j - r) : ℤ) =
          (Nat.fib (j - (r + 2)) : ℤ) + (Nat.fib (j - (r + 1)) : ℤ) := by
        exact_mod_cast hrec2
      linarith
    refine ⟨q0 + q1, ?_⟩
    rw [hrec1]
    push_cast
    rw [hcast2]
    have hexp1 : (-1 : ℤ) ^ (r + 1 + 1) = -((-1 : ℤ) ^ (r + 1)) := by ring
    have hexp2 : (-1 : ℤ) ^ (r + 2 + 1) = (-1 : ℤ) ^ (r + 1) := by ring
    rw [hexp1] at hq1
    rw [hexp2]
    linarith

/-- If `(m : ℤ) ∣ a - b` for natural numbers `a, b, m`, then `b ≡ a [MOD m]`. -/
private lemma modEq_of_int_dvd_sub {m a b : ℕ} (h : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    b ≡ a [MOD m] :=
  Nat.modEq_iff_dvd.mpr h

/-- If `(m : ℤ) ∣ a + b` and `b ≤ m` for natural numbers `a, b, m`, then `m - b ≡ a [MOD m]`. -/
private lemma sub_modEq_of_int_dvd_add {m a b : ℕ} (hb : b ≤ m)
    (h : (m : ℤ) ∣ (a : ℤ) + (b : ℤ)) : m - b ≡ a [MOD m] := by
  rw [Nat.modEq_iff_dvd, Int.ofNat_sub hb]
  obtain ⟨q, hq⟩ := h
  refine ⟨q - 1, ?_⟩
  linarith

/-- Strict bound `Nat.fib i < Nat.fib j` whenever `4 ≤ j` and `i < j`. -/
private lemma fib_lt_of_lt_of_four_le {j i : ℕ} (hj : 4 ≤ j) (hi : i < j) :
    Nat.fib i < Nat.fib j := by
  rcases lt_or_ge i 2 with hi2 | hi2
  · have hle1 : Nat.fib i ≤ 1 := by
      interval_cases i <;> decide
    have hfib4 : 3 ≤ Nat.fib j := by
      calc
        3 = Nat.fib 4 := by decide
        _ ≤ Nat.fib j := Nat.fib_mono hj
    omega
  · exact (Nat.fib_lt_fib hi2).mpr hi

/-- Positive lower bound `0 < Nat.fib r` for `1 ≤ r`. -/
private lemma sub_fib_lt_fib {j r : ℕ} (hj : 1 ≤ j) (hr : 1 ≤ r) :
    Nat.fib j - Nat.fib r < Nat.fib j :=
  Nat.sub_lt (Nat.fib_pos.mpr hj) (Nat.fib_pos.mpr hr)

/-- At `r ≤ j`, `Nat.fib r ≤ Nat.fib j`. -/
private lemma fib_le_of_le {r j : ℕ} (hr : r ≤ j) : Nat.fib r ≤ Nat.fib j :=
  Nat.fib_mono hr

/-- Any multiple `k * j` has vanishing residue `fibPowMod j 1 (k * j) = 0`. -/
private lemma fibPowMod_one_mul_self (j k : ℕ) : fibPowMod j 1 (k * j) = 0 := by
  rw [fibPowMod_def, pow_one]
  exact Nat.mod_eq_zero_of_dvd (Nat.fib_dvd j (k * j) (dvd_mul_left j k))

/-- For `j` odd, `(Nat.fib j : ℤ) ∣ Nat.fib (2 * j + k) + Nat.fib k` for all `k`. -/
private lemma int_fib_two_mul_add_dvd_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) (k : ℕ) :
    (Nat.fib j : ℤ) ∣ (Nat.fib (2 * j + k) : ℤ) + (Nat.fib k : ℤ) := by
  have hrec : Nat.fib (2 * j + k) =
      Nat.fib (2 * j - 1) * Nat.fib k + Nat.fib (2 * j) * Nat.fib (k + 1) :=
    fib_add_eq_pred_mul_add_mul_succ (by omega) k
  have hdvd2j : Nat.fib j ∣ Nat.fib (2 * j) := Nat.fib_dvd j (2 * j) (dvd_mul_left j 2)
  obtain ⟨q2, hq2⟩ := hdvd2j
  have hmid := int_fib_add_sub_dvd j (j - 1) (by omega)
  have hidx1 : j + (j - 1) = 2 * j - 1 := by omega
  have hidx2 : j - (j - 1) = 1 := by omega
  rw [hidx1, hidx2, Nat.fib_one] at hmid
  have hsign : (-1 : ℤ) ^ (j - 1 + 1) = -1 := by
    rw [show j - 1 + 1 = j by omega]
    exact hjo.neg_one_pow
  rw [hsign] at hmid
  obtain ⟨q1, hq1⟩ := hmid
  refine ⟨q1 * (Nat.fib k : ℤ) + (q2 : ℤ) * (Nat.fib (k + 1) : ℤ), ?_⟩
  have hrec_z : (Nat.fib (2 * j + k) : ℤ) =
      (Nat.fib (2 * j - 1) : ℤ) * (Nat.fib k : ℤ) +
        (Nat.fib (2 * j) : ℤ) * (Nat.fib (k + 1) : ℤ) := by
    exact_mod_cast hrec
  have hq2_z : (Nat.fib (2 * j) : ℤ) = (Nat.fib j : ℤ) * (q2 : ℤ) := by
    exact_mod_cast hq2
  have hq1' : (Nat.fib (2 * j - 1) : ℤ) + 1 = (Nat.fib j : ℤ) * q1 := by
    simpa using hq1
  calc
    (Nat.fib (2 * j + k) : ℤ) + (Nat.fib k : ℤ)
      = ((Nat.fib (2 * j - 1) : ℤ) + 1) * (Nat.fib k : ℤ) +
          (Nat.fib (2 * j) : ℤ) * (Nat.fib (k + 1) : ℤ) := by
        rw [hrec_z]
        ring
    _ = (Nat.fib j : ℤ) * (q1 * (Nat.fib k : ℤ) + (q2 : ℤ) * (Nat.fib (k + 1) : ℤ)) := by
        rw [hq1', hq2_z]
        ring

/-! ### Linear residues and minimum period for even `j ≥ 4` -/

/-- For even `j ≥ 4` and `i < j`, `fibPowMod j 1 i = Nat.fib i`. -/
theorem fibPowMod_one_of_even_lt {j i : ℕ} (hj : 4 ≤ j) (hje : Even j) (hi : i < j) :
    fibPowMod j 1 i = Nat.fib i := by
  obtain ⟨m, rfl⟩ := hje
  rw [fibPowMod_eq_iff (by omega), pow_one]
  exact ⟨fib_lt_of_lt_of_four_le hj hi, Nat.ModEq.rfl⟩

/-- For even `j ≥ 4`, `fibPowMod j 1 j = 0`. -/
theorem fibPowMod_one_of_even_eq {j : ℕ} (hj : 4 ≤ j) (hje : Even j) :
    fibPowMod j 1 j = 0 := by
  obtain ⟨m, rfl⟩ := hje
  rw [fibPowMod_eq_iff (by omega), pow_one]
  exact ⟨Nat.fib_pos.mpr (by omega), (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm⟩

/-- For even `j ≥ 4` and odd `i` with `j < i < 2 * j`,
`fibPowMod j 1 i = Nat.fib (2 * j - i)`. -/
theorem fibPowMod_one_of_even_odd {j i : ℕ} (hj : 4 ≤ j) (hje : Even j)
    (hji : j < i) (hi2 : i < 2 * j) (hio : Odd i) :
    fibPowMod j 1 i = Nat.fib (2 * j - i) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨fib_lt_of_lt_of_four_le hj (by omega), ?_⟩
  have hdvd := int_fib_add_sub_dvd j (i - j) (by omega)
  have hidx1 : j + (i - j) = i := by omega
  have hidx2 : j - (i - j) = 2 * j - i := by omega
  have hre : Even (i - j + 1) := by
    obtain ⟨m, rfl⟩ := hje
    obtain ⟨k, rfl⟩ := hio
    refine ⟨k - m + 1, ?_⟩
    omega
  rw [hidx1, hidx2, hre.neg_one_pow, one_mul] at hdvd
  exact modEq_of_int_dvd_sub hdvd

/-- For even `j ≥ 4` and even `i` with `j < i < 2 * j`,
`fibPowMod j 1 i = Nat.fib j - Nat.fib (2 * j - i)`. -/
theorem fibPowMod_one_of_even_even {j i : ℕ} (hj : 4 ≤ j) (hje : Even j)
    (hji : j < i) (hi2 : i < 2 * j) (hie : Even i) :
    fibPowMod j 1 i = Nat.fib j - Nat.fib (2 * j - i) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨sub_fib_lt_fib (by omega) (by omega), ?_⟩
  have hdvd := int_fib_add_sub_dvd j (i - j) (by omega)
  have hidx1 : j + (i - j) = i := by omega
  have hidx2 : j - (i - j) = 2 * j - i := by omega
  have hro : Odd (i - j + 1) := by
    obtain ⟨m, rfl⟩ := hje
    obtain ⟨k, rfl⟩ := hie
    refine ⟨k - m, ?_⟩
    omega
  rw [hidx1, hidx2, hro.neg_one_pow] at hdvd
  refine sub_modEq_of_int_dvd_add (fib_le_of_le (by omega)) ?_
  simpa [sub_neg_eq_add] using hdvd

/-- Unified formula for `fibPowMod j 1 i` over a full fundamental period `i < 2 * j` when `j ≥ 4`
is even. -/
theorem fibPowMod_one_eq_of_even {j i : ℕ} (hj : 4 ≤ j) (hje : Even j) (hi : i < 2 * j) :
    fibPowMod j 1 i =
      if i < j then Nat.fib i
      else if i = j then 0
      else if Odd i then Nat.fib (2 * j - i)
      else Nat.fib j - Nat.fib (2 * j - i) := by
  split_ifs with hlt heq hodd
  · exact fibPowMod_one_of_even_lt hj hje hlt
  · subst heq
    exact fibPowMod_one_of_even_eq hj hje
  · exact fibPowMod_one_of_even_odd hj hje (by omega) hi hodd
  · exact fibPowMod_one_of_even_even hj hje (by omega) hi (Nat.not_odd_iff_even.mp hodd)

/-- For even `j ≥ 4`, `fibPowMod j 1` is periodic with period `2 * j`. -/
theorem periodic_fibPowMod_one_of_even {j : ℕ} (hj : 4 ≤ j) (hje : Even j) :
    Function.Periodic (fibPowMod j 1) (2 * j) := by
  have h0 : Nat.fib (2 * j) ≡ 0 [MOD Nat.fib j] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.fib_dvd j (2 * j) (dvd_mul_left j 2))
  have h1 : Nat.fib (1 + 2 * j) ≡ 1 [MOD Nat.fib j] := by
    have hmid := int_fib_add_sub_dvd j (j - 1) (by omega)
    have hidx1 : j + (j - 1) = 2 * j - 1 := by omega
    have hidx2 : j - (j - 1) = 1 := by omega
    have hev : Even (j - 1 + 1) := by rwa [show j - 1 + 1 = j by omega]
    rw [hidx1, hidx2, hev.neg_one_pow, one_mul, Nat.fib_one] at hmid
    have h2j_sub1 : 1 ≡ Nat.fib (2 * j - 1) [MOD Nat.fib j] := modEq_of_int_dvd_sub hmid
    have hrec : Nat.fib (1 + 2 * j) = Nat.fib (2 * j - 1) + Nat.fib (2 * j) := by
      rw [show 1 + 2 * j = (2 * j - 1) + 2 by omega, show 2 * j = (2 * j - 1) + 1 by omega]
      exact Nat.fib_add_two
    rw [hrec]
    simpa using (h2j_sub1.symm.add h0)
  intro i
  simp only [fibPowMod_def, pow_one]
  exact fib_modEq_shift h0 h1 i

/-- For even `j ≥ 4`, the minimum period `fibMinPeriod j 1` equals `2 * j`. -/
theorem fibMinPeriod_one_of_even {j : ℕ} (hj : 4 ≤ j) (hje : Even j) :
    fibMinPeriod j 1 = 2 * j := by
  rw [fibMinPeriod_eq_iff (by omega)]
  refine ⟨periodic_fibPowMod_one_of_even hj hje, fun d hd hlt hper ↦ ?_⟩
  have hd0 : fibPowMod j 1 d = 0 := by
    have h := hper 0
    simpa [fibPowMod_zero_index j le_rfl] using h
  rcases lt_trichotomy d j with hdj | heq | hjd
  · rw [fibPowMod_one_of_even_lt hj hje hdj] at hd0
    have hd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr hd
    omega
  · subst d
    have hd1 : fibPowMod j 1 (j + 1) = fibPowMod j 1 1 := by
      simpa [Nat.add_comm] using hper 1
    have hodd_j1 : Odd (j + 1) := hje.add_one
    rw [fibPowMod_one_of_even_odd hj hje (by omega) (by omega) hodd_j1,
      fibPowMod_one_of_even_lt hj hje (by omega), Nat.fib_one] at hd1
    rw [show 2 * j - (j + 1) = j - 1 by omega] at hd1
    have hgt1 : 1 < Nat.fib (j - 1) := by
      calc
        1 < Nat.fib 3 := by decide
        _ ≤ Nat.fib (j - 1) := Nat.fib_mono (by omega)
    omega
  · rcases Nat.even_or_odd d with hde | hdo
    · rw [fibPowMod_one_of_even_even hj hje hjd hlt hde] at hd0
      have hlt_sub : Nat.fib (2 * j - d) < Nat.fib j :=
        fib_lt_of_lt_of_four_le hj (by omega)
      omega
    · rw [fibPowMod_one_of_even_odd hj hje hjd hlt hdo] at hd0
      have hpos_sub : 0 < Nat.fib (2 * j - d) := Nat.fib_pos.mpr (by omega)
      omega

/-! ### Linear residues and minimum period for odd `j ≥ 4` -/

/-- For odd `j ≥ 4` and `i < j`, `fibPowMod j 1 i = Nat.fib i`. -/
theorem fibPowMod_one_of_odd_lt {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j) (hi : i < j) :
    fibPowMod j 1 i = Nat.fib i := by
  obtain ⟨m, rfl⟩ := hjo
  rw [fibPowMod_eq_iff (by omega), pow_one]
  exact ⟨fib_lt_of_lt_of_four_le hj hi, Nat.ModEq.rfl⟩

/-- For odd `j ≥ 4`, `fibPowMod j 1 j = 0`. -/
theorem fibPowMod_one_of_odd_eq {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibPowMod j 1 j = 0 := by
  obtain ⟨m, rfl⟩ := hjo
  rw [fibPowMod_eq_iff (by omega), pow_one]
  exact ⟨Nat.fib_pos.mpr (by omega), (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm⟩

/-- For odd `j ≥ 4` and even `i` with `j < i < 2 * j`,
`fibPowMod j 1 i = Nat.fib (2 * j - i)`. -/
theorem fibPowMod_one_of_odd_mid_even {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j)
    (hji : j < i) (hi2 : i < 2 * j) (hie : Even i) :
    fibPowMod j 1 i = Nat.fib (2 * j - i) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨fib_lt_of_lt_of_four_le hj (by omega), ?_⟩
  have hdvd := int_fib_add_sub_dvd j (i - j) (by omega)
  have hidx1 : j + (i - j) = i := by omega
  have hidx2 : j - (i - j) = 2 * j - i := by omega
  have hre : Even (i - j + 1) := by
    obtain ⟨m, rfl⟩ := hjo
    obtain ⟨k, rfl⟩ := hie
    refine ⟨k - m, ?_⟩
    omega
  rw [hidx1, hidx2, hre.neg_one_pow, one_mul] at hdvd
  exact modEq_of_int_dvd_sub hdvd

/-- For odd `j ≥ 4` and odd `i` with `j < i < 2 * j`,
`fibPowMod j 1 i = Nat.fib j - Nat.fib (2 * j - i)`. -/
theorem fibPowMod_one_of_odd_mid_odd {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j)
    (hji : j < i) (hi2 : i < 2 * j) (hio : Odd i) :
    fibPowMod j 1 i = Nat.fib j - Nat.fib (2 * j - i) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨sub_fib_lt_fib (by omega) (by omega), ?_⟩
  have hdvd := int_fib_add_sub_dvd j (i - j) (by omega)
  have hidx1 : j + (i - j) = i := by omega
  have hidx2 : j - (i - j) = 2 * j - i := by omega
  have hro : Odd (i - j + 1) := by
    obtain ⟨m, rfl⟩ := hjo
    obtain ⟨k, rfl⟩ := hio
    refine ⟨k - m, ?_⟩
    omega
  rw [hidx1, hidx2, hro.neg_one_pow] at hdvd
  refine sub_modEq_of_int_dvd_add (fib_le_of_le (by omega)) ?_
  simpa [sub_neg_eq_add] using hdvd

/-- For odd `j ≥ 4`, `fibPowMod j 1 (2 * j) = 0`. -/
theorem fibPowMod_one_of_odd_two_mul {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibPowMod j 1 (2 * j) = 0 := by
  obtain ⟨m, rfl⟩ := hjo
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨Nat.fib_pos.mpr (by omega), ?_⟩
  exact (Nat.modEq_zero_iff_dvd.mpr (Nat.fib_dvd _ _ (dvd_mul_left _ 2))).symm

/-- For odd `j ≥ 4` and `2 * j < i < 3 * j`,
`fibPowMod j 1 i = Nat.fib j - Nat.fib (i - 2 * j)`. -/
theorem fibPowMod_one_of_odd_two_to_three {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j)
    (h2i : 2 * j < i) (hi3 : i < 3 * j) :
    fibPowMod j 1 i = Nat.fib j - Nat.fib (i - 2 * j) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨sub_fib_lt_fib (by omega) (by omega), ?_⟩
  have hdvd := int_fib_two_mul_add_dvd_of_odd hj hjo (i - 2 * j)
  rw [show 2 * j + (i - 2 * j) = i by omega] at hdvd
  exact sub_modEq_of_int_dvd_add (fib_le_of_le (by omega)) hdvd

/-- For odd `j ≥ 4`, `fibPowMod j 1 (3 * j) = 0`. -/
theorem fibPowMod_one_of_odd_three_mul {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibPowMod j 1 (3 * j) = 0 := by
  obtain ⟨m, rfl⟩ := hjo
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨Nat.fib_pos.mpr (by omega), ?_⟩
  exact (Nat.modEq_zero_iff_dvd.mpr (Nat.fib_dvd _ _ (dvd_mul_left _ 3))).symm

/-- For odd `j ≥ 4` and even `i` with `3 * j < i < 4 * j`,
`fibPowMod j 1 i = Nat.fib j - Nat.fib (4 * j - i)`. -/
theorem fibPowMod_one_of_odd_upper_even {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j)
    (h3i : 3 * j < i) (hi4 : i < 4 * j) (hie : Even i) :
    fibPowMod j 1 i = Nat.fib j - Nat.fib (4 * j - i) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨sub_fib_lt_fib (by omega) (by omega), ?_⟩
  have hdvd1 := int_fib_two_mul_add_dvd_of_odd hj hjo (i - 2 * j)
  rw [show 2 * j + (i - 2 * j) = i by omega] at hdvd1
  have hdvd2 := int_fib_add_sub_dvd j (i - 3 * j) (by omega)
  have hidx1 : j + (i - 3 * j) = i - 2 * j := by omega
  have hidx2 : j - (i - 3 * j) = 4 * j - i := by omega
  have hre : Even (i - 3 * j + 1) := by
    obtain ⟨m, rfl⟩ := hjo
    obtain ⟨k, rfl⟩ := hie
    refine ⟨k - 3 * m - 1, ?_⟩
    omega
  rw [hidx1, hidx2, hre.neg_one_pow, one_mul] at hdvd2
  obtain ⟨q1, hq1⟩ := hdvd1
  obtain ⟨q2, hq2⟩ := hdvd2
  refine sub_modEq_of_int_dvd_add (fib_le_of_le (by omega)) ⟨q1 - q2, ?_⟩
  linarith

/-- For odd `j ≥ 4` and odd `i` with `3 * j < i < 4 * j`,
`fibPowMod j 1 i = Nat.fib (4 * j - i)`. -/
theorem fibPowMod_one_of_odd_upper_odd {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j)
    (h3i : 3 * j < i) (hi4 : i < 4 * j) (hio : Odd i) :
    fibPowMod j 1 i = Nat.fib (4 * j - i) := by
  rw [fibPowMod_eq_iff (by omega), pow_one]
  refine ⟨fib_lt_of_lt_of_four_le hj (by omega), ?_⟩
  have hdvd1 := int_fib_two_mul_add_dvd_of_odd hj hjo (i - 2 * j)
  rw [show 2 * j + (i - 2 * j) = i by omega] at hdvd1
  have hdvd2 := int_fib_add_sub_dvd j (i - 3 * j) (by omega)
  have hidx1 : j + (i - 3 * j) = i - 2 * j := by omega
  have hidx2 : j - (i - 3 * j) = 4 * j - i := by omega
  have hro : Odd (i - 3 * j + 1) := by
    obtain ⟨m, rfl⟩ := hjo
    obtain ⟨k, rfl⟩ := hio
    refine ⟨k - 3 * m - 1, ?_⟩
    omega
  rw [hidx1, hidx2, hro.neg_one_pow] at hdvd2
  obtain ⟨q1, hq1⟩ := hdvd1
  obtain ⟨q2, hq2⟩ := hdvd2
  refine modEq_of_int_dvd_sub ⟨q1 - q2, ?_⟩
  linarith

/-- Unified formula for `fibPowMod j 1 i` over a full fundamental period `i < 4 * j` when `j ≥ 4`
is odd. -/
theorem fibPowMod_one_eq_of_odd {j i : ℕ} (hj : 4 ≤ j) (hjo : Odd j) (hi : i < 4 * j) :
    fibPowMod j 1 i =
      if i < j then Nat.fib i
      else if i = j then 0
      else if i < 2 * j then
        if Even i then Nat.fib (2 * j - i) else Nat.fib j - Nat.fib (2 * j - i)
      else if i = 2 * j then 0
      else if i < 3 * j then Nat.fib j - Nat.fib (i - 2 * j)
      else if i = 3 * j then 0
      else if Even i then Nat.fib j - Nat.fib (4 * j - i)
      else Nat.fib (4 * j - i) := by
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact fibPowMod_one_of_odd_lt hj hjo h1
  · subst h2
    exact fibPowMod_one_of_odd_eq hj hjo
  · exact fibPowMod_one_of_odd_mid_even hj hjo (by omega) h3 h4
  · exact fibPowMod_one_of_odd_mid_odd hj hjo (by omega) h3 (Nat.not_even_iff_odd.mp h4)
  · subst h5
    exact fibPowMod_one_of_odd_two_mul hj hjo
  · exact fibPowMod_one_of_odd_two_to_three hj hjo (by omega) h6
  · subst h7
    exact fibPowMod_one_of_odd_three_mul hj hjo
  · exact fibPowMod_one_of_odd_upper_even hj hjo (by omega) hi h8
  · exact fibPowMod_one_of_odd_upper_odd hj hjo (by omega) hi (Nat.not_even_iff_odd.mp h8)

/-- For odd `j ≥ 4`, `fibPowMod j 1` is periodic with period `4 * j`. -/
theorem periodic_fibPowMod_one_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    Function.Periodic (fibPowMod j 1) (4 * j) := by
  have h0 : Nat.fib (4 * j) ≡ 0 [MOD Nat.fib j] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.fib_dvd j (4 * j) (dvd_mul_left j 4))
  have h1 : Nat.fib (1 + 4 * j) ≡ 1 [MOD Nat.fib j] := by
    obtain ⟨q1, hq1⟩ := int_fib_two_mul_add_dvd_of_odd hj hjo (2 * j + 1)
    obtain ⟨q2, hq2⟩ := int_fib_two_mul_add_dvd_of_odd hj hjo 1
    have hidx : 2 * j + (2 * j + 1) = 1 + 4 * j := by omega
    rw [hidx] at hq1
    rw [Nat.fib_one] at hq2
    have hdvd : (Nat.fib j : ℤ) ∣ (Nat.fib (1 + 4 * j) : ℤ) - (1 : ℤ) := by
      refine ⟨q1 - q2, ?_⟩
      have hq2' : (Nat.fib (2 * j + 1) : ℤ) + 1 = (Nat.fib j : ℤ) * q2 := by
        simpa using hq2
      linarith
    exact (modEq_of_int_dvd_sub hdvd).symm
  intro i
  simp only [fibPowMod_def, pow_one]
  exact fib_modEq_shift h0 h1 i

/-- For odd `j ≥ 4`, the minimum period `fibMinPeriod j 1` equals `4 * j`. -/
theorem fibMinPeriod_one_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibMinPeriod j 1 = 4 * j := by
  rw [fibMinPeriod_eq_iff (by omega)]
  refine ⟨periodic_fibPowMod_one_of_odd hj hjo, fun d hd hlt hper ↦ ?_⟩
  have hd0 : fibPowMod j 1 d = 0 := by
    have h := hper 0
    simpa [fibPowMod_zero_index j le_rfl] using h
  have hd1 : fibPowMod j 1 (d + 1) = 1 := by
    have h := hper 1
    have h1 : fibPowMod j 1 1 = 1 := by
      rw [fibPowMod_one_of_odd_lt hj hjo (by omega : 1 < j), Nat.fib_one]
    rw [Nat.add_comm 1 d, h1] at h
    exact h
  have hfib_gt_three : 3 < Nat.fib j := by
    have hj5 : 5 ≤ j := by
      obtain ⟨m, rfl⟩ := hjo
      omega
    calc
      3 < Nat.fib 5 := by decide
      _ ≤ Nat.fib j := Nat.fib_mono hj5
  rcases lt_trichotomy d j with hdj | heq | hjd
  · rw [fibPowMod_one_of_odd_lt hj hjo hdj] at hd0
    have hd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr hd
    omega
  · subst d
    have h_even_j1 : Even (j + 1) := hjo.add_one
    rw [fibPowMod_one_of_odd_mid_even hj hjo (by omega) (by omega) h_even_j1,
      show 2 * j - (j + 1) = j - 1 by omega] at hd1
    have hgt1 : 1 < Nat.fib (j - 1) := by
      calc
        1 < Nat.fib 3 := by decide
        _ ≤ Nat.fib (j - 1) := Nat.fib_mono (by omega)
    omega
  · rcases lt_trichotomy d (2 * j) with hd2j | rfl | h2jd
    · rcases Nat.even_or_odd d with hde | hdo
      · rw [fibPowMod_one_of_odd_mid_even hj hjo hjd hd2j hde] at hd0
        have hpos_sub : 0 < Nat.fib (2 * j - d) := Nat.fib_pos.mpr (by omega)
        omega
      · rw [fibPowMod_one_of_odd_mid_odd hj hjo hjd hd2j hdo] at hd0
        have hlt_sub : Nat.fib (2 * j - d) < Nat.fib j :=
          fib_lt_of_lt_of_four_le hj (by omega)
        omega
    · rw [fibPowMod_one_of_odd_two_to_three hj hjo (by omega) (by omega),
        show 2 * j + 1 - 2 * j = 1 by omega, Nat.fib_one] at hd1
      omega
    · rcases lt_trichotomy d (3 * j) with hd3j | rfl | h3jd
      · rw [fibPowMod_one_of_odd_two_to_three hj hjo h2jd hd3j] at hd0
        have hlt_sub : Nat.fib (d - 2 * j) < Nat.fib j :=
          fib_lt_of_lt_of_four_le hj (by omega)
        omega
      · have h_even_3j1 : Even (3 * j + 1) := by
          obtain ⟨m, rfl⟩ := hjo
          exact ⟨3 * m + 2, by omega⟩
        rw [fibPowMod_one_of_odd_upper_even hj hjo (by omega) (by omega) h_even_3j1,
          show 4 * j - (3 * j + 1) = j - 1 by omega] at hd1
        have hrec_j : Nat.fib j = Nat.fib (j - 2) + Nat.fib (j - 1) := by
          have hj_eq : j = (j - 2) + 2 := by omega
          have hj1_eq : j - 1 = (j - 2) + 1 := by omega
          conv_lhs => rw [hj_eq]
          rw [hj1_eq, Nat.fib_add_two]
        have hj5 : 5 ≤ j := by
          obtain ⟨m, rfl⟩ := hjo
          omega
        have hgt1 : 1 < Nat.fib (j - 2) := by
          calc
            1 < Nat.fib 3 := by decide
            _ ≤ Nat.fib (j - 2) := Nat.fib_mono (by omega)
        omega
      · rcases Nat.even_or_odd d with hde | hdo
        · rw [fibPowMod_one_of_odd_upper_even hj hjo h3jd hlt hde] at hd0
          have hlt_sub : Nat.fib (4 * j - d) < Nat.fib j :=
            fib_lt_of_lt_of_four_le hj (by omega)
          omega
        · rw [fibPowMod_one_of_odd_upper_odd hj hjo h3jd hlt hdo] at hd0
          have hpos_sub : 0 < Nat.fib (4 * j - d) := Nat.fib_pos.mpr (by omega)
          omega

/-! ### Unified Periodicity and Shifted-Index Corollaries -/

/-- For every `j ≥ 4`, `fibMinPeriod j 1` equals `2 * j` when `j` is even and `4 * j` when `j` is
odd. -/
theorem fibMinPeriod_one_of_four_le {j : ℕ} (hj : 4 ≤ j) :
    fibMinPeriod j 1 = if Even j then 2 * j else 4 * j := by
  split_ifs with hje
  · exact fibMinPeriod_one_of_even hj hje
  · exact fibMinPeriod_one_of_odd hj (Nat.not_even_iff_odd.mp hje)

/-- For every `j ≥ 4`, `fibPowMod j 1 (j + 1) = Nat.fib (j - 1)`. -/
theorem fibPowMod_one_add_one {j : ℕ} (hj : 4 ≤ j) :
    fibPowMod j 1 (j + 1) = Nat.fib (j - 1) := by
  rcases Nat.even_or_odd j with hje | hjo
  · rw [fibPowMod_one_of_even_odd hj hje (by omega) (by omega) hje.add_one]
    congr 1
    omega
  · rw [fibPowMod_one_of_odd_mid_even hj hjo (by omega) (by omega) hjo.add_one]
    congr 1
    omega

/-- For even `j ≥ 4`, `fibPowMod j 1 (j + 1) = Nat.fib (j - 1)`. -/
theorem fibPowMod_one_succ_of_even {j : ℕ} (hj : 4 ≤ j) (hje : Even j) :
    fibPowMod j 1 (j + 1) = Nat.fib (j - 1) := by
  rw [fibPowMod_one_of_even_odd hj hje (by omega) (by omega) hje.add_one]
  congr 1
  omega

/-- For odd `j ≥ 4`, `fibPowMod j 1 (2 * j + 1) = Nat.fib j - 1`. -/
theorem fibPowMod_one_two_mul_add_one_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibPowMod j 1 (2 * j + 1) = Nat.fib j - 1 := by
  rw [fibPowMod_one_of_odd_two_to_three hj hjo (by omega) (by omega)]
  simp

/-- For odd `j ≥ 4`, `fibPowMod j 1 (3 * j + 1) = Nat.fib j - Nat.fib (j - 1)`. -/
theorem fibPowMod_one_three_mul_add_one_of_odd {j : ℕ} (hj : 4 ≤ j) (hjo : Odd j) :
    fibPowMod j 1 (3 * j + 1) = Nat.fib j - Nat.fib (j - 1) := by
  have hev : Even (3 * j + 1) := by
    obtain ⟨m, rfl⟩ := hjo
    exact ⟨3 * m + 2, by omega⟩
  rw [fibPowMod_one_of_odd_upper_even hj hjo (by omega) (by omega) hev]
  congr 2
  omega

/-! ### Small-modulus examples `j ∈ {4, 5, 6, 7}` -/

/-- Explicit periodic residue table for `j = 4`, `F_4 = 3`:
`[0, 1, 1, 2, 0, 2, 2, 1]`. -/
theorem fibPowMod_four_one_eq (i : ℕ) :
    fibPowMod 4 1 i = [0, 1, 1, 2, 0, 2, 2, 1].getD (i % 8) 0 := by
  have hper : Function.Periodic (fibPowMod 4 1) 8 :=
    periodic_fibPowMod_one_of_even (by decide) (by decide)
  rw [← hper.map_mod_nat i]
  have hlt : i % 8 < 8 := Nat.mod_lt i (by decide)
  generalize i % 8 = r at hlt ⊢
  interval_cases r <;> decide

/-- Explicit periodic residue table for `j = 5`, `F_5 = 5`:
`[0, 1, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 0, 2, 2, 4, 1]`. -/
theorem fibPowMod_five_one_eq (i : ℕ) :
    fibPowMod 5 1 i =
      [0, 1, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 0, 2, 2, 4, 1].getD (i % 20) 0 := by
  have hper : Function.Periodic (fibPowMod 5 1) 20 :=
    periodic_fibPowMod_one_of_odd (by decide) (by decide)
  rw [← hper.map_mod_nat i]
  have hlt : i % 20 < 20 := Nat.mod_lt i (by decide)
  generalize i % 20 = r at hlt ⊢
  interval_cases r <;> decide

/-- Explicit periodic residue table for `j = 6`, `F_6 = 8`:
`[0, 1, 1, 2, 3, 5, 0, 5, 5, 2, 7, 1]`. -/
theorem fibPowMod_six_one_eq (i : ℕ) :
    fibPowMod 6 1 i = [0, 1, 1, 2, 3, 5, 0, 5, 5, 2, 7, 1].getD (i % 12) 0 := by
  have hper : Function.Periodic (fibPowMod 6 1) 12 :=
    periodic_fibPowMod_one_of_even (by decide) (by decide)
  rw [← hper.map_mod_nat i]
  have hlt : i % 12 < 12 := Nat.mod_lt i (by decide)
  generalize i % 12 = r at hlt ⊢
  interval_cases r <;> decide

/-- Explicit periodic residue table for `j = 7`, `F_7 = 13`:
`[0, 1, 1, 2, 3, 5, 8, 0, 8, 8, 3, 11, 1, 12, 0, 12, 12, 11, 10, 8, 5, 0, 5, 5, 10, 2, 12, 1]`. -/
theorem fibPowMod_seven_one_eq (i : ℕ) :
    fibPowMod 7 1 i =
      [0, 1, 1, 2, 3, 5, 8, 0, 8, 8, 3, 11, 1, 12, 0, 12, 12, 11, 10, 8, 5, 0, 5, 5, 10, 2,
        12, 1].getD (i % 28) 0 := by
  have hper : Function.Periodic (fibPowMod 7 1) 28 :=
    periodic_fibPowMod_one_of_odd (by decide) (by decide)
  rw [← hper.map_mod_nat i]
  have hlt : i % 28 < 28 := Nat.mod_lt i (by decide)
  generalize i % 28 = r at hlt ⊢
  interval_cases r <;> decide

/-- Bundled residue tables for `j ∈ {4, 5, 6, 7}` at `e = 1`. -/
theorem fibPowMod_one_small_cases (i : ℕ) :
    fibPowMod 4 1 i = [0, 1, 1, 2, 0, 2, 2, 1].getD (i % 8) 0 ∧
    fibPowMod 5 1 i =
      [0, 1, 1, 2, 3, 0, 3, 3, 1, 4, 0, 4, 4, 3, 2, 0, 2, 2, 4, 1].getD (i % 20) 0 ∧
    fibPowMod 6 1 i = [0, 1, 1, 2, 3, 5, 0, 5, 5, 2, 7, 1].getD (i % 12) 0 ∧
    fibPowMod 7 1 i =
      [0, 1, 1, 2, 3, 5, 8, 0, 8, 8, 3, 11, 1, 12, 0, 12, 12, 11, 10, 8, 5, 0, 5, 5, 10, 2,
        12, 1].getD (i % 28) 0 :=
  ⟨fibPowMod_four_one_eq i, fibPowMod_five_one_eq i, fibPowMod_six_one_eq i,
    fibPowMod_seven_one_eq i⟩

/-- Minimum period `π(F_4, 1) = 8`. -/
@[simp, grind =]
theorem fibMinPeriod_four_one : fibMinPeriod 4 1 = 8 :=
  fibMinPeriod_one_of_even (by decide) (by decide)

/-- Minimum period `π(F_5, 1) = 20`. -/
@[simp, grind =]
theorem fibMinPeriod_five_one : fibMinPeriod 5 1 = 20 :=
  fibMinPeriod_one_of_odd (by decide) (by decide)

/-- Minimum period `π(F_6, 1) = 12`. -/
@[simp, grind =]
theorem fibMinPeriod_six_one : fibMinPeriod 6 1 = 12 :=
  fibMinPeriod_one_of_even (by decide) (by decide)

/-- Minimum period `π(F_7, 1) = 28`. -/
@[simp, grind =]
theorem fibMinPeriod_seven_one : fibMinPeriod 7 1 = 28 :=
  fibMinPeriod_one_of_odd (by decide) (by decide)

/-- Bundled minimum periods for `j ∈ {4, 5, 6, 7}` at `e = 1`. -/
theorem fibMinPeriod_one_small_cases :
    fibMinPeriod 4 1 = 8 ∧ fibMinPeriod 5 1 = 20 ∧
      fibMinPeriod 6 1 = 12 ∧ fibMinPeriod 7 1 = 28 :=
  ⟨fibMinPeriod_four_one, fibMinPeriod_five_one, fibMinPeriod_six_one, fibMinPeriod_seven_one⟩

end Papers.arxiv_2204_00234
