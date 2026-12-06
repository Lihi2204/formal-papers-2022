module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture on shifted
   primes with large prime factors", arXiv:2208.11316, https://arxiv.org/abs/2208.11316.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.MikawaEquidistribution
public import PaperLib.NumberTheory.Sieve.ShiftedPrimeFactors
public import Mathlib.Data.Nat.MaxPrimeFac

import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution

/-!
# Shifted-Prime Large-Factor Counts, Progression Reductions, and Mikawa Band Functions

Uniform-cutoff shifted-prime large-factor finsets and counting functions $T'_c(x)$ paired with the
canonical shifted-prime large-factor carrier $T_c(x)$ (`Nat.shiftedPrimeLargeFactorCount x c`),
arithmetic progression upper bounds and high-exponent fiberwise identities, the Chen–Chen
conjecture on shifted primes, an unconditional proof under standard Lean axioms of Wu's asymptotic
comparison $T_c(x) = T'_c(x) + O(x \log \log x / (\log x)^2)$ via Brun–Titchmarsh and refined
Mertens estimates, and strict-monotonicity band functions for progression equidistribution beyond
$x^{1/2}$ derived from `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution_congrOne`.

## Main declarations

- `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorFinset`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount`: finite sets and counting
  functions $T'_c(x) = \#\{p \le x : P^+(p - 1) \ge x^c\}$, together with prime-counting ratio
  bounds, comparison with the canonical `Nat.shiftedPrimeLargeFactorFinset` and
  `Nat.shiftedPrimeLargeFactorCount` ($T_c(x) = \#\{p \le x : P^+(p - 1) \ge p^c\}$), and the
  concrete benchmark evaluation $T_{1/2}(5) = 1$.
- `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_le_sum_primeCountingMod`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_eq_sum_primeCountingMod`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_le_inv_mul_log_sum`:
  progression-sum upper bound for $c > 0$, exact equality for $1 / 2 \le c < 1$, and
  logarithmic-weight upper bound with prefactor $1 / (c \log x)$.
- `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt`,
  `Papers.arxiv_2208_11316.chenChenShiftedPrimeConjectureAt_iff_eventually_ge`,
  `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjecture`: formal statement of the Chen–Chen
  conjecture at index $k$, its $\varepsilon$-eventual lower-bound characterization, and the global
  conjecture across $k \ge 1$.
- `Papers.arxiv_2208_11316.exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le`,
  `Papers.arxiv_2208_11316.isBigO_shiftedPrimeLargeFactorCount_sub_uniform`,
  `Papers.arxiv_2208_11316.exists_shiftedPrimeLargeFactorCount_le_inv_mul_log_sum_add`:
  unconditional proof under standard Lean axioms that
  $|T_c(x) - T'_c(x)| \ll_c x \log \log x / (\log x)^2$ for $0 < c < 1$, together with the
  resulting logarithmic progression-sum upper bound for $T_c(x)$.
- `Papers.arxiv_2208_11316.exists_mikawa_band_functions_of_mem_Ioo`,
  `Papers.arxiv_2208_11316.exists_mikawa_band_functions`,
  `Papers.arxiv_2208_11316.not_exists_mikawa_band_functions_of_one_le`: strictly
  antitone/monotone Baker–Harman–Mikawa progression band functions on $(0, 17 / 32)$ for
  $\varepsilon \in (0, 1)$ and in unparameterized form, paired with the $\varepsilon \ge 1$
  counterexample under standard Lean axioms.

## Source correspondence

`main.tex`:
- Section 1, lines 91, 102 (`T_c(x)` via canonical `Nat.shiftedPrimeLargeFactorFinset`,
  `Nat.shiftedPrimeLargeFactorCount`, `Nat.mem_shiftedPrimeLargeFactorFinset_iff`,
  `Nat.shiftedPrimeLargeFactorCount_anti_right`), and Section 2, line 159 (`T'_c(x)`):
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorFinset`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorFinset_def`,
  `Papers.arxiv_2208_11316.mem_shiftedPrimeUniformLargeFactorFinset_iff`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_def`,
  `Papers.arxiv_2208_11316.shiftedPrimeLargeFactorCount_of_lt_two`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_of_lt_two`,
  `Papers.arxiv_2208_11316.shiftedPrimeLargeFactorCount_le_primeCounting`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_le_primeCounting`,
  `Papers.arxiv_2208_11316.shiftedPrimeLargeFactorCount_div_primeCounting_nonneg`,
  `Papers.arxiv_2208_11316.shiftedPrimeLargeFactorCount_div_primeCounting_le_one`,
  `Papers.arxiv_2208_11316.isBoundedUnder_le_shiftedPrimeLargeFactorCount_div_primeCounting`,
  `Papers.arxiv_2208_11316.isCoboundedUnder_le_shiftedPrimeLargeFactorCount_div_primeCounting`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorFinset_subset`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_le`,
  `Papers.arxiv_2208_11316.shiftedPrimeLargeFactorCount_half_five`.
- Conjecture 1.1 (`\label{conje1}`, lines 118–120):
  `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt`,
  `Papers.arxiv_2208_11316.chenChenShiftedPrimeConjectureAt_def`,
  `Papers.arxiv_2208_11316.chenChenShiftedPrimeConjectureAt_iff_eventually_ge`,
  `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjecture`,
  `Papers.arxiv_2208_11316.chenChenShiftedPrimeConjecture_def`.
- Lemma 2.3 (`\label{lem3}`, lines 158–162) and Display `\label{eq2-1}` (lines 178–185, recording
  the sharp $1 / (c \log x)$ prefactor from $\log q \ge c \log x$ used at line 238):
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_le_sum_primeCountingMod`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_eq_sum_primeCountingMod`,
  `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount_le_inv_mul_log_sum`,
  `Papers.arxiv_2208_11316.exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le`,
  `Papers.arxiv_2208_11316.isBigO_shiftedPrimeLargeFactorCount_sub_uniform`,
  `Papers.arxiv_2208_11316.exists_shiftedPrimeLargeFactorCount_le_inv_mul_log_sum_add`.
- Lemma 2.4 (`\label{lem4}`, lines 165–171):
  `Papers.arxiv_2208_11316.exists_mikawa_band_functions_of_mem_Ioo`,
  `Papers.arxiv_2208_11316.exists_mikawa_band_functions`,
  `Papers.arxiv_2208_11316.not_exists_mikawa_band_functions_of_one_le`.

## Formalization notes

In Lemma 2.4 (`\label{lem4}`, lines 168–170), the `"Moreover, for any fixed \varepsilon > 0"`
refinement combining $K_1(\theta) > 0$ on $(0, 17 / 32)$ with $K_1(1 / 2) = 1 - \varepsilon$
requires $\varepsilon < 1$, because $1 / 2 \in (0, 17 / 32)$ forces $1 - \varepsilon = K_1(1 / 2) >
0$. This boundary condition is witnessed by
`Papers.arxiv_2208_11316.not_exists_mikawa_band_functions_of_one_le` for $\varepsilon \ge 1$ and
repaired on $\varepsilon \in (0, 1)$ by
`Papers.arxiv_2208_11316.exists_mikawa_band_functions_of_mem_Ioo`, while the unparameterized
first sentence holds as stated via `Papers.arxiv_2208_11316.exists_mikawa_band_functions`.
-/

public section

namespace Papers.arxiv_2208_11316

open Filter Finset

/-! ### 1. Shifted-Prime Large-Factor Finsets and Counting Functions -/

section ShiftedPrimeDefs

/-- Finite set of primes $p \le \lfloor x \rfloor_+$ whose shifted value $p - 1$ has greatest prime
factor $P^+(p - 1) \ge x^c$. -/
noncomputable def shiftedPrimeUniformLargeFactorFinset (c x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ x ^ c ≤ ((p - 1).maxPrimeFac : ℝ))

/-- Definitional equation for `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorFinset`. -/
theorem shiftedPrimeUniformLargeFactorFinset_def (c x : ℝ) :
    shiftedPrimeUniformLargeFactorFinset c x =
      (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ x ^ c ≤ ((p - 1).maxPrimeFac : ℝ)) := by rfl

/-- Real-threshold membership characterization of
`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorFinset`. -/
@[simp, grind =]
theorem mem_shiftedPrimeUniformLargeFactorFinset_iff {c x : ℝ} {p : ℕ} :
    p ∈ shiftedPrimeUniformLargeFactorFinset c x ↔
      p.Prime ∧ (p : ℝ) ≤ x ∧ x ^ c ≤ ((p - 1).maxPrimeFac : ℝ) := by
  rw [shiftedPrimeUniformLargeFactorFinset_def, Finset.mem_filter, Nat.mem_primesLE]
  refine ⟨fun ⟨⟨hpx, hp⟩, hc⟩ ↦ ⟨hp, ?_, hc⟩, fun ⟨hp, hpx, hc⟩ ↦ ⟨⟨?_, hp⟩, hc⟩⟩
  · by_cases hx0 : 0 ≤ x
    · exact (Nat.le_floor_iff hx0).mp hpx
    · rw [Nat.floor_of_nonpos (not_le.mp hx0).le] at hpx
      exact absurd hpx (by have := hp.two_le; omega)
  · exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg p) hpx)).mpr hpx

/-- Uniform-cutoff counting function
$T'_c(x) = \#\{p \le x : p \text{ prime},\, P^+(p - 1) \ge x^c\}$. -/
noncomputable def shiftedPrimeUniformLargeFactorCount (c x : ℝ) : ℕ :=
  (shiftedPrimeUniformLargeFactorFinset c x).card

/-- Definitional equation for `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount`. -/
theorem shiftedPrimeUniformLargeFactorCount_def (c x : ℝ) :
    shiftedPrimeUniformLargeFactorCount c x =
      (shiftedPrimeUniformLargeFactorFinset c x).card := by rfl

/-- Below $2$, no prime is at most $x$, so `Nat.shiftedPrimeLargeFactorCount x c` vanishes. -/
theorem shiftedPrimeLargeFactorCount_of_lt_two {c x : ℝ} (hx : x < 2) :
    Nat.shiftedPrimeLargeFactorCount x c = 0 := by
  rw [Nat.shiftedPrimeLargeFactorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases Nat.mem_shiftedPrimeLargeFactorFinset_iff.mp hp with ⟨hpr, hpx, _⟩
  linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le]

/-- Below $2$, no prime is at most $x$, so
`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x` vanishes. -/
theorem shiftedPrimeUniformLargeFactorCount_of_lt_two {c x : ℝ} (hx : x < 2) :
    shiftedPrimeUniformLargeFactorCount c x = 0 := by
  rw [shiftedPrimeUniformLargeFactorCount_def, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp with ⟨hpr, hpx, _⟩
  linarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le]

/-- Every shifted prime counted by `Nat.shiftedPrimeLargeFactorCount x c` is a prime up to
$\lfloor x \rfloor_+$. -/
theorem shiftedPrimeLargeFactorCount_le_primeCounting (c x : ℝ) :
    Nat.shiftedPrimeLargeFactorCount x c ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.shiftedPrimeLargeFactorCount_def, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Nat.mem_shiftedPrimeLargeFactorFinset_iff.mp hp with ⟨hpr, hpx, _⟩
  exact Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff (le_trans (Nat.cast_nonneg p) hpx)).mpr hpx, hpr⟩

/-- Every shifted prime counted by
`Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount c x` is a prime up to
$\lfloor x \rfloor_+$. -/
theorem shiftedPrimeUniformLargeFactorCount_le_primeCounting (c x : ℝ) :
    shiftedPrimeUniformLargeFactorCount c x ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [shiftedPrimeUniformLargeFactorCount_def, shiftedPrimeUniformLargeFactorFinset_def,
    ← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Nonnegativity of the shifted-prime density ratio $T_c(x) / \pi(\lfloor x \rfloor_+)$. -/
theorem shiftedPrimeLargeFactorCount_div_primeCounting_nonneg (c x : ℝ) :
    0 ≤ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  positivity

/-- Universal upper bound $T_c(x) / \pi(\lfloor x \rfloor_+) \le 1$ across all real $x$. -/
theorem shiftedPrimeLargeFactorCount_div_primeCounting_le_one (c x : ℝ) :
    (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 1 := by
  rcases eq_or_ne (Nat.primeCounting ⌊x⌋₊) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))]
    exact_mod_cast shiftedPrimeLargeFactorCount_le_primeCounting c x

/-- Eventual upper boundedness of $T_c(x) / \pi(\lfloor x \rfloor_+)$ along `Filter.atTop`,
ensuring `Filter.limsup` is well-behaved without junk defaults. -/
theorem isBoundedUnder_le_shiftedPrimeLargeFactorCount_div_primeCounting (c : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦
        (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, shiftedPrimeLargeFactorCount_div_primeCounting_le_one c⟩

/-- Coboundedness of $T_c(x) / \pi(\lfloor x \rfloor_+)$ under `(· ≤ ·)` along `Filter.atTop`
from global nonnegativity. -/
theorem isCoboundedUnder_le_shiftedPrimeLargeFactorCount_div_primeCounting (c : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun x : ℝ ↦
        (Nat.shiftedPrimeLargeFactorCount x c : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop
    (shiftedPrimeLargeFactorCount_div_primeCounting_nonneg c)

/-- For $c \ge 0$, every prime $p \le x$ with $P^+(p - 1) \ge x^c$ also satisfies
$P^+(p - 1) \ge p^c$. -/
theorem shiftedPrimeUniformLargeFactorFinset_subset {c x : ℝ} (hc : 0 ≤ c) :
    shiftedPrimeUniformLargeFactorFinset c x ⊆ Nat.shiftedPrimeLargeFactorFinset x c := by
  intro p hp
  rcases mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp with ⟨hpr, hpx, hxc⟩
  exact Nat.mem_shiftedPrimeLargeFactorFinset_iff.mpr
    ⟨hpr, hpx, (Real.rpow_le_rpow (Nat.cast_nonneg p) hpx hc).trans hxc⟩

/-- For $c \ge 0$, the uniform-cutoff count $T'_c(x)$ is at most $T_c(x)$. -/
theorem shiftedPrimeUniformLargeFactorCount_le {c x : ℝ} (hc : 0 ≤ c) :
    shiftedPrimeUniformLargeFactorCount c x ≤ Nat.shiftedPrimeLargeFactorCount x c := by
  rw [shiftedPrimeUniformLargeFactorCount_def, Nat.shiftedPrimeLargeFactorCount_def]
  exact Finset.card_le_card (shiftedPrimeUniformLargeFactorFinset_subset hc)

/-- Concrete benchmark evaluation: at $c = 1 / 2$ and $x = 5$, among primes $p \in \{2, 3, 5\}$
only $p = 3$ ($P^+(2) = 2 \ge \sqrt{3}$) satisfies $P^+(p - 1) \ge p^{1/2}$, whereas $P^+(1) = 1 <
\sqrt{2}$ and $P^+(4) = 2 < \sqrt{5}$. -/
theorem shiftedPrimeLargeFactorCount_half_five :
    Nat.shiftedPrimeLargeFactorCount 5 (1 / 2) = 1 := by
  rw [Nat.shiftedPrimeLargeFactorCount_def]
  suffices hset : Nat.shiftedPrimeLargeFactorFinset 5 (1 / 2) = {3} by
    rw [hset, Finset.card_singleton]
  have h2_eq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext p
  rw [Nat.mem_shiftedPrimeLargeFactorFinset_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hpr, hp5, hfac⟩ ↦ ?_, ?_⟩
  · have hp_le : p ≤ 5 := by exact_mod_cast hp5
    have hp_ge : 2 ≤ p := hpr.two_le
    interval_cases p
    · exfalso
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      norm_num at hfac
      linarith
    · rfl
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hpr
    · exfalso
      have hm : (4 : ℕ).maxPrimeFac = 2 := by
        simpa [Nat.Prime.maxPrimeFac_eq_self Nat.prime_two] using
          Nat.maxPrimeFac_pow (k := 2) (by decide) 2
      norm_num [hm] at hfac
      have hgt : (2 : ℝ) < (5 : ℝ) ^ (1 / 2 : ℝ) := by
        nth_rw 1 [h2_eq]
        exact Real.rpow_lt_rpow (x := 4) (y := 5) (z := 1 / 2)
          (by norm_num) (by norm_num) (by norm_num)
      linarith
  · rintro rfl
    refine ⟨Nat.prime_three, by norm_num, ?_⟩
    norm_num [Nat.Prime.maxPrimeFac_eq_self Nat.prime_two]
    nth_rw 2 [h2_eq]
    exact Real.rpow_le_rpow (x := 3) (y := 4) (z := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)

end ShiftedPrimeDefs

/-! ### 2. Progression-Sum Upper Bounds and High-Exponent Equality -/

section ProgressionSumBounds

/-- For $c > 0$ and $x > 1$, the uniform-cutoff count $T'_c(x)$ is bounded above by the sum of
progression prime counts $\pi(x; q, 1)$ over primes $x^c \le q \le x$. -/
theorem shiftedPrimeUniformLargeFactorCount_le_sum_primeCountingMod {c x : ℝ}
    (hc0 : 0 < c) (hx1 : 1 < x) :
    (shiftedPrimeUniformLargeFactorCount c x : ℝ) ≤
      ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ)),
        (Nat.primeCountingMod x q 1 : ℝ) := by
  let Qset := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ))
  have h1_lt_xc : 1 < x ^ c := Real.one_lt_rpow hx1 hc0
  have hsub : shiftedPrimeUniformLargeFactorFinset c x ⊆
      Qset.biUnion (fun q ↦ Nat.primesCongrOne q x) := by
    intro p hp
    rcases mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp with ⟨hpr, hpx, hxc⟩
    let q : ℕ := (p - 1).maxPrimeFac
    have hq_gt1 : 1 < q := by
      have : (1 : ℝ) < (q : ℝ) := h1_lt_xc.trans_le hxc
      exact_mod_cast this
    have hp1_gt1 : 1 < p - 1 := Nat.one_lt_maxPrimeFac_iff.mp hq_gt1
    have hq_prime : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hp1_gt1
    have hq_dvd : q ∣ p - 1 := Nat.maxPrimeFac_dvd
    have hq_le_x : q ≤ ⌊x⌋₊ :=
      (Nat.maxPrimeFac_le.trans (Nat.sub_le p 1)).trans
        ((Nat.le_floor_iff (by linarith)).mpr hpx)
    have hq_mem : q ∈ Qset :=
      Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_le_x, hq_prime⟩, hxc⟩
    have hp_congr : p ∈ Nat.primesCongrOne q x :=
      Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mpr
        ⟨Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, hq_dvd⟩, hpx⟩
    exact Finset.mem_biUnion.mpr ⟨q, hq_mem, hp_congr⟩
  have hcard : shiftedPrimeUniformLargeFactorCount c x ≤
      ∑ q ∈ Qset, Nat.primeCountingMod x q 1 := by
    rw [shiftedPrimeUniformLargeFactorCount_def]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [Nat.primeCountingMod_one_right]
  exact_mod_cast hcard

/-- For $1 / 2 \le c < 1$ and $x > 1$, every shifted prime $p - 1$ ($p \le x$) has at most one
prime divisor $q \ge x^c$, yielding the exact identity
$T'_c(x) = \sum_{x^c \le q \le x} \pi(x; q, 1)$. -/
theorem shiftedPrimeUniformLargeFactorCount_eq_sum_primeCountingMod {c x : ℝ}
    (hc_half : 1 / 2 ≤ c) (hc1 : c < 1) (hx1 : 1 < x) :
    (shiftedPrimeUniformLargeFactorCount c x : ℝ) =
      ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ)),
        (Nat.primeCountingMod x q 1 : ℝ) := by
  let S := shiftedPrimeUniformLargeFactorFinset c x
  let Qset := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ))
  have hc0 : 0 < c := by linarith
  have h1_lt_xc : 1 < x ^ c := Real.one_lt_rpow hx1 hc0
  have hmaps : ∀ p ∈ S, (p - 1).maxPrimeFac ∈ Qset := by
    intro p hp
    rcases mem_shiftedPrimeUniformLargeFactorFinset_iff.mp hp with ⟨hpr, hpx, hxc⟩
    have hq_gt1 : 1 < (p - 1).maxPrimeFac := by
      have : (1 : ℝ) < ((p - 1).maxPrimeFac : ℝ) := h1_lt_xc.trans_le hxc
      exact_mod_cast this
    have hq_prime : (p - 1).maxPrimeFac.Prime :=
      Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_maxPrimeFac_iff.mp hq_gt1)
    have hq_le : (p - 1).maxPrimeFac ≤ ⌊x⌋₊ :=
      (Nat.maxPrimeFac_le.trans (Nat.sub_le p 1)).trans
        ((Nat.le_floor_iff (by linarith)).mpr hpx)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_le, hq_prime⟩, hxc⟩
  have hfiber : ∀ q ∈ Qset,
      S.filter (fun p : ℕ ↦ (p - 1).maxPrimeFac = q) = Nat.primesCongrOne q x := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqP, hxc_q⟩
    have hq_prime : q.Prime := (Nat.mem_primesLE.mp hqP).2
    ext p
    rw [Finset.mem_filter, mem_shiftedPrimeUniformLargeFactorFinset_iff,
      Nat.mem_primesCongrOne_iff_isPrimeCongrOne, Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one]
    refine ⟨fun ⟨⟨hpr, hpx, _⟩, heq⟩ ↦ ⟨⟨hpr, heq ▸ Nat.maxPrimeFac_dvd⟩, hpx⟩,
      fun ⟨⟨hpr, hq_dvd⟩, hpx⟩ ↦ ?_⟩
    let m : ℕ := (p - 1) / q
    have hpm_eq : p - 1 = q * m := (Nat.mul_div_cancel' hq_dvd).symm
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hpr.one_lt
    have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, mul_zero] at hpm_eq; omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    have hpc_le_q : (p : ℝ) ^ c ≤ (q : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg p) hpx hc0.le).trans hxc_q
    have hp1c_le_q : (p : ℝ) ^ (1 - c) ≤ (q : ℝ) :=
      ((Real.rpow_le_rpow (Nat.cast_nonneg p) hpx (sub_nonneg.mpr hc1.le)).trans
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))).trans hxc_q
    have hm_lt_q : m < q := by
      have hqm_lt_p : (q : ℝ) * (m : ℝ) < (p : ℝ) := by
        have hcast : ((p - 1 : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hpm_eq
        have hlt : ((p - 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.sub_lt hpr.pos one_pos
        linarith
      have hp_split : (p : ℝ) = (p : ℝ) ^ c * (p : ℝ) ^ (1 - c) := by
        rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
      have hprod_le : (p : ℝ) ≤ (q : ℝ) * (q : ℝ) := by
        rw [hp_split]
        exact mul_le_mul hpc_le_q hp1c_le_q (Real.rpow_nonneg hp_pos.le _) hq_pos.le
      have hmq_real : (m : ℝ) < (q : ℝ) := by nlinarith
      exact_mod_cast hmq_real
    have hmax_eq : (p - 1).maxPrimeFac = q := by
      rw [hpm_eq, Nat.maxPrimeFac_mul hq_prime.ne_zero hm_ne, hq_prime.maxPrimeFac_eq_self]
      exact max_eq_left (Nat.maxPrimeFac_le.trans hm_lt_q.le)
    exact ⟨⟨hpr, hpx, hmax_eq ▸ hxc_q⟩, hmax_eq⟩
  have hnat : shiftedPrimeUniformLargeFactorCount c x =
      ∑ q ∈ Qset, Nat.primeCountingMod x q 1 := by
    change S.card = ∑ q ∈ Qset, Nat.primeCountingMod x q 1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [hfiber q hq, Nat.primeCountingMod_one_right]
  exact_mod_cast hnat

/-- Logarithmic-weight upper bound for $T'_c(x)$ when $c > 0$ and $x > 1$: since $q \ge x^c$
implies $\log q \ge c \log x$, $T'_c(x) \le \frac{1}{c \log x} \sum_{x^c \le q \le x} \pi(x; q, 1)
\log q$. -/
theorem shiftedPrimeUniformLargeFactorCount_le_inv_mul_log_sum {c x : ℝ}
    (hc0 : 0 < c) (hx1 : 1 < x) :
    (shiftedPrimeUniformLargeFactorCount c x : ℝ) ≤
      1 / (c * Real.log x) *
        ∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ)),
          (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ) := by
  let Qset := (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ))
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hclog_pos : 0 < c * Real.log x := mul_pos hc0 hlogx_pos
  calc (shiftedPrimeUniformLargeFactorCount c x : ℝ)
      ≤ ∑ q ∈ Qset, (Nat.primeCountingMod x q 1 : ℝ) :=
        shiftedPrimeUniformLargeFactorCount_le_sum_primeCountingMod hc0 hx1
    _ = 1 / (c * Real.log x) *
          ∑ q ∈ Qset, (Nat.primeCountingMod x q 1 : ℝ) * (c * Real.log x) := by
        rw [← Finset.sum_mul, mul_comm _ (c * Real.log x), ← mul_assoc,
          one_div_mul_cancel hclog_pos.ne', one_mul]
    _ ≤ 1 / (c * Real.log x) *
          ∑ q ∈ Qset, (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ) := by
        gcongr with q hq
        have hxc_le : x ^ c ≤ (q : ℝ) := (Finset.mem_filter.mp hq).2
        simpa [Real.log_rpow hx_pos] using
          Real.log_le_log (Real.rpow_pos_of_pos hx_pos c) hxc_le

end ProgressionSumBounds

/-! ### 3. The Chen–Chen Shifted-Prime Conjecture -/

section ChenChenConjecture

/-- Statement of the Chen–Chen conjecture at integer parameter $k$: for every
$c \in [\frac{1}{k + 1}, \frac{1}{k})$, there exists an error term $E(x) = o(x / \log x)$ as
$x \to \infty$ such that $T_c(x) \ge (1 - \frac{1}{k + 1}) \frac{x}{\log x} + E(x)$ eventually. -/
def ChenChenShiftedPrimeConjectureAt (k : ℕ) : Prop :=
  ∀ c ∈ Set.Ico (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)),
    ∃ E : ℝ → ℝ, E =o[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) ∧
      ∀ᶠ x in Filter.atTop,
        (1 - 1 / ((k : ℝ) + 1)) * (x / Real.log x) + E x ≤
          (Nat.shiftedPrimeLargeFactorCount x c : ℝ)

/-- Definitional characterization of
`Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt`. -/
theorem chenChenShiftedPrimeConjectureAt_def (k : ℕ) :
    ChenChenShiftedPrimeConjectureAt k ↔
      ∀ c ∈ Set.Ico (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)),
        ∃ E : ℝ → ℝ, E =o[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) ∧
          ∀ᶠ x in Filter.atTop,
            (1 - 1 / ((k : ℝ) + 1)) * (x / Real.log x) + E x ≤
              (Nat.shiftedPrimeLargeFactorCount x c : ℝ) :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt k` and the
$\varepsilon$-eventual lower bound $T_c(x) \ge (1 - \frac{1}{k + 1} - \varepsilon)
\frac{x}{\log x}$ across all $\varepsilon > 0$. -/
theorem chenChenShiftedPrimeConjectureAt_iff_eventually_ge (k : ℕ) :
    ChenChenShiftedPrimeConjectureAt k ↔
      ∀ c ∈ Set.Ico (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)),
        ∀ ε > (0 : ℝ), ∀ᶠ x in Filter.atTop,
          (1 - 1 / ((k : ℝ) + 1) - ε) * (x / Real.log x) ≤
            (Nat.shiftedPrimeLargeFactorCount x c : ℝ) := by
  rw [chenChenShiftedPrimeConjectureAt_def]
  let α : ℝ := 1 - 1 / ((k : ℝ) + 1)
  let g : ℝ → ℝ := fun x ↦ x / Real.log x
  refine ⟨fun h c hc ε hε ↦ ?_, fun h c hc ↦ ?_⟩
  · obtain ⟨E, hEo, hE_ev⟩ := h c hc
    filter_upwards [hE_ev, hEo.bound hε, Filter.eventually_gt_atTop (1 : ℝ)] with x hx_lo hx_bd hx1
    have hg_pos : 0 < g x := _root_.div_pos (zero_lt_one.trans hx1) (Real.log_pos hx1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_pos.le] at hx_bd
    have hE_ge : -(ε * g x) ≤ E x := (abs_le.mp hx_bd).1
    linarith [show (α - ε) * g x = α * g x - ε * g x by ring]
  · let E : ℝ → ℝ := fun x ↦ min 0 ((Nat.shiftedPrimeLargeFactorCount x c : ℝ) - α * g x)
    refine ⟨E, Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_, Filter.Eventually.of_forall fun x ↦ ?_⟩
    · filter_upwards [h c hc ε hε, Filter.eventually_gt_atTop (1 : ℝ)] with x hx_lo hx1
      have hg_pos : 0 < g x := _root_.div_pos (zero_lt_one.trans hx1) (Real.log_pos hx1)
      have hEx_nonpos : E x ≤ 0 := min_le_left _ _
      have hEx_ge : -(ε * g x) ≤ E x :=
        le_min (neg_nonpos.mpr (by positivity))
          (by linarith [show (α - ε) * g x = α * g x - ε * g x by ring])
      rw [Real.norm_eq_abs, abs_of_nonpos hEx_nonpos, Real.norm_of_nonneg hg_pos.le]
      linarith
    · have hmin : E x ≤ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) - α * g x := min_le_right _ _
      linarith

/-- Full Chen–Chen conjecture asserting
`Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt k` for all integers $k \ge 1$. -/
def ChenChenShiftedPrimeConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ChenChenShiftedPrimeConjectureAt k

/-- Definitional characterization of `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjecture`. -/
theorem chenChenShiftedPrimeConjecture_def :
    ChenChenShiftedPrimeConjecture ↔ ∀ k : ℕ, 1 ≤ k → ChenChenShiftedPrimeConjectureAt k :=
  Iff.rfl

end ChenChenConjecture

/-! ### 4. Unconditional Asymptotic Equivalence of $T_c(x)$ and $T'_c(x)$ -/

section UniformCutoffComparison

private lemma log_le_half_of_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (half_pos hu)
  rw [Real.log_div hu.ne' two_ne_zero] at h1
  linarith [Real.log_two_le_one]

private lemma sum_sdiff_primesLE_rpow_inv_le {c x : ℝ} (hc0 : 0 < c) (hx_pos : 0 < x)
    (hlogx_ge1 : 1 ≤ Real.log x) (hll_gt1 : 1 < Real.log (Real.log x))
    (hlogy_ge : Real.log x / 2 ≤ Real.log (x / Real.log x))
    (hyc_ge2 : 2 ≤ (x / Real.log x) ^ c) :
    (∑ q ∈ Nat.primesLE ⌊x ^ c⌋₊ \ Nat.primesLE ⌊(x / Real.log x) ^ c⌋₊, (1 / (q : ℝ))) ≤
      (2 + 45 / c) * (Real.log (Real.log x) / Real.log x) := by
  set y : ℝ := x / Real.log x
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans_le hlogx_ge1
  have hy_pos : 0 < y := _root_.div_pos hx_pos hlogx_pos
  have hy_le_x : y ≤ x := _root_.div_le_self hx_pos.le hlogx_ge1
  have hyc_le_xc : y ^ c ≤ x ^ c := Real.rpow_le_rpow hy_pos.le hy_le_x hc0.le
  have hxc_ge2 : 2 ≤ x ^ c := hyc_ge2.trans hyc_le_xc
  have hlogy_pos : 0 < Real.log y := by linarith
  have hW_sub : Nat.primesLE ⌊y ^ c⌋₊ ⊆ Nat.primesLE ⌊x ^ c⌋₊ := fun q hq ↦
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hq).1.trans (Nat.floor_mono hyc_le_xc),
      (Nat.mem_primesLE.mp hq).2⟩
  have hsum_eq : (∑ q ∈ Nat.primesLE ⌊x ^ c⌋₊ \ Nat.primesLE ⌊y ^ c⌋₊, (1 / (q : ℝ))) =
      EulerProduct.mertensSecondSum (x ^ c) - EulerProduct.mertensSecondSum (y ^ c) := by
    rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
    exact eq_sub_of_add_eq (Finset.sum_sdiff hW_sub)
  have hm_xc := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hxc_ge2)).2
  have hm_yc := (abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hyc_ge2)).1
  have hlog_xc : Real.log (x ^ c) = c * Real.log x := Real.log_rpow hx_pos c
  have hlog_yc : Real.log (y ^ c) = c * Real.log y := Real.log_rpow hy_pos c
  have hll_diff : Real.log (Real.log (x ^ c)) - Real.log (Real.log (y ^ c)) ≤
      2 * Real.log (Real.log x) / Real.log x := by
    have heq1 : Real.log (Real.log (x ^ c)) - Real.log (Real.log (y ^ c)) =
        Real.log (Real.log x / Real.log y) := by
      rw [hlog_xc, hlog_yc, Real.log_mul hc0.ne' hlogx_pos.ne',
        Real.log_mul hc0.ne' hlogy_pos.ne', Real.log_div hlogx_pos.ne' hlogy_pos.ne']
      ring
    rw [heq1]
    calc Real.log (Real.log x / Real.log y)
        ≤ Real.log x / Real.log y - 1 :=
          Real.log_le_sub_one_of_pos (_root_.div_pos hlogx_pos hlogy_pos)
      _ = Real.log (Real.log x) / Real.log y := by
          rw [div_sub_one hlogy_pos.ne', Real.log_div hx_pos.ne' hlogx_pos.ne']; ring
      _ ≤ Real.log (Real.log x) / (Real.log x / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hlogy_ge
      _ = 2 * Real.log (Real.log x) / Real.log x := by ring
  have herr_xc : 15 / Real.log (x ^ c) ≤ (15 / c) * (Real.log (Real.log x) / Real.log x) := by
    rw [hlog_xc]
    calc 15 / (c * Real.log x) = (15 / c) * (1 / Real.log x) := by ring
      _ ≤ (15 / c) * (Real.log (Real.log x) / Real.log x) := by gcongr
  have herr_yc : 15 / Real.log (y ^ c) ≤ (30 / c) * (Real.log (Real.log x) / Real.log x) := by
    rw [hlog_yc]
    calc 15 / (c * Real.log y)
        ≤ 15 / (c * (Real.log x / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hlogy_ge hc0.le)
      _ = (30 / c) * (1 / Real.log x) := by ring
      _ ≤ (30 / c) * (Real.log (Real.log x) / Real.log x) := by gcongr
  have hrhs_eq : (2 + 45 / c) * (Real.log (Real.log x) / Real.log x) =
      2 * Real.log (Real.log x) / Real.log x +
        (15 / c) * (Real.log (Real.log x) / Real.log x) +
        (30 / c) * (Real.log (Real.log x) / Real.log x) := by ring
  rw [hsum_eq, hrhs_eq]; linarith

/-- Unconditional quantitative comparison between $T_c(x)$ and $T'_c(x)$ for $0 < c < 1$: there
exist $C > 0$ and $X_0 \ge e^e$ such that for all $x \ge X_0$,
$|T_c(x) - T'_c(x)| \le C \frac{x \log \log x}{(\log x)^2}$. -/
theorem exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1), ∀ {x : ℝ}, X₀ ≤ x →
      |(Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
        (shiftedPrimeUniformLargeFactorCount c x : ℝ)| ≤
        C * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
  let L₀ : ℝ := max (Real.exp 1 + 1) (max 4 (2 / c))
  let X₀ : ℝ := Real.exp L₀
  let C : ℝ := 16 + (18 / (1 - c)) * (2 + 45 / c)
  have hsub_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hX₀_ge : Real.exp (Real.exp 1) ≤ X₀ :=
    Real.exp_le_exp.mpr ((lt_add_one (Real.exp 1)).le.trans (le_max_left _ _))
  refine ⟨C, by dsimp [C]; positivity, X₀, hX₀_ge, fun {x} hx ↦ ?_⟩
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hx_gt_ee : Real.exp (Real.exp 1) < x :=
    (Real.exp_lt_exp.mpr ((lt_add_one (Real.exp 1)).trans_le (le_max_left _ _))).trans_le hx
  have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx_gt_ee
  have hlogx_ge_L₀ : L₀ ≤ Real.log x := by
    simpa [X₀, Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hx
  have hlogx_ge4 : 4 ≤ Real.log x :=
    ((le_max_left 4 (2 / c)).trans (le_max_right _ _)).trans hlogx_ge_L₀
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_gt1 : 1 < Real.log (Real.log x) := Real.one_lt_log_log_of_exp_exp_lt hx_gt_ee
  have hll_le_half : Real.log (Real.log x) ≤ Real.log x / 2 := log_le_half_of_pos hlogx_pos
  let y : ℝ := x / Real.log x
  have hy_pos : 0 < y := _root_.div_pos hx_pos hlogx_pos
  have hlogy_eq : Real.log y = Real.log x - Real.log (Real.log x) :=
    Real.log_div hx_pos.ne' hlogx_pos.ne'
  have hlogy_ge : Real.log x / 2 ≤ Real.log y := by linarith
  have hy_ge4 : 4 ≤ y := by
    have hlogy_ge2 : 2 ≤ Real.log y := by linarith
    have he2_gt4 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    exact he2_gt4.le.trans ((Real.exp_le_exp.mpr hlogy_ge2).trans_eq (Real.exp_log hy_pos))
  have hyc_ge2 : 2 ≤ y ^ c := by
    have h2c_le : 2 / c ≤ Real.log x :=
      ((le_max_right 4 (2 / c)).trans (le_max_right _ _)).trans hlogx_ge_L₀
    have h1_le : 1 ≤ c * Real.log y := by
      have h1 : 1 ≤ c * (Real.log x / 2) := by rw [div_le_iff₀ hc0] at h2c_le; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hlogy_ge hc0.le)
    calc (2 : ℝ) ≤ Real.exp 1 := hexp1_gt2.le
      _ ≤ Real.exp (Real.log (y ^ c)) := Real.exp_le_exp.mpr (Real.log_rpow hy_pos c ▸ h1_le)
      _ = y ^ c := Real.exp_log (Real.rpow_pos_of_pos hy_pos c)
  let D := Nat.shiftedPrimeLargeFactorFinset x c \ shiftedPrimeUniformLargeFactorFinset c x
  have hdiff_eq : |(Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
      (shiftedPrimeUniformLargeFactorCount c x : ℝ)| = (D.card : ℝ) := by
    have hcard : D.card + shiftedPrimeUniformLargeFactorCount c x =
        Nat.shiftedPrimeLargeFactorCount x c := by
      rw [Nat.shiftedPrimeLargeFactorCount_def, shiftedPrimeUniformLargeFactorCount_def]
      exact Finset.card_sdiff_add_card_eq_card (shiftedPrimeUniformLargeFactorFinset_subset hc0.le)
    have hcast : (D.card : ℝ) + (shiftedPrimeUniformLargeFactorCount c x : ℝ) =
        (Nat.shiftedPrimeLargeFactorCount x c : ℝ) := by exact_mod_cast hcard
    rw [show (Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
        (shiftedPrimeUniformLargeFactorCount c x : ℝ) = (D.card : ℝ) by linarith,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiff_eq]
  let D₁ := D.filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
  let D₂ := D.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ y)
  have hsplit : (D.card : ℝ) = (D₁.card : ℝ) + (D₂.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := D) (fun p : ℕ ↦ (p : ℝ) ≤ y)).symm
  have hD₁_le : (D₁.card : ℝ) ≤ 16 * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
    have hsub₁ : D₁ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpD, hpy⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy_pos.le).mpr hpy,
        (Nat.mem_shiftedPrimeLargeFactorFinset_iff.mp (Finset.mem_sdiff.mp hpD).1).1⟩
    calc (D₁.card : ℝ)
        ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
          rw [← Nat.primesLE_card_eq_primeCounting]; exact_mod_cast Finset.card_le_card hsub₁
      _ ≤ 8 * y / Real.log y := Nat.primeCounting_floor_le_mul_div_log hy_ge4
      _ ≤ 8 * y / (Real.log x / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogy_ge
      _ = 16 * (x * 1 / (Real.log x) ^ 2) := by dsimp [y]; field_simp [hlogx_pos.ne']; ring
      _ ≤ 16 * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by gcongr
  let W := Nat.primesLE ⌊x ^ c⌋₊ \ Nat.primesLE ⌊y ^ c⌋₊
  have hD₂_cov : D₂ ⊆ W.biUnion (fun q ↦ Nat.primesCongrOne q x) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hpy_not⟩
    rcases Finset.mem_sdiff.mp hpD with ⟨hpL, hpU_not⟩
    rcases Nat.mem_shiftedPrimeLargeFactorFinset_iff.mp hpL with ⟨hpr, hpx, hpc_le⟩
    let q : ℕ := (p - 1).maxPrimeFac
    have hyc_lt_q : y ^ c < (q : ℝ) :=
      (Real.rpow_lt_rpow hy_pos.le (not_le.mp hpy_not) hc0).trans_le hpc_le
    have hq_lt_xc : (q : ℝ) < x ^ c := by
      by_contra hge
      exact hpU_not (mem_shiftedPrimeUniformLargeFactorFinset_iff.mpr ⟨hpr, hpx, not_lt.mp hge⟩)
    have hq_gt1 : 1 < q := by
      have : (1 : ℝ) < (q : ℝ) := (by linarith : (1 : ℝ) < y ^ c).trans hyc_lt_q
      exact_mod_cast this
    have hq_prime : q.Prime :=
      Nat.prime_maxPrimeFac_of_one_lt (Nat.one_lt_maxPrimeFac_iff.mp hq_gt1)
    have hq_in_xc : q ∈ Nat.primesLE ⌊x ^ c⌋₊ :=
      Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hq_lt_xc.le, hq_prime⟩
    have hq_not_yc : q ∉ Nat.primesLE ⌊y ^ c⌋₊ := fun hmem ↦ by
      linarith [(Nat.cast_le.mpr (Nat.mem_primesLE.mp hmem).1).trans (Nat.floor_le (by positivity))]
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hq_in_xc, hq_not_yc⟩,
      Nat.mem_primesCongrOne_iff_isPrimeCongrOne.mpr
        ⟨Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, Nat.maxPrimeFac_dvd⟩, hpx⟩⟩
  have hD₂_sum : (D₂.card : ℝ) ≤
      (18 / (1 - c)) * (x / Real.log x) * ∑ q ∈ W, (1 / (q : ℝ)) := by
    have hcard_sum : (D₂.card : ℝ) ≤ ∑ q ∈ W, (Nat.primeCountingMod x q 1 : ℝ) := by
      exact_mod_cast (Finset.card_le_card hD₂_cov).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun q _ ↦ by rw [Nat.primeCountingMod_one_right]))
    refine hcard_sum.trans ((Finset.sum_le_sum fun q hq ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
    have hq_in := (Finset.mem_sdiff.mp hq).1
    have hq_prime : q.Prime := (Nat.mem_primesLE.mp hq_in).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    have hq_le_xc : (q : ℝ) ≤ x ^ c :=
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp hq_in).1).trans (Nat.floor_le (by positivity))
    have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans hx_gt_ee
    have hq_lt_x : (q : ℝ) < x :=
      hq_le_xc.trans_lt (by simpa using Real.rpow_lt_rpow_of_exponent_lt hx1 hc1)
    have hdiv_ge : x ^ (1 - c) ≤ x / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      calc x ^ (1 - c) * (q : ℝ)
          ≤ x ^ (1 - c) * x ^ c := mul_le_mul_of_nonneg_left hq_le_xc (Real.rpow_nonneg hx_pos.le _)
        _ = x := by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
    have hlog_div : (1 - c) * Real.log x ≤ Real.log (x / (q : ℝ)) := by
      simpa [Real.log_rpow hx_pos] using
        Real.log_le_log (Real.rpow_pos_of_pos hx_pos (1 - c)) hdiv_ge
    have htot_ge : (q : ℝ) / 2 ≤ (q.totient : ℝ) := by
      rw [Nat.totient_prime hq_prime, Nat.cast_sub hq_prime.one_lt.le, Nat.cast_one]
      linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq_prime.two_le]
    calc (Nat.primeCountingMod x q 1 : ℝ)
        ≤ 9 * (x / ((q.totient : ℝ) * Real.log (x / (q : ℝ)))) :=
          Nat.primeCountingMod_le_nine_mul_div hq_prime.one_lt.le 1 hq_lt_x
      _ ≤ 9 * (x / (((q : ℝ) / 2) * ((1 - c) * Real.log x))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx_pos.le (by positivity)
            (mul_le_mul htot_ge hlog_div (by positivity) (Nat.cast_nonneg q.totient))) (by norm_num)
      _ = (18 / (1 - c)) * (x / Real.log x) * (1 / (q : ℝ)) := by
          field_simp [hq_pos.ne', hsub_pos.ne', hlogx_pos.ne']; ring
  have hD₂_le : (D₂.card : ℝ) ≤
      (18 / (1 - c)) * (2 + 45 / c) * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
    refine hD₂_sum.trans ((mul_le_mul_of_nonneg_left
      (sum_sdiff_primesLE_rpow_inv_le hc0 hx_pos (by linarith) hll_gt1 hlogy_ge hyc_ge2)
      (by positivity)).trans_eq ?_)
    ring
  rw [hsplit]; dsimp [C]; linarith

/-- Big-$O$ formulation of the asymptotic equivalence between $T_c(x)$ and $T'_c(x)$ for
$0 < c < 1$: $T_c(x) - T'_c(x) = O\bigl(x \log \log x / (\log x)^2\bigr)$ as $x \to \infty$. -/
theorem isBigO_shiftedPrimeLargeFactorCount_sub_uniform {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    (fun x : ℝ ↦ (Nat.shiftedPrimeLargeFactorCount x c : ℝ) -
      (shiftedPrimeUniformLargeFactorCount c x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
  obtain ⟨C, _, X₀, hX₀, hbd⟩ := exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le hc0 hc1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hx_ee : Real.exp (Real.exp 1) ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ee
  have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
    have hlogx : Real.exp 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_ee
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogx
  have hrhs_nn : 0 ≤ x * Real.log (Real.log x) / (Real.log x) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn]
  exact hbd hx

/-- Unconditional upper bound reducing $T_c(x)$ ($0 < c < 1$) to the logarithmic-weighted
progression sum $\frac{1}{c \log x} \sum_{x^c \le q \le x} \pi(x; q, 1) \log q$ up to
$O(x \log \log x / (\log x)^2)$. -/
theorem exists_shiftedPrimeLargeFactorCount_le_inv_mul_log_sum_add {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C > (0 : ℝ), ∃ X₀ ≥ Real.exp (Real.exp 1), ∀ {x : ℝ}, X₀ ≤ x →
      (Nat.shiftedPrimeLargeFactorCount x c : ℝ) ≤
        1 / (c * Real.log x) *
          (∑ q ∈ (Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦ x ^ c ≤ (q : ℝ)),
            (Nat.primeCountingMod x q 1 : ℝ) * Real.log (q : ℝ)) +
          C * (x * Real.log (Real.log x) / (Real.log x) ^ 2) := by
  obtain ⟨C, hC, X₀, hX₀, hbd⟩ := exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le hc0 hc1
  refine ⟨C, hC, X₀, hX₀, fun {x} hx ↦ ?_⟩
  have hx1 : 1 < x :=
    (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le (hX₀.trans hx)
  have hunif := shiftedPrimeUniformLargeFactorCount_le_inv_mul_log_sum hc0 hx1
  have hsub := (le_abs_self _).trans (hbd hx)
  linarith

end UniformCutoffComparison

/-! ### 5. Strictly Monotone Baker–Harman–Mikawa Band Functions and $\varepsilon \ge 1$ Sharpness -/

section MikawaBandFunctions

/-- For every $\varepsilon \in (0, 1)$, there exist strictly antitone $K_1$ and strictly monotone
$K_2$ on $(0, 17 / 32)$ satisfying $0 < K_1(\theta) < K_2(\theta)$, $K_1(1 / 2) = 1 - \varepsilon$,
and $K_2(1 / 2) = 1 + \varepsilon$, together with both compact-subinterval uniform and pointwise
$O(Q (\log Q)^{-A})$ bounds on `PaperLib.NumberTheory.Sieve.progressionBandExceptions` at residue
$a = 1$. -/
theorem exists_mikawa_band_functions_of_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      StrictAntiOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      StrictMonoOn K₂ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      K₁ (1 / 2) = 1 - ε ∧
      K₂ (1 / 2) = 1 + ε ∧
      (∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
          x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
          ((PaperLib.NumberTheory.Sieve.progressionBandExceptions x Q 1
              (K₁ (Real.log Q / Real.log x))
              (K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
            C * Q * (Real.log Q) ^ (-A)) ∧
      (∀ {θ A : ℝ}, 0 < θ → θ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x : ℝ}, X₀ ≤ x →
          ((PaperLib.NumberTheory.Sieve.progressionBandExceptions x (x ^ θ) 1
              (K₁ θ) (K₂ θ)).card : ℝ) ≤
            C * x ^ θ * (Real.log (x ^ θ)) ^ (-A)) := by
  obtain ⟨K₁, K₂, hpos, hanti, hmono, hK₁_half, hK₂_half, hbd⟩ :=
    PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution_congrOne
      (ε := ε / 2) (by linarith) (by linarith)
  let α : ℝ → ℝ := fun θ ↦ ((1 - ε) / (1 - ε / 2)) * (1 + (ε / 4) * (1 / 2 - θ))
  let K₁' : ℝ → ℝ := fun θ ↦ α θ * K₁ θ
  let K₂' : ℝ → ℝ := fun θ ↦ K₂ θ + ε * θ
  have h1_sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1_half_pos : 0 < 1 - ε / 2 := by linarith
  have hratio_pos : 0 < (1 - ε) / (1 - ε / 2) := _root_.div_pos h1_sub_pos h1_half_pos
  have hα_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < α θ := by
    intro θ ⟨_, hθ_hi⟩
    have hlin_pos : 0 < 1 + (ε / 4) * (1 / 2 - θ) := by nlinarith
    exact mul_pos hratio_pos hlin_pos
  have hα_lt_one : ∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), α θ < 1 := by
    intro θ ⟨hθ_lo, _⟩
    dsimp [α]
    rw [div_mul_eq_mul_div, div_lt_one h1_half_pos]
    have hlin_lt : 1 + (ε / 4) * (1 / 2 - θ) < 1 + ε / 8 := by nlinarith
    have hprod_lt : (1 - ε) * (1 + (ε / 4) * (1 / 2 - θ)) < (1 - ε) * (1 + ε / 8) :=
      mul_lt_mul_of_pos_left hlin_lt h1_sub_pos
    nlinarith [sq_nonneg ε]
  have hK₁'_le : ∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), K₁' θ ≤ K₁ θ := fun θ hθ ↦ by
    simpa [K₁'] using mul_le_of_le_one_left (hpos θ hθ).1.le (hα_lt_one θ hθ).le
  have hK₂_le : ∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), K₂ θ ≤ K₂' θ := fun θ ⟨hθ_lo, _⟩ ↦ by
    dsimp [K₂']; linarith [mul_pos hε0 hθ_lo]
  have hunif : ∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 17 / 32 → 0 < A →
      ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
        x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
        ((PaperLib.NumberTheory.Sieve.progressionBandExceptions x Q 1
            (K₁' (Real.log Q / Real.log x))
            (K₂' (Real.log Q / Real.log x))).card : ℝ) ≤
          C * Q * (Real.log Q) ^ (-A) := by
    intro θ₀ θ₁ A hθ0 hθ01 hθ1 hA
    obtain ⟨C, hC, X₀, hX₀, hmik⟩ := hbd hθ0 hθ01 hθ1 hA
    refine ⟨C, hC, X₀, hX₀, fun {x Q} hx hQ_lo hQ_hi ↦ ?_⟩
    have hx_pos : 0 < x := by linarith [hX₀.trans hx]
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [hX₀.trans hx])
    have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos θ₀) hQ_lo
    set θ := Real.log Q / Real.log x
    have hθ_lo : θ₀ ≤ θ := by
      dsimp [θ]; rw [le_div_iff₀ hlogx_pos]
      simpa [Real.log_rpow hx_pos] using Real.log_le_log (Real.rpow_pos_of_pos hx_pos θ₀) hQ_lo
    have hθ_hi : θ ≤ θ₁ := by
      dsimp [θ]; rw [div_le_iff₀ hlogx_pos]
      simpa [Real.log_rpow hx_pos] using Real.log_le_log hQ_pos hQ_hi
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (17 / 32) := ⟨hθ0.trans_le hθ_lo, hθ_hi.trans_lt hθ1⟩
    have hsub :=
      PaperLib.NumberTheory.Sieve.progressionBandExceptions_mono_band (x := x) (Q := Q) (a := 1)
        (hK₁'_le θ hθ_mem) (hK₂_le θ hθ_mem)
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hmik hx hQ_lo hQ_hi)
  refine ⟨K₁', K₂', ?_, ?_, ?_, ?_, ?_, hunif, ?_⟩
  · intro θ hθ
    exact ⟨mul_pos (hα_pos θ hθ) (hpos θ hθ).1,
      ((hK₁'_le θ hθ).trans_lt (hpos θ hθ).2).trans_le (hK₂_le θ hθ)⟩
  · intro θ₁ hθ₁ θ₂ hθ₂ hlt
    have hα_anti : α θ₂ < α θ₁ := by
      dsimp [α]
      refine mul_lt_mul_of_pos_left ?_ hratio_pos
      nlinarith
    exact (mul_le_mul_of_nonneg_left (hanti hθ₁ hθ₂ hlt.le) (hα_pos θ₂ hθ₂).le).trans_lt
      (mul_lt_mul_of_pos_right hα_anti (hpos θ₁ hθ₁).1)
  · intro θ₁ hθ₁ θ₂ hθ₂ hlt
    dsimp [K₂']
    linarith [hmono hθ₁ hθ₂ hlt.le, mul_lt_mul_of_pos_left hlt hε0]
  · dsimp [K₁', α]
    rw [hK₁_half, sub_self, mul_zero, add_zero, mul_one, div_mul_cancel₀ _ h1_half_pos.ne']
  · dsimp [K₂']
    rw [hK₂_half]
    ring
  · intro θ A hθ0 hθ1 hA
    obtain ⟨C, hC, X₀, hX₀, hX⟩ := hunif hθ0 le_rfl hθ1 hA
    refine ⟨C, hC, X₀, hX₀, fun {x} hx ↦ ?_⟩
    have hx2 : 2 ≤ x := hX₀.trans hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hratio : Real.log (x ^ θ) / Real.log x = θ := by
      rw [Real.log_rpow (by linarith), mul_div_cancel_right₀ _ hlogx_pos.ne']
    simpa [hratio] using hX hx le_rfl le_rfl

/-- Unparameterized Baker–Harman–Mikawa band function theorem: there exist strictly antitone $K_1$
and strictly monotone $K_2$ on $(0, 17 / 32)$ with $0 < K_1(\theta) < K_2(\theta)$ satisfying both
compact-subinterval uniform and pointwise $O(Q (\log Q)^{-A})$ bounds on
`PaperLib.NumberTheory.Sieve.progressionBandExceptions` at residue $a = 1$. -/
theorem exists_mikawa_band_functions :
    ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      StrictAntiOn K₁ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      StrictMonoOn K₂ (Set.Ioo (0 : ℝ) (17 / 32)) ∧
      (∀ {θ₀ θ₁ A : ℝ}, 0 < θ₀ → θ₀ ≤ θ₁ → θ₁ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x Q : ℝ}, X₀ ≤ x →
          x ^ θ₀ ≤ Q → Q ≤ x ^ θ₁ →
          ((PaperLib.NumberTheory.Sieve.progressionBandExceptions x Q 1
              (K₁ (Real.log Q / Real.log x))
              (K₂ (Real.log Q / Real.log x))).card : ℝ) ≤
            C * Q * (Real.log Q) ^ (-A)) ∧
      (∀ {θ A : ℝ}, 0 < θ → θ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x : ℝ}, X₀ ≤ x →
          ((PaperLib.NumberTheory.Sieve.progressionBandExceptions x (x ^ θ) 1
              (K₁ θ) (K₂ θ)).card : ℝ) ≤
            C * x ^ θ * (Real.log (x ^ θ)) ^ (-A)) := by
  obtain ⟨K₁, K₂, hpos, hanti, hmono, _, _, hunif, hpt⟩ :=
    exists_mikawa_band_functions_of_mem_Ioo (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨K₁, K₂, hpos, hanti, hmono, hunif, hpt⟩

/-- Counterexample for $\varepsilon \ge 1$: no band functions $K_1, K_2 : \mathbb{R} \to \mathbb{R}$
can simultaneously satisfy $0 < K_1(\theta) < K_2(\theta)$ on $(0, 17 / 32)$, $K_1(1 / 2) = 1 -
\varepsilon$, and the pointwise progression-band bound. -/
theorem not_exists_mikawa_band_functions_of_one_le {ε : ℝ} (hε : 1 ≤ ε) :
    ¬ ∃ K₁ K₂ : ℝ → ℝ,
      (∀ θ ∈ Set.Ioo (0 : ℝ) (17 / 32), 0 < K₁ θ ∧ K₁ θ < K₂ θ) ∧
      K₁ (1 / 2) = 1 - ε ∧
      (∀ {θ A : ℝ}, 0 < θ → θ < 17 / 32 → 0 < A →
        ∃ C > (0 : ℝ), ∃ X₀ ≥ (2 : ℝ), ∀ {x : ℝ}, X₀ ≤ x →
          ((PaperLib.NumberTheory.Sieve.progressionBandExceptions x (x ^ θ) 1
              (K₁ θ) (K₂ θ)).card : ℝ) ≤
            C * x ^ θ * (Real.log (x ^ θ)) ^ (-A)) := by
  rintro ⟨K₁, _, hpos, hhalf, _⟩
  exact PaperLib.NumberTheory.Sieve.not_exists_pos_on_Ioo_and_apply_half_eq_one_sub hε
    ⟨K₁, fun θ hθ ↦ (hpos θ hθ).1, hhalf⟩

end MikawaBandFunctions

end Papers.arxiv_2208_11316
