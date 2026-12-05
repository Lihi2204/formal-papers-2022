module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2209_09283.GenusTheory
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

/-!
# Genus-theoretic class number lemmas and ordered ramified primes

This module formalizes the class-number consequences of genus theory in Section 2.2
(`\label{l:1rp}`, `\label{l:p14}`, `\label{l:even}`, the remark on lines 341–346, `\label{l:3rp}`,
and `\label{l:srp}`) together with the ordered ramified-prime convention (`p_1, p_2, p_3` with `0`
padding when absent) used in Section 4.2 (line 846) and Section 5.1 (line 912) of Amir, He, Lee,
Oliver, and Sultanow, *Machine learning class numbers of real quadratic fields*
(`arXiv:2209.09283v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.09283».classNumberQuad_two`,
  `classNumberQuad_ne_two_of_ramifiedPrimeCount_eq_one`,
  `classNumberQuad_eq_one_of_ramifiedPrimeCount_eq_one_of_le_two`: single-ramified-prime lemma
  (`\label{l:1rp}`).
* `Papers.«arxiv-2209.09283».eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one`:
  characterization `h_d = 1 ∧ a_p = 1 ⟹ d = p` for primes `p ≡ 1 (mod 4)` (`\label{l:p14}`).
* `Papers.«arxiv-2209.09283».two_le_classNumberQuad_mul_prime`,
  `classNumberQuad_mul_prime_eq_one_iff`: lower bound `h_{m p} ≥ 2` for square-free `m > 1`
  coprime to `p ≡ 1 (mod 4)` (`\label{l:even}`).
* `Papers.«arxiv-2209.09283».zetaCoeffQuad_mul_prime_eq_one`,
  `infinite_squarefree_zetaCoeffQuad_eq_one_and_two_le_classNumberQuad`: infinitely many real
  quadratic fields with `a_p = 1` and `h_d ≥ 2` for each prime `p ≡ 1 (mod 4)` (Section 2.2,
  lines 341–346).
* `Papers.«arxiv-2209.09283».two_pow_sub_two_dvd_classNumberQuad`,
  `two_le_classNumberQuad_of_three_le_ramifiedPrimeCount`,
  `classNumberQuad_eq_two_of_three_le_ramifiedPrimeCount_of_le_two`,
  `four_le_classNumberQuad_of_four_le_ramifiedPrimeCount`,
  `ramifiedPrimeCount_le_three_of_classNumberQuad_le_two`: lower bounds when `n_d ≥ 3` and
  `n_d ≥ 4` (`\label{l:3rp}`, Section 4.2 line 845).
* `Papers.«arxiv-2209.09283».ramifiedPrimesList`, `ramifiedPrimeAt`, `smallestRamifiedPrime`:
  increasing enumeration of ramified primes with `0` default and smallest ramified prime `p_1`.
* `Papers.«arxiv-2209.09283».classNumberQuad_eq_two_of_smallestRamifiedPrime_mod_four_eq_one`,
  `classNumberQuad_eq_one_of_smallestRamifiedPrime_mod_four_eq_three`,
  `classNumberQuad_eq_one_of_smallestRamifiedPrime_eq_two_of_second_mod_four_eq_three`,
  `classNumberQuad_eq_two_of_smallestRamifiedPrime_eq_two_of_second_mod_four_eq_one`:
  determination of `h_d ∈ {1, 2}` when `n_d = 2` (`\label{l:srp}`).

## Source correspondence

* `MLCN.tex`, Section 2.2 (`\label{l:1rp}`, `\label{l:p14}`,
  `\label{l:even}`, lines 341–346, `\label{l:3rp}`, `\label{l:srp}`, lines 304–372), Section 4.2
  (lines 845–846), and Section 5.1 (line 912).
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2209_09283

private lemma not_isSquare_of_squarefree_of_one_lt {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    ¬ IsSquare d :=
  Rat.isSquare_intCast_iff.not.mp (not_isSquare_intCast_of_squarefree_of_ne_one hsf (by omega))

private lemma squarefree_int_of_prime {p : ℕ} (hp : p.Prime) : Squarefree (p : ℤ) :=
  Int.squarefree_natAbs.mp (by simpa only [Int.natAbs_natCast] using hp.squarefree)

private lemma squarefree_mul_prime_of_not_dvd {m : ℤ} (hmsf : Squarefree m) {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ (p : ℤ) ∣ m) : Squarefree (m * p) := by
  rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Nat.squarefree_mul_iff]
  refine ⟨Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hndvd ?_),
    Int.squarefree_natAbs.mpr hmsf, hp.squarefree⟩
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd)

/-! ### Single ramified prime (`n_d = 1`) -/

/-- The real quadratic field `ℚ(√2)` has class number `1`. -/
theorem classNumberQuad_two : classNumberQuad 2 = 1 := by
  have : Fact (¬ IsSquare (2 : ℤ)) :=
    ⟨not_isSquare_of_squarefree_of_one_lt (squarefree_int_of_prime Nat.prime_two) (by omega)⟩
  rw [classNumberQuad_eq]
  exact QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (by decide)

/-- For square-free `d > 1`, if `K_d` has only one ramified prime (`n_d = 1`), then `h_d ≠ 2`. -/
theorem classNumberQuad_ne_two_of_ramifiedPrimeCount_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hr : ramifiedPrimeCount d = 1) : classNumberQuad d ≠ 2 := by
  intro hh2
  obtain ⟨k, hk⟩ := (odd_classNumberQuad_iff hsf hd).mpr (Or.inl hr)
  omega

/-- For square-free `d > 1`, if `n_d = 1` and `h_d ≤ 2`, then `h_d = 1`. -/
theorem classNumberQuad_eq_one_of_ramifiedPrimeCount_eq_one_of_le_two {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 1)
    (hle : classNumberQuad d ≤ 2) : classNumberQuad d = 1 := by
  have hpos := classNumberQuad_pos hsf (by omega)
  have hne2 := classNumberQuad_ne_two_of_ramifiedPrimeCount_eq_one hsf hd hr
  omega

/-! ### Primes congruent to `1` modulo `4` and `h_{m p} ≥ 2` -/

/-- For square-free `d > 1` and a prime `p ≡ 1 (mod 4)`, if `h_d = 1` and `a_p = 1`, then
`d = p`. -/
theorem eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (hh : classNumberQuad d = 1)
    (ha : zetaCoeffQuad d p = 1) : d = p := by
  have hodd : Odd (classNumberQuad d) := hh ▸ odd_one
  have hp2 := hp.two_le
  have hmem : p ∈ (quadDisc d).natAbs.primeFactors :=
    (mem_primeFactors_quadDisc_iff_zetaCoeffQuad_eq_one (by omega)).mpr ⟨hp, ha⟩
  rw [primeFactors_quadDisc_of_pos (by omega)] at hmem
  have hp_mem_d : p ∈ d.natAbs.primeFactors := by
    split_ifs at hmem with hd1
    · exact hmem
    · rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · omega
      · exact hmem'
  have hdvd : p ∣ d.natAbs := Nat.dvd_of_mem_primeFactors hp_mem_d
  rcases (odd_classNumberQuad_iff_radicand hsf hd).mp hodd with
      rfl | ⟨q, hq, _, rfl⟩ | ⟨q, hq, hq3, rfl⟩ | ⟨q₁, q₂, hq₁, hq₂, _, hq₁3, hq₂3, rfl⟩
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · rw [Int.natAbs_natCast] at hdvd
    exact congrArg Nat.cast ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm
  · have hdvd' : p ∣ 2 * q := by simpa only [show (2 * (q : ℤ)).natAbs = 2 * q by omega] using hdvd
    rcases hp.dvd_mul.mp hdvd' with hp_dvd2 | hpq
    · have := Nat.le_of_dvd (by decide) hp_dvd2; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq; omega
  · have hdvd' : p ∣ q₁ * q₂ := by
      simpa only [show ((q₁ : ℤ) * q₂).natAbs = q₁ * q₂ by omega] using hdvd
    rcases hp.dvd_mul.mp hdvd' with hpq₁ | hpq₂
    · have := (Nat.prime_dvd_prime_iff_eq hp hq₁).mp hpq₁; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq₂).mp hpq₂; omega

/-- For any integer `m` and prime `p`, the prime-index Dedekind zeta coefficient of `m p` at `p`
satisfies `a_p(m p) = 1`. -/
theorem zetaCoeffQuad_mul_prime_eq_one (m : ℤ) {p : ℕ} (hp : p.Prime) :
    zetaCoeffQuad (m * p) p = 1 := by
  rw [zetaCoeffQuad_prime_eq_one_iff_dvd (m * p) hp, quadDisc_def]
  split_ifs
  · exact ⟨m, mul_comm m (p : ℤ)⟩
  · exact ⟨4 * m, by ring⟩

/-- For a prime `p ≡ 1 (mod 4)` and a square-free integer `m > 1` not divisible by `p`, the real
quadratic field `ℚ(√(m p))` has class number `h_{m p} ≥ 2`. -/
theorem two_le_classNumberQuad_mul_prime {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) {m : ℤ}
    (hmsf : Squarefree m) (hm : 1 < m) (hndvd : ¬ (p : ℤ) ∣ m) :
    2 ≤ classNumberQuad (m * p) := by
  have hsf : Squarefree (m * p) := squarefree_mul_prime_of_not_dvd hmsf hp hndvd
  have hp2 := hp.two_le
  have hgt1 : 1 < m * (p : ℤ) := by nlinarith
  have hpos := classNumberQuad_pos hsf (by omega)
  by_contra hlt
  have hh1 : classNumberQuad (m * p) = 1 := by omega
  have heq := eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one hsf hgt1 hp hp1 hh1
    (zetaCoeffQuad_mul_prime_eq_one m hp)
  nlinarith

/-- If `p ≡ 1 (mod 4)` is prime with `h_p = 1`, then for every square-free integer `m ≥ 1` not
divisible by `p`, `h_{m p} = 1` if and only if `m = 1`. -/
theorem classNumberQuad_mul_prime_eq_one_iff {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hhp : classNumberQuad p = 1) {m : ℤ} (hmsf : Squarefree m) (hm : 1 ≤ m)
    (hndvd : ¬ (p : ℤ) ∣ m) :
    classNumberQuad (m * p) = 1 ↔ m = 1 := by
  refine ⟨fun hh ↦ ?_, fun hm1 ↦ by rw [hm1, one_mul]; exact hhp⟩
  by_contra hne
  have := two_le_classNumberQuad_mul_prime hp hp1 hmsf (by omega) hndvd
  omega

/-- For every prime `p ≡ 1 (mod 4)`, there exist infinitely many square-free integers `d > 1` such
that `a_p(d) = 1` and `h_d ≥ 2`. -/
theorem infinite_squarefree_zetaCoeffQuad_eq_one_and_two_le_classNumberQuad {p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) :
    {d : ℕ | 1 < d ∧ Squarefree (d : ℤ) ∧ zetaCoeffQuad d p = 1 ∧
      2 ≤ classNumberQuad d}.Infinite := by
  intro hfin
  let B := hfin.toFinset.sup id
  obtain ⟨q, hq_ge, hqp⟩ := Nat.exists_infinite_primes (max (p + 1) (B + 1))
  have hqp_gt : p < q := lt_of_lt_of_le (Nat.lt_succ_self p) (le_trans (le_max_left _ _) hq_ge)
  have hqB : B < q := lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_right _ _) hq_ge)
  have hp2 := hp.two_le
  have hndvd : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun hdvd ↦ by have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd; omega
  have hmem : q * p ∈ {d : ℕ | 1 < d ∧ Squarefree (d : ℤ) ∧ zetaCoeffQuad d p = 1 ∧
      2 ≤ classNumberQuad d} := by
    refine ⟨by nlinarith, ?_, ?_, ?_⟩
    · simpa only [Nat.cast_mul] using
        squarefree_mul_prime_of_not_dvd (squarefree_int_of_prime hqp) hp hndvd
    · simpa only [Nat.cast_mul] using zetaCoeffQuad_mul_prime_eq_one (q : ℤ) hp
    · simpa only [Nat.cast_mul] using
        two_le_classNumberQuad_mul_prime hp hp1 (squarefree_int_of_prime hqp) (by omega) hndvd
  have hle : q * p ≤ B := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
  nlinarith

/-! ### Three or more ramified primes (`n_d ≥ 3` and `n_d ≥ 4`) -/

/-- For square-free `d > 1`, `2 ^ (n_d - 2)` divides `h_d`. -/
theorem two_pow_sub_two_dvd_classNumberQuad {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    2 ^ (ramifiedPrimeCount d - 2) ∣ classNumberQuad d := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_of_one_lt hsf hd⟩
  have hcard : classNumberQuad d = Nat.card (ClassGroup (𝓞 (QuadField d))) :=
    (classNumberQuad_eq (d := d)).trans Nat.card_eq_fintype_card.symm
  rw [hcard]
  have hle : ramifiedPrimeCount d - 2 ≤ ClassGroup.twoRank (𝓞 (QuadField d)) := by
    rw [twoRank_quadField_eq_ite hsf hd]; split_ifs <;> omega
  exact (Nat.pow_dvd_pow 2 hle).trans
    (ClassGroup.two_pow_twoRank_dvd_card (R := 𝓞 (QuadField d)))

/-- For square-free `d > 1`, `2 ^ (n_d - 2) ≤ h_d`. -/
theorem two_pow_sub_two_le_classNumberQuad {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    2 ^ (ramifiedPrimeCount d - 2) ≤ classNumberQuad d :=
  Nat.le_of_dvd (classNumberQuad_pos hsf (by omega)) (two_pow_sub_two_dvd_classNumberQuad hsf hd)

/-- For square-free `d > 1`, if `n_d ≥ 3`, then `h_d ≥ 2`. -/
theorem two_le_classNumberQuad_of_three_le_ramifiedPrimeCount {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hr : 3 ≤ ramifiedPrimeCount d) : 2 ≤ classNumberQuad d :=
  le_trans (show 2 ^ 1 ≤ 2 ^ (ramifiedPrimeCount d - 2) from
    Nat.pow_le_pow_right (by decide) (by omega)) (two_pow_sub_two_le_classNumberQuad hsf hd)

/-- For square-free `d > 1`, if `n_d ≥ 3` and `h_d ≤ 2`, then `h_d = 2`. -/
theorem classNumberQuad_eq_two_of_three_le_ramifiedPrimeCount_of_le_two {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : 3 ≤ ramifiedPrimeCount d)
    (hle : classNumberQuad d ≤ 2) : classNumberQuad d = 2 :=
  le_antisymm hle (two_le_classNumberQuad_of_three_le_ramifiedPrimeCount hsf hd hr)

/-- For square-free `d > 1`, if `n_d ≥ 4`, then `h_d ≥ 4`. -/
theorem four_le_classNumberQuad_of_four_le_ramifiedPrimeCount {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hr : 4 ≤ ramifiedPrimeCount d) : 4 ≤ classNumberQuad d :=
  le_trans (show 2 ^ 2 ≤ 2 ^ (ramifiedPrimeCount d - 2) from
    Nat.pow_le_pow_right (by decide) (by omega)) (two_pow_sub_two_le_classNumberQuad hsf hd)

/-- For square-free `d > 1`, if `h_d ≤ 2` (in particular `h_d ∈ {1, 2}`), then `n_d ≤ 3`. -/
theorem ramifiedPrimeCount_le_three_of_classNumberQuad_le_two {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hle : classNumberQuad d ≤ 2) : ramifiedPrimeCount d ≤ 3 := by
  by_contra hgt
  have := four_le_classNumberQuad_of_four_le_ramifiedPrimeCount hsf hd (by omega)
  omega

/-! ### Ordered ramified primes and smallest ramified prime (`n_d = 2`) -/

/-- The list of distinct rational primes dividing `|quadDisc d|` sorted in strictly increasing
order. -/
def ramifiedPrimesList (d : ℤ) : List ℕ :=
  (quadDisc d).natAbs.primeFactors.sort

/-- Unfolding equation for `ramifiedPrimesList`. -/
theorem ramifiedPrimesList_def (d : ℤ) :
    ramifiedPrimesList d = (quadDisc d).natAbs.primeFactors.sort (· ≤ ·) := by rfl

@[simp] theorem length_ramifiedPrimesList (d : ℤ) :
    (ramifiedPrimesList d).length = ramifiedPrimeCount d := by
  rw [ramifiedPrimesList_def, ramifiedPrimeCount_def, Finset.length_sort]

@[simp] theorem mem_ramifiedPrimesList_iff (d : ℤ) {p : ℕ} :
    p ∈ ramifiedPrimesList d ↔ p ∈ (quadDisc d).natAbs.primeFactors := by
  rw [ramifiedPrimesList_def, Finset.mem_sort]

/-- `ramifiedPrimesList d` is strictly increasing. -/
theorem sortedLT_ramifiedPrimesList (d : ℤ) : (ramifiedPrimesList d).SortedLT := by
  rw [ramifiedPrimesList_def]; exact Finset.sortedLT_sort _

/-- The `i`-th ramified prime of `K_d` (0-indexed: `i = 0` is `p_1`, `i = 1` is `p_2`, `i = 2` is
`p_3`), defaulting to `0` when `ramifiedPrimeCount d ≤ i`. -/
def ramifiedPrimeAt (d : ℤ) (i : ℕ) : ℕ :=
  (ramifiedPrimesList d).getD i 0

/-- Unfolding equation for `ramifiedPrimeAt`. -/
theorem ramifiedPrimeAt_def (d : ℤ) (i : ℕ) :
    ramifiedPrimeAt d i = (ramifiedPrimesList d).getD i 0 := by rfl

/-- When `i < ramifiedPrimeCount d`, `ramifiedPrimeAt d i` agrees with `(ramifiedPrimesList d)[i]`.
-/
theorem ramifiedPrimeAt_eq_getElem {d : ℤ} {i : ℕ} (hi : i < ramifiedPrimeCount d) :
    ramifiedPrimeAt d i =
      (ramifiedPrimesList d)[i]'(by rwa [length_ramifiedPrimesList]) := by
  rw [ramifiedPrimeAt_def, List.getD_eq_getElem _ _ (by rwa [length_ramifiedPrimesList])]

/-- When `ramifiedPrimeCount d ≤ i`, `ramifiedPrimeAt d i = 0`. -/
theorem ramifiedPrimeAt_eq_zero_of_le {d : ℤ} {i : ℕ} (hi : ramifiedPrimeCount d ≤ i) :
    ramifiedPrimeAt d i = 0 := by
  rw [ramifiedPrimeAt_def, List.getD_eq_default _ _ (by rwa [length_ramifiedPrimesList])]

/-- For `i < ramifiedPrimeCount d`, `ramifiedPrimeAt d i` belongs to the prime factors of
`|quadDisc d|`. -/
theorem ramifiedPrimeAt_mem_primeFactors {d : ℤ} {i : ℕ} (hi : i < ramifiedPrimeCount d) :
    ramifiedPrimeAt d i ∈ (quadDisc d).natAbs.primeFactors := by
  rw [ramifiedPrimeAt_eq_getElem hi, ← mem_ramifiedPrimesList_iff]
  exact List.getElem_mem _

/-- For `i < ramifiedPrimeCount d`, `ramifiedPrimeAt d i` is prime. -/
theorem ramifiedPrimeAt_prime {d : ℤ} {i : ℕ} (hi : i < ramifiedPrimeCount d) :
    (ramifiedPrimeAt d i).Prime :=
  Nat.prime_of_mem_primeFactors (ramifiedPrimeAt_mem_primeFactors hi)

/-- For `i < ramifiedPrimeCount d`, `ramifiedPrimeAt d i` divides `quadDisc d`. -/
theorem ramifiedPrimeAt_dvd_quadDisc {d : ℤ} {i : ℕ} (hi : i < ramifiedPrimeCount d) :
    (ramifiedPrimeAt d i : ℤ) ∣ quadDisc d :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
    (Nat.dvd_of_mem_primeFactors (ramifiedPrimeAt_mem_primeFactors hi)))

/-- `ramifiedPrimeAt d` is strictly increasing on `{i | i < ramifiedPrimeCount d}`. -/
theorem ramifiedPrimeAt_strictMono {d : ℤ} {i j : ℕ} (hij : i < j)
    (hj : j < ramifiedPrimeCount d) : ramifiedPrimeAt d i < ramifiedPrimeAt d j := by
  rw [ramifiedPrimeAt_eq_getElem (lt_trans hij hj), ramifiedPrimeAt_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp (sortedLT_ramifiedPrimesList d).pairwise i j _ _ hij

/-- The smallest rational prime `p_1` dividing `quadDisc d` (equal to `0` if none exists). -/
def smallestRamifiedPrime (d : ℤ) : ℕ :=
  ramifiedPrimeAt d 0

/-- Unfolding equation for `smallestRamifiedPrime`. -/
theorem smallestRamifiedPrime_def (d : ℤ) : smallestRamifiedPrime d = ramifiedPrimeAt d 0 := by
  rfl

/-- For `d > 1`, `smallestRamifiedPrime d` belongs to the prime factors of `|quadDisc d|`. -/
theorem smallestRamifiedPrime_mem_primeFactors {d : ℤ} (hd : 1 < d) :
    smallestRamifiedPrime d ∈ (quadDisc d).natAbs.primeFactors := by
  rw [smallestRamifiedPrime_def]
  exact ramifiedPrimeAt_mem_primeFactors (one_le_ramifiedPrimeCount hd)

/-- For `d > 1`, `smallestRamifiedPrime d` is prime. -/
theorem smallestRamifiedPrime_prime {d : ℤ} (hd : 1 < d) : (smallestRamifiedPrime d).Prime :=
  Nat.prime_of_mem_primeFactors (smallestRamifiedPrime_mem_primeFactors hd)

/-- For `d > 1`, `smallestRamifiedPrime d` divides `quadDisc d`. -/
theorem smallestRamifiedPrime_dvd_quadDisc {d : ℤ} (hd : 1 < d) :
    (smallestRamifiedPrime d : ℤ) ∣ quadDisc d := by
  rw [smallestRamifiedPrime_def]
  exact ramifiedPrimeAt_dvd_quadDisc (one_le_ramifiedPrimeCount hd)

/-- For `d > 1`, `a_{p_1}(d) = 1` at `p_1 = smallestRamifiedPrime d`. -/
theorem smallestRamifiedPrime_zetaCoeffQuad_eq_one {d : ℤ} (hd : 1 < d) :
    zetaCoeffQuad d (smallestRamifiedPrime d) = 1 :=
  ((mem_primeFactors_quadDisc_iff_zetaCoeffQuad_eq_one (by omega)).mp
    (smallestRamifiedPrime_mem_primeFactors hd)).2

/-- For `d > 1`, `smallestRamifiedPrime d` is less than or equal to every prime dividing
`quadDisc d`. -/
theorem smallestRamifiedPrime_le {d : ℤ} (hd : 1 < d) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ quadDisc d) : smallestRamifiedPrime d ≤ p := by
  have hlen : 0 < ((quadDisc d).natAbs.primeFactors.sort).length := by
    rw [Finset.length_sort, ← ramifiedPrimeCount_def]; exact one_le_ramifiedPrimeCount hd
  rw [smallestRamifiedPrime_def, ramifiedPrimeAt_eq_getElem (one_le_ramifiedPrimeCount hd)]
  change (quadDisc d).natAbs.primeFactors.sort[0] ≤ p
  rw [Finset.sorted_zero_eq_min']
  have hD0 : (quadDisc d).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (quadDisc_pos_of_pos (by omega)).ne'
  exact Finset.min'_le _ p
    (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd), hD0⟩)

/-- For `d > 0` with `2 ≤ ramifiedPrimeCount d`, `(smallestRamifiedPrime d)² < quadDisc d`. -/
theorem smallestRamifiedPrime_sq_lt_quadDisc {d : ℤ} (hd : 0 < d)
    (hr : 2 ≤ ramifiedPrimeCount d) : (smallestRamifiedPrime d : ℤ) ^ 2 < quadDisc d := by
  have hp₀ := ramifiedPrimeAt_prime (d := d) (by omega : 0 < ramifiedPrimeCount d)
  have hp₁ := ramifiedPrimeAt_prime (d := d) (by omega : 1 < ramifiedPrimeCount d)
  have hlt := ramifiedPrimeAt_strictMono (d := d) (by decide : 0 < 1) hr
  have hcop : (ramifiedPrimeAt d 0).Coprime (ramifiedPrimeAt d 1) :=
    (Nat.coprime_primes hp₀ hp₁).mpr hlt.ne
  have hdvd : ramifiedPrimeAt d 0 * ramifiedPrimeAt d 1 ∣ (quadDisc d).natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors (ramifiedPrimeAt_mem_primeFactors (by omega)))
      (Nat.dvd_of_mem_primeFactors (ramifiedPrimeAt_mem_primeFactors hr))
  have hDpos : 0 < quadDisc d := quadDisc_pos_of_pos hd
  have hle : ramifiedPrimeAt d 0 * ramifiedPrimeAt d 1 ≤ (quadDisc d).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hDpos.ne') hdvd
  have hsq : ramifiedPrimeAt d 0 * ramifiedPrimeAt d 0 <
      ramifiedPrimeAt d 0 * ramifiedPrimeAt d 1 := Nat.mul_lt_mul_of_pos_left hlt hp₀.pos
  rw [smallestRamifiedPrime_def, sq]
  have hD_eq : ((quadDisc d).natAbs : ℤ) = quadDisc d := Int.natAbs_of_nonneg hDpos.le
  omega

private lemma primeFactors_quadDisc_eq_pair_of_two {d : ℤ} (hr : ramifiedPrimeCount d = 2) :
    (quadDisc d).natAbs.primeFactors = {ramifiedPrimeAt d 0, ramifiedPrimeAt d 1} := by
  have hlt := ramifiedPrimeAt_strictMono (d := d) (by decide : 0 < 1) (by omega)
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    rw [← mem_ramifiedPrimesList_iff] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi2 : i < 2 := by rw [length_ramifiedPrimesList, hr] at hi; exact hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [← ramifiedPrimeAt_eq_getElem (by omega)]; exact Finset.mem_insert_self _ _
    · rw [← ramifiedPrimeAt_eq_getElem (by omega)]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [Finset.card_pair hlt.ne, ← ramifiedPrimeCount_def, hr]

/-- For square-free `d > 1` with `n_d = 2` and `h_d ∈ {1, 2}`, if the smallest ramified prime `p_1`
satisfies `p_1 ≡ 1 (mod 4)`, then `h_d = 2`. -/
theorem classNumberQuad_eq_two_of_smallestRamifiedPrime_mod_four_eq_one {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 2)
    (hh : classNumberQuad d ∈ ({1, 2} : Finset ℕ)) (hmod : smallestRamifiedPrime d % 4 = 1) :
    classNumberQuad d = 2 := by
  rcases Finset.mem_insert.mp hh with hh1 | hh2
  · exfalso
    have hd_eq := eq_prime_of_classNumberQuad_eq_one_of_zetaCoeffQuad_eq_one hsf hd
      (smallestRamifiedPrime_prime hd) hmod hh1 (smallestRamifiedPrime_zetaCoeffQuad_eq_one hd)
    have hr1 := (ramifiedPrimeCount_eq_one_iff hsf hd).mpr
      (Or.inr ⟨smallestRamifiedPrime d, smallestRamifiedPrime_prime hd, hmod, hd_eq⟩)
    omega
  · exact Finset.mem_singleton.mp hh2

/-- For square-free `d > 1` with `n_d = 2` and `h_d ∈ {1, 2}`, if the smallest ramified prime `p_1`
satisfies `p_1 ≡ 3 (mod 4)`, then `h_d = 1`. -/
theorem classNumberQuad_eq_one_of_smallestRamifiedPrime_mod_four_eq_three {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 2)
    (hh : classNumberQuad d ∈ ({1, 2} : Finset ℕ)) (hmod : smallestRamifiedPrime d % 4 = 3) :
    classNumberQuad d = 1 := by
  set p₁ := smallestRamifiedPrime d
  set p₂ := ramifiedPrimeAt d 1
  have hp₁ : p₁.Prime := smallestRamifiedPrime_prime hd
  have hp₂ : p₂.Prime := ramifiedPrimeAt_prime (by omega)
  have hlt : p₁ < p₂ := ramifiedPrimeAt_strictMono (by decide : 0 < 1) (by omega)
  have hpair := primeFactors_quadDisc_eq_pair_of_two hr
  rw [← smallestRamifiedPrime_def] at hpair
  have h2not : 2 ∉ (quadDisc d).natAbs.primeFactors := by
    rw [hpair]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hd1 : d % 4 = 1 := by
    by_contra hne
    rw [primeFactors_quadDisc_of_pos (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      at h2not
    exact h2not (Finset.mem_insert_self 2 _)
  have hpf_d : d.natAbs.primeFactors = {p₁, p₂} := by
    rw [primeFactors_quadDisc_of_pos (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hd1 h] at hpair
    exact hpair
  have hnat : d.natAbs = p₁ * p₂ := by
    rw [← Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hsf), hpf_d,
      Finset.prod_pair hlt.ne]
  have hd_eq : d = (p₁ : ℤ) * p₂ := by omega
  have hp₂3 : p₂ % 4 = 3 := by
    have hm : (p₁ * p₂) % 4 = 1 := by omega
    have hmul := Nat.mul_mod p₁ p₂ 4; rw [hmod] at hmul; omega
  have hodd : Odd (classNumberQuad d) := (odd_classNumberQuad_iff_radicand hsf hd).mpr
    (Or.inr (Or.inr (Or.inr ⟨p₁, p₂, hp₁, hp₂, hlt.ne, hmod, hp₂3, hd_eq⟩)))
  rcases Finset.mem_insert.mp hh with hh1 | hh2
  · exact hh1
  · exfalso; rw [Finset.mem_singleton.mp hh2] at hodd; obtain ⟨k, hk⟩ := hodd; omega

private lemma eq_prime_or_two_mul_of_smallestRamifiedPrime_eq_two {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hr : ramifiedPrimeCount d = 2) (hp₁ : smallestRamifiedPrime d = 2) :
    d = ramifiedPrimeAt d 1 ∨ d = 2 * (ramifiedPrimeAt d 1 : ℤ) := by
  set p₂ := ramifiedPrimeAt d 1
  have hp₂ : p₂.Prime := ramifiedPrimeAt_prime (by omega)
  have hlt : 2 < p₂ := hp₁ ▸ ramifiedPrimeAt_strictMono (by decide : 0 < 1) (by omega)
  have hpair := primeFactors_quadDisc_eq_pair_of_two hr
  rw [← smallestRamifiedPrime_def, hp₁] at hpair
  have hd_ne1 : d % 4 ≠ 1 := by
    intro hd1
    rw [primeFactors_quadDisc_of_pos (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hd1 h] at hpair
    have h2 : 2 ∈ d.natAbs.primeFactors := hpair ▸ Finset.mem_insert_self 2 {p₂}
    have hdvd := Nat.dvd_of_mem_primeFactors h2; omega
  rw [primeFactors_quadDisc_of_pos (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne1]
    at hpair
  have hp₂_mem : p₂ ∈ d.natAbs.primeFactors := by
    have h : p₂ ∈ insert 2 d.natAbs.primeFactors :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
    rcases Finset.mem_insert.mp h with h2 | h'
    · omega
    · exact h'
  have hsub : d.natAbs.primeFactors ⊆ {2, p₂} := fun q hq ↦
    hpair ▸ Finset.mem_insert_of_mem hq
  by_cases h2mem : 2 ∈ d.natAbs.primeFactors
  · have hpf : d.natAbs.primeFactors = {2, p₂} := Finset.Subset.antisymm hsub fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact h2mem
      · exact Finset.mem_singleton.mp hq' ▸ hp₂_mem
    have hnat : d.natAbs = 2 * p₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hsf), hpf,
        Finset.prod_pair hlt.ne]
    exact Or.inr (by omega)
  · have hpf : d.natAbs.primeFactors = {p₂} := Finset.Subset.antisymm
      (fun q hq ↦ by
        rcases Finset.mem_insert.mp (hsub hq) with rfl | hq'
        · exact absurd hq h2mem
        · exact hq')
      (Finset.singleton_subset_iff.mpr hp₂_mem)
    have hnat : d.natAbs = p₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hsf), hpf,
        Finset.prod_singleton]
    exact Or.inl (by omega)

/-- Companion to the smallest-ramified-prime dichotomy at `p_1 = 2`: if `n_d = 2`, `h_d ∈ {1, 2}`,
`smallestRamifiedPrime d = 2`, and `p_2 ≡ 3 (mod 4)`, then `h_d = 1`. -/
theorem classNumberQuad_eq_one_of_smallestRamifiedPrime_eq_two_of_second_mod_four_eq_three {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 2)
    (hh : classNumberQuad d ∈ ({1, 2} : Finset ℕ)) (hp₁ : smallestRamifiedPrime d = 2)
    (hp₂_mod : ramifiedPrimeAt d 1 % 4 = 3) : classNumberQuad d = 1 := by
  have hp₂ : (ramifiedPrimeAt d 1).Prime := ramifiedPrimeAt_prime (by omega)
  have hodd : Odd (classNumberQuad d) := by
    rcases eq_prime_or_two_mul_of_smallestRamifiedPrime_eq_two hsf hd hr hp₁ with hd_eq | hd_eq
    · exact (odd_classNumberQuad_iff_radicand hsf hd).mpr
        (Or.inr (Or.inl ⟨ramifiedPrimeAt d 1, hp₂, Or.inr hp₂_mod, hd_eq⟩))
    · exact (odd_classNumberQuad_iff_radicand hsf hd).mpr
        (Or.inr (Or.inr (Or.inl ⟨ramifiedPrimeAt d 1, hp₂, hp₂_mod, hd_eq⟩)))
  rcases Finset.mem_insert.mp hh with hh1 | hh2
  · exact hh1
  · exfalso; rw [Finset.mem_singleton.mp hh2] at hodd; obtain ⟨k, hk⟩ := hodd; omega

/-- Companion to the smallest-ramified-prime dichotomy at `p_1 = 2`: if `n_d = 2`, `h_d ∈ {1, 2}`,
`smallestRamifiedPrime d = 2`, and `p_2 ≡ 1 (mod 4)`, then `h_d = 2`. -/
theorem classNumberQuad_eq_two_of_smallestRamifiedPrime_eq_two_of_second_mod_four_eq_one {d : ℤ}
    (hsf : Squarefree d) (hd : 1 < d) (hr : ramifiedPrimeCount d = 2)
    (hh : classNumberQuad d ∈ ({1, 2} : Finset ℕ)) (hp₁ : smallestRamifiedPrime d = 2)
    (hp₂_mod : ramifiedPrimeAt d 1 % 4 = 1) : classNumberQuad d = 2 := by
  set p₂ := ramifiedPrimeAt d 1
  have hp₂ : p₂.Prime := ramifiedPrimeAt_prime (by omega)
  have hlt : 2 < p₂ := hp₁ ▸ ramifiedPrimeAt_strictMono (by decide : 0 < 1) (by omega)
  rcases eq_prime_or_two_mul_of_smallestRamifiedPrime_eq_two hsf hd hr hp₁ with hd_eq | hd_eq
  · exfalso
    have hr1 := (ramifiedPrimeCount_eq_one_iff hsf hd).mpr (Or.inr ⟨p₂, hp₂, hp₂_mod, hd_eq⟩)
    omega
  · have hndvd : ¬ (p₂ : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast]
      exact fun hdvd ↦ by have := Nat.le_of_dvd (by decide) hdvd; omega
    have hge2 : 2 ≤ classNumberQuad d := hd_eq ▸ two_le_classNumberQuad_mul_prime hp₂ hp₂_mod
      (squarefree_int_of_prime Nat.prime_two) (by omega) hndvd
    rcases Finset.mem_insert.mp hh with hh1 | hh2
    · omega
    · exact Finset.mem_singleton.mp hh2

end Papers.arxiv_2209_09283
