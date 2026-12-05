module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Lyle Muller, Tung T. Nguyen,
   Nguyễn Duy Tân, "On the Paley graph of a quadratic character", arXiv:2212.02005,
   https://arxiv.org/abs/2212.02005. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RamanujanGraph
public import Papers.arxiv_2212_02005.Spectrum

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.Prime

/-!
# Complete Classification of Ramanujan Generalized Paley Graphs

Formalization of Section 4 of Ján Mináč, Lyle Muller, Tung T. Nguyen, and Nguyễn Duy Tân,
"On the Paley graph of a quadratic character" (`arXiv:2212.02005v2`,
`paley_graph_v2.tex`, lines 451–658).

## Mathematical scope

1. **Ramanujan criterion via the explicit Paley spectrum (Definition 4.1)**:
   equivalence `(paleyGraph Δ hΔ hΔ1).IsRamanujanGraph ↔ (paleyGraph Δ hΔ hΔ1).IsRamanujan r`
   (`r = φ(D) / 2`), squared-eigenvalue characterization in terms of proper divisors `d ∣ D` and
   `(±√D + μ(D)) / 2`, and unconditional proof that prime fundamental discriminants
   `Δ = p ≡ 1 (mod 4)` yield Ramanujan graphs.
2. **Composite discriminant criterion (Lemma 4.2, `\label{lem:Paley_Ramanujan}`)**:
   for every composite positive fundamental discriminant `1 < Δ` with `D = |Δ| ≠ 8`, letting `p`
   denote the smallest odd prime divisor of `D`, `P_Δ` is a Ramanujan graph if and only if
   `φ(D) / (p - 1)^2 + 16 / φ(D) ≤ 8` together with
   `φ(D) / D ≥ 1 / 8 + 1 / (4 √D) + 17 / (8 D)` (when `D` is odd) or
   `φ(D) / D ≥ 1 / 8 + 2 / D` (when `D` is even).
3. **Complete 7-family classification (Theorem 4.3, `\label{thm:Paley_Ramanujan}`)**:
   for every positive fundamental discriminant `1 < Δ` (`D = |Δ|`), `P_Δ` is a Ramanujan graph if
   and only if `D` belongs to one of the seven families:
   (1) `D = 8`,
   (2) `D = 4p` with `p` prime and `p ≡ 3 (mod 4)`,
   (3) `D = 8p` with `p` an odd prime,
   (4) `D = 4p₁p₂` with `p₁, p₂` prime, `p₁p₂ ≡ 3 (mod 4)`, and `p₁ < p₂ ≤ 4p₁ - 5`,
   (5) `D = 8p₁p₂` with `p₁, p₂` prime and `2 < p₁ < p₂ ≤ 2p₁ - 3`,
   (6) `D = p` with `p` prime and `p ≡ 1 (mod 4)`,
   (7) `D = p₁p₂` with `p₁, p₂` prime, `p₁p₂ ≡ 1 (mod 4)`, and `p₁ < p₂ ≤ 8p₁ - 9`.
4. **Infinite families & concrete witnesses for all 7 cases (Remark 4.4)**:
   unconditional proof via Dirichlet's theorem on primes in arithmetic progressions
   (`Nat.infinite_setOfPred_prime_and_modEq`) that infinitely many fundamental discriminants
   produce Ramanujan generalized Paley graphs (families (2), (3), and (6)), together with
   verified witnesses `P_8`, `P_{12}`, `P_{24}`, `P_{60}`, `P_{280}`, `P_5`, `P_{21}` covering all
   seven cases and the non-Ramanujan witness `P_{120}`.

## Main declarations

- `Papers.arxiv_2212_02005.isRamanujanGraph_paleyGraph_iff`,
  `Papers.arxiv_2212_02005.isRamanujan_paleyGraph_iff_sq_le`,
  `Papers.arxiv_2212_02005.isRamanujan_paleyGraph_of_prime`
- `Papers.arxiv_2212_02005.isFundamentalDiscr_eight_ramanujan`,
  `Papers.arxiv_2212_02005.not_prime_eight`, `Papers.arxiv_2212_02005.no_odd_prime_dvd_eight`,
  `Papers.arxiv_2212_02005.isRamanujan_paleyGraph_eight`,
  `Papers.arxiv_2212_02005.isRamanujanGraph_paleyGraph_eight`,
  `Papers.arxiv_2212_02005.exists_smallest_odd_prime_divisor`,
  `Papers.arxiv_2212_02005.isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight`
- `Papers.arxiv_2212_02005.IsRamanujanPaleyDiscriminant`,
  `Papers.arxiv_2212_02005.isRamanujanGraph_paleyGraph_iff_classification`
- `Papers.arxiv_2212_02005.isFundamentalDiscr_of_prime_mod_four_eq_one`,
  `Papers.arxiv_2212_02005.infinite_ramanujan_paleyGraph_prime_mod_four_eq_one`,
  `Papers.arxiv_2212_02005.infinite_ramanujan_paleyGraph_four_mul_prime`,
  `Papers.arxiv_2212_02005.infinite_ramanujan_paleyGraph_eight_mul_prime`,
  `Papers.arxiv_2212_02005.infinite_isRamanujanGraph_paleyGraph`, and concrete witnesses
  `isRamanujanGraph_paleyGraph_{five,twelve,twentyOne,twentyFour,sixty,twoHundredEighty}` and
  `not_isRamanujanGraph_paleyGraph_oneHundredTwenty`

## Source correspondence

- `paley_graph_v2.tex` (Section 4, lines 451–658):
  - Definition 4.1 (lines 454–463): `SimpleGraph.IsRamanujan`,
    `SimpleGraph.IsRamanujanGraph`, `isRamanujanGraph_paleyGraph_iff`,
    `isRamanujan_paleyGraph_iff_sq_le`.
  - Prime discriminant case (line 464): `isRamanujan_paleyGraph_of_prime`.
  - Lemma 4.2 (lines 466–501):
    `isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight` (with `Δ = 8` witness
    `no_odd_prime_dvd_eight`, `isRamanujanGraph_paleyGraph_eight`).
  - Theorem 4.3 (lines 502–637):
    `IsRamanujanPaleyDiscriminant`, `isRamanujanGraph_paleyGraph_iff_classification`.
  - Remark 4.4 (lines 638–658): `infinite_ramanujan_paleyGraph_prime_mod_four_eq_one`,
    `infinite_ramanujan_paleyGraph_four_mul_prime`,
    `infinite_ramanujan_paleyGraph_eight_mul_prime`,
    `infinite_isRamanujanGraph_paleyGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2212_02005

open Finset SimpleGraph TauCeti TauCeti.Multiquadratic
open scoped ArithmeticFunction.Moebius

private lemma moebius_bounds' (n : ℕ) : -1 ≤ μ n ∧ μ n ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;> simp [h]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    norm_num

private lemma four_mul_deg_sub_one_eq {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) = 2 * (Δ.natAbs.totient : ℝ) - 4 := by
  have h2r := two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
  have h2rR : (2 : ℝ) * ((Δ.natAbs.totient / 2 : ℕ) : ℝ) = (Δ.natAbs.totient : ℝ) := by
    exact_mod_cast h2r
  linarith

private lemma exists_two_pow_mul_odd_of_isFundamentalDiscr {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) :
    ∃ a k : ℕ, Odd k ∧ Δ.natAbs = 2 ^ a * k ∧ a ≤ 3 ∧ a ≠ 1 ∧ Squarefree k := by
  set D := Δ.natAbs
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  obtain ⟨a, k, hk_odd, hD_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : D ≠ 0)
  have ha_le : a ≤ 3 := by
    by_contra! ha
    have h16 : (16 : ℤ) ∣ Δ := by
      have h16D : 16 ∣ D :=
        dvd_trans (by decide : 16 ∣ 2 ^ 4)
          (by rw [hD_eq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) k)
      have hcast : ((16 : ℕ) : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr h16D
      have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
      simpa [hDΔ] using hcast
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, hsf, _⟩
    · omega
    · obtain ⟨m, hm⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
      obtain ⟨r, hr⟩ := h16
      have hm_eq : Δ / 4 = 4 * r := by rw [hm]; omega
      rw [hm_eq] at hsf
      exact absurd (hsf 2 ⟨r, by ring⟩) (by norm_num [Int.isUnit_iff])
  have ha_ne1 : a ≠ 1 := by
    rintro rfl
    have hmod2 : D % 4 = 2 := by obtain ⟨r, rfl⟩ := hk_odd; omega
    have hmodΔ := hΔ.emod_four_eq_zero_or_one
    have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
    omega
  have hk_sf : Squarefree k := by
    have hk_dvd : k ∣ D := hD_eq ▸ dvd_mul_left k _
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨_, hsf⟩ | ⟨h4, hsf, _⟩
    · exact (Int.squarefree_natAbs.mpr hsf).squarefree_of_dvd hk_dvd
    · obtain ⟨m, hm⟩ : (4 : ℤ) ∣ Δ := Int.dvd_of_emod_eq_zero h4
      have hm_eq : Δ / 4 = m := by rw [hm]; omega
      rw [hm_eq] at hsf
      have hD4 : D = 4 * m.natAbs := by dsimp only [D]; rw [hm, Int.natAbs_mul]; norm_num
      have hk_m : k ∣ m.natAbs :=
        (Nat.Coprime.symm (Nat.coprime_two_left.mpr hk_odd |>.pow_left 2)).dvd_of_dvd_mul_left
          (hD4 ▸ hk_dvd)
      exact (Int.squarefree_natAbs.mpr hsf).squarefree_of_dvd hk_m
  exact ⟨a, k, hk_odd, hD_eq, ha_le, ha_ne1, hk_sf⟩

private lemma sqrt_add_one_lt_totient_of_ne {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (hD8 : Δ.natAbs ≠ 8) (hD12 : Δ.natAbs ≠ 12) (hD24 : Δ.natAbs ≠ 24) :
    Real.sqrt Δ.natAbs + 1 < (Δ.natAbs.totient : ℝ) := by
  set D := Δ.natAbs
  have h5 : 5 ≤ D := by
    have := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
    omega
  by_cases hprime : D.Prime
  · have hphi : (D.totient : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
    have hD_ge : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h5
    have hsq_lt : Real.sqrt (D : ℝ) < (D : ℝ) - 2 := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  · obtain ⟨a, k, hk_odd, hD_eq, ha_le, ha_ne1, hk_sf⟩ :=
      exists_two_pow_mul_odd_of_isFundamentalDiscr hΔ hΔ1
    have hD_eq' : D = 2 ^ a * k := hD_eq
    have hk_ne1 : k ≠ 1 := by
      rintro rfl; rw [mul_one] at hD_eq'; interval_cases a <;> omega
    have hk_ne3 : k ≠ 3 := by
      rintro rfl; interval_cases a <;> omega
    have hex_p5 : ∃ p ∈ k.primeFactors, 5 ≤ p := by
      by_contra! hall
      have hsub : k.primeFactors ⊆ {3} := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpo := hk_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hlt5 := hall p hp
        obtain ⟨r, rfl⟩ := hpo
        have := hpp.two_le
        simp only [Finset.mem_singleton]; omega
      have hprod := Nat.prod_primeFactors_of_squarefree hk_sf
      have hdvd3 : k ∣ 3 := by
        rw [← hprod]; simpa using Finset.prod_dvd_prod_of_subset _ _ id hsub
      have := Nat.le_of_dvd (by decide) hdvd3
      obtain ⟨r, rfl⟩ := hk_odd; omega
    obtain ⟨p₀, hp₀, hp₀_ge5⟩ := hex_p5
    have h3_le_tot_sq : 3 * D ≤ D.totient ^ 2 := by
      have hcop_2k : Nat.Coprime (2 ^ a) k := (Nat.coprime_two_left.mpr hk_odd).pow_left a
      have h2_sq : 2 ^ a ≤ (2 ^ a).totient ^ 2 := by
        interval_cases a
        · decide
        · exact absurd rfl ha_ne1
        · decide
        · decide
      have hk_sq : 3 * k ≤ k.totient ^ 2 := by
        have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hk_sf
        have htot : ∏ p ∈ k.primeFactors, (p - 1) = k.totient := by
          have hmul := Nat.totient_mul_prod_primeFactors k
          rw [hprod, mul_comm k.totient k] at hmul
          exact (Nat.eq_of_mul_eq_mul_left hk_odd.pos hmul).symm
        conv_lhs => rw [← hprod]
        conv_rhs => rw [← htot]
        rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hp₀,
          ← Finset.mul_prod_erase _ _ hp₀]
        have hp₀_ineq : 3 * p₀ ≤ (p₀ - 1) ^ 2 := by
          have h1 : p₀ - 1 + 1 = p₀ := Nat.sub_add_cancel (by omega)
          nlinarith
        have hrest_le :
            ∏ p ∈ k.primeFactors.erase p₀, p ≤
              ∏ p ∈ k.primeFactors.erase p₀, (p - 1) ^ 2 := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hp_mem := (Finset.mem_erase.mp hp).2
          have hpp := Nat.prime_of_mem_primeFactors hp_mem
          have hpo := hk_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
          obtain ⟨r, rfl⟩ := hpo
          have hsub : 2 * r + 1 - 1 = 2 * r := Nat.add_sub_cancel (2 * r) 1
          have hr1 : 1 ≤ r := by have := hpp.two_le; omega
          have hsq4 : 2 * r + 1 ≤ 4 * r ^ 2 := by nlinarith
          have hsq2 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
          rw [hsub, hsq2]; exact hsq4
        calc 3 * (p₀ * ∏ p ∈ k.primeFactors.erase p₀, p)
            = (3 * p₀) * ∏ p ∈ k.primeFactors.erase p₀, p := by ring
          _ ≤ (p₀ - 1) ^ 2 * ∏ p ∈ k.primeFactors.erase p₀, (p - 1) ^ 2 :=
              Nat.mul_le_mul hp₀_ineq hrest_le
      rw [hD_eq', Nat.totient_mul hcop_2k, mul_pow]
      have hmul_le : 2 ^ a * (3 * k) ≤ (2 ^ a).totient ^ 2 * k.totient ^ 2 :=
        Nat.mul_le_mul h2_sq hk_sq
      linarith
    have hD_ge15 : 15 ≤ D := by
      by_cases ha0 : a = 0
      · subst ha0; simp only [pow_zero, one_mul] at hD_eq
        have hcomp_k : ¬ k.Prime := by rwa [← hD_eq]
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hk_ne1
        obtain ⟨r, hr⟩ := hq_dvd
        have hq_odd : Odd q := hk_odd.of_dvd_nat ⟨r, hr⟩
        have hr_odd : Odd r := hk_odd.of_dvd_nat ⟨q, by rw [hr, mul_comm]⟩
        have hr_ne1 : r ≠ 1 := fun h1 ↦ hcomp_k (by rwa [hr, h1, mul_one])
        have hqr_ne : q ≠ r := by
          rintro rfl
          have hsf_k : Squarefree (q * q) := hr ▸ hk_sf
          have hu := hsf_k q ⟨1, by ring⟩
          rw [Nat.isUnit_iff] at hu; omega
        have hq3 : 3 ≤ q := by obtain ⟨t, rfl⟩ := hq_odd; have := hq_prime.two_le; omega
        have hr3 : 3 ≤ r := by obtain ⟨t, rfl⟩ := hr_odd; omega
        have hqr15 : 15 ≤ q * r := by
          obtain ⟨tq, rfl⟩ := hq_odd; obtain ⟨tr, rfl⟩ := hr_odd
          have hsum : 3 ≤ tq + tr := by omega
          nlinarith
        omega
      · have h4_le : 4 ≤ 2 ^ a := by interval_cases a <;> omega
        have hp₀_le_k : p₀ ≤ k := Nat.le_of_dvd hk_odd.pos (Nat.dvd_of_mem_primeFactors hp₀)
        nlinarith
    have hD_real : (15 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge15
    have h3D_real : 3 * (D : ℝ) ≤ (D.totient : ℝ) ^ 2 := by exact_mod_cast h3_le_tot_sq
    have htot_nonneg : (0 : ℝ) ≤ (D.totient : ℝ) := Nat.cast_nonneg _
    have hlhs_nonneg : 0 ≤ Real.sqrt (D : ℝ) + 1 := by positivity
    refine (sq_lt_sq₀ hlhs_nonneg htot_nonneg).mp ?_
    have hsq2 : (Real.sqrt (D : ℝ) + 1) ^ 2 = (D : ℝ) + 2 * Real.sqrt (D : ℝ) + 1 := by
      rw [add_sq, Real.sq_sqrt (by linarith)]; ring
    have h2sq : 2 * Real.sqrt (D : ℝ) < (D : ℝ) := by
      refine (sq_lt_sq₀ (by positivity) (by linarith)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    linarith

private lemma sqrt_lt_totient {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    Real.sqrt Δ.natAbs < (Δ.natAbs.totient : ℝ) := by
  by_cases h8 : Δ.natAbs = 8
  · rw [h8]
    have hphi8 : ((8 : ℕ).totient : ℝ) = 4 := by norm_num [show Nat.totient 8 = 4 by decide]
    have hsq8 : Real.sqrt (8 : ℕ) < 3 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  by_cases h12 : Δ.natAbs = 12
  · rw [h12]
    have hphi12 : ((12 : ℕ).totient : ℝ) = 4 := by norm_num [show Nat.totient 12 = 4 by decide]
    have hsq12 : Real.sqrt (12 : ℕ) < 4 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  by_cases h24 : Δ.natAbs = 24
  · rw [h24]
    have hphi24 : ((24 : ℕ).totient : ℝ) = 8 := by norm_num [show Nat.totient 24 = 8 by decide]
    have hsq24 : Real.sqrt (24 : ℕ) < 5 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  linarith [sqrt_add_one_lt_totient_of_ne hΔ hΔ1 h8 h12 h24]

private lemma abs_coprime_eigs_lt_deg {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    |(1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))| <
        ((Δ.natAbs.totient / 2 : ℕ) : ℝ) ∧
      |(1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))| <
        ((Δ.natAbs.totient / 2 : ℕ) : ℝ) := by
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hDΔ : (Δ.natAbs : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
  have h4dvd := four_dvd_totient_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have h2r := two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
  have h2rR : (2 : ℝ) * ((Δ.natAbs.totient / 2 : ℕ) : ℝ) = (Δ.natAbs.totient : ℝ) := by
    exact_mod_cast h2r
  have htot_posN : 0 < Δ.natAbs.totient := Nat.totient_pos.mpr (by omega)
  have htot_ge4 : (4 : ℝ) ≤ (Δ.natAbs.totient : ℝ) := by
    have : 4 ≤ Δ.natAbs.totient := by obtain ⟨t, ht⟩ := h4dvd; omega
    exact_mod_cast this
  have hsq_gt2 : (2 : ℝ) < Real.sqrt Δ.natAbs := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (5 : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast (show 5 ≤ Δ.natAbs by omega)
    linarith
  by_cases hodd : Odd Δ.natAbs
  · obtain ⟨k, hk⟩ := hodd
    have hmu_lo : (-1 : ℝ) ≤ (μ Δ.natAbs : ℝ) := by exact_mod_cast (moebius_bounds' Δ.natAbs).1
    have hmu_hi : (μ Δ.natAbs : ℝ) ≤ 1 := by exact_mod_cast (moebius_bounds' Δ.natAbs).2
    have hsq_lt := sqrt_add_one_lt_totient_of_ne hΔ hΔ1 (by omega) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  · have h4D : 4 ∣ Δ.natAbs := by
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, _, _⟩
      · exfalso; obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hodd; exact hodd ⟨t, by omega⟩
      · exact Int.natCast_dvd_natCast.mp (by simpa using h4)
    have hmu0 : (μ Δ.natAbs : ℝ) = 0 := by
      have hnot_sf : ¬ Squarefree Δ.natAbs := fun hsf ↦ by
        have hu := hsf 2 h4D; rw [Nat.isUnit_iff] at hu; omega
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf, Int.cast_zero]
    have hsq_lt := sqrt_lt_totient hΔ hΔ1
    rw [hmu0]
    refine ⟨?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith

/-! ### 1. Definition 4.1 and Squared-Eigenvalue Criterion for `paleyGraph` -/

section RamanujanCriterion

/-- For every positive fundamental discriminant `1 < Δ`, `paleyGraph Δ hΔ hΔ1` is a Ramanujan graph
if and only if it is `(Δ.natAbs.totient / 2)`-regular Ramanujan. -/
theorem isRamanujanGraph_paleyGraph_iff {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph ↔
      (paleyGraph Δ hΔ hΔ1).IsRamanujan (Δ.natAbs.totient / 2) := by
  intro _
  exact (isRegularOfDegree_paleyGraph hΔ hΔ1).isRamanujanGraph_iff

/-- **Spectrum criterion for `P_Δ` to be Ramanujan (Definition 4.1 + Theorem 3.5)**:
`paleyGraph Δ hΔ hΔ1` is `(Δ.natAbs.totient / 2)`-regular Ramanujan if and only if every proper
divisor eigenvalue `(1 / 2) * (φ(D) / φ(d)) * μ(d)` with absolute value `< r` and both coprime
eigenvalues `(1 / 2) * (±√D + μ(D))` have square at most `4 * (r - 1)`. -/
theorem isRamanujan_paleyGraph_iff_sq_le {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    let D := Δ.natAbs
    let r := D.totient / 2
    (paleyGraph Δ hΔ hΔ1).IsRamanujan r ↔
      (∀ d ∈ D.divisors.erase D,
        |((1 / 2 : ℝ) * ((D.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ))| < (r : ℝ) →
        ((1 / 2 : ℝ) * ((D.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ)) ^ 2 ≤
          4 * ((r : ℝ) - 1)) ∧
      ((1 / 2 : ℝ) * (Real.sqrt D + (μ D : ℝ))) ^ 2 ≤ 4 * ((r : ℝ) - 1) ∧
      ((1 / 2 : ℝ) * (-Real.sqrt D + (μ D : ℝ))) ^ 2 ≤ 4 * ((r : ℝ) - 1) := by
  intro _ D r
  let : DecidableRel (paleyGraph Δ hΔ hΔ1).Adj := instDecidableRelPaleyGraphAdj Δ hΔ hΔ1
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have htot_posN : 0 < Δ.natAbs.totient := Nat.totient_pos.mpr (by omega)
  have h4dvd := four_dvd_totient_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hr_pos : 1 ≤ r := by
    obtain ⟨t, ht⟩ := h4dvd
    dsimp only [r, D]
    omega
  rw [isRamanujan_iff_sq_le_of_mem_spectrumMultiset hr_pos (paleyGraph_connected hΔ hΔ1)
    (isRegularOfDegree_paleyGraph hΔ hΔ1)]
  simp_rw [mem_spectrumMultiset_paleyGraph_iff hΔ hΔ1]
  obtain ⟨hlt_pos, hlt_neg⟩ := abs_coprime_eigs_lt_deg hΔ hΔ1
  constructor
  · intro h
    refine ⟨fun d hd hlt ↦ h _ (Or.inl ⟨d, hd, rfl⟩) hlt, ?_, ?_⟩
    · exact h _ (Or.inr (Or.inl rfl)) hlt_pos
    · exact h _ (Or.inr (Or.inr rfl)) hlt_neg
  · rintro ⟨hdiv, hpos, hneg⟩ θ (⟨d, hd, rfl⟩ | rfl | rfl) hlt
    · exact hdiv d hd hlt
    · exact hpos
    · exact hneg

/-- Every prime fundamental discriminant `Δ = p ≡ 1 (mod 4)` gives a Ramanujan Paley graph `P_p`. -/
theorem isRamanujan_paleyGraph_of_prime {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (hp : Δ.natAbs.Prime) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).IsRamanujan (Δ.natAbs.totient / 2) := by
  intro _
  have hiff := isRamanujan_paleyGraph_iff_sq_le hΔ hΔ1
  dsimp only at hiff
  rw [hiff]
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have h5N : 5 ≤ Δ.natAbs := by omega
  have h2r := two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
  have h2rR : (2 : ℝ) * ((Δ.natAbs.totient / 2 : ℕ) : ℝ) = (Δ.natAbs.totient : ℝ) := by
    exact_mod_cast h2r
  have hphi : (Δ.natAbs.totient : ℝ) = (Δ.natAbs : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hmu : (μ Δ.natAbs : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hp]
    norm_num
  have hD5 : (5 : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast h5N
  have hsq_pos : ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))) ^ 2 ≤
      4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) := by
    rw [hmu]
    have h4r : 4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) = 2 * (Δ.natAbs : ℝ) - 6 := by
      linarith
    rw [h4r]
    have hsq_id : ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + -1)) ^ 2 =
        ((Δ.natAbs : ℝ) - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by
      have hsq2 : Real.sqrt Δ.natAbs ^ 2 = (Δ.natAbs : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      calc ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + -1)) ^ 2
          = (Real.sqrt Δ.natAbs ^ 2 - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by ring
        _ = ((Δ.natAbs : ℝ) - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by rw [hsq2]
    rw [hsq_id]
    have hsq_nonneg : 0 ≤ Real.sqrt Δ.natAbs := Real.sqrt_nonneg _
    linarith
  have hsq_neg : ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))) ^ 2 ≤
      4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) := by
    rw [hmu]
    have h4r : 4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) = 2 * (Δ.natAbs : ℝ) - 6 := by
      linarith
    rw [h4r]
    have hsq_id : ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + -1)) ^ 2 =
        ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by
      have hsq2 : Real.sqrt Δ.natAbs ^ 2 = (Δ.natAbs : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      calc ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + -1)) ^ 2
          = (Real.sqrt Δ.natAbs ^ 2 + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by ring
        _ = ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by rw [hsq2]
    rw [hsq_id]
    have h2sq : 2 * Real.sqrt Δ.natAbs < (Δ.natAbs : ℝ) := by
      refine (sq_lt_sq₀ (by positivity) (by linarith)).mp ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith
    linarith
  refine ⟨fun d hd hlt ↦ ?_, hsq_pos, hsq_neg⟩
  have hd_dvd : d ∣ Δ.natAbs := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
  have hd_ne : d ≠ Δ.natAbs := (Finset.mem_erase.mp hd).1
  rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl
  · simp only [Nat.totient_one, Nat.cast_one, div_one, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, mul_one] at hlt
    rw [abs_of_nonneg (by positivity)] at hlt
    linarith
  · exact absurd rfl hd_ne

end RamanujanCriterion

/-! ### 2. Lemma 4.2 and `Δ = 8` Boundary-Case Witness -/

section CompositeLemma

/-- `8` is a positive fundamental discriminant. -/
theorem isFundamentalDiscr_eight_ramanujan : (8 : ℤ).IsFundamentalDiscr := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  right
  refine ⟨by decide, ?_, by decide⟩
  norm_num

/-- `8` is not a prime number. -/
theorem not_prime_eight : ¬ (8 : ℕ).Prime := by decide

/-- **Boundary-case witness for Lemma 4.2**: `D = 8` is not prime,
yet `8` has no odd prime divisor at all. -/
theorem no_odd_prime_dvd_eight : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ 8 := by
  rintro ⟨p, hp, hodd, hdvd⟩
  have hle := Nat.le_of_dvd (by decide) hdvd
  have h2 := hp.two_le
  obtain ⟨t, ht⟩ := hodd
  interval_cases p <;> omega

/-- `P_8` is a `2`-regular Ramanujan graph (and hence `IsRamanujanGraph`). -/
theorem isRamanujan_paleyGraph_eight :
    (paleyGraph 8 isFundamentalDiscr_eight_ramanujan (by norm_num)).IsRamanujan 2 := by
  have h8N : (8 : ℤ).natAbs = 8 := by decide
  have hiff := isRamanujan_paleyGraph_iff_sq_le isFundamentalDiscr_eight_ramanujan (by norm_num)
  dsimp only at hiff
  have h : (paleyGraph 8 isFundamentalDiscr_eight_ramanujan (by norm_num)).IsRamanujan
      ((8 : ℤ).natAbs.totient / 2) := by
    rw [hiff]
    simp only [h8N]
    have hdiv : (8 : ℕ).divisors.erase 8 = {1, 2, 4} := by decide
    have htot8 : Nat.totient 8 = 4 := by decide
    have hmu8 : μ 8 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hsf ↦ by
      have hu := hsf 2 (by decide); rw [Nat.isUnit_iff] at hu; omega)
    refine ⟨fun d hd hlt ↦ ?_, ?_, ?_⟩
    · rw [hdiv] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · simp only [Nat.totient_one, Nat.cast_one, div_one, ArithmeticFunction.moebius_apply_one,
          Int.cast_one, mul_one, htot8] at hlt
        norm_num at hlt
      · rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        norm_num [show Nat.totient 2 = 1 by decide, htot8]
      · have hmu4 : μ 4 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hsf ↦ by
          have hu := hsf 2 (by decide); rw [Nat.isUnit_iff] at hu; omega)
        norm_num [show Nat.totient 4 = 2 by decide, hmu4, htot8]
    · rw [hmu8, htot8]
      have hsq2 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      calc ((1 / 2 : ℝ) * (Real.sqrt 8 + (0 : ℤ))) ^ 2 = Real.sqrt 8 ^ 2 / 4 := by push_cast; ring
        _ = 2 := by rw [hsq2]; norm_num
        _ ≤ 4 * (((4 / 2 : ℕ) : ℝ) - 1) := by norm_num
    · rw [hmu8, htot8]
      have hsq2 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      calc ((1 / 2 : ℝ) * (-Real.sqrt 8 + (0 : ℤ))) ^ 2 = Real.sqrt 8 ^ 2 / 4 := by push_cast; ring
        _ = 2 := by rw [hsq2]; norm_num
        _ ≤ 4 * (((4 / 2 : ℕ) : ℝ) - 1) := by norm_num
  exact (show (8 : ℤ).natAbs.totient / 2 = 2 by decide) ▸ h

/-- `P_8` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_eight :
    (paleyGraph 8 isFundamentalDiscr_eight_ramanujan (by norm_num)).IsRamanujanGraph :=
  ⟨2, isRamanujan_paleyGraph_eight⟩

/-- Every composite positive fundamental discriminant `1 < Δ` with `Δ.natAbs ≠ 8` admits a
smallest odd prime divisor `p`. -/
theorem exists_smallest_odd_prime_divisor {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    (hne8 : Δ.natAbs ≠ 8) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Δ.natAbs ∧
      ∀ q : ℕ, q.Prime → Odd q → q ∣ Δ.natAbs → p ≤ q := by
  set D := Δ.natAbs
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  obtain ⟨a, k, hk_odd, hD_eq, ha_le, _, _⟩ := exists_two_pow_mul_odd_of_isFundamentalDiscr hΔ hΔ1
  have hD_eq' : D = 2 ^ a * k := hD_eq
  have hk_ne1 : k ≠ 1 := by
    rintro rfl; rw [mul_one] at hD_eq'; interval_cases a <;> omega
  let S : Finset ℕ := k.primeFactors
  have hSne : S.Nonempty := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hk_ne1
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqd, hk_odd.pos.ne'⟩⟩
  refine ⟨S.min' hSne, ?_, ?_, ?_, ?_⟩
  · exact Nat.prime_of_mem_primeFactors (Finset.min'_mem S hSne)
  · exact hk_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.min'_mem S hSne))
  · exact dvd_trans (Nat.dvd_of_mem_primeFactors (Finset.min'_mem S hSne))
      (hD_eq' ▸ dvd_mul_left k _)
  · intro q hq hq_odd hq_dvd
    have hq_k : q ∣ k := by
      have hcop : Nat.Coprime q (2 ^ a) :=
        (Nat.coprime_two_right.mpr hq_odd).pow_right a
      exact hcop.dvd_of_dvd_mul_left (hD_eq' ▸ hq_dvd)
    exact Finset.min'_le S q (Nat.mem_primeFactors.mpr ⟨hq, hq_k, hk_odd.pos.ne'⟩)

private lemma divisor_sq_bound_iff_phi_bound {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ)
    {d : ℕ} (hd_pos : 0 < d) (hd_sf : Squarefree d) :
    ((1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ)) ^ 2 ≤
        4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) ↔
      (Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ^ 2 + 16 / (Δ.natAbs.totient : ℝ) ≤ 8 := by
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hphi_pos : (0 : ℝ) < (Δ.natAbs.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hdtot_pos : (0 : ℝ) < (d.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  have hmu_sq : (μ d : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sf]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [four_mul_deg_sub_one_eq hΔ hΔ1]
  have hsq_id :
      ((1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ)) ^ 2 =
        (Δ.natAbs.totient : ℝ) ^ 2 / (4 * (d.totient : ℝ) ^ 2) := by
    calc ((1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ)) * (μ d : ℝ)) ^ 2
        = ((Δ.natAbs.totient : ℝ) ^ 2 / (4 * (d.totient : ℝ) ^ 2)) * (μ d : ℝ) ^ 2 := by ring
      _ = (Δ.natAbs.totient : ℝ) ^ 2 / (4 * (d.totient : ℝ) ^ 2) := by rw [hmu_sq, mul_one]
  rw [hsq_id]
  have hden1 : 0 < 4 * (d.totient : ℝ) ^ 2 := by positivity
  have hden2 : 0 < (d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ) := by positivity
  constructor
  · intro h
    have hmul : (Δ.natAbs.totient : ℝ) ^ 2 ≤
        (2 * (Δ.natAbs.totient : ℝ) - 4) * (4 * (d.totient : ℝ) ^ 2) :=
      (div_le_iff₀ hden1).mp h
    have hcomb :
        ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ^ 2 + 16 / (Δ.natAbs.totient : ℝ)) *
          ((d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ)) ≤
        8 * ((d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ)) := by
      have hleft :
          ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ^ 2 + 16 / (Δ.natAbs.totient : ℝ)) *
            ((d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ)) =
          (Δ.natAbs.totient : ℝ) ^ 2 + 16 * (d.totient : ℝ) ^ 2 := by
        field_simp [hdtot_pos.ne', hphi_pos.ne']
      rw [hleft]
      linarith
    exact le_of_mul_le_mul_right hcomb hden2
  · intro h
    have hcomb :
        ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ^ 2 + 16 / (Δ.natAbs.totient : ℝ)) *
          ((d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ)) ≤
        8 * ((d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ)) :=
      mul_le_mul_of_nonneg_right h hden2.le
    have hleft :
        ((Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ^ 2 + 16 / (Δ.natAbs.totient : ℝ)) *
          ((d.totient : ℝ) ^ 2 * (Δ.natAbs.totient : ℝ)) =
        (Δ.natAbs.totient : ℝ) ^ 2 + 16 * (d.totient : ℝ) ^ 2 := by
      field_simp [hdtot_pos.ne', hphi_pos.ne']
    rw [hleft] at hcomb
    exact (div_le_iff₀ hden1).mpr (by linarith)

/-- **Lemma 4.2 (`\label{lem:Paley_Ramanujan}`, repaired with `D ≠ 8`)**:
for every composite positive fundamental discriminant `1 < Δ` with `D = |Δ| ≠ 8`, letting `p` be
the smallest odd prime divisor of `D`, `P_Δ` is a Ramanujan graph if and only if
`φ(D) / (p - 1)^2 + 16 / φ(D) ≤ 8` and `φ(D) / D` satisfies the odd/even discriminant lower bound.
-/
theorem isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) (hnot_prime : ¬ Δ.natAbs.Prime) (hne8 : Δ.natAbs ≠ 8) {p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hp_dvd : p ∣ Δ.natAbs)
    (hp_min : ∀ q : ℕ, q.Prime → Odd q → q ∣ Δ.natAbs → p ≤ q) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    let D := Δ.natAbs
    (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph ↔
      (D.totient : ℝ) / ((p : ℝ) - 1) ^ 2 + 16 / (D.totient : ℝ) ≤ 8 ∧
      if Odd D then
        (D.totient : ℝ) / (D : ℝ) ≥
          1 / 8 + 1 / (4 * Real.sqrt D) + 17 / (8 * (D : ℝ))
      else
        (D.totient : ℝ) / (D : ℝ) ≥ 1 / 8 + 2 / (D : ℝ) := by
  intro _ D
  have hiff1 := isRamanujanGraph_paleyGraph_iff hΔ hΔ1
  have hiff2 := isRamanujan_paleyGraph_iff_sq_le hΔ hΔ1
  dsimp only at hiff1 hiff2
  rw [hiff1, hiff2]
  dsimp only [D]
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have hΔ_ne8 : Δ ≠ 8 := fun h ↦ hne8 (by simp [h])
  have h4dvd := four_dvd_totient_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  have h2r := two_mul_totient_div_two_of_isFundamentalDiscr_of_ne_one hΔ hΔ1.ne'
  have hD_pos : (0 : ℝ) < (Δ.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi_pos : (0 : ℝ) < (Δ.natAbs.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hp_ne_D : p ≠ Δ.natAbs := fun h ↦ hnot_prime (h ▸ hp)
  have hp_mem : p ∈ Δ.natAbs.divisors.erase Δ.natAbs :=
    Finset.mem_erase.mpr ⟨hp_ne_D, Nat.mem_divisors.mpr ⟨hp_dvd, by omega⟩⟩
  have hp_tot : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hcoprime_equiv :
      (((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))) ^ 2 ≤
          4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1) ∧
        ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))) ^ 2 ≤
          4 * (((Δ.natAbs.totient / 2 : ℕ) : ℝ) - 1)) ↔
      if Odd Δ.natAbs then
        (Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ) ≥
          1 / 8 + 1 / (4 * Real.sqrt Δ.natAbs) + 17 / (8 * (Δ.natAbs : ℝ))
      else
        (Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ) ≥ 1 / 8 + 2 / (Δ.natAbs : ℝ) := by
    rw [four_mul_deg_sub_one_eq hΔ hΔ1]
    have hsq_sqrt : Real.sqrt Δ.natAbs ^ 2 = (Δ.natAbs : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsq_nonneg : 0 ≤ Real.sqrt Δ.natAbs := Real.sqrt_nonneg _
    by_cases hodd : Odd Δ.natAbs
    · rw [ite_eq_left hodd]
      have hD_sf : Squarefree Δ.natAbs := by
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨_, hsf⟩ | ⟨h4, _, _⟩
        · exact Int.squarefree_natAbs.mpr hsf
        · have h4D : 4 ∣ Δ.natAbs := Int.natCast_dvd_natCast.mp (by simpa using h4)
          obtain ⟨t, ht⟩ := h4D; obtain ⟨s, hs⟩ := hodd; omega
      have hmu_sq : (μ Δ.natAbs : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hD_sf]
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hmax_sq :
          (((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))) ^ 2 ≤
              2 * (Δ.natAbs.totient : ℝ) - 4 ∧
            ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + (μ Δ.natAbs : ℝ))) ^ 2 ≤
              2 * (Δ.natAbs.totient : ℝ) - 4) ↔
          ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 ≤
            2 * (Δ.natAbs.totient : ℝ) - 4 := by
        rcases sq_eq_one_iff.mp hmu_sq with h1 | hm1
        · rw [h1]
          have hpos_id : ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + 1)) ^ 2 =
              ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by
            calc ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + 1)) ^ 2
                = (Real.sqrt Δ.natAbs ^ 2 + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by ring
              _ = ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by rw [hsq_sqrt]
          have hneg_id : ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + 1)) ^ 2 =
              ((Δ.natAbs : ℝ) - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by
            calc ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + 1)) ^ 2
                = (Real.sqrt Δ.natAbs ^ 2 - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by ring
              _ = ((Δ.natAbs : ℝ) - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by rw [hsq_sqrt]
          rw [hpos_id, hneg_id]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩
        · rw [hm1]
          have hpos_id : ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + -1)) ^ 2 =
              ((Δ.natAbs : ℝ) - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by
            calc ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + -1)) ^ 2
                = (Real.sqrt Δ.natAbs ^ 2 - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by ring
              _ = ((Δ.natAbs : ℝ) - 2 * Real.sqrt Δ.natAbs + 1) / 4 := by rw [hsq_sqrt]
          have hneg_id : ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + -1)) ^ 2 =
              ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by
            calc ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + -1)) ^ 2
                = (Real.sqrt Δ.natAbs ^ 2 + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by ring
              _ = ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 1) / 4 := by rw [hsq_sqrt]
          rw [hpos_id, hneg_id]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
      rw [hmax_sq]
      have hsq_pos : 0 < Real.sqrt Δ.natAbs := Real.sqrt_pos.mpr hD_pos
      have hden : 0 < 8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs := by positivity
      have hlhs :
          (1 / 8 + 1 / (4 * Real.sqrt Δ.natAbs) + 17 / (8 * (Δ.natAbs : ℝ))) *
            (8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs) =
          ((Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 17) * Real.sqrt Δ.natAbs := by
        field_simp [hD_pos.ne', hsq_pos.ne']; ring_nf; rw [hsq_sqrt]
      have hrhs :
          ((Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ)) *
            (8 * (Δ.natAbs : ℝ) * Real.sqrt Δ.natAbs) =
          (8 * (Δ.natAbs.totient : ℝ)) * Real.sqrt Δ.natAbs := by
        field_simp [hD_pos.ne']
      constructor
      · intro h
        change _ ≤ (Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ)
        refine le_of_mul_le_mul_right ?_ hden
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right (by linarith) hsq_nonneg
      · intro h
        have hge : 1 / 8 + 1 / (4 * Real.sqrt Δ.natAbs) + 17 / (8 * (Δ.natAbs : ℝ)) ≤
            (Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ) := h
        have hmul := mul_le_mul_of_nonneg_right hge hden.le
        rw [hlhs, hrhs] at hmul
        have hlin : (Δ.natAbs : ℝ) + 2 * Real.sqrt Δ.natAbs + 17 ≤ 8 * (Δ.natAbs.totient : ℝ) :=
          le_of_mul_le_mul_right hmul hsq_pos
        linarith
    · rw [ite_eq_right hodd]
      have h4D : 4 ∣ Δ.natAbs := by
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, _, _⟩
        · exfalso; obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hodd; exact hodd ⟨t, by omega⟩
        · exact Int.natCast_dvd_natCast.mp (by simpa using h4)
      have hmu0 : (μ Δ.natAbs : ℝ) = 0 := by
        have hnot_sf : ¬ Squarefree Δ.natAbs := fun hsf ↦ by
          have hu := hsf 2 h4D; rw [Nat.isUnit_iff] at hu; omega
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf, Int.cast_zero]
      rw [hmu0]
      have hid1 : ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + 0)) ^ 2 = (Δ.natAbs : ℝ) / 4 := by
        calc ((1 / 2 : ℝ) * (Real.sqrt Δ.natAbs + 0)) ^ 2 = Real.sqrt Δ.natAbs ^ 2 / 4 := by ring
          _ = (Δ.natAbs : ℝ) / 4 := by rw [hsq_sqrt]
      have hid2 : ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + 0)) ^ 2 = (Δ.natAbs : ℝ) / 4 := by
        calc ((1 / 2 : ℝ) * (-Real.sqrt Δ.natAbs + 0)) ^ 2 = Real.sqrt Δ.natAbs ^ 2 / 4 := by ring
          _ = (Δ.natAbs : ℝ) / 4 := by rw [hsq_sqrt]
      rw [hid1, hid2, and_self]
      have hlhs : (1 / 8 + 2 / (Δ.natAbs : ℝ)) * (8 * (Δ.natAbs : ℝ)) =
          (Δ.natAbs : ℝ) + 16 := by field_simp [hD_pos.ne']; ring
      have hrhs : ((Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ)) * (8 * (Δ.natAbs : ℝ)) =
          8 * (Δ.natAbs.totient : ℝ) := by field_simp [hD_pos.ne']
      constructor
      · intro h
        change _ ≤ (Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ)
        refine le_of_mul_le_mul_right ?_ (show 0 < 8 * (Δ.natAbs : ℝ) by positivity)
        rw [hlhs, hrhs]; linarith
      · intro h
        have hge : 1 / 8 + 2 / (Δ.natAbs : ℝ) ≤ (Δ.natAbs.totient : ℝ) / (Δ.natAbs : ℝ) := h
        have hmul := mul_le_mul_of_nonneg_right hge (show 0 ≤ 8 * (Δ.natAbs : ℝ) by positivity)
        rw [hlhs, hrhs] at hmul; linarith
  constructor
  · rintro ⟨hdiv, hcop⟩
    refine ⟨?_, hcoprime_equiv.mp hcop⟩
    have hp_lt : |((1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / (p.totient : ℝ)) * (μ p : ℝ))| <
        ((Δ.natAbs.totient / 2 : ℕ) : ℝ) := by
      rw [ArithmeticFunction.moebius_apply_prime hp, hp_tot]
      push_cast
      have h2rR : (2 : ℝ) * ((Δ.natAbs.totient / 2 : ℕ) : ℝ) = (Δ.natAbs.totient : ℝ) := by
        exact_mod_cast h2r
      have hp1_ge2 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      have hdiv_le : (Δ.natAbs.totient : ℝ) / ((p : ℝ) - 1) ≤ (Δ.natAbs.totient : ℝ) / 2 :=
        div_le_div_of_nonneg_left hphi_pos.le (by norm_num) hp1_ge2
      have hneg : (1 / 2 : ℝ) * ((Δ.natAbs.totient : ℝ) / ((p : ℝ) - 1)) * (-1) < 0 := by
        have : 0 < (Δ.natAbs.totient : ℝ) / ((p : ℝ) - 1) := by positivity
        linarith
      rw [abs_of_neg hneg]; linarith
    have hsq := (divisor_sq_bound_iff_phi_bound hΔ hΔ1 hp.pos hp.squarefree).mp
      (hdiv p hp_mem hp_lt)
    rwa [hp_tot] at hsq
  · rintro ⟨hp_bound, hcop⟩
    refine ⟨fun d hd hlt ↦ ?_, hcoprime_equiv.mpr hcop⟩
    have hd_dvd : d ∣ Δ.natAbs := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have h2rR : (2 : ℝ) * ((Δ.natAbs.totient / 2 : ℕ) : ℝ) = (Δ.natAbs.totient : ℝ) := by
      exact_mod_cast h2r
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd_ge2
    · simp only [Nat.totient_one, Nat.cast_one, div_one, ArithmeticFunction.moebius_apply_one,
        Int.cast_one, mul_one] at hlt
      rw [abs_of_nonneg (by positivity)] at hlt; linarith
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_ge2) with rfl | hd_ge3
    · simp only [Nat.totient_two, Nat.cast_one, div_one, ArithmeticFunction.moebius_apply_prime
        Nat.prime_two, Int.cast_neg, Int.cast_one] at hlt
      rw [abs_of_neg (by linarith)] at hlt; linarith
    by_cases hd_sf : Squarefree d
    · rw [divisor_sq_bound_iff_phi_bound hΔ hΔ1 hd_pos hd_sf]
      have hex_odd_q : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ d := by
        by_cases hd_odd : Odd d
        · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
          exact ⟨q, hq, hd_odd.of_dvd_nat hqd, hqd⟩
        · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m := by
            obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hd_odd; exact ⟨t, by omega⟩
          obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
          have hq_ne2 : q ≠ 2 := by
            rintro rfl
            have h4d : 4 ∣ d := by obtain ⟨s, hs⟩ := hqm; exact ⟨s, by omega⟩
            have hu := hd_sf 2 h4d; rw [Nat.isUnit_iff] at hu; omega
          exact ⟨q, hq, hq.odd_of_ne_two hq_ne2, dvd_trans hqm ⟨2, by omega⟩⟩
      obtain ⟨q, hq, hq_odd, hqd⟩ := hex_odd_q
      have hp_le_q : p ≤ q := hp_min q hq hq_odd (dvd_trans hqd hd_dvd)
      have hqt_dvd : q.totient ∣ d.totient := Nat.totient_dvd_of_dvd hqd
      have hdt_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      have hp1_le_dt : (p : ℝ) - 1 ≤ (d.totient : ℝ) := by
        have h1 : p - 1 ≤ q - 1 := by omega
        have h2 : q - 1 = q.totient := (Nat.totient_prime hq).symm
        have h3 : q.totient ≤ d.totient := Nat.le_of_dvd hdt_pos hqt_dvd
        have h4 : p - 1 ≤ d.totient := by omega
        have h5' : ((p - 1 : ℕ) : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast h4
        rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h5'
      have hp1_sq_le : ((p : ℝ) - 1) ^ 2 ≤ (d.totient : ℝ) ^ 2 := by nlinarith
      have hdiv_le : (Δ.natAbs.totient : ℝ) / (d.totient : ℝ) ^ 2 ≤
          (Δ.natAbs.totient : ℝ) / ((p : ℝ) - 1) ^ 2 :=
        div_le_div_of_nonneg_left hphi_pos.le (sq_pos_of_pos hp1_pos) hp1_sq_le
      linarith
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd_sf, Int.cast_zero, mul_zero,
        zero_pow (by decide), four_mul_deg_sub_one_eq hΔ hΔ1]
      have : (4 : ℝ) ≤ (Δ.natAbs.totient : ℝ) := by
        have htot_pos : 0 < Δ.natAbs.totient := Nat.totient_pos.mpr (by omega)
        have : 4 ≤ Δ.natAbs.totient := by obtain ⟨t, ht⟩ := h4dvd; omega
        exact_mod_cast this
      linarith

end CompositeLemma

/-! ### 3. Theorem 4.3 (`\label{thm:Paley_Ramanujan}`): Complete 7-Family Classification -/

section ClassificationTheorem

/-- The seven families of positive fundamental discriminants `1 < Δ` (`D = |Δ|`) for which the
generalized Paley graph `P_Δ` is a Ramanujan graph (Theorem 4.3, `\label{thm:Paley_Ramanujan}`). -/
def IsRamanujanPaleyDiscriminant (Δ : ℤ) : Prop :=
  let D := Δ.natAbs
  D = 8 ∨
  (∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ D = 4 * p) ∨
  (∃ p : ℕ, p.Prime ∧ Odd p ∧ D = 8 * p) ∨
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ (p₁ * p₂) % 4 = 3 ∧ p₁ < p₂ ∧ p₂ ≤ 4 * p₁ - 5 ∧
    D = 4 * p₁ * p₂) ∨
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ 2 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * p₁ - 3 ∧ D = 8 * p₁ * p₂) ∨
  (∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ D = p) ∨
  (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ (p₁ * p₂) % 4 = 1 ∧ p₁ < p₂ ∧ p₂ ≤ 8 * p₁ - 9 ∧
    D = p₁ * p₂)

private lemma phi_bound_iff_sq_add_sixteen_le {T c x y : ℝ}
    (hT : T = c * x * y) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    T / x ^ 2 + 16 / T ≤ 8 ↔ c ^ 2 * y ^ 2 + 16 ≤ 8 * c * x * y := by
  have hden : 0 < c * x * y := by positivity
  rw [hT]
  have hid : (c * x * y / x ^ 2 + 16 / (c * x * y)) * (c * x * y) = c ^ 2 * y ^ 2 + 16 := by
    field_simp [hc.ne', hx.ne', hy.ne']
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h hden.le
    rw [hid] at hm
    linarith [show 8 * (c * x * y) = 8 * c * x * y by ring]
  · intro h
    refine le_of_mul_le_mul_right ?_ hden
    rw [hid]
    linarith [show 8 * (c * x * y) = 8 * c * x * y by ring]

private lemma isRamanujanGraph_paleyGraph_of_four_or_eight_mul_prime {Δ : ℤ}
    (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ) {c p : ℕ} (hc : c = 4 ∨ c = 8)
    (hp : p.Prime) (hp_odd : Odd p) (hD : Δ.natAbs = c * p) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph := by
  intro _
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have hnot_prime : ¬ Δ.natAbs.Prime := fun hpr ↦ by
    rcases hpr.eq_one_or_self_of_dvd c (hD ▸ dvd_mul_right c p) with h | h <;>
      { rcases hc with rfl | rfl <;> omega }
  have hne8 : Δ.natAbs ≠ 8 := by rcases hc with rfl | rfl <;> omega
  have hp_min : ∀ q : ℕ, q.Prime → Odd q → q ∣ Δ.natAbs → p ≤ q := by
    intro q hq hq_odd hqd
    have hcop : Nat.Coprime q c := by
      rcases hc with rfl | rfl
      · exact (Nat.coprime_two_right.mpr hq_odd).pow_right 2
      · exact (Nat.coprime_two_right.mpr hq_odd).pow_right 3
    exact ((hp.dvd_iff_eq hq.ne_one).mp (hcop.dvd_of_dvd_mul_left (hD ▸ hqd))).le
  have hiff := isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight hΔ hΔ1 hnot_prime hne8 hp hp_odd
    (by rw [hD]; exact dvd_mul_left p c) hp_min
  dsimp only at hiff; rw [hiff]
  have hnot_odd : ¬ Odd Δ.natAbs := by rw [hD]; intro ⟨t, ht⟩; rcases hc with rfl | rfl <;> omega
  rw [ite_eq_right hnot_odd]
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rcases hc with rfl | rfl
  · have hphi : (Δ.natAbs.totient : ℝ) = 2 * ((p : ℝ) - 1) * 1 := by
      rw [hD, Nat.totient_mul ((Nat.coprime_two_left.mpr hp_odd).pow_left 2),
        show (4 : ℕ).totient = 2 by decide, Nat.totient_prime hp,
        Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]; ring
    refine ⟨(phi_bound_iff_sq_add_sixteen_le hphi (by norm_num) (by linarith) (by norm_num)).mpr
      (by nlinarith), ?_⟩
    have hD_real : (Δ.natAbs : ℝ) = 4 * (p : ℝ) := by exact_mod_cast hD
    rw [hD_real, hphi]
    refine le_of_mul_le_mul_right ?_ (show 0 < 8 * (p : ℝ) by positivity)
    have hlhs : (1 / 8 + 2 / (4 * (p : ℝ))) * (8 * (p : ℝ)) = (p : ℝ) + 4 := by
      field_simp [hp_pos.ne']; ring
    have hrhs : (2 * ((p : ℝ) - 1) * 1 / (4 * (p : ℝ))) * (8 * (p : ℝ)) = 4 * (p : ℝ) - 4 := by
      field_simp [hp_pos.ne']; ring
    rw [hlhs, hrhs]; linarith
  · have hphi : (Δ.natAbs.totient : ℝ) = 4 * ((p : ℝ) - 1) * 1 := by
      rw [hD, Nat.totient_mul ((Nat.coprime_two_left.mpr hp_odd).pow_left 3),
        show (8 : ℕ).totient = 4 by decide, Nat.totient_prime hp,
        Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]; ring
    refine ⟨(phi_bound_iff_sq_add_sixteen_le hphi (by norm_num) (by linarith) (by norm_num)).mpr
      (by nlinarith), ?_⟩
    have hD_real : (Δ.natAbs : ℝ) = 8 * (p : ℝ) := by exact_mod_cast hD
    rw [hD_real, hphi]
    refine le_of_mul_le_mul_right ?_ (show 0 < 8 * (p : ℝ) by positivity)
    have hlhs : (1 / 8 + 2 / (8 * (p : ℝ))) * (8 * (p : ℝ)) = (p : ℝ) + 2 := by
      field_simp [hp_pos.ne']
    have hrhs : (4 * ((p : ℝ) - 1) * 1 / (8 * (p : ℝ))) * (8 * (p : ℝ)) = 4 * (p : ℝ) - 4 := by
      field_simp [hp_pos.ne']
    rw [hlhs, hrhs]; linarith

private lemma isRamanujanPaleyDiscriminant_imp_isRamanujanGraph {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) (hclass : IsRamanujanPaleyDiscriminant Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph := by
  intro _
  let D := Δ.natAbs
  change D = 8 ∨ _ at hclass
  rcases hclass with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hΔ8 : Δ = 8 := by omega
    subst hΔ8
    exact isRamanujanGraph_paleyGraph_eight
  · rcases h2 with ⟨p, hp, hp4, hD⟩
    exact isRamanujanGraph_paleyGraph_of_four_or_eight_mul_prime hΔ hΔ1 (Or.inl rfl) hp
      (hp.odd_of_ne_two (by omega)) hD
  · rcases h3 with ⟨p, hp, hp_odd, hD⟩
    exact isRamanujanGraph_paleyGraph_of_four_or_eight_mul_prime hΔ hΔ1 (Or.inr rfl) hp hp_odd hD
  · rcases h4 with ⟨p₁, p₂, hp₁, hp₂, hmod, hlt12, hle12, hD⟩
    have hD' : D = 4 * p₁ * p₂ := hD
    have hp₁_odd : Odd p₁ := hp₁.odd_of_ne_two (by rintro rfl; omega)
    have hp₂_odd : Odd p₂ := hp₂.odd_of_ne_two (by rintro rfl; omega)
    have hp₁_3 : 3 ≤ p₁ := by obtain ⟨t, rfl⟩ := hp₁_odd; have := hp₁.two_le; omega
    have hp₂_5 : 5 ≤ p₂ := by obtain ⟨t, rfl⟩ := hp₂_odd; omega
    have hD_ge60 : 60 ≤ D := by nlinarith
    have hnot_prime : ¬ D.Prime := fun hpr ↦ by
      rcases hpr.eq_one_or_self_of_dvd 4 (hD' ▸ dvd_mul_of_dvd_left (dvd_mul_right 4 p₁) p₂) with
        h | h <;> omega
    have hne8 : D ≠ 8 := by omega
    have hp₁_min : ∀ q : ℕ, q.Prime → Odd q → q ∣ D → p₁ ≤ q := by
      intro q hq hq_odd hqd
      have hcop : Nat.Coprime q 4 := (Nat.coprime_two_right.mpr hq_odd).pow_right 2
      have hD4 : D = 4 * (p₁ * p₂) := by linarith
      rcases hq.dvd_mul.mp (hcop.dvd_of_dvd_mul_left (hD4 ▸ hqd)) with hq1 | hq2
      · exact ((hp₁.dvd_iff_eq hq.ne_one).mp hq1).le
      · exact le_trans hlt12.le ((hp₂.dvd_iff_eq hq.ne_one).mp hq2).le
    have hiff := isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight hΔ hΔ1 hnot_prime hne8 hp₁
      hp₁_odd (by change p₁ ∣ D; rw [hD']; exact dvd_mul_of_dvd_left (dvd_mul_left p₁ 4) p₂) hp₁_min
    dsimp only at hiff; rw [hiff]
    have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hlt12.ne
    have hcop4 : Nat.Coprime 4 (p₁ * p₂) :=
      (Nat.coprime_two_left.mpr (hp₁_odd.mul hp₂_odd)).pow_left 2
    have hphi : (D.totient : ℝ) = 2 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) := by
      have hD4 : D = 4 * (p₁ * p₂) := by linarith
      rw [hD4, Nat.totient_mul hcop4, Nat.totient_mul hcop12, show (4 : ℕ).totient = 2 by decide,
        Nat.totient_prime hp₁, Nat.totient_prime hp₂, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hp₁.one_lt.le, Nat.cast_sub hp₂.one_lt.le, Nat.cast_one]; ring
    have hnot_odd : ¬ Odd Δ.natAbs := by
      rw [hD]; have h2 : 4 * p₁ * p₂ = 2 * (2 * p₁ * p₂) := by ring
      intro ⟨t, ht⟩; omega
    rw [ite_eq_right hnot_odd]
    have hp₁_ge3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_3
    have hp₂_ge5 : (5 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_5
    have hp₂_leR : (p₂ : ℝ) ≤ 4 * (p₁ : ℝ) - 5 := by
      have hcast : ((p₂ : ℕ) : ℝ) ≤ ((4 * p₁ - 5 : ℕ) : ℝ) := by exact_mod_cast hle12
      rwa [Nat.cast_sub (by omega : 5 ≤ 4 * p₁), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_ofNat] at hcast
    refine ⟨(phi_bound_iff_sq_add_sixteen_le hphi (by norm_num) (by linarith) (by linarith)).mpr
      (by nlinarith), ?_⟩
    have hD_real : (D : ℝ) = 4 * (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast hD'
    rw [hD_real, hphi]
    have hden : 0 < 8 * (p₁ : ℝ) * (p₂ : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hden
    have hlhs : (1 / 8 + 2 / (4 * (p₁ : ℝ) * (p₂ : ℝ))) * (8 * (p₁ : ℝ) * (p₂ : ℝ)) =
        (p₁ : ℝ) * (p₂ : ℝ) + 4 := by field_simp; ring
    have hrhs : (2 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) / (4 * (p₁ : ℝ) * (p₂ : ℝ))) *
        (8 * (p₁ : ℝ) * (p₂ : ℝ)) = 4 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) := by field_simp; ring
    rw [hlhs, hrhs]; nlinarith
  · rcases h5 with ⟨p₁, p₂, hp₁, hp₂, hp₁_gt2, hlt12, hle12, hD⟩
    have hD' : D = 8 * p₁ * p₂ := hD
    have hp₁_odd : Odd p₁ := hp₁.odd_of_ne_two (by omega)
    have hp₂_odd : Odd p₂ := hp₂.odd_of_ne_two (by omega)
    have hp₁_3 : 3 ≤ p₁ := by omega
    have hp₂_5 : 5 ≤ p₂ := by obtain ⟨t, rfl⟩ := hp₂_odd; omega
    have hD_ge120 : 120 ≤ D := by nlinarith
    have hnot_prime : ¬ D.Prime := fun hpr ↦ by
      rcases hpr.eq_one_or_self_of_dvd 8 (hD' ▸ dvd_mul_of_dvd_left (dvd_mul_right 8 p₁) p₂) with
        h | h <;> omega
    have hne8 : D ≠ 8 := by omega
    have hp₁_min : ∀ q : ℕ, q.Prime → Odd q → q ∣ D → p₁ ≤ q := by
      intro q hq hq_odd hqd
      have hcop : Nat.Coprime q 8 := (Nat.coprime_two_right.mpr hq_odd).pow_right 3
      have hD8 : D = 8 * (p₁ * p₂) := by linarith
      rcases hq.dvd_mul.mp (hcop.dvd_of_dvd_mul_left (hD8 ▸ hqd)) with hq1 | hq2
      · exact ((hp₁.dvd_iff_eq hq.ne_one).mp hq1).le
      · exact le_trans hlt12.le ((hp₂.dvd_iff_eq hq.ne_one).mp hq2).le
    have hiff := isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight hΔ hΔ1 hnot_prime hne8 hp₁
      hp₁_odd (by change p₁ ∣ D; rw [hD']; exact dvd_mul_of_dvd_left (dvd_mul_left p₁ 8) p₂) hp₁_min
    dsimp only at hiff; rw [hiff]
    have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hlt12.ne
    have hcop8 : Nat.Coprime 8 (p₁ * p₂) :=
      (Nat.coprime_two_left.mpr (hp₁_odd.mul hp₂_odd)).pow_left 3
    have hphi : (D.totient : ℝ) = 4 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) := by
      have hD8 : D = 8 * (p₁ * p₂) := by linarith
      rw [hD8, Nat.totient_mul hcop8, Nat.totient_mul hcop12, show (8 : ℕ).totient = 4 by decide,
        Nat.totient_prime hp₁, Nat.totient_prime hp₂, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hp₁.one_lt.le, Nat.cast_sub hp₂.one_lt.le, Nat.cast_one]; ring
    have hnot_odd : ¬ Odd Δ.natAbs := by
      rw [hD]; have h2 : 8 * p₁ * p₂ = 2 * (4 * p₁ * p₂) := by ring
      intro ⟨t, ht⟩; omega
    rw [ite_eq_right hnot_odd]
    have hp₁_ge3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_3
    have hp₂_ge5 : (5 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_5
    have hp₂_leR : (p₂ : ℝ) ≤ 2 * (p₁ : ℝ) - 3 := by
      have hcast : ((p₂ : ℕ) : ℝ) ≤ ((2 * p₁ - 3 : ℕ) : ℝ) := by exact_mod_cast hle12
      rwa [Nat.cast_sub (by omega : 3 ≤ 2 * p₁), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_ofNat] at hcast
    refine ⟨(phi_bound_iff_sq_add_sixteen_le hphi (by norm_num) (by linarith) (by linarith)).mpr
      (by nlinarith), ?_⟩
    have hD_real : (D : ℝ) = 8 * (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast hD'
    rw [hD_real, hphi]
    have hden : 0 < 8 * (p₁ : ℝ) * (p₂ : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hden
    have hlhs : (1 / 8 + 2 / (8 * (p₁ : ℝ) * (p₂ : ℝ))) * (8 * (p₁ : ℝ) * (p₂ : ℝ)) =
        (p₁ : ℝ) * (p₂ : ℝ) + 2 := by field_simp
    have hrhs : (4 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) / (8 * (p₁ : ℝ) * (p₂ : ℝ))) *
        (8 * (p₁ : ℝ) * (p₂ : ℝ)) = 4 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) := by field_simp
    rw [hlhs, hrhs]; nlinarith
  · rcases h6 with ⟨p, hp, _, hD⟩
    exact ⟨_, isRamanujan_paleyGraph_of_prime hΔ hΔ1 (hD ▸ hp)⟩
  · rcases h7 with ⟨p₁, p₂, hp₁, hp₂, hmod, hlt12, hle12, hD⟩
    have hD' : D = p₁ * p₂ := hD
    have hp₁_odd : Odd p₁ := hp₁.odd_of_ne_two (by rintro rfl; omega)
    have hp₂_odd : Odd p₂ := hp₂.odd_of_ne_two (by rintro rfl; omega)
    have hp₁_3 : 3 ≤ p₁ := by obtain ⟨t, rfl⟩ := hp₁_odd; have := hp₁.two_le; omega
    have hp₂_7 : 7 ≤ p₂ := by
      have hp₂_5 : 5 ≤ p₂ := by obtain ⟨t, rfl⟩ := hp₂_odd; omega
      by_contra! hlt7
      have hp₂_eq5 : p₂ = 5 := by obtain ⟨t, rfl⟩ := hp₂_odd; omega
      have hp₁_eq3 : p₁ = 3 := by obtain ⟨t, rfl⟩ := hp₁_odd; omega
      rw [hp₁_eq3, hp₂_eq5] at hmod; norm_num at hmod
    have hnot_prime : ¬ D.Prime := fun hpr ↦ by
      rcases hpr.eq_one_or_self_of_dvd p₁ (hD' ▸ dvd_mul_right p₁ p₂) with h | h <;> nlinarith
    have hne8 : D ≠ 8 := by nlinarith
    have hp₁_min : ∀ q : ℕ, q.Prime → Odd q → q ∣ D → p₁ ≤ q := by
      intro q hq _ hqd
      rcases hq.dvd_mul.mp (hD' ▸ hqd) with hq1 | hq2
      · exact ((hp₁.dvd_iff_eq hq.ne_one).mp hq1).le
      · exact le_trans hlt12.le ((hp₂.dvd_iff_eq hq.ne_one).mp hq2).le
    have hiff := isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight hΔ hΔ1 hnot_prime hne8 hp₁
      hp₁_odd (by change p₁ ∣ D; rw [hD']; exact dvd_mul_right p₁ p₂) hp₁_min
    dsimp only at hiff; rw [hiff]
    have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hlt12.ne
    have hphi : (D.totient : ℝ) = 1 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) := by
      rw [hD', Nat.totient_mul hcop12, Nat.totient_prime hp₁, Nat.totient_prime hp₂, Nat.cast_mul,
        Nat.cast_sub hp₁.one_lt.le, Nat.cast_sub hp₂.one_lt.le, Nat.cast_one]
      ring
    have hodd_D : Odd D := hD' ▸ hp₁_odd.mul hp₂_odd
    rw [ite_eq_left hodd_D]
    have hp₁_ge3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_3
    have hp₂_ge7 : (7 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_7
    have hp₂_leR : (p₂ : ℝ) ≤ 8 * (p₁ : ℝ) - 9 := by
      have hcast : ((p₂ : ℕ) : ℝ) ≤ ((8 * p₁ - 9 : ℕ) : ℝ) := by exact_mod_cast hle12
      rwa [Nat.cast_sub (by omega : 9 ≤ 8 * p₁), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_ofNat] at hcast
    refine ⟨(phi_bound_iff_sq_add_sixteen_le hphi (by norm_num) (by linarith) (by linarith)).mpr
      ?_, ?_⟩
    · by_cases hp₂_17 : 17 ≤ p₂
      · have hp₂_ge17 : (17 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_17
        nlinarith
      · have hp₁_lt17 : p₁ < 17 := by omega
        interval_cases p₁ <;> interval_cases p₂ <;> norm_num
    · have hD_real : (D : ℝ) = (p₁ : ℝ) * (p₂ : ℝ) := by exact_mod_cast hD'
      have hD_ge21 : (21 : ℝ) ≤ (D : ℝ) := by nlinarith
      have hsq_gt4 : (4 : ℝ) < Real.sqrt (D : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hsq_pos : 0 < Real.sqrt (D : ℝ) := by linarith
      have hden : 0 < 8 * (D : ℝ) * Real.sqrt (D : ℝ) := by positivity
      refine le_of_mul_le_mul_right ?_ hden
      have hlhs :
          (1 / 8 + 1 / (4 * Real.sqrt (D : ℝ)) + 17 / (8 * (D : ℝ))) *
            (8 * (D : ℝ) * Real.sqrt (D : ℝ)) =
          ((D : ℝ) + 2 * Real.sqrt (D : ℝ) + 17) * Real.sqrt (D : ℝ) := by
        field_simp; ring_nf; rw [Real.sq_sqrt (by linarith)]
      have hrhs :
          (1 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) / (D : ℝ)) *
            (8 * (D : ℝ) * Real.sqrt (D : ℝ)) =
          (8 * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) * Real.sqrt (D : ℝ) := by
        field_simp
      rw [hphi, hlhs, hrhs]
      refine mul_le_mul_of_nonneg_right ?_ hsq_pos.le
      have h2sq_lt : 2 * Real.sqrt (D : ℝ) < (D : ℝ) := by
        refine (sq_lt_sq₀ (by positivity) (by linarith)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith

private lemma upper_bound_p2_of_phi_bound {D p₁ p₂ c : ℕ} (hc_pos : 0 < c) (hp₁_3 : 3 ≤ p₁)
    (hp₂_5 : 5 ≤ p₂)
    (htot_eq : D.totient = c * (p₁ - 1) * (p₂ - 1))
    (hp_bound : (D.totient : ℝ) / ((p₁ : ℝ) - 1) ^ 2 + 16 / (D.totient : ℝ) ≤ 8) :
    c * (p₂ - 1) < 8 * (p₁ - 1) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have hp₁R : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_3
  have hp₂R : (5 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp₂_5
  have htot_R : (D.totient : ℝ) = (c : ℝ) * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) := by
    rw [htot_eq]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ p₁), Nat.cast_sub (by omega : 1 ≤ p₂), Nat.cast_one]
  have hsq := (phi_bound_iff_sq_add_sixteen_le htot_R hcR (by linarith) (by linarith)).mp hp_bound
  have hlt_R : (c : ℝ) * ((p₂ : ℝ) - 1) < 8 * ((p₁ : ℝ) - 1) := by nlinarith
  have hcast : ((c * (p₂ - 1) : ℕ) : ℝ) < ((8 * (p₁ - 1) : ℕ) : ℝ) := by
    push_cast; rw [Nat.cast_sub (by omega : 1 ≤ p₁), Nat.cast_sub (by omega : 1 ≤ p₂),
      Nat.cast_one]; exact hlt_R
  exact Nat.cast_lt.mp hcast

/-- **Theorem 4.3 (`\label{thm:Paley_Ramanujan}`)**:
for every positive fundamental discriminant `1 < Δ`, `paleyGraph Δ hΔ hΔ1` is a Ramanujan graph
if and only if `Δ` satisfies `IsRamanujanPaleyDiscriminant Δ` (one of the seven families). -/
theorem isRamanujanGraph_paleyGraph_iff_classification {Δ : ℤ} (hΔ : Δ.IsFundamentalDiscr)
    (hΔ1 : 1 < Δ) :
    have : NeZero Δ.natAbs := hΔ.neZero_natAbs
    (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph ↔ IsRamanujanPaleyDiscriminant Δ := by
  intro _
  refine ⟨fun hram ↦ ?_, isRamanujanPaleyDiscriminant_imp_isRamanujanGraph hΔ hΔ1⟩
  let D := Δ.natAbs
  change D = 8 ∨ _
  have h5 := five_le_of_isFundamentalDiscr_of_one_lt hΔ hΔ1
  by_cases hD8 : D = 8
  · exact Or.inl hD8
  by_cases hprime : D.Prime
  · right; right; right; right; right; left
    refine ⟨D, hprime, ?_, rfl⟩
    have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, _, _⟩
    · omega
    · have h4D : 4 ∣ D := Int.natCast_dvd_natCast.mp (by simpa [D] using h4)
      rcases hprime.eq_one_or_self_of_dvd 4 h4D with h | h <;> omega
  obtain ⟨p₁, hp₁, hp₁_odd, hp₁_dvd, hp₁_min⟩ :=
    exists_smallest_odd_prime_divisor hΔ hΔ1 hD8
  have hL42 := (isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight hΔ hΔ1 hprime hD8 hp₁
    hp₁_odd hp₁_dvd hp₁_min).mp hram
  have hp_bound : (D.totient : ℝ) / ((p₁ : ℝ) - 1) ^ 2 + 16 / (D.totient : ℝ) ≤ 8 := hL42.1
  have hp₁_3 : 3 ≤ p₁ := by obtain ⟨t, rfl⟩ := hp₁_odd; have := hp₁.two_le; omega
  obtain ⟨a, k, hk_odd, hD_eq, ha_le, ha_ne1, hk_sf⟩ :=
    exists_two_pow_mul_odd_of_isFundamentalDiscr hΔ hΔ1
  have hD_eq' : D = 2 ^ a * k := hD_eq
  have hp₁_k : p₁ ∣ k :=
    ((Nat.coprime_two_right.mpr hp₁_odd).pow_right a).dvd_of_dvd_mul_left (hD_eq' ▸ hp₁_dvd)
  obtain ⟨m, hm_eq⟩ := hp₁_k
  have hm_odd : Odd m := hk_odd.of_dvd_nat ⟨p₁, by rw [hm_eq, mul_comm]⟩
  have hcop_2k : Nat.Coprime (2 ^ a) k := (Nat.coprime_two_left.mpr hk_odd).pow_left a
  have hcop_p1m : Nat.Coprime p₁ m := by
    have hsf_pm : Squarefree (p₁ * m) := by rwa [← hm_eq]
    by_contra hnot
    obtain ⟨q, hq, hqp1, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqp : p₁ = q := (hp₁.dvd_iff_eq hq.ne_one).mp hqp1
    subst q
    have hq2 : p₁ ^ 2 ∣ p₁ * m := by obtain ⟨t, rfl⟩ := hqm; exact ⟨t, by ring⟩
    have hu := hsf_pm p₁ (by simpa [sq] using hq2)
    rw [Nat.isUnit_iff] at hu; omega
  have hD_tot : D.totient = (2 ^ a).totient * (p₁ - 1) * m.totient := by
    rw [hD_eq', Nat.totient_mul hcop_2k, hm_eq, Nat.totient_mul hcop_p1m, Nat.totient_prime hp₁]
    ring
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hm_eq
    rw [hm_eq] at hD_eq'
    interval_cases a
    · simp only [pow_zero, one_mul] at hD_eq'
      exact absurd (hD_eq' ▸ hp₁) hprime
    · omega
    · right; left
      refine ⟨p₁, hp₁, ?_, hD_eq'⟩
      have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
      rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨_, hsf, hmod4⟩
      · omega
      · have hmod4' : (Δ / 4) % 4 = 2 ∨ (Δ / 4) % 4 = 3 := hmod4
        have hdiv4 : Δ / 4 = (p₁ : ℤ) := by omega
        rw [hdiv4] at hmod4'; obtain ⟨t, rfl⟩ := hp₁_odd; omega
    · right; right; left
      exact ⟨p₁, hp₁, hp₁_odd, hD_eq'⟩
  obtain ⟨p₂, hp₂, hp₂_m⟩ := Nat.exists_prime_and_dvd hm1
  have hp₂_odd : Odd p₂ := hm_odd.of_dvd_nat hp₂_m
  have hp₁_ne_p₂ : p₁ ≠ p₂ := by
    rintro rfl
    have hsf_pm : Squarefree (p₁ * m) := by rwa [← hm_eq]
    obtain ⟨t, rfl⟩ := hp₂_m
    have hu := hsf_pm p₁ ⟨t, by ring⟩; rw [Nat.isUnit_iff] at hu; omega
  have hp₁_lt_p₂ : p₁ < p₂ := by
    have hk_D : k ∣ D := by rw [hD_eq']; exact dvd_mul_left k _
    have hm_k : m ∣ k := by rw [hm_eq]; exact dvd_mul_left m p₁
    exact lt_of_le_of_ne (hp₁_min p₂ hp₂ hp₂_odd (dvd_trans hp₂_m (dvd_trans hm_k hk_D))) hp₁_ne_p₂
  obtain ⟨r, hr_eq⟩ := hp₂_m
  have hr_odd : Odd r := hm_odd.of_dvd_nat ⟨p₂, by rw [hr_eq, mul_comm]⟩
  have hcop_p2r : Nat.Coprime p₂ r := by
    have hsf_m : Squarefree m := hk_sf.squarefree_of_dvd (by rw [hm_eq]; exact dvd_mul_left m p₁)
    have hsf_p2r : Squarefree (p₂ * r) := by rwa [← hr_eq]
    by_contra hnot
    obtain ⟨q, hq, hqp2, hqr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqp : p₂ = q := (hp₂.dvd_iff_eq hq.ne_one).mp hqp2
    subst q
    obtain ⟨t, rfl⟩ := hqr
    have hu := hsf_p2r p₂ ⟨t, by ring⟩; rw [Nat.isUnit_iff] at hu; omega
  have hm_tot : m.totient = (p₂ - 1) * r.totient := by
    rw [hr_eq, Nat.totient_mul hcop_p2r, Nat.totient_prime hp₂]
  have hr_pos : 1 ≤ r.totient := Nat.totient_pos.mpr hr_odd.pos
  have hp₂_5 : 5 ≤ p₂ := by obtain ⟨t, rfl⟩ := hp₂_odd; omega
  by_cases hr1 : r = 1
  · subst hr1; rw [mul_one] at hr_eq
    rw [hr_eq] at hm_eq hm_tot hD_tot
    have ⟨t₂, ht₂⟩ := hp₂_odd
    interval_cases a
    · simp only [pow_zero, one_mul] at hD_eq'
      right; right; right; right; right; right
      have hD_prod : D = p₁ * p₂ := by rw [hD_eq', hm_eq]
      have hmod1 : (p₁ * p₂) % 4 = 1 := by
        have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨h4, _, _⟩
        · omega
        · have h4D : 4 ∣ D := Int.natCast_dvd_natCast.mp (by simpa [D] using h4)
          obtain ⟨t, ht⟩ := hp₁_odd.mul hp₂_odd; omega
      have htot_eq : D.totient = 1 * (p₁ - 1) * (p₂ - 1) := by
        rw [hD_tot, hm_tot, show (2 ^ 0 : ℕ).totient = 1 by decide, Nat.totient_one]; ring
      have hlt_b := upper_bound_p2_of_phi_bound (by decide) hp₁_3 hp₂_5 htot_eq hp_bound
      exact ⟨p₁, p₂, hp₁, hp₂, hmod1, hp₁_lt_p₂, by omega, hD_prod⟩
    · omega
    · right; right; right; left
      have hD_prod : D = 4 * p₁ * p₂ := by rw [hD_eq', hm_eq]; ring
      have hmod3 : (p₁ * p₂) % 4 = 3 := by
        have hDΔ : (D : ℤ) = Δ := Int.natAbs_of_nonneg (by omega)
        rcases Int.isFundamentalDiscr_iff_squarefree.mp hΔ with ⟨hmod, _⟩ | ⟨_, _, hmod4⟩
        · omega
        · have hmod4' : (Δ / 4) % 4 = 2 ∨ (Δ / 4) % 4 = 3 := hmod4
          have hdiv4 : Δ / 4 = ((p₁ * p₂ : ℕ) : ℤ) := by push_cast; omega
          rw [hdiv4] at hmod4'; obtain ⟨t, ht⟩ := hp₁_odd.mul hp₂_odd; omega
      have htot_eq : D.totient = 2 * (p₁ - 1) * (p₂ - 1) := by
        rw [hD_tot, hm_tot, show (2 ^ 2 : ℕ).totient = 2 by decide, Nat.totient_one]; ring
      have hlt_b := upper_bound_p2_of_phi_bound (by decide) hp₁_3 hp₂_5 htot_eq hp_bound
      exact ⟨p₁, p₂, hp₁, hp₂, hmod3, hp₁_lt_p₂, by omega, hD_prod⟩
    · right; right; right; right; left
      have hD_prod : D = 8 * p₁ * p₂ := by rw [hD_eq', hm_eq]; ring
      have htot_eq : D.totient = 4 * (p₁ - 1) * (p₂ - 1) := by
        rw [hD_tot, hm_tot, show (2 ^ 3 : ℕ).totient = 4 by decide, Nat.totient_one]; ring
      have hlt_b := upper_bound_p2_of_phi_bound (by decide) hp₁_3 hp₂_5 htot_eq hp_bound
      exact ⟨p₁, p₂, hp₁, hp₂, by omega, hp₁_lt_p₂, by omega, hD_prod⟩
  · exfalso
    obtain ⟨p₃, hp₃, hp₃_r⟩ := Nat.exists_prime_and_dvd hr1
    have hp₃_odd : Odd p₃ := hr_odd.of_dvd_nat hp₃_r
    have hp₂_ne_p₃ : p₂ ≠ p₃ := by
      rintro rfl
      have hsf_m : Squarefree m := hk_sf.squarefree_of_dvd (by rw [hm_eq]; exact dvd_mul_left m p₁)
      have hsf_p2r : Squarefree (p₂ * r) := by rwa [← hr_eq]
      obtain ⟨t, rfl⟩ := hp₃_r
      have hu := hsf_p2r p₂ ⟨t, by ring⟩; rw [Nat.isUnit_iff] at hu; omega
    have hp₁_ne_p₃ : p₁ ≠ p₃ := by
      rintro rfl
      have hsf_pm : Squarefree (p₁ * m) := by rwa [← hm_eq]
      obtain ⟨t, rfl⟩ := hp₃_r
      have hu := hsf_pm p₁ ⟨p₂ * t, by rw [hr_eq]; ring⟩; rw [Nat.isUnit_iff] at hu; omega
    have hp₃_D : p₃ ∣ D := by
      have hr_m : r ∣ m := by rw [hr_eq]; exact dvd_mul_left r p₂
      have hm_k : m ∣ k := by rw [hm_eq]; exact dvd_mul_left m p₁
      have hk_D : k ∣ D := by rw [hD_eq']; exact dvd_mul_left k _
      exact dvd_trans hp₃_r (dvd_trans hr_m (dvd_trans hm_k hk_D))
    have hp₁_lt_p₃ : p₁ < p₃ :=
      lt_of_le_of_ne (hp₁_min p₃ hp₃ hp₃_odd hp₃_D) hp₁_ne_p₃
    have hr_tot_ge : p₃ - 1 ≤ r.totient := by
      rw [← Nat.totient_prime hp₃]
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hr_odd.pos) (Nat.totient_dvd_of_dvd hp₃_r)
    have h2a_ge1 : 1 ≤ (2 ^ a).totient := Nat.totient_pos.mpr (by positivity)
    have hp₂_ge : p₁ + 2 ≤ p₂ := by
      obtain ⟨t₁, rfl⟩ := hp₁_odd; obtain ⟨t₂, rfl⟩ := hp₂_odd; omega
    have hp₃_ge : p₁ + 2 ≤ p₃ := by
      obtain ⟨t₁, rfl⟩ := hp₁_odd; obtain ⟨t₃, rfl⟩ := hp₃_odd; omega
    have hprod_ge : 8 * (p₁ - 1) ≤ (p₂ - 1) * (p₃ - 1) := by
      have h2 : p₂ - 1 = 2 * (p₂ / 2) := by obtain ⟨t₂, rfl⟩ := hp₂_odd; omega
      have h3 : p₃ - 1 = 2 * (p₃ / 2) := by obtain ⟨t₃, rfl⟩ := hp₃_odd; omega
      set x := p₁ - 1; set y := p₂ - 1; set z := p₃ - 1
      have hx2 : 2 ≤ x := by omega
      have hy : x + 2 ≤ y := by omega
      have hz : x + 2 ≤ z := by omega
      have hyz : y ≠ z := by omega
      rcases lt_or_gt_of_ne hyz with h23 | h32
      · have : y + 2 ≤ z := by omega
        nlinarith
      · have : z + 2 ≤ y := by omega
        nlinarith
    have hbig : 8 * (p₁ - 1) ^ 2 ≤ D.totient := by
      rw [hD_tot, hm_tot]
      have h1 := Nat.mul_le_mul h2a_ge1 (Nat.mul_le_mul_left (p₁ - 1)
        (le_trans hprod_ge (Nat.mul_le_mul_left _ hr_tot_ge)))
      linarith [show 8 * (p₁ - 1) ^ 2 = 1 * ((p₁ - 1) * (8 * (p₁ - 1))) by ring,
        show (2 ^ a).totient * (p₁ - 1) * ((p₂ - 1) * r.totient) =
          (2 ^ a).totient * ((p₁ - 1) * ((p₂ - 1) * r.totient)) by ring]
    have hphi_ltN : D.totient < 8 * (p₁ - 1) ^ 2 := by
      have htot_pos : (0 : ℝ) < (D.totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have h16_pos : 0 < 16 / (D.totient : ℝ) := div_pos (by norm_num) htot_pos
      have hdiv_lt : (D.totient : ℝ) / ((p₁ : ℝ) - 1) ^ 2 < 8 := by linarith
      have hp₁_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_3
        linarith
      have hltR : (D.totient : ℝ) < 8 * ((p₁ : ℝ) - 1) ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hp₁_sub_pos)).mp hdiv_lt
      have hcast : ((D.totient : ℕ) : ℝ) < ((8 * (p₁ - 1) ^ 2 : ℕ) : ℝ) := by
        push_cast; rw [Nat.cast_sub (by omega : 1 ≤ p₁), Nat.cast_one]; exact hltR
      exact Nat.cast_lt.mp hcast
    omega

end ClassificationTheorem

/-! ### 4. Remark 4.4 Infinite Families and Concrete Witnesses for All 7 Cases -/

section InfiniteFamiliesAndWitnesses

/-- Any prime `p ≡ 1 (mod 4)` is a positive fundamental discriminant. -/
lemma isFundamentalDiscr_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 1) : (p : ℤ).IsFundamentalDiscr :=
  Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inl ⟨by omega, Int.squarefree_natAbs.mp (by simpa using hp.squarefree)⟩)

private lemma isFundamentalDiscr_of_four_mul_sf {m : ℕ} (hsf : Squarefree m)
    (hmod : m % 4 = 2 ∨ m % 4 = 3) : (4 * (m : ℤ)).IsFundamentalDiscr :=
  Int.isFundamentalDiscr_iff_squarefree.mpr <|
    Or.inr ⟨by omega, by
      have : (4 * (m : ℤ)) / 4 = (m : ℤ) := by omega
      rw [this]; exact Int.squarefree_natAbs.mp (by simpa using hsf), by omega⟩

/-- Any integer `4p` with `p ≡ 3 (mod 4)` prime is a positive fundamental discriminant. -/
lemma isFundamentalDiscr_of_four_mul_prime_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) : (4 * (p : ℤ)).IsFundamentalDiscr :=
  isFundamentalDiscr_of_four_mul_sf hp.squarefree (Or.inr hmod)

/-- Any integer `8p` with `p` an odd prime is a positive fundamental discriminant. -/
lemma isFundamentalDiscr_of_eight_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (8 * (p : ℤ)).IsFundamentalDiscr := by
  have h := isFundamentalDiscr_of_four_mul_sf
    ((Nat.squarefree_mul (Nat.coprime_two_left.mpr hp_odd)).mpr
      ⟨Nat.prime_two.squarefree, hp.squarefree⟩) (by obtain ⟨t, ht⟩ := hp_odd; omega)
  have h8 : (4 * ((2 * p : ℕ) : ℤ)) = 8 * (p : ℤ) := by push_cast; ring
  rwa [h8] at h

/-- **Remark 4.4 (Family 6)**: infinitely many primes `p ≡ 1 (mod 4)` yield Ramanujan `P_p`. -/
theorem infinite_ramanujan_paleyGraph_prime_mod_four_eq_one :
    {p : ℕ | ∃ (hp : p.Prime) (hmod : p % 4 = 1),
      have : NeZero (p : ℤ).natAbs := ⟨by simp [hp.ne_zero]⟩
      (paleyGraph (p : ℤ) (isFundamentalDiscr_of_prime_mod_four_eq_one hp hmod)
        (by exact_mod_cast hp.one_lt)).IsRamanujanGraph}.Infinite := by
  refine (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 1) (by decide) (by decide)).mono ?_
  rintro p ⟨hp, hmod⟩
  have hmod4 : p % 4 = 1 := by simpa [Nat.ModEq] using hmod
  exact ⟨hp, hmod4, (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hmod4, by simp⟩))))))⟩

/-- **Remark 4.4 (Family 2)**: infinitely many primes `p ≡ 3 (mod 4)` yield Ramanujan `P_{4p}`. -/
theorem infinite_ramanujan_paleyGraph_four_mul_prime :
    {p : ℕ | ∃ (hp : p.Prime) (hmod : p % 4 = 3),
      have : NeZero (4 * (p : ℤ)).natAbs := ⟨by have := hp.ne_zero; omega⟩
      (paleyGraph (4 * (p : ℤ)) (isFundamentalDiscr_of_four_mul_prime_mod_four_eq_three hp hmod)
        (by have := hp.two_le; omega)).IsRamanujanGraph}.Infinite := by
  refine (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)).mono ?_
  rintro p ⟨hp, hmod⟩
  have hmod4 : p % 4 = 3 := by simpa [Nat.ModEq] using hmod
  refine ⟨hp, hmod4, (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr ?_⟩
  refine Or.inr (Or.inl ⟨p, hp, hmod4, ?_⟩)
  exact_mod_cast Int.natAbs_of_nonneg (show 0 ≤ 4 * (p : ℤ) by positivity)

/-- **Remark 4.4 (Family 3)**: infinitely many odd primes `p` yield Ramanujan `P_{8p}`. -/
theorem infinite_ramanujan_paleyGraph_eight_mul_prime :
    {p : ℕ | ∃ (hp : p.Prime) (hp_odd : Odd p),
      have : NeZero (8 * (p : ℤ)).natAbs := ⟨by have := hp.ne_zero; omega⟩
      (paleyGraph (8 * (p : ℤ)) (isFundamentalDiscr_of_eight_mul_odd_prime hp hp_odd)
        (by have := hp.two_le; omega)).IsRamanujanGraph}.Infinite := by
  refine (Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)).mono ?_
  rintro p ⟨hp, hmod⟩
  have hmod4 : p % 4 = 3 := by simpa [Nat.ModEq] using hmod
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨hp, hp_odd, (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr ?_⟩
  refine Or.inr (Or.inr (Or.inl ⟨p, hp, hp_odd, ?_⟩))
  exact_mod_cast Int.natAbs_of_nonneg (show 0 ≤ 8 * (p : ℤ) by positivity)

/-- **Remark 4.4**: infinitely many discriminants `1 < Δ` yield Ramanujan `P_Δ`. -/
theorem infinite_isRamanujanGraph_paleyGraph :
    {Δ : ℤ | ∃ (hΔ : Δ.IsFundamentalDiscr) (hΔ1 : 1 < Δ),
      have : NeZero Δ.natAbs := hΔ.neZero_natAbs
      (paleyGraph Δ hΔ hΔ1).IsRamanujanGraph}.Infinite := by
  refine (infinite_ramanujan_paleyGraph_prime_mod_four_eq_one.image
    (fun _ _ _ _ h ↦ Nat.cast_injective h)).mono ?_
  rintro _ ⟨p, ⟨hp, hmod, hram⟩, rfl⟩
  exact ⟨isFundamentalDiscr_of_prime_mod_four_eq_one hp hmod, Int.ofNat_lt.mpr hp.one_lt, hram⟩

private lemma squarefree_of_le {n : ℕ} (hn0 : 0 < n)
    (h : ∀ p ∈ Finset.Icc 2 n, ¬ p * p ∣ n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨k, hk⟩
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp [hk] at hn0)
  exact h p (Finset.mem_Icc.mpr ⟨hp.two_le, by nlinarith [hp.two_le]⟩) ⟨k, hk⟩

/-- Concrete witness for Case (6) (`D = p = 5`): `P_5` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_five :
    (paleyGraph 5 (isFundamentalDiscr_of_prime_mod_four_eq_one (by decide) (by decide))
      (by norm_num)).IsRamanujanGraph :=
  (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨5, by decide, by decide, by decide⟩))))))

/-- Concrete witness for Case (2) (`D = 12 = 4 * 3`): `P_{12}` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_twelve :
    (paleyGraph 12 isFundamentalDiscr_twelve (by norm_num)).IsRamanujanGraph :=
  (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inl ⟨3, by decide, by decide, by decide⟩))

/-- Concrete witness for Case (7) (`D = 21 = 3 * 7`): `P_{21}` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_twentyOne :
    (paleyGraph 21 isFundamentalDiscr_twentyOne (by norm_num)).IsRamanujanGraph :=
  (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨3, 7, by decide, by decide, by decide, by decide, by decide, by decide⟩))))))

/-- Concrete witness for Case (3) (`D = 24 = 8 * 3`): `P_{24}` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_twentyFour :
    (paleyGraph 24 (isFundamentalDiscr_of_eight_mul_odd_prime (p := 3) (by decide) (by decide))
      (by norm_num)).IsRamanujanGraph :=
  (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inr (Or.inl ⟨3, by decide, by decide, by decide⟩)))

/-- Concrete witness for Case (4) (`D = 60 = 4 * 3 * 5`): `P_{60}` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_sixty :
    let h60 : (60 : ℤ).IsFundamentalDiscr := by
      exact isFundamentalDiscr_of_four_mul_sf (m := 15) (squarefree_of_le (by decide) (by decide))
        (by decide)
    (paleyGraph 60 h60 (by norm_num)).IsRamanujanGraph :=
  (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨3, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩))))

/-- Concrete witness for Case (5) (`D = 280 = 8 * 5 * 7`): `P_{280}` is a Ramanujan graph. -/
theorem isRamanujanGraph_paleyGraph_twoHundredEighty :
    let h280 : (280 : ℤ).IsFundamentalDiscr := by
      exact isFundamentalDiscr_of_four_mul_sf (m := 70) (squarefree_of_le (by decide) (by decide))
        (by decide)
    (paleyGraph 280 h280 (by norm_num)).IsRamanujanGraph :=
  (isRamanujanGraph_paleyGraph_iff_classification _ _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨5, 7, by decide, by decide, by decide, by decide, by decide, by decide⟩)))))

/-- Non-Ramanujan witness (`D = 120 = 8 * 3 * 5`): `P_{120}` fails Theorem 4.3 (Case 5 requires
`p₂ ≤ 2 p₁ - 3`, whereas `5 > 2 * 3 - 3 = 3`) and is not a Ramanujan graph. -/
theorem not_isRamanujanGraph_paleyGraph_oneHundredTwenty :
    let h120 : (120 : ℤ).IsFundamentalDiscr := by
      exact isFundamentalDiscr_of_four_mul_sf (m := 30) (squarefree_of_le (by decide) (by decide))
        (by decide)
    ¬ (paleyGraph 120 h120 (by norm_num)).IsRamanujanGraph := by
  intro h120 hram
  have hclass := (isRamanujanGraph_paleyGraph_iff_classification h120 (by norm_num)).mp hram
  dsimp only [IsRamanujanPaleyDiscriminant] at hclass
  change (120 : ℤ).natAbs = 8 ∨ _ at hclass
  simp only [show (120 : ℤ).natAbs = 120 by decide] at hclass
  rcases hclass with h1 | ⟨p, _, _, h2⟩ | ⟨p, hp, _, h3⟩ | ⟨p₁, p₂, _, _, _, _, _, h4⟩ |
    ⟨p₁, p₂, hp₁, hp₂, _, hlt12, hle12, h5⟩ | ⟨p, hp, _, h6⟩ | ⟨p₁, p₂, _, _, hmod, _, _, h7⟩
  · omega
  · omega
  · exact absurd ((show p = 15 by omega) ▸ hp) (by decide)
  · have : 4 * (p₁ * p₂) = 120 := by linarith
    omega
  · have hprod : 8 * (p₁ * p₂) = 120 := by linarith
    have hp₁_le : p₁ ≤ 15 := Nat.le_of_dvd (by decide) ⟨p₂, by linarith⟩
    have hp₂_le : p₂ ≤ 15 := Nat.le_of_dvd (by decide) ⟨p₁, by linarith⟩
    interval_cases p₁ <;> interval_cases p₂ <;> norm_num at hprod
  · exact absurd (h6 ▸ hp) (by decide)
  · omega
end InfiniteFamiliesAndWitnesses
end Papers.arxiv_2212_02005
