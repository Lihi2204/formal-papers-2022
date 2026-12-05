module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.SelbergSieve
public import TauCeti.NumberTheory.SelbergSieve

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.SelbergSieve.Bounds
import TauCeti.NumberTheory.SelbergSieve.LambdaSquared

/-!
# Selberg Sieve Weights and Brun–Titchmarsh Inequality (`arXiv:2202.07961`)

This module supplies the general Selberg sieve weight bound and the Brun–Titchmarsh inequality
in arithmetic progressions used by the unconditional proof of Theorem `th:prime_density` (Part 2)
of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell,
*"Identity Testing for Radical Expressions"* (`arXiv:2202.07961`):

## Main results

- `abs_selbergWeights_le_one`: the classic Selberg weight bound `|s.selbergWeights z d| ≤ 1`
  for every `BoundingSieve` `s` and cutoff `z ≥ 1`.
- `exists_pow_omega_le_rpow`: elementary divisor-type bound `B ^ ω d ≤ C * d ^ ε` for `B ≥ 1`,
  `ε > 0`.
- `exists_brun_titchmarsh_ap`: the Brun–Titchmarsh upper bound for primes in arithmetic
  progressions `π(X + Y; n, a) - π(X; n, a) ≤ C_BT * Y / (φ(n) * log(Y / n))`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Finset Nat Real Complex MeasureTheory Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.omega

namespace Papers.arxiv_2202_07961

/-! ### 1. Selberg weight bound `|λ_d| ≤ 1` and divisor-type `B ^ ω(d)` bound -/

/-- **Selberg weight bound**: for any `BoundingSieve` `s`, cutoff `z ≥ 1`, and index `d`,
the normalized Selberg weight satisfies `|s.selbergWeights z d| ≤ 1`. -/
theorem abs_selbergWeights_le_one (s : BoundingSieve) {z : ℝ} (hz : 1 ≤ z) (d : ℕ) :
    |s.selbergWeights z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes
  · simp only [s.selbergWeights_def, hd, ↓reduceIte]
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd
    have hG_pos : 0 < s.truncatedSelbergSum z := s.truncatedSelbergSum_pos hz
    have hmu_abs : |(μ d : ℝ)| = 1 := by
      have hsq : (μ d : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd_sq
      nlinarith [sq_abs (μ d : ℝ), abs_nonneg (μ d : ℝ)]
    have hsum_nn : 0 ≤ ∑ l ∈ s.prodPrimes.divisors,
        if d ∣ l ∧ (l : ℝ) ≤ z then s.selbergTerms l else 0 :=
      Finset.sum_nonneg fun l hl => by
        split_ifs
        · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le
        · exact le_rfl
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu_pos), hmu_abs, mul_one,
      abs_of_pos (inv_pos.mpr hG_pos), abs_of_nonneg hsum_nn]
    rw [mul_assoc, mul_left_comm, ← div_eq_inv_mul, div_le_one hG_pos]
    -- Factor `l = d * m` with `m ∣ s.prodPrimes / d` and `(m : ℝ) ≤ z / d`.
    set q : ℕ := s.prodPrimes / d
    have hdq : d * q = s.prodPrimes := Nat.mul_div_cancel' hd
    have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hdq; exact s.prodPrimes_ne_zero hdq.symm
    have hcop_dq : d.Coprime q :=
      Nat.coprime_of_squarefree_mul (hdq.symm ▸ s.prodPrimes_squarefree)
    let M : Finset ℕ := q.divisors.filter fun m => (m : ℝ) ≤ z / (d : ℝ)
    have hfactor : ∑ l ∈ s.prodPrimes.divisors,
          (if d ∣ l ∧ (l : ℝ) ≤ z then s.selbergTerms l else 0) =
        s.selbergTerms d * ∑ m ∈ M, s.selbergTerms m := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun l _ => l / d) ?_ ?_ ?_ ?_
      · intro l hl
        obtain ⟨hlP, hdl, hlz⟩ := Finset.mem_filter.mp hl
        have hlP' : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hlP
        have hmdvd : l / d ∣ q := by
          rw [← Nat.mul_dvd_mul_iff_left hd_pos, Nat.mul_div_cancel' hdl, hdq]
          exact hlP'
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmdvd, hq_ne⟩, ?_⟩
        rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
        have hcast : ((l / d : ℕ) : ℝ) * (d : ℝ) = (l : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdl
        linarith
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := (Finset.mem_filter.mp hl₁).2.1
        have h2 := (Finset.mem_filter.mp hl₂).2.1
        rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
      · intro m hm
        obtain ⟨hmq, hmz⟩ := Finset.mem_filter.mp hm
        have hmq' : m ∣ q := Nat.dvd_of_mem_divisors hmq
        refine ⟨d * m, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨hdq ▸ Nat.mul_dvd_mul_left d hmq', s.prodPrimes_ne_zero⟩, dvd_mul_right d m, ?_⟩,
          Nat.mul_div_cancel_left m hd_pos⟩
        rw [Nat.cast_mul]
        have := (le_div_iff₀ (Nat.cast_pos.mpr hd_pos)).mp hmz
        linarith
      · intro l hl
        obtain ⟨hlP, hdl, _⟩ := Finset.mem_filter.mp hl
        have hcop : d.Coprime (l / d) :=
          Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdl).symm ▸
            s.squarefree_of_mem_divisors_prodPrimes hlP)
        conv_lhs => rw [← Nat.mul_div_cancel' hdl]
        exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
    rw [hfactor, ← mul_assoc, mul_comm (s.nu d)⁻¹,
      ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd]
    rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hprod_eq : ∑ x ∈ d.divisors ×ˢ M, s.selbergTerms x.1 * s.selbergTerms x.2 =
        ∑ x ∈ d.divisors ×ˢ M, s.selbergTerms (x.1 * x.2) := by
      refine Finset.sum_congr rfl fun ⟨a, m⟩ hx => ?_
      obtain ⟨ha, hm⟩ := Finset.mem_product.mp hx
      have hcop : a.Coprime m :=
        hcop_dq.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
          |>.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
    rw [hprod_eq, s.truncatedSelbergSum_def, ← Finset.sum_filter]
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
        ((d.divisors ×ˢ M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, m₁⟩ h₁ ⟨a₂, m₂⟩ h₂ heq
      obtain ⟨ha₁, hm₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
      obtain ⟨ha₂, hm₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
      have ha₁d : a₁ ∣ d := Nat.dvd_of_mem_divisors ha₁
      have ha₂d : a₂ ∣ d := Nat.dvd_of_mem_divisors ha₂
      have hm₁cop : d.Coprime m₁ :=
        hcop_dq.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₁).1)
      have hm₂cop : d.Coprime m₂ :=
        hcop_dq.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm₂).1)
      have hgcd1 : (a₁ * m₁).gcd d = a₁ := by
        rw [Nat.Coprime.gcd_mul_right_cancel a₁ hm₁cop.symm, Nat.gcd_eq_left ha₁d]
      have hgcd2 : (a₂ * m₂).gcd d = a₂ := by
        rw [Nat.Coprime.gcd_mul_right_cancel a₂ hm₂cop.symm, Nat.gcd_eq_left ha₂d]
      have ha_eq : a₁ = a₂ := by dsimp only at heq; rw [← hgcd1, heq, hgcd2]
      have ha₁_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
      have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos (ha_eq ▸ heq)
      exact Prod.ext ha_eq hm_eq
    have himg_sub : (d.divisors ×ˢ M).image (fun x : ℕ × ℕ => x.1 * x.2) ⊆
        s.prodPrimes.divisors.filter (fun r => (r : ℝ) ≤ z) := by
      intro r hr
      obtain ⟨⟨a, m⟩, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha, hm⟩ := Finset.mem_product.mp hx
      have had : a ∣ d := Nat.dvd_of_mem_divisors ha
      have hmq : m ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
      have hmz : (m : ℝ) ≤ z / (d : ℝ) := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hdq ▸ Nat.mul_dvd_mul had hmq, s.prodPrimes_ne_zero⟩, ?_⟩
      rw [Nat.cast_mul]
      have ha_le : (a : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hd_pos had)
      have hdm : (d : ℝ) * (m : ℝ) ≤ z := by
        have := (le_div_iff₀ (Nat.cast_pos.mpr hd_pos)).mp hmz
        linarith
      exact (mul_le_mul_of_nonneg_right ha_le (Nat.cast_nonneg m)).trans hdm
    rw [← Finset.sum_image (by intro x hx y hy h; exact hinj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun r hr _ =>
      (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)).le
  · rw [s.selbergWeights_eq_zero_of_not_dvd z hd, abs_zero]; exact zero_le_one

/-- **Elementary divisor-type bound**: for every `B ≥ 1` and `ε > 0`, there is `C > 0` such that
`B ^ ω d ≤ C * d ^ ε` for all `d ≥ 1`. -/
theorem exists_pow_omega_le_rpow {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → B ^ ω d ≤ C * (d : ℝ) ^ ε := by
  set M : ℕ := ⌈B ^ (1 / ε)⌉₊
  refine ⟨B ^ M, pow_pos (by linarith) M, fun d hd => ?_⟩
  set S₁ : Finset ℕ := d.primeFactors.filter (· ≤ M)
  set S₂ : Finset ℕ := d.primeFactors.filter (fun p => ¬ p ≤ M)
  have hcard : ω d = S₁.card + S₂.card := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList]
    have h1 : d.primeFactorsList.dedup.length = d.primeFactors.card := by
      rw [← List.card_toFinset, Nat.toFinset_factors]
    rw [h1]
    exact (Finset.card_filter_add_card_filter_not (s := d.primeFactors) (p := (· ≤ M))).symm
  have hS1_le : S₁.card ≤ M := by
    have hsub : S₁ ⊆ Finset.Icc 1 M := fun p hp => by
      obtain ⟨hpd, hpM⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpd).pos, hpM⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hB1 : B ^ S₁.card ≤ B ^ M := pow_le_pow_right₀ hB hS1_le
  have hB2 : B ^ S₂.card ≤ (d : ℝ) ^ ε := by
    have hpt : ∀ p ∈ S₂, B ≤ (p : ℝ) ^ ε := by
      intro p hp
      have hgt : M < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have h1 : B ^ (1 / ε) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hgt.le)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
    have hprod_rpow : ∀ s : Finset ℕ,
        ∏ p ∈ s, (p : ℝ) ^ ε = (∏ p ∈ s, (p : ℝ)) ^ ε := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    calc B ^ S₂.card = ∏ _p ∈ S₂, B := (Finset.prod_const B).symm
      _ ≤ ∏ p ∈ S₂, (p : ℝ) ^ ε := by
          gcongr with p hp
          exact hpt p hp
      _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) ^ ε := by
          rw [← Finset.prod_sdiff (Finset.filter_subset (fun p => ¬ p ≤ M) d.primeFactors)]
          have hone : ∀ t : Finset ℕ, (∀ p ∈ t, (1 : ℝ) ≤ (p : ℝ) ^ ε) →
              (1 : ℝ) ≤ ∏ p ∈ t, (p : ℝ) ^ ε := by
            intro t
            induction t using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
                intro h
                rw [Finset.prod_insert ha]
                exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
                  (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
          exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
            (hone _ fun p hp => Real.one_le_rpow
              (Nat.one_le_cast.mpr
                (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_le) hε.le)
      _ = ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) ^ ε := by
          rw [Nat.cast_prod, hprod_rpow]
      _ ≤ (d : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))) hε.le
  rw [hcard, pow_add]
  exact mul_le_mul hB1 hB2 (by positivity) (by positivity)

/-! ### 2. Brun–Titchmarsh inequality in arithmetic progressions -/

/-- Exact count of integers in `(A, B]` congruent to `r` modulo `M` (`1 ≤ M`): it differs from
`(B - A) / M` by at most `1`. -/
private lemma abs_card_Ioc_modEq_sub_le {M r A B : ℕ} (hM : 0 < M) (hAB : A ≤ B) :
    |(((Finset.Ioc A B).filter (fun m => m ≡ r [MOD M])).card : ℝ) -
      ((B - A : ℕ) : ℝ) / (M : ℝ)| ≤ 1 := by
  set r₀ : ℕ := r % M
  have hr₀ : r₀ < M := Nat.mod_lt r hM
  set qA : ℕ := (A + M - r₀) / M
  set qB : ℕ := (B + M - r₀) / M
  have hqAB : qA ≤ qB := Nat.div_le_div_right (by omega)
  have hbij : ((Finset.Ioc A B).filter (fun m => m ≡ r [MOD M])).card = qB - qA := by
    have hcard_Ioc : (Finset.Ioc qA qB).card = qB - qA := Nat.card_Ioc qA qB
    rw [← hcard_Ioc]
    refine Finset.card_bij (fun m _ => (m + M - r₀) / M) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmAB, hmod⟩ := Finset.mem_filter.mp hm
      obtain ⟨hAm, hmB⟩ := Finset.mem_Ioc.mp hmAB
      have hmr : m % M = r₀ := hmod
      have hdiv_eq : (m + M - r₀) / M = m / M + 1 := by
        have h1 : m + M - r₀ = (m / M + 1) * M := by
          have hdm := Nat.div_add_mod m M
          rw [add_mul, one_mul, mul_comm (m / M) M]; omega
        rw [h1, Nat.mul_div_cancel _ hM]
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
      have hlt : A + M - r₀ < (m / M + 1) * M := by
        have hdm := Nat.div_add_mod m M
        rw [add_mul, one_mul, mul_comm (m / M) M]; omega
      rw [hdiv_eq]
      exact (Nat.div_lt_iff_lt_mul hM).mpr hlt
    · intro m₁ h₁ m₂ h₂ heq
      have hm1 : m₁ % M = r₀ := (Finset.mem_filter.mp h₁).2
      have hm2 : m₂ % M = r₀ := (Finset.mem_filter.mp h₂).2
      have h1_eq : (m₁ + M - r₀) / M = m₁ / M + 1 := by
        have h1' : m₁ + M - r₀ = (m₁ / M + 1) * M := by
          have hdm := Nat.div_add_mod m₁ M
          rw [add_mul, one_mul, mul_comm (m₁ / M) M]; omega
        rw [h1', Nat.mul_div_cancel _ hM]
      have h2_eq : (m₂ + M - r₀) / M = m₂ / M + 1 := by
        have h2' : m₂ + M - r₀ = (m₂ / M + 1) * M := by
          have hdm := Nat.div_add_mod m₂ M
          rw [add_mul, one_mul, mul_comm (m₂ / M) M]; omega
        rw [h2', Nat.mul_div_cancel _ hM]
      have hq : m₁ / M = m₂ / M := by omega
      have hdm1 := Nat.div_add_mod m₁ M
      have hdm2 := Nat.div_add_mod m₂ M
      rw [← hdm1, ← hdm2, hq, hm1, hm2]
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hq
      have hq_pos : 1 ≤ q := Nat.succ_le_of_lt (Nat.zero_le qA |>.trans_lt hq1)
      set m : ℕ := (q - 1) * M + r₀
      have hm_mod : m % M = r₀ := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr₀]
      have hqA_lt : A + M - r₀ < q * M := by
        have hdm : qA * M + (A + M - r₀) % M = A + M - r₀ := by
          rw [mul_comm]; exact Nat.div_add_mod (A + M - r₀) M
        have hml := Nat.mod_lt (A + M - r₀) hM
        have hmul : (qA + 1) * M ≤ q * M := Nat.mul_le_mul_right M hq1
        rw [add_mul, one_mul] at hmul
        omega
      have hqB_le : q * M ≤ B + M - r₀ := by
        have hdm : qB * M ≤ B + M - r₀ := Nat.div_mul_le_self (B + M - r₀) M
        have hmul : q * M ≤ qB * M := Nat.mul_le_mul_right M hq2
        omega
      have hm_eq : q * M = m + M - r₀ := by
        have : q = (q - 1) + 1 := by omega
        calc q * M = ((q - 1) + 1) * M := by rw [← this]
          _ = (q - 1) * M + M := by ring
          _ = m + M - r₀ := by dsimp only [m]; omega
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hm_mod⟩, ?_⟩
      rw [← hm_eq, Nat.mul_div_cancel _ hM]
  rw [hbij]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmulA1 : qA * M ≤ A + M - r₀ := Nat.div_mul_le_self _ M
  have hmulA2 : A + M - r₀ < (qA + 1) * M := by
    have hdm : qA * M + (A + M - r₀) % M = A + M - r₀ := by
      rw [mul_comm]; exact Nat.div_add_mod (A + M - r₀) M
    have hml := Nat.mod_lt (A + M - r₀) hM
    rw [add_mul, one_mul]; omega
  have hmulB1 : qB * M ≤ B + M - r₀ := Nat.div_mul_le_self _ M
  have hmulB2 : B + M - r₀ < (qB + 1) * M := by
    have hdm : qB * M + (B + M - r₀) % M = B + M - r₀ := by
      rw [mul_comm]; exact Nat.div_add_mod (B + M - r₀) M
    have hml := Nat.mod_lt (B + M - r₀) hM
    rw [add_mul, one_mul]; omega
  have hdiff1 : (qB - qA : ℕ) * M ≤ (B - A) + M := by
    have h1 : qB * M = (qB - qA) * M + qA * M := by
      rw [← add_mul, Nat.sub_add_cancel hqAB]
    rw [add_mul, one_mul] at hmulA2
    omega
  have hdiff2 : B - A ≤ (qB - qA : ℕ) * M + M := by
    have h1 : qB * M = (qB - qA) * M + qA * M := by
      rw [← add_mul, Nat.sub_add_cancel hqAB]
    rw [add_mul, one_mul] at hmulB2
    omega
  have h1 : ((qB - qA : ℕ) : ℝ) * (M : ℝ) ≤ ((B - A : ℕ) : ℝ) + (M : ℝ) := by exact_mod_cast hdiff1
  have h2 : ((B - A : ℕ) : ℝ) ≤ ((qB - qA : ℕ) : ℝ) * (M : ℝ) + (M : ℝ) := by exact_mod_cast hdiff2
  have hd1 : ((qB - qA : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (M : ℝ) + 1 := by
    have := (le_div_iff₀ hM_pos).mpr h1
    rw [add_div, div_self hM_pos.ne'] at this; exact this
  have hd2 : ((B - A : ℕ) : ℝ) / (M : ℝ) - 1 ≤ ((qB - qA : ℕ) : ℝ) := by
    have := (div_le_iff₀ hM_pos).mpr (show ((B - A : ℕ) : ℝ) ≤
      (((qB - qA : ℕ) : ℝ) + 1) * (M : ℝ) by linarith)
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Counting integers in `(X, X + Y]` in a residue class mod `M` differs from `Y / M` by at
most `2`. -/
private lemma abs_card_Ioc_floor_modEq_sub_le {M r : ℕ} (hM : 0 < M) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |(((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ r [MOD M])).card : ℝ) - Y / (M : ℝ)| ≤
      2 := by
  have hAB : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
  have h1 := abs_card_Ioc_modEq_sub_le (r := r) hM hAB
  have hBA : |(((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) - Y)| ≤ 1 := by
    rw [Nat.cast_sub hAB]
    have hx1 := Nat.floor_le hX
    have hx2 := Nat.lt_floor_add_one X
    have hxy1 := Nat.floor_le (by linarith : 0 ≤ X + Y)
    have hxy2 := Nat.lt_floor_add_one (X + Y)
    rw [abs_le]; constructor <;> linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hdiv : |(((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) / (M : ℝ)) - Y / (M : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < M)]
    exact (div_le_one (by linarith)).mpr (hBA.trans hM1)
  have htri := abs_add_le
    ((((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ r [MOD M])).card : ℝ) -
      ((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) / (M : ℝ))
    (((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) / (M : ℝ) - Y / (M : ℝ))
  have heq : (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ r [MOD M])).card : ℝ) -
        ((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) / (M : ℝ) +
      (((⌊X + Y⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) / (M : ℝ) - Y / (M : ℝ)) =
      (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ r [MOD M])).card : ℝ) - Y / (M : ℝ) := by
    ring
  rw [heq] at htri
  linarith

/-- For every `n ≥ 1` and `z ≥ 1`, `(φ(n) / n) * log z ≤ ∑_{m ≤ z, Coprime m n} 1 / m`. -/
private lemma totient_div_mul_log_le_sum_coprime_inv {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 1 ≤ z) :
    ((n.totient : ℝ) / (n : ℝ)) * Real.log z ≤
      ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun m => Nat.Coprime m n), (m : ℝ)⁻¹ := by
  have hn_pos : 0 < n := hn
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn_pos)
  have htot_eq : (n.totient : ℝ) / (n : ℝ) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h1 := Nat.totient_eq_mul_prod_factors n
    have h2 : ((n.totient : ℚ) : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hq := congrArg (Rat.cast (K := ℝ)) h1
      simpa [Rat.cast_prod] using hq
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hn_pos.ne')]
    simpa [mul_comm] using h2
  -- Show `∑_{k=1}^{⌊z⌋₊} 1/k ≤ (n / φ(n)) * ∑_{m ≤ ⌊z⌋₊, Coprime m n} 1/m`.
  suffices h : ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (k : ℝ)⁻¹ ≤
      ((n : ℝ) / (n.totient : ℝ)) *
        ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun m => Nat.Coprime m n), (m : ℝ)⁻¹ by
    have hlog : Real.log z ≤ ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (k : ℝ)⁻¹ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        log_le_harmonic_floor z (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hlog.trans h)
      (div_nonneg htot_pos.le (Nat.cast_nonneg n))
    have hcancel : ((n.totient : ℝ) / (n : ℝ)) * ((n : ℝ) / (n.totient : ℝ)) = 1 := by
      field_simp [htot_pos.ne', (Nat.cast_pos.mpr hn_pos).ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  -- Bound `∑_{b ≤ ⌊z⌋₊, p ∣ b → p ∣ n} 1/b ≤ ∏_{p ∣ n} (1 - 1/p)⁻¹ = n / φ(n)`.
  set B : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter fun b => ∀ p ∈ b.primeFactors, p ∣ n
  set C : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter fun m => Nat.Coprime m n
  have hB_le : ∑ b ∈ B, (b : ℝ)⁻¹ ≤ (n : ℝ) / (n.totient : ℝ) := by
    have hprod_eq : (n : ℝ) / (n.totient : ℝ) =
        ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [← inv_div, htot_eq, Finset.prod_inv_distrib]
    rw [hprod_eq]
    -- Every `b ∈ B` divides `(∏ p ∈ n.primeFactors, p) ^ ⌊z⌋₊`, so sum is bounded by finite
    -- product of geometric series `∑_{e=0}^{⌊z⌋₊} p^{-e} ≤ (1 - p⁻¹)⁻¹`.
    have hgeom : ∀ p ∈ n.primeFactors,
        ∑ e ∈ Finset.range (⌊z⌋₊ + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hr_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      rw [geom_sum_eq hr_lt.ne]
      have h1 : (((p : ℝ)⁻¹) ^ (⌊z⌋₊ + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - ((p : ℝ)⁻¹) ^ (⌊z⌋₊ + 1)) / (1 - (p : ℝ)⁻¹) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [h1, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
        (by linarith [pow_nonneg hr_pos.le (⌊z⌋₊ + 1)])
    have hprod_ge : ∑ b ∈ B, (b : ℝ)⁻¹ ≤
        ∏ p ∈ n.primeFactors, ∑ e ∈ Finset.range (⌊z⌋₊ + 1), ((p : ℝ)⁻¹) ^ e := by
      rw [Finset.prod_sum]
      let fpow : ℕ → (∀ p ∈ n.primeFactors, ℕ) := fun b p _ => b.factorization p
      have hmem : ∀ b ∈ B, fpow b ∈ n.primeFactors.pi fun _ => Finset.range (⌊z⌋₊ + 1) := by
        intro b hb
        rw [Finset.mem_pi]
        intro p hp
        rw [Finset.mem_range]
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have hb2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
        have hle : b.factorization p < b :=
          Nat.factorization_lt p (by omega)
        dsimp only [fpow]; omega
      have hinj : Set.InjOn fpow (B : Set ℕ) := by
        intro b₁ h₁ b₂ h₂ heq
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).1
        have hb2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).1
        have hsub1 : b₁.primeFactors ⊆ n.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Finset.mem_filter.mp h₁).2 p hp, hn_pos.ne'⟩
        have hsub2 : b₂.primeFactors ⊆ n.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Finset.mem_filter.mp h₂).2 p hp, hn_pos.ne'⟩
        apply Nat.eq_of_factorization_eq (by omega) (by omega)
        intro p
        by_cases hp : p ∈ n.primeFactors
        · exact congrFun (congrFun heq p) hp
        · have h10 : b₁.factorization p = 0 := by
            by_contra hne
            exact hp (hsub1 (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne),
                Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne), by omega⟩))
          have h20 : b₂.factorization p = 0 := by
            by_contra hne
            exact hp (hsub2 (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne),
                Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne), by omega⟩))
          rw [h10, h20]
      have hval : ∀ b ∈ B, (b : ℝ)⁻¹ =
          ∏ p ∈ n.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (fpow b p.1 p.2) := by
        intro b hb
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have hsub : b.primeFactors ⊆ n.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Finset.mem_filter.mp hb).2 p hp, hn_pos.ne'⟩
        have hfac : b = ∏ p ∈ n.primeFactors, p ^ b.factorization p := by
          have hb_ne : b ≠ 0 := by omega
          have hfac0 : b.factorization.prod (· ^ ·) = b := by
            refine Nat.eq_of_factorization_eq
              (Finsupp.prod_ne_zero_iff.mpr fun p hp =>
                pow_ne_zero _
                  (Nat.prime_of_mem_primeFactors (Nat.support_factorization b ▸ hp)).ne_zero)
              hb_ne fun p => ?_
            rw [Nat.factorization_prod_pow_eq_self fun q hq =>
              Nat.prime_of_mem_primeFactors (Nat.support_factorization b ▸ hq)]
          conv_lhs => rw [← hfac0, Finsupp.prod, Nat.support_factorization]
          refine Finset.prod_subset hsub fun p _ hp_not => ?_
          have h0 : b.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          rw [h0, pow_zero]
        rw [Finset.prod_attach n.primeFactors (fun p => ((p : ℝ)⁻¹) ^ b.factorization p)]
        conv_lhs => rw [hfac]
        rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, inv_pow]
      calc ∑ b ∈ B, (b : ℝ)⁻¹
          = ∑ b ∈ B, ∏ p ∈ n.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (fpow b p.1 p.2) :=
            Finset.sum_congr rfl hval
        _ = ∑ f ∈ B.image fpow, ∏ p ∈ n.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) :=
            (Finset.sum_image (f := fun f : (∀ p ∈ n.primeFactors, ℕ) =>
              ∏ p ∈ n.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2))
              (by intro x hx y hy h; exact hinj hx hy h)).symm
        _ ≤ ∑ f ∈ n.primeFactors.pi (fun _ => Finset.range (⌊z⌋₊ + 1)),
              ∏ p ∈ n.primeFactors.attach, ((p.1 : ℝ)⁻¹) ^ (f p.1 p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr hmem)
                (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    exact hprod_ge.trans (Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom)
  -- Every `k ∈ Icc 1 ⌊z⌋₊` factors uniquely as `k = b * m` with `b ∈ B`, `m ∈ C`.
  have hsplit : ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (k : ℝ)⁻¹ ≤
      (∑ b ∈ B, (b : ℝ)⁻¹) * (∑ m ∈ C, (m : ℝ)⁻¹) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hprod_inv : ∀ x : ℕ × ℕ, (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ = ((x.1 * x.2 : ℕ) : ℝ)⁻¹ :=
      fun x => by rw [Nat.cast_mul, mul_inv_rev, mul_comm]
    simp_rw [hprod_inv]
    -- Map `k ↦ (∏_{p ∣ k, p ∣ n} p^{v_p(k)}, ∏_{p ∣ k, ¬ p ∣ n} p^{v_p(k)})`.
    let splitK : ℕ → ℕ × ℕ := fun k =>
      (∏ p ∈ k.primeFactors.filter (· ∣ n), p ^ k.factorization p,
       ∏ p ∈ k.primeFactors.filter (fun p => ¬ p ∣ n), p ^ k.factorization p)
    have hmul_split : ∀ k ∈ Finset.Icc 1 ⌊z⌋₊, (splitK k).1 * (splitK k).2 = k := by
      intro k hk
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      dsimp only [splitK]
      rw [Finset.prod_filter_mul_prod_filter_not k.primeFactors (· ∣ n)
        (fun p => p ^ k.factorization p)]
      have hfac : k.factorization.prod (· ^ ·) = k := by
        refine Nat.eq_of_factorization_eq
          (Finsupp.prod_ne_zero_iff.mpr fun p hp =>
            pow_ne_zero _
              (Nat.prime_of_mem_primeFactors (Nat.support_factorization k ▸ hp)).ne_zero)
          hk0 fun p => ?_
        rw [Nat.factorization_prod_pow_eq_self fun q hq =>
          Nat.prime_of_mem_primeFactors (Nat.support_factorization k ▸ hq)]
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      exact hfac
    have hmem_split : ∀ k ∈ Finset.Icc 1 ⌊z⌋₊, splitK k ∈ B ×ˢ C := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hprod_k := hmul_split k hk
      have hb_pos : 0 < (splitK k).1 :=
        Finset.prod_pos fun p hp =>
          pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hm_pos : 0 < (splitK k).2 :=
        Finset.prod_pos fun p hp =>
          pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
      have hb_le : (splitK k).1 ≤ ⌊z⌋₊ :=
        (Nat.le_of_dvd (by omega) ⟨(splitK k).2, hprod_k.symm⟩).trans hk2
      have hm_le : (splitK k).2 ≤ ⌊z⌋₊ :=
        (Nat.le_of_dvd (by omega) ⟨(splitK k).1, by linarith⟩).trans hk2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩,
        fun p hp => ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩⟩
      · have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ ∏ q ∈ k.primeFactors.filter (· ∣ n), q ^ k.factorization q :=
          Nat.dvd_of_mem_primeFactors hp
        have hdvd_ex : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q ^ k.factorization q →
            ∃ q ∈ s, p ∣ q ^ k.factorization q := by
          intro s; induction s using Finset.induction_on with
          | empty => intro h1; exact absurd h1 hp_prime.not_dvd_one
          | insert a s ha ih =>
              intro h1; rw [Finset.prod_insert ha] at h1
              rcases hp_prime.dvd_mul.mp h1 with h | h
              · exact ⟨a, Finset.mem_insert_self a s, h⟩
              · obtain ⟨q, hq, hqp⟩ := ih h; exact ⟨q, Finset.mem_insert_of_mem hq, hqp⟩
        obtain ⟨q, hq, hpq⟩ := hdvd_ex _ hdvd
        obtain ⟨hqk, hqn⟩ := Finset.mem_filter.mp hq
        have hq_prime := Nat.prime_of_mem_primeFactors hqk
        have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
        exact heq ▸ hqn
      · dsimp only [splitK]
        refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
        obtain ⟨hqk, hqnd⟩ := Finset.mem_filter.mp hq
        exact ((Nat.prime_of_mem_primeFactors hqk).coprime_iff_not_dvd.mpr hqnd).pow_left _
    have hinj : Set.InjOn splitK (Finset.Icc 1 ⌊z⌋₊ : Set ℕ) := by
      intro k₁ h₁ k₂ h₂ heq
      rw [← hmul_split k₁ h₁, ← hmul_split k₂ h₂, heq]
    calc ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (k : ℝ)⁻¹
        = ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (((splitK k).1 * (splitK k).2 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun k hk => by rw [hmul_split k hk]
      _ = ∑ x ∈ (Finset.Icc 1 ⌊z⌋₊).image splitK, ((x.1 * x.2 : ℕ) : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((x.1 * x.2 : ℕ) : ℝ)⁻¹)
            (by intro x hx y hy h; exact hinj hx hy h)).symm
      _ ≤ ∑ x ∈ B ×ˢ C, ((x.1 * x.2 : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem_split)
            (fun _ _ _ => by positivity)
  exact hsplit.trans (mul_le_mul_of_nonneg_right hB_le (Finset.sum_nonneg fun _ _ => by positivity))

/-- **Brun–Titchmarsh inequality in arithmetic progressions**: there is an absolute constant
`C_BT > 0` such that for all `n ≥ 1`, `Nat.Coprime a n`, `X ≥ 0`, and `Y ≥ 2 * n`,
`# { p ∈ (X, X + Y] | p.Prime ∧ p ≡ a [MOD n] } ≤ C_BT * Y / (φ(n) * log (Y / n))`. -/
theorem exists_brun_titchmarsh_ap :
    ∃ C_BT : ℝ, 0 < C_BT ∧
      ∀ (n a : ℕ) (X Y : ℝ), 1 ≤ n → Nat.Coprime a n → 0 ≤ X → 2 * (n : ℝ) ≤ Y →
        (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD n])).card : ℝ) ≤
          C_BT * Y / ((n.totient : ℝ) * Real.log (Y / (n : ℝ))) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_pow_omega_le_rpow (B := (3 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  set K₀ : ℝ := max 16 ((16 * C₃ + 16) ^ 8)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set C_BT : ℝ := max 32 (4 * Real.log K₀ + 4)
  refine ⟨C_BT, by positivity, fun n a X Y hn hcop hX hY => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have htot_le : (n.totient : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.totient_le n)
  have hYn2 : (2 : ℝ) ≤ Y / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hY
  have hlogYn_pos : 0 < Real.log (Y / (n : ℝ)) := Real.log_pos (by linarith)
  by_cases hsmall : Y / (n : ℝ) ≤ K₀
  · -- Small range `2 ≤ Y / n ≤ K₀`: trivial progression count `≤ Y / n + 2 ≤ 2 Y / n`.
    have htriv : (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter
          (fun p => p.Prime ∧ p ≡ a [MOD n])).card : ℝ) ≤
        (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ a [MOD n])).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun p hp => by
        simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩)
    have hcnt := abs_card_Ioc_floor_modEq_sub_le (r := a) (Y := Y) hn hX (by linarith)
    have hle1 : (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ a [MOD n])).card : ℝ) ≤
        2 * (Y / (n : ℝ)) := by
      linarith [(abs_le.mp hcnt).2, hYn2]
    have hlog_le : Real.log (Y / (n : ℝ)) ≤ Real.log K₀ :=
      Real.log_le_log (by linarith) hsmall
    have hden_le : (n.totient : ℝ) * Real.log (Y / (n : ℝ)) ≤ (n : ℝ) * Real.log K₀ :=
      mul_le_mul htot_le hlog_le hlogYn_pos.le hn_pos.le
    calc (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD n])).card : ℝ)
        ≤ 2 * (Y / (n : ℝ)) := htriv.trans hle1
      _ ≤ C_BT * Y / ((n.totient : ℝ) * Real.log (Y / (n : ℝ))) := by
          rw [le_div_iff₀ (by positivity)]
          have hCBT : 2 * Real.log K₀ ≤ C_BT := by
            have h1 : 4 * Real.log K₀ + 4 ≤ C_BT := le_max_right _ _
            have h2 : 0 ≤ Real.log K₀ :=
              Real.log_nonneg (by linarith [le_max_left (16 : ℝ) ((16 * C₃ + 16) ^ 8)])
            linarith
          calc 2 * (Y / (n : ℝ)) * ((n.totient : ℝ) * Real.log (Y / (n : ℝ)))
              ≤ 2 * (Y / (n : ℝ)) * ((n : ℝ) * Real.log K₀) :=
                mul_le_mul_of_nonneg_left hden_le (by positivity)
            _ = (2 * Real.log K₀) * Y := by field_simp [hn_pos.ne']
            _ ≤ C_BT * Y := mul_le_mul_of_nonneg_right hCBT (by linarith)
  · -- Large range `K₀ < Y / n`: apply Selberg sieve at cutoff `z = (Y / n) ^ (1 / 4)`.
    push Not at hsmall
    set Q : ℝ := Y / (n : ℝ)
    have hQ16 : 16 < Q := (le_max_left _ _).trans_lt hsmall
    have hQ_pow : (16 * C₃ + 16) ^ 8 < Q := (le_max_right _ _).trans_lt hsmall
    set z : ℝ := Q ^ (1 / 4 : ℝ)
    have hz2 : 2 ≤ z := by
      have h1 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h1]; exact Real.rpow_le_rpow (by norm_num) hQ16.le (by norm_num)
    have hz1 : 1 ≤ z := by linarith
    set Pset : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ n
    set P : ℕ := ∏ p ∈ Pset, p
    have hP_sq : Squarefree P := by
      have hsq_fin : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → Squarefree (∏ q ∈ S, q) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert q S hq ih =>
            intro hprimes
            rw [Finset.prod_insert hq, Nat.squarefree_mul_iff]
            have hq_p : q.Prime := hprimes q (Finset.mem_insert_self q S)
            have hcop_qS : q.Coprime (∏ r ∈ S, r) := by
              refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
              have hr_p : r.Prime := hprimes r (Finset.mem_insert_of_mem hr)
              have hne : q ≠ r := fun h => hq (h ▸ hr)
              exact (Nat.coprime_primes hq_p hr_p).mpr hne
            exact ⟨hcop_qS, hq_p.squarefree, ih fun r hr => hprimes r (Finset.mem_insert_of_mem hr)⟩
      exact hsq_fin Pset fun q hq => (Finset.mem_filter.mp hq).2.1
    have hprime_dvd_P : ∀ {p : ℕ}, p.Prime → p ∣ P → p ∈ Pset := by
      intro p hp hdvd
      have hdvd_ex : ∀ S : Finset ℕ, p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro h1; exact absurd h1 hp.not_dvd_one
        | insert a S ha ih =>
            intro h1; rw [Finset.prod_insert ha] at h1
            rcases hp.dvd_mul.mp h1 with h | h
            · exact ⟨a, Finset.mem_insert_self a S, h⟩
            · obtain ⟨q, hq, hpq⟩ := ih h; exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
      obtain ⟨q, hq, hpq⟩ := hdvd_ex Pset hdvd
      have hq_p := (Finset.mem_filter.mp hq).2.1
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq_p).mp hpq]
    let ν : ArithmeticFunction ℝ :=
      ⟨fun d => if d = 0 then 0 else if d.Coprime n then (d : ℝ)⁻¹ else 0, by simp⟩
    have hν_mult : ν.IsMultiplicative := by
      refine ⟨by simp [ν], fun {x y} hxy => ?_⟩
      by_cases hx : x = 0
      · simp [ν, hx]
      by_cases hy : y = 0
      · simp [ν, hy]
      have hxy0 : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [ν, ArithmeticFunction.coe_mk, hx, hy, hxy0, ↓reduceIte, Nat.coprime_mul_iff_left]
      split_ifs with h1 h2 h3 <;> simp_all [Nat.cast_mul, mul_inv_rev, mul_comm]
    let s : BoundingSieve :=
      { support := (Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter fun m => m ≡ a [MOD n]
        prodPrimes := P
        prodPrimes_squarefree := hP_sq
        weights := fun _ => 1
        weights_nonneg := fun _ => zero_le_one
        totalMass := Q
        nu := ν
        nu_mult := hν_mult
        nu_pos_of_prime := fun p hp hpP => by
          have hp_mem : p ∈ Pset := hprime_dvd_P hp hpP
          have hcop_pn : p.Coprime n :=
            hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp_mem).2.2
          change 0 < if p = 0 then (0 : ℝ) else if p.Coprime n then (p : ℝ)⁻¹ else 0
          simp only [hp.ne_zero, eq_true hcop_pn, ↓reduceIte]
          exact inv_pos.mpr (by exact_mod_cast hp.pos)
        nu_lt_one_of_prime := fun p hp hpP => by
          have hp_mem : p ∈ Pset := hprime_dvd_P hp hpP
          have hcop_pn : p.Coprime n :=
            hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp_mem).2.2
          change (if p = 0 then (0 : ℝ) else if p.Coprime n then (p : ℝ)⁻¹ else 0) < 1
          simp only [hp.ne_zero, eq_true hcop_pn, ↓reduceIte]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt) }
    -- Split primes `p ∈ (X, X + Y]` with `p ≡ a [MOD n]` into `p ≤ z` and `p > z` (`Coprime P p`).
    have hprime_le : (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter
          (fun p => p.Prime ∧ p ≡ a [MOD n])).card : ℝ) ≤ z + s.siftedSum := by
      set S_all : Finset ℕ :=
        (Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter fun p => p.Prime ∧ p ≡ a [MOD n]
      set S_lo : Finset ℕ := S_all.filter fun (p : ℕ) => (p : ℝ) ≤ z
      set S_hi : Finset ℕ := S_all.filter fun (p : ℕ) => ¬ (p : ℝ) ≤ z
      have hcard_split : (S_all.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S_all)
          (p := fun (p : ℕ) => (p : ℝ) ≤ z)).symm
      rw [hcard_split]
      have hlo : (S_lo.card : ℝ) ≤ z := by
        have hsub : S_lo ⊆ Finset.Icc 1 ⌊z⌋₊ := fun p hp => by
          obtain ⟨hpall, hpz⟩ := Finset.mem_filter.mp hp
          have hp_p := (Finset.mem_filter.mp hpall).2.1
          exact Finset.mem_Icc.mpr ⟨hp_p.pos, Nat.le_floor hpz⟩
        calc (S_lo.card : ℝ) ≤ ((Finset.Icc 1 ⌊z⌋₊).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
          _ = (⌊z⌋₊ : ℝ) := by simp
          _ ≤ z := Nat.floor_le (by linarith)
      have hhi : (S_hi.card : ℝ) ≤ s.siftedSum := by
        rw [BoundingSieve.siftedSum, ← Finset.sum_filter]
        have hsub : S_hi ⊆ s.support.filter (fun d => P.Coprime d) := by
          intro p hp
          obtain ⟨hpall, hpz⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpIoc, hp_p, hpmod⟩ := Finset.mem_filter.mp hpall
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpIoc, hpmod⟩, ?_⟩
          refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
          have hq_p := (Finset.mem_filter.mp hq).2.1
          have hq_le : (q : ℝ) ≤ z :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2).trans
              (Nat.floor_le (by linarith))
          exact (Nat.coprime_primes hq_p hp_p).mpr (fun h => hpz (h ▸ hq_le))
        calc (S_hi.card : ℝ) = ∑ _p ∈ S_hi, (1 : ℝ) := by simp
          _ ≤ ∑ d ∈ s.support.filter (fun d => P.Coprime d), (1 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one
      linarith
    -- Selberg upper bound `s.siftedSum ≤ Q / s.truncatedSelbergSum z + s.errSum`.
    have hsieve := s.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum hz1
    -- Lower bound `s.truncatedSelbergSum z ≥ (φ(n) / n) * log z`.
    have hG_ge : ((n.totient : ℝ) / (n : ℝ)) * Real.log z ≤ s.truncatedSelbergSum z := by
      refine (totient_div_mul_log_le_sum_coprime_inv hn hz1).trans ?_
      rw [s.truncatedSelbergSum_def, ← Finset.sum_filter]
      -- Partition `m ≤ ⌊z⌋₊` (`Coprime m n`) by radical `d = ∏ p ∈ m.primeFactors, p ∣ P`.
      have hpart : ∀ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun m => Nat.Coprime m n),
          m ∈ (P.divisors.filter fun (d : ℕ) => (d : ℝ) ≤ z).biUnion
            (fun d => (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·)) := by
        intro m hm
        obtain ⟨hmI, hmcop⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hmI
        let d : ℕ := ∏ p ∈ m.primeFactors, p
        have hdP : d ∣ P := by
          refine Finset.prod_primes_dvd P (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
            fun p hp => ?_
          have hp_p := Nat.prime_of_mem_primeFactors hp
          have hp_le : p ≤ ⌊z⌋₊ := (Nat.le_of_mem_primeFactors hp).trans hm2
          have hp_ndvd : ¬ p ∣ n :=
            hp_p.coprime_iff_not_dvd.mp (hmcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
          exact Finset.dvd_prod_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_p.pos, hp_le⟩, hp_p, hp_ndvd⟩)
        have hdm : d ∣ m := Nat.prod_primeFactors_dvd m
        have hdz : (d : ℝ) ≤ z :=
          (Nat.cast_le.mpr ((Nat.le_of_dvd hm1 hdm).trans hm2)).trans (Nat.floor_le (by linarith))
        refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨hdP, s.prodPrimes_ne_zero⟩, hdz⟩, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_prod_primeFactors_pow_self (by omega)).trans
            (Nat.pow_dvd_pow d hm2), pow_ne_zero _ (Nat.squarefree_prod_primeFactors m).ne_zero⟩,
            hdm⟩⟩
      have hdisj : Set.PairwiseDisjoint
          ((P.divisors.filter fun (d : ℕ) => (d : ℝ) ≤ z : Finset ℕ) : Set ℕ)
          (fun d => (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·)) := fun i hi j hj hij =>
        Nat.pairwiseDisjoint_divisors_pow_filter_dvd hP_sq.isRadical ⌊z⌋₊
          (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
      have hterm_le : ∀ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ z),
          ∑ m ∈ (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·), (m : ℝ)⁻¹ ≤ s.selbergTerms d := by
        intro d hd
        have hdP : d ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hdsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
        have hcop_dn : d.Coprime n := by
          refine Nat.coprime_of_dvd' fun p hp hpd hpn => ?_
          exact absurd hpn (Finset.mem_filter.mp (hprime_dvd_P hp (hpd.trans hdP))).2.2
        have hnu_eq : s.nu d = (d : ℝ)⁻¹ := by simp [s, ν, hdsq.ne_zero, hcop_dn]
        have hnu_p : ∀ p ∈ d.primeFactors, s.nu p = (p : ℝ)⁻¹ := fun p hp => by
          have hp_p := Nat.prime_of_mem_primeFactors hp
          have hcop_pn := hcop_dn.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
          simp [s, ν, hp_p.ne_zero, hcop_pn]
        let invHom : ℕ →* ℝ :=
          { toFun := fun m => (m : ℝ)⁻¹
            map_one' := by simp
            map_mul' := fun a b => by simp [Nat.cast_mul, mul_inv_rev, mul_comm] }
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
          (ne_of_gt ((Nat.one_le_floor_iff z).mpr hz1))
        rw [hk, s.selbergTerms_apply, hnu_eq]
        have h1 := invHom.prod_sum_Icc_pow_eq_sum_divisors_pow_filter_dvd (k + 1) d hdsq
        have h2 := invHom.prod_sum_Icc_pow_le (k + 1) d hdsq
          (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
          (fun p hp => inv_lt_one_of_one_lt₀
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt))
        have h3 : invHom d * ∏ p ∈ d.primeFactors, (1 - invHom p)⁻¹ =
            (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
          congr 1
          refine Finset.prod_congr rfl fun p hp => by simp [invHom, hnu_p p hp]
        simpa only [invHom, MonoidHom.coe_mk, OneHom.coe_mk] using (h1.symm.trans_le h2).trans_eq h3
      calc ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun m => Nat.Coprime m n), (m : ℝ)⁻¹
          ≤ ∑ m ∈ (P.divisors.filter fun (d : ℕ) => (d : ℝ) ≤ z).biUnion
              (fun d => (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·)), (m : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hpart
              fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
        _ = ∑ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ z),
              ∑ m ∈ (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·), (m : ℝ)⁻¹ := Finset.sum_biUnion hdisj
        _ ≤ ∑ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ z), s.selbergTerms d :=
            Finset.sum_le_sum hterm_le
    -- Remainder bound: for every `d ∣ P`, `|s.rem d| ≤ 2` via CRT.
    have hrem : ∀ d ∈ P.divisors, |s.rem d| ≤ 2 := by
      intro d hd
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hcop_dn : d.Coprime n := by
        refine Nat.coprime_of_dvd' fun p hp hpd hpn => ?_
        exact absurd hpn (Finset.mem_filter.mp (hprime_dvd_P hp (hpd.trans hdP))).2.2
      let r := (Nat.chineseRemainder hcop_dn 0 a).val
      have hr0 : r ≡ 0 [MOD d] := (Nat.chineseRemainder hcop_dn 0 a).property.1
      have hra : r ≡ a [MOD n] := (Nat.chineseRemainder hcop_dn 0 a).property.2
      have hmult_eq : s.multSum d =
          (((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (fun m => m ≡ r [MOD d * n])).card : ℝ) := by
        simp only [BoundingSieve.multSum, s, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 1; congr 1
        ext m
        simp only [Finset.mem_filter, and_assoc]
        constructor
        · rintro ⟨hmI, hma, hdm⟩
          refine ⟨hmI, (Nat.modEq_and_modEq_iff_modEq_mul hcop_dn).mp ⟨?_, hma.trans hra.symm⟩⟩
          exact (Nat.modEq_zero_iff_dvd.mpr hdm).trans hr0.symm
        · rintro ⟨hmI, hmr⟩
          have hpair := (Nat.modEq_and_modEq_iff_modEq_mul hcop_dn).mpr hmr
          exact ⟨hmI, hpair.2.trans hra, Nat.modEq_zero_iff_dvd.mp (hpair.1.trans hr0)⟩
      have hnu_d : s.nu d * s.totalMass = Y / ((d * n : ℕ) : ℝ) := by
        simp only [s, ν, ArithmeticFunction.coe_mk, hd_pos.ne', eq_true hcop_dn, ↓reduceIte, Q,
          Nat.cast_mul]
        field_simp [hn_pos.ne', (Nat.cast_pos.mpr hd_pos).ne']
      rw [BoundingSieve.rem, hmult_eq, hnu_d]
      exact abs_card_Ioc_floor_modEq_sub_le (Nat.mul_pos hd_pos hn) hX (by linarith)
    -- Bound `s.errSum` by `2 * C₃ * Q ^ (5 / 8)`.
    have herr : s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) ≤
        2 * C₃ * Q ^ (5 / 8 : ℝ) := by
      have h1 := BoundingSieve.errSum_lambdaSquared_le_sum_three_pow_cardDistinctFactors s
        (s.selbergWeights z) (z ^ 2)
        (fun d _ => abs_selbergWeights_le_one s hz1 d)
        (fun d _ hgt => s.selbergWeights_eq_zero_of_lt z d (by
          by_contra hle; push Not at hle
          exact hgt (by nlinarith)))
      refine h1.trans ?_
      rw [← Finset.sum_filter]
      have hsub : P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ z ^ 2) ⊆ Finset.Icc 1 ⌊z ^ 2⌋₊ :=
        fun d hd => Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
          Nat.le_floor (Finset.mem_filter.mp hd).2⟩
      have hz2_eq : z ^ 2 = Q ^ (1 / 2 : ℝ) := by
        dsimp only [z]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      calc ∑ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ z ^ 2), (3 : ℝ) ^ ω d * |s.rem d|
          ≤ ∑ d ∈ P.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ z ^ 2),
              (C₃ * (d : ℝ) ^ (1 / 4 : ℝ)) * 2 := by
            refine Finset.sum_le_sum fun d hd => ?_
            exact mul_le_mul (hC₃ d (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1))
              (hrem d (Finset.mem_filter.mp hd).1) (abs_nonneg _) (by positivity)
        _ ≤ ∑ d ∈ Finset.Icc 1 ⌊z ^ 2⌋₊, (C₃ * (z ^ 2) ^ (1 / 4 : ℝ)) * 2 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_le : (d : ℝ) ≤ z ^ 2 :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
            have := Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
            nlinarith
        _ = (⌊z ^ 2⌋₊ : ℝ) * (2 * C₃ * (z ^ 2) ^ (1 / 4 : ℝ)) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ z ^ 2 * (2 * C₃ * (z ^ 2) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = 2 * C₃ * Q ^ (5 / 8 : ℝ) := by
            rw [hz2_eq, ← Real.rpow_mul (by linarith)]
            have hmul : Q ^ (1 / 2 : ℝ) * Q ^ ((1 / 2 : ℝ) * (1 / 4 : ℝ)) = Q ^ (5 / 8 : ℝ) := by
              rw [← Real.rpow_add (by linarith)]; norm_num
            rw [show Q ^ (1 / 2 : ℝ) * (2 * C₃ * Q ^ ((1 / 2 : ℝ) * (1 / 4 : ℝ))) =
              2 * C₃ * (Q ^ (1 / 2 : ℝ) * Q ^ ((1 / 2 : ℝ) * (1 / 4 : ℝ))) by ring, hmul]
    -- Combine main term `4 * Y / (φ(n) * log Q)` + `z` + `errSum`.
    have hlogz : Real.log z = Real.log Q / 4 := by
      dsimp only [z]; rw [Real.log_rpow (by linarith)]; ring
    have hmain : s.totalMass / s.truncatedSelbergSum z ≤
        4 * Y / ((n.totient : ℝ) * Real.log Q) := by
      have hG_pos : 0 < ((n.totient : ℝ) / (n : ℝ)) * Real.log z := by
        rw [hlogz]; positivity
      calc s.totalMass / s.truncatedSelbergSum z
          ≤ Q / (((n.totient : ℝ) / (n : ℝ)) * Real.log z) :=
            div_le_div_of_nonneg_left (by positivity) hG_pos hG_ge
        _ = 4 * Y / ((n.totient : ℝ) * Real.log Q) := by
            rw [hlogz]; dsimp only [Q]; field_simp [hn_pos.ne', htot_pos.ne', hlogYn_pos.ne']
    have hsmall_err : z + 2 * C₃ * Q ^ (5 / 8 : ℝ) ≤ 4 * Y / ((n.totient : ℝ) * Real.log Q) := by
      have hlog_le : Real.log Q ≤ 8 * Q ^ (1 / 8 : ℝ) := by
        have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ Q) (by norm_num : (0 : ℝ) < 1 / 8)
        linarith [show Q ^ (1 / 8 : ℝ) / (1 / 8) = 8 * Q ^ (1 / 8 : ℝ) by ring]
      have hQ18 : 16 * C₃ + 16 ≤ Q ^ (1 / 8 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hQ_pow.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
        have hexp : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
        rwa [hexp, Real.rpow_one] at h
      have hQ_sub : z + 2 * C₃ * Q ^ (5 / 8 : ℝ) ≤ (2 * C₃ + 1) * Q ^ (5 / 8 : ℝ) := by
        have hz_le : z ≤ Q ^ (5 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have hQ_div : (2 * C₃ + 1) * Q ^ (5 / 8 : ℝ) ≤ 4 * Q / Real.log Q := by
        rw [le_div_iff₀ hlogYn_pos]
        have h1 : (2 * C₃ + 1) * Q ^ (5 / 8 : ℝ) * Real.log Q ≤
            (2 * C₃ + 1) * Q ^ (5 / 8 : ℝ) * (8 * Q ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have h2 : (2 * C₃ + 1) * Q ^ (5 / 8 : ℝ) * (8 * Q ^ (1 / 8 : ℝ)) =
            (16 * C₃ + 8) * Q ^ (3 / 4 : ℝ) := by
          have hadd : Q ^ (5 / 8 : ℝ) * Q ^ (1 / 8 : ℝ) = Q ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          rw [show (2 * C₃ + 1) * Q ^ (5 / 8 : ℝ) * (8 * Q ^ (1 / 8 : ℝ)) =
            (16 * C₃ + 8) * (Q ^ (5 / 8 : ℝ) * Q ^ (1 / 8 : ℝ)) by ring, hadd]
        have h3 : (16 * C₃ + 8) * Q ^ (3 / 4 : ℝ) ≤ 4 * Q ^ (1 / 8 : ℝ) * Q ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h4 : Q ^ (1 / 8 : ℝ) * Q ^ (3 / 4 : ℝ) ≤ Q := by
          rw [← Real.rpow_add (by linarith)]
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 8 : ℝ) + 3 / 4 ≤
            1)).trans_eq
            (Real.rpow_one Q)
        nlinarith
      have hQ_tot : 4 * Q / Real.log Q ≤ 4 * Y / ((n.totient : ℝ) * Real.log Q) := by
        dsimp only [Q]
        rw [← mul_div_assoc, div_div]
        exact div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 4 * Y)
          (mul_pos htot_pos hlogYn_pos)
          (mul_le_mul_of_nonneg_right htot_le hlogYn_pos.le)
      exact hQ_sub.trans (hQ_div.trans hQ_tot)
    have h8_le : 8 * Y / ((n.totient : ℝ) * Real.log Q) ≤
        C_BT * Y / ((n.totient : ℝ) * Real.log Q) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (32 : ℝ) (4 * Real.log K₀ + 4)])
        (by linarith)
    have h44 : 4 * Y / ((n.totient : ℝ) * Real.log Q) +
        4 * Y / ((n.totient : ℝ) * Real.log Q) =
        8 * Y / ((n.totient : ℝ) * Real.log Q) := by ring
    linarith [hprime_le, hsieve, hmain, herr, hsmall_err, h8_le]


end Papers.arxiv_2202_07961

end
