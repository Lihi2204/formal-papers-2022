module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Spiga, "An explicit upper bound on
   the number of subgroups of a finite group", arXiv:2210.02972,
   https://arxiv.org/abs/2210.02972, DOI: https://doi.org/10.1016/j.jpaa.2022.107312. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02972.ProductBounds

import Mathlib.Tactic.Positivity

/-!
# Elimination of Exceptional Prime Powers (Corollary 3.9)

This module proves Corollary 3.9 and its sharper $3$-free companion from
Pablo Spiga, *An explicit upper bound on the number of subgroups of a finite group*
(`arXiv:2210.02972`), eliminating all eight finite exceptional prime-power ranges of Lemmas
3.3–3.8 via the weighted analytic product bounds of `ProductBounds`.

## Main declarations

- `Papers.arxiv_2210_02972.subgroupBoundS_le_or_main_or`: Corollary 3.9, showing
  that for $p^a \parallel |R|$ either $r S(p, a) \le p^{a \log_2(r) / 4}$, or $R$ already satisfies
  the main theorem bound, or $(p, a)$ lies in
  $(\{5, 7, 11, 13, 17\} \times \{1\}) \cup (\{3\} \times \{1, 2, 3\})
  \cup (\{2\} \times \mathbb{N})$.
- `Papers.arxiv_2210_02972.subgroupBoundS_le_or_three_free_or`: $3$-free strengthening of
  Corollary 3.9 with exponent $+ 0.9278$ when $3 \nmid |R|$.

## Source correspondence

- `main.tex`:
  - Section 3 (Corollary 3.9, lines 280–303):
    `subgroupBoundS_le_or_main_or`, plus $3$-free companion `subgroupBoundS_le_or_three_free_or`
    for Section 4 (lines 391–395).
-/

public section

namespace Papers.arxiv_2210_02972

/-! ### Divisibility lower bounds for subsets of `{3, 5, 7, 11, 13, 17, 19, 23}` -/

private lemma prod_primes_dvd_of_subset {r : ℕ} {s : Finset ℕ} (hs : s ⊆ r.primeFactors) :
    (∏ q ∈ s, q) ∣ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have ha_pf : a ∈ r.primeFactors := hs (Finset.mem_cons_self a s)
    have hs_pf : s ⊆ r.primeFactors := fun x hx ↦ hs (Finset.mem_cons_of_mem hx)
    have hcop : a.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha_pf)
        (Nat.prime_of_mem_primeFactors (hs_pf hq))).mpr fun h ↦ ha (h ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ha_pf) (ih hs_pf)

private lemma odd_prod_of_subset_odd_primes {s : Finset ℕ}
    (hs : s ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) : Odd (∏ q ∈ s, q) := by
  rw [Nat.odd_iff]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Nat.mul_mod]
    have ha_mem := hs (Finset.mem_cons_self a s)
    have ha_odd : a % 2 = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem; omega
    have hs_odd := ih (fun x hx ↦ hs (Finset.mem_cons_of_mem hx))
    rw [ha_odd, hs_odd]

private lemma prod_powersetCard_ge {U : Finset ℕ} {k B : ℕ}
    (hU : ∀ t ∈ U.powersetCard k, B ≤ ∏ q ∈ t, q)
    {s : Finset ℕ} (hs : s ⊆ U) (hcard : k ≤ s.card) (hpos : ∀ q ∈ s, 1 ≤ q) :
    B ≤ ∏ q ∈ s, q := by
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  have ht_mem : t ∈ U.powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨ht_sub.trans hs, ht_card⟩
  refine (hU t ht_mem).trans ?_
  have h1 : ∏ q ∈ t, q ≤ (∏ q ∈ t, q) * ∏ q ∈ s \ t, q :=
    Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq ↦ hpos q (Finset.mem_sdiff.mp hq).1)
  rwa [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ht_sub] at h1

private lemma prod_ge_105_of_card_ge_3 {s : Finset ℕ}
    (hs : s ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ)) (hc : 3 ≤ s.card) :
    105 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma prod_ge_1155_of_card_ge_4 {s : Finset ℕ}
    (hs : s ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ)) (hc : 4 ≤ s.card) :
    1155 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma prod_ge_15015_of_card_ge_5 {s : Finset ℕ}
    (hs : s ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ)) (hc : 5 ≤ s.card) :
    15015 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma prod_ge_385_of_card_ge_3 {s : Finset ℕ}
    (hs : s ⊆ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (hc : 3 ≤ s.card) :
    385 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma prod_ge_5005_of_card_ge_4 {s : Finset ℕ}
    (hs : s ⊆ ({5, 7, 11, 13, 17, 23} : Finset ℕ)) (hc : 4 ≤ s.card) :
    5005 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma prod_ge_231_of_card_ge_3_five_free {s : Finset ℕ}
    (hs : s ⊆ ({3, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (hc : 3 ≤ s.card) :
    231 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private lemma prod_ge_51051_of_card_ge_5_five_free {s : Finset ℕ}
    (hs : s ⊆ ({3, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (hc : 5 ≤ s.card) :
    51051 ≤ ∏ q ∈ s, q :=
  prod_powersetCard_ge (by decide) hs hc fun q hq ↦ by
    have := hs hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

/-! ### Analytic verification of the exception ranges -/

private lemma subgroupProdBound_le_of_card_le_3 {r d : ℕ} {ε : ℝ}
    (hr : 19 ≤ r) (hd : d ∣ r) (hodd : Odd d) (hd16 : 16 ≤ d)
    (h33 : 3 ^ 3 ∣ r → 68 ≤ r)
    (hcard : (oddBadPrimes r).card ≤ 3)
    (hε : ∑ q ∈ oddBadPrimes r, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε) :
    subgroupProdBound r ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hinv : (r : ℝ)⁻¹ ≤ 0.85 := by
    have hr19 : (19 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h2 : ∀ a, 1 ≤ a → d * 2 ^ a ≤ r →
      subgroupBoundS 2 a ≤ 0.85 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := fun a ha hda ↦
    subgroupBoundS_two_le_of_sixteen_mul_le ha
      ((Nat.mul_le_mul_right (2 ^ a) hd16).trans hda)
  refine (subgroupProdBound_le_oddBadPrimes (by norm_num) hr hd hodd hinv h2 h33).trans ?_
  have hpow2 : (2 : ℝ) ^ (oddBadPrimes r).card ≤ (2 : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by norm_num) hcard
  have hconst : 0.85 * (2 : ℝ) ^ (oddBadPrimes r).card ≤ 7.3722 := by
    have : 0.85 * (2 : ℝ) ^ 3 ≤ 7.3722 := by norm_num
    nlinarith
  exact mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
    (Real.rpow_nonneg (by linarith) _) (by norm_num)

private lemma subgroupProdBound_le_case_five_sq {r : ℕ} {ε : ℝ}
    (hr_pos : 0 < r) (hdvd : 5 ^ 2 ∣ r) (hcop : (5 : ℕ).Coprime (r / 5 ^ 2))
    (hdiv_le : r / 5 ^ 2 ≤ 16314)
    (h33 : 3 ^ 3 ∣ r → 68 ≤ r)
    (hsum_no5 : ∀ s : Finset ℕ, s ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) →
      (∀ q ∈ s, q ∣ r) → 5 ∉ s →
      ∑ q ∈ s, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε - (1 - Real.logb 2 (5 : ℝ) / 4)) :
    subgroupProdBound r ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) := by
  have hr25 : 25 ≤ r := Nat.le_of_dvd hr_pos hdvd
  have hr19 : 19 ≤ r := by omega
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  set I := oddBadPrimes r
  have h5_fac : r.factorization 5 = 2 := by
    have hge : 2 ≤ r.factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hr_pos.ne').mp hdvd
    by_contra hne
    have h3 : 3 ≤ r.factorization 5 := by omega
    obtain ⟨k, hk⟩ := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hr_pos.ne').mpr h3
    have hdiv5 : r / 5 ^ 2 = 5 * k := by
      have : r = 5 ^ 2 * (5 * k) := by linarith
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv5] at hcop
    have : 5 ∣ Nat.gcd 5 (5 * k) := Nat.dvd_gcd dvd_rfl (dvd_mul_right 5 k)
    rw [hcop.gcd_eq_one] at this
    omega
  have hinv16 : (r : ℝ)⁻¹ ≤ 0.85 := by
    have hr' : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr25
    rw [inv_le_comm₀ hr0 (by norm_num)]
    linarith
  have h2_16 : ∀ a, 1 ≤ a → 25 * 2 ^ a ≤ r →
      subgroupBoundS 2 a ≤ 0.85 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := fun a ha hda ↦
    subgroupBoundS_two_le_of_sixteen_mul_le ha
      ((Nat.mul_le_mul_right (2 ^ a) (by decide : 16 ≤ 25)).trans hda)
  have hI_sub : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
    oddBadPrimes_subset_small hr19 h33
  have hI_pf : I ⊆ r.primeFactors := oddBadPrimes_subset_primeFactors r
  rcases le_or_gt I.card 3 with hcard3 | hcard4
  · refine subgroupProdBound_le_of_card_le_3 hr19 hdvd (by decide) (by decide) h33 hcard3 ?_
    by_cases h5I : 5 ∈ I
    · rw [← Finset.add_sum_erase _ _ h5I]
      have hno5 := hsum_no5 (I.erase 5) ((Finset.erase_subset 5 I).trans hI_sub)
        (fun q hq ↦ Nat.dvd_of_mem_primeFactors (hI_pf (Finset.mem_of_mem_erase hq)))
        (Finset.notMem_erase 5 I)
      rw [Nat.cast_ofNat]
      linarith
    · have hno5 := hsum_no5 I hI_sub (fun q hq ↦ Nat.dvd_of_mem_primeFactors (hI_pf hq)) h5I
      have h5_hi := logb_two_prime_bounds.2.1.2
      linarith
  · let J := I.erase 5
    have hJ_sub : J ⊆ ({3, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      intro q hq
      have hq_ne : q ≠ 5 := (Finset.mem_erase.mp hq).1
      have hq_mem := hI_sub (Finset.mem_erase.mp hq).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢; omega
    have hJ_pf : J ⊆ r.primeFactors := (Finset.erase_subset 5 I).trans hI_pf
    have hJ_dvd : (∏ q ∈ J, q) ∣ r := prod_primes_dvd_of_subset hJ_pf
    have hcop_5J : (5 ^ 2).Coprime (∏ q ∈ J, q) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun q hq ↦ ?_)
      exact (Nat.coprime_primes (by decide) (Nat.prime_of_mem_primeFactors (hJ_pf hq))).mpr
        (Finset.mem_erase.mp hq).1.symm
    have h25J_dvd : 25 * (∏ q ∈ J, q) ∣ r := hcop_5J.mul_dvd_of_dvd_of_dvd hdvd hJ_dvd
    have hJ_le_div : ∏ q ∈ J, q ≤ r / 25 := by
      have hle : 25 * (∏ q ∈ J, q) ≤ r := Nat.le_of_dvd hr_pos h25J_dvd
      omega
    have hJ_card3 : 3 ≤ J.card := by
      dsimp [J]
      by_cases h5I : 5 ∈ I
      · rw [Finset.card_erase_of_mem h5I]; omega
      · rw [Finset.erase_eq_of_notMem h5I]; omega
    have hJ_card4 : J.card ≤ 4 := by
      by_contra h5
      have h51051 := prod_ge_51051_of_card_ge_5_five_free hJ_sub (by omega)
      omega
    have hr_ge_5775 : 5775 ≤ r := by
      have h231 := prod_ge_231_of_card_ge_3_five_free hJ_sub hJ_card3
      have hle : 25 * (∏ q ∈ J, q) ≤ r := Nat.le_of_dvd hr_pos h25J_dvd
      omega
    by_cases h5I : 5 ∈ I
    · -- Use weighted bound with w 5 = 0.1 and w q = 2 for q ≠ 5
      let w : ℕ → ℝ := fun q ↦ if q = 5 then 0.1 else 2
      have h5_tight :
          (r : ℝ) * subgroupBoundS 5 (r.factorization 5) ≤
            0.1 * (r : ℝ) ^ (1 - Real.logb 2 ((5 : ℕ) : ℝ) / 4) *
              ((5 : ℕ) : ℝ) ^ ((r.factorization 5 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
        have hfactor_5 : (r : ℝ) * subgroupBoundS 5 (r.factorization 5) =
            8 * (r : ℝ) ^ (1 - Real.logb 2 (5 : ℝ) / 2) *
              (5 : ℝ) ^ ((r.factorization 5 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) := by
          rw [h5_fac, subgroupBoundS_two, Nat.cast_ofNat, Nat.cast_ofNat]
          have hcomm : (5 : ℝ) ^ ((2 : ℝ) * (Real.logb 2 (r : ℝ) / 4)) =
              (r : ℝ) ^ (Real.logb 2 (5 : ℝ) / 2) := by
            have h1 : (2 : ℝ) * (Real.logb 2 (r : ℝ) / 4) =
                (1 / 2) * Real.logb 2 (r : ℝ) := by ring
            have h2 : Real.logb 2 (5 : ℝ) / 2 = (1 / 2) * Real.logb 2 (5 : ℝ) := by ring
            rw [h1, h2, rpow_logb_comm (by norm_num) hr0]
          rw [hcomm, mul_assoc, ← Real.rpow_add hr0]
          have hexp : 1 - Real.logb 2 (5 : ℝ) / 2 + Real.logb 2 (5 : ℝ) / 2 = 1 := by ring
          rw [hexp, Real.rpow_one]; ring
        rw [Nat.cast_ofNat, hfactor_5]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hlog5 : 2.32192 < Real.logb 2 5 := logb_two_prime_bounds.2.1.1
        have hr_pow : (80 : ℝ) ≤ (r : ℝ) ^ (Real.logb 2 (5 : ℝ) / 4) := by
          have hr4096 : (4096 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4096 ≤ r)
          have h80 : (80 : ℝ) ≤ (2 : ℝ) ^ (6.5 : ℝ) := by
            have hsq : (80 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (6.5 : ℝ)) ^ 2 := by
              conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.rpow_nonneg (by norm_num) _) hsq
          calc (80 : ℝ)
              ≤ (2 : ℝ) ^ (6.5 : ℝ) := h80
            _ ≤ (2 : ℝ) ^ ((12 : ℝ) * ((2.32192 : ℝ) / 4)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (12 : ℕ)) ^ ((2.32192 : ℝ) / 4) := by
                rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (r : ℝ) ^ ((2.32192 : ℝ) / 4) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                norm_num at hr4096 ⊢; linarith
            _ ≤ (r : ℝ) ^ (Real.logb 2 (5 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r))
                  (by linarith)
        have hpos_r : 0 < (r : ℝ) ^ (1 - Real.logb 2 (5 : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
        have hmul_eq : (r : ℝ) ^ (1 - Real.logb 2 (5 : ℝ) / 4) =
            (r : ℝ) ^ (1 - Real.logb 2 (5 : ℝ) / 2) * (r : ℝ) ^ (Real.logb 2 (5 : ℝ) / 4) := by
          rw [← Real.rpow_add hr0]; congr 1; ring
        rw [hmul_eq]; nlinarith
      have hprod_w : ∏ q ∈ I, w q = 0.1 * (2 : ℝ) ^ J.card := by
        rw [← Finset.mul_prod_erase I w h5I]
        have h5w : w 5 = 0.1 := by simp [w]
        have hJw : ∏ q ∈ J, w q = (2 : ℝ) ^ J.card := by
          calc ∏ q ∈ J, w q = ∏ _q ∈ J, (2 : ℝ) :=
                Finset.prod_congr rfl fun q hq ↦ by simp [w, (Finset.mem_erase.mp hq).1]
            _ = (2 : ℝ) ^ J.card := Finset.prod_const _
        rw [h5w, hJw]
      have hmain := subgroupProdBound_le_oddBadPrimes_weighted (w := w) (by norm_num) hr19 hdvd
        (by decide) hinv16 h2_16
        (fun q _ ↦ by dsimp [w]; split_ifs <;> norm_num)
        (fun q hq ↦ by
          by_cases hq5 : q = 5
          · subst hq5; simpa [w] using h5_tight
          · simpa [w, hq5] using oddBadPrimes_factor_le_two hr19 h33 hq)
      rw [hprod_w] at hmain
      have hsum_I : ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε := by
        rw [← Finset.add_sum_erase _ _ h5I]
        have hno5 := hsum_no5 J ((Finset.erase_subset 5 I).trans hI_sub)
          (fun q hq ↦ Nat.dvd_of_mem_primeFactors (hJ_pf hq)) (Finset.notMem_erase 5 I)
        rw [Nat.cast_ofNat]; linarith
      refine hmain.trans ?_
      have hpow2 : (2 : ℝ) ^ J.card ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hJ_card4
      have hconst : 0.85 * (0.1 * (2 : ℝ) ^ J.card) ≤ 7.3722 := by nlinarith
      exact mul_le_mul hconst
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r)) (by linarith))
        (Real.rpow_nonneg hr0.le _) (by norm_num)
    · have hIJ : I = J := (Finset.erase_eq_of_notMem h5I).symm
      have hI_card4 : I.card ≤ 4 := by rwa [hIJ]
      have hno5 := hsum_no5 I hI_sub (fun q hq ↦ Nat.dvd_of_mem_primeFactors (hI_pf hq)) h5I
      have hlog5_hi : Real.logb 2 5 < 2.32194 := logb_two_prime_bounds.2.1.2
      have hdef : ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε - 0.41 := by linarith
      have hmain := subgroupProdBound_le_oddBadPrimes (by norm_num) hr19 hdvd (by decide)
        hinv16 h2_16 h33
      refine hmain.trans ?_
      have hpow2 : (2 : ℝ) ^ I.card ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) hI_card4
      have hr4096 : (4096 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4096 ≤ r)
      have hrpow_dec : (r : ℝ) ^ (-0.41 : ℝ) ≤ 0.25 := by
        have hpos_r : (4 : ℝ) ≤ (4096 : ℝ) ^ (0.41 : ℝ) := by
          calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((12 : ℝ) * 0.41) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (12 : ℕ)) ^ (0.41 : ℝ) := by
                rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)]; norm_num
            _ = (4096 : ℝ) ^ (0.41 : ℝ) := by norm_num
        have hpos_r' : (4 : ℝ) ≤ (r : ℝ) ^ (0.41 : ℝ) :=
          hpos_r.trans (Real.rpow_le_rpow (by norm_num) hr4096 (by norm_num))
        rw [Real.rpow_neg hr0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hr0 _) (by norm_num)]
        linarith
      calc 0.85 * (2 : ℝ) ^ I.card *
              (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4))
          ≤ 0.85 * (2 : ℝ) ^ 4 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + (ε - 0.41)) :=
            mul_le_mul (by nlinarith)
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
              (Real.rpow_nonneg hr0.le _) (by positivity)
        _ = (0.85 * (2 : ℝ) ^ 4 * (r : ℝ) ^ (-0.41 : ℝ)) *
              (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) := by
            have hexp : Real.logb 2 (r : ℝ) / 4 + (ε - 0.41) =
                (Real.logb 2 (r : ℝ) / 4 + ε) + (-0.41 : ℝ) := by ring
            rw [hexp, Real.rpow_add hr0]; ring
        _ ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hr0.le _)

private lemma subgroupProdBound_le_case_19 {r : ℕ} {ε : ℝ}
    (hr_pos : 0 < r) (hdvd : 19 ∣ r) (h33 : 3 ^ 3 ∣ r → 68 ≤ r)
    (hsum_all : ∀ I : Finset ℕ, I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) →
      (∀ q ∈ I, q ∣ r) → ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε)
    (hcard4_case : ∀ I : Finset ℕ, I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) →
      (∀ q ∈ I, q ∣ r) → I.card = 4 → 19 ∈ I →
      ∃ δ : ℝ, 0 < δ ∧
        ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε - δ ∧ (r : ℝ) ^ (-δ) ≤ 0.5)
    (hcard5_16384 : ∀ I : Finset ℕ, I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) →
      (∀ q ∈ I, q ∣ r) → 5 ≤ I.card → 16384 ≤ ∏ q ∈ I, q ∧ I.card ≤ 5) :
    subgroupProdBound r ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) := by
  have hr19 : 19 ≤ r := Nat.le_of_dvd hr_pos hdvd
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hinv16 : (r : ℝ)⁻¹ ≤ 0.85 := by
    have hr' : (19 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr19
    rw [inv_le_comm₀ hr0 (by norm_num)]
    linarith
  have h2_16 : ∀ a, 1 ≤ a → 19 * 2 ^ a ≤ r →
      subgroupBoundS 2 a ≤ 0.85 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) := fun a ha hda ↦
    subgroupBoundS_two_le_of_sixteen_mul_le ha
      ((Nat.mul_le_mul_right (2 ^ a) (by decide : 16 ≤ 19)).trans hda)
  set I := oddBadPrimes r
  have hI_sub : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
    oddBadPrimes_subset_small hr19 h33
  have hI_pf : I ⊆ r.primeFactors := oddBadPrimes_subset_primeFactors r
  have hI_dvd : ∀ q ∈ I, q ∣ r := fun q hq ↦ Nat.dvd_of_mem_primeFactors (hI_pf hq)
  rcases le_or_gt I.card 3 with hcard3 | hcard4
  · exact subgroupProdBound_le_of_card_le_3 hr19 hdvd (by decide) (by decide) h33 hcard3
      (hsum_all I hI_sub hI_dvd)
  · rcases eq_or_lt_of_le (by omega : 4 ≤ I.card) with hcard_eq4 | hcard5
    · by_cases h19I : 19 ∈ I
      · obtain ⟨δ, _, hsum_le, hdec⟩ := hcard4_case I hI_sub hI_dvd hcard_eq4.symm h19I
        have hbase := subgroupProdBound_le_oddBadPrimes (by norm_num) hr19 hdvd (by decide)
          hinv16 h2_16 h33
        refine hbase.trans ?_
        rw [← hcard_eq4]
        calc 0.85 * (2 : ℝ) ^ 4 *
                (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4))
            ≤ 0.85 * (2 : ℝ) ^ 4 *
                (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + (ε - δ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r))
                  (by linarith)) (by positivity)
          _ = (0.85 * (2 : ℝ) ^ 4 * (r : ℝ) ^ (-δ)) *
                (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) := by
              have hexp : Real.logb 2 (r : ℝ) / 4 + (ε - δ) =
                  (Real.logb 2 (r : ℝ) / 4 + ε) + (-δ) := by ring
              rw [hexp, Real.rpow_add hr0]; ring
          _ ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hr0.le _)
      · have hI_no19 : I ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ) := by
          intro q hq
          have hq_mem := hI_sub hq
          have hq19 : q ≠ 19 := fun h ↦ h19I (h ▸ hq)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢; omega
        have h1155 := prod_ge_1155_of_card_ge_4 hI_no19 (by omega)
        have hcop19 : (19 : ℕ).Coprime (∏ q ∈ I, q) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          exact (Nat.coprime_primes (by decide) (Nat.prime_of_mem_primeFactors (hI_pf hq))).mpr
            fun h ↦ h19I (h ▸ hq)
        let d := 19 * ∏ q ∈ I, q
        have hd_dvd : d ∣ r := hcop19.mul_dvd_of_dvd_of_dvd hdvd (prod_primes_dvd_of_subset hI_pf)
        have hd_odd : Odd d := Odd.mul (by decide) (odd_prod_of_subset_odd_primes hI_sub)
        have hd_ge : 16384 ≤ d := by omega
        have hr_ge : 16384 ≤ r := hd_ge.trans (Nat.le_of_dvd hr_pos hd_dvd)
        have hinv14 : (r : ℝ)⁻¹ ≤ 0.15 := by
          have hr' : (16384 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
          rw [inv_le_comm₀ hr0 (by norm_num)]; linarith
        have h2_14 : ∀ a, 1 ≤ a → d * 2 ^ a ≤ r →
            subgroupBoundS 2 a ≤ 0.15 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) :=
          fun a ha hda ↦ subgroupBoundS_two_le_of_pow_fourteen_mul_le ha
            ((Nat.mul_le_mul_right (2 ^ a) hd_ge).trans hda)
        refine (subgroupProdBound_le_oddBadPrimes (by norm_num) hr19 hd_dvd hd_odd
          hinv14 h2_14 h33).trans ?_
        rw [← hcard_eq4]
        exact mul_le_mul (by norm_num)
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r))
            (by linarith [hsum_all I hI_sub hI_dvd]))
          (Real.rpow_nonneg hr0.le _) (by norm_num)
    · obtain ⟨hd_ge, hI_le5⟩ := hcard5_16384 I hI_sub hI_dvd hcard5
      let d := ∏ q ∈ I, q
      have hd_dvd : d ∣ r := prod_primes_dvd_of_subset hI_pf
      have hd_odd : Odd d := odd_prod_of_subset_odd_primes hI_sub
      have hr_ge : 16384 ≤ r := hd_ge.trans (Nat.le_of_dvd hr_pos hd_dvd)
      have hinv14 : (r : ℝ)⁻¹ ≤ 0.15 := by
        have hr' : (16384 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
        rw [inv_le_comm₀ hr0 (by norm_num)]; linarith
      have h2_14 : ∀ a, 1 ≤ a → d * 2 ^ a ≤ r →
          subgroupBoundS 2 a ≤ 0.15 * (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) :=
        fun a ha hda ↦ subgroupBoundS_two_le_of_pow_fourteen_mul_le ha
          ((Nat.mul_le_mul_right (2 ^ a) hd_ge).trans hda)
      refine (subgroupProdBound_le_oddBadPrimes (by norm_num) hr19 hd_dvd hd_odd
        hinv14 h2_14 h33).trans ?_
      have hpow2 : (2 : ℝ) ^ I.card ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hI_le5
      have hconst : 0.15 * (2 : ℝ) ^ I.card ≤ 7.3722 := by
        have : 0.15 * (2 : ℝ) ^ 5 ≤ 7.3722 := by norm_num
        nlinarith
      exact mul_le_mul hconst
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ r))
          (by linarith [hsum_all I hI_sub hI_dvd]))
        (Real.rpow_nonneg hr0.le _) (by norm_num)

private lemma subgroupProdBound_le_small_div_case {r p a M : ℕ} {ε : ℝ}
    (hp : p.Prime) (hp_odd : Odd p) (hpa19 : 19 ≤ p ^ a)
    (hr_pos : 0 < r) (hdvd : p ^ a ∣ r)
    (hdiv_le : r / p ^ a ≤ M) (hM : M < 105 ∨ (p = 3 ∧ M < 385))
    (h33 : 3 ^ 3 ∣ r → 68 ≤ r)
    (hsum : ∀ I : Finset ℕ, I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) →
      (∀ q ∈ I, q ∣ r) → ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ ε) :
    subgroupProdBound r ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + ε) := by
  have hr19 : 19 ≤ r := hpa19.trans (Nat.le_of_dvd hr_pos hdvd)
  set I := oddBadPrimes r
  have hI_sub : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
    oddBadPrimes_subset_small hr19 h33
  have hI_pf : I ⊆ r.primeFactors := oddBadPrimes_subset_primeFactors r
  have hI_dvd : ∀ q ∈ I, q ∣ r := fun q hq ↦ Nat.dvd_of_mem_primeFactors (hI_pf hq)
  have hcard3 : I.card ≤ 3 := by
    by_contra hgt3
    let J := I.erase p
    have hJ_card3 : 3 ≤ J.card := by
      dsimp [J]
      by_cases hpI : p ∈ I
      · rw [Finset.card_erase_of_mem hpI]; omega
      · rw [Finset.erase_eq_of_notMem hpI]; omega
    have hJ_pf : J ⊆ r.primeFactors := (Finset.erase_subset p I).trans hI_pf
    have hcop_pJ : (p ^ a).Coprime (∏ q ∈ J, q) := by
      refine Nat.Coprime.pow_left a (Nat.Coprime.prod_right fun q hq ↦ ?_)
      exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors (hJ_pf hq))).mpr
        (Finset.mem_erase.mp hq).1.symm
    have hmul_le : p ^ a * (∏ q ∈ J, q) ≤ r :=
      Nat.le_of_dvd hr_pos (hcop_pJ.mul_dvd_of_dvd_of_dvd hdvd (prod_primes_dvd_of_subset hJ_pf))
    have hJ_le_M : ∏ q ∈ J, q ≤ M := by
      have hle : ∏ q ∈ J, q ≤ r / p ^ a := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < p ^ a), mul_comm]
        exact hmul_le
      exact hle.trans hdiv_le
    rcases hM with hM105 | ⟨rfl, hM385⟩
    · have hJ_sub8 : J ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
        (Finset.erase_subset p I).trans hI_sub
      have hJ_ge : 105 ≤ ∏ q ∈ J, q :=
        prod_powersetCard_ge (by decide) hJ_sub8 hJ_card3 fun q hq ↦ by
          have := hJ_sub8 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      omega
    · have hJ_sub7 : J ⊆ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
        intro q hq
        have hq3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
        have hq_mem := hI_sub (Finset.mem_erase.mp hq).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢; omega
      have hJ_ge := prod_ge_385_of_card_ge_3 hJ_sub7 hJ_card3
      omega
  exact subgroupProdBound_le_of_card_le_3 hr19 hdvd hp_odd.pow (by omega) h33 hcard3
    (hsum I hI_sub hI_dvd)

private lemma not_three_cube_dvd_or_ge_68 {p a r : ℕ} (hr : 0 < r) (hp3 : p ≠ 3)
    (hp : p.Prime) (hdvd : p ^ a ∣ r) (hpa19 : 19 ≤ p ^ a) :
    3 ^ 3 ∣ r → 68 ≤ r := by
  intro h27
  have hcop : (3 ^ 3).Coprime (p ^ a) :=
    ((Nat.coprime_primes (by decide) hp).mpr hp3.symm).pow 3 a
  have hmul : 27 * p ^ a ≤ r := Nat.le_of_dvd hr (hcop.mul_dvd_of_dvd_of_dvd h27 hdvd)
  omega

private lemma rpow_neg_le_half_of_1995 {r : ℕ} (hr : 1995 ≤ r) :
    (r : ℝ) ^ (-0.27 : ℝ) ≤ 0.5 := by
  have hr1024 : (1024 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1024 ≤ r)
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have h2le : (2 : ℝ) ≤ (r : ℝ) ^ (0.27 : ℝ) := by
    calc (2 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((10 : ℝ) * 0.27) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (10 : ℕ)) ^ (0.27 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (r : ℝ) ^ (0.27 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          norm_num at hr1024 ⊢; linarith
  rw [Real.rpow_neg hr0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hr0 _) (by norm_num)]
  linarith

private lemma rpow_neg_le_half_of_7315 {r : ℕ} (hr : 7315 ≤ r) :
    (r : ℝ) ^ (-0.136 : ℝ) ≤ 0.5 := by
  have hr4096 : (4096 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4096 ≤ r)
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have h2le : (2 : ℝ) ≤ (r : ℝ) ^ (0.136 : ℝ) := by
    calc (2 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((12 : ℝ) * 0.136) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (12 : ℕ)) ^ (0.136 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (r : ℝ) ^ (0.136 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          norm_num at hr4096 ⊢; linarith
  rw [Real.rpow_neg hr0.le, inv_le_comm₀ (Real.rpow_pos_of_pos hr0 _) (by norm_num)]
  linarith

private lemma subset_primeFactors_of_small {r : ℕ} {I : Finset ℕ} (hr : 0 < r)
    (hI : I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) (hI_dvd : ∀ q ∈ I, q ∣ r) :
    I ⊆ r.primeFactors := by
  intro q hq
  refine Nat.mem_primeFactors.mpr ⟨?_, hI_dvd q hq, hr.ne'⟩
  have hqm := hI hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
  rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Corollary 3.9 and its $3$-free strengthening -/

/-- Let $R$ be a finite group of order $r$ divisible by $p^a$ with $p$ prime, $a \ge 1$, and
$\gcd(r / p^a, p) = 1$. Then either $r S(p, a) \le p^{a \log_2(r) / 4}$, or
$|\mathrm{Sub}(R)| \le 7.3722 \, r^{\log_2(r) / 4 + 1.5315}$, or $(p, a)$ satisfies one of the
three remaining small-prime cases: $p \in \{5, 7, 11, 13, 17\}$ with $a = 1$, $p = 3$ with
$a \le 3$, or $p = 2$. -/
theorem subgroupBoundS_le_or_main_or {R : Type*} [Group R] [Finite R] {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hdvd : p ^ a ∣ Nat.card R)
    (hcop : (Nat.card R / p ^ a).Coprime p) :
    (Nat.card R : ℝ) * subgroupBoundS p a ≤
        (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (Nat.card R : ℝ) / 4) ∨
      (Nat.card (Subgroup R) : ℝ) ≤
        7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 1.5315) ∨
      (p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) ∧ a = 1) ∨
      (p = 3 ∧ a ≤ 3) ∨
      p = 2 := by
  set r := Nat.card R
  have hr : 0 < r := Nat.card_pos
  have hcls := factor_le_or_small_prime hp ha hr hdvd hcop.symm
  have hmain_of_prod :
      subgroupProdBound r ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1.5315) →
      (Nat.card (Subgroup R) : ℝ) ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 1.5315) :=
    fun h ↦ natCard_subgroup_le_subgroupProdBound.trans h
  rcases hcls with hle | h2 | h3 | h517 | ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ |
      ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ |
      ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, ha6, hr_mem⟩
  · exact Or.inl hle
  · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inl h517))
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 23) (a := 1) (M := 8)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inl (by decide))
      (not_three_cube_dvd_or_ge_68 hr (by decide) (by decide) hdvd (by decide))
      (fun I hI _ ↦ sum_weight_le_15315 hI)
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    refine subgroupProdBound_le_case_19 hr (by simpa using hdvd)
      (not_three_cube_dvd_or_ge_68 hr (by decide) (by decide) hdvd (by decide))
      (fun I hI _ ↦ sum_weight_le_15315 hI)
      (fun I hI hI_dvd hcard4 h19I ↦ ?_)
      (fun I hI hI_dvd hcard5 ↦ ?_)
    · refine ⟨0.27, by norm_num, sum_weight_le_of_missing_two hI h19I hcard4, ?_⟩
      have hJ_sub : I.erase 19 ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ) := by
        intro q hq
        have hq19 := (Finset.mem_erase.mp hq).1
        have hqm := hI (Finset.mem_erase.mp hq).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢; omega
      have h105 := prod_ge_105_of_card_ge_3 hJ_sub (by rw [Finset.card_erase_of_mem h19I, hcard4])
      have hI_le_r : ∏ q ∈ I, q ≤ r :=
        Nat.le_of_dvd hr (prod_primes_dvd_of_subset (subset_primeFactors_of_small hr hI hI_dvd))
      rw [← Finset.mul_prod_erase I _ h19I] at hI_le_r
      exact rpow_neg_le_half_of_1995 (by omega)
    · have hI_pf := subset_primeFactors_of_small hr hI hI_dvd
      have hI_le_r : ∏ q ∈ I, q ≤ r := Nat.le_of_dvd hr (prod_primes_dvd_of_subset hI_pf)
      by_cases h19I : 19 ∈ I
      · have hJ_sub : I.erase 19 ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ) := by
          intro q hq
          have hq19 := (Finset.mem_erase.mp hq).1
          have hqm := hI (Finset.mem_erase.mp hq).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢; omega
        have h1155 := prod_ge_1155_of_card_ge_4 hJ_sub
          (by rw [Finset.card_erase_of_mem h19I]; omega)
        have hcard5_le : I.card ≤ 5 := by
          by_contra h6
          have h15015 := prod_ge_15015_of_card_ge_5 hJ_sub
            (by rw [Finset.card_erase_of_mem h19I]; omega)
          rw [← Finset.mul_prod_erase I _ h19I] at hI_le_r
          omega
        rw [← Finset.mul_prod_erase I _ h19I]
        exact ⟨by omega, hcard5_le⟩
      · exfalso
        have hI_no19 : I ⊆ ({3, 5, 7, 11, 13, 17, 23} : Finset ℕ) := by
          intro q hq
          have hqm := hI hq
          have hq19 : q ≠ 19 := fun h ↦ h19I (h ▸ hq)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢; omega
        have h15015 := prod_ge_15015_of_card_ge_5 hI_no19 hcard5
        have hcop19 : (19 : ℕ).Coprime (∏ q ∈ I, q) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          exact (Nat.coprime_primes (by decide) (Nat.prime_of_mem_primeFactors (hI_pf hq))).mpr
            fun h ↦ h19I (h ▸ hq)
        have hle : 19 * ∏ q ∈ I, q ≤ r :=
          Nat.le_of_dvd hr (hcop19.mul_dvd_of_dvd_of_dvd (by simpa using hdvd)
            (prod_primes_dvd_of_subset hI_pf))
        omega
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 7) (a := 2) (M := 6)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inl (by decide))
      (not_three_cube_dvd_or_ge_68 hr (by decide) (by decide) hdvd (by decide))
      (fun I hI _ ↦ sum_weight_le_15315 hI)
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    refine subgroupProdBound_le_case_five_sq hr hdvd hcop.symm hdiv
      (not_three_cube_dvd_or_ge_68 hr (by decide) (by decide) hdvd (by decide)) ?_
    intro s hs _ h5s
    have h1 := sum_weight_le_15315 (I := insert 5 s) (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · decide
      · exact hs hqs)
    rw [Finset.sum_insert h5s, Nat.cast_ofNat] at h1
    linarith
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 5) (a := 3) (M := 2)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inl (by decide))
      (not_three_cube_dvd_or_ge_68 hr (by decide) (by decide) hdvd (by decide))
      (fun I hI _ ↦ sum_weight_le_15315 hI)
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 3) (a := 4) (M := 116)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inr ⟨rfl, by decide⟩)
      (fun _ ↦ (by decide : 68 ≤ 81).trans (Nat.le_of_dvd hr hdvd))
      (fun I hI _ ↦ sum_weight_le_15315 hI)
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 3) (a := 5) (M := 11)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inr ⟨rfl, by decide⟩)
      (fun _ ↦ (by decide : 68 ≤ 243).trans (Nat.le_of_dvd hr hdvd))
      (fun I hI _ ↦ sum_weight_le_15315 hI)
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    have h729 : 729 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) ha6
    have hr_le : r ≤ 2916 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem; omega
    have hdiv4 : r / 3 ^ a ≤ 4 := Nat.div_le_of_le_mul (by nlinarith)
    exact subgroupProdBound_le_small_div_case (p := 3) (a := a) (M := 4)
      (by decide) (by decide) (by omega) hr hdvd hdiv4 (Or.inr ⟨rfl, by decide⟩)
      (fun _ ↦ (by omega : 68 ≤ 3 ^ a).trans (Nat.le_of_dvd hr hdvd))
      (fun I hI _ ↦ sum_weight_le_15315 hI)

/-- Let $R$ be a finite group whose order $r$ is not divisible by $3$, and let $p^a \parallel r$
with $p$ prime and $a \ge 1$. Then either $r S(p, a) \le p^{a \log_2(r) / 4}$, or
$|\mathrm{Sub}(R)| \le 7.3722 \, r^{\log_2(r) / 4 + 0.9278}$, or
$(p \in \{5, 7, 11, 13, 17\} \wedge a = 1)$, or $p = 2$. -/
theorem subgroupBoundS_le_or_three_free_or {R : Type*} [Group R] [Finite R] {p a : ℕ}
    (h3 : ¬ 3 ∣ Nat.card R) (hp : p.Prime) (ha : 1 ≤ a) (hdvd : p ^ a ∣ Nat.card R)
    (hcop : (Nat.card R / p ^ a).Coprime p) :
    (Nat.card R : ℝ) * subgroupBoundS p a ≤
        (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (Nat.card R : ℝ) / 4) ∨
      (Nat.card (Subgroup R) : ℝ) ≤
        7.3722 * (Nat.card R : ℝ) ^ (Real.logb 2 (Nat.card R : ℝ) / 4 + 0.9278) ∨
      (p ∈ ({5, 7, 11, 13, 17} : Finset ℕ) ∧ a = 1) ∨
      p = 2 := by
  set r := Nat.card R
  have hr : 0 < r := Nat.card_pos
  have ha0 : a ≠ 0 := by omega
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    exact h3 ((dvd_pow_self 3 ha0).trans hdvd)
  have h33 : 3 ^ 3 ∣ r → 68 ≤ r := fun h27 ↦
    absurd ((by decide : 3 ∣ 3 ^ 3).trans h27) h3
  have hsum_3free : ∀ I : Finset ℕ, I ⊆ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) →
      (∀ q ∈ I, q ∣ r) → ∑ q ∈ I, (1 - Real.logb 2 (q : ℝ) / 4) ≤ 0.9278 :=
    fun I hI hI_dvd ↦ sum_weight_le_09278 hI (fun h3I ↦ h3 (hI_dvd 3 h3I))
  have hmain_of_prod :
      subgroupProdBound r ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 0.9278) →
      (Nat.card (Subgroup R) : ℝ) ≤ 7.3722 * (r : ℝ) ^ (Real.logb 2 (r : ℝ) / 4 + 0.9278) :=
    fun h ↦ natCard_subgroup_le_subgroupProdBound.trans h
  have hcls := factor_le_or_small_prime hp ha hr hdvd hcop.symm
  rcases hcls with hle | h2 | ⟨h3p, -⟩ | h517 | ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ |
      ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ | ⟨rfl, rfl, _, hdiv⟩ | ⟨h3p, -⟩ |
      ⟨h3p, -⟩ | ⟨h3p, -⟩
  · exact Or.inl hle
  · exact Or.inr (Or.inr (Or.inr h2))
  · exact absurd h3p hp_ne3
  · exact Or.inr (Or.inr (Or.inl h517))
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 23) (a := 1) (M := 8)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inl (by decide))
      h33 hsum_3free
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    refine subgroupProdBound_le_case_19 hr (by simpa using hdvd) h33 hsum_3free
      (fun I hI hI_dvd hcard4 h19I ↦ ?_)
      (fun I hI hI_dvd hcard5 ↦ ?_)
    · have h3notI : 3 ∉ I := fun h3I ↦ h3 (hI_dvd 3 h3I)
      refine ⟨0.136, by norm_num,
        sum_weight_le_of_missing_one_three_free hI h3notI h19I hcard4, ?_⟩
      have hJ_sub : I.erase 19 ⊆ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
        intro q hq
        have hqm := hI (Finset.mem_erase.mp hq).2
        have hq3 : q ≠ 3 := fun h ↦ h3notI (h ▸ Finset.mem_of_mem_erase hq)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢; omega
      have h385 := prod_ge_385_of_card_ge_3 hJ_sub (by rw [Finset.card_erase_of_mem h19I, hcard4])
      have hI_le_r : ∏ q ∈ I, q ≤ r :=
        Nat.le_of_dvd hr (prod_primes_dvd_of_subset (subset_primeFactors_of_small hr hI hI_dvd))
      rw [← Finset.mul_prod_erase I _ h19I] at hI_le_r
      exact rpow_neg_le_half_of_7315 (by omega)
    · exfalso
      have hI_pf := subset_primeFactors_of_small hr hI hI_dvd
      have hI_le_r : ∏ q ∈ I, q ≤ r := Nat.le_of_dvd hr (prod_primes_dvd_of_subset hI_pf)
      by_cases h19I : 19 ∈ I
      · have hJ_sub : I.erase 19 ⊆ ({5, 7, 11, 13, 17, 23} : Finset ℕ) := by
          intro q hq
          have hq19 := (Finset.mem_erase.mp hq).1
          have hqm := hI (Finset.mem_erase.mp hq).2
          have hq3 : q ≠ 3 := fun h ↦ h3 (h ▸ hI_dvd q (Finset.mem_of_mem_erase hq))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢; omega
        have h5005 := prod_ge_5005_of_card_ge_4 hJ_sub
          (by rw [Finset.card_erase_of_mem h19I]; omega)
        rw [← Finset.mul_prod_erase I _ h19I] at hI_le_r
        omega
      · have hI_no3_19 : I ⊆ ({5, 7, 11, 13, 17, 23} : Finset ℕ) := by
          intro q hq
          have hqm := hI hq
          have hq19 : q ≠ 19 := fun h ↦ h19I (h ▸ hq)
          have hq3 : q ≠ 3 := fun h ↦ h3 (h ▸ hI_dvd q hq)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢; omega
        have h5005 := prod_ge_5005_of_card_ge_4 hI_no3_19 (by omega)
        have hcop19 : (19 : ℕ).Coprime (∏ q ∈ I, q) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          exact (Nat.coprime_primes (by decide) (Nat.prime_of_mem_primeFactors (hI_pf hq))).mpr
            fun h ↦ h19I (h ▸ hq)
        have hle : 19 * ∏ q ∈ I, q ≤ r :=
          Nat.le_of_dvd hr (hcop19.mul_dvd_of_dvd_of_dvd (by simpa using hdvd)
            (prod_primes_dvd_of_subset hI_pf))
        omega
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 7) (a := 2) (M := 6)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inl (by decide))
      h33 hsum_3free
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    refine subgroupProdBound_le_case_five_sq hr hdvd hcop.symm hdiv h33 ?_
    intro s hs hs_dvd h5s
    have h3not : 3 ∉ insert 5 s := by
      intro h3m
      rcases Finset.mem_insert.mp h3m with h | h3s
      · omega
      · exact h3 (hs_dvd 3 h3s)
    have h1 := sum_weight_le_09278 (I := insert 5 s) (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · decide
      · exact hs hqs) h3not
    rw [Finset.sum_insert h5s, Nat.cast_ofNat] at h1
    linarith
  · refine Or.inr (Or.inl (hmain_of_prod ?_))
    exact subgroupProdBound_le_small_div_case (p := 5) (a := 3) (M := 2)
      (by decide) (by decide) (by decide) hr hdvd (by simpa using hdiv) (Or.inl (by decide))
      h33 hsum_3free
  · exact absurd h3p hp_ne3
  · exact absurd h3p hp_ne3
  · exact absurd h3p hp_ne3

end Papers.arxiv_2210_02972
