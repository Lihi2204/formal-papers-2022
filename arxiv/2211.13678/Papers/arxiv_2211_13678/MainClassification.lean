module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13678.ElemAbelianSeven
public import Papers.arxiv_2211_13678.ThreeFoldDivisible
public import Papers.arxiv_2211_13678.ThreeFoldOneModThree
public import Papers.arxiv_2211_13678.TwoFoldEven
public import Papers.arxiv_2211_13678.TwoFoldOdd

/-!
# Main Classification of Sumset Sizes for Maximum-Size Nonbases (Theorems 1.1 and 1.2)

This module assembles the headline classification theorems of Béla Bajnok and Péter Pál Pach,
*On sumsets of nonbases of maximum size* (`arXiv:2211.13678`, Section 1, lines 167–187), combining
the critical-number formulas of Propositions 3.1 and 4.1 with the sumset-spectrum classifications
of Sections 3 and 4, and verifies concrete intended-domain evaluations across every regime:

- **Theorem 1.1**: complete determination of the maximum $2$-incomplete
  subset size and $S(G, 2)$ for all finite additive abelian groups $G$ of order $n \ge 2$ (even
  order with $4 \mid \kappa$ vs. $4 \nmid \kappa$, and odd order distinguishing $\mathbb{Z}_3$,
  $\mathbb{Z}_5$, $\mathbb{Z}_3^2$ from all other odd-order groups).
- **Theorem 1.2**: complete determination of the maximum $3$-incomplete
  subset size and $S(G, 3)$ across all three exhaustive arithmetic regimes for $n = |G| \ge 2$:
  (1) $n$ has a prime divisor $p \equiv 2 \pmod 3$;
  (2) $3 \mid n$ and $n$ has no divisors congruent to $2 \pmod 3$;
  (3) all divisors of $n$ are congruent to $1 \pmod 3$ (distinguishing elementary abelian
      $7$-groups from all other groups in this class).

## Main declarations

- `Papers.arxiv_2211_13678.thm_intro_h_eq_two`: Theorem 1.1.
- `Papers.arxiv_2211_13678.three_fold_regime_trichotomy`: exhaustiveness and mutual exclusivity
  of the three arithmetic cases of Theorem 1.2 for $n \ge 2$.
- `Papers.arxiv_2211_13678.thm_intro_h_eq_three`: Theorem 1.2.
- `Papers.arxiv_2211_13678.benchmark_two_fold_even`,
  `Papers.arxiv_2211_13678.benchmark_two_fold_odd`,
  `Papers.arxiv_2211_13678.benchmark_three_fold_all_regimes`: concrete non-vacuity and sharpness
  evaluations across all regimes of Theorems 1.1 and 1.2.

## Source correspondence

- Section 1 (`arXiv:2211.13678`, lines 167–187): Theorem 1.1 and
  Theorem 1.2.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Regime Helpers and Theorem 1.1 -/

section IntroTwoFold

private lemma two_dvd_exponent_of_even_card {G : Type*} [AddCommGroup G] [Fintype G]
    (heven : Even (Fintype.card G)) :
    2 ∣ AddMonoid.exponent G := by
  have h2dvd : 2 ∣ Fintype.card G := even_iff_two_dvd.mp heven
  have hn2 : 2 ≤ Fintype.card G := Nat.le_of_dvd Fintype.card_pos h2dvd
  obtain ⟨r, m, _, _, hm_dvd, hm_prod, hm_last⟩ := exists_invariantFactor_pi_zmod hn2
  have hex_even : ∃ k : Fin (r + 1), 2 ∣ m k := by
    by_contra hnone
    push Not at hnone
    have hnot2_prod : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ i, ¬ 2 ∣ f i) → ¬ 2 ∣ ∏ i, f i := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        intro f hf hdvd
        rw [Fin.prod_univ_succ] at hdvd
        rcases Nat.prime_two.dvd_mul.mp hdvd with h0 | hrest
        · exact hf 0 h0
        · exact ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) hrest
    exact hnot2_prod m hnone (hm_prod.symm ▸ h2dvd)
  obtain ⟨k, hk2⟩ := hex_even
  have hdvd_last : m k ∣ m (Fin.last r) := by
    have hchain : ∀ (a b : Fin (r + 1)), a ≤ b → m a ∣ m b := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      revert a b
      induction d with
      | zero =>
        intro a b _ hd
        have hab_eq : a = b := Fin.ext (by omega)
        rw [hab_eq]
      | succ d ih =>
        intro a b _ hd
        let c : Fin (r + 1) := ⟨a.1 + d, by omega⟩
        have hac : m a ∣ m c := ih a c (by change a.1 ≤ a.1 + d; omega) rfl
        have hcb : m c ∣ m b := by
          have hc_lt : a.1 + d < r := by omega
          let i : Fin r := ⟨a.1 + d, hc_lt⟩
          have h1 : i.castSucc = c := Fin.ext rfl
          have h2 : i.succ = b := Fin.ext (by change a.1 + d + 1 = b.1; omega)
          rw [← h1, ← h2]
          exact hm_dvd i
        exact hac.trans hcb
    exact hchain k (Fin.last r) (Fin.le_last k)
  rw [← hm_last]
  exact hk2.trans hdvd_last

/-- **Theorem 1.1**: Let `G` be a finite additive abelian group of order
`n = Fintype.card G ≥ 2`.
1. When `n` is even, the maximum size of a `2`-incomplete subset of `G` is `n / 2`; `S(G, 2)`
   consists of `n - n / d` over even divisors `d ∣ n`, with `d = 4` (`3 * (n / 4)`) occurring if
   and only if `4 ∣ AddMonoid.exponent G` (when `4 ∣ n`).
2. When `n` is odd, the maximum size of a `2`-incomplete subset of `G` is `(n - 1) / 2`; if
   `n = 3`, `n = 5`, or `G` is noncyclic of order `9`, then `S(G, 2) = {n - 2}`, and for all other
   groups of odd order `n ≥ 2`, `S(G, 2) = {n - 2, n - 1}`. -/
theorem thm_intro_h_eq_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hn2 : 2 ≤ Fintype.card G) :
    (Even (Fintype.card G) →
      IsGreatest {k : ℕ | ∃ A : Finset G, IsHIncomplete 2 A ∧ #A = k} (Fintype.card G / 2) ∧
      (4 ∣ AddMonoid.exponent G →
        maxHIncompleteSumsetSizes G 2 =
          ((Fintype.card G).divisors.filter (fun d ↦ 2 ∣ d)).image
            (fun d ↦ Fintype.card G - Fintype.card G / d)) ∧
      (¬ 4 ∣ AddMonoid.exponent G →
        maxHIncompleteSumsetSizes G 2 =
          ((Fintype.card G).divisors.filter (fun d ↦ 2 ∣ d ∧ d ≠ 4)).image
            (fun d ↦ Fintype.card G - Fintype.card G / d)) ∧
      (4 ∣ Fintype.card G →
        (3 * (Fintype.card G / 4) ∈ maxHIncompleteSumsetSizes G 2 ↔
          4 ∣ AddMonoid.exponent G))) ∧
    (Odd (Fintype.card G) →
      IsGreatest {k : ℕ | ∃ A : Finset G, IsHIncomplete 2 A ∧ #A = k}
        ((Fintype.card G - 1) / 2) ∧
      ((Fintype.card G = 3 ∨ Fintype.card G = 5 ∨ (Fintype.card G = 9 ∧ ¬ IsAddCyclic G)) →
        maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2}) ∧
      (¬ (Fintype.card G = 3 ∨ Fintype.card G = 5 ∨ (Fintype.card G = 9 ∧ ¬ IsAddCyclic G)) →
        maxHIncompleteSumsetSizes G 2 = {Fintype.card G - 2, Fintype.card G - 1})) := by
  have hgreat := isGreatest_card_isHIncomplete hn2 (by omega : 1 ≤ 2)
  rw [prop_two_critical G, Nat.add_sub_cancel] at hgreat
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · have h2exp : 2 ∣ AddMonoid.exponent G := two_dvd_exponent_of_even_card heven
    refine ⟨hgreat, maxHIncompleteSumsetSizes_two_of_four_dvd_exponent,
      fun hnot4 ↦ maxHIncompleteSumsetSizes_two_of_two_dvd_not_four_dvd_exponent h2exp hnot4,
      fun h4card ↦ ?_⟩
    have h3n4 : 3 * (Fintype.card G / 4) = Fintype.card G - Fintype.card G / 4 := by omega
    rw [h3n4]
    by_cases h4exp : 4 ∣ AddMonoid.exponent G
    · simp only [h4exp, iff_true]
      rw [maxHIncompleteSumsetSizes_two_of_four_dvd_exponent h4exp]
      exact Finset.mem_image.mpr ⟨4, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨h4card, by omega⟩, ⟨2, rfl⟩⟩, rfl⟩
    · simp only [h4exp, iff_false]
      rw [maxHIncompleteSumsetSizes_two_of_two_dvd_not_four_dvd_exponent h2exp h4exp]
      intro hmem
      obtain ⟨d, hd_mem, hd_eq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hd_div, hd2, hd_ne4⟩ := Finset.mem_filter.mp hd_mem
      have hd_dvd : d ∣ Fintype.card G := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd Fintype.card_pos
      have hdiv_eq : Fintype.card G / d = Fintype.card G / 4 := by
        have hle1 : Fintype.card G / d ≤ Fintype.card G := Nat.div_le_self _ _
        have hle2 : Fintype.card G / 4 ≤ Fintype.card G := Nat.div_le_self _ _
        omega
      have hmul : d * (Fintype.card G / d) = 4 * (Fintype.card G / 4) :=
        (Nat.mul_div_cancel' hd_dvd).trans (Nat.mul_div_cancel' h4card).symm
      rw [hdiv_eq] at hmul
      have hq_pos : 0 < Fintype.card G / 4 :=
        Nat.div_pos (Nat.le_of_dvd Fintype.card_pos h4card) (by omega)
      exact hd_ne4 (Nat.eq_of_mul_eq_mul_right hq_pos hmul)
  · have hdiv_eq : Fintype.card G / 2 = (Fintype.card G - 1) / 2 := by
      obtain ⟨t, ht⟩ := hodd
      omega
    rw [hdiv_eq] at hgreat
    refine ⟨hgreat, fun hex ↦ maxHIncompleteSumsetSizes_two_of_odd_exceptional
      (odd_exceptional_iff.mpr hex),
      fun hnot ↦ maxHIncompleteSumsetSizes_two_of_odd_nonexceptional hodd hn2
        (mt odd_exceptional_iff.mp hnot)⟩

end IntroTwoFold

/-! ### 2. Exhaustive Trichotomy and Theorem 1.2 -/

section IntroThreeFold

/-- Exhaustiveness and mutual exclusivity of the three arithmetic regimes of Theorem 1.2 for every
group order `n ≥ 2`. -/
theorem three_fold_regime_trichotomy {n : ℕ} (hn2 : 2 ≤ n) :
    ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 2 → p ≤ q) ∧
      ¬ (3 ∣ n ∧ ∀ d : ℕ, d ∣ n → d % 3 ≠ 2) ∧
      ¬ (∀ d : ℕ, d ∣ n → d % 3 = 1)) ∨
    (¬ (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 2 → p ≤ q) ∧
      (3 ∣ n ∧ ∀ d : ℕ, d ∣ n → d % 3 ≠ 2) ∧
      ¬ (∀ d : ℕ, d ∣ n → d % 3 = 1)) ∨
    (¬ (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 2 → p ≤ q) ∧
      ¬ (3 ∣ n ∧ ∀ d : ℕ, d ∣ n → d % 3 ≠ 2) ∧
      (∀ d : ℕ, d ∣ n → d % 3 = 1)) := by
  classical
  by_cases hex : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 2
  · left
    let p := Nat.find hex
    obtain ⟨hp, hpd, hp2⟩ := Nat.find_spec hex
    refine ⟨⟨p, hp, hpd, hp2, fun q hq hqd hq2 ↦ Nat.find_min' hex ⟨hq, hqd, hq2⟩⟩, ?_, ?_⟩
    · rintro ⟨_, hno2⟩
      exact hno2 p hpd hp2
    · intro hall1
      have := hall1 p hpd
      omega
  · have hno_prime2 : ∀ q : ℕ, q.Prime → q ∣ n → q % 3 ≠ 2 := fun q hq hqd hq2 ↦
      hex ⟨q, hq, hqd, hq2⟩
    have hno_div2 : ∀ d : ℕ, d ∣ n → d % 3 ≠ 2 :=
      (forall_dvd_mod_three_ne_two_iff (by omega : 0 < n)).mpr hno_prime2
    have hnot_case1 : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧
        ∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 2 → p ≤ q := by
      rintro ⟨p, hp, hpd, hp2, _⟩
      exact hex ⟨p, hp, hpd, hp2⟩
    by_cases h3 : 3 ∣ n
    · right; left
      refine ⟨hnot_case1, ⟨h3, hno_div2⟩, fun hall1 ↦ ?_⟩
      have := hall1 3 h3
      omega
    · right; right
      refine ⟨hnot_case1, fun ⟨h3', _⟩ ↦ h3 h3', fun d hd ↦ ?_⟩
      exact mod_three_eq_one_of_not_three_dvd_of_no_prime_two_mod_three
        (Nat.pos_of_dvd_of_pos hd (by omega))
        (fun h3d ↦ h3 (h3d.trans hd))
        (fun q hq hqd ↦ hno_prime2 q hq (hqd.trans hd))

/-- **Theorem 1.2**: Let `G` be a finite additive abelian group of order
`n = Fintype.card G ≥ 2`.
1. When `n` has prime divisors congruent to `2 mod 3` and `p` is the smallest such prime, the
   maximum size of a `3`-incomplete subset of `G` is `((p + 1) * n) / (3 * p)` and
   `S(G, 3) = {n - n / p}`.
2. When `3 ∣ n` and `n` has no divisors congruent to `2 mod 3`, the maximum size of a
   `3`-incomplete subset of `G` is `n / 3`, and
   `S(G, 3) = {n - n / d | d ∣ n, 3 ∣ d, d ≠ 3} ∪ {n - 2 * (n / d) | d ∣ n, 1 ≤ ν₃(d) ≤ ν₃(κ)}`.
3. When all divisors of `n` are congruent to `1 mod 3`, the maximum size of a `3`-incomplete subset
   of `G` is `(n - 1) / 3`, and `S(G, 3) = {n - 3, n - 1}` unless `G` is an elementary abelian
   `7`-group, in which case `S(G, 3) = {n - 3}`. -/
theorem thm_intro_h_eq_three {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hn2 : 2 ≤ Fintype.card G) :
    (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 = 2 →
      (∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q % 3 = 2 → p ≤ q) →
      IsGreatest {k : ℕ | ∃ A : Finset G, IsHIncomplete 3 A ∧ #A = k}
        (((p + 1) * Fintype.card G) / (3 * p)) ∧
      maxHIncompleteSumsetSizes G 3 = {Fintype.card G - Fintype.card G / p}) ∧
    (3 ∣ Fintype.card G → (∀ d : ℕ, d ∣ Fintype.card G → d % 3 ≠ 2) →
      IsGreatest {k : ℕ | ∃ A : Finset G, IsHIncomplete 3 A ∧ #A = k} (Fintype.card G / 3) ∧
      maxHIncompleteSumsetSizes G 3 =
        (((Fintype.card G).divisors.filter (fun d ↦ 3 ∣ d ∧ d ≠ 3)).image
          (fun d ↦ Fintype.card G - Fintype.card G / d)) ∪
        (((Fintype.card G).divisors.filter
          (fun d ↦ 1 ≤ padicValNat 3 d ∧
            padicValNat 3 d ≤ padicValNat 3 (AddMonoid.exponent G))).image
          (fun d ↦ Fintype.card G - 2 * (Fintype.card G / d)))) ∧
    ((∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) →
      IsGreatest {k : ℕ | ∃ A : Finset G, IsHIncomplete 3 A ∧ #A = k}
        ((Fintype.card G - 1) / 3) ∧
      (¬ IsElemAbelianPGroup 7 G →
        maxHIncompleteSumsetSizes G 3 = {Fintype.card G - 3, Fintype.card G - 1}) ∧
      (IsElemAbelianPGroup 7 G →
        maxHIncompleteSumsetSizes G 3 = {Fintype.card G - 3})) := by
  have hgreat := isGreatest_card_isHIncomplete hn2 (by omega : 1 ≤ 3)
  refine ⟨fun p hp hpd hp2 hleast ↦ ?_, fun h3 hno_div2 ↦ ?_, fun hall1 ↦ ?_⟩
  · have hcrit := hCriticalNumber_three_of_least_prime_two_mod_three hp hpd hp2 hleast
    refine ⟨?_, thm_three_sumset_exists_prime_two_mod_three hp hpd hp2 hleast⟩
    simpa [hcrit] using hgreat
  · have hno_prime2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2 :=
      (forall_dvd_mod_three_ne_two_iff Fintype.card_pos).mp hno_div2
    have hcrit := hCriticalNumber_three_of_no_prime_two_mod_three hno_prime2
    refine ⟨?_, thm_three_sumset_three_dvd_no_two_mod_three h3 hno_prime2⟩
    simpa [hcrit] using hgreat
  · have hno_prime2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2 := fun p _ hpd ↦ by
      have := hall1 p hpd
      omega
    have hcrit := hCriticalNumber_three_of_no_prime_two_mod_three hno_prime2
    have hn_mod1 : Fintype.card G % 3 = 1 := hall1 _ dvd_rfl
    have hdiv_eq : Fintype.card G / 3 = (Fintype.card G - 1) / 3 := by omega
    refine ⟨?_, fun hnot7 ↦ thm_three_sumset_all_divisors_one_mod_three hall1 hnot7,
      fun h7 ↦ cor_elem_abelian_seven hn2 h7⟩
    rw [hcrit, Nat.add_sub_cancel, hdiv_eq] at hgreat
    exact hgreat

end IntroThreeFold

/-! ### 3. Concrete Intended-Domain Evaluations Across All Regimes -/

section ConcreteBenchmarks

private lemma exponent_zmod (n : ℕ) :
    AddMonoid.exponent (ZMod n) = n := by
  apply Nat.dvd_antisymm
  · exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have h1 := AddMonoid.exponent_nsmul_eq_zero (1 : ZMod n)
    rw [nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff (AddMonoid.exponent (ZMod n)) n).mp h1

private lemma exponent_prod_zmod2_zmod6 :
    AddMonoid.exponent (ZMod 2 × ZMod 6) = 6 := by
  apply Nat.dvd_antisymm
  · exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ by
      ext
      · rw [Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul]
        have h6 : ((6 : ℕ) : ZMod 2) = 0 := by decide
        rw [h6, zero_mul]
      · rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have h1 := congrArg Prod.snd (AddMonoid.exponent_nsmul_eq_zero ((0, 1) : ZMod 2 × ZMod 6))
    rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff _ 6).mp h1

private lemma exponent_prod_zmod3_zmod3 :
    AddMonoid.exponent (ZMod 3 × ZMod 3) = 3 := by
  apply Nat.dvd_antisymm
  · exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ by
      ext
      · rw [Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · rw [Prod.smul_snd, Prod.snd_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have h1 := congrArg Prod.fst (AddMonoid.exponent_nsmul_eq_zero ((1, 0) : ZMod 3 × ZMod 3))
    rw [Prod.smul_fst, Prod.fst_zero, nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff _ 3).mp h1

/-- Concrete even-order two-fold evaluations: `ZMod 4` (`4 ∣ exp = 4`, realizing `3 = 4 - 4/4`)
versus `ZMod 2 × ZMod 6` (`n = 12`, `exp = 6`, `4 ∤ exp`, omitting `9 = 12 - 12/4`). -/
theorem benchmark_two_fold_even :
    maxHIncompleteSumsetSizes (ZMod 4) 2 = {2, 3} ∧
      maxHIncompleteSumsetSizes (ZMod 2 × ZMod 6) 2 = {6, 10, 11} := by
  refine ⟨?_, ?_⟩
  · rw [maxHIncompleteSumsetSizes_two_of_four_dvd_exponent (by rw [exponent_zmod 4]),
      ZMod.card]
    decide
  · have h2 : 2 ∣ AddMonoid.exponent (ZMod 2 × ZMod 6) := by
      rw [exponent_prod_zmod2_zmod6]; decide
    have hnot4 : ¬ 4 ∣ AddMonoid.exponent (ZMod 2 × ZMod 6) := by
      rw [exponent_prod_zmod2_zmod6]; decide
    rw [maxHIncompleteSumsetSizes_two_of_two_dvd_not_four_dvd_exponent h2 hnot4,
      Fintype.card_prod, ZMod.card, ZMod.card]
    decide

/-- Concrete odd-order two-fold evaluations contrasting `Fin 2 → ZMod 3` (noncyclic of order `9`,
`S = {7}`) against `ZMod 9` (cyclic of order `9`, `S = {7, 8}`) and `Fin 3 → ZMod 3`
(`S = {25, 26}`). -/
theorem benchmark_two_fold_odd :
    maxHIncompleteSumsetSizes (Fin 2 → ZMod 3) 2 = {7} ∧
      maxHIncompleteSumsetSizes (ZMod 9) 2 = {7, 8} ∧
      maxHIncompleteSumsetSizes (Fin 3 → ZMod 3) 2 = {25, 26} := by
  refine ⟨maxHIncompleteSumsetSizes_fin_two_zmod_three, ?_, ?_⟩
  · have hcyc : IsAddCyclic (ZMod 9) := ⟨1, fun x ↦ ⟨x.val, by simp⟩⟩
    have hnot_ex : ¬ (Nonempty (ZMod 9 ≃+ ZMod 3) ∨ Nonempty (ZMod 9 ≃+ ZMod 5) ∨
        Nonempty (ZMod 9 ≃+ (Fin 2 → ZMod 3))) := by
      rw [odd_exceptional_iff, ZMod.card]
      rintro (h3 | h5 | ⟨_, hnc⟩)
      · omega
      · omega
      · exact hnc hcyc
    rw [maxHIncompleteSumsetSizes_two_of_odd_nonexceptional (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; decide) hnot_ex, ZMod.card]
  · have hnot_ex : ¬ (Nonempty ((Fin 3 → ZMod 3) ≃+ ZMod 3) ∨
        Nonempty ((Fin 3 → ZMod 3) ≃+ ZMod 5) ∨
        Nonempty ((Fin 3 → ZMod 3) ≃+ (Fin 2 → ZMod 3))) := by
      rw [odd_exceptional_iff, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      omega
    rw [maxHIncompleteSumsetSizes_two_of_odd_nonexceptional
      (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide)
      (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide) hnot_ex,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide

/-- Concrete three-fold evaluations instantiating every regime of Theorem 1.2:
- Case 1 (`ZMod 10`, least prime `p = 2 ≡ 2 mod 3`): `S = {5}`;
- Case 2 (`ZMod 3 × ZMod 3` with `ν₃(exp) = 1 < 2 = ν₃(9)` vs `ZMod 9` with `ν₃(exp) = 2`):
  `S(ℤ₃ × ℤ₃, 3) = {3, 8}` vs `S(ℤ₉, 3) = {3, 7, 8}`;
- Case 3 (`ZMod 49` cyclic vs `Fin 2 → ZMod 7` elementary abelian of order `49`):
  `S(ℤ₄₉, 3) = {46, 48}` vs `S(ℤ₇², 3) = {46}`. -/
theorem benchmark_three_fold_all_regimes :
    maxHIncompleteSumsetSizes (ZMod 10) 3 = {5} ∧
      maxHIncompleteSumsetSizes (ZMod 3 × ZMod 3) 3 = {3, 8} ∧
      maxHIncompleteSumsetSizes (ZMod 9) 3 = {3, 7, 8} ∧
      maxHIncompleteSumsetSizes (ZMod 49) 3 = {46, 48} ∧
      maxHIncompleteSumsetSizes (Fin 2 → ZMod 7) 3 = {46} := by
  have hv1 : padicValNat 3 1 = 0 := by
    rw [Nat.padicValNat_def]
    simp
  have hv3 : padicValNat 3 3 = 1 := by
    rw [Nat.padicValNat_def]
    exact Nat.multiplicity_self (by omega)
  have hv9 : padicValNat 3 9 = 2 := by
    change padicValNat 3 (3 ^ 2) = 2
    rw [Nat.padicValNat_def]
    exact multiplicity_base_pow (by omega) 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [thm_three_sumset_exists_prime_two_mod_three Nat.prime_two
      (by rw [ZMod.card]; decide) (by decide) (fun _ hq _ _ ↦ hq.two_le), ZMod.card]
  · have hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod 3 × ZMod 3) → p % 3 ≠ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      intro p hp hpd
      have hle : p ≤ 9 := Nat.le_of_dvd (by omega) hpd
      interval_cases p <;> simp_all
    have hdiv9 : (3 * 3 : ℕ).divisors = {1, 3, 9} := by decide
    rw [thm_three_sumset_three_dvd_no_two_mod_three
      (by rw [Fintype.card_prod, ZMod.card]; decide) hno2,
      Fintype.card_prod, ZMod.card, exponent_prod_zmod3_zmod3, hdiv9, hv3]
    ext m
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨d, ⟨rfl | rfl | rfl, hd3, hdne⟩, rfl⟩ | ⟨d, ⟨rfl | rfl | rfl, hv_lo, hv_hi⟩, rfl⟩)
      · omega
      · contradiction
      · exact Or.inr rfl
      · rw [hv1] at hv_lo; omega
      · exact Or.inl rfl
      · rw [hv9] at hv_hi; omega
    · rintro (rfl | rfl)
      · exact Or.inr ⟨3, ⟨Or.inr (Or.inl rfl), by rw [hv3], by rw [hv3]⟩, rfl⟩
      · exact Or.inl ⟨9, ⟨Or.inr (Or.inr rfl), by decide, by decide⟩, rfl⟩
  · have hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod 9) → p % 3 ≠ 2 := by
      rw [ZMod.card]
      intro p hp hpd
      have hle : p ≤ 9 := Nat.le_of_dvd (by omega) hpd
      interval_cases p <;> simp_all
    have hdiv9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
    rw [thm_three_sumset_three_dvd_no_two_mod_three (by rw [ZMod.card]; decide) hno2,
      ZMod.card, exponent_zmod 9, hdiv9, hv9]
    ext m
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨d, ⟨rfl | rfl | rfl, hd3, hdne⟩, rfl⟩ | ⟨d, ⟨rfl | rfl | rfl, hv_lo, _⟩, rfl⟩)
      · omega
      · contradiction
      · exact Or.inr (Or.inr rfl)
      · rw [hv1] at hv_lo; omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨3, ⟨Or.inr (Or.inl rfl), by rw [hv3], by rw [hv3]; omega⟩, rfl⟩
      · exact Or.inr ⟨9, ⟨Or.inr (Or.inr rfl), by rw [hv9]; omega, by rw [hv9]⟩, rfl⟩
      · exact Or.inl ⟨9, ⟨Or.inr (Or.inr rfl), by decide, by decide⟩, rfl⟩
  · have hall1 : ∀ d : ℕ, d ∣ Fintype.card (ZMod 49) → d % 3 = 1 := by
      rw [ZMod.card]
      intro d hd
      have hmem : d ∈ (49 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by decide⟩
      have hdiv49 : (49 : ℕ).divisors = {1, 7, 49} := by decide
      rw [hdiv49] at hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · rfl
      · rcases Finset.mem_insert.mp hmem with rfl | hmem
        · rfl
        · rw [Finset.mem_singleton.mp hmem]
    rw [thm_three_sumset_all_divisors_one_mod_three hall1 isElemAbelianPGroup_benchmarks.2.2,
      ZMod.card]
  · rw [cor_elem_abelian_seven
      (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide)
      isElemAbelianPGroup_benchmarks.1,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide

end ConcreteBenchmarks

end Papers.arxiv_2211_13678
