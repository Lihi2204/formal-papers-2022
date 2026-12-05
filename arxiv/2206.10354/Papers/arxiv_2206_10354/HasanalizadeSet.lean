module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elchin Hasanalizade, "Remark on a paper by Wu", arXiv:2206.10354v1 (2022-06-14),
https://arxiv.org/abs/2206.10354. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.PracticalNumbers.Stewart

/-!
# Hasanalizade's Prefix-Bounded Practical Set

Formalization of the auxiliary subset `\mathcal{A}` of practical numbers introduced in
Elchin Hasanalizade, *Remark on a paper by Wu* (`arXiv:2206.10354v1`, `2022-06-14`), together with
its ordered prime-factorization characterization, inclusion in the practical numbers, closure under
powers and multiplication by powers of `2`, and strict-inclusion witness `6`.

## Main declarations

- `Papers.arxiv_2206_10354.IsPrefixBoundedPractical`,
  `Papers.arxiv_2206_10354.isPrefixBoundedPractical_def`,
  `Papers.arxiv_2206_10354.isPrefixBoundedPractical_iff`,
  `Papers.arxiv_2206_10354.instDecidablePredIsPrefixBoundedPractical`:
  predicate defining Hasanalizade's prefix-bounded practical set `\mathcal{A}`, unfolding API,
  and computable decidability.
- `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.pos`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.ne_zero`,
  `Papers.arxiv_2206_10354.not_isPrefixBoundedPractical_zero`,
  `Papers.arxiv_2206_10354.isPrefixBoundedPractical_one`,
  `Papers.arxiv_2206_10354.isPrefixBoundedPractical_two`:
  positivity and base cases `0`, `1`, `2`.
- `Papers.arxiv_2206_10354.isPrefixBoundedPractical_iff_prod`:
  ordered prime-power factorization characterization of
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical`.
- `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.isStewartPractical`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.isPractical`:
  Stewart's criterion and inclusion `\mathcal{A} \subseteq \mathrm{Practical}`.
- `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.pow`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.sq`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.two_pow`,
  `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.mul_two_pow`:
  closure under powers, squaring (`n \in \mathcal{A} \implies n^2 \in \mathcal{A}`), powers of
  `2`, and multiplication by powers of `2`.
- `Papers.arxiv_2206_10354.isPrefixBoundedPractical_four`,
  `Papers.arxiv_2206_10354.isPrefixBoundedPractical_twelve`,
  `Papers.arxiv_2206_10354.not_isPrefixBoundedPractical_six`,
  `Papers.arxiv_2206_10354.isPractical_and_not_isPrefixBoundedPractical_six`:
  concrete members `4` and `12`, non-membership of `6`, and strict-subset separation witness
  `\mathcal{A} \subsetneq \mathrm{Practical}`.

## Source correspondence

- `main.tex` (`arXiv:2206.10354v1`, proof of the main conjecture):
  - Definition of `\mathcal{A}`: `Papers.arxiv_2206_10354.IsPrefixBoundedPractical`,
    `Papers.arxiv_2206_10354.isPrefixBoundedPractical_iff_prod`.
  - Inclusion `\mathcal{A} \subseteq \mathrm{Practical}`:
    `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.isStewartPractical`,
    `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.isPractical`.
  - Squaring closure (`n \in \mathcal{A} \implies n^2 \in \mathcal{A}`):
    `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.pow`,
    `Papers.arxiv_2206_10354.IsPrefixBoundedPractical.sq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_10354

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Definition and Basic API -/

section Definition

/-- A natural number `n` belongs to Hasanalizade's prefix-bounded practical set `\mathcal{A}` if
`n = 1` or `n ≥ 2`, `2 ∣ n`, and every odd prime factor `p` of `n` satisfies
`p ≤ Nat.prefixPrimeProd n p` (the product of prime powers `q ^ v_q(n)` over primes `q < p`). -/
def IsPrefixBoundedPractical (n : ℕ) : Prop :=
  n = 1 ∨
    (2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ PaperLib.Nat.prefixPrimeProd n p)

/-- Definitional equality for `Papers.arxiv_2206_10354.IsPrefixBoundedPractical`. -/
theorem isPrefixBoundedPractical_def (n : ℕ) :
    IsPrefixBoundedPractical n =
      (n = 1 ∨
        (2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ PaperLib.Nat.prefixPrimeProd n p)) :=
  by
  rw [IsPrefixBoundedPractical]

/-- Characterization of `Papers.arxiv_2206_10354.IsPrefixBoundedPractical` in terms of
`PaperLib.Nat.prefixPrimeProd`. -/
theorem isPrefixBoundedPractical_iff {n : ℕ} :
    IsPrefixBoundedPractical n ↔
      n = 1 ∨
        (2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ PaperLib.Nat.prefixPrimeProd n p) := by
  rw [isPrefixBoundedPractical_def]

/-- Computable decidability of `Papers.arxiv_2206_10354.IsPrefixBoundedPractical`. -/
instance instDecidablePredIsPrefixBoundedPractical : DecidablePred IsPrefixBoundedPractical :=
  fun n ↦
    decidable_of_iff
      (n = 1 ∨
        (2 ≤ n ∧ 2 ∣ n ∧ ∀ p ∈ n.primeFactors, 2 < p → p ≤ PaperLib.Nat.prefixPrimeProd n p))
      isPrefixBoundedPractical_iff.symm

/-- Every member of Hasanalizade's prefix-bounded practical set is positive. -/
theorem IsPrefixBoundedPractical.pos {n : ℕ} (h : IsPrefixBoundedPractical n) : 0 < n := by
  rcases isPrefixBoundedPractical_iff.mp h with rfl | ⟨hn2, _⟩ <;> omega

/-- Every member of Hasanalizade's prefix-bounded practical set is nonzero. -/
theorem IsPrefixBoundedPractical.ne_zero {n : ℕ} (h : IsPrefixBoundedPractical n) : n ≠ 0 :=
  h.pos.ne'

/-- `0` is not in Hasanalizade's prefix-bounded practical set. -/
@[simp]
theorem not_isPrefixBoundedPractical_zero : ¬ IsPrefixBoundedPractical 0 :=
  fun h ↦ lt_irrefl 0 h.pos

/-- `1` is in Hasanalizade's prefix-bounded practical set. -/
@[simp]
theorem isPrefixBoundedPractical_one : IsPrefixBoundedPractical 1 :=
  isPrefixBoundedPractical_iff.mpr (Or.inl rfl)

/-- `2` is in Hasanalizade's prefix-bounded practical set. -/
@[simp]
theorem isPrefixBoundedPractical_two : IsPrefixBoundedPractical 2 := by
  refine isPrefixBoundedPractical_iff.mpr (Or.inr ⟨le_rfl, dvd_rfl, fun p hp h2p ↦ ?_⟩)
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  omega

end Definition

/-! ### Ordered Prime-Factorization Characterization and Practicality -/

section Characterization

/-- Ordered prime-power factorization characterization of
`Papers.arxiv_2206_10354.IsPrefixBoundedPractical`: writing `n = ∏ i : Fin k, p i ^ α i` with
`0 < k`, strictly increasing primes `p`, and `1 ≤ α i`, `n` belongs to Hasanalizade's
prefix-bounded practical set if and only if `p ⟨0, hk⟩ = 2` and
`p j ≤ ∏ i : Fin k with i < j, p i ^ α i` for every `0 < j.1`. -/
theorem isPrefixBoundedPractical_iff_prod {n k : ℕ} {p α : Fin k → ℕ}
    (hk : 0 < k) (hmono : StrictMono p) (hp : ∀ i, (p i).Prime) (hα : ∀ i, 1 ≤ α i)
    (hn : n = ∏ i : Fin k, p i ^ α i) :
    IsPrefixBoundedPractical n ↔
      p ⟨0, hk⟩ = 2 ∧
        ∀ j : Fin k, 0 < j.1 → p j ≤ ∏ i : Fin k with i < j, p i ^ α i := by
  have hnz : n ≠ 0 := by
    rw [hn]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero
  have hp0_dvd : p ⟨0, hk⟩ ∣ n := by
    rw [hn]
    refine dvd_trans (dvd_pow_self (p ⟨0, hk⟩) (Nat.ne_of_gt (hα ⟨0, hk⟩))) ?_
    exact Finset.dvd_prod_of_mem (fun i ↦ p i ^ α i) (mem_univ (⟨0, hk⟩ : Fin k))
  have hn2 : 2 ≤ n :=
    le_trans (hp ⟨0, hk⟩).two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hp0_dvd)
  have hprimeFactors_iff : ∀ q : ℕ, q ∈ n.primeFactors ↔ ∃ i : Fin k, p i = q := by
    intro q
    constructor
    · intro hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ ∏ i : Fin k, p i ^ α i := hn ▸ Nat.dvd_of_mem_primeFactors hq
      rcases (hq_prime.prime.dvd_finsetProd_iff (fun i ↦ p i ^ α i)).mp hq_dvd with ⟨i, _, hi⟩
      exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp i)).mp
        (hq_prime.dvd_of_dvd_pow hi)).symm⟩
    · rintro ⟨i, rfl⟩
      refine Nat.mem_primeFactors.mpr ⟨hp i, ?_, hnz⟩
      rw [hn]
      refine dvd_trans (dvd_pow_self (p i) (Nat.ne_of_gt (hα i))) ?_
      exact Finset.dvd_prod_of_mem (fun m ↦ p m ^ α m) (mem_univ i)
  have hfac_eq : ∀ j : Fin k, n.factorization (p j) = α j := by
    intro j
    rw [hn, Nat.factorization_prod fun i _ ↦ pow_ne_zero _ (hp i).ne_zero, Finset.sum_apply']
    have hterm :
        ∑ i : Fin k, (p i ^ α i).factorization (p j) =
          ∑ i : Fin k, if i = j then α j else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [(hp i).factorization_pow, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hmono.injective.ne hij]
    rw [hterm, sum_ite_eq' univ j]
    simp
  have hprefix_eq : ∀ j : Fin k,
      PaperLib.Nat.prefixPrimeProd n (p j) = ∏ i : Fin k with i < j, p i ^ α i := by
    intro j
    rw [PaperLib.Nat.prefixPrimeProd_def]
    have himg : (univ.filter fun i : Fin k ↦ i < j).image p =
        n.primeFactors.filter (· < p j) := by
      ext q
      simp only [mem_image, mem_filter, mem_univ, true_and, hprimeFactors_iff]
      constructor
      · rintro ⟨i, hij, rfl⟩
        exact ⟨⟨i, rfl⟩, hmono hij⟩
      · rintro ⟨⟨i, rfl⟩, hlt⟩
        exact ⟨i, hmono.lt_iff_lt.mp hlt, rfl⟩
    rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ hmono.injective hab)]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [hfac_eq i]
  rw [isPrefixBoundedPractical_iff]
  constructor
  · rintro (rfl | ⟨_, h2_dvd, hbound⟩)
    · omega
    · have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hnz⟩
      rcases (hprimeFactors_iff 2).mp h2_mem with ⟨i0, hi0⟩
      have hp0_eq : p ⟨0, hk⟩ = 2 := by
        have hle : p ⟨0, hk⟩ ≤ p i0 := hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i0.1))
        have hge : 2 ≤ p ⟨0, hk⟩ := (hp ⟨0, hk⟩).two_le
        omega
      refine ⟨hp0_eq, fun j hj ↦ ?_⟩
      have h2_lt : 2 < p j := by
        rw [← hp0_eq]
        exact hmono (show (⟨0, hk⟩ : Fin k) < j from hj)
      have hpj_mem : p j ∈ n.primeFactors := (hprimeFactors_iff (p j)).mpr ⟨j, rfl⟩
      simpa only [hprefix_eq j] using hbound (p j) hpj_mem h2_lt
  · rintro ⟨hp0_eq, hcond⟩
    refine Or.inr ⟨hn2, hp0_eq ▸ hp0_dvd, fun q hq h2q ↦ ?_⟩
    rcases (hprimeFactors_iff q).mp hq with ⟨j, rfl⟩
    have hj_pos : 0 < j.1 := hmono.lt_iff_lt.mp (hp0_eq ▸ h2q)
    simpa only [hprefix_eq j] using hcond j hj_pos

/-- Every integer `n ≥ 2` in Hasanalizade's prefix-bounded practical set satisfies Stewart's
criterion. -/
theorem IsPrefixBoundedPractical.isStewartPractical {n : ℕ} (hn : 2 ≤ n)
    (h : IsPrefixBoundedPractical n) : PaperLib.Nat.IsStewartPractical n := by
  rcases isPrefixBoundedPractical_iff.mp h with rfl | ⟨_, h2_dvd, hbound⟩
  · omega
  · rw [PaperLib.Nat.isStewartPractical_iff]
    refine ⟨hn, h2_dvd, fun p hp h2p ↦ ?_⟩
    have hAp_le_σ :
        PaperLib.Nat.prefixPrimeProd n p ≤ σ 1 (PaperLib.Nat.prefixPrimeProd n p) := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors_self _ (PaperLib.Nat.prefixPrimeProd_ne_zero (by omega)))
    have hp_le := hbound p hp h2p
    omega

/-- Every member of Hasanalizade's prefix-bounded practical set is a practical number
(`\mathcal{A} \subseteq \mathrm{Practical}`). -/
theorem IsPrefixBoundedPractical.isPractical {n : ℕ} (h : IsPrefixBoundedPractical n) :
    PaperLib.Nat.IsPractical n := by
  rcases isPrefixBoundedPractical_iff.mp h with rfl | ⟨hn2, _⟩
  · exact PaperLib.Nat.isPractical_one
  · exact (PaperLib.Nat.isPractical_iff_stewart hn2).mpr (h.isStewartPractical hn2)

end Characterization

/-! ### Closure Properties -/

section Closure

/-- Hasanalizade's prefix-bounded practical set is closed under taking natural-number powers. -/
theorem IsPrefixBoundedPractical.pow {n : ℕ} (h : IsPrefixBoundedPractical n) (k : ℕ) :
    IsPrefixBoundedPractical (n ^ k) := by
  rcases k with _ | k
  · rw [pow_zero]
    exact isPrefixBoundedPractical_one
  · rcases isPrefixBoundedPractical_iff.mp h with rfl | ⟨hn2, h2_dvd, hbound⟩
    · rw [one_pow]
      exact isPrefixBoundedPractical_one
    · refine isPrefixBoundedPractical_iff.mpr (Or.inr ⟨?_, ?_, fun p hp h2p ↦ ?_⟩)
      · calc 2 ≤ n := hn2
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right h.pos (Nat.succ_pos k)
      · exact dvd_pow h2_dvd (Nat.succ_ne_zero k)
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnk_ne : n ^ (k + 1) ≠ 0 := pow_ne_zero _ h.ne_zero
        have hp_dvd_n : p ∣ n := hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
        have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, h.ne_zero⟩
        have hAp_dvd :
            PaperLib.Nat.prefixPrimeProd n p ∣ PaperLib.Nat.prefixPrimeProd (n ^ (k + 1)) p :=
          PaperLib.Nat.prefixPrimeProd_dvd_of_dvd hnk_ne (dvd_pow_self n (Nat.succ_ne_zero k))
        have hAp_le :
            PaperLib.Nat.prefixPrimeProd n p ≤ PaperLib.Nat.prefixPrimeProd (n ^ (k + 1)) p :=
          Nat.le_of_dvd (PaperLib.Nat.prefixPrimeProd_pos hnk_ne) hAp_dvd
        exact le_trans (hbound p hp_mem h2p) hAp_le

/-- If `n` belongs to Hasanalizade's prefix-bounded practical set, then so does `n ^ 2`. -/
theorem IsPrefixBoundedPractical.sq {n : ℕ} (h : IsPrefixBoundedPractical n) :
    IsPrefixBoundedPractical (n ^ 2) :=
  h.pow 2

/-- Every power of `2` belongs to Hasanalizade's prefix-bounded practical set. -/
theorem IsPrefixBoundedPractical.two_pow (a : ℕ) : IsPrefixBoundedPractical (2 ^ a) :=
  isPrefixBoundedPractical_two.pow a

/-- If `n` belongs to Hasanalizade's prefix-bounded practical set, then `n * 2 ^ a` also belongs
to it for every `a : ℕ`. -/
theorem IsPrefixBoundedPractical.mul_two_pow {n : ℕ} (h : IsPrefixBoundedPractical n) (a : ℕ) :
    IsPrefixBoundedPractical (n * 2 ^ a) := by
  rcases isPrefixBoundedPractical_iff.mp h with rfl | ⟨hn2, h2_dvd, hbound⟩
  · simpa using IsPrefixBoundedPractical.two_pow a
  · have h2a_pos : 0 < 2 ^ a := Nat.pow_pos (by omega)
    have hn2a_ne : n * 2 ^ a ≠ 0 := by positivity
    refine isPrefixBoundedPractical_iff.mpr (Or.inr ⟨?_, ?_, fun p hp h2p ↦ ?_⟩)
    · exact le_trans hn2 (Nat.le_mul_of_pos_right n h2a_pos)
    · exact dvd_mul_of_dvd_left h2_dvd (2 ^ a)
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n * 2 ^ a := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_n : p ∣ n := by
        rcases hp_prime.dvd_mul.mp hp_dvd with hpn | hp2a
        · exact hpn
        · have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by omega) (hp_prime.dvd_of_dvd_pow hp2a)
          omega
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, h.ne_zero⟩
      have hAp_dvd :
          PaperLib.Nat.prefixPrimeProd n p ∣ PaperLib.Nat.prefixPrimeProd (n * 2 ^ a) p :=
        PaperLib.Nat.prefixPrimeProd_dvd_of_dvd hn2a_ne (dvd_mul_right n (2 ^ a))
      have hAp_le :
          PaperLib.Nat.prefixPrimeProd n p ≤ PaperLib.Nat.prefixPrimeProd (n * 2 ^ a) p :=
        Nat.le_of_dvd (PaperLib.Nat.prefixPrimeProd_pos hn2a_ne) hAp_dvd
      exact le_trans (hbound p hp_mem h2p) hAp_le

end Closure

/-! ### Concrete Witnesses and Strict-Subset Separation -/

section Witnesses

/-- `4` belongs to Hasanalizade's prefix-bounded practical set. -/
theorem isPrefixBoundedPractical_four : IsPrefixBoundedPractical 4 :=
  show IsPrefixBoundedPractical (2 ^ 2) from IsPrefixBoundedPractical.two_pow 2

/-- `12` belongs to Hasanalizade's prefix-bounded practical set. -/
theorem isPrefixBoundedPractical_twelve : IsPrefixBoundedPractical 12 := by
  refine isPrefixBoundedPractical_iff.mpr (Or.inr ⟨by decide, by decide, fun p hp h2p ↦ ?_⟩)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ 12 := Nat.dvd_of_mem_primeFactors hp
  have hp_eq : p = 3 := by
    have hp3 : p ∣ 3 := by
      rcases hp_prime.dvd_mul.mp (show p ∣ 2 ^ 2 * 3 from hp_dvd) with hp4 | hp3
      · exact absurd (Nat.le_of_dvd (by omega) (hp_prime.dvd_of_dvd_pow hp4)) (by omega)
      · exact hp3
    exact (Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hp3
  subst hp_eq
  have h4_eq : PaperLib.Nat.prefixPrimeProd 4 3 = 4 := by
    refine PaperLib.Nat.prefixPrimeProd_eq_self_of_lt (by omega) fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 2 :=
      hq_prime.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from Nat.dvd_of_mem_primeFactors hq)
    have hq_le : q ≤ 2 := Nat.le_of_dvd (by omega) hq_dvd
    omega
  have h4_dvd : 4 ∣ PaperLib.Nat.prefixPrimeProd 12 3 := by
    rw [← h4_eq]
    exact PaperLib.Nat.prefixPrimeProd_dvd_of_dvd (by omega) (by decide : 4 ∣ 12)
  have hle : 4 ≤ PaperLib.Nat.prefixPrimeProd 12 3 :=
    Nat.le_of_dvd (PaperLib.Nat.prefixPrimeProd_pos (by omega)) h4_dvd
  omega

/-- `6` does not belong to Hasanalizade's prefix-bounded practical set (since `3 > 2 = A_3(6)`). -/
theorem not_isPrefixBoundedPractical_six : ¬ IsPrefixBoundedPractical 6 := by
  intro h
  rcases isPrefixBoundedPractical_iff.mp h with h1 | ⟨_, _, hbound⟩
  · omega
  · have h3_mem : 3 ∈ (6 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by omega⟩
    have h3_le : 3 ≤ PaperLib.Nat.prefixPrimeProd 6 3 := hbound 3 h3_mem (by omega)
    have hA_dvd : PaperLib.Nat.prefixPrimeProd 6 3 ∣ 6 :=
      PaperLib.Nat.prefixPrimeProd_dvd (by omega)
    have hA_pos : 0 < PaperLib.Nat.prefixPrimeProd 6 3 :=
      PaperLib.Nat.prefixPrimeProd_pos (by omega)
    have h3_ndvd : ¬ 3 ∣ PaperLib.Nat.prefixPrimeProd 6 3 := by
      intro hdvd
      have hfac_pos : 0 < (PaperLib.Nat.prefixPrimeProd 6 3).factorization 3 :=
        (by decide : Nat.Prime 3).factorization_pos_of_dvd hA_pos.ne' hdvd
      have hfac_zero : (PaperLib.Nat.prefixPrimeProd 6 3).factorization 3 = 0 := by
        simp [PaperLib.Nat.factorization_prefixPrimeProd]
      omega
    have hA_le : PaperLib.Nat.prefixPrimeProd 6 3 ≤ 6 := Nat.le_of_dvd (by omega) hA_dvd
    rcases (by omega : PaperLib.Nat.prefixPrimeProd 6 3 = 3 ∨
        PaperLib.Nat.prefixPrimeProd 6 3 = 4 ∨
        PaperLib.Nat.prefixPrimeProd 6 3 = 5 ∨
        PaperLib.Nat.prefixPrimeProd 6 3 = 6) with h3 | h4 | h5 | h6
    · exact h3_ndvd ⟨1, by omega⟩
    · rw [h4] at hA_dvd; exact absurd hA_dvd (by decide)
    · rw [h5] at hA_dvd; exact absurd hA_dvd (by decide)
    · exact h3_ndvd ⟨2, by omega⟩

/-- `6` is a practical number that does not belong to Hasanalizade's prefix-bounded practical set,
witnessing `\mathcal{A} \subsetneq \mathrm{Practical}`. -/
theorem isPractical_and_not_isPrefixBoundedPractical_six :
    PaperLib.Nat.IsPractical 6 ∧ ¬ IsPrefixBoundedPractical 6 :=
  ⟨PaperLib.Nat.isPractical_six, not_isPrefixBoundedPractical_six⟩

end Witnesses

end Papers.arxiv_2206_10354
