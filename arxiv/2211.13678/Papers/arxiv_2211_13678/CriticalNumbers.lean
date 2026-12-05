module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678v1 (2022), https://arxiv.org/abs/2211.13678v1;
   published in European Journal of Combinatorics (2024), DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original preprint copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13678.ModifiedInitialSegments
public import Papers.arxiv_2211_13678.StabilizerCosets
import Mathlib.Algebra.BigOperators.Fin

/-!
# Critical Numbers $\chi(G, 2)$ and $\chi(G, 3)$ (Propositions 3.1 and 4.1)

This module proves Propositions 3.1 and 4.1 of Béla Bajnok and Péter Pál Pach,
*On sumsets of nonbases of maximum size* (`arXiv:2211.13678`), determining the exact $2$-critical
and $3$-critical numbers of every finite additive abelian group $G$ of order $n$:

- **Proposition 3.1**: $\chi(G, 2) = \lfloor n / 2 \rfloor + 1$;
- **Proposition 4.1**: if $n$ has a prime divisor $p \equiv 2 \pmod 3$
  and $p$ is the least such prime, then $\chi(G, 3) = \frac{(p + 1) n}{3 p} + 1$; otherwise
  $\chi(G, 3) = \lfloor n / 3 \rfloor + 1$.

## Main declarations

- `Papers.arxiv_2211_13678.exists_invariantFactor_pi_zmod`: canonical invariant-factor tuple
  isomorphism `G ≃+ ∀ k : Fin (r + 1), ZMod (m k)`.
- `Papers.arxiv_2211_13678.prop_two_critical`: Proposition 3.1.
- `Papers.arxiv_2211_13678.exists_odd_two_incomplete_n_sub_two`: odd-order witness with
  `#A = (n - 1) / 2` and `#(2 • A) = n - 2` (using Proposition 2.4).
- `Papers.arxiv_2211_13678.prop_three_critical`: Proposition 4.1.
- `Papers.arxiv_2211_13678.hCriticalNumber_three_of_least_prime_two_mod_three`,
  `Papers.arxiv_2211_13678.hCriticalNumber_three_of_no_prime_two_mod_three`: specialized forms
  of Proposition 4.1 for Section 4 (using Lemmas 2.2–2.3 and Proposition 2.4).

## Source correspondence

- Section 3 (`arXiv:2211.13678`, lines 274–287): Proposition 3.1.
- Section 4 (`arXiv:2211.13678`, lines 390–417): Proposition 4.1.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Cyclic Quotient Intervals and Invariant-Factor Unpackaging -/

section AuxIntervalsAndFactors

/-- Given a finite additive abelian group `G` of cardinality `n ≥ 2`, unpack its canonical
invariant-factor isomorphism `G ≃+ ∀ k : Fin (r + 1), ZMod (m k)` with `1 < m k`,
`∏ k, m k = Fintype.card G`, and `m (Fin.last r) = AddMonoid.exponent G`. -/
theorem exists_invariantFactor_pi_zmod {G : Type*} [AddCommGroup G] [Fintype G]
    (hn2 : 2 ≤ Fintype.card G) :
    ∃ (r : ℕ) (m : Fin (r + 1) → ℕ), Nonempty (G ≃+ ∀ k : Fin (r + 1), ZMod (m k)) ∧
      (∀ k, 1 < m k) ∧ (∀ k : Fin r, m k.castSucc ∣ m k.succ) ∧
      (∏ k, m k = Fintype.card G) ∧ m (Fin.last r) = AddMonoid.exponent G := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨e₀⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  have hne : AddCommGroup.invariantFactors G ≠ [] := by
    intro hnil
    exact not_subsingleton G ((AddCommGroup.invariantFactors_eq_nil_iff (G := G)).mp hnil)
  have hlen_pos : 0 < (AddCommGroup.invariantFactors G).length := List.length_pos_iff.mpr hne
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (by omega : (AddCommGroup.invariantFactors G).length ≠ 0)
  have hchain := AddCommGroup.isInvariantFactorChain_invariantFactors G
  let idxEquiv : Fin (r + 1) ≃ Fin (AddCommGroup.invariantFactors G).length := finCongr hr.symm
  let m : Fin (r + 1) → ℕ := fun k ↦ (AddCommGroup.invariantFactors G)[idxEquiv k]
  let e : G ≃+ ∀ k : Fin (r + 1), ZMod (m k) :=
    e₀.trans
      { toFun := fun f k ↦ f (idxEquiv k)
        invFun := fun g i ↦ by
          refine cast ?_ (g (idxEquiv.symm i))
          simp [m]
        left_inv := fun f ↦ by
          ext i
          have hcast : ∀ {a b : Fin (AddCommGroup.invariantFactors G).length} (hab : a = b),
              cast (congrArg (fun j ↦ ZMod (AddCommGroup.invariantFactors G)[j]) hab) (f a) =
                f b := by
            intro a b hab; subst hab; rfl
          exact hcast (idxEquiv.apply_symm_apply i)
        right_inv := fun g ↦ by
          ext k
          have h1 : idxEquiv.symm (idxEquiv k) = k := idxEquiv.symm_apply_apply k
          have hcast : ∀ {a : Fin (r + 1)} (ha : a = k),
              cast (by simp [m, ha]) (g a) = g k := by
            intro a ha; subst ha; rfl
          exact hcast h1
        map_add' := fun f₁ f₂ ↦ funext fun _ ↦ rfl }
  have hm_gt1 : ∀ k : Fin (r + 1), 1 < m k := fun k ↦
    hchain.one_lt (List.getElem_mem (idxEquiv k).2)
  have hm_dvd : ∀ k : Fin r, m k.castSucc ∣ m k.succ := fun k ↦ by
    refine hchain.dvd_of_le ?_
    change (idxEquiv k.castSucc).1 ≤ (idxEquiv k.succ).1
    simp [idxEquiv]
  have hm_prod : ∏ k : Fin (r + 1), m k = Fintype.card G := by
    have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm_gt1 k; omega⟩
    have hcard := Fintype.card_congr e.toEquiv
    rw [Fintype.card_pi] at hcard
    simpa only [ZMod.card] using hcard.symm
  have hm_last : m (Fin.last r) = AddMonoid.exponent G := by
    rw [← AddCommGroup.getLast_invariantFactors_eq_exponent hne, List.getLast_eq_getElem hne]
    let lastFin : Fin (AddCommGroup.invariantFactors G).length :=
      ⟨(AddCommGroup.invariantFactors G).length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩
    have hfin : idxEquiv (Fin.last r) = lastFin := by
      ext
      simp [idxEquiv, lastFin, hr]
    exact congrArg (fun i : Fin (AddCommGroup.invariantFactors G).length ↦
      (AddCommGroup.invariantFactors G)[i]) hfin
  exact ⟨r, m, ⟨e⟩, hm_gt1, hm_dvd, hm_prod, hm_last⟩

/-- Every additive group `Q` of prime order `p` admits an additive equivalence `Q ≃+ ZMod p`. -/
theorem exists_addEquiv_zmod_of_card_prime {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card Q = p) :
    Nonempty (Q ≃+ ZMod p) := by
  obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, _⟩ :=
    exists_invariantFactor_pi_zmod (G := Q) (by have := hp.two_le; omega)
  rw [hcard] at hm_prod
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr1 : 1 ≤ r := by omega
    have h01 : (0 : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp
    have hsub : ({(0 : Fin (r + 1)), ⟨1, by omega⟩} : Finset (Fin (r + 1))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := Finset.prod_le_prod_of_subset_of_one_le hsub (fun k _ _ ↦ (hm_gt1 k).le)
    rw [Finset.prod_pair h01, hm_prod] at hle
    have hm0 := hm_gt1 0
    have hm1 := hm_gt1 ⟨1, by omega⟩
    have h_dvd : m 0 ∣ p := by
      rw [← hm_prod]
      exact Finset.dvd_prod_of_mem m (Finset.mem_univ 0)
    rcases hp.eq_one_or_self_of_dvd (m 0) h_dvd with h1 | hp0
    · omega
    · rw [hp0] at hle
      have : p * 2 ≤ p * 1 := by
        calc p * 2 ≤ p * m ⟨1, by omega⟩ := Nat.mul_le_mul_left p hm1
          _ ≤ p := hle
          _ = p * 1 := (mul_one p).symm
      have hp_pos := hp.pos
      have : 2 ≤ 1 := Nat.le_of_mul_le_mul_left this hp_pos
      omega
  subst hr0
  have hm0 : m 0 = p := by simpa using hm_prod
  have hmk : ∀ k : Fin 1, p = m k := fun k ↦ by
    rw [Subsingleton.elim k 0, hm0]
  refine ⟨e.trans ?_⟩
  exact
    { toFun := fun f ↦ ZMod.ringEquivCongr hm0 (f 0)
      invFun := fun z k ↦ ZMod.ringEquivCongr (hmk k) z
      left_inv := fun f ↦ by
        ext k; fin_cases k
        change ZMod.ringEquivCongr hm0.symm (ZMod.ringEquivCongr hm0 (f 0)) = f 0
        subst hm0; simp
      right_inv := fun z ↦ by
        change ZMod.ringEquivCongr hm0 (ZMod.ringEquivCongr hm0.symm z) = z
        subst hm0; simp
      map_add' := fun f₁ f₂ ↦ map_add (ZMod.ringEquivCongr hm0) (f₁ 0) (f₂ 0) }

/-- In `ZMod d` (`2 ≤ d`), the interval `{0, ..., k - 1}` (`1 ≤ k < d`, `1 ≤ h`,
`h * k - h + 1 < d`) has cardinality `k` and `h`-fold sumset of cardinality `h * k - h + 1`. -/
theorem exists_zmod_interval_nsmul_card {d h k : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hk1 : 1 ≤ k)
    (hklt : k < d) (hbound : h * k - h + 1 < d) :
    ∃ B : Finset (ZMod d), #B = k ∧ #(h • B) = h * k - h + 1 := by
  classical
  let n : Fin 1 → ℕ := fun _ ↦ d
  have hn : ∀ i : Fin 1, 0 < n i := fun _ ↦ by dsimp [n]; omega
  let e1 : ZMod d ≃+ (∀ i : Fin 1, ZMod (n i)) :=
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl }
  have hk_prod : k < ∏ i : Fin 1, n i := by simpa [n] using hklt
  have hlast_eq : (Fin.last 0 : Fin 1) = 0 := rfl
  have hq0 : mixedRadixDigits n k (Fin.last 0) = k := by
    rw [hlast_eq]
    exact mixedRadixDigits_fin_one_of_lt (n := n) hklt
  have hq_ge1 : 1 ≤ mixedRadixDigits n k (Fin.last 0) := by rw [hq0]; exact hk1
  have hq_last_le : h * mixedRadixDigits n k (Fin.last 0) ≤ n (Fin.last 0) + h - 2 := by
    rw [hq0]
    change h * k ≤ d + h - 2
    have hhk : h ≤ h * k := Nat.le_mul_of_pos_right h hk1
    have hsub : h * k - h + h = h * k := Nat.sub_add_cancel hhk
    omega
  refine ⟨initialSegment hn e1 k, card_initialSegment hn e1 hk_prod.le, ?_⟩
  exact card_nsmul_initialSegment_relaxed hn e1 hk_prod hh hq_ge1
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) hq_last_le

end AuxIntervalsAndFactors

/-! ### 2. Proposition 3.1: Two-Critical Number $\chi(G, 2)$ -/

section TwoCritical

/-- In any finite additive abelian group `G` of odd order `n ≥ 3`, the initial segment
`ℐ(G, (n - 1) / 2)` has cardinality `(n - 1) / 2` and `2`-fold sumset of cardinality `n - 2`. -/
theorem exists_odd_two_incomplete_n_sub_two {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) (hn3 : 3 ≤ Fintype.card G) :
    ∃ A : Finset G, #A = (Fintype.card G - 1) / 2 ∧ #(2 • A) = Fintype.card G - 2 := by
  obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, _⟩ :=
    exists_invariantFactor_pi_zmod (G := G) (by omega)
  have hm_pos : ∀ k, 0 < m k := fun k ↦ (hm_gt1 k).pos
  have hm_odd : ∀ k : Fin (r + 1), Odd (m k) := by
    intro k
    have hdvd : m k ∣ Fintype.card G := by
      rw [← hm_prod]
      exact Finset.dvd_prod_of_mem m (Finset.mem_univ k)
    exact hodd.of_dvd_nat hdvd
  have hm_ge3 : ∀ k : Fin (r + 1), 3 ≤ m k := fun k ↦ by
    obtain ⟨t, ht⟩ := hm_odd k
    have := hm_gt1 k
    omega
  have hdvd_two : ∀ k : Fin (r + 1), 2 ∣ m k - 1 := fun k ↦ by
    obtain ⟨t, ht⟩ := hm_odd k
    exact ⟨t, by omega⟩
  obtain ⟨_, hdigits⟩ := mixedRadixDigits_pred_div hm_pos (by omega : 1 ≤ 2) hdvd_two
  let M := (Fintype.card G - 1) / 2
  have hM_eq : ((∏ j : Fin (r + 1), m j) - 1) / 2 = M := by rw [hm_prod]
  have hM_lt : M < ∏ k : Fin (r + 1), m k := by rw [hm_prod]; dsimp [M]; omega
  have hq_bound : ∀ k : Fin (r + 1), 2 * mixedRadixDigits m M k < m k := by
    intro k
    rw [← hM_eq, hdigits k, Nat.mul_div_cancel' (hdvd_two k)]
    have := hm_pos k
    omega
  have hq_last : 1 ≤ mixedRadixDigits m M (Fin.last r) := by
    rw [← hM_eq, hdigits (Fin.last r)]
    have := hm_ge3 (Fin.last r)
    omega
  have hprops := (prop_initial_segments hm_pos e hM_lt (by omega : 1 ≤ 2) hq_bound).1 hq_last
  refine ⟨initialSegment hm_pos e M, hprops.1, ?_⟩
  rw [hprops.2]
  obtain ⟨t, ht⟩ := hodd
  dsimp [M]
  omega

/-- **Proposition 3.1**: For any finite additive abelian group `G` of order `n`,
`hCriticalNumber G 2 = n / 2 + 1`. -/
theorem prop_two_critical (G : Type*) [AddCommGroup G] [Fintype G] :
    hCriticalNumber G 2 = Fintype.card G / 2 + 1 := by
  classical
  have hn_pos : 1 ≤ Fintype.card G := Fintype.card_pos
  rcases eq_or_lt_of_le hn_pos with h1 | hn2
  · rw [hCriticalNumber_of_card_eq_one h1.symm, ← h1]
  · refine hCriticalNumber_eq_succ_of_complete_and_incomplete
      (by omega : 1 ≤ Fintype.card G / 2) (fun A hA ↦ ?_) ?_
    · rw [two_nsmul]
      exact add_eq_univ_of_card_add_card_gt (by omega)
    · rcases Nat.even_or_odd (Fintype.card G) with heven | hodd
      · have h2dvd : 2 ∣ Fintype.card G := even_iff_two_dvd.mp heven
        obtain ⟨H, hidx, _⟩ := exists_addSubgroup_index_eq_of_dvd h2dvd
        let A : Finset G := Finset.univ.filter (fun g ↦ g ∈ H)
        have hA_card : #A = Fintype.card G / 2 := by
          have hpre := (lemma_phi_inverse H (by omega : 1 ≤ 2) ({0} : Finset (G ⧸ H))).1
          simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, hidx,
            Finset.mem_singleton, Finset.card_singleton, mul_one] at hpre
          exact hpre
        have h2A_card : #(2 • A) = Fintype.card G / 2 := by
          have hpre := (lemma_phi_inverse H (by omega : 1 ≤ 2) ({0} : Finset (G ⧸ H))).2
          have h2zero : (2 : ℕ) • ({0} : Finset (G ⧸ H)) = {0} := by
            rw [two_nsmul]; simp
          simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, hidx,
            Finset.mem_singleton, h2zero, Finset.card_singleton, mul_one] at hpre
          exact hpre
        refine ⟨A, hA_card, fun huniv ↦ ?_⟩
        rw [huniv, Finset.card_univ] at h2A_card
        omega
      · have hn3 : 3 ≤ Fintype.card G := by
          obtain ⟨t, ht⟩ := hodd
          omega
        obtain ⟨A, hA_card, h2A_card⟩ := exists_odd_two_incomplete_n_sub_two hodd hn3
        have hdiv : (Fintype.card G - 1) / 2 = Fintype.card G / 2 := by
          obtain ⟨t, ht⟩ := hodd
          omega
        refine ⟨A, hA_card.trans hdiv, fun huniv ↦ ?_⟩
        rw [huniv, Finset.card_univ] at h2A_card
        omega

end TwoCritical

/-! ### 3. Proposition 4.1: Three-Critical Number $\chi(G, 3)$ -/

section ThreeCritical

/-- In any finite additive abelian group `G` whose order `n ≥ 2` has all divisors congruent to
`1 mod 3`, the initial segment `ℐ(G, (n - 1) / 3)` has size `(n - 1) / 3` and `3`-fold sumset of
size `n - 3`. -/
theorem exists_one_mod_three_incomplete_n_sub_three {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hn2 : 2 ≤ Fintype.card G)
    (hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) :
    ∃ A : Finset G, #A = (Fintype.card G - 1) / 3 ∧ #(3 • A) = Fintype.card G - 3 := by
  obtain ⟨r, m, ⟨e⟩, hm_gt1, _, hm_prod, _⟩ := exists_invariantFactor_pi_zmod hn2
  have hm_pos : ∀ k, 0 < m k := fun k ↦ (hm_gt1 k).pos
  have hm_mod1 : ∀ k : Fin (r + 1), m k % 3 = 1 := fun k ↦ by
    apply hmod1
    rw [← hm_prod]
    exact Finset.dvd_prod_of_mem m (Finset.mem_univ k)
  have hm_ge4 : ∀ k : Fin (r + 1), 4 ≤ m k := fun k ↦ by
    have h1 := hm_gt1 k
    have h2 := hm_mod1 k
    omega
  have hdvd_three : ∀ k : Fin (r + 1), 3 ∣ m k - 1 := fun k ↦ by
    have h2 := hm_mod1 k
    omega
  obtain ⟨_, hdigits⟩ := mixedRadixDigits_pred_div hm_pos (by omega : 1 ≤ 3) hdvd_three
  let M := (Fintype.card G - 1) / 3
  have hM_eq : ((∏ j : Fin (r + 1), m j) - 1) / 3 = M := by rw [hm_prod]
  have hM_lt : M < ∏ k : Fin (r + 1), m k := by rw [hm_prod]; dsimp [M]; omega
  have hq_bound : ∀ k : Fin (r + 1), 3 * mixedRadixDigits m M k < m k := by
    intro k
    rw [← hM_eq, hdigits k, Nat.mul_div_cancel' (hdvd_three k)]
    have := hm_pos k
    omega
  have hq_last : 1 ≤ mixedRadixDigits m M (Fin.last r) := by
    rw [← hM_eq, hdigits (Fin.last r)]
    have := hm_ge4 (Fin.last r)
    omega
  have hprops := (prop_initial_segments hm_pos e hM_lt (by omega : 1 ≤ 3) hq_bound).1 hq_last
  refine ⟨initialSegment hm_pos e M, hprops.1, ?_⟩
  rw [hprops.2]
  have hn_mod1 : Fintype.card G % 3 = 1 := hmod1 _ dvd_rfl
  dsimp [M]
  omega

/-- If `p` is a prime divisor of `Fintype.card G` (`p = 3` or `p % 3 = 2`), pulling back an
interval of size `(p + 1) / 3` from `G ⧸ H ≃+ ZMod p` gives a `3`-incomplete subset of size
`((p + 1) / 3) * (Fintype.card G / p)` whose `3`-fold sumset has size
`(3 * ((p + 1) / 3) - 2) * (Fintype.card G / p)`. -/
theorem exists_prime_quotient_three_incomplete {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Fintype.card G) :
    ∃ A : Finset G,
      #A = ((p + 1) / 3) * (Fintype.card G / p) ∧
      #(3 • A) = (3 * ((p + 1) / 3) - 2) * (Fintype.card G / p) ∧
      #(3 • A) < Fintype.card G := by
  classical
  obtain ⟨H, hidx, _⟩ := exists_addSubgroup_index_eq_of_dvd hdvd
  have hQcard : Fintype.card (G ⧸ H) = p := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨eQ⟩ := exists_addEquiv_zmod_of_card_prime hp hQcard
  let k := (p + 1) / 3
  have hp2 := hp.two_le
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hklt : k < p := by dsimp [k]; omega
  have h3k_lt : 3 * k - 2 < p := by
    have hp_ne4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by decide)
    dsimp [k]
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0 | h1 | h2
    · have hp3 : p = 3 :=
        ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by omega)).symm
      omega
    · omega
    · omega
  have hbound : 3 * k - 3 + 1 < p := by omega
  obtain ⟨B₀, hB₀_card, h3B₀_card⟩ :=
    exists_zmod_interval_nsmul_card hp2 (by omega : 1 ≤ 3) hk1 hklt hbound
  let B : Finset (G ⧸ H) := B₀.map eQ.symm.toEmbedding
  have hB_card : #B = k := by rw [Finset.card_map, hB₀_card]
  have h3B_card : #(3 • B) = 3 * k - 2 := by
    rw [map_nsmul_addEquiv eQ.symm 3 B₀, Finset.card_map, h3B₀_card]
    omega
  have hphi := lemma_phi_inverse H (by omega : 1 ≤ 3) B
  let A := Finset.univ.filter (fun g : G ↦ QuotientAddGroup.mk' H g ∈ B)
  have hA_card : #A = k * (Fintype.card G / p) := by
    rw [hphi.1, hidx, hB_card, mul_comm]
  have h3A_card : #(3 • A) = (3 * k - 2) * (Fintype.card G / p) := by
    rw [hphi.2, hidx, h3B_card, mul_comm]
  have hlt : #(3 • A) < Fintype.card G := by
    rw [h3A_card]
    have hqp_pos : 0 < Fintype.card G / p :=
      Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hdvd) hp.pos
    calc (3 * k - 2) * (Fintype.card G / p)
        < p * (Fintype.card G / p) := Nat.mul_lt_mul_of_pos_right h3k_lt hqp_pos
      _ = Fintype.card G := Nat.mul_div_cancel' hdvd
  exact ⟨A, hA_card, h3A_card, hlt⟩

/-- Every divisor of `d > 0` is congruent to `1 mod 3` whenever `3 ∤ d` and `d` has no prime
divisors congruent to `2 mod 3`. -/
theorem mod_three_eq_one_of_not_three_dvd_of_no_prime_two_mod_three {d : ℕ} (hd_pos : 0 < d)
    (hno3 : ¬ 3 ∣ d) (hno2 : ∀ p : ℕ, p.Prime → p ∣ d → p % 3 ≠ 2) :
    d % 3 = 1 := by
  induction d using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
    · rfl
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp_not3 : p ≠ 3 := fun hp3 ↦ hno3 (hp3 ▸ hpdvd)
      have hp_not0 : p % 3 ≠ 0 := fun h0 ↦
        hp_not3 ((hp.eq_one_or_self_of_dvd 3
          (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by omega)).symm
      have hp_not2 : p % 3 ≠ 2 := hno2 p hp hpdvd
      have hp_mod1 : p % 3 = 1 := by omega
      obtain ⟨q, rfl⟩ := hpdvd
      have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hd_pos
      have hq_lt : q < p * q := by
        have := hp.two_le
        nlinarith
      have hq_mod1 : q % 3 = 1 :=
        ih q hq_lt hq_pos (fun h3q ↦ hno3 (dvd_mul_of_dvd_right h3q p))
          (fun r hr hrdvd ↦ hno2 r hr (dvd_mul_of_dvd_right hrdvd p))
      rw [Nat.mul_mod, hp_mod1, hq_mod1]

/-- For `0 < n`, `n` has no divisors congruent to `2 mod 3` iff `n` has no prime divisors
congruent to `2 mod 3`. -/
theorem forall_dvd_mod_three_ne_two_iff {n : ℕ} (hn : 0 < n) :
    (∀ d : ℕ, d ∣ n → d % 3 ≠ 2) ↔ (∀ p : ℕ, p.Prime → p ∣ n → p % 3 ≠ 2) := by
  refine ⟨fun hall p _ hpd ↦ hall p hpd, fun hno2 d hd hd2 ↦ ?_⟩
  by_cases h3 : 3 ∣ d
  · omega
  · have h1 := mod_three_eq_one_of_not_three_dvd_of_no_prime_two_mod_three
      (Nat.pos_of_dvd_of_pos hd hn) h3 (fun p hp hpd ↦ hno2 p hp (hpd.trans hd))
    omega

private lemma ge_least_prime_of_mod_eq_two {n d p : ℕ} (hd_dvd : d ∣ n) (hd_mod : d % 3 = 2)
    (hleast : ∀ q : ℕ, q.Prime → q ∣ n → q % 3 = 2 → p ≤ q) :
    p ≤ d := by
  have hd_pos : 0 < d := by omega
  have hex_prime2 : ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q % 3 = 2 := by
    by_contra hnone
    push Not at hnone
    exact (forall_dvd_mod_three_ne_two_iff hd_pos).mpr hnone d dvd_rfl hd_mod
  obtain ⟨q, hq_prime, hq_dvd_d, hq_mod2⟩ := hex_prime2
  exact (hleast q hq_prime (hq_dvd_d.trans hd_dvd) hq_mod2).trans (Nat.le_of_dvd hd_pos hq_dvd_d)

/-- When `p` is the least prime divisor of `n = Fintype.card G` with `p % 3 = 2`,
`hCriticalNumber G 3 = ((p + 1) * n) / (3 * p) + 1`. -/
theorem hCriticalNumber_three_of_least_prime_two_mod_three {G : Type*} [AddCommGroup G]
    [Fintype G] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Fintype.card G) (hp_mod : p % 3 = 2)
    (hleast : ∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q % 3 = 2 → p ≤ q) :
    hCriticalNumber G 3 = ((p + 1) * Fintype.card G) / (3 * p) + 1 := by
  classical
  have hn_ge2 : 2 ≤ Fintype.card G :=
    le_trans hp.two_le (Nat.le_of_dvd Fintype.card_pos hp_dvd)
  have hp1_div3 : 3 ∣ p + 1 := by omega
  let target := ((p + 1) / 3) * (Fintype.card G / p)
  have htarget_eq : target = ((p + 1) * Fintype.card G) / (3 * p) := by
    obtain ⟨a, ha⟩ := hp1_div3
    obtain ⟨b, hb⟩ := hp_dvd
    have hp_pos := hp.pos
    have hmul : (p + 1) * Fintype.card G = (3 * p) * (a * b) := by
      rw [ha, hb]; ring
    have ha_eq : (p + 1) / 3 = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
    have hb_eq : Fintype.card G / p = b := by rw [hb, Nat.mul_div_cancel_left _ hp_pos]
    dsimp [target]
    rw [ha_eq, hb_eq, hmul, Nat.mul_div_cancel_left _ (by positivity)]
  rw [← htarget_eq]
  obtain ⟨Awit, hAwit_card, _, hAwit_lt⟩ := exists_prime_quotient_three_incomplete hp hp_dvd
  have hlower : ∃ A : Finset G, #A = target ∧ 3 • A ≠ Finset.univ :=
    ⟨Awit, hAwit_card, fun huniv ↦ by rw [huniv, Finset.card_univ] at hAwit_lt; omega⟩
  by_contra hne_crit
  have hgt : target + 1 < hCriticalNumber G 3 := by
    by_contra hle
    have hle' : hCriticalNumber G 3 ≤ target + 1 := by omega
    rcases eq_or_lt_of_le hle' with heq | hlt
    · exact hne_crit heq
    · have hle_t : hCriticalNumber G 3 ≤ target := by omega
      exact hlower.choose_spec.2
        (nsmul_eq_univ_of_hCriticalNumber_le (by rw [hlower.choose_spec.1]; exact hle_t))
  obtain ⟨A, hinc, hA_max⟩ :=
    exists_isHIncomplete_card_eq_hCriticalNumber_sub_one hn_ge2 (by omega : 1 ≤ 3)
  let H := AddAction.stabilizer G (3 • A)
  let K := (3 • A).addStabilizer
  let d := Fintype.card (G ⧸ H)
  let k₁ := #(A.image (QuotientAddGroup.mk' H))
  let k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
  have hlem : A + K = A ∧ (3 • A) + K = 3 • A ∧ #A = k₁ * #K ∧ #(3 • A) = k₂ * #K ∧
      Fintype.card G = d * #K ∧ 3 * k₁ - 3 + 1 ≤ k₂ ∧ k₂ < d :=
    lemma_k2_ge (by omega : 1 ≤ 3) hinc hA_max
  rcases hlem with ⟨_, _, hcardA, _, hcardG, hk2_ge, hk2_lt⟩
  have hd_dvd : d ∣ Fintype.card G := ⟨#K, hcardG⟩
  have hd_pos : 0 < d := Fintype.card_pos
  have hK_eq : #K = Fintype.card G / d := by
    rw [hcardG, Nat.mul_div_cancel_left _ hd_pos]
  have hk1_bound : 3 * k₁ ≤ d + 1 := by omega
  have hA_le : #A ≤ target := by
    rw [hcardA, hK_eq]
    by_cases hd2 : d % 3 = 2
    · have hp_le_d : p ≤ d := ge_least_prime_of_mod_eq_two hd_dvd hd2 hleast
      have hmul_le : 3 * p * (k₁ * (Fintype.card G / d)) ≤ 3 * p * target := by
        have h1 : 3 * k₁ ≤ d + 1 := hk1_bound
        have h2 : d * (Fintype.card G / d) = Fintype.card G := Nat.mul_div_cancel' hd_dvd
        have h3 : 3 * ((p + 1) / 3) = p + 1 := Nat.mul_div_cancel' hp1_div3
        have h4 : p * (Fintype.card G / p) = Fintype.card G := Nat.mul_div_cancel' hp_dvd
        calc 3 * p * (k₁ * (Fintype.card G / d))
            = p * ((3 * k₁) * (Fintype.card G / d)) := by ring
          _ ≤ p * ((d + 1) * (Fintype.card G / d)) := by gcongr
          _ = p * (Fintype.card G + Fintype.card G / d) := by rw [add_mul, one_mul, h2]
          _ = p * Fintype.card G + p * (Fintype.card G / d) := by ring
          _ ≤ p * Fintype.card G + Fintype.card G := by
              have hpn : p * (Fintype.card G / d) ≤ d * (Fintype.card G / d) :=
                Nat.mul_le_mul_right _ hp_le_d
              rw [h2] at hpn
              omega
          _ = (p + 1) * Fintype.card G := by ring
          _ = (3 * ((p + 1) / 3)) * (p * (Fintype.card G / p)) := by rw [h3, h4]
          _ = 3 * p * (((p + 1) / 3) * (Fintype.card G / p)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul_le (by have := hp.pos; positivity)
    · have hk1_le : 3 * k₁ ≤ d := by omega
      have h1 : 3 * (k₁ * (Fintype.card G / d)) ≤ Fintype.card G := by
        calc 3 * (k₁ * (Fintype.card G / d)) = (3 * k₁) * (Fintype.card G / d) := by ring
          _ ≤ d * (Fintype.card G / d) := Nat.mul_le_mul_right _ hk1_le
          _ = Fintype.card G := Nat.mul_div_cancel' hd_dvd
      have h2 : Fintype.card G / 3 ≤ target := by
        have h4 : Fintype.card G < 3 * target + 3 := by
          have h5 : 3 * ((p + 1) / 3) = p + 1 := Nat.mul_div_cancel' hp1_div3
          have h6 : p * (Fintype.card G / p) = Fintype.card G := Nat.mul_div_cancel' hp_dvd
          have hnp_pos : 1 ≤ Fintype.card G / p :=
            Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hp_dvd) hp.pos
          have : 3 * target = Fintype.card G + Fintype.card G / p := by
            calc 3 * target
                = (3 * ((p + 1) / 3)) * (Fintype.card G / p) := by dsimp [target]; ring
              _ = (p + 1) * (Fintype.card G / p) := by rw [h5]
              _ = p * (Fintype.card G / p) + Fintype.card G / p := by ring
              _ = Fintype.card G + Fintype.card G / p := by rw [h6]
          omega
        omega
      have hle_div : k₁ * (Fintype.card G / d) ≤ Fintype.card G / 3 := by omega
      exact hle_div.trans h2
  omega

/-- When `n = Fintype.card G` has no prime divisors congruent to `2 mod 3`,
`hCriticalNumber G 3 = n / 3 + 1`. -/
theorem hCriticalNumber_three_of_no_prime_two_mod_three {G : Type*} [AddCommGroup G] [Fintype G]
    (hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2) :
    hCriticalNumber G 3 = Fintype.card G / 3 + 1 := by
  classical
  have hn_pos : 1 ≤ Fintype.card G := Fintype.card_pos
  rcases eq_or_lt_of_le hn_pos with h1 | hn2
  · rw [hCriticalNumber_of_card_eq_one h1.symm, ← h1]
  · have hn3 : 3 ≤ Fintype.card G := by
      by_contra hlt3
      have hn_eq2 : Fintype.card G = 2 := by omega
      exact hno2 2 Nat.prime_two (by rw [hn_eq2]) (by decide)
    have hlower : ∃ A : Finset G, #A = Fintype.card G / 3 ∧ 3 • A ≠ Finset.univ := by
      by_cases h3 : 3 ∣ Fintype.card G
      · obtain ⟨A, hA_card, _, h3A_lt⟩ :=
          exists_prime_quotient_three_incomplete (by decide : Nat.Prime 3) h3
        refine ⟨A, by simpa using hA_card, fun huniv ↦ ?_⟩
        rw [huniv, Finset.card_univ] at h3A_lt
        omega
      · have hmod1 : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1 := fun d hd ↦
          mod_three_eq_one_of_not_three_dvd_of_no_prime_two_mod_three
            (Nat.pos_of_dvd_of_pos hd Fintype.card_pos)
            (fun h3d ↦ h3 (h3d.trans hd))
            (fun p hp hpd ↦ hno2 p hp (hpd.trans hd))
        obtain ⟨A, hA_card, h3A_card⟩ := exists_one_mod_three_incomplete_n_sub_three hn2 hmod1
        have hn_mod1 : Fintype.card G % 3 = 1 := hmod1 _ dvd_rfl
        have hdiv : (Fintype.card G - 1) / 3 = Fintype.card G / 3 := by omega
        refine ⟨A, hA_card.trans hdiv, fun huniv ↦ ?_⟩
        rw [huniv, Finset.card_univ] at h3A_card
        omega
    refine hCriticalNumber_eq_succ_of_complete_and_incomplete
      (by omega : 1 ≤ Fintype.card G / 3) ?_ hlower
    by_contra hnot_upper
    push Not at hnot_upper
    have hgt : Fintype.card G / 3 + 1 < hCriticalNumber G 3 := by
      by_contra hle
      have hle' : hCriticalNumber G 3 ≤ Fintype.card G / 3 + 1 := by omega
      obtain ⟨B, hB_ge, hB_ne⟩ := hnot_upper
      exact hB_ne (nsmul_eq_univ_of_hCriticalNumber_le (hle'.trans hB_ge))
    obtain ⟨A, hinc, hA_max⟩ :=
      exists_isHIncomplete_card_eq_hCriticalNumber_sub_one hn2 (by omega : 1 ≤ 3)
    let H := AddAction.stabilizer G (3 • A)
    let K := (3 • A).addStabilizer
    let d := Fintype.card (G ⧸ H)
    let k₁ := #(A.image (QuotientAddGroup.mk' H))
    let k₂ := #((3 • A).image (QuotientAddGroup.mk' H))
    have hlem : A + K = A ∧ (3 • A) + K = 3 • A ∧ #A = k₁ * #K ∧ #(3 • A) = k₂ * #K ∧
        Fintype.card G = d * #K ∧ 3 * k₁ - 3 + 1 ≤ k₂ ∧ k₂ < d :=
      lemma_k2_ge (by omega : 1 ≤ 3) hinc hA_max
    rcases hlem with ⟨_, _, hcardA, _, hcardG, hk2_ge, hk2_lt⟩
    have hd_dvd : d ∣ Fintype.card G := ⟨#K, hcardG⟩
    have hd_not2 : d % 3 ≠ 2 :=
      (forall_dvd_mod_three_ne_two_iff Fintype.card_pos).mpr hno2 d hd_dvd
    have hk1_bound : 3 * k₁ ≤ d + 1 := by omega
    have hk1_le : 3 * k₁ ≤ d := by omega
    have h3A_le_n : 3 * #A ≤ Fintype.card G := by
      calc 3 * #A = (3 * k₁) * #K := by rw [hcardA]; ring
        _ ≤ d * #K := Nat.mul_le_mul_right _ hk1_le
        _ = Fintype.card G := hcardG.symm
    omega

/-- **Proposition 4.1**: Suppose `G` is a finite additive abelian group of order
`n = Fintype.card G`. If `n` has prime divisors congruent to `2 mod 3` and `p` is the smallest
such prime divisor, then `hCriticalNumber G 3 = ((p + 1) * n) / (3 * p) + 1`; otherwise
`hCriticalNumber G 3 = n / 3 + 1`. -/
theorem prop_three_critical (G : Type*) [AddCommGroup G] [Fintype G] :
    (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 = 2 →
      (∀ q : ℕ, q.Prime → q ∣ Fintype.card G → q % 3 = 2 → p ≤ q) →
      hCriticalNumber G 3 = ((p + 1) * Fintype.card G) / (3 * p) + 1) ∧
    ((¬ ∃ p : ℕ, p.Prime ∧ p ∣ Fintype.card G ∧ p % 3 = 2) →
      hCriticalNumber G 3 = Fintype.card G / 3 + 1) := by
  refine ⟨fun p hp hpd hp2 hleast ↦
    hCriticalNumber_three_of_least_prime_two_mod_three hp hpd hp2 hleast,
    fun hnone ↦ hCriticalNumber_three_of_no_prime_two_mod_three fun p hp hpd hp2 ↦
      hnone ⟨p, hp, hpd, hp2⟩⟩

end ThreeCritical

end Papers.arxiv_2211_13678
