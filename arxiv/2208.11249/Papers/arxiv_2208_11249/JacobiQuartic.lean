module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva, James A. Sellers,
   "Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions",
   arXiv:2208.11249, https://arxiv.org/abs/2208.11249, DOI:
   https://doi.org/10.1007/s11139-022-00660-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11249.ThetaQuotients

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Jacobi's Quartic Theta and Pentagonal Identities

Elementary formal power series proofs over an arbitrary commutative ring `R` of:

* `ramanujanPhi_sq_eq_expand_two_add_four_X_mul_psi_sq`:
  $\varphi(q)^2 = \varphi(q^2)^2 + 4 q \psi(q^4)^2$, proved via the parity bijection on
  $\mathbb{Z} \times \mathbb{Z}$.
* `ramanujanPhi_mul_expand_two_psi`: $\varphi(q) \psi(q^2) = \psi(q)^2$.
* `ramanujanPhi_pow_four_sub_rescale_neg_one`:
  $\varphi(q)^4 - \varphi(-q)^4 = 16 q \psi(q^2)^4$.
* `jacobi_quartic_pentagonal`:
  $f_2^{24} = f_1^{16} f_4^8 + 16 q f_1^8 f_4^{16}$.

## Source correspondence

Supports the companion internal congruence $A(27n+17) \equiv -A(3n+2) \pmod 3$ in
`InternalCongruences`, used in the induction proofs of Theorems 3.2 and 3.3 of
`main.tex` (`arXiv:2208.11249`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries

private lemma expand_mul_eq_jq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

section JacobiQuartic

private lemma card_sq_eq (N k : ℕ) (hNk : k ≤ N) :
    ((Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (k : ℤ))).card =
      if k = 0 then 1 else if Nat.sqrt k ^ 2 = k then 2 else 0 := by
  split_ifs with hk hsq
  · subst hk
    rw [Nat.cast_zero]
    have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (0 : ℤ)) = {0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, sq_eq_zero_iff]
      constructor
      · intro h; exact h.2
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [hset, Finset.card_singleton]
  · set s : ℕ := Nat.sqrt k
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0] at hsq
      exact hk (by omega)
    have hs_le : s ≤ N := by
      have : s ≤ s ^ 2 := by nlinarith
      omega
    have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (k : ℤ)) =
        {(s : ℤ), -(s : ℤ)} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hm⟩
        have hdiff : (m - s) * (m + s) = 0 := by
          have hs2 : (s : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast hsq
          nlinarith
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          exact_mod_cast hsq
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [neg_sq]; exact_mod_cast hsq
    rw [hset, Finset.card_pair (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _ hm
    have hm' : m.natAbs ^ 2 = k := by
      have h1 : ((m.natAbs : ℤ) ^ 2) = (k : ℤ) := by
        rw [Int.natAbs_sq]; exact hm
      exact_mod_cast h1
    have hsqrt : Nat.sqrt k = m.natAbs := by rw [← hm', sq, Nat.sqrt_eq]
    exact hsq (by rw [hsqrt, hm'])

private lemma coeff_ramanujanPhi_eq_card (R : Type*) [CommRing R] (N k : ℕ) (hNk : k ≤ N) :
    coeff k (ramanujanPhi R) =
      (((Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (k : ℤ))).card : R) := by
  rw [card_sq_eq N k hNk, coeff_ramanujanPhi]
  split_ifs
  · simp
  · simp
  · simp

private lemma coeff_ramanujanPhi_sq_eq_card (R : Type*) [CommRing R] (N n : ℕ) (hNn : n ≤ N) :
    coeff n (ramanujanPhi R ^ 2) =
      ((((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
        (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))).card : R) := by
  rw [sq, coeff_mul]
  have hsum :
      (((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
          (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))).card =
        ∑ p ∈ Finset.antidiagonal n,
          ((Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (p.1 : ℤ))).card *
          ((Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (p.2 : ℤ))).card := by
    have hbi :
        ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
            (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)) =
          (Finset.antidiagonal n).biUnion (fun ab ↦
            ((Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (ab.1 : ℤ))) ×ˢ
            ((Finset.Icc (-(N : ℤ)) N).filter (fun m : ℤ ↦ m ^ 2 = (ab.2 : ℤ)))) := by
      ext ⟨m₁, m₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_antidiagonal]
      constructor
      · rintro ⟨⟨hm₁, hm₂⟩, hsum⟩
        refine ⟨(m₁.natAbs ^ 2, m₂.natAbs ^ 2), ?_, ⟨hm₁, ?_⟩, ⟨hm₂, ?_⟩⟩
        · have : ((m₁.natAbs ^ 2 + m₂.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
            rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
            exact hsum
          exact_mod_cast this
        · rw [Nat.cast_pow, Int.natAbs_sq]
        · rw [Nat.cast_pow, Int.natAbs_sq]
      · rintro ⟨⟨a, b⟩, hab, ⟨hm₁, ha⟩, ⟨hm₂, hb⟩⟩
        refine ⟨⟨hm₁, hm₂⟩, ?_⟩
        rw [ha, hb]; exact_mod_cast hab
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun ab _ ↦ Finset.card_product _ _
    · intro ab₁ _ ab₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      apply hne
      ext
      · exact_mod_cast (hp₁.1.2.symm.trans hp₂.1.2)
      · exact_mod_cast (hp₁.2.2.symm.trans hp₂.2.2)
  rw [hsum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have h1 : ab.1 ≤ N := by have := Finset.mem_antidiagonal.mp hab; omega
  have h2 : ab.2 ≤ N := by have := Finset.mem_antidiagonal.mp hab; omega
  rw [Nat.cast_mul, coeff_ramanujanPhi_eq_card R N ab.1 h1, coeff_ramanujanPhi_eq_card R N ab.2 h2]

private lemma card_tri_eq_two (N k t : ℕ) (hNk : k + 1 ≤ N) (ht : t * (t + 1) / 2 = k) :
    ((Finset.Icc (-(N : ℤ)) N).filter (fun a : ℤ ↦ a * (a + 1) = 2 * (k : ℤ))).card = 2 := by
  have ht_nat : t * (t + 1) = 2 * k := by
    have hdiv : 2 ∣ t * (t + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self t)
    have := Nat.mul_div_cancel' hdiv
    rw [ht] at this
    exact this.symm
  have ht2 : (t : ℤ) * ((t : ℤ) + 1) = 2 * (k : ℤ) := by exact_mod_cast ht_nat
  have ht_le : t ≤ k := by
    rcases t with _ | t'
    · omega
    · nlinarith [ht_nat]
  have hset : (Finset.Icc (-(N : ℤ)) N).filter (fun a : ℤ ↦ a * (a + 1) = 2 * (k : ℤ)) =
      {(t : ℤ), -((t : ℤ) + 1)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ha⟩
      have hfac : (a - t) * (a + t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; omega
      · right; omega
    · rintro (rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, ht2⟩
      · exact ⟨⟨by omega, by omega⟩, by nlinarith⟩
  rw [hset, Finset.card_pair (by omega)]

private lemma card_tri_eq_zero (N k : ℕ) (htri : ¬ ∃ t : ℕ, t * (t + 1) / 2 = k) :
    ((Finset.Icc (-(N : ℤ)) N).filter (fun a : ℤ ↦ a * (a + 1) = 2 * (k : ℤ))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  apply htri
  by_cases ha0 : 0 ≤ a
  · refine ⟨a.toNat, ?_⟩
    have h1 : ((a.toNat : ℤ) * ((a.toNat : ℤ) + 1)) = 2 * (k : ℤ) := by
      rw [Int.toNat_of_nonneg ha0]; exact ha
    have h2 : a.toNat * (a.toNat + 1) = 2 * k := by exact_mod_cast h1
    omega
  · refine ⟨(-a - 1).toNat, ?_⟩
    have h1 : (((-a - 1).toNat : ℤ) * (((-a - 1).toNat : ℤ) + 1)) = 2 * (k : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]; nlinarith
    have h2 : (-a - 1).toNat * ((-a - 1).toNat + 1) = 2 * k := by exact_mod_cast h1
    omega

private lemma two_mul_coeff_ramanujanPsi_eq_card (R : Type*) [CommRing R] (N k : ℕ)
    (hNk : k + 1 ≤ N) :
    2 * coeff k (ramanujanPsi R) =
      (((Finset.Icc (-(N : ℤ)) N).filter (fun a : ℤ ↦ a * (a + 1) = 2 * (k : ℤ))).card : R) := by
  by_cases h : ∃ t : ℕ, t * (t + 1) / 2 = k
  · obtain ⟨t, ht⟩ := h
    rw [card_tri_eq_two N k t hNk ht, ← ht, coeff_ramanujanPsi_tri]; simp
  · rw [card_tri_eq_zero N k h, coeff_ramanujanPsi_eq_zero R (fun t h' ↦ h ⟨t, h'⟩)]; simp

private lemma four_mul_coeff_ramanujanPsi_sq_eq_card (R : Type*) [CommRing R] (N r : ℕ)
    (hNr : r + 1 ≤ N) :
    4 * coeff r (ramanujanPsi R ^ 2) =
      ((((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
        (fun p : ℤ × ℤ ↦ p.1 * (p.1 + 1) + p.2 * (p.2 + 1) = 2 * (r : ℤ))).card : R) := by
  rw [sq, coeff_mul, Finset.mul_sum]
  have hsum :
      (((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
          (fun p : ℤ × ℤ ↦ p.1 * (p.1 + 1) + p.2 * (p.2 + 1) = 2 * (r : ℤ))).card =
        ∑ ab ∈ Finset.antidiagonal r,
          ((Finset.Icc (-(N : ℤ)) N).filter (fun a : ℤ ↦ a * (a + 1) = 2 * (ab.1 : ℤ))).card *
          ((Finset.Icc (-(N : ℤ)) N).filter (fun b : ℤ ↦ b * (b + 1) = 2 * (ab.2 : ℤ))).card := by
    have hbi :
        ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
            (fun p : ℤ × ℤ ↦ p.1 * (p.1 + 1) + p.2 * (p.2 + 1) = 2 * (r : ℤ)) =
          (Finset.antidiagonal r).biUnion (fun ab ↦
            ((Finset.Icc (-(N : ℤ)) N).filter (fun a : ℤ ↦ a * (a + 1) = 2 * (ab.1 : ℤ))) ×ˢ
            ((Finset.Icc (-(N : ℤ)) N).filter (fun b : ℤ ↦ b * (b + 1) = 2 * (ab.2 : ℤ)))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_antidiagonal]
      constructor
      · rintro ⟨⟨ha, hb⟩, hsum⟩
        have ha_nonneg : 0 ≤ a * (a + 1) := by nlinarith [sq_nonneg a]
        have hb_nonneg : 0 ≤ b * (b + 1) := by nlinarith [sq_nonneg b]
        have ha_even : 2 ∣ a * (a + 1) := by
          rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (a + 1), by rw [hk]; ring⟩
          · exact ⟨a * (k + 1), by rw [hk]; ring⟩
        have hb_even : 2 ∣ b * (b + 1) := by
          rcases Int.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (b + 1), by rw [hk]; ring⟩
          · exact ⟨b * (k + 1), by rw [hk]; ring⟩
        obtain ⟨u, hu⟩ := ha_even
        obtain ⟨v, hv⟩ := hb_even
        have hu0 : 0 ≤ u := by omega
        have hv0 : 0 ≤ v := by omega
        refine ⟨(u.toNat, v.toNat), ?_, ⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
        · have : ((u.toNat + v.toNat : ℕ) : ℤ) = (r : ℤ) := by
            push_cast; rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv0]; omega
          exact_mod_cast this
        · rw [Int.toNat_of_nonneg hu0]; exact hu
        · rw [Int.toNat_of_nonneg hv0]; exact hv
      · rintro ⟨⟨u, v⟩, huv, ⟨ha, hu⟩, ⟨hb, hv⟩⟩
        refine ⟨⟨ha, hb⟩, ?_⟩
        rw [hu, hv]; have : (u : ℤ) + (v : ℤ) = (r : ℤ) := by exact_mod_cast huv
        omega
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun ab _ ↦ Finset.card_product _ _
    · intro ab₁ _ ab₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
      apply hne
      ext
      · have : 2 * (ab₁.1 : ℤ) = 2 * (ab₂.1 : ℤ) := hp₁.1.2.symm.trans hp₂.1.2
        omega
      · have : 2 * (ab₁.2 : ℤ) = 2 * (ab₂.2 : ℤ) := hp₁.2.2.symm.trans hp₂.2.2
        omega
  rw [hsum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have h1 : ab.1 + 1 ≤ N := by have := Finset.mem_antidiagonal.mp hab; omega
  have h2 : ab.2 + 1 ≤ N := by have := Finset.mem_antidiagonal.mp hab; omega
  calc (4 : R) * (coeff ab.1 (ramanujanPsi R) * coeff ab.2 (ramanujanPsi R))
      = (2 * coeff ab.1 (ramanujanPsi R)) * (2 * coeff ab.2 (ramanujanPsi R)) := by ring
    _ = _ := by
        rw [Nat.cast_mul, two_mul_coeff_ramanujanPsi_eq_card R N ab.1 h1,
          two_mul_coeff_ramanujanPsi_eq_card R N ab.2 h2]

private lemma even_sum_of_sq_add_sq_eq_two_mul {x y : ℤ} {r : ℕ}
    (h : x ^ 2 + y ^ 2 = ((2 * r : ℕ) : ℤ)) : 2 ∣ x + y := by
  have hr : x ^ 2 + y ^ 2 = 2 * (r : ℤ) := by push_cast at h; exact h
  rcases Int.even_or_odd (x + y) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, by omega⟩
  · exfalso
    have hsq : (x + y) ^ 2 = 2 * (r : ℤ) + 2 * x * y := by nlinarith
    have hodd : (x + y) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by rw [hk]; ring
    have hev : 2 * (k ^ 2 + k) * 2 + 1 = 2 * ((r : ℤ) + x * y) := by linarith
    omega

private lemma odd_sum_of_sq_add_sq_eq_four_mul_add_one {x y : ℤ} {r : ℕ}
    (h : x ^ 2 + y ^ 2 = ((4 * r + 1 : ℕ) : ℤ)) : 2 ∣ x + y - 1 := by
  have hr : x ^ 2 + y ^ 2 = 4 * (r : ℤ) + 1 := by push_cast at h; exact h
  rcases Int.even_or_odd (x + y) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exfalso
    have hsq : (x + y) ^ 2 = 4 * (r : ℤ) + 1 + 2 * x * y := by nlinarith
    have hev : (x + y) ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    have hcon : 2 * (2 * k ^ 2) = 2 * (2 * (r : ℤ) + x * y) + 1 := by linarith
    omega
  · exact ⟨k, by omega⟩

/-- Two-square parity dissection identity over any commutative ring `R`:
$\varphi(q)^2 = \varphi(q^2)^2 + 4 q \psi(q^4)^2$. -/
theorem ramanujanPhi_sq_eq_expand_two_add_four_X_mul_psi_sq (R : Type*) [CommRing R] :
    ramanujanPhi R ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
        4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2 := by
  ext n
  rw [map_add, ← map_pow, ← map_pow, mul_assoc, coeff_ofNat_mul]
  set N : ℕ := n + 1
  have hNn : n ≤ N := Nat.le_succ n
  rw [coeff_ramanujanPhi_sq_eq_card R N n hNn]
  have hmod : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod with hev | h1 | h3
  · obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero hev
    rw [coeff_expand_mul 2 (NeZero.ne 2), coeff_ramanujanPhi_sq_eq_card R N r (by omega)]
    have hodd : coeff (2 * r) (X * expand 4 (NeZero.ne 4) (ramanujanPsi R ^ 2)) = 0 := by
      rcases r with _ | r'
      · simp
      · rw [show 2 * (r' + 1) = (2 * r' + 1) + 1 by omega, coeff_succ_X_mul,
          coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)]
    rw [hodd, mul_zero, add_zero]
    congr 1
    refine Finset.card_bij (fun p _ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨a, ha⟩ := even_sum_of_sq_add_sq_eq_two_mul hp.2
      have hb : ∃ b : ℤ, p.1 - p.2 = 2 * b := ⟨a - p.2, by omega⟩
      obtain ⟨b, hb⟩ := hb
      have ha' : (p.1 + p.2) / 2 = a := by omega
      have hb' : (p.1 - p.2) / 2 = b := by omega
      rw [ha', hb']
      have hr : p.1 ^ 2 + p.2 ^ 2 = 2 * (r : ℤ) := by have := hp.2; push_cast at this; exact this
      have hsum : a ^ 2 + b ^ 2 = (r : ℤ) := by nlinarith
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsum⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      have hpar1 := even_sum_of_sq_add_sq_eq_two_mul hp₁.2
      have hpar2 := even_sum_of_sq_add_sq_eq_two_mul hp₂.2
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      refine ⟨(q.1 + q.2, q.1 - q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hsum : (q.1 + q.2) ^ 2 + (q.1 - q.2) ^ 2 = (2 * r : ℕ) := by
          push_cast; nlinarith [hq.2]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsum⟩ <;>
          nlinarith [sq_nonneg (q.1 + q.2), sq_nonneg (q.1 - q.2)]
      · ext <;> dsimp only <;> omega
  · obtain ⟨r, rfl⟩ : ∃ r, n = 4 * r + 1 := ⟨n / 4, by omega⟩
    rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega), zero_add,
      coeff_succ_X_mul, coeff_expand_mul 4 (NeZero.ne 4),
      four_mul_coeff_ramanujanPsi_sq_eq_card R N r (by omega)]
    congr 1
    refine Finset.card_bij (fun p _ ↦ ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨a, ha⟩ := odd_sum_of_sq_add_sq_eq_four_mul_add_one hp.2
      have hb : ∃ b : ℤ, p.1 - p.2 - 1 = 2 * b := ⟨a - p.2, by omega⟩
      obtain ⟨b, hb⟩ := hb
      have ha' : (p.1 + p.2 - 1) / 2 = a := by omega
      have hb' : (p.1 - p.2 - 1) / 2 = b := by omega
      rw [ha', hb']
      have hr : p.1 ^ 2 + p.2 ^ 2 = 4 * (r : ℤ) + 1 := by
        have := hp.2; push_cast at this; exact this
      have hsum : a * (a + 1) + b * (b + 1) = 2 * (r : ℤ) := by nlinarith
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsum⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      have h1 := odd_sum_of_sq_add_sq_eq_four_mul_add_one hp₁.2
      have h2 := odd_sum_of_sq_add_sq_eq_four_mul_add_one hp₂.2
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      refine ⟨(q.1 + q.2 + 1, q.1 - q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hsum : (q.1 + q.2 + 1) ^ 2 + (q.1 - q.2) ^ 2 = (4 * r + 1 : ℕ) := by
          push_cast; nlinarith [hq.2]
        refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsum⟩ <;>
          nlinarith [sq_nonneg (q.1 + q.2 + 1), sq_nonneg (q.1 - q.2)]
      · ext <;> dsimp only <;> omega
  · obtain ⟨r, rfl⟩ : ∃ r, n = 4 * r + 3 := ⟨n / 4, by omega⟩
    rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega), zero_add,
      show 4 * r + 3 = (4 * r + 2) + 1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), mul_zero]
    have hempty : ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
        (fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = ((4 * r + 2 + 1 : ℕ) : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      have hp' : p.1 ^ 2 + p.2 ^ 2 = 4 * (r : ℤ) + 3 := by push_cast at hp; linarith
      rcases Int.even_or_odd p.1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Int.even_or_odd p.2 with ⟨b, hb⟩ | ⟨b, hb⟩
      · have hcon : 4 * (a ^ 2 + b ^ 2) = 4 * (r : ℤ) + 3 := by rw [ha, hb] at hp'; linarith
        omega
      · have hcon : 4 * (a ^ 2 + b ^ 2 + b) + 1 = 4 * (r : ℤ) + 3 := by
          rw [ha, hb] at hp'; linarith
        omega
      · have hcon : 4 * (a ^ 2 + a + b ^ 2) + 1 = 4 * (r : ℤ) + 3 := by
          rw [ha, hb] at hp'; linarith
        omega
      · have hcon : 4 * (a ^ 2 + a + b ^ 2 + b) + 2 = 4 * (r : ℤ) + 3 := by
          rw [ha, hb] at hp'; linarith
        omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Classical theta product relation $\varphi(q) \psi(q^2) = \psi(q)^2$. -/
theorem ramanujanPhi_mul_expand_two_psi (R : Type*) [CommRing R] :
    ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPsi R) = ramanujanPsi R ^ 2 := by
  set P := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) P
  set E4 := expand 4 (NeZero.ne 4) P
  have hphi : ramanujanPhi R * P ^ 2 * E4 ^ 2 = E2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have hpsi1 : P * ramanujanPsi R = E2 ^ 2 := pentagonalSeries_mul_ramanujanPsi (R := R)
  have hpsi2 : E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R) = E4 ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hpsi1
    rw [map_mul, map_pow, expand_mul_eq_jq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h
    exact h
  have hu : IsUnit (P ^ 2 * E2 * E4 ^ 2) :=
    (((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 2))).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2)
  refine hu.mul_right_cancel ?_
  calc ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPsi R) * (P ^ 2 * E2 * E4 ^ 2)
      = (ramanujanPhi R * P ^ 2 * E4 ^ 2) * (E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) := by
          ring
    _ = E2 ^ 5 * E4 ^ 2 := by rw [hphi, hpsi2]
    _ = (P * ramanujanPsi R) ^ 2 * (E2 * E4 ^ 2) := by rw [hpsi1]; ring
    _ = ramanujanPsi R ^ 2 * (P ^ 2 * E2 * E4 ^ 2) := by ring

/-- Jacobi's quartic theta identity over any commutative ring `R`:
$\varphi(q)^4 - \varphi(-q)^4 = 16 q \psi(q^2)^4$. -/
theorem ramanujanPhi_pow_four_sub_rescale_neg_one (R : Type*) [CommRing R] :
    ramanujanPhi R ^ 4 - rescale (-1) (ramanujanPhi R) ^ 4 =
      16 * X * expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 4 := by
  have hpos := ramanujanPhi_sq_eq_expand_two_add_four_X_mul_psi_sq R
  have hneg : rescale (-1) (ramanujanPhi R) ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 -
        4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2 := by
    have h := congrArg (rescale (-1)) hpos
    have h2 : rescale (-1) (expand 2 (NeZero.ne 2) (ramanujanPhi R)) =
        expand 2 (NeZero.ne 2) (ramanujanPhi R) := by
      rw [rescale_expand, (show Even 2 from ⟨1, rfl⟩).neg_one_pow, rescale_one]; rfl
    have h4 : rescale (-1) (expand 4 (NeZero.ne 4) (ramanujanPsi R)) =
        expand 4 (NeZero.ne 4) (ramanujanPsi R) := by
      rw [rescale_expand, (show Even 4 from ⟨2, rfl⟩).neg_one_pow, rescale_one]; rfl
    simp only [map_add, map_mul, map_pow, map_ofNat, rescale_X, h2, h4, map_neg, map_one] at h
    rw [h]; ring
  have hprod : expand 2 (NeZero.ne 2) (ramanujanPhi R) *
      expand 4 (NeZero.ne 4) (ramanujanPsi R) = expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (ramanujanPhi_mul_expand_two_psi R)
    rw [map_mul, map_pow, expand_mul_eq_jq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h
    exact h
  calc ramanujanPhi R ^ 4 - rescale (-1) (ramanujanPhi R) ^ 4
      = (ramanujanPhi R ^ 2 + rescale (-1) (ramanujanPhi R) ^ 2) *
          (ramanujanPhi R ^ 2 - rescale (-1) (ramanujanPhi R) ^ 2) := by ring
    _ = 16 * X * (expand 2 (NeZero.ne 2) (ramanujanPhi R) *
          expand 4 (NeZero.ne 4) (ramanujanPsi R)) ^ 2 := by
        rw [hpos, hneg]; ring
    _ = 16 * X * expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 4 := by rw [hprod]; ring

/-- Jacobi's quartic pentagonal identity over any commutative ring `R`:
$f_2^{24} = f_1^{16} f_4^8 + 16 q f_1^8 f_4^{16}$. -/
theorem jacobi_quartic_pentagonal (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 24 =
      pentagonalSeries R ^ 16 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 8 +
        16 * X * pentagonalSeries R ^ 8 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 16 := by
  set P := pentagonalSeries R
  set E2 := expand 2 (NeZero.ne 2) P
  set E4 := expand 4 (NeZero.ne 4) P
  have hphi : ramanujanPhi R * P ^ 2 * E4 ^ 2 = E2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have hphi_neg : rescale (-1) (ramanujanPhi R) * E2 = P ^ 2 :=
    rescale_neg_one_ramanujanPhi_mul_expand_two R
  have hpsi2 : E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R) = E4 ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, expand_mul_eq_jq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl] at h
    exact h
  have hdiff : E2 ^ 24 - P ^ 16 * E4 ^ 8 = 16 * X * P ^ 8 * E4 ^ 16 := by
    calc E2 ^ 24 - P ^ 16 * E4 ^ 8
        = (E2 ^ 5) ^ 4 * E2 ^ 4 - (P ^ 2) ^ 4 * P ^ 8 * E4 ^ 8 := by ring
      _ = (ramanujanPhi R * P ^ 2 * E4 ^ 2) ^ 4 * E2 ^ 4 -
            (rescale (-1) (ramanujanPhi R) * E2) ^ 4 * P ^ 8 * E4 ^ 8 := by rw [← hphi, ← hphi_neg]
      _ = (ramanujanPhi R ^ 4 - rescale (-1) (ramanujanPhi R) ^ 4) * (P ^ 8 * E2 ^ 4 * E4 ^ 8) := by
            ring
      _ = (16 * X * expand 2 (NeZero.ne 2) (ramanujanPsi R) ^ 4) * (P ^ 8 * E2 ^ 4 * E4 ^ 8) := by
            rw [ramanujanPhi_pow_four_sub_rescale_neg_one]
      _ = 16 * X * P ^ 8 * E4 ^ 8 * (E2 * expand 2 (NeZero.ne 2) (ramanujanPsi R)) ^ 4 := by ring
      _ = 16 * X * P ^ 8 * E4 ^ 16 := by rw [hpsi2]; ring
  calc E2 ^ 24 = P ^ 16 * E4 ^ 8 + (E2 ^ 24 - P ^ 16 * E4 ^ 8) := by ring
    _ = P ^ 16 * E4 ^ 8 + 16 * X * P ^ 8 * E4 ^ 16 := by rw [hdiff]

end JacobiQuartic

end Papers.arxiv_2208_11249
