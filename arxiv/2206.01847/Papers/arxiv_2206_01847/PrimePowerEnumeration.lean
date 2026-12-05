module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchai Tapanyo, Tanyaton Tongpikul,
   Suphansa Kaewpradit, "gcd-Pairs in $\mathbb{Z}_{n}$ and their graph representations",
   arXiv:2206.01847, https://arxiv.org/abs/2206.01847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2206_01847.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-Power and Composite Enumeration for gcd-Pairs in $\mathbb{Z}_n$ (Section 3, Part 1)

Formalizes Theorem 3.1, Corollary 3.2, and Example 3.3 of Tapanyo, Tongpikul, and Kaewpradit
(`arXiv:2206.01847`):

* `card_gcdPairSet_prime_pow`, `card_gcdPairSet_prime`: exact totient-sum formulas for
  $|\nu_{p^k}|$ and $|\nu_p|$ (Theorem 3.1).
* `sum_totient_lt_card_gcdPairSet_of_composite`: strict lower bound
  $1 + \sum_{k=1}^{n-1} \phi(k) < |\nu_n|$ for composite $n$ (Corollary 3.2).
* `example_nine_and_six_formulas`: numerical verification for $n = 9$ and $n = 6$ (Example 3.3).
-/

public section

namespace Papers.arxiv_2206_01847

private def gcdPairNatCount (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 ≤ p.2 ∧ Nat.gcd p.1 p.2 ∣ n)).card

private lemma card_gcdPairSet_eq_gcdPairNatCount (n : ℕ) [NeZero n] :
    (gcdPairSet n).card = gcdPairNatCount n := by
  rw [card_gcdPairSet_eq_upperTriangular_count, gcdPairNatCount]
  let S := ((Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ : Finset (ZMod n))).filter
    (fun p ↦ p.1.val ≤ p.2.val ∧ Nat.gcd p.1.val p.2.val ∣ n)
  refine Finset.card_bij (s := S) (fun p _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    simp [ZMod.val_lt, hp.1, hp.2]
  · intro p₁ _ p₂ _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (ZMod.val_injective n h1) (ZMod.val_injective n h2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨((q.1 : ZMod n), (q.2 : ZMod n)), ?_, ?_⟩
    · simp [S, ZMod.val_natCast, Nat.mod_eq_of_lt hq.1.1, Nat.mod_eq_of_lt hq.1.2, hq.2]
    · exact Prod.ext (ZMod.val_natCast_of_lt hq.1.1) (ZMod.val_natCast_of_lt hq.1.2)

private lemma card_coprime_pairs_eq_one_add_sum_totient {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 ≤ p.2 ∧ Nat.gcd p.1 p.2 = 1)).card =
      1 + ∑ j ∈ Finset.Icc 1 (n - 1), Nat.totient j := by
  let S := (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 ≤ p.2 ∧ Nat.gcd p.1 p.2 = 1)
  have hpart : S = insert (0, 1) (S.filter (fun p ↦ 1 ≤ p.1)) := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_insert, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨han, hbn⟩, hab, hgcd⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · left
        simp only [Nat.gcd_zero_left] at hgcd
        exact ⟨rfl, hgcd⟩
      · right
        exact ⟨⟨⟨han, hbn⟩, hab, hgcd⟩, ha⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hmem, _⟩)
      · exact ⟨⟨by omega, hn⟩, by omega, by simp⟩
      · exact hmem
  have hnotmem : (0, 1) ∉ S.filter (fun p ↦ 1 ≤ p.1) := by
    simp
  change S.card = _
  rw [hpart, Finset.card_insert_of_notMem hnotmem, Nat.add_comm 1]
  congr 1
  have hfiber :
      (S.filter (fun p ↦ 1 ≤ p.1)).card =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          ((S.filter (fun p ↦ 1 ≤ p.1)).filter (fun p ↦ p.2 = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨han, hbn⟩, hab, hgcd⟩, ha1⟩
        exact ⟨b, ⟨by omega, by omega⟩, ⟨⟨⟨han, hbn⟩, hab, hgcd⟩, ha1⟩, rfl⟩
      · rintro ⟨j, _, hmem, _⟩
        exact hmem
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hij ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hfiber]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  rw [Nat.totient]
  let T := (S.filter (fun p ↦ 1 ≤ p.1)).filter (fun p ↦ p.2 = j)
  refine Finset.card_bij (s := T) (fun p _ ↦ p.1 % j) ?_ ?_ ?_
  · intro p hp
    simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨⟨⟨_, _⟩, _, hgcd⟩, _⟩, rfl⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hgcd
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    obtain ⟨⟨⟨⟨_, _⟩, hab1, hgcd1⟩, ha1⟩, hb1⟩ := hp₁
    obtain ⟨⟨⟨⟨_, _⟩, hab2, hgcd2⟩, ha2⟩, hb2⟩ := hp₂
    subst hb1
    have ha1_eq : p₁.1 = p₂.1 := by
      rcases eq_or_lt_of_le hab1 with h1 | hlt1
      · rw [h1, Nat.gcd_self] at hgcd1
        omega
      · have hlt2 : p₂.1 < p₁.2 := by
          rcases eq_or_lt_of_le hab2 with h2 | hlt2
          · rw [h2, Nat.gcd_self] at hgcd2
            omega
          · exact hb2 ▸ hlt2
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq
        exact heq
    exact Prod.ext ha1_eq hb2.symm
  · intro a ha
    obtain ⟨haj, hcop⟩ := Finset.mem_filter.mp ha
    have hajlt : a < j := Finset.mem_range.mp haj
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simp only [Nat.coprime_zero_right] at hcop
      subst hcop
      refine ⟨(1, 1), ?_, by simp⟩
      simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨⟨by omega, by omega⟩, le_rfl, by simp⟩, le_rfl⟩, trivial⟩
    · refine ⟨(a, j), ?_, Nat.mod_eq_of_lt hajlt⟩
      simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, hpos⟩, trivial⟩
      rw [Nat.Coprime, Nat.gcd_comm] at hcop
      exact hcop

private lemma gcdPairNatCount_prime_pow_succ {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    gcdPairNatCount (p ^ (k + 1)) =
      (1 + ∑ j ∈ Finset.Icc 1 (p ^ (k + 1) - 1), Nat.totient j) + gcdPairNatCount (p ^ k) := by
  let N := p ^ (k + 1)
  have hN2 : 2 ≤ N := by
    have hp2 : 2 ≤ p := hp.two_le
    calc
      2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  let all := (Finset.range N ×ˢ Finset.range N).filter (fun q ↦ q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 ∣ N)
  let cop := all.filter (fun q ↦ Nat.gcd q.1 q.2 = 1)
  let noncop := all.filter (fun q ↦ ¬ Nat.gcd q.1 q.2 = 1)
  have hsplit : gcdPairNatCount N = cop.card + noncop.card :=
    (Finset.card_filter_add_card_filter_not (s := all) (p := fun q ↦ Nat.gcd q.1 q.2 = 1)).symm
  rw [hsplit]
  congr 1
  · have hcop_eq :
        cop = (Finset.range N ×ˢ Finset.range N).filter
          (fun q ↦ q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 = 1) := by
      ext q
      simp only [cop, all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun ⟨⟨hq, h12, _⟩, h1⟩ ↦ ⟨hq, h12, h1⟩,
              fun ⟨hq, h12, h1⟩ ↦ ⟨⟨hq, h12, h1 ▸ one_dvd N⟩, h1⟩⟩
    rw [hcop_eq, card_coprime_pairs_eq_one_add_sum_totient hN2]
  · rw [gcdPairNatCount]
    refine Finset.card_bij (s := noncop) (fun q _ ↦ (q.1 / p, q.2 / p)) ?_ ?_ ?_
    · intro q hq
      simp only [noncop, all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨⟨⟨hq1N, hq2N⟩, hq12, hdvd⟩, hne1⟩ := hq
      obtain ⟨i, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp [hgcd] at hne1
        · exact hpos
      have hpdvd : p ∣ Nat.gcd q.1 q.2 := by
        rw [hgcd]
        exact dvd_pow_self p (by omega)
      have hpa : p ∣ q.1 := dvd_trans hpdvd (Nat.gcd_dvd_left q.1 q.2)
      have hpb : p ∣ q.2 := dvd_trans hpdvd (Nat.gcd_dvd_right q.1 q.2)
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨Nat.div_lt_of_lt_mul (by simpa [N, pow_succ'] using hq1N),
               Nat.div_lt_of_lt_mul (by simpa [N, pow_succ'] using hq2N)⟩,
              Nat.div_le_div_right hq12, ?_⟩
      have hmul : p * Nat.gcd (q.1 / p) (q.2 / p) ∣ p * p ^ k := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hpa, Nat.mul_div_cancel' hpb, ← pow_succ']
        exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [noncop, all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq₁ hq₂
      have hpdvd1 : p ∣ Nat.gcd q₁.1 q₁.2 := by
        obtain ⟨i, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp hq₁.1.2.2
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp [hgcd] at hq₁
        · rw [hgcd]; exact dvd_pow_self p (by omega)
      have hpdvd2 : p ∣ Nat.gcd q₂.1 q₂.2 := by
        obtain ⟨i, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp hq₂.1.2.2
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp [hgcd] at hq₂
        · rw [hgcd]; exact dvd_pow_self p (by omega)
      obtain ⟨hd1, hd2⟩ := Prod.mk.inj heq
      have h1 : q₁.1 = q₂.1 := by
        have ha1 := Nat.mul_div_cancel' (dvd_trans hpdvd1 (Nat.gcd_dvd_left q₁.1 q₁.2))
        have ha2 := Nat.mul_div_cancel' (dvd_trans hpdvd2 (Nat.gcd_dvd_left q₂.1 q₂.2))
        rw [← ha1, ← ha2, hd1]
      have h2 : q₁.2 = q₂.2 := by
        have hb1 := Nat.mul_div_cancel' (dvd_trans hpdvd1 (Nat.gcd_dvd_right q₁.1 q₁.2))
        have hb2 := Nat.mul_div_cancel' (dvd_trans hpdvd2 (Nat.gcd_dvd_right q₂.1 q₂.2))
        rw [← hb1, ← hb2, hd2]
      exact Prod.ext h1 h2
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr
      obtain ⟨⟨hr1, hr2⟩, hr12, hdvd⟩ := hr
      refine ⟨(p * r.1, p * r.2), ?_, ?_⟩
      · simp only [noncop, all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨by simpa [N, pow_succ'] using Nat.mul_lt_mul_of_pos_left hr1 hp.pos,
                  by simpa [N, pow_succ'] using Nat.mul_lt_mul_of_pos_left hr2 hp.pos⟩,
                 Nat.mul_le_mul_left p hr12, ?_⟩, ?_⟩
        · rw [Nat.gcd_mul_left]
          simpa [N, pow_succ'] using Nat.mul_dvd_mul_left p hdvd
        · rw [Nat.gcd_mul_left]
          intro h1
          have hp1 : p ∣ 1 := h1 ▸ dvd_mul_right p (Nat.gcd r.1 r.2)
          exact hp.not_dvd_one hp1
      · exact Prod.ext (Nat.mul_div_cancel_left r.1 hp.pos) (Nat.mul_div_cancel_left r.2 hp.pos)

private lemma gcdPairNatCount_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    gcdPairNatCount (p ^ k) =
      k + ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 (p ^ i - 1), Nat.totient j := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pow_one, Finset.Icc_self, Finset.sum_singleton]
    have hcop_eq :
        (Finset.range p ×ˢ Finset.range p).filter (fun q ↦ q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 ∣ p) =
        (Finset.range p ×ˢ Finset.range p).filter (fun q ↦ q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 = 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun ⟨⟨hq1, hq2⟩, h12, hdvd⟩ ↦ ⟨⟨hq1, hq2⟩, h12, ?_⟩,
              fun ⟨⟨hq1, hq2⟩, h12, h1⟩ ↦ ⟨⟨hq1, hq2⟩, h12, h1 ▸ one_dvd p⟩⟩
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
      · exact h1
      · have hle : Nat.gcd q.1 q.2 ≤ q.2 := by
          rcases Nat.eq_zero_or_pos q.2 with hq2z | hq2pos
          · simp [hq2z] at h12; simp [h12, hq2z] at hp_eq; exact absurd hp_eq.symm hp.ne_zero
          · exact Nat.gcd_le_right q.1 hq2pos
        omega
    rw [gcdPairNatCount, hcop_eq, card_coprime_pairs_eq_one_add_sum_totient hp.two_le]
  | succ m hm ih =>
    rw [gcdPairNatCount_prime_pow_succ hp hm, ih]
    have hicc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hicc, Finset.sum_insert (by simp)]
    ring

/-- Enumeration formula for prime powers (Theorem 3.1): for any prime $p$ and integer $k \ge 1$,
$$|\nu_{p^k}| = k + \sum_{i=1}^k \sum_{j=1}^{p^i - 1} \phi(j).$$ -/
theorem card_gcdPairSet_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (gcdPairSet (p ^ k)).card =
      k + ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 (p ^ i - 1), Nat.totient j := by
  dsimp only
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [card_gcdPairSet_eq_gcdPairNatCount, gcdPairNatCount_prime_pow hp hk]

private lemma card_gcdPairSet_congr {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] :
    (gcdPairSet a).card = (gcdPairSet b).card := by
  subst hab
  rfl

/-- Specialization of Theorem 3.1 to $k = 1$: for any prime $p$,
$|\nu_p| = 1 + \sum_{j=1}^{p-1} \phi(j)$. -/
theorem card_gcdPairSet_prime (p : ℕ) (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (gcdPairSet p).card = 1 + ∑ j ∈ Finset.Icc 1 (p - 1), Nat.totient j := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := card_gcdPairSet_prime_pow p 1 hp le_rfl
  dsimp only at h
  rw [card_gcdPairSet_congr (pow_one p)] at h
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one] at h
  exact h

/-- Strict inequality for composite numbers (Corollary 3.2): for every composite $n$
($n \ge 2$ and $\neg \mathrm{Prime}(n)$), $|\nu_n| > 1 + \sum_{k=1}^{n-1} \phi(k)$. -/
theorem sum_totient_lt_card_gcdPairSet_of_composite (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hcomp : ¬ n.Prime) :
    1 + ∑ k ∈ Finset.Icc 1 (n - 1), Nat.totient k < (gcdPairSet n).card := by
  let all := (Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 ∣ n)
  rw [card_gcdPairSet_eq_gcdPairNatCount, gcdPairNatCount,
    ← Finset.card_filter_add_card_filter_not (s := all) (p := fun q ↦ Nat.gcd q.1 q.2 = 1)]
  have hcop :
      (all.filter (fun q ↦ Nat.gcd q.1 q.2 = 1)).card =
        1 + ∑ k ∈ Finset.Icc 1 (n - 1), Nat.totient k := by
    have heq :
        all.filter (fun q ↦ Nat.gcd q.1 q.2 = 1) =
          (Finset.range n ×ˢ Finset.range n).filter (fun q ↦ q.1 ≤ q.2 ∧ Nat.gcd q.1 q.2 = 1) := by
      ext q
      simp only [all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun ⟨⟨hq, h12, _⟩, h1⟩ ↦ ⟨hq, h12, h1⟩,
              fun ⟨hq, h12, h1⟩ ↦ ⟨⟨hq, h12, h1 ▸ one_dvd n⟩, h1⟩⟩
    rw [heq, card_coprime_pairs_eq_one_add_sum_totient hn]
  rw [hcop]
  have hpos : 0 < (all.filter (fun q ↦ ¬ Nat.gcd q.1 q.2 = 1)).card := by
    refine Finset.card_pos.mpr ⟨(n.minFac, n.minFac), ?_⟩
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_lt : n.minFac < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hmf_dvd) fun h ↦
      hcomp (h ▸ hmf_prime)
    simp [all, hmf_lt, hmf_dvd, hmf_prime.ne_one]
  omega

/-- Numerical verification for $n = 9$ and $n = 6$ (Example 3.3). -/
theorem example_nine_and_six_formulas :
    (gcdPairSet 9).card =
        2 + ∑ i ∈ Finset.Icc 1 2, ∑ j ∈ Finset.Icc 1 (3 ^ i - 1), Nat.totient j ∧
      1 + ∑ k ∈ Finset.Icc 1 5, Nat.totient k < (gcdPairSet 6).card := by
  decide

end Papers.arxiv_2206_01847
