/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec,
   "A graph related to the sum of element orders of a finite group", arXiv:2203.00071 (v1),
   https://arxiv.org/abs/2203.00071. Original paper copyright (c) 2021-2022 Mihai-Silviu Lazorec,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2203_00071.Defs

import Mathlib.Tactic.FinCases

/-!
# Cycle Characterization of $\psi_G$ for Finite Cyclic Groups

This module formalizes Proposition 2.4 and Figure 1 of Mihai-Silviu Lazorec,
*"A graph related to the sum of element orders of a finite group"* (`arXiv:2203.00071v1`), together
with reusable prime-power divisor factorizations and divisor-triangle criteria for $\psi_G$.

## Main declarations

- `Papers.arxiv_2203_00071.nontrivialDivisor_prime_pow_eq`,
  `Papers.arxiv_2203_00071.nontrivialDivisor_prime_pow_mul_eq`,
  `Papers.arxiv_2203_00071.cyclicOrderSum_prime_pow_mul_dvd_iff`,
  `Papers.arxiv_2203_00071.not_isBipartite_and_egirth_eq_three_of_divisor_triangle`,
  `Papers.arxiv_2203_00071.not_isBipartite_and_egirth_eq_three_of_three_le_primeFactors`,
  `Papers.arxiv_2203_00071.not_isBipartite_and_egirth_eq_three_of_prime_pow_thirteen_le`,
  `Papers.arxiv_2203_00071.not_isBipartite_and_egirth_eq_three_of_two_primes_four_le`:
  prime-power divisor coordinates and triangle criteria on `NontrivialDivisor` and
  `psiDivisibilityGraph`.
- `Papers.arxiv_2203_00071.divisorGraphCP2Q2IsoCycle8`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraphCP2Q2IsoCycle8`: explicit 8-cycle isomorphism for
  $C_{p^2 q^2}$ when `¬ HoldsP1 p q` (Figure 1).
- `Papers.arxiv_2203_00071.isIsoCycle_psiDivisibilityGraph_iff`: characterization of finite
  cyclic groups whose $\psi$-divisibility graph is isomorphic to a cycle graph (`cycleGraph n` for
  some $n \ge 3$).

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`):
  - Section 2, Proposition 2.4 and Figure 1, lines 166–232:
    `Papers.arxiv_2203_00071.divisorGraphCP2Q2IsoCycle8`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphCP2Q2IsoCycle8`,
    `Papers.arxiv_2203_00071.isIsoCycle_psiDivisibilityGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_00071

/-! ### 1. Prime-Power Divisor Coordinates and Divisor Triangles -/

section DivisorHelpers

private lemma prime_pow_cyclicOrderSum_coprime_of_lt_le_three {p a c : ℕ} (hp : p.Prime)
    (hac : a < c) (hc : c ≤ 3) :
    (Nat.cyclicElementOrderSum (p ^ a)).Coprime (Nat.cyclicElementOrderSum (p ^ c)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [Nat.cyclicElementOrderSum_one]
  · have ha_cases : (a = 1 ∧ c = 2) ∨ (a = 1 ∧ c = 3) ∨ (a = 2 ∧ c = 3) := by omega
    rcases ha_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hp.coprime_cyclicElementOrderSum_one_two
    · simpa using hp.coprime_cyclicElementOrderSum_one_three
    · exact hp.coprime_cyclicElementOrderSum_two_three

/-- Multiplicativity of $\psi$ on products $p^a q^b$ of powers of distinct primes $p \ne q$. -/
theorem cyclicOrderSum_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) :
    Nat.cyclicElementOrderSum (p ^ a * q ^ b) =
      Nat.cyclicElementOrderSum (p ^ a) * Nat.cyclicElementOrderSum (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr hpq |>.pow a b).cyclicElementOrderSum_mul

/-- For a prime $p$ and $a \ge 1$, the cyclic element-order sum satisfies $\psi(p^a) > 1$. -/
theorem one_lt_cyclicElementOrderSum_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    1 < Nat.cyclicElementOrderSum (p ^ a) := by
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  have hmono : Nat.cyclicElementOrderSum p ≤ Nat.cyclicElementOrderSum (p ^ a) :=
    Nat.cyclicElementOrderSum_mono_dvd (by simpa using Nat.pow_dvd_pow p ha) hpa_pos
  have hmul := hp.add_one_mul_cyclicElementOrderSum_pow 1
  simp only [pow_one] at hmul
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : p + 1 < p ^ (2 * 1 + 1) + 1 := by
    rw [show p ^ (2 * 1 + 1) = p * p * p by ring]
    nlinarith
  have hgt : 1 < Nat.cyclicElementOrderSum p := by nlinarith
  omega

/-- Cross-divisibility equivalence for distinct primes $p \ne q$ and $a < c \le 3$, $b < d \le 3$:
since $\gcd(\psi(p^a), \psi(p^c)) = 1$ and $\gcd(\psi(q^b), \psi(q^d)) = 1$,
$\psi(p^a q^b) \mid \psi(p^c q^d)$ holds iff $\psi(p^a) \mid \psi(q^d)$ and
$\psi(q^b) \mid \psi(p^c)$. -/
theorem cyclicOrderSum_prime_pow_mul_dvd_iff {p q a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hac : a < c) (hc : c ≤ 3) (hbd : b < d) (hd : d ≤ 3) :
    Nat.cyclicElementOrderSum (p ^ a * q ^ b) ∣ Nat.cyclicElementOrderSum (p ^ c * q ^ d) ↔
      Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (q ^ d) ∧
        Nat.cyclicElementOrderSum (q ^ b) ∣ Nat.cyclicElementOrderSum (p ^ c) := by
  rw [cyclicOrderSum_prime_pow_mul hp hq hpq a b, cyclicOrderSum_prime_pow_mul hp hq hpq c d]
  have hcop_p := prime_pow_cyclicOrderSum_coprime_of_lt_le_three hp hac hc
  have hcop_q := prime_pow_cyclicOrderSum_coprime_of_lt_le_three hq hbd hd
  refine ⟨fun hdiv ↦ ?_, fun ⟨hp_qd, hq_pc⟩ ↦ ?_⟩
  · have hp_prod : Nat.cyclicElementOrderSum (p ^ a) ∣
        Nat.cyclicElementOrderSum (p ^ c) * Nat.cyclicElementOrderSum (q ^ d) :=
      dvd_trans (dvd_mul_right _ _) hdiv
    have hq_prod : Nat.cyclicElementOrderSum (q ^ b) ∣
        Nat.cyclicElementOrderSum (p ^ c) * Nat.cyclicElementOrderSum (q ^ d) :=
      dvd_trans (dvd_mul_left _ _) hdiv
    exact ⟨hcop_p.dvd_of_dvd_mul_left hp_prod, hcop_q.dvd_of_dvd_mul_right hq_prod⟩
  · have hmul : Nat.cyclicElementOrderSum (p ^ a) * Nat.cyclicElementOrderSum (q ^ b) ∣
        Nat.cyclicElementOrderSum (q ^ d) * Nat.cyclicElementOrderSum (p ^ c) :=
      mul_dvd_mul hp_qd hq_pc
    rwa [mul_comm (Nat.cyclicElementOrderSum (q ^ d))] at hmul

/-- When $1 \le a \le c \le 3$ and $1 \le b \le d \le 3$ with $a < c \lor b < d$, equality in one
exponent ($a = c$ or $b = d$) prevents $\psi(p^a q^b) \mid \psi(p^c q^d)$. -/
theorem not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp {p q a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hc3 : c ≤ 3) (hd3 : d ≤ 3)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hac : a ≤ c) (hbd : b ≤ d)
    (hstrict : a < c ∨ b < d) (heq_side : a = c ∨ b = d) :
    ¬ (Nat.cyclicElementOrderSum (p ^ a * q ^ b) ∣
        Nat.cyclicElementOrderSum (p ^ c * q ^ d)) := by
  intro hpsi
  rw [cyclicOrderSum_prime_pow_mul hp hq hpq a b,
    cyclicOrderSum_prime_pow_mul hp hq hpq c d] at hpsi
  rcases heq_side with rfl | rfl
  · have hbd_lt : b < d := hstrict.resolve_left (lt_irrefl _)
    rw [Nat.mul_dvd_mul_iff_left (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos a))] at hpsi
    have hcop := prime_pow_cyclicOrderSum_coprime_of_lt_le_three hq hbd_lt hd3
    have h1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpsi
    have hq_gt := one_lt_cyclicElementOrderSum_prime_pow hq hb1
    exact absurd (Nat.le_of_dvd zero_lt_one h1) (by omega)
  · have hac_lt : a < c := hstrict.resolve_right (lt_irrefl _)
    rw [Nat.mul_dvd_mul_iff_right (Nat.cyclicElementOrderSum_pos (pow_pos hq.pos b))] at hpsi
    have hcop := prime_pow_cyclicOrderSum_coprime_of_lt_le_three hp hac_lt hc3
    have h1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpsi
    have hp_gt := one_lt_cyclicElementOrderSum_prime_pow hp ha1
    exact absurd (Nat.le_of_dvd zero_lt_one h1) (by omega)

/-- Every nontrivial divisor of $p^\alpha$ has the form $p^a$ with $1 \le a \le \alpha$. -/
theorem nontrivialDivisor_prime_pow_eq {p α : ℕ} (hp : p.Prime) (d : NontrivialDivisor (p ^ α)) :
    ∃ a, 1 ≤ a ∧ a ≤ α ∧ d.1 = p ^ a ∧ d.1.factorization p = a := by
  obtain ⟨a, ha_le, hd_eq⟩ := (Nat.dvd_prime_pow hp).mp d.2.1
  have ha1 : 1 ≤ a := by
    rcases eq_or_ne a 0 with rfl | ha0
    · have := d.2.2; rw [hd_eq, pow_zero] at this; omega
    · omega
  refine ⟨a, ha1, ha_le, hd_eq, ?_⟩
  rw [hd_eq, hp.factorization_pow, Finsupp.single_eq_same]

/-- Every nontrivial divisor of $p^\alpha q^\beta$ ($p \ne q$ primes) factors uniquely as
$p^a q^b$ with $a \le \alpha$, $b \le \beta$, and $a \ne 0 \lor b \ne 0$. -/
theorem nontrivialDivisor_prime_pow_mul_eq {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (d : NontrivialDivisor (p ^ α * q ^ β)) :
    ∃ a b, a ≤ α ∧ b ≤ β ∧ (a ≠ 0 ∨ b ≠ 0) ∧ d.1 = p ^ a * q ^ b ∧
      d.1.factorization p = a ∧ d.1.factorization q = b := by
  have hd := d.2.1
  have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd (mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β))
  let a := d.1.factorization p
  let b := d.1.factorization q
  have hd_pf : d.1.primeFactors ⊆ {p, q} := by
    intro r hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd
    rcases hr_pr.dvd_mul.mp hr_dvd with hrp | hrq
    · obtain ⟨k, _, hpow⟩ := (Nat.dvd_prime_pow hp).mp hrp
      have hk : k ≠ 0 := fun h0 ↦ hr_pr.ne_one (by simpa [h0] using hpow)
      have hre : r = p := (hr_pr.dvd_iff_eq hp.ne_one).mp (hpow ▸ dvd_pow_self p hk)
      simp [hre]
    · obtain ⟨k, _, hpow⟩ := (Nat.dvd_prime_pow hq).mp hrq
      have hk : k ≠ 0 := fun h0 ↦ hr_pr.ne_one (by simpa [h0] using hpow)
      have hre : r = q := (hr_pr.dvd_iff_eq hq.ne_one).mp (hpow ▸ dvd_pow_self q hk)
      simp [hre]
  have hd_eq : d.1 = p ^ a * q ^ b := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod_of_support_subset _ hd_pf _ (fun _ _ ↦ pow_zero _), Finset.prod_pair hpq]
  have hfac_le := (Nat.factorization_le_iff_dvd hd_pos.ne'
    (mul_pos (pow_pos hp.pos α) (pow_pos hq.pos β)).ne').mpr hd
  have ha_le : a ≤ α := by
    have h1 := hfac_le p
    simp only [Nat.factorization_mul (pow_pos hp.pos α).ne' (pow_pos hq.pos β).ne',
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow, Finsupp.single_apply,
      hpq.symm, ↓reduceIte, add_zero] at h1
    exact h1
  have hb_le : b ≤ β := by
    have h1 := hfac_le q
    simp only [Nat.factorization_mul (pow_pos hp.pos α).ne' (pow_pos hq.pos β).ne',
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow, Finsupp.single_apply,
      hpq, ↓reduceIte, zero_add] at h1
    exact h1
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    have hgt1 := d.2.2
    rw [hd_eq, h0.1, h0.2] at hgt1
    norm_num at hgt1
  exact ⟨a, b, ha_le, hb_le, hab_ne, hd_eq, rfl, rfl⟩

private lemma prime_pow_mul_dvd_lt {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hac : a ≤ c) (hbd : b ≤ d) (hstrict : a < c ∨ b < d) :
    p ^ a * q ^ b ∣ p ^ c * q ^ d ∧ p ^ a * q ^ b < p ^ c * q ^ d := by
  refine ⟨mul_dvd_mul (Nat.pow_dvd_pow p hac) (Nat.pow_dvd_pow q hbd), ?_⟩
  rcases hstrict with hlt | hlt
  · calc p ^ a * q ^ b < p ^ c * q ^ b :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt hlt) (pow_pos hq.pos b)
      _ ≤ p ^ c * q ^ d := Nat.mul_le_mul_left (p ^ c) (Nat.pow_le_pow_right hq.pos hbd)
  · calc p ^ a * q ^ b ≤ p ^ c * q ^ b :=
          Nat.mul_le_mul_right (q ^ b) (Nat.pow_le_pow_right hp.pos hac)
      _ < p ^ c * q ^ d :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hlt) (pow_pos hp.pos c)

private lemma prime_pow_mul_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a₁ b₁ a₂ b₂ : ℕ} (heq : p ^ a₁ * q ^ b₁ = p ^ a₂ * q ^ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hfac := congrArg Nat.factorization heq
  rw [Nat.factorization_mul (pow_pos hp.pos a₁).ne' (pow_pos hq.pos b₁).ne',
    Nat.factorization_mul (pow_pos hp.pos a₂).ne' (pow_pos hq.pos b₂).ne',
    hp.factorization_pow, hq.factorization_pow,
    hp.factorization_pow, hq.factorization_pow] at hfac
  have ha := congrArg (fun f : ℕ →₀ ℕ ↦ f p) hfac
  have hb := congrArg (fun f : ℕ →₀ ℕ ↦ f q) hfac
  simp only [Finsupp.add_apply, Finsupp.single_apply, hpq, hpq.symm, ↓reduceIte,
    add_zero, zero_add] at ha hb
  exact ⟨ha, hb⟩

private lemma one_lt_prime_pow_mul {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hab : a ≠ 0 ∨ b ≠ 0) : 1 < p ^ a * q ^ b := by
  rcases hab with ha | hb
  · exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt ha) (Nat.le_mul_of_pos_right _ (pow_pos hq.pos b))
  · exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt hb) (Nat.le_mul_of_pos_left _ (pow_pos hp.pos a))

/-- A strict chain of three nontrivial divisors $x < y < z$ of $|G|$ with $x \mid y \mid z$ and
$\psi(x) \mid \psi(y) \mid \psi(z)$ yields a triangle in $\psi_G$, refuting bipartiteness and
forcing $\mathrm{egirth}(\psi_G) = 3$. -/
theorem not_isBipartite_and_egirth_eq_three_of_divisor_triangle {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {x y z : ℕ} (hx1 : 1 < x) (hz : z ∣ Nat.card G)
    (hxy : x ∣ y) (hxy_lt : x < y) (hyz : y ∣ z) (hyz_lt : y < z)
    (hpxy : Nat.cyclicElementOrderSum x ∣ Nat.cyclicElementOrderSum y)
    (hpyz : Nat.cyclicElementOrderSum y ∣ Nat.cyclicElementOrderSum z) :
    ¬ (psiDivisibilityGraph G).IsBipartite ∧ (psiDivisibilityGraph G).egirth = 3 := by
  have hy : y ∣ Nat.card G := dvd_trans hyz hz
  have hx : x ∣ Nat.card G := dvd_trans hxy hy
  have hxz : x ∣ z := dvd_trans hxy hyz
  have hxz_lt : x < z := lt_trans hxy_lt hyz_lt
  have hpxz : Nat.cyclicElementOrderSum x ∣ Nat.cyclicElementOrderSum z := dvd_trans hpxy hpyz
  have hy1 : 1 < y := lt_trans hx1 hxy_lt
  have hz1 : 1 < z := lt_trans hy1 hyz_lt
  let vx : NontrivialDivisor (Nat.card G) := ⟨x, hx, hx1⟩
  let vy : NontrivialDivisor (Nat.card G) := ⟨y, hy, hy1⟩
  let vz : NontrivialDivisor (Nat.card G) := ⟨z, hz, hz1⟩
  have h12 : (cyclicDivisorPsiGraph (Nat.card G)).Adj vx vy := Or.inl ⟨hxy, hxy_lt, hpxy⟩
  have h23 : (cyclicDivisorPsiGraph (Nat.card G)).Adj vy vz := Or.inl ⟨hyz, hyz_lt, hpyz⟩
  have h31 : (cyclicDivisorPsiGraph (Nat.card G)).Adj vz vx := Or.inr ⟨hxz, hxz_lt, hpxz⟩
  have hiso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = Nat.card G)
  refine ⟨fun ⟨c⟩ ↦ ?_, ?_⟩
  · have hc' : (cyclicDivisorPsiGraph (Nat.card G)).Coloring (Fin 2) := c.comp hiso.symm.toHom
    have hc12 := hc'.valid h12
    have hc23 := hc'.valid h23
    have hc31 := hc'.valid h31
    omega
  · let w : (cyclicDivisorPsiGraph (Nat.card G)).Walk vx vx :=
      SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h31 .nil))
    have hw : w.IsCycle := by
      have hxy_ne := h12.ne
      have hyz_ne := h23.ne
      have hzx_ne := h31.ne
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
      · change [s(vx, vy), s(vy, vz), s(vz, vx)].Nodup
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
          rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩))
          · exact hyz_ne h
          · exact hzx_ne h.symm
          · exact hzx_ne h.symm
          · exact hyz_ne h
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hzx_ne h
          · exact hxy_ne h.symm
      · change [vy, vz, vx].Nodup
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp [hyz_ne, hxy_ne.symm]
        · simp [hzx_ne]
    have hle : (cyclicDivisorPsiGraph (Nat.card G)).egirth ≤ 3 := by
      simpa [w] using hw.egirth_le_length
    rw [hiso.egirth_eq]
    exact le_antisymm hle SimpleGraph.three_le_egirth

/-- If $|\pi(G)| \ge 3$ for a finite cyclic group $G$, then $(C_p, C_{pq}, C_{pqr})$ forms a
triangle in $\psi_G$, so $\psi_G$ is not bipartite and $\mathrm{egirth}(\psi_G) = 3$. -/
theorem not_isBipartite_and_egirth_eq_three_of_three_le_primeFactors {G : Type*} [Group G]
    [Finite G] [IsCyclic G] (h3 : 3 ≤ (Nat.card G).primeFactors.card) :
    ¬ (psiDivisibilityGraph G).IsBipartite ∧ (psiDivisibilityGraph G).egirth = 3 := by
  let pf := (Nat.card G).primeFactors
  have hpf3 : 3 ≤ pf.card := h3
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < pf.card)
  have h2_er : 2 ≤ (pf.erase p).card := by rw [Finset.card_erase_of_mem hp_mem]; omega
  obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (by omega : 0 < (pf.erase p).card)
  have h1_er : 0 < ((pf.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem hq_mem]; omega
  obtain ⟨r, hr_er⟩ := Finset.card_pos.mp h1_er
  have hr_mem : r ∈ pf.erase p := (Finset.mem_erase.mp hr_er).2
  have hqr : r ≠ q := (Finset.mem_erase.mp hr_er).1
  have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem).1
  have hrp : r ≠ p := (Finset.mem_erase.mp hr_mem).1
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
  have hr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_mem)
  have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
  have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
  have hr_dvd : r ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr_mem)
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.symm
  have hcop_pq_r : (p * q).Coprime r :=
    ((Nat.coprime_primes hp hr).mpr hrp.symm).mul_left ((Nat.coprime_primes hq hr).mpr hqr.symm)
  have hpqr_dvd : p * q * r ∣ Nat.card G :=
    hcop_pq_r.mul_dvd_of_dvd_of_dvd (hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd) hr_dvd
  exact not_isBipartite_and_egirth_eq_three_of_divisor_triangle hp.one_lt hpqr_dvd
    (dvd_mul_right p q) (lt_mul_of_one_lt_right hp.pos hq.one_lt)
    (dvd_mul_right (p * q) r) (lt_mul_of_one_lt_right (mul_pos hp.pos hq.pos) hr.one_lt)
    (by rw [hcop_pq.cyclicElementOrderSum_mul]; exact dvd_mul_right _ _)
    (by rw [hcop_pq_r.cyclicElementOrderSum_mul]; exact dvd_mul_right _ _)

/-- If $G \cong C_{p^\alpha}$ with $p$ prime and $\alpha \ge 13$, then $(C_p, C_{p^4}, C_{p^{13}})$
forms a triangle in $\psi_G$, so $\psi_G$ is not bipartite and $\mathrm{egirth}(\psi_G) = 3$. -/
theorem not_isBipartite_and_egirth_eq_three_of_prime_pow_thirteen_le {G : Type*} [Group G]
    [Finite G] [IsCyclic G] {p α : ℕ} (hp : p.Prime) (hα : 13 ≤ α) (hG : Nat.card G = p ^ α) :
    ¬ (psiDivisibilityGraph G).IsBipartite ∧ (psiDivisibilityGraph G).egirth = 3 := by
  refine not_isBipartite_and_egirth_eq_three_of_divisor_triangle
    (x := p ^ 1) (y := p ^ 4) (z := p ^ 13)
    (by simpa using hp.one_lt)
    (hG ▸ Nat.pow_dvd_pow p hα)
    (Nat.pow_dvd_pow p (by decide)) (Nat.pow_lt_pow_right hp.one_lt (by decide))
    (Nat.pow_dvd_pow p (by decide)) (Nat.pow_lt_pow_right hp.one_lt (by decide))
    ((hp.cyclicElementOrderSum_pow_dvd_iff 1 4).mpr (by decide))
    ((hp.cyclicElementOrderSum_pow_dvd_iff 4 13).mpr (by decide))

/-- If $G \cong C_{p^\alpha q^\beta}$ with distinct primes $p \ne q$, $\alpha, \beta \ge 1$, and
$\alpha \ge 4 \lor \beta \ge 4$, then $(C_p, C_{p^4}, C_{p^4 q})$ or $(C_q, C_{q^4}, C_{p q^4})$
forms a triangle in $\psi_G$, so $\psi_G$ is not bipartite and $\mathrm{egirth}(\psi_G) = 3$. -/
theorem not_isBipartite_and_egirth_eq_three_of_two_primes_four_le {G : Type*} [Group G]
    [Finite G] [IsCyclic G] {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (h4 : 4 ≤ α ∨ 4 ≤ β) (hG : Nat.card G = p ^ α * q ^ β) :
    ¬ (psiDivisibilityGraph G).IsBipartite ∧ (psiDivisibilityGraph G).egirth = 3 := by
  have haux : ∀ {r s γ δ : ℕ}, r.Prime → s.Prime → r ≠ s → 4 ≤ γ → 1 ≤ δ →
      Nat.card G = r ^ γ * s ^ δ →
      ¬ (psiDivisibilityGraph G).IsBipartite ∧ (psiDivisibilityGraph G).egirth = 3 := by
    intro r s γ δ hr hs hrs hγ4 hδ1 hcard
    refine not_isBipartite_and_egirth_eq_three_of_divisor_triangle
      (x := r ^ 1) (y := r ^ 4) (z := r ^ 4 * s)
      (by simpa using hr.one_lt)
      (hcard ▸ mul_dvd_mul (Nat.pow_dvd_pow r hγ4) (by simpa using Nat.pow_dvd_pow s hδ1))
      (Nat.pow_dvd_pow r (by decide)) (Nat.pow_lt_pow_right hr.one_lt (by decide))
      (dvd_mul_right _ _) (lt_mul_of_one_lt_right (pow_pos hr.pos 4) hs.one_lt)
      ((hr.cyclicElementOrderSum_pow_dvd_iff 1 4).mpr (by decide))
      (by
        have hc : (r ^ 4).Coprime s := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 4
        rw [hc.cyclicElementOrderSum_mul]
        exact dvd_mul_right _ _)
  rcases h4 with hα4 | hβ4
  · exact haux hp hq hpq hα4 hβ1 hG
  · exact haux hq hp hpq.symm hβ4 hα1 (hG.trans (mul_comm _ _))

private lemma card_eq_prime_pow_of_primeFactors_card_eq_one {n : ℕ} (hn : 0 < n)
    (hc : n.primeFactors.card = 1) :
    ∃ p α, p.Prime ∧ 1 ≤ α ∧ n = p ^ α := by
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)
  have hpf : n.primeFactors = {p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp_mem, fun q hq ↦ Finset.card_le_one.mp (by omega : n.primeFactors.card ≤ 1) q hq p hp_mem⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hα : 1 ≤ n.factorization p :=
    hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  refine ⟨p, n.factorization p, hp, hα, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]

private lemma card_eq_prime_pow_mul_prime_pow_of_primeFactors_card_eq_two {n : ℕ} (hn : 0 < n)
    (hc : n.primeFactors.card = 2) :
    ∃ p q α β, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ α ∧ 1 ≤ β ∧ n = p ^ α * q ^ β := by
  obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hc
  have hp_mem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
  have hq_mem : q ∈ n.primeFactors := by rw [hpf]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hα : 1 ≤ n.factorization p :=
    hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  have hβ : 1 ≤ n.factorization q :=
    hq.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
  refine ⟨p, q, n.factorization p, n.factorization q, hp, hq, hpq, hα, hβ, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq]

end DivisorHelpers

/-! ### 2. Cycle Graph Isomorphism and Characterization -/

section CycleCharacterization

private def figure1Exp : Fin 8 → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (2, 1)
  | 4 => (2, 0)
  | 5 => (2, 2)
  | 6 => (0, 2)
  | 7 => (1, 2)

private lemma figure1Exp_ne_zero (i : Fin 8) :
    (figure1Exp i).1 ≠ 0 ∨ (figure1Exp i).2 ≠ 0 := by
  fin_cases i <;> decide

private lemma figure1Exp_le_two (i : Fin 8) :
    (figure1Exp i).1 ≤ 2 ∧ (figure1Exp i).2 ≤ 2 := by
  fin_cases i <;> decide

private lemma figure1_pair_adj_iff (i j : Fin 8) :
    (i - j = 1 ∨ j - i = 1) ↔
      ((figure1Exp i).1 ≤ (figure1Exp j).1 ∧ (figure1Exp i).2 ≤ (figure1Exp j).2 ∧
          ((figure1Exp i).1 < (figure1Exp j).1 ∨ (figure1Exp i).2 < (figure1Exp j).2) ∧
          (((figure1Exp i).1 = (figure1Exp j).1 ∧ (figure1Exp i).2 = 0) ∨
            ((figure1Exp i).2 = (figure1Exp j).2 ∧ (figure1Exp i).1 = 0))) ∨
        ((figure1Exp j).1 ≤ (figure1Exp i).1 ∧ (figure1Exp j).2 ≤ (figure1Exp i).2 ∧
          ((figure1Exp j).1 < (figure1Exp i).1 ∨ (figure1Exp j).2 < (figure1Exp i).2) ∧
          (((figure1Exp j).1 = (figure1Exp i).1 ∧ (figure1Exp j).2 = 0) ∨
            ((figure1Exp j).2 = (figure1Exp i).2 ∧ (figure1Exp j).1 = 0))) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma prime_pow_cyclicOrderSum_dvd_le_two_iff {p a b : ℕ} (hp : p.Prime)
    (ha : a ≤ 2) (hb : b ≤ 2) :
    Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (p ^ b) ↔
      a = 0 ∨ a = b := by
  rw [hp.cyclicElementOrderSum_pow_dvd_iff a b]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ha_cases : a = 1 ∨ a = 2 := by omega
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl <;>
      simp [Nat.dvd_iff_mod_eq_zero]

/-- When $p \ne q$ are primes satisfying `¬ HoldsP1 p q`, the divisor $\psi$-divisibility graph of
$p^2 q^2$ is isomorphic to the 8-cycle $(p, pq, q, p^2 q, p^2, p^2 q^2, q^2, p q^2)$. -/
noncomputable def divisorGraphCP2Q2IsoCycle8 {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hno : ¬ HoldsP1 p q) :
    cyclicDivisorPsiGraph (p ^ 2 * q ^ 2) ≃g SimpleGraph.cycleGraph 8 := by
  classical
  let val8 : Fin 8 → ℕ := fun i ↦ p ^ (figure1Exp i).1 * q ^ (figure1Exp i).2
  have hdvd8 : ∀ i : Fin 8, val8 i ∣ p ^ 2 * q ^ 2 := fun i ↦ by
    have hle := figure1Exp_le_two i
    exact mul_dvd_mul (Nat.pow_dvd_pow p hle.1) (Nat.pow_dvd_pow q hle.2)
  have hgt1_8 : ∀ i : Fin 8, 1 < val8 i := fun i ↦
    one_lt_prime_pow_mul hp hq (figure1Exp_ne_zero i)
  let toV : Fin 8 → NontrivialDivisor (p ^ 2 * q ^ 2) := fun i ↦ ⟨val8 i, hdvd8 i, hgt1_8 i⟩
  have hinj : Function.Injective toV := by
    intro i j hij
    have heq := prime_pow_mul_inj hp hq hpq (congrArg Subtype.val hij)
    fin_cases i <;> fin_cases j <;> simp_all [figure1Exp]
  have hsurj : Function.Surjective toV := by
    intro d
    obtain ⟨a, b, ha, hb, hab_ne, hd_eq, _, _⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq d
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · simp at hab_ne
    · exact ⟨2, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨6, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨0, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨1, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨7, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨4, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨3, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
    · exact ⟨5, Subtype.ext (by rw [hd_eq]; simp [toV, val8, figure1Exp])⟩
  have hP1 := (holdsP1_iff p q).not.mp hno
  push Not at hP1
  obtain ⟨hn_pq, hn_pq2, hn_qp, hn_qp2⟩ := hP1
  have h_one_way : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      a₁ ≤ 2 → b₁ ≤ 2 → a₂ ≤ 2 → b₂ ≤ 2 → (a₁ ≠ 0 ∨ b₁ ≠ 0) →
      p ^ a₁ * q ^ b₁ ∣ p ^ a₂ * q ^ b₂ → p ^ a₁ * q ^ b₁ < p ^ a₂ * q ^ b₂ →
      Nat.cyclicElementOrderSum (p ^ a₁ * q ^ b₁) ∣ Nat.cyclicElementOrderSum (p ^ a₂ * q ^ b₂) →
      (a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ (a₁ < a₂ ∨ b₁ < b₂) ∧
        ((a₁ = a₂ ∧ b₁ = 0) ∨ (b₁ = b₂ ∧ a₁ = 0))) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hne hdvd hlt hpsi
    have ha_le : a₁ ≤ a₂ := by
      have hp_dvd : p ^ a₁ ∣ p ^ a₂ * q ^ b₂ := dvd_trans (dvd_mul_right _ _) hdvd
      have hcop : (p ^ a₁).Coprime (q ^ b₂) := ((Nat.coprime_primes hp hq).mpr hpq).pow a₁ b₂
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.dvd_of_dvd_mul_right hp_dvd)
    have hb_le : b₁ ≤ b₂ := by
      have hq_dvd : q ^ b₁ ∣ p ^ a₂ * q ^ b₂ := dvd_trans (dvd_mul_left _ _) hdvd
      have hcop : (q ^ b₁).Coprime (p ^ a₂) := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow b₁ a₂
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hcop.dvd_of_dvd_mul_left hq_dvd)
    have hstrict : a₁ < a₂ ∨ b₁ < b₂ := by
      by_contra hnot; push Not at hnot
      rw [le_antisymm ha_le hnot.1, le_antisymm hb_le hnot.2] at hlt
      exact hlt.false
    refine ⟨ha_le, hb_le, hstrict, ?_⟩
    rcases eq_or_lt_of_le ha_le with rfl | ha_lt
    · have hb_lt : b₁ < b₂ := hstrict.resolve_left (lt_irrefl _)
      rw [cyclicOrderSum_prime_pow_mul hp hq hpq a₁ b₁,
        cyclicOrderSum_prime_pow_mul hp hq hpq a₁ b₂,
        Nat.mul_dvd_mul_iff_left (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos a₁))] at hpsi
      rcases (prime_pow_cyclicOrderSum_dvd_le_two_iff hq hb₁ hb₂).mp hpsi with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd rfl hb_lt.ne
    · rcases eq_or_lt_of_le hb_le with rfl | hb_lt
      · rw [cyclicOrderSum_prime_pow_mul hp hq hpq a₁ b₁,
          cyclicOrderSum_prime_pow_mul hp hq hpq a₂ b₁,
          Nat.mul_dvd_mul_iff_right (Nat.cyclicElementOrderSum_pos (pow_pos hq.pos b₁))] at hpsi
        rcases (prime_pow_cyclicOrderSum_dvd_le_two_iff hp ha₁ ha₂).mp hpsi with rfl | rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl ha_lt.ne
      · exfalso
        rw [cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq ha_lt (by omega) hb_lt (by omega)]
          at hpsi
        have ha₁_cases : a₁ = 0 ∨ a₁ = 1 := by omega
        have hb₁_cases : b₁ = 0 ∨ b₁ = 1 := by omega
        rcases ha₁_cases with rfl | rfl <;> rcases hb₁_cases with rfl | rfl
        · omega
        · have ha₂_cases : a₂ = 1 ∨ a₂ = 2 := by omega
          have hb₂_eq : b₂ = 2 := by omega
          subst hb₂_eq
          rcases ha₂_cases with rfl | rfl
          · simp only [pow_one, pow_zero, Nat.cyclicElementOrderSum_one] at hpsi
            exact hn_qp hpsi.2
          · simp only [pow_one, pow_zero, Nat.cyclicElementOrderSum_one] at hpsi
            exact hn_qp2 hpsi.2
        · have hb₂_cases : b₂ = 1 ∨ b₂ = 2 := by omega
          have ha₂_eq : a₂ = 2 := by omega
          subst ha₂_eq
          rcases hb₂_cases with rfl | rfl
          · simp only [pow_one, pow_zero, Nat.cyclicElementOrderSum_one] at hpsi
            exact hn_pq hpsi.1
          · simp only [pow_one, pow_zero, Nat.cyclicElementOrderSum_one] at hpsi
            exact hn_pq2 hpsi.1
        · have h22 : a₂ = 2 ∧ b₂ = 2 := by omega
          rcases h22 with ⟨rfl, rfl⟩
          simp only [pow_one] at hpsi
          exact hn_pq2 hpsi.1
  have h_one_way_conv : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      a₁ ≤ a₂ → b₁ ≤ b₂ → (a₁ < a₂ ∨ b₁ < b₂) →
      ((a₁ = a₂ ∧ b₁ = 0) ∨ (b₁ = b₂ ∧ a₁ = 0)) →
      p ^ a₁ * q ^ b₁ ∣ p ^ a₂ * q ^ b₂ ∧ p ^ a₁ * q ^ b₁ < p ^ a₂ * q ^ b₂ ∧
        Nat.cyclicElementOrderSum (p ^ a₁ * q ^ b₁) ∣
          Nat.cyclicElementOrderSum (p ^ a₂ * q ^ b₂) := by
    intro a₁ b₁ a₂ b₂ hac hbd hstrict hzero
    refine ⟨(prime_pow_mul_dvd_lt hp hq hac hbd hstrict).1,
      (prime_pow_mul_dvd_lt hp hq hac hbd hstrict).2, ?_⟩
    rw [cyclicOrderSum_prime_pow_mul hp hq hpq a₁ b₁, cyclicOrderSum_prime_pow_mul hp hq hpq a₂ b₂]
    rcases hzero with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Nat.cyclicElementOrderSum_one]
  refine
    ({ Equiv.ofBijective toV ⟨hinj, hsurj⟩ with
        map_rel_iff' := fun {i j} ↦ ?_ } :
      SimpleGraph.cycleGraph 8 ≃g cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).symm
  change (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).Adj (toV i) (toV j) ↔
    (SimpleGraph.cycleGraph 8).Adj i j
  rw [cyclicDivisorPsiGraph_adj, SimpleGraph.cycleGraph_adj, figure1_pair_adj_iff i j]
  refine ⟨fun hadj ↦ ?_, fun hcond ↦ ?_⟩
  · rcases hadj with ⟨hdvd, hlt, hpsi⟩ | ⟨hdvd, hlt, hpsi⟩
    · exact Or.inl (h_one_way (figure1Exp_le_two i).1 (figure1Exp_le_two i).2
        (figure1Exp_le_two j).1 (figure1Exp_le_two j).2 (figure1Exp_ne_zero i) hdvd hlt hpsi)
    · exact Or.inr (h_one_way (figure1Exp_le_two j).1 (figure1Exp_le_two j).2
        (figure1Exp_le_two i).1 (figure1Exp_le_two i).2 (figure1Exp_ne_zero j) hdvd hlt hpsi)
  · rcases hcond with ⟨hac, hbd, hstrict, hzero⟩ | ⟨hac, hbd, hstrict, hzero⟩
    · exact Or.inl (h_one_way_conv hac hbd hstrict hzero)
    · exact Or.inr (h_one_way_conv hac hbd hstrict hzero)

/-- For a finite cyclic group $G$ of order $p^2 q^2$ with distinct primes $p \ne q$ satisfying
`¬ HoldsP1 p q`, $\psi_G$ is isomorphic to `SimpleGraph.cycleGraph 8`. -/
noncomputable def psiDivisibilityGraphCP2Q2IsoCycle8 {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q ^ 2) (hno : ¬ HoldsP1 p q) :
    psiDivisibilityGraph G ≃g SimpleGraph.cycleGraph 8 :=
  (cyclicPsiDivisibilityGraphIso hG).trans (divisorGraphCP2Q2IsoCycle8 hp hq hpq hno)

private lemma degree_eq_two_of_iso_cycleGraph {V : Type*}
    {Γ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) (e : Γ ≃g SimpleGraph.cycleGraph n)
    [∀ v, Fintype (Γ.neighborSet v)] (v : V) : Γ.degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hdeg := SimpleGraph.cycleGraph_degree_three_le (n := m) (v := e v)
  rw [← SimpleGraph.card_neighborSet_eq_degree] at hdeg ⊢
  have hc : Fintype.card (Γ.neighborSet v) =
      Fintype.card ((SimpleGraph.cycleGraph (m + 3)).neighborSet (e v)) :=
    Fintype.card_congr (e.mapNeighborSet v)
  omega

private lemma not_degree_two_of_three_neighbors {n : ℕ}
    {v w₁ w₂ w₃ : NontrivialDivisor n}
    [Fintype ((cyclicDivisorPsiGraph n).neighborSet v)]
    (hdeg : (cyclicDivisorPsiGraph n).degree v = 2)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha1 : (cyclicDivisorPsiGraph n).Adj v w₁)
    (ha2 : (cyclicDivisorPsiGraph n).Adj v w₂)
    (ha3 : (cyclicDivisorPsiGraph n).Adj v w₃) : False := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Set.toFinset_card] at hdeg
  have hsub : ({w₁, w₂, w₃} : Finset (NontrivialDivisor n)) ⊆
      ((cyclicDivisorPsiGraph n).neighborSet v).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({w₁, w₂, w₃} : Finset (NontrivialDivisor n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle := hc3 ▸ Finset.card_le_card hsub
  omega

/-- For a finite cyclic group $G$, $\psi_G$ is isomorphic to a cycle graph (`cycleGraph n` for
some $n \ge 3$) if and only if $|G| = p^2 q^2$ for distinct primes $p \ne q$ satisfying none of
the $(P_1)$ conditions. -/
theorem isIsoCycle_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (∃ n : ℕ, 3 ≤ n ∧ Nonempty (psiDivisibilityGraph G ≃g SimpleGraph.cycleGraph n)) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 2 * q ^ 2 ∧ ¬ HoldsP1 p q := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn3, ⟨e⟩⟩
    let _ : Fintype (PsiVertex G) := Fintype.ofFinite (PsiVertex G)
    have hgt1 : 1 < Nat.card G := by
      have : Nonempty (PsiVertex G) := ⟨e.symm ⟨0, by omega⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr ((nonempty_psiVertex_iff G).mp this)
    let _ : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
    have hdeg2 : ∀ v : PsiVertex G, (psiDivisibilityGraph G).degree v = 2 :=
      degree_eq_two_of_iso_cycleGraph hn3 e
    have hπ_pos : 0 < (Nat.card G).primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hgt1)
    have hπ_lt3 : (Nat.card G).primeFactors.card < 3 := by
      by_contra hge3
      push Not at hge3
      let pf := (Nat.card G).primeFactors
      have hpf3 : 3 ≤ pf.card := hge3
      obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < pf.card)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
      have hsub_ne : 2 ≤ (pf.erase p).card := by
        rw [Finset.card_erase_of_mem hp_mem]; omega
      obtain ⟨q, hq_mem⟩ := Finset.card_pos.mp (by omega : 0 < (pf.erase p).card)
      have h2_er : 0 < ((pf.erase p).erase q).card := by
        rw [Finset.card_erase_of_mem hq_mem]; omega
      obtain ⟨r, hr_er⟩ := Finset.card_pos.mp h2_er
      have hr_mem : r ∈ pf.erase p := (Finset.mem_erase.mp hr_er).2
      have hqr : r ≠ q := (Finset.mem_erase.mp hr_er).1
      have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem).1
      have hrp : r ≠ p := (Finset.mem_erase.mp hr_mem).1
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
      have hr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_mem)
      have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq_mem)
      have hr_dvd : r ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr_mem)
      let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = Nat.card G)
      let vp : NontrivialDivisor (Nat.card G) := ⟨p, hp_dvd, hp.one_lt⟩
      let vpq : NontrivialDivisor (Nat.card G) :=
        ⟨p * q, ((Nat.coprime_primes hp hq).mpr hqp.symm).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd,
          by nlinarith [hp.one_lt, hq.one_lt]⟩
      let vpr : NontrivialDivisor (Nat.card G) :=
        ⟨p * r, ((Nat.coprime_primes hp hr).mpr hrp.symm).mul_dvd_of_dvd_of_dvd hp_dvd hr_dvd,
          by nlinarith [hp.one_lt, hr.one_lt]⟩
      have hcop_pq_r : (p * q).Coprime r :=
        ((Nat.coprime_primes hp hr).mpr hrp.symm).mul_left
          ((Nat.coprime_primes hq hr).mpr hqr.symm)
      have hpqr_gt1 : 1 < p * q * r :=
        lt_trans vpq.2.2 (lt_mul_of_one_lt_right (mul_pos hp.pos hq.pos) hr.one_lt)
      let vpqr : NontrivialDivisor (Nat.card G) :=
        ⟨p * q * r, hcop_pq_r.mul_dvd_of_dvd_of_dvd vpq.2.1 hr_dvd, hpqr_gt1⟩
      have hadj1 : (cyclicDivisorPsiGraph (Nat.card G)).Adj vp vpq :=
        (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_right p q)
          (lt_mul_of_one_lt_right hp.pos hq.one_lt)).mpr
          (by change p.cyclicElementOrderSum ∣ (p * q).cyclicElementOrderSum
              rw [((Nat.coprime_primes hp hq).mpr hqp.symm).cyclicElementOrderSum_mul]
              exact dvd_mul_right _ _)
      have hadj2 : (cyclicDivisorPsiGraph (Nat.card G)).Adj vp vpr :=
        (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_right p r)
          (lt_mul_of_one_lt_right hp.pos hr.one_lt)).mpr
          (by change p.cyclicElementOrderSum ∣ (p * r).cyclicElementOrderSum
              rw [((Nat.coprime_primes hp hr).mpr hrp.symm).cyclicElementOrderSum_mul]
              exact dvd_mul_right _ _)
      have hadj3 : (cyclicDivisorPsiGraph (Nat.card G)).Adj vp vpqr := by
        have hcop_qr : p.Coprime (q * r) :=
          ((Nat.coprime_primes hp hq).mpr hqp.symm).mul_right
            ((Nat.coprime_primes hp hr).mpr hrp.symm)
        have hlt_p_pqr : p < p * q * r := by
          calc p < p * q := lt_mul_of_one_lt_right hp.pos hq.one_lt
            _ < p * q * r := lt_mul_of_one_lt_right (mul_pos hp.pos hq.pos) hr.one_lt
        refine (cyclicDivisorPsiGraph_adj_of_dvd_lt ⟨q * r, by ring⟩ hlt_p_pqr).mpr ?_
        change p.cyclicElementOrderSum ∣ (p * q * r).cyclicElementOrderSum
        rw [show p * q * r = p * (q * r) by ring, hcop_qr.cyclicElementOrderSum_mul]
        exact dvd_mul_right _ _
      have hdeg_vp : (cyclicDivisorPsiGraph (Nat.card G)).degree vp = 2 := by
        have hdeg_iso : (psiDivisibilityGraph G).degree (iso.symm vp) =
            (cyclicDivisorPsiGraph (Nat.card G)).degree vp := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          exact (Fintype.card_congr (iso.symm.mapNeighborSet vp)).symm
        exact hdeg_iso.symm.trans (hdeg2 (iso.symm vp))
      exact not_degree_two_of_three_neighbors hdeg_vp
        (fun h ↦ hqr.symm (mul_left_cancel₀ hp.pos.ne' (congrArg Subtype.val h)))
        (fun h ↦ hr.ne_one (by
          have hv : p * q * 1 = p * q * r := by simpa using congrArg Subtype.val h
          exact (mul_left_cancel₀ (mul_pos hp.pos hq.pos).ne' hv).symm))
        (fun h ↦ hq.ne_one (by
          have hv : (p * r) * 1 = (p * r) * q := by
            calc (p * r) * 1 = p * r := mul_one _
              _ = p * q * r := congrArg Subtype.val h
              _ = (p * r) * q := by ring
          exact (mul_left_cancel₀ (mul_pos hp.pos hr.pos).ne' hv).symm))
        hadj1 hadj2 hadj3
    have hπ_cases : (Nat.card G).primeFactors.card = 1 ∨ (Nat.card G).primeFactors.card = 2 := by
      omega
    rcases hπ_cases with h1 | h2
    · exfalso
      obtain ⟨p, α, hp, hα, hcard⟩ :=
        card_eq_prime_pow_of_primeFactors_card_eq_one Nat.card_pos h1
      let iso := cyclicPsiDivisibilityGraphIso hcard
      have hdeg_all : ∀ β, 1 ≤ β → β ≤ α →
          (2 * β + 1).divisors.card + ((2 * α + 1) / (2 * β + 1) - 1) / 2 - 2 = 2 := by
        intro β hβ1 hβα
        let d : NontrivialDivisor (p ^ α) :=
          ⟨p ^ β, Nat.pow_dvd_pow p hβα, one_lt_pow₀ hp.one_lt (by omega)⟩
        have hv : Nat.card (iso.symm d).1 = p ^ β := by
          have hc := cyclicPsiDivisibilityGraphIso_apply_coe hcard (iso.symm d)
          rw [iso.apply_symm_apply] at hc
          exact hc.symm
        have hdegv := degree_primePow_cyclic hp hcard hβ1 hβα (iso.symm d) hv
        exact hdegv.symm.trans (hdeg2 (iso.symm d))
      have hdeg_1 := hdeg_all 1 (by decide) hα
      rw [show (2 * 1 + 1 : ℕ).divisors.card = 2 by decide] at hdeg_1
      have hα_range : α = 7 ∨ α = 8 ∨ α = 9 := by omega
      have hdeg_5 := hdeg_all 5 (by decide) (by omega)
      rw [show (2 * 5 + 1 : ℕ).divisors.card = 2 by decide] at hdeg_5
      rcases hα_range with rfl | rfl | rfl <;> omega
    · obtain ⟨p, q, α, β, hp, hq, hpq, hα, hβ, hcard⟩ :=
        card_eq_prime_pow_mul_prime_pow_of_primeFactors_card_eq_two Nat.card_pos h2
      let iso := cyclicPsiDivisibilityGraphIso hcard
      have hex_sub : ∀ {a b : ℕ}, a ≤ α → b ≤ β → (a ≠ 0 ∨ b ≠ 0) →
          ∃ v : PsiVertex G, Nat.card v.1 = p ^ a * q ^ b := by
        intro a b ha hb hab
        let d : NontrivialDivisor (p ^ α * q ^ β) :=
          ⟨p ^ a * q ^ b, mul_dvd_mul (Nat.pow_dvd_pow p ha) (Nat.pow_dvd_pow q hb),
            one_lt_prime_pow_mul hp hq hab⟩
        refine ⟨iso.symm d, ?_⟩
        have hc := cyclicPsiDivisibilityGraphIso_apply_coe hcard (iso.symm d)
        rw [iso.apply_symm_apply] at hc
        exact hc.symm
      have hα_ne0 : α ≠ 0 := by omega
      have hβ_ne0 : β ≠ 0 := by omega
      have hsylow_p : (Nat.card G).factorization p = α := by
        rw [hcard, Nat.factorization_mul (pow_pos hp.pos α).ne' (pow_pos hq.pos β).ne']
        simp [hp.factorization_pow, hq.factorization_pow, hpq.symm]
      have hsylow_q : (Nat.card G).factorization q = β := by
        rw [hcard, Nat.factorization_mul (pow_pos hp.pos α).ne' (pow_pos hq.pos β).ne']
        simp [hp.factorization_pow, hq.factorization_pow, hpq]
      have hpf : (Nat.card G).primeFactors = {p, q} := by
        rw [hcard, Nat.primeFactors_mul (pow_pos hp.pos α).ne' (pow_pos hq.pos β).ne',
          Nat.primeFactors_prime_pow hα_ne0 hp, Nat.primeFactors_prime_pow hβ_ne0 hq,
          Finset.union_comm]; ext r; simp [or_comm]
      have hp_in : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
      have hq_in : q ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
      have hpi2 : 2 ≤ (Nat.card G).primeFactors.card := by rw [hpf, Finset.card_pair hpq]
      have hdeg_sylow_p : (β + 1) + (2 * α + 1).divisors.card - 3 = 2 := by
        obtain ⟨vp, hvp⟩ := hex_sub (le_rfl : α ≤ α) (Nat.zero_le β) (Or.inl hα_ne0)
        have hd := degree_sylow_cyclic hpi2 hp_in vp (by simpa [hsylow_p] using hvp)
        have herase : ((Nat.card G).primeFactors.erase p) = {q} := by
          rw [hpf, Finset.erase_insert (by simp [hpq])]
        rw [herase, Finset.prod_singleton, hsylow_p, hsylow_q] at hd
        exact hd.symm.trans (hdeg2 vp)
      have hdeg_sylow_q : (α + 1) + (2 * β + 1).divisors.card - 3 = 2 := by
        obtain ⟨vq, hvq⟩ := hex_sub (Nat.zero_le α) (le_rfl : β ≤ β) (Or.inr hβ_ne0)
        have hd := degree_sylow_cyclic hpi2 hq_in vq (by simpa [hsylow_q] using hvq)
        have herase : ((Nat.card G).primeFactors.erase q) = {p} := by
          rw [hpf, Finset.pair_comm, Finset.erase_insert (by simp [hpq.symm])]
        rw [herase, Finset.prod_singleton, hsylow_p, hsylow_q] at hd
        exact hd.symm.trans (hdeg2 vq)
      have htau_ge2 : ∀ k ≥ 1, 2 ≤ (2 * k + 1).divisors.card := fun k _ ↦ by
        have hsub : ({1, 2 * k + 1} : Finset ℕ) ⊆ (2 * k + 1).divisors := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [Nat.mem_divisors]
        calc 2 = ({1, 2 * k + 1} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
          _ ≤ (2 * k + 1).divisors.card := Finset.card_le_card hsub
      have hτp_ge2 := htau_ge2 α hα
      have hτq_ge2 := htau_ge2 β hβ
      have hα_ne1 : α ≠ 1 := by
        rintro rfl
        rw [show (2 * 1 + 1 : ℕ).divisors.card = 2 by decide] at hdeg_sylow_p
        have hβ2 : β = 2 := by omega
        subst hβ2
        rw [show (2 * 2 + 1 : ℕ).divisors.card = 2 by decide] at hdeg_sylow_q
        omega
      have hβ_ne1 : β ≠ 1 := by
        rintro rfl
        rw [show (2 * 1 + 1 : ℕ).divisors.card = 2 by decide] at hdeg_sylow_q
        have hα2 : α = 2 := by omega
        subst hα2
        rw [show (2 * 2 + 1 : ℕ).divisors.card = 2 by decide] at hdeg_sylow_p
        omega
      have hα_eq2 : α = 2 := by omega
      have hβ_eq2 : β = 2 := by omega
      subst hα_eq2 hβ_eq2
      let _ : NeZero (p ^ 2 * q ^ 2) :=
        ⟨(mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)).ne'⟩
      have hdeg_div : ∀ d : NontrivialDivisor (p ^ 2 * q ^ 2),
          (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).degree d = 2 := fun d ↦ by
        have hdeg_iso : (psiDivisibilityGraph G).degree (iso.symm d) =
            (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).degree d := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          exact (Fintype.card_congr (iso.symm.mapNeighborSet d)).symm
        exact hdeg_iso.symm.trans (hdeg2 (iso.symm d))
      have hnoP1 : ¬ HoldsP1 p q := by
        intro hP1
        let vp_d : NontrivialDivisor (p ^ 2 * q ^ 2) :=
          ⟨p, dvd_trans (dvd_pow_self p (by decide)) (dvd_mul_right _ _), hp.one_lt⟩
        let vq_d : NontrivialDivisor (p ^ 2 * q ^ 2) :=
          ⟨q, dvd_trans (dvd_pow_self q (by decide)) (dvd_mul_left _ _), hq.one_lt⟩
        let vpq_d : NontrivialDivisor (p ^ 2 * q ^ 2) :=
          ⟨p * q, mul_dvd_mul (dvd_pow_self p (by decide)) (dvd_pow_self q (by decide)),
            by nlinarith [hp.one_lt, hq.one_lt]⟩
        let vpq2_d : NontrivialDivisor (p ^ 2 * q ^ 2) :=
          ⟨p * q ^ 2, mul_dvd_mul (dvd_pow_self p (by decide)) dvd_rfl,
            by nlinarith [hp.one_lt, hq.one_lt]⟩
        let vp2q_d : NontrivialDivisor (p ^ 2 * q ^ 2) :=
          ⟨p ^ 2 * q, mul_dvd_mul dvd_rfl (dvd_pow_self q (by decide)),
            by nlinarith [hp.one_lt, hq.one_lt]⟩
        let vp2q2_d : NontrivialDivisor (p ^ 2 * q ^ 2) :=
          ⟨p ^ 2 * q ^ 2, dvd_rfl, one_lt_prime_pow_mul hp hq (Or.inl (by decide))⟩
        have hadj_p_pq : (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).Adj vp_d vpq_d :=
          (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_right p q)
            (lt_mul_of_one_lt_right hp.pos hq.one_lt)).mpr
            (by change p.cyclicElementOrderSum ∣ (p * q).cyclicElementOrderSum
                rw [((Nat.coprime_primes hp hq).mpr hpq).cyclicElementOrderSum_mul]
                exact dvd_mul_right _ _)
        have hadj_p_pq2 : (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).Adj vp_d vpq2_d :=
          (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_right p (q ^ 2))
            (lt_mul_of_one_lt_right hp.pos (one_lt_pow₀ hq.one_lt (by decide)))).mpr
            (by change p.cyclicElementOrderSum ∣ (p * q ^ 2).cyclicElementOrderSum
                rw [(((Nat.coprime_primes hp hq).mpr hpq).pow_right 2).cyclicElementOrderSum_mul]
                exact dvd_mul_right _ _)
        have hadj_q_pq : (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).Adj vq_d vpq_d :=
          (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_left q p)
            (lt_mul_of_one_lt_left hq.pos hp.one_lt)).mpr
            (by change q.cyclicElementOrderSum ∣ (p * q).cyclicElementOrderSum
                rw [((Nat.coprime_primes hp hq).mpr hpq).cyclicElementOrderSum_mul]
                exact dvd_mul_left _ _)
        have hadj_q_p2q : (cyclicDivisorPsiGraph (p ^ 2 * q ^ 2)).Adj vq_d vp2q_d :=
          (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_left q (p ^ 2))
            (lt_mul_of_one_lt_left hq.pos (one_lt_pow₀ hp.one_lt (by decide)))).mpr
            (by change q.cyclicElementOrderSum ∣ (p ^ 2 * q).cyclicElementOrderSum
                rw [(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).cyclicElementOrderSum_mul]
                exact dvd_mul_left _ _)
        have hne_pq_pq2 : vpq_d ≠ vpq2_d := fun h ↦ by
          have hv : p ^ 1 * q ^ 1 = p ^ 1 * q ^ 2 := by
            simp only [pow_one]; exact congrArg Subtype.val h
          exact absurd (prime_pow_mul_inj hp hq hpq hv).2 (by decide)
        have hne_pq_p2q : vpq_d ≠ vp2q_d := fun h ↦ by
          have hv : p ^ 1 * q ^ 1 = p ^ 2 * q ^ 1 := by
            simp only [pow_one]; exact congrArg Subtype.val h
          exact absurd (prime_pow_mul_inj hp hq hpq hv).1 (by decide)
        have hne_pq2_p2q : vpq2_d ≠ vp2q_d := fun h ↦ by
          have hv : p ^ 1 * q ^ 2 = p ^ 2 * q ^ 1 := by
            simp only [pow_one]; exact congrArg Subtype.val h
          exact absurd (prime_pow_mul_inj hp hq hpq hv).1 (by decide)
        have hne_pq_p2q2 : vpq_d ≠ vp2q2_d := fun h ↦ by
          have hv : p ^ 1 * q ^ 1 = p ^ 2 * q ^ 2 := by
            simp only [pow_one]; exact congrArg Subtype.val h
          exact absurd (prime_pow_mul_inj hp hq hpq hv).1 (by decide)
        have hne_pq2_p2q2 : vpq2_d ≠ vp2q2_d := fun h ↦ by
          have hv : p ^ 1 * q ^ 2 = p ^ 2 * q ^ 2 := by
            simp only [pow_one]; exact congrArg Subtype.val h
          exact absurd (prime_pow_mul_inj hp hq hpq hv).1 (by decide)
        have hne_p2q_p2q2 : vp2q_d ≠ vp2q2_d := fun h ↦ by
          have hv : p ^ 2 * q ^ 1 = p ^ 2 * q ^ 2 := by
            simp only [pow_one]; exact congrArg Subtype.val h
          exact absurd (prime_pow_mul_inj hp hq hpq hv).2 (by decide)
        have hp_lt_p2q : p < p ^ 2 * q := by
          calc p < p ^ 2 := lt_self_pow₀ hp.one_lt (by decide)
            _ < p ^ 2 * q := lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt
        have hp_lt_p2q2 : p < p ^ 2 * q ^ 2 :=
          lt_trans hp_lt_p2q
            (Nat.mul_lt_mul_of_pos_left (lt_self_pow₀ hq.one_lt (by decide)) (pow_pos hp.pos 2))
        have hq_lt_pq2 : q < p * q ^ 2 := by
          calc q < q ^ 2 := lt_self_pow₀ hq.one_lt (by decide)
            _ < p * q ^ 2 := lt_mul_of_one_lt_left (pow_pos hq.pos 2) hp.one_lt
        have hq_lt_p2q2 : q < p ^ 2 * q ^ 2 :=
          lt_trans hq_lt_pq2
            (Nat.mul_lt_mul_of_pos_right (lt_self_pow₀ hp.one_lt (by decide)) (pow_pos hq.pos 2))
        rw [holdsP1_iff] at hP1
        rcases hP1 with hp_q | hp_q2 | hq_p | hq_p2
        · exact not_degree_two_of_three_neighbors (hdeg_div vp_d) hne_pq_pq2 hne_pq_p2q
            hne_pq2_p2q hadj_p_pq hadj_p_pq2
            ((cyclicDivisorPsiGraph_adj_of_dvd_lt
              (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) q) hp_lt_p2q).mpr
              (by change p.cyclicElementOrderSum ∣ (p ^ 2 * q).cyclicElementOrderSum
                  rw [(((Nat.coprime_primes hp hq).mpr hpq).pow_left 2).cyclicElementOrderSum_mul]
                  exact dvd_mul_of_dvd_right hp_q _))
        · exact not_degree_two_of_three_neighbors (hdeg_div vp_d) hne_pq_pq2 hne_pq_p2q2
            hne_pq2_p2q2 hadj_p_pq hadj_p_pq2
            ((cyclicDivisorPsiGraph_adj_of_dvd_lt
              (dvd_mul_of_dvd_left (dvd_pow_self p (by decide)) _) hp_lt_p2q2).mpr
              (by change p.cyclicElementOrderSum ∣ (p ^ 2 * q ^ 2).cyclicElementOrderSum
                  rw [cyclicOrderSum_prime_pow_mul hp hq hpq 2 2]
                  exact dvd_mul_of_dvd_right hp_q2 _))
        · exact not_degree_two_of_three_neighbors (hdeg_div vq_d) hne_pq_p2q hne_pq_pq2
            hne_pq2_p2q.symm hadj_q_pq hadj_q_p2q
            ((cyclicDivisorPsiGraph_adj_of_dvd_lt
              (dvd_mul_of_dvd_right (dvd_pow_self q (by decide)) p) hq_lt_pq2).mpr
              (by change q.cyclicElementOrderSum ∣ (p * q ^ 2).cyclicElementOrderSum
                  rw [(((Nat.coprime_primes hp hq).mpr hpq).pow_right 2).cyclicElementOrderSum_mul]
                  exact dvd_mul_of_dvd_left hq_p _))
        · exact not_degree_two_of_three_neighbors (hdeg_div vq_d) hne_pq_p2q hne_pq_p2q2
            hne_p2q_p2q2 hadj_q_pq hadj_q_p2q
            ((cyclicDivisorPsiGraph_adj_of_dvd_lt
              (dvd_mul_of_dvd_right (dvd_pow_self q (by decide)) _) hq_lt_p2q2).mpr
              (by change q.cyclicElementOrderSum ∣ (p ^ 2 * q ^ 2).cyclicElementOrderSum
                  rw [cyclicOrderSum_prime_pow_mul hp hq hpq 2 2]
                  exact dvd_mul_of_dvd_left hq_p2 _))
      exact ⟨p, q, hp, hq, hpq, hcard, hnoP1⟩
  · rintro ⟨p, q, hp, hq, hpq, hcard, hno⟩
    exact ⟨8, by decide, ⟨psiDivisibilityGraphCP2Q2IsoCycle8 hp hq hpq hcard hno⟩⟩

end CycleCharacterization

end Papers.arxiv_2203_00071
