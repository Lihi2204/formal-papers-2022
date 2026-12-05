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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_00071.Cycles

import Mathlib.Tactic.IntervalCases

/-!
# Bipartiteness of $\psi_G$ and Non-Isomorphic Same-Graph Witness

This module formalizes Proposition 2.5, Figures 2–4, and the non-isomorphic group witness
$\psi_{C_{2^{12}}} \cong \psi_{C_{3^{12}}}$ (`arXiv:2203.00071v1`, Section 2, lines 236–554) of
Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*.

## Main declarations

- `Papers.arxiv_2203_00071.figure2_isBipartiteWith`,
  `Papers.arxiv_2203_00071.isBipartite_psiDivisibilityGraph_prime_pow`: prime-power bipartitions
  for $C_{p^\alpha}$ ($\alpha \le 12$, Figure 2).
- `Papers.arxiv_2203_00071.isBipartiteWith_two_prime_pow_le_three`,
  `Papers.arxiv_2203_00071.figure3_isBipartiteWith_p3q`,
  `Papers.arxiv_2203_00071.figure3_isBipartiteWith_p2q2`,
  `Papers.arxiv_2203_00071.isBipartiteWith_p3q2_of_not_holdsP2`,
  `Papers.arxiv_2203_00071.figure4_isBipartiteWith_p3q3`: explicit `IsBipartiteWith`
  decompositions for $C_{p^\alpha q^\beta}$ ($1 \le \alpha, \beta \le 3$, Figures 3–4).
- `Papers.arxiv_2203_00071.not_isBipartite_c_p2q2_of_mutual_dvd`: if $|G| = p^2 q^2$
  ($p \ne q$ primes) and $\psi(p) \mid \psi(q^2) \land \psi(q) \mid \psi(p^2)$, then
  $(C_p, C_{pq}, C_{p^2 q^2})$ is a triangle in $\psi_G$.
- `Papers.arxiv_2203_00071.isBipartite_psiDivisibilityGraph_iff`,
  `Papers.arxiv_2203_00071.exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff`,
  `Papers.arxiv_2203_00071.exists_nonempty_isBipartiteWith_psiDivisibilityGraph_imp`,
  `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff_of_noMutualDvd`,
  and `Papers.arxiv_2203_00071.forall_zmod_literal_bipartite_iff_noMutualDvd`:
  unconditional exact characterizations (both 2-colorability `SimpleGraph.IsBipartite` and
  nonempty-partite-set bipartition), unconditional forward implication, conditional exact
  characterization under `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`, and exact
  equivalence between the literal four-branch characterization across all cyclic groups
  `Multiplicative (ZMod n)` and `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`.
- `Papers.arxiv_2203_00071.divisorGraphPrimePowIso`,
  `Papers.arxiv_2203_00071.psiDivisibilityGraphTwoPowTwelveIsoThreePowTwelve`,
  `Papers.arxiv_2203_00071.isEmpty_mulEquiv_two_pow_twelve_three_pow_twelve`:
  $\psi_{C_{2^{12}}} \simeq_g \psi_{C_{3^{12}}}$ while $C_{2^{12}} \not\cong C_{3^{12}}$.

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`):
  - Section 2, Proposition 2.5 and Figures 2–4, lines 236–552:
    `Papers.arxiv_2203_00071.figure2_isBipartiteWith`,
    `Papers.arxiv_2203_00071.figure3_isBipartiteWith_p3q`,
    `Papers.arxiv_2203_00071.figure3_isBipartiteWith_p2q2`,
    `Papers.arxiv_2203_00071.isBipartiteWith_p3q2_of_not_holdsP2`,
    `Papers.arxiv_2203_00071.figure4_isBipartiteWith_p3q3`,
    `Papers.arxiv_2203_00071.isBipartite_psiDivisibilityGraph_iff`,
    `Papers.arxiv_2203_00071.exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff`,
    `Papers.arxiv_2203_00071.exists_nonempty_isBipartiteWith_psiDivisibilityGraph_imp`,
    `exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff_of_noMutualDvd`,
    `Papers.arxiv_2203_00071.forall_zmod_literal_bipartite_iff_noMutualDvd`.
  - Section 2, non-isomorphic group witness, line 554:
    `Papers.arxiv_2203_00071.divisorGraphPrimePowIso`,
    `Papers.arxiv_2203_00071.psiDivisibilityGraphTwoPowTwelveIsoThreePowTwelve`,
    `Papers.arxiv_2203_00071.isEmpty_mulEquiv_two_pow_twelve_three_pow_twelve`.
-/

public section

namespace Papers.arxiv_2203_00071

/-! ### 1. Bipartition Builders for $C_{p^\alpha}$ and $C_{p^\alpha q^\beta}$ -/

section BipartitionBuilders

private lemma figure2_exp_bipartite {a b : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
    (hb1 : 1 ≤ b) (hb12 : b ≤ 12) :
    ((a < b ∧ 2 * a + 1 ∣ 2 * b + 1) ∨ (b < a ∧ 2 * b + 1 ∣ 2 * a + 1)) →
      (a ∈ ({1, 2, 3, 5, 6, 8} : Finset ℕ) ∧ b ∈ ({4, 7, 9, 10, 11, 12} : Finset ℕ)) ∨
        (a ∈ ({4, 7, 9, 10, 11, 12} : Finset ℕ) ∧ b ∈ ({1, 2, 3, 5, 6, 8} : Finset ℕ)) := by
  interval_cases a <;> interval_cases b <;> decide

/-- For any prime $p$ and $\alpha \le 12$, the $\psi$-divisibility graph of a cyclic group of
order $p^\alpha$ is 2-colorable (`SimpleGraph.IsBipartite`), separated by exponent sets
$\{1, 2, 3, 5, 6, 8\}$ and $\{4, 7, 9, 10, 11, 12\}$. -/
theorem isBipartite_psiDivisibilityGraph_prime_pow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p α : ℕ} (hp : p.Prime) (hα12 : α ≤ 12) (hG : Nat.card G = p ^ α) :
    (psiDivisibilityGraph G).IsBipartite := by
  classical
  let iso := cyclicPsiDivisibilityGraphIso hG
  let leftExps : Finset ℕ := {1, 2, 3, 5, 6, 8}
  have hcol : (cyclicDivisorPsiGraph (p ^ α)).IsBipartite := by
    refine ⟨⟨fun d ↦ if d.1.factorization p ∈ leftExps then (0 : Fin 2) else 1,
      fun {u v} hadj ↦ ?_⟩⟩
    obtain ⟨a, ha1, ha_le, hua, hfu⟩ := nontrivialDivisor_prime_pow_eq hp u
    obtain ⟨b, hb1, hb_le, hvb, hfv⟩ := nontrivialDivisor_prime_pow_eq hp v
    have ha_le12 : a ≤ 12 := le_trans ha_le hα12
    have hb_le12 : b ≤ 12 := le_trans hb_le hα12
    have hdvd_odd : (a < b ∧ 2 * a + 1 ∣ 2 * b + 1) ∨ (b < a ∧ 2 * b + 1 ∣ 2 * a + 1) := by
      rw [cyclicDivisorPsiGraph_adj] at hadj
      rcases hadj with ⟨_, hlt, hpsi⟩ | ⟨_, hlt, hpsi⟩
      · refine Or.inl ⟨(Nat.pow_lt_pow_iff_right hp.one_lt).mp (hua ▸ hvb ▸ hlt), ?_⟩
        rwa [hua, hvb, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      · refine Or.inr ⟨(Nat.pow_lt_pow_iff_right hp.one_lt).mp (hua ▸ hvb ▸ hlt), ?_⟩
        rwa [hua, hvb, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
    dsimp
    rw [hfu, hfv]
    rcases figure2_exp_bipartite ha1 ha_le12 hb1 hb_le12 hdvd_odd with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
    · have hb_not : b ∉ leftExps := by
        intro hbL
        simp only [leftExps, Finset.mem_insert, Finset.mem_singleton] at hbL hbR
        omega
      change (if a ∈ leftExps then (0 : Fin 2) else 1) ≠ if b ∈ leftExps then 0 else 1
      rw [ite_eq_left haL, ite_eq_right hb_not]
      decide
    · have ha_not : a ∉ leftExps := by
        intro haL
        simp only [leftExps, Finset.mem_insert, Finset.mem_singleton] at haL haR
        omega
      change (if a ∈ leftExps then (0 : Fin 2) else 1) ≠ if b ∈ leftExps then 0 else 1
      rw [ite_eq_right ha_not, ite_eq_left hbL]
      decide
  obtain ⟨c⟩ := hcol
  exact ⟨c.comp iso.toHom⟩

/-- Explicit bipartition of $\psi_G$ for a cyclic group $G$ of order $p^{12}$ into left exponents
$\{1, 2, 3, 5, 6, 8\}$ and right exponents $\{4, 7, 9, 10, 11, 12\}$. -/
theorem figure2_isBipartiteWith {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 12) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G | (Nat.card v.1).factorization p ∈ ({1, 2, 3, 5, 6, 8} : Finset ℕ)}
      {v : PsiVertex G | (Nat.card v.1).factorization p ∈ ({4, 7, 9, 10, 11, 12} : Finset ℕ)} := by
  let iso := cyclicPsiDivisibilityGraphIso hG
  refine ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_, fun u v hadj ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    omega
  · have hadj' : (cyclicDivisorPsiGraph (p ^ 12)).Adj (iso u) (iso v) :=
      iso.map_adj_iff.mpr hadj
    obtain ⟨a, ha1, ha_le, hua, hfu⟩ := nontrivialDivisor_prime_pow_eq hp (iso u)
    obtain ⟨b, hb1, hb_le, hvb, hfv⟩ := nontrivialDivisor_prime_pow_eq hp (iso v)
    have hfu' : (Nat.card u.1).factorization p = a := hfu
    have hfv' : (Nat.card v.1).factorization p = b := hfv
    have hdvd_odd : (a < b ∧ 2 * a + 1 ∣ 2 * b + 1) ∨ (b < a ∧ 2 * b + 1 ∣ 2 * a + 1) := by
      rw [cyclicDivisorPsiGraph_adj] at hadj'
      rcases hadj' with ⟨_, hlt, hpsi⟩ | ⟨_, hlt, hpsi⟩
      · refine Or.inl ⟨(Nat.pow_lt_pow_iff_right hp.one_lt).mp (hua ▸ hvb ▸ hlt), ?_⟩
        rwa [hua, hvb, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      · refine Or.inr ⟨(Nat.pow_lt_pow_iff_right hp.one_lt).mp (hua ▸ hvb ▸ hlt), ?_⟩
        rwa [hua, hvb, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
    simp only [Set.mem_ofPred_eq, hfu', hfv']
    exact figure2_exp_bipartite ha1 ha_le hb1 hb_le hdvd_odd

/-- For a cyclic group $G$ of order $p^\alpha q^\beta$ with distinct primes $p \ne q$ and
$1 \le \alpha, \beta \le 3$, if no divisibility $\psi(p^a q^b) \mid \psi(p^c q^d)$ holds among
mixed divisors ($a, b, c, d \ge 1$), then $\psi_G$ is bipartite between pure prime-power vertices
$V_1 = \{C_{p^a}, C_{q^b}\}$ and mixed vertices $V_2 = \{C_{p^a q^b} \mid a, b \ge 1\}$. -/
theorem isBipartiteWith_two_prime_pow_le_three {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hα3 : α ≤ 3) (hβ3 : β ≤ 3) (hG : Nat.card G = p ^ α * q ^ β)
    (hno_inner : ∀ a b c d : ℕ, 1 ≤ a → a ≤ α → 1 ≤ b → b ≤ β →
      a ≤ c → c ≤ α → b ≤ d → d ≤ β → (a < c ∨ b < d) →
      ¬ (Nat.cyclicElementOrderSum (p ^ a * q ^ b) ∣
          Nat.cyclicElementOrderSum (p ^ c * q ^ d))) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G |
        (Nat.card v.1).factorization p = 0 ∨ (Nat.card v.1).factorization q = 0}
      {v : PsiVertex G |
        1 ≤ (Nat.card v.1).factorization p ∧ 1 ≤ (Nat.card v.1).factorization q} := by
  let iso := cyclicPsiDivisibilityGraphIso hG
  refine ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_, fun u v hadj ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hv1 hv2
    omega
  · have hadj' : (cyclicDivisorPsiGraph (p ^ α * q ^ β)).Adj (iso u) (iso v) :=
      iso.map_adj_iff.mpr hadj
    obtain ⟨a, b, ha, hb, hab_ne, hua, hpu, hqu⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq (iso u)
    obtain ⟨c, d, hc, hd, hcd_ne, hvc, hpv, hqv⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq (iso v)
    have hpu' : (Nat.card u.1).factorization p = a := hpu
    have hqu' : (Nat.card u.1).factorization q = b := hqu
    have hpv' : (Nat.card v.1).factorization p = c := hpv
    have hqv' : (Nat.card v.1).factorization q = d := hqv
    have h_dvd_ord : ∀ x₁ y₁ x₂ y₂ : ℕ, p ^ x₁ * q ^ y₁ ∣ p ^ x₂ * q ^ y₂ →
        x₁ ≤ x₂ ∧ y₁ ≤ y₂ := fun x₁ y₁ x₂ y₂ hdvd ↦ by
      have hx : p ^ x₁ ∣ p ^ x₂ * q ^ y₂ := dvd_trans (dvd_mul_right _ _) hdvd
      have hy : q ^ y₁ ∣ p ^ x₂ * q ^ y₂ := dvd_trans (dvd_mul_left _ _) hdvd
      have hcop1 : (p ^ x₁).Coprime (q ^ y₂) := ((Nat.coprime_primes hp hq).mpr hpq).pow x₁ y₂
      have hcop2 : (q ^ y₁).Coprime (p ^ x₂) :=
        ((Nat.coprime_primes hq hp).mpr hpq.symm).pow y₁ x₂
      exact ⟨(Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop1.dvd_of_dvd_mul_right hx),
        (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hcop2.dvd_of_dvd_mul_left hy)⟩
    have hno_pure_one_way : ∀ x₁ y₁ x₂ y₂ : ℕ,
        x₂ ≤ 3 → y₂ ≤ 3 → (x₁ ≠ 0 ∨ y₁ ≠ 0) → (x₁ = 0 ∨ y₁ = 0) → (x₂ = 0 ∨ y₂ = 0) →
        p ^ x₁ * q ^ y₁ ∣ p ^ x₂ * q ^ y₂ → p ^ x₁ * q ^ y₁ < p ^ x₂ * q ^ y₂ →
        Nat.cyclicElementOrderSum (p ^ x₁ * q ^ y₁) ∣
          Nat.cyclicElementOrderSum (p ^ x₂ * q ^ y₂) → False := by
      intro x₁ y₁ x₂ y₂ hx₂3 hy₂3 hne₁ hpure₁ hpure₂ hdvd hlt hpsi
      obtain ⟨hxle, hyle⟩ := h_dvd_ord x₁ y₁ x₂ y₂ hdvd
      rcases hpure₁ with rfl | rfl <;> rcases hpure₂ with rfl | rfl
      · have hy₁_pos : 1 ≤ y₁ := by omega
        have hy_lt : y₁ < y₂ := lt_of_le_of_ne hyle fun heq ↦ hlt.ne (by rw [heq])
        simp only [pow_zero, one_mul, hq.cyclicElementOrderSum_pow_dvd_iff] at hpsi
        have hcases : (y₁ = 1 ∧ y₂ = 2) ∨ (y₁ = 1 ∧ y₂ = 3) ∨ (y₁ = 2 ∧ y₂ = 3) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact absurd hpsi (by decide)
      · omega
      · omega
      · have hx₁_pos : 1 ≤ x₁ := by omega
        have hx_lt : x₁ < x₂ := lt_of_le_of_ne hxle fun heq ↦ hlt.ne (by rw [heq])
        simp only [pow_zero, mul_one, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
        have hcases : (x₁ = 1 ∧ x₂ = 2) ∨ (x₁ = 1 ∧ x₂ = 3) ∨ (x₁ = 2 ∧ x₂ = 3) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact absurd hpsi (by decide)
    have hadj_or : (p ^ a * q ^ b ∣ p ^ c * q ^ d ∧ p ^ a * q ^ b < p ^ c * q ^ d ∧
          Nat.cyclicElementOrderSum (p ^ a * q ^ b) ∣
            Nat.cyclicElementOrderSum (p ^ c * q ^ d)) ∨
        (p ^ c * q ^ d ∣ p ^ a * q ^ b ∧ p ^ c * q ^ d < p ^ a * q ^ b ∧
          Nat.cyclicElementOrderSum (p ^ c * q ^ d) ∣
            Nat.cyclicElementOrderSum (p ^ a * q ^ b)) := by
      simpa [hua, hvc] using (cyclicDivisorPsiGraph_adj _ _).mp hadj'
    have hnot_both_V1 : ¬ ((a = 0 ∨ b = 0) ∧ (c = 0 ∨ d = 0)) := by
      rintro ⟨h1, h2⟩
      rcases hadj_or with ⟨hdvd, hlt, hpsi⟩ | ⟨hdvd, hlt, hpsi⟩
      · exact hno_pure_one_way a b c d (le_trans hc hα3) (le_trans hd hβ3)
          hab_ne h1 h2 hdvd hlt hpsi
      · exact hno_pure_one_way c d a b (le_trans ha hα3) (le_trans hb hβ3)
          hcd_ne h2 h1 hdvd hlt hpsi
    have hnot_both_V2 : ¬ ((1 ≤ a ∧ 1 ≤ b) ∧ (1 ≤ c ∧ 1 ≤ d)) := by
      rintro ⟨⟨ha1, hb1⟩, ⟨hc1, hd1⟩⟩
      rcases hadj_or with ⟨hdvd, hlt, hpsi⟩ | ⟨hdvd, hlt, hpsi⟩
      · obtain ⟨hac, hbd⟩ := h_dvd_ord a b c d hdvd
        have hstrict : a < c ∨ b < d := by
          by_contra hnot; push Not at hnot
          rw [le_antisymm hac hnot.1, le_antisymm hbd hnot.2] at hlt
          exact hlt.false
        exact hno_inner a b c d ha1 ha hb1 hb hac hc hbd hd hstrict hpsi
      · obtain ⟨hca, hdb⟩ := h_dvd_ord c d a b hdvd
        have hstrict : c < a ∨ d < b := by
          by_contra hnot; push Not at hnot
          rw [le_antisymm hca hnot.1, le_antisymm hdb hnot.2] at hlt
          exact hlt.false
        exact hno_inner c d a b hc1 hc hd1 hd hca ha hdb hb hstrict hpsi
    simp only [Set.mem_ofPred_eq, hpu', hqu', hpv', hqv']
    omega

/-- Explicit bipartition of $\psi_G$ for a cyclic group $G$ of order $p^\alpha q$ ($p \ne q$ primes,
$1 \le \alpha \le 3$), unifying the $C_{pq}$, $C_{p^2 q}$, and $C_{p^3 q}$ cases. -/
theorem figure3_isBipartiteWith_p_pow_q {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q α : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα3 : α ≤ 3)
    (hG : Nat.card G = p ^ α * q) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G |
        (Nat.card v.1).factorization p = 0 ∨ (Nat.card v.1).factorization q = 0}
      {v : PsiVertex G |
        1 ≤ (Nat.card v.1).factorization p ∧ 1 ≤ (Nat.card v.1).factorization q} := by
  have hG' : Nat.card G = p ^ α * q ^ 1 := by simpa using hG
  refine isBipartiteWith_two_prime_pow_le_three hp hq hpq hα3 (by decide) hG' ?_
  intro a b c d ha1 _ hb1 _ hac hc hbd hd hstrict
  have hbd_eq : b = d := by omega
  exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq (le_trans hc hα3)
    (by omega) ha1 hb1 hac hbd hstrict (Or.inr hbd_eq)

/-- Specialization of `figure3_isBipartiteWith_p_pow_q` to $G \cong C_{p^3 q}$. -/
theorem figure3_isBipartiteWith_p3q {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G |
        (Nat.card v.1).factorization p = 0 ∨ (Nat.card v.1).factorization q = 0}
      {v : PsiVertex G |
        1 ≤ (Nat.card v.1).factorization p ∧ 1 ≤ (Nat.card v.1).factorization q} :=
  figure3_isBipartiteWith_p_pow_q hp hq hpq (by decide) hG

/-- Explicit bipartition of $\psi_G$ for a cyclic group $G$ of order $p^2 q^2$ ($p \ne q$ primes)
when $\neg (\psi(p) \mid \psi(q^2) \land \psi(q) \mid \psi(p^2))$. -/
theorem figure3_isBipartiteWith_p2q2 {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q ^ 2)
    (hno : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2))) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G |
        (Nat.card v.1).factorization p = 0 ∨ (Nat.card v.1).factorization q = 0}
      {v : PsiVertex G |
        1 ≤ (Nat.card v.1).factorization p ∧ 1 ≤ (Nat.card v.1).factorization q} := by
  refine isBipartiteWith_two_prime_pow_le_three hp hq hpq (by decide) (by decide) hG ?_
  intro a b c d ha1 ha2 hb1 hb2 hac hc2 hbd hd2 hstrict hpsi
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq (by omega) (by omega)
      ha1 hb1 le_rfl hbd hstrict (Or.inl rfl) hpsi
  · rcases eq_or_lt_of_le hbd with rfl | hbd_lt
    · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq (by omega) (by omega)
        ha1 hb1 hac le_rfl hstrict (Or.inr rfl) hpsi
    · have heq : a = 1 ∧ c = 2 ∧ b = 1 ∧ d = 2 := by omega
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rw [cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq (by decide) (by decide)
        (by decide) (by decide), pow_one, pow_one] at hpsi
      exact hno hpsi

/-- Explicit bipartition of $\psi_G$ for a cyclic group $G$ of order $p^3 q^2$ ($p \ne q$ primes)
when `¬ HoldsP2 p q`. -/
theorem isBipartiteWith_p3q2_of_not_holdsP2 {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q ^ 2)
    (hno : ¬ HoldsP2 p q) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G |
        (Nat.card v.1).factorization p = 0 ∨ (Nat.card v.1).factorization q = 0}
      {v : PsiVertex G |
        1 ≤ (Nat.card v.1).factorization p ∧ 1 ≤ (Nat.card v.1).factorization q} := by
  refine isBipartiteWith_two_prime_pow_le_three hp hq hpq (by decide) (by decide) hG ?_
  intro a b c d ha1 _ hb1 _ hac hc3 hbd hd2 hstrict hpsi
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq hc3 (by omega)
      ha1 hb1 le_rfl hbd hstrict (Or.inl rfl) hpsi
  · rcases eq_or_lt_of_le hbd with rfl | hbd_lt
    · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq hc3 (by omega)
        ha1 hb1 hac le_rfl hstrict (Or.inr rfl) hpsi
    · rw [cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq hac_lt hc3 hbd_lt (by omega)] at hpsi
      rw [holdsP2_iff] at hno
      have ha_cases : (a = 1 ∧ c = 2) ∨ (a = 1 ∧ c = 3) ∨ (a = 2 ∧ c = 3) := by omega
      have hb_eq : b = 1 ∧ d = 2 := by omega
      rcases hb_eq with ⟨rfl, rfl⟩
      rcases ha_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno (Or.inl (by simpa only [pow_one] using hpsi))
      · exact hno (Or.inr (Or.inl (by simpa only [pow_one] using hpsi)))
      · exact hno (Or.inr (Or.inr (by simpa only [pow_one] using hpsi)))

/-- Explicit bipartition of $\psi_G$ for a cyclic group $G$ of order $p^3 q^3$ ($p \ne q$ primes)
when `¬ HoldsP3 p q`. -/
theorem figure4_isBipartiteWith_p3q3 {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q ^ 3)
    (hno : ¬ HoldsP3 p q) :
    (psiDivisibilityGraph G).IsBipartiteWith
      {v : PsiVertex G |
        (Nat.card v.1).factorization p = 0 ∨ (Nat.card v.1).factorization q = 0}
      {v : PsiVertex G |
        1 ≤ (Nat.card v.1).factorization p ∧ 1 ≤ (Nat.card v.1).factorization q} := by
  refine isBipartiteWith_two_prime_pow_le_three hp hq hpq (by decide) (by decide) hG ?_
  intro a b c d ha1 _ hb1 _ hac hc3 hbd hd3 hstrict hpsi
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq hc3 hd3
      ha1 hb1 le_rfl hbd hstrict (Or.inl rfl) hpsi
  · rcases eq_or_lt_of_le hbd with rfl | hbd_lt
    · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq hc3 hd3
        ha1 hb1 hac le_rfl hstrict (Or.inr rfl) hpsi
    · rw [cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq hac_lt hc3 hbd_lt hd3] at hpsi
      rw [holdsP3_iff] at hno
      have ha_cases : (a = 1 ∧ c = 2) ∨ (a = 1 ∧ c = 3) ∨ (a = 2 ∧ c = 3) := by omega
      have hb_cases : (b = 1 ∧ d = 2) ∨ (b = 1 ∧ d = 3) ∨ (b = 2 ∧ d = 3) := by omega
      rcases ha_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hb_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hno (Or.inl (by simpa only [pow_one] using hpsi))
      · exact hno (Or.inr (Or.inr (Or.inl (by simpa only [pow_one] using hpsi))))
      · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by simpa only [pow_one] using hpsi)))))))))
      · exact hno (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [pow_one] using hpsi)))))
      · exact hno (Or.inr (Or.inl (by simpa only [pow_one] using hpsi)))
      · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by simpa only [pow_one] using hpsi))))))))
      · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (by simpa only [pow_one] using hpsi)))))))))
      · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by simpa only [pow_one] using hpsi)))))))
      · exact hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpsi)))))

/-- For any cyclic group $G$ of order $p^\alpha q^\beta$ ($p \ne q$ primes,
$a < c \le \alpha \le 3$, $b < d \le \beta \le 3$), simultaneous cross-divisibilities
$\psi(p^a) \mid \psi(q^d)$ and $\psi(q^b) \mid \psi(p^c)$ yield the triangle
$(C_{p^a}, C_{p^a q^b}, C_{p^c q^d})$ in $\psi_G$, refuting bipartiteness and forcing
$\mathrm{egirth}(\psi_G) = 3$. -/
theorem not_isBipartite_and_egirth_eq_three_of_cross_dvd {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q α β a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha1 : 1 ≤ a) (hac : a < c) (hcα : c ≤ α) (hα3 : α ≤ 3)
    (hb1 : 1 ≤ b) (hbd : b < d) (hdβ : d ≤ β) (hβ3 : β ≤ 3)
    (hG : Nat.card G = p ^ α * q ^ β)
    (hp_qd : Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (q ^ d))
    (hq_pc : Nat.cyclicElementOrderSum (q ^ b) ∣ Nat.cyclicElementOrderSum (p ^ c)) :
    ¬ (psiDivisibilityGraph G).IsBipartite ∧ (psiDivisibilityGraph G).egirth = 3 := by
  have hz_dvd : p ^ c * q ^ d ∣ Nat.card G :=
    hG ▸ mul_dvd_mul (Nat.pow_dvd_pow p hcα) (Nat.pow_dvd_pow q hdβ)
  have hxy_lt : p ^ a < p ^ a * q ^ b :=
    lt_mul_of_one_lt_right (pow_pos hp.pos a) (one_lt_pow₀ hq.one_lt (by omega))
  have hyz_lt : p ^ a * q ^ b < p ^ c * q ^ d := by
    calc p ^ a * q ^ b < p ^ c * q ^ b :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt hac) (pow_pos hq.pos b)
      _ < p ^ c * q ^ d :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hbd) (pow_pos hp.pos c)
  refine not_isBipartite_and_egirth_eq_three_of_divisor_triangle
    (one_lt_pow₀ hp.one_lt (by omega)) hz_dvd
    (dvd_mul_right _ _) hxy_lt
    (mul_dvd_mul (Nat.pow_dvd_pow p hac.le) (Nat.pow_dvd_pow q hbd.le)) hyz_lt
    (by rw [cyclicOrderSum_prime_pow_mul hp hq hpq a b]; exact dvd_mul_right _ _)
    ((cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq hac (le_trans hcα hα3)
      hbd (le_trans hdβ hβ3)).mpr ⟨hp_qd, hq_pc⟩)

/-- Specialization of `not_isBipartite_and_egirth_eq_three_of_cross_dvd` to $G \cong C_{p^2 q^2}$:
if $\psi(p) \mid \psi(q^2)$ and $\psi(q) \mid \psi(p^2)$, then $(C_p, C_{pq}, C_{p^2 q^2})$ is a
triangle in $\psi_G$, so $\psi_G$ is not bipartite. -/
theorem not_isBipartite_c_p2q2_of_mutual_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q ^ 2)
    (hm : Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2)) :
    ¬ (psiDivisibilityGraph G).IsBipartite :=
  (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq (a := 1) (c := 2) (b := 1) (d := 2)
    (by decide) (by decide) le_rfl (by decide) (by decide) (by decide) le_rfl (by decide) hG
    (by simpa using hm.1) (by simpa using hm.2)).1

end BipartitionBuilders

/-! ### 2. Classification of Bipartite $\psi_G$ for Finite Cyclic Groups -/

section BipartiteClassification

private lemma exists_nonempty_isBipartiteWith_iff {V : Type*} (Γ : SimpleGraph V) :
    (∃ V₁ V₂ : Set V, V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧ Γ.IsBipartiteWith V₁ V₂) ↔
      (Γ.IsBipartite ∧ Nontrivial V) := by
  classical
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun ⟨val, hlt⟩ ↦ by
    rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨V₁, V₂, ⟨x, hx⟩, ⟨y, hy⟩, _, hbip⟩
    refine ⟨hbip.isBipartite, ⟨x, y, fun hxy ↦ ?_⟩⟩
    exact Set.disjoint_left.mp hbip.disjoint hx (hxy ▸ hy)
  · rintro ⟨⟨c⟩, ⟨x, y, hxy⟩⟩
    let A : Set V := {v | c v = 0}
    let B : Set V := {v | c v = 1}
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · refine ⟨A, B, hA, hB, ?_, ?_⟩
        · ext v
          simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact hfin2 (c v)
        · refine ⟨Set.disjoint_left.mpr fun v hv1 hv2 ↦ ?_, fun u v hadj ↦ ?_⟩
          · simp only [A, B, Set.mem_ofPred_eq] at hv1 hv2
            rw [hv1] at hv2; exact absurd hv2 (by decide)
          · have hne := c.valid hadj
            simp only [A, B, Set.mem_ofPred_eq]
            rcases hfin2 (c u) with hu | hu <;> rcases hfin2 (c v) with hv | hv
            · exact absurd (hu.trans hv.symm) hne
            · exact Or.inl ⟨hu, hv⟩
            · exact Or.inr ⟨hu, hv⟩
            · exact absurd (hu.trans hv.symm) hne
      · refine ⟨{x}, {x}ᶜ, ⟨x, rfl⟩, ⟨y, hxy.symm⟩, Set.union_compl_self {x},
          ⟨disjoint_compl_right, fun u v hadj ↦ ?_⟩⟩
        exfalso
        have hu0 : c u = 0 := (hfin2 (c u)).resolve_right fun hu1 ↦ hB ⟨u, hu1⟩
        have hv0 : c v = 0 := (hfin2 (c v)).resolve_right fun hv1 ↦ hB ⟨v, hv1⟩
        exact c.valid hadj (hu0.trans hv0.symm)
    · refine ⟨{x}, {x}ᶜ, ⟨x, rfl⟩, ⟨y, hxy.symm⟩, Set.union_compl_self {x},
        ⟨disjoint_compl_right, fun u v hadj ↦ ?_⟩⟩
      exfalso
      have hu1 : c u = 1 := (hfin2 (c u)).resolve_left fun hu0 ↦ hA ⟨u, hu0⟩
      have hv1 : c v = 1 := (hfin2 (c v)).resolve_left fun hv0 ↦ hA ⟨v, hv0⟩
      exact c.valid hadj (hu1.trans hv1.symm)

private lemma nontrivial_psiVertex_iff_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Nontrivial (PsiVertex G) ↔ 1 < Nat.card G ∧ ¬ (Nat.card G).Prime := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun ⟨hgt1, hnot_pr⟩ ↦ ?_⟩
  · have hne_card : Nat.card u.1 ≠ Nat.card v.1 := fun heq ↦
      huv (Subtype.ext (IsCyclic.subgroup_eq_iff_card_eq.mpr heq))
    have hu_ge2 := two_le_card_psiVertex u
    have hv_ge2 := two_le_card_psiVertex v
    have hu_dvd := Subgroup.card_subgroup_dvd_card u.1
    have hv_dvd := Subgroup.card_subgroup_dvd_card v.1
    have hcard_pos : 0 < Nat.card G := Nat.card_pos
    have hu_le : Nat.card u.1 ≤ Nat.card G := Nat.le_of_dvd hcard_pos hu_dvd
    refine ⟨by omega, fun hpr ↦ hne_card ?_⟩
    have hu_eq := ((Nat.dvd_prime hpr).mp hu_dvd).resolve_left (by omega)
    have hv_eq := ((Nat.dvd_prime hpr).mp hv_dvd).resolve_left (by omega)
    exact hu_eq.trans hv_eq.symm
  · let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = Nat.card G)
    let p := (Nat.card G).minFac
    have hp : p.Prime := Nat.minFac_prime hgt1.ne'
    have hp_dvd : p ∣ Nat.card G := Nat.minFac_dvd _
    have hp_lt : p < Nat.card G := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd)
      fun heq ↦ hnot_pr (heq ▸ hp)
    let d₁ : NontrivialDivisor (Nat.card G) := ⟨p, hp_dvd, hp.one_lt⟩
    let d₂ : NontrivialDivisor (Nat.card G) := ⟨Nat.card G, dvd_rfl, hgt1⟩
    refine ⟨iso.symm d₁, iso.symm d₂, fun h ↦ hp_lt.ne ?_⟩
    have hd : d₁ = d₂ := iso.symm.injective h
    exact congrArg Subtype.val hd

private lemma cyclic_order_trichotomy (n : ℕ) (hn : 1 < n) :
    (∃ p α, p.Prime ∧ 1 ≤ α ∧ n = p ^ α) ∨
      (∃ p q α β, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ α ∧ 1 ≤ β ∧ n = p ^ α * q ^ β) ∨
      3 ≤ n.primeFactors.card := by
  have hpos : 0 < n := by omega
  have hpf_pos : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  rcases (by omega : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨
      3 ≤ n.primeFactors.card) with h1 | h2 | h3
  · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hpf_pos
    have hpf : n.primeFactors = {p} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hp_mem, fun q hq ↦ Finset.card_le_one.mp (by omega) q hq p hp_mem⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hα : 1 ≤ n.factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    refine Or.inl ⟨p, n.factorization p, hp, hα, ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]
  · obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
    have hq_mem : q ∈ n.primeFactors := by rw [hpf]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hα : 1 ≤ n.factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have hβ : 1 ≤ n.factorization q :=
      hq.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
    refine Or.inr (Or.inl ⟨p, q, n.factorization p, n.factorization q, hp, hq, hpq, hα, hβ, ?_⟩)
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq]
  · exact Or.inr (Or.inr h3)

/-- Unconditional exact characterization of 2-colorability (`SimpleGraph.IsBipartite`) of $\psi_G$
for a finite cyclic group $G$. -/
theorem isBipartite_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (psiDivisibilityGraph G).IsBipartite ↔
      Nat.card G = 1 ∨
        (∃ p α, p.Prime ∧ 1 ≤ α ∧ α ≤ 12 ∧ Nat.card G = p ^ α) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          (Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q ∨ Nat.card G = p ^ 3 * q ∨
            (Nat.card G = p ^ 2 * q ^ 2 ∧
              ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
                Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2))))) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 2 ∧ ¬ HoldsP2 p q) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 3 ∧ ¬ HoldsP3 p q) := by
  refine ⟨fun hbip ↦ ?_, fun hcond ↦ ?_⟩
  · have hge1 : 1 ≤ Nat.card G := Nat.card_pos
    rcases eq_or_lt_of_le hge1 with h1 | hgt1
    · exact Or.inl h1.symm
    · rcases cyclic_order_trichotomy (Nat.card G) hgt1 with
        ⟨p, α, hp, hα1, hcard⟩ | ⟨p, q, α, β, hp, hq, hpq, hα1, hβ1, hcard⟩ | h3
      · by_cases hα12 : α ≤ 12
        · exact Or.inr (Or.inl ⟨p, α, hp, hα1, hα12, hcard⟩)
        · exact absurd hbip
            (not_isBipartite_and_egirth_eq_three_of_prime_pow_thirteen_le hp (by omega) hcard).1
      · by_cases h4 : 4 ≤ α ∨ 4 ≤ β
        · exact absurd hbip
            (not_isBipartite_and_egirth_eq_three_of_two_primes_four_le
              hp hq hpq hα1 hβ1 h4 hcard).1
        · push Not at h4
          have hα_cases : α = 1 ∨ α = 2 ∨ α = 3 := by omega
          have hβ_cases : β = 1 ∨ β = 2 ∨ β = 3 := by omega
          rcases hα_cases with rfl | rfl | rfl <;> rcases hβ_cases with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq, Or.inl (by simpa using hcard)⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨q, p, hq, hp, hpq.symm,
              Or.inr (Or.inl (by simpa [mul_comm] using hcard))⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨q, p, hq, hp, hpq.symm,
              Or.inr (Or.inr (Or.inl (by simpa [mul_comm] using hcard)))⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq,
              Or.inr (Or.inl (by simpa using hcard))⟩))
          · refine Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq,
              Or.inr (Or.inr (Or.inr ⟨hcard, fun hm ↦ ?_⟩))⟩))
            exact not_isBipartite_c_p2q2_of_mutual_dvd hp hq hpq hcard hm hbip
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q, p, hq, hp, hpq.symm,
              by simpa [mul_comm] using hcard, fun hP2 ↦ ?_⟩)))
            have hcard' : Nat.card G = q ^ 3 * p ^ 2 := by simpa [mul_comm] using hcard
            rw [holdsP2_iff] at hP2
            rcases hP2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hq hp hpq.symm
                (a := 1) (c := 2) (b := 1) (d := 2)
                (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard'
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hq hp hpq.symm
                (a := 1) (c := 3) (b := 1) (d := 2)
                (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard'
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hq hp hpq.symm
                (a := 2) (c := 3) (b := 1) (d := 2)
                (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard'
                h1 (by simpa using h2)).1 hbip
          · exact Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq,
              Or.inr (Or.inr (Or.inl (by simpa using hcard)))⟩))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq, hcard, fun hP2 ↦ ?_⟩)))
            rw [holdsP2_iff] at hP2
            rcases hP2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 2) (b := 1) (d := 2)
                (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 3) (b := 1) (d := 2)
                (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 2) (c := 3) (b := 1) (d := 2)
                (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard
                h1 (by simpa using h2)).1 hbip
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨p, q, hp, hq, hpq, hcard, fun hP3 ↦ ?_⟩)))
            rw [holdsP3_iff] at hP3
            rcases hP3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 2) (b := 1) (d := 2) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) hcard
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 3) (b := 1) (d := 3) (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 2) (b := 1) (d := 3) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 3) (b := 1) (d := 2) (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) (by decide) (by decide) hcard
                (by simpa using h1) (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 2) (c := 3) (b := 2) (d := 3) (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard h1 h2).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 2) (c := 3) (b := 1) (d := 3) (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard h1 (by simpa using h2)).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 3) (b := 2) (d := 3) (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard (by simpa using h1) h2).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 1) (c := 2) (b := 2) (d := 3) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) le_rfl (by decide) hcard (by simpa using h1) h2).1 hbip
            · exact (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
                (a := 2) (c := 3) (b := 1) (d := 2) (by decide) (by decide) le_rfl (by decide)
                (by decide) (by decide) (by decide) (by decide) hcard h1 (by simpa using h2)).1 hbip
      · exact absurd hbip
          (not_isBipartite_and_egirth_eq_three_of_three_le_primeFactors h3).1
  · rcases hcond with h1 | ⟨p, α, hp, _, hα12, hG⟩ |
      ⟨p, q, hp, hq, hpq, hsub⟩ |
      ⟨p, q, hp, hq, hpq, hG, hno⟩ |
      ⟨p, q, hp, hq, hpq, hG, hno⟩
    · refine ⟨⟨fun v ↦ ?_, ?_⟩⟩
      · exfalso
        have hnot_nt : ¬ Nontrivial G := fun hnt ↦
          absurd h1 (Finite.one_lt_card_iff_nontrivial.mpr hnt).ne'
        exact hnot_nt ((nonempty_psiVertex_iff G).mp ⟨v⟩)
      · intro u; exfalso
        have hnot_nt : ¬ Nontrivial G := fun hnt ↦
          absurd h1 (Finite.one_lt_card_iff_nontrivial.mpr hnt).ne'
        exact hnot_nt ((nonempty_psiVertex_iff G).mp ⟨u⟩)
    · exact isBipartite_psiDivisibilityGraph_prime_pow hp hα12 hG
    · rcases hsub with hG | hG | hG | ⟨hG, hno⟩
      · exact (figure3_isBipartiteWith_p_pow_q hp hq hpq (α := 1) (by decide)
          (by simpa using hG)).isBipartite
      · exact (figure3_isBipartiteWith_p_pow_q hp hq hpq (α := 2) (by decide) hG).isBipartite
      · exact (figure3_isBipartiteWith_p3q hp hq hpq hG).isBipartite
      · exact (figure3_isBipartiteWith_p2q2 hp hq hpq hG hno).isBipartite
    · exact (isBipartiteWith_p3q2_of_not_holdsP2 hp hq hpq hG hno).isBipartite
    · exact (figure4_isBipartiteWith_p3q3 hp hq hpq hG hno).isBipartite

/-- Unconditional exact characterization of finite cyclic groups $G$ whose $\psi$-divisibility
graph admits a bipartition into two nonempty partite sets (`V₁.Nonempty ∧ V₂.Nonempty`), matching
the paper's convention that excludes empty and single-vertex graphs ($|G| = 1$ and $|G| = p$). -/
theorem exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G]
    [IsCyclic G] :
    (∃ V₁ V₂ : Set (PsiVertex G), V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧
        (psiDivisibilityGraph G).IsBipartiteWith V₁ V₂) ↔
      (∃ p α, p.Prime ∧ 2 ≤ α ∧ α ≤ 12 ∧ Nat.card G = p ^ α) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          (Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q ∨ Nat.card G = p ^ 3 * q ∨
            (Nat.card G = p ^ 2 * q ^ 2 ∧
              ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
                Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2))))) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 2 ∧ ¬ HoldsP2 p q) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 3 ∧ ¬ HoldsP3 p q) := by
  rw [exists_nonempty_isBipartiteWith_iff, isBipartite_psiDivisibilityGraph_iff,
    nontrivial_psiVertex_iff_of_isCyclic]
  have hnot_pr_mul : ∀ {x y : ℕ}, 1 < x → 1 < y → 1 < x * y ∧ ¬ (x * y).Prime := by
    intro x y hx hy
    refine ⟨by nlinarith, fun hpr ↦ ?_⟩
    rcases (Nat.dvd_prime hpr).mp (dvd_mul_right x y) with rfl | heq
    · omega
    · nlinarith
  refine ⟨fun ⟨hbip, hgt1, hnot_pr⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hbip with h1 | ⟨p, α, hp, hα1, hα12, hG⟩ | h2 | h3 | h4
    · omega
    · rcases eq_or_ne α 1 with rfl | hα_ne1
      · exact absurd (by simpa using hG : Nat.card G = p) fun heq ↦ hnot_pr (heq ▸ hp)
      · exact Or.inl ⟨p, α, hp, by omega, hα12, hG⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rcases h with ⟨p, α, hp, hα2, hα12, hG⟩ |
      ⟨p, q, hp, hq, hpq, hsub⟩ |
      ⟨p, q, hp, hq, hpq, hG, hno⟩ |
      ⟨p, q, hp, hq, hpq, hG, hno⟩
    · refine ⟨Or.inr (Or.inl ⟨p, α, hp, by omega, hα12, hG⟩), ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, α = k + 2 := ⟨α - 2, by omega⟩
      have hprod : p ^ (k + 2) = p * p ^ (k + 1) := by ring
      rw [hG, hprod]
      exact hnot_pr_mul hp.one_lt (one_lt_pow₀ hp.one_lt (by omega))
    · refine ⟨Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq, hsub⟩)), ?_⟩
      rcases hsub with hG | hG | hG | ⟨hG, _⟩
      · rw [hG]; exact hnot_pr_mul hp.one_lt hq.one_lt
      · rw [hG]; exact hnot_pr_mul (one_lt_pow₀ hp.one_lt (by decide)) hq.one_lt
      · rw [hG]; exact hnot_pr_mul (one_lt_pow₀ hp.one_lt (by decide)) hq.one_lt
      · rw [hG]; exact hnot_pr_mul (one_lt_pow₀ hp.one_lt (by decide))
          (one_lt_pow₀ hq.one_lt (by decide))
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq, hG, hno⟩))), ?_⟩
      rw [hG]; exact hnot_pr_mul (one_lt_pow₀ hp.one_lt (by decide))
        (one_lt_pow₀ hq.one_lt (by decide))
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨p, q, hp, hq, hpq, hG, hno⟩))), ?_⟩
      rw [hG]; exact hnot_pr_mul (one_lt_pow₀ hp.one_lt (by decide))
        (one_lt_pow₀ hq.one_lt (by decide))

/-- Unconditional forward implication for nonempty bipartiteness: if $\psi_G$ admits a bipartition
into two nonempty partite sets, then $G$ satisfies one of the four prime-power or two-prime
factorization clauses. -/
theorem exists_nonempty_isBipartiteWith_psiDivisibilityGraph_imp {G : Type*} [Group G] [Finite G]
    [IsCyclic G]
    (hbip : ∃ V₁ V₂ : Set (PsiVertex G), V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧
      (psiDivisibilityGraph G).IsBipartiteWith V₁ V₂) :
    (∃ p α, p.Prime ∧ 2 ≤ α ∧ α ≤ 12 ∧ Nat.card G = p ^ α) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q ∨
          Nat.card G = p ^ 2 * q ^ 2 ∨ Nat.card G = p ^ 3 * q)) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 2 ∧ ¬ HoldsP2 p q) ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 3 ∧ ¬ HoldsP3 p q) := by
  rcases (exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff G).mp hbip with
    h1 | ⟨p, q, hp, hq, hpq, hsub⟩ | h3 | h4
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨p, q, hp, hq, hpq, ?_⟩)
    rcases hsub with hG | hG | hG | ⟨hG, _⟩
    · exact Or.inl hG
    · exact Or.inr (Or.inl hG)
    · exact Or.inr (Or.inr (Or.inr hG))
    · exact Or.inr (Or.inr (Or.inl hG))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

/-- Conditional exact equivalence between nonempty bipartiteness of $\psi_G$ and the four-branch
factorization condition under `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`. -/
theorem exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff_of_noMutualDvd
    (G : Type*) [Group G] [Finite G] [IsCyclic G]
    (hnoMutual : Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture) :
    (∃ V₁ V₂ : Set (PsiVertex G), V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧
        (psiDivisibilityGraph G).IsBipartiteWith V₁ V₂) ↔
      (∃ p α, p.Prime ∧ 2 ≤ α ∧ α ≤ 12 ∧ Nat.card G = p ^ α) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          (Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q ∨
            Nat.card G = p ^ 2 * q ^ 2 ∨ Nat.card G = p ^ 3 * q)) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 2 ∧ ¬ HoldsP2 p q) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 3 ∧ ¬ HoldsP3 p q) := by
  refine ⟨exists_nonempty_isBipartiteWith_psiDivisibilityGraph_imp, fun h ↦ ?_⟩
  rw [exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff]
  rcases h with h1 | ⟨p, q, hp, hq, hpq, hsub⟩ | h3 | h4
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨p, q, hp, hq, hpq, ?_⟩)
    rcases hsub with hG | hG | hG | hG
    · exact Or.inl hG
    · exact Or.inr (Or.inl hG)
    · exact Or.inr (Or.inr (Or.inr ⟨hG,
        Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_iff.mp hnoMutual hp hq⟩))
    · exact Or.inr (Or.inr (Or.inl hG))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

/-- The literal four-branch nonempty-bipartiteness equivalence holds across all finite cyclic
groups `Multiplicative (ZMod n)` ($n \ge 1$) if and only if
`Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture` holds. -/
theorem forall_zmod_literal_bipartite_iff_noMutualDvd :
    (∀ (n : ℕ) [NeZero n],
      let G := Multiplicative (ZMod n)
      (∃ V₁ V₂ : Set (PsiVertex G), V₁.Nonempty ∧ V₂.Nonempty ∧ V₁ ∪ V₂ = Set.univ ∧
          (psiDivisibilityGraph G).IsBipartiteWith V₁ V₂) ↔
        (∃ p α, p.Prime ∧ 2 ≤ α ∧ α ≤ 12 ∧ Nat.card G = p ^ α) ∨
          (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
            (Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q ∨
              Nat.card G = p ^ 2 * q ^ 2 ∨ Nat.card G = p ^ 3 * q)) ∨
          (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 2 ∧ ¬ HoldsP2 p q) ∨
          (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Nat.card G = p ^ 3 * q ^ 3 ∧ ¬ HoldsP3 p q)) ↔
      Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture := by
  refine ⟨fun hall ↦ Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_iff.mpr ?_,
    fun hno n _ ↦
      exists_nonempty_isBipartiteWith_psiDivisibilityGraph_iff_of_noMutualDvd
        (Multiplicative (ZMod n)) hno⟩
  intro p q hp hq ⟨hpq2, hqp2⟩
  rcases eq_or_ne p q with rfl | hpq
  · have hcop := hp.coprime_cyclicElementOrderSum_one_two
    have hd1 : Nat.cyclicElementOrderSum p ∣ 1 :=
      hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpq2
    have hgt1 := one_lt_cyclicElementOrderSum_prime_pow hp le_rfl
    rw [pow_one] at hgt1
    have hle1 := Nat.le_of_dvd zero_lt_one hd1
    omega
  · let n := p ^ 2 * q ^ 2
    have hn_pos : 0 < n := mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)
    let _ : NeZero n := ⟨hn_pos.ne'⟩
    have hcard : Nat.card (Multiplicative (ZMod n)) = p ^ 2 * q ^ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hlit : (∃ p' α, p'.Prime ∧ 2 ≤ α ∧ α ≤ 12 ∧
        Nat.card (Multiplicative (ZMod n)) = p' ^ α) ∨
        (∃ p' q', p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧
          (Nat.card (Multiplicative (ZMod n)) = p' * q' ∨
            Nat.card (Multiplicative (ZMod n)) = p' ^ 2 * q' ∨
            Nat.card (Multiplicative (ZMod n)) = p' ^ 2 * q' ^ 2 ∨
            Nat.card (Multiplicative (ZMod n)) = p' ^ 3 * q')) ∨
        (∃ p' q', p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧
          Nat.card (Multiplicative (ZMod n)) = p' ^ 3 * q' ^ 2 ∧ ¬ HoldsP2 p' q') ∨
        (∃ p' q', p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧
          Nat.card (Multiplicative (ZMod n)) = p' ^ 3 * q' ^ 3 ∧ ¬ HoldsP3 p' q') :=
      Or.inr (Or.inl ⟨p, q, hp, hq, hpq, Or.inr (Or.inr (Or.inl hcard))⟩)
    obtain ⟨_, _, _, _, _, hbw⟩ := (hall n).mpr hlit
    exact not_isBipartite_c_p2q2_of_mutual_dvd hp hq hpq hcard ⟨hpq2, hqp2⟩ hbw.isBipartite

end BipartiteClassification

/-! ### 3. Non-Isomorphic Finite Cyclic Groups with Isomorphic $\psi$-Divisibility Graphs -/

section NonIsomorphicWitness

private def divisorPrimePowMap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ)
    (u : NontrivialDivisor (p ^ n)) : NontrivialDivisor (q ^ n) :=
  ⟨q ^ u.1.factorization p,
    by
      obtain ⟨a, _, ha_le, _, hfu⟩ := nontrivialDivisor_prime_pow_eq hp u
      exact Nat.pow_dvd_pow q (hfu ▸ ha_le),
    by
      obtain ⟨a, ha1, _, _, hfu⟩ := nontrivialDivisor_prime_pow_eq hp u
      exact hfu ▸ one_lt_pow₀ hq.one_lt (by omega)⟩

/-- For any two primes $p, q$ and exponent $n \in \mathbb{N}$, the divisor $\psi$-divisibility
graphs of $p^n$ and $q^n$ are isomorphic via $p^a \mapsto q^a$, since prime-power
$\psi$-divisibility depends only on $(2a + 1) \mid (2b + 1)$. -/
noncomputable def divisorGraphPrimePowIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    cyclicDivisorPsiGraph (p ^ n) ≃g cyclicDivisorPsiGraph (q ^ n) where
  toFun := divisorPrimePowMap hp hq n
  invFun := divisorPrimePowMap hq hp n
  left_inv u := by
    obtain ⟨a, _, _, hua, hfu⟩ := nontrivialDivisor_prime_pow_eq hp u
    ext1
    dsimp [divisorPrimePowMap]
    rw [hfu, hq.factorization_pow, Finsupp.single_eq_same, hua]
  right_inv v := by
    obtain ⟨b, _, _, hvb, hfv⟩ := nontrivialDivisor_prime_pow_eq hq v
    ext1
    dsimp [divisorPrimePowMap]
    rw [hfv, hp.factorization_pow, Finsupp.single_eq_same, hvb]
  map_rel_iff' {u v} := by
    obtain ⟨a, _, _, hua, hfu⟩ := nontrivialDivisor_prime_pow_eq hp u
    obtain ⟨b, _, _, hvb, hfv⟩ := nontrivialDivisor_prime_pow_eq hp v
    change (cyclicDivisorPsiGraph (q ^ n)).Adj (divisorPrimePowMap hp hq n u)
        (divisorPrimePowMap hp hq n v) ↔
      (cyclicDivisorPsiGraph (p ^ n)).Adj u v
    rw [cyclicDivisorPsiGraph_adj, cyclicDivisorPsiGraph_adj]
    dsimp [divisorPrimePowMap]
    rw [hfu, hfv, hua, hvb,
      Nat.pow_dvd_pow_iff_le_right hq.one_lt, Nat.pow_lt_pow_iff_right hq.one_lt,
      hq.cyclicElementOrderSum_pow_dvd_iff,
      Nat.pow_dvd_pow_iff_le_right hq.one_lt, Nat.pow_lt_pow_iff_right hq.one_lt,
      hq.cyclicElementOrderSum_pow_dvd_iff,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt, Nat.pow_lt_pow_iff_right hp.one_lt,
      hp.cyclicElementOrderSum_pow_dvd_iff,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt, Nat.pow_lt_pow_iff_right hp.one_lt,
      hp.cyclicElementOrderSum_pow_dvd_iff]

/-- Graph isomorphism $\psi_{C_{2^{12}}} \simeq_g \psi_{C_{3^{12}}}$ witnessing that the
$\psi$-divisibility graph does not determine a finite cyclic group up to isomorphism. -/
noncomputable def psiDivisibilityGraphTwoPowTwelveIsoThreePowTwelve :
    psiDivisibilityGraph (Multiplicative (ZMod (2 ^ 12))) ≃g
      psiDivisibilityGraph (Multiplicative (ZMod (3 ^ 12))) := by
  have hc2 : Nat.card (Multiplicative (ZMod (2 ^ 12))) = 2 ^ 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hc3 : Nat.card (Multiplicative (ZMod (3 ^ 12))) = 3 ^ 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact (cyclicPsiDivisibilityGraphIso hc2).trans
    ((divisorGraphPrimePowIso Nat.prime_two Nat.prime_three 12).trans
      (cyclicPsiDivisibilityGraphIso hc3).symm)

/-- The cyclic groups $C_{2^{12}}$ and $C_{3^{12}}$ are non-isomorphic as groups. -/
theorem isEmpty_mulEquiv_two_pow_twelve_three_pow_twelve :
    IsEmpty (Multiplicative (ZMod (2 ^ 12)) ≃* Multiplicative (ZMod (3 ^ 12))) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hcard
  exact absurd hcard (by decide)

end NonIsomorphicWitness

end Papers.arxiv_2203_00071
