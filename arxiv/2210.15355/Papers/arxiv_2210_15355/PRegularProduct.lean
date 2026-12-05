module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15355.PrePCycle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Formula for the Proportion of $p$-Regular Permutations in $S_n$

This module derives the orbital cycle-decomposition recurrence for the proportion $s_{\neg p}(n)$
of $p$-regular permutations in $S_n$ (`pRegularProp`), deduces the exact finite product formula
$$s_{\neg p}(n) = \prod_{j=1}^{\lfloor n/p \rfloor} \left(1 - \frac{1}{j p}\right),$$
and proves strict positivity $s_{\neg p}(n) > 0$ for all primes $p$ and all $n \in \mathbb{N}$
using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_15355.pRegularProp_recurrence`: orbital recurrence
  $n \cdot s_{\neg p}(n) = \sum_{\substack{1 \le m \le n \\ p \nmid m}} s_{\neg p}(n - m)$
  obtained by decomposing $p$-regular permutations according to the cycle containing $0$.
- `Papers.arxiv_2210_15355.pRegularProp_eq_prod`: exact product formula
  $s_{\neg p}(n) = \prod_{j=1}^{\lfloor n/p \rfloor} (1 - (jp)^{-1})$.
- `Papers.arxiv_2210_15355.pRegularProp_pos`: strict positivity $s_{\neg p}(n) > 0$ for every
  prime $p$ and $n \in \mathbb{N}$.

## Source correspondence

All references are to `main.tex` (`arXiv:2210.15355v1`),
Section 1.2 (`\label{sec:algs}`, lines 108–115):
- `pRegularProp_recurrence`, `pRegularProp_eq_prod`, and `pRegularProp_pos` establish the exact
  product representation and positivity of $s_{\neg p}(n)$ underlying the cited explicit bounds
  (`[BLNPS, Theorem 2.3b]`, `[LNP09, Lemma 4.2]`, `[NPP10, Lemma 3.1(i)]`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_15355

open Equiv (Perm)

section PRegularProductFormula

private def zeroOrbCycle (n m : ℕ) [NeZero n] : Finset (Perm (Fin n)) :=
  if m = 1 then {1}
  else Finset.univ.filter fun c : Perm (Fin n) ↦ c.cycleType = {m} ∧ c 0 ≠ 0

private lemma mem_zeroOrbCycle_one {n : ℕ} [NeZero n] {c : Perm (Fin n)} :
    c ∈ zeroOrbCycle n 1 ↔ c = 1 := by
  simp [zeroOrbCycle]

private lemma mem_zeroOrbCycle_of_ne_one {n m : ℕ} [NeZero n] (hm : m ≠ 1) {c : Perm (Fin n)} :
    c ∈ zeroOrbCycle n m ↔ c.cycleType = {m} ∧ c 0 ≠ 0 := by
  simp [zeroOrbCycle, hm]

private lemma card_zeroOrbCycle {n m : ℕ} [NeZero n] (hm : 1 ≤ m) :
    (zeroOrbCycle n m).card = Nat.choose (n - 1) (m - 1) * (m - 1).factorial := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [zeroOrbCycle]
  · have hne1 : m ≠ 1 := by omega
    have hbi : zeroOrbCycle n m =
        ((Finset.univ.erase (0 : Fin n)).powersetCard (m - 1)).biUnion
          fun Δ' ↦ cyclesOn (insert 0 Δ') := by
      ext c
      simp only [mem_zeroOrbCycle_of_ne_one hne1, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true, mem_cyclesOn]
      constructor
      · rintro ⟨hct, hc0⟩
        have hcyc : c.IsCycle :=
          Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct, Multiset.card_singleton])
        have hsupp_card : c.support.card = m := by
          rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_singleton]
        have h0mem : (0 : Fin n) ∈ c.support := Equiv.Perm.mem_support.mpr hc0
        refine ⟨c.support.erase 0, ⟨fun x hx ↦ (Finset.mem_erase.mp hx).1, ?_⟩, hcyc, ?_⟩
        · rw [Finset.card_erase_of_mem h0mem, hsupp_card]
        · exact (Finset.insert_erase h0mem).symm
      · rintro ⟨Δ', ⟨hΔ'sub, hΔ'card⟩, hcyc, hsupp⟩
        have h0not : (0 : Fin n) ∉ Δ' := fun h0 ↦ hΔ'sub h0 rfl
        have hcard : (insert (0 : Fin n) Δ').card = m := by
          rw [Finset.card_insert_of_notMem h0not, hΔ'card, Nat.sub_add_cancel hm]
        refine ⟨?_, ?_⟩
        · rw [hcyc.cycleType, hsupp, hcard]
        · exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_insert_self 0 Δ')
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ Δ' ∈ (Finset.univ.erase (0 : Fin n)).powersetCard (m - 1),
          (cyclesOn (insert 0 Δ')).card = (m - 1).factorial := by
        intro Δ' hΔ'
        rw [Finset.mem_powersetCard] at hΔ'
        have h0not : (0 : Fin n) ∉ Δ' := fun h0 ↦ (Finset.mem_erase.mp (hΔ'.1 h0)).1 rfl
        have hcard : (insert (0 : Fin n) Δ').card = m := by
          rw [Finset.card_insert_of_notMem h0not, hΔ'.2, Nat.sub_add_cancel hm]
        exact card_cyclesOn hm2 (insert 0 Δ') hcard
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro Δ₁ hΔ₁ Δ₂ hΔ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [mem_cyclesOn] at hc₁ hc₂
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hΔ₁ hΔ₂
      have h0₁ : (0 : Fin n) ∉ Δ₁ := fun h0 ↦ (Finset.mem_erase.mp (hΔ₁.1 h0)).1 rfl
      have h0₂ : (0 : Fin n) ∉ Δ₂ := fun h0 ↦ (Finset.mem_erase.mp (hΔ₂.1 h0)).1 rfl
      have heq : insert (0 : Fin n) Δ₁ = insert 0 Δ₂ := hc₁.2.symm.trans hc₂.2
      have hΔeq : Δ₁ = Δ₂ := by
        have := congrArg (fun s : Finset (Fin n) ↦ s.erase 0) heq
        simpa [Finset.erase_insert h0₁, Finset.erase_insert h0₂] using this
      exact hne hΔeq

private noncomputable def complPRegularOrb (n p : ℕ) [NeZero n] (c : Perm (Fin n)) :
    Finset (Perm (Fin n)) :=
  (pRegularSet (Fin n) p).filter fun g' ↦ ∀ x ∈ insert 0 c.support, g' x = x

private lemma mem_complPRegularOrb {n p : ℕ} [NeZero n] {c g' : Perm (Fin n)} :
    g' ∈ complPRegularOrb n p c ↔
      g' ∈ pRegularSet (Fin n) p ∧ ∀ x ∈ insert 0 c.support, g' x = x := by
  simp [complPRegularOrb]

private lemma inv_complPRegularOrb {n : ℕ} [NeZero n] {c g' : Perm (Fin n)}
    (hfix : ∀ y ∈ insert 0 c.support, g' y = y) (x : Fin n) :
    g' x ∉ insert (0 : Fin n) c.support ↔ x ∉ insert (0 : Fin n) c.support := by
  refine ⟨fun hx hxs ↦ hx (by rwa [hfix x hxs]), fun hx hgx ↦ ?_⟩
  exact hx (g'.injective (hfix (g' x) hgx) ▸ hgx)

private lemma card_complPRegularOrb {n p m : ℕ} [NeZero n] {c : Perm (Fin n)}
    (hc : (insert (0 : Fin n) c.support).card = m) :
    (complPRegularOrb n p c).card = (pRegularSet (Fin (n - m)) p).card := by
  have hsubcard : Fintype.card {x : Fin n // x ∉ insert (0 : Fin n) c.support} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hc]
  rw [← card_pRegularSet_permCongr (Fintype.equivFinOfCardEq hsubcard) p]
  refine Finset.card_bij (fun g' hg' ↦
      Equiv.Perm.subtypePerm g' (p := fun x ↦ x ∉ insert (0 : Fin n) c.support)
        (inv_complPRegularOrb (mem_complPRegularOrb.mp hg').2)) ?_ ?_ ?_
  · intro g' hg'
    rw [mem_pRegularSet]
    have hreg := mem_pRegularSet.mp (mem_complPRegularOrb.mp hg').1
    have hdvd : orderOf (Equiv.Perm.subtypePerm g'
        (p := fun x ↦ x ∉ insert (0 : Fin n) c.support)
        (inv_complPRegularOrb (mem_complPRegularOrb.mp hg').2)) ∣ orderOf g' := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext ⟨x, hx⟩
      simp only [Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply]
      rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
    exact hreg.coprime_dvd_left hdvd
  · intro g₁ hg₁ g₂ hg₂ heq
    ext x
    by_cases hx : x ∈ insert (0 : Fin n) c.support
    · rw [(mem_complPRegularOrb.mp hg₁).2 x hx, (mem_complPRegularOrb.mp hg₂).2 x hx]
    · exact congrArg Fin.val (Subtype.ext_iff.mp (congrArg (fun u ↦ u ⟨x, hx⟩) heq))
  · intro u hu
    rw [mem_pRegularSet] at hu
    have hfix : ∀ y ∈ insert (0 : Fin n) c.support, (Equiv.Perm.ofSubtype u) y = y := fun y hy ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem u (not_not.mpr hy)
    refine ⟨Equiv.Perm.ofSubtype u, mem_complPRegularOrb.mpr ⟨mem_pRegularSet.mpr ?_, hfix⟩, ?_⟩
    · have hord : orderOf (Equiv.Perm.ofSubtype u) = orderOf u :=
        orderOf_injective (Equiv.Perm.ofSubtype :
          Perm {x : Fin n // x ∉ insert (0 : Fin n) c.support} →* Perm (Fin n))
          Equiv.Perm.ofSubtype_injective u
      rwa [hord]
    · ext ⟨x, hx⟩
      simp

private lemma card_insert_zero_support_of_mem_zeroOrbCycle {n m : ℕ} [NeZero n]
    {c : Perm (Fin n)} (hm : 1 ≤ m) (hc : c ∈ zeroOrbCycle n m) :
    (insert (0 : Fin n) c.support).card = m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [mem_zeroOrbCycle_one.mp hc]
    simp
  · obtain ⟨hct, hc0⟩ := (mem_zeroOrbCycle_of_ne_one (by omega)).mp hc
    have h0mem : (0 : Fin n) ∈ c.support := Equiv.Perm.mem_support.mpr hc0
    rw [Finset.insert_eq_of_mem h0mem, ← Equiv.Perm.sum_cycleType, hct, Multiset.sum_singleton]

private lemma orderOf_of_mem_zeroOrbCycle {n m : ℕ} [NeZero n]
    {c : Perm (Fin n)} (hm : 1 ≤ m) (hc : c ∈ zeroOrbCycle n m) :
    orderOf c = m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [mem_zeroOrbCycle_one.mp hc, orderOf_one]
  · obtain ⟨hct, _⟩ := (mem_zeroOrbCycle_of_ne_one (by omega)).mp hc
    rw [← Equiv.Perm.lcm_cycleType, hct, Multiset.lcm_singleton, normalize_eq]

/-- Orbital cycle-decomposition recurrence for $p$-regular permutations in $S_n$:
for every prime $p$ and $n \ge 1$,
$$n \cdot s_{\neg p}(n) = \sum_{\substack{1 \le m \le n \\ p \nmid m}} s_{\neg p}(n - m).$$ -/
theorem pRegularProp_recurrence {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) * pRegularProp p n =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ p ∣ m), pRegularProp p (n - m) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let M := (Finset.Icc 1 n).filter fun m ↦ ¬ p ∣ m
  let S := M.sigma fun m ↦ (zeroOrbCycle n m).sigma (complPRegularOrb n p)
  have hcard : (pRegularSet (Fin n) p).card = S.card := by
    refine (Finset.card_bij (fun x _ ↦ x.2.1 * x.2.2) ?_ ?_ ?_).symm
    · rintro ⟨m, c, g'⟩ hx
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
      dsimp only at hx
      rcases hx with ⟨⟨⟨hm1, _⟩, hndvd⟩, hc, hg'⟩
      rw [mem_complPRegularOrb] at hg'
      have hdisj : Equiv.Perm.Disjoint c g' := fun y ↦ by
        by_cases hy : y ∈ insert (0 : Fin n) c.support
        · exact Or.inr (hg'.2 y hy)
        · exact Or.inl (Equiv.Perm.notMem_support.mp fun hyc ↦ hy (Finset.mem_insert_of_mem hyc))
      have hc_ord : orderOf c = m := orderOf_of_mem_zeroOrbCycle hm1 hc
      have hord_mul : orderOf (c * g') = Nat.lcm m (orderOf g') := by
        rw [hdisj.orderOf, hc_ord]
      rw [mem_pRegularSet, hord_mul, Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      rcases (hp.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd_mul m (orderOf g')))) with hpm | hpg
      · exact hndvd hpm
      · exact (hp.coprime_iff_not_dvd.mp (mem_pRegularSet.mp hg'.1).symm) hpg
    · rintro ⟨m₁, c₁, g₁⟩ h₁ ⟨m₂, c₂, g₂⟩ h₂ heq
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
      dsimp only at h₁ h₂
      rcases h₁ with ⟨⟨⟨hm₁, _⟩, _⟩, hc₁, hg₁⟩
      rcases h₂ with ⟨⟨⟨hm₂, _⟩, _⟩, hc₂, hg₂⟩
      rw [mem_complPRegularOrb] at hg₁ hg₂
      have hdisj₁ : Equiv.Perm.Disjoint c₁ g₁ := fun y ↦ by
        by_cases hy : y ∈ insert (0 : Fin n) c₁.support
        · exact Or.inr (hg₁.2 y hy)
        · exact Or.inl (Equiv.Perm.notMem_support.mp fun hyc ↦ hy (Finset.mem_insert_of_mem hyc))
      have hdisj₂ : Equiv.Perm.Disjoint c₂ g₂ := fun y ↦ by
        by_cases hy : y ∈ insert (0 : Fin n) c₂.support
        · exact Or.inr (hg₂.2 y hy)
        · exact Or.inl (Equiv.Perm.notMem_support.mp fun hyc ↦ hy (Finset.mem_insert_of_mem hyc))
      have hrec₁ : (c₁ * g₁).cycleOf 0 = c₁ := by
        rw [hdisj₁.cycleOf_mul_distrib,
          (Equiv.Perm.cycleOf_eq_one_iff g₁).mpr (hg₁.2 0 (Finset.mem_insert_self 0 _)), mul_one]
        rcases eq_or_lt_of_le hm₁ with rfl | hm1_lt
        · rw [mem_zeroOrbCycle_one.mp hc₁]
          simp
        · obtain ⟨hct₁, hc0₁⟩ := (mem_zeroOrbCycle_of_ne_one (by omega)).mp hc₁
          have hcyc₁ : c₁.IsCycle :=
            Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct₁, Multiset.card_singleton])
          exact hcyc₁.cycleOf_eq hc0₁
      have hrec₂ : (c₂ * g₂).cycleOf 0 = c₂ := by
        rw [hdisj₂.cycleOf_mul_distrib,
          (Equiv.Perm.cycleOf_eq_one_iff g₂).mpr (hg₂.2 0 (Finset.mem_insert_self 0 _)), mul_one]
        rcases eq_or_lt_of_le hm₂ with rfl | hm2_lt
        · rw [mem_zeroOrbCycle_one.mp hc₂]
          simp
        · obtain ⟨hct₂, hc0₂⟩ := (mem_zeroOrbCycle_of_ne_one (by omega)).mp hc₂
          have hcyc₂ : c₂.IsCycle :=
            Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct₂, Multiset.card_singleton])
          exact hcyc₂.cycleOf_eq hc0₂
      have hce : c₁ = c₂ :=
        hrec₁.symm.trans ((congrArg (fun σ : Perm (Fin n) ↦ σ.cycleOf 0) heq).trans hrec₂)
      have hm_eq : m₁ = m₂ := by
        rw [← orderOf_of_mem_zeroOrbCycle hm₁ hc₁, ← orderOf_of_mem_zeroOrbCycle hm₂ hc₂, hce]
      subst hm_eq
      subst hce
      have hge : g₁ = g₂ := mul_left_cancel heq
      subst hge
      rfl
    · intro g hg
      rw [mem_pRegularSet] at hg
      by_cases hg0 : g 0 = 0
      · have h1_mem : 1 ∈ M := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, hp.not_dvd_one⟩
        refine ⟨⟨1, 1, g⟩, ?_, one_mul g⟩
        rw [Finset.mem_sigma, Finset.mem_sigma, mem_zeroOrbCycle_one, mem_complPRegularOrb]
        refine ⟨h1_mem, rfl, mem_pRegularSet.mpr hg, fun x hx ↦ ?_⟩
        simp only [Equiv.Perm.support_one, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        rw [hx, hg0]
      · let c := g.cycleOf 0
        let g' := c⁻¹ * g
        have hc_cyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf g hg0
        have hc0 : c 0 ≠ 0 := by
          change g.cycleOf 0 0 ≠ 0
          rw [Equiv.Perm.cycleOf_apply_self]
          exact hg0
        have hm_pos : 1 ≤ orderOf c := orderOf_pos c
        have hm2 : 2 ≤ orderOf c := hc_cyc.two_le_card_support.trans_eq hc_cyc.orderOf.symm
        have hm_le : orderOf c ≤ n := by
          rw [hc_cyc.orderOf]
          exact (c.support.card_le_univ).trans_eq (Fintype.card_fin n)
        have hdvd_ord : orderOf c ∣ orderOf g := Equiv.Perm.orderOf_cycleOf_dvd_orderOf g 0
        have hndvd_p : ¬ p ∣ orderOf c := fun hpc ↦
          (hp.coprime_iff_not_dvd.mp hg.symm) (hpc.trans hdvd_ord)
        have hfix : ∀ x ∈ insert (0 : Fin n) c.support, g' x = x := by
          intro x hx
          have hx_supp : x ∈ c.support := by
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Equiv.Perm.mem_support.mpr hc0
            · exact hxs
          have hsc : g.SameCycle 0 x := (Equiv.Perm.mem_support_cycleOf_iff' hg0).mp hx_supp
          have hcx : c x = g x := hsc.cycleOf_apply
          simp [g', Equiv.Perm.mul_apply, ← hcx]
        have hdisj : Equiv.Perm.Disjoint c g' := fun x ↦ by
          by_cases hx : x ∈ c.support
          · exact Or.inr (hfix x (Finset.mem_insert_of_mem hx))
          · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
        have hg'_reg : g' ∈ pRegularSet (Fin n) p := by
          rw [mem_pRegularSet]
          have hmul : c * g' = g := mul_inv_cancel_left c g
          have hord : orderOf g = Nat.lcm (orderOf c) (orderOf g') := by
            rw [← hmul, hdisj.orderOf]
          have hdvd_g : orderOf g' ∣ orderOf g := by
            rw [hord]
            exact Nat.dvd_lcm_right _ _
          exact hg.coprime_dvd_left hdvd_g
        refine ⟨⟨orderOf c, c, g'⟩, ?_, mul_inv_cancel_left c g⟩
        rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
        dsimp only
        rw [mem_zeroOrbCycle_of_ne_one (by omega), mem_complPRegularOrb]
        refine ⟨⟨⟨hm_pos, hm_le⟩, hndvd_p⟩, ⟨?_, hc0⟩, hg'_reg, hfix⟩
        rw [hc_cyc.cycleType, hc_cyc.orderOf]
  have hS_card : S.card =
      ∑ m ∈ M, Nat.choose (n - 1) (m - 1) * (m - 1).factorial *
        (pRegularSet (Fin (n - m)) p).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.card_sigma]
    have hinner : ∀ c ∈ zeroOrbCycle n m,
        (complPRegularOrb n p c).card = (pRegularSet (Fin (n - m)) p).card := fun c hc ↦
      card_complPRegularOrb (card_insert_zero_support_of_mem_zeroOrbCycle hm.1.1 hc)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_zeroOrbCycle hm.1.1]
  have hcast : ((pRegularSet (Fin n) p).card : ℚ) =
      ∑ m ∈ M, ((Nat.choose (n - 1) (m - 1) * (m - 1).factorial : ℕ) : ℚ) *
        ((pRegularSet (Fin (n - m)) p).card : ℚ) := by
    rw [hcard, hS_card]
    push_cast
    rfl
  have hterm : ∀ m ∈ M,
      ((Nat.choose (n - 1) (m - 1) * (m - 1).factorial : ℕ) : ℚ) *
        ((pRegularSet (Fin (n - m)) p).card : ℚ) / ((n - 1).factorial : ℚ) =
      pRegularProp p (n - m) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := hm.1.1
    have hmn : m ≤ n := hm.1.2
    have hchoose : Nat.choose (n - 1) (m - 1) * (m - 1).factorial * (n - m).factorial =
        (n - 1).factorial := by
      have hsub : (n - 1) - (m - 1) = n - m := by omega
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hmn 1)
    have hchoose_q : ((Nat.choose (n - 1) (m - 1) * (m - 1).factorial : ℕ) : ℚ) *
        ((n - m).factorial : ℚ) = ((n - 1).factorial : ℚ) := by
      exact_mod_cast hchoose
    have hfac1 : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pRegularProp_def]
    field_simp [hfac1, hfac2]
    rw [← hchoose_q]
    ring
  have hfac_n : (n : ℚ) * ((n - 1).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pRegularProp_def, ← hfac_n, hcast]
  calc (n : ℚ) *
      ((∑ m ∈ M, ((Nat.choose (n - 1) (m - 1) * (m - 1).factorial : ℕ) : ℚ) *
          ((pRegularSet (Fin (n - m)) p).card : ℚ)) /
        ((n : ℚ) * ((n - 1).factorial : ℚ)))
    _ = (∑ m ∈ M, ((Nat.choose (n - 1) (m - 1) * (m - 1).factorial : ℕ) : ℚ) *
          ((pRegularSet (Fin (n - m)) p).card : ℚ)) / ((n - 1).factorial : ℚ) := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ hn0]
    _ = ∑ m ∈ M, ((Nat.choose (n - 1) (m - 1) * (m - 1).factorial : ℕ) : ℚ) *
          ((pRegularSet (Fin (n - m)) p).card : ℚ) / ((n - 1).factorial : ℚ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ m ∈ M, pRegularProp p (n - m) := Finset.sum_congr rfl hterm

private lemma telescoping_pRegularProd (p : ℕ) (hp : p.Prime) (a : ℕ) :
    ((p : ℚ) - 1) * ∑ q ∈ Finset.range a,
        (∏ j ∈ Finset.Icc 1 q, (1 - ((j * p : ℚ))⁻¹)) =
      (a * p : ℚ) * ∏ j ∈ Finset.Icc 1 a, (1 - ((j * p : ℚ))⁻¹) := by
  let c : ℕ → ℚ := fun q ↦ ∏ j ∈ Finset.Icc 1 q, (1 - ((j * p : ℚ))⁻¹)
  change ((p : ℚ) - 1) * ∑ q ∈ Finset.range a, c q = (a * p : ℚ) * c a
  induction a with
  | zero => simp [c]
  | succ k ih =>
    have hk_prod : c (k + 1) = c k * (1 - (((k + 1 : ℕ) * p : ℚ))⁻¹) := by
      simp only [c]
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_eq : ((k + 1 : ℕ) * p : ℚ) * (1 - (((k + 1 : ℕ) * p : ℚ))⁻¹) =
        ((k * p : ℚ) + ((p : ℚ) - 1)) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hk10 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hp0, hk10]
      push_cast
      ring
    rw [Finset.sum_range_succ, mul_add, ih, hk_prod]
    rw [mul_left_comm ((k + 1 : ℕ) * p : ℚ) (c k), hk_eq]
    ring

/-- **Exact product formula for $s_{\neg p}(n)$**: for every prime $p$ and $n \in \mathbb{N}$,
$$s_{\neg p}(n) = \prod_{j=1}^{\lfloor n/p \rfloor} \left(1 - \frac{1}{j p}\right).$$ -/
theorem pRegularProp_eq_prod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    pRegularProp p n = ∏ j ∈ Finset.Icc 1 (n / p), (1 - ((j * p : ℚ))⁻¹) := by
  let c : ℕ → ℚ := fun q ↦ ∏ j ∈ Finset.Icc 1 q, (1 - ((j * p : ℚ))⁻¹)
  change pRegularProp p n = c (n / p)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp [c]
    · have hrec := pRegularProp_recurrence hp hn
      have hsub_ih : ∀ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ p ∣ m),
          pRegularProp p (n - m) = c ((n - m) / p) := fun m hm ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        exact ih (n - m) (by omega)
      rw [Finset.sum_congr rfl hsub_ih] at hrec
      let a := n / p
      let r := n % p
      have hdiv_mod : n = a * p + r := (Nat.div_add_mod' n p).symm
      have hr_lt : r < p := Nat.mod_lt n hp.pos
      have hbij : ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ p ∣ m), c ((n - m) / p) =
          ∑ j ∈ (Finset.range n).filter (fun j ↦ ¬ p ∣ (n - j)), c (j / p) := by
        refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rw [Finset.mem_filter, Finset.mem_range]
          have hsub : n - (n - m) = m := by omega
          rw [hsub]
          exact ⟨by omega, hm.2⟩
        · intro m₁ h₁ m₂ h₂ heq
          rw [Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
          omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj.2⟩,
            by omega⟩
        · intro _ _
          rfl
      rw [hbij] at hrec
      have hpart : (Finset.range n).filter (fun j ↦ ¬ p ∣ (n - j)) =
          ((Finset.range a).biUnion fun q ↦
            (Finset.Ico (q * p) (q * p + p)).filter fun j ↦ ¬ p ∣ (n - j)) ∪
          (Finset.Ico (a * p) n).filter fun j ↦ ¬ p ∣ (n - j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_Ico]
        constructor
        · rintro ⟨hjn, hjndvd⟩
          by_cases hja : j < a * p
          · left
            refine ⟨j / p, ?_, ⟨Nat.div_mul_le_self j p, ?_⟩, hjndvd⟩
            · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hja
            · exact Nat.lt_div_mul_add hp.pos (a := j)
          · right
            exact ⟨⟨by omega, hjn⟩, hjndvd⟩
        · rintro (⟨q, _, ⟨_, _⟩, hjndvd⟩ | ⟨⟨_, hjn⟩, hjndvd⟩)
          · exact ⟨by nlinarith [hp.pos], hjndvd⟩
          · exact ⟨hjn, hjndvd⟩
      have hdisj_union : Disjoint
          ((Finset.range a).biUnion fun q ↦
            (Finset.Ico (q * p) (q * p + p)).filter fun j ↦ ¬ p ∣ (n - j))
          ((Finset.Ico (a * p) n).filter fun j ↦ ¬ p ∣ (n - j)) := by
        rw [Finset.disjoint_left]
        intro j h₁ h₂
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
        obtain ⟨q, hqa, ⟨_, hq_lt⟩, _⟩ := h₁
        have : (q + 1) * p ≤ a * p := Nat.mul_le_mul_right p hqa
        linarith
      have hdisj_bi : ∀ q₁ ∈ Finset.range a, ∀ q₂ ∈ Finset.range a, q₁ ≠ q₂ →
          Disjoint ((Finset.Ico (q₁ * p) (q₁ * p + p)).filter fun j ↦ ¬ p ∣ (n - j))
            ((Finset.Ico (q₂ * p) (q₂ * p + p)).filter fun j ↦ ¬ p ∣ (n - j)) := by
        intro q₁ _ q₂ _ hne
        rw [Finset.disjoint_left]
        intro j h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (q₁ + 1) * p ≤ q₂ * p := Nat.mul_le_mul_right p hlt
          linarith
        · have : (q₂ + 1) * p ≤ q₁ * p := Nat.mul_le_mul_right p hgt
          linarith
      rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_bi] at hrec
      have hblock : ∀ q ∈ Finset.range a,
          ∑ j ∈ (Finset.Ico (q * p) (q * p + p)).filter (fun j ↦ ¬ p ∣ (n - j)), c (j / p) =
            ((p : ℚ) - 1) * c q := by
        intro q hq
        rw [Finset.mem_range] at hq
        have hflt : (Finset.Ico (q * p) (q * p + p)).filter (fun j ↦ ¬ p ∣ (n - j)) =
            (Finset.Ico (q * p) (q * p + p)).erase (q * p + r) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hj1, hj2⟩, hndvd⟩
            refine ⟨fun heq ↦ hndvd ?_, hj1, hj2⟩
            rw [heq, hdiv_mod]
            have hdiff : a * p + r - (q * p + r) = (a - q) * p := by
              rw [Nat.sub_mul]
              omega
            rw [hdiff]
            exact dvd_mul_left p (a - q)
          · rintro ⟨hne, hj1, hj2⟩
            refine ⟨⟨hj1, hj2⟩, fun hdvd ↦ hne ?_⟩
            have hrem_eq : (a * p + r - j) % p = 0 := by
              rw [← hdiv_mod]
              exact Nat.mod_eq_zero_of_dvd hdvd
            have hsub_lt : j - q * p < p := by omega
            have hqp_le : (q + 1) * p ≤ a * p := Nat.mul_le_mul_right p hq
            have hqp_lt : q * p + p ≤ a * p := by linarith [Nat.succ_mul q p]
            have : j - q * p = r := by
              have h1 : (a * p + r - j) + (j - q * p) = (a - q) * p + r := by
                rw [Nat.sub_mul]
                have : q * p ≤ a * p := Nat.mul_le_mul_right p hq.le
                omega
              have hmod1 : ((a * p + r - j) + (j - q * p)) % p = ((a - q) * p + r) % p :=
                congrArg (· % p) h1
              rw [Nat.add_mod, hrem_eq, zero_add, Nat.mod_mod, mul_comm (a - q) p,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hsub_lt] at hmod1
              exact hmod1
            omega
        have hconst : ∀ j ∈ (Finset.Ico (q * p) (q * p + p)).erase (q * p + r),
            c (j / p) = c q := by
          intro j hj
          rw [Finset.mem_erase, Finset.mem_Ico] at hj
          have hj_div : j / p = q := by
            have h1 : q * p ≤ j := hj.2.1
            have h2 : j < (q + 1) * p := by linarith [hj.2.2]
            exact Nat.div_eq_of_lt_le h1 h2
          rw [hj_div]
        rw [hflt, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hmem_ico : q * p + r ∈ Finset.Ico (q * p) (q * p + p) :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        rw [Finset.card_erase_of_mem hmem_ico, Nat.card_Ico, Nat.add_sub_cancel_left]
        have hp1 : 1 ≤ p := hp.pos
        push_cast [Nat.cast_sub hp1]
        ring
      have htail : ∑ j ∈ (Finset.Ico (a * p) n).filter (fun j ↦ ¬ p ∣ (n - j)), c (j / p) =
          (r : ℚ) * c a := by
        have hflt : (Finset.Ico (a * p) n).filter (fun j ↦ ¬ p ∣ (n - j)) =
            Finset.Ico (a * p) n := by
          rw [Finset.filter_eq_self]
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hpos : 0 < n - j := by omega
          have hlt_p : n - j < p := by omega
          exact Nat.not_dvd_of_pos_of_lt hpos hlt_p
        have hconst : ∀ j ∈ Finset.Ico (a * p) n, c (j / p) = c a := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hj_div : j / p = a :=
            Nat.div_eq_of_lt_le hj.1 (by linarith [hj.2, hdiv_mod, hr_lt])
          rw [hj_div]
        rw [hflt, Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hdiff : n - a * p = r := by omega
        rw [hdiff]
      rw [Finset.sum_congr rfl hblock, ← Finset.mul_sum, htail,
        telescoping_pRegularProd p hp a] at hrec
      have hsum_eq : (a * p : ℚ) * c a + (r : ℚ) * c a = (n : ℚ) * c a := by
        have hqn : (n : ℚ) = (a * p : ℚ) + (r : ℚ) := by exact_mod_cast hdiv_mod
        rw [hqn]
        ring
      rw [hsum_eq] at hrec
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') hrec

/-- Strict positivity $s_{\neg p}(n) > 0$ for every prime $p$ and $n \in \mathbb{N}$. -/
theorem pRegularProp_pos {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 < pRegularProp p n := by
  rw [pRegularProp_eq_prod hp n]
  refine Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hjp : (1 : ℚ) < (j : ℚ) * (p : ℚ) := by
    have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast hj.1
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  rw [sub_pos]
  exact inv_lt_one_of_one_lt₀ hjp

end PRegularProductFormula

end Papers.arxiv_2210_15355
