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

public import Papers.arxiv_2210_15355.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence Relation and Sharp Upper Bound for Prime-Order Proportions in $S_n$

This module formalizes the partition of $\mathcal{P}(n, p)$ into permutations fixing and moving
the first point (`fixedZeroPrimeOrderSet` and `movedZeroPrimeOrderSet`), proves the exact
recurrence relation (Lemma 2)
$$n \cdot \rho_p(n) = \rho_p(n - 1) + \rho_p(n - p) + \frac{1}{(n - p)!}$$
for prime $p$ and $n \ge p + 1$, and establishes the main sharp upper bound and equality
characterization (Theorem 1), concrete regime witnesses, and the refutation of the abstract's
`$p \le n < 2n$` typographical slip.

## Main declarations

- `Papers.arxiv_2210_15355.fixedZeroPrimeOrderSet`,
  `Papers.arxiv_2210_15355.movedZeroPrimeOrderSet`: the partition $\mathcal{P}_1(n, p) \sqcup
  \mathcal{P}_2(n, p)$ of elements of prime order $p$ according to whether $0$ is fixed.
- `Papers.arxiv_2210_15355.card_fixedZeroPrimeOrderSet`,
  `Papers.arxiv_2210_15355.card_movedZeroPrimeOrderSet`: exact cardinalities of $\mathcal{P}_1$
  and $\mathcal{P}_2$.
- `Papers.arxiv_2210_15355.primeOrderProp_recurrence`: Lemma 2,
  $n \cdot \rho_p(n) = \rho_p(n - 1) + \rho_p(n - p) + \frac{1}{(n - p)!}$.
- `Papers.arxiv_2210_15355.primeOrderProp_le`,
  `Papers.arxiv_2210_15355.primeOrderProp_eq_iff`,
  `Papers.arxiv_2210_15355.primeOrderProp_eq_of_le_of_lt_two_mul`,
  `Papers.arxiv_2210_15355.primeOrderProp_lt_of_two_mul_le`,
  `Papers.arxiv_2210_15355.primeOrderProp_le_and_eq_iff`,
  `Papers.arxiv_2210_15355.primeOrderProp_le_mod`,
  `Papers.arxiv_2210_15355.card_primeOrderSet_div_le_and_eq_iff`:
  Theorem 1, $\rho_p(n) \le \frac{1}{p \cdot k!}$ with equality if and only
  if $p \le n < 2p$, including the arbitrary finite-set version.
- `Papers.arxiv_2210_15355.primeOrderProp_three_four`,
  `Papers.arxiv_2210_15355.primeOrderProp_two_four`,
  `Papers.arxiv_2210_15355.primeOrderProp_three_cases_witness`: explicit regime values and
  joint non-vacuity witnesses for all three regimes of Theorem 1.
- `Papers.arxiv_2210_15355.not_abstract_upper_bound_eq_iff`: formal refutation of the abstract's
  `$p \le n < 2n$` equality condition (`main.tex`, line 60) via `(p, n) = (2, 4)`.

## Source correspondence

All references are to `main.tex` (`arXiv:2210.15355v1`):
- Lemma 2 (`\label{lem2}`, Section 2, lines 145–168): `fixedZeroPrimeOrderSet`,
  `movedZeroPrimeOrderSet`, `card_fixedZeroPrimeOrderSet`, `card_movedZeroPrimeOrderSet`,
  `primeOrderProp_recurrence`.
- Theorem 1 (`\label{thm:main}`, Section 1 lines 72–77 and Section 2 lines 173–201):
  `primeOrderProp_le`, `primeOrderProp_eq_iff`, `primeOrderProp_eq_of_le_of_lt_two_mul`,
  `primeOrderProp_lt_of_two_mul_le`, `primeOrderProp_le_and_eq_iff`, `primeOrderProp_le_mod`,
  `card_primeOrderSet_div_le_and_eq_iff`.

## Formalization notes

See `Papers/arxiv_2210_15355/README.md` (`## Formalization Notes`) and
`not_abstract_upper_bound_eq_iff` / `not_abstract_modEq_upper_bound_eq_iff` for the typographical
slip `$p \le n < 2n$` in the abstract (line 60); Theorem 1 (`\label{thm:main}`, line 75) states
`$p \le n < 2p$` verbatim.
-/

public section

namespace Papers.arxiv_2210_15355

open Equiv (Perm)

section PartitionAndRecurrence

/-- $\mathcal{P}_1(n, p)$: permutations in $\mathcal{P}(n, p)$ fixing `0`. -/
noncomputable def fixedZeroPrimeOrderSet (n p : ℕ) [NeZero n] : Finset (Perm (Fin n)) :=
  (primeOrderSet (Fin n) p).filter fun g ↦ g 0 = 0

/-- Definitional expansion of `fixedZeroPrimeOrderSet`. -/
lemma fixedZeroPrimeOrderSet_def (n p : ℕ) [NeZero n] :
    fixedZeroPrimeOrderSet n p = (primeOrderSet (Fin n) p).filter fun g ↦ g 0 = 0 := by rfl

/-- Membership in `fixedZeroPrimeOrderSet n p` characterizes `orderOf g = p ∧ g 0 = 0`. -/
@[simp, grind =]
lemma mem_fixedZeroPrimeOrderSet {n p : ℕ} [NeZero n] {g : Perm (Fin n)} :
    g ∈ fixedZeroPrimeOrderSet n p ↔ orderOf g = p ∧ g 0 = 0 := by
  simp [fixedZeroPrimeOrderSet_def]

/-- $\mathcal{P}_2(n, p)$: permutations in $\mathcal{P}(n, p)$ moving `0`. -/
noncomputable def movedZeroPrimeOrderSet (n p : ℕ) [NeZero n] : Finset (Perm (Fin n)) :=
  (primeOrderSet (Fin n) p).filter fun g ↦ g 0 ≠ 0

/-- Definitional expansion of `movedZeroPrimeOrderSet`. -/
lemma movedZeroPrimeOrderSet_def (n p : ℕ) [NeZero n] :
    movedZeroPrimeOrderSet n p = (primeOrderSet (Fin n) p).filter fun g ↦ g 0 ≠ 0 := by rfl

/-- Membership in `movedZeroPrimeOrderSet n p` characterizes `orderOf g = p ∧ g 0 ≠ 0`. -/
@[simp, grind =]
lemma mem_movedZeroPrimeOrderSet {n p : ℕ} [NeZero n] {g : Perm (Fin n)} :
    g ∈ movedZeroPrimeOrderSet n p ↔ orderOf g = p ∧ g 0 ≠ 0 := by
  simp [movedZeroPrimeOrderSet_def]

/-- $|\mathcal{P}(n, p)| = |\mathcal{P}_1(n, p)| + |\mathcal{P}_2(n, p)|$. -/
theorem card_primeOrderSet_eq_fixedZero_add_movedZero (n p : ℕ) [NeZero n] :
    (primeOrderSet (Fin n) p).card =
      (fixedZeroPrimeOrderSet n p).card + (movedZeroPrimeOrderSet n p).card := by
  rw [fixedZeroPrimeOrderSet_def, movedZeroPrimeOrderSet_def]
  exact (Finset.card_filter_add_card_filter_not (s := primeOrderSet (Fin n) p)
    (p := fun g ↦ g 0 = 0)).symm

private def succExtendHom (m : ℕ) : Perm (Fin m) →* Perm (Fin (m + 1)) where
  toFun e := (Equiv.Perm.decomposeFin).symm (0, e)
  map_one' := by
    ext x
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp
  map_mul' e₁ e₂ := by
    ext x
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp

private lemma succExtendHom_injective (m : ℕ) : Function.Injective (succExtendHom m) := by
  intro e₁ e₂ h
  have h' : (Equiv.Perm.decomposeFin).symm (0, e₁) = (Equiv.Perm.decomposeFin).symm (0, e₂) := h
  exact (Prod.mk.inj ((Equiv.Perm.decomposeFin).symm.injective h')).2

/-- Cardinality of $\mathcal{P}_1(n, p)$: $|\mathcal{P}_1(n, p)| = |\mathcal{P}(n - 1, p)|$
for $n \ge 1$. -/
theorem card_fixedZeroPrimeOrderSet (n p : ℕ) [NeZero n] :
    (fixedZeroPrimeOrderSet n p).card = (primeOrderSet (Fin (n - 1)) p).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (NeZero.one_le (n := n))
  rw [Nat.add_sub_cancel]
  refine (Finset.card_bij (fun e _ ↦ succExtendHom m e) ?_
    (fun _ _ _ _ h ↦ succExtendHom_injective m h) ?_).symm
  · intro e he
    rw [mem_primeOrderSet] at he
    rw [mem_fixedZeroPrimeOrderSet]
    refine ⟨?_, ?_⟩
    · rw [orderOf_injective (succExtendHom m) (succExtendHom_injective m) e, he]
    · simp [succExtendHom]
  · intro g hg
    rw [mem_fixedZeroPrimeOrderSet] at hg
    rcases hde : Equiv.Perm.decomposeFin g with ⟨q, e⟩
    have hge : (Equiv.Perm.decomposeFin).symm (q, e) = g := by
      rw [← hde]
      exact (Equiv.Perm.decomposeFin).symm_apply_apply g
    have hq : q = 0 := by
      calc q = ((Equiv.Perm.decomposeFin).symm (q, e)) 0 :=
          (Equiv.Perm.decomposeFin_symm_apply_zero q e).symm
        _ = g 0 := by rw [hge]
        _ = 0 := hg.2
    subst hq
    refine ⟨e, mem_primeOrderSet.mpr ?_, ?_⟩
    · rw [← orderOf_injective (succExtendHom m) (succExtendHom_injective m) e]
      change orderOf ((Equiv.Perm.decomposeFin).symm (0, e)) = p
      rw [hge]
      exact hg.1
    · exact hge

/-- The finset of $p$-cycles in `Perm (Fin n)` moving `0`. -/
def zeroPCycles (n p : ℕ) [NeZero n] : Finset (Perm (Fin n)) :=
  (pCycleSet (Fin n) p).filter fun c ↦ c 0 ≠ 0

/-- Definitional expansion of `zeroPCycles`. -/
lemma zeroPCycles_def (n p : ℕ) [NeZero n] :
    zeroPCycles n p = (pCycleSet (Fin n) p).filter fun c ↦ c 0 ≠ 0 := by rfl

/-- Membership in `zeroPCycles n p` characterizes `c.cycleType = {p} ∧ c 0 ≠ 0`. -/
@[simp, grind =]
lemma mem_zeroPCycles {n p : ℕ} [NeZero n] {c : Perm (Fin n)} :
    c ∈ zeroPCycles n p ↔ c.cycleType = {p} ∧ c 0 ≠ 0 := by
  simp [zeroPCycles_def]

/-- The number of $p$-cycles in $S_n$ moving `0` equals $\binom{n - 1}{p - 1} (p - 1)!$
for every prime $p$ and positive $n$ (vanishing when $n < p$). -/
theorem card_zeroPCycles {n p : ℕ} [NeZero n] (hp : p.Prime) :
    (zeroPCycles n p).card = Nat.choose (n - 1) (p - 1) * (p - 1).factorial := by
  have hbi : zeroPCycles n p =
      ((Finset.univ.erase (0 : Fin n)).powersetCard (p - 1)).biUnion
        fun Δ' ↦ cyclesOn (insert 0 Δ') := by
    ext c
    simp only [mem_zeroPCycles, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_erase, Finset.mem_univ, and_true, mem_cyclesOn]
    constructor
    · rintro ⟨hct, hc0⟩
      have hcyc : c.IsCycle :=
        Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct, Multiset.card_singleton])
      have hsupp_card : c.support.card = p := by
        rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_singleton]
      have h0mem : (0 : Fin n) ∈ c.support := Equiv.Perm.mem_support.mpr hc0
      refine ⟨c.support.erase 0, ⟨fun x hx ↦ (Finset.mem_erase.mp hx).1, ?_⟩, hcyc, ?_⟩
      · rw [Finset.card_erase_of_mem h0mem, hsupp_card]
      · exact (Finset.insert_erase h0mem).symm
    · rintro ⟨Δ', ⟨hΔ'sub, hΔ'card⟩, hcyc, hsupp⟩
      have h0not : (0 : Fin n) ∉ Δ' := fun h0 ↦ hΔ'sub h0 rfl
      have hcard : (insert (0 : Fin n) Δ').card = p := by
        rw [Finset.card_insert_of_notMem h0not, hΔ'card, Nat.sub_add_cancel hp.one_lt.le]
      refine ⟨?_, ?_⟩
      · rw [hcyc.cycleType, hsupp, hcard]
      · exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_insert_self 0 Δ')
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ Δ' ∈ (Finset.univ.erase (0 : Fin n)).powersetCard (p - 1),
        (cyclesOn (insert 0 Δ')).card = (p - 1).factorial := by
      intro Δ' hΔ'
      rw [Finset.mem_powersetCard] at hΔ'
      have h0not : (0 : Fin n) ∉ Δ' := fun h0 ↦ (Finset.mem_erase.mp (hΔ'.1 h0)).1 rfl
      have hcard : (insert (0 : Fin n) Δ').card = p := by
        rw [Finset.card_insert_of_notMem h0not, hΔ'.2, Nat.sub_add_cancel hp.one_lt.le]
      exact card_pCyclesOn hp (insert 0 Δ') hcard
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

private def complDivPrime (n p : ℕ) (c : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  (divPrimeOrderSet (Fin n) p).filter fun g' ↦ ∀ x ∈ c.support, g' x = x

private lemma mem_complDivPrime {n p : ℕ} {c g' : Perm (Fin n)} :
    g' ∈ complDivPrime n p c ↔ g' ^ p = 1 ∧ ∀ x ∈ c.support, g' x = x := by
  simp [complDivPrime]

private lemma inv_compl_of_fix {n : ℕ} {c g' : Perm (Fin n)}
    (hfix : ∀ y ∈ c.support, g' y = y) (x : Fin n) :
    g' x ∉ c.support ↔ x ∉ c.support := by
  refine ⟨fun hx hxs ↦ hx (by rwa [hfix x hxs]), fun hx hgx ↦ ?_⟩
  exact hx (g'.injective (hfix (g' x) hgx) ▸ hgx)

private lemma card_complDivPrime {n p : ℕ} {c : Perm (Fin n)} (hc : c.support.card = p) :
    (complDivPrime n p c).card = (divPrimeOrderSet (Fin (n - p)) p).card := by
  have hsubcard : Fintype.card {x : Fin n // x ∉ c.support} = n - p := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hc]
  rw [← card_divPrimeOrderSet_permCongr (Fintype.equivFinOfCardEq hsubcard) p]
  refine Finset.card_bij (fun g' hg' ↦
      Equiv.Perm.subtypePerm g' (inv_compl_of_fix (mem_complDivPrime.mp hg').2)) ?_ ?_ ?_
  · intro g' hg'
    rw [mem_divPrimeOrderSet]
    ext ⟨x, hx⟩
    simp only [Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply,
      (mem_complDivPrime.mp hg').1, Equiv.Perm.one_apply]
  · intro g₁ hg₁ g₂ hg₂ heq
    ext x
    by_cases hx : x ∈ c.support
    · rw [(mem_complDivPrime.mp hg₁).2 x hx, (mem_complDivPrime.mp hg₂).2 x hx]
    · exact congrArg Fin.val (Subtype.ext_iff.mp (congrArg (fun u ↦ u ⟨x, hx⟩) heq))
  · intro u hu
    rw [mem_divPrimeOrderSet] at hu
    have hfix : ∀ y ∈ c.support, (Equiv.Perm.ofSubtype u) y = y := by
      intro y hy
      exact Equiv.Perm.ofSubtype_apply_of_not_mem u (not_not.mpr hy)
    refine ⟨Equiv.Perm.ofSubtype u, mem_complDivPrime.mpr ⟨?_, hfix⟩, ?_⟩
    · rw [← map_pow, hu, map_one]
    · ext ⟨x, hx⟩
      simp

/-- Cardinality of $\mathcal{P}_2(n, p)$ (`main.tex`, lines
156–161): for every prime $p$ and positive $n$ (vanishing when $n < p$),
$$|\mathcal{P}_2(n, p)| = \binom{n - 1}{p - 1} (p - 1)! \bigl(|\mathcal{P}(n - p, p)| + 1\bigr).$$
-/
theorem card_movedZeroPrimeOrderSet {n p : ℕ} [NeZero n] (hp : p.Prime) :
    (movedZeroPrimeOrderSet n p).card =
      Nat.choose (n - 1) (p - 1) * (p - 1).factorial *
        ((primeOrderSet (Fin (n - p)) p).card + 1) := by
  let S := (zeroPCycles n p).sigma (complDivPrime n p)
  have hS_card : S.card = Nat.choose (n - 1) (p - 1) * (p - 1).factorial *
      ((primeOrderSet (Fin (n - p)) p).card + 1) := by
    rw [Finset.card_sigma]
    have hterm : ∀ c ∈ zeroPCycles n p,
        (complDivPrime n p c).card = (primeOrderSet (Fin (n - p)) p).card + 1 := by
      intro c hc
      rw [mem_zeroPCycles] at hc
      have hsupp : c.support.card = p := by
        rw [← Equiv.Perm.sum_cycleType, hc.1, Multiset.sum_singleton]
      rw [card_complDivPrime hsupp, card_divPrimeOrderSet_eq_add_one hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_zeroPCycles hp]
  rw [← hS_card]
  refine (Finset.card_bij (fun x _ ↦ x.1 * x.2) ?_ ?_ ?_).symm
  · rintro ⟨c, g'⟩ hmem
    rw [Finset.mem_sigma, mem_zeroPCycles, mem_complDivPrime] at hmem
    rcases hmem with ⟨⟨hct, hc0⟩, ⟨hg'pow, hfix⟩⟩
    have hdisj : Equiv.Perm.Disjoint c g' := by
      intro x
      by_cases hx : x ∈ c.support
      · exact Or.inr (hfix x hx)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hc_ord : orderOf c = p := by
      rw [← Equiv.Perm.lcm_cycleType, hct, Multiset.lcm_singleton, normalize_eq]
    have hg'_dvd : orderOf g' ∣ p := orderOf_dvd_of_pow_eq_one hg'pow
    have h0_mem_supp : (0 : Fin n) ∈ c.support := Equiv.Perm.mem_support.mpr hc0
    have h0_move : (c * g') 0 ≠ 0 := by
      rw [Equiv.Perm.mul_apply, hfix 0 h0_mem_supp]
      exact hc0
    rw [mem_movedZeroPrimeOrderSet]
    refine ⟨?_, h0_move⟩
    rw [hdisj.orderOf, hc_ord, Nat.lcm_eq_left hg'_dvd]
  · rintro ⟨c₁, g₁⟩ h₁ ⟨c₂, g₂⟩ h₂ heq
    rw [Finset.mem_sigma, mem_zeroPCycles, mem_complDivPrime] at h₁ h₂
    have hdisj₁ : Equiv.Perm.Disjoint c₁ g₁ := fun x ↦ by
      by_cases hx : x ∈ c₁.support
      · exact Or.inr (h₁.2.2 x hx)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hdisj₂ : Equiv.Perm.Disjoint c₂ g₂ := fun x ↦ by
      by_cases hx : x ∈ c₂.support
      · exact Or.inr (h₂.2.2 x hx)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hcyc₁ : c₁.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp (by rw [h₁.1.1, Multiset.card_singleton])
    have hcyc₂ : c₂.IsCycle :=
      Equiv.Perm.card_cycleType_eq_one.mp (by rw [h₂.1.1, Multiset.card_singleton])
    have hrec₁ : (c₁ * g₁).cycleOf 0 = c₁ := by
      rw [hdisj₁.cycleOf_mul_distrib, hcyc₁.cycleOf_eq h₁.1.2,
        (Equiv.Perm.cycleOf_eq_one_iff g₁).mpr
          (h₁.2.2 0 (Equiv.Perm.mem_support.mpr h₁.1.2)), mul_one]
    have hrec₂ : (c₂ * g₂).cycleOf 0 = c₂ := by
      rw [hdisj₂.cycleOf_mul_distrib, hcyc₂.cycleOf_eq h₂.1.2,
        (Equiv.Perm.cycleOf_eq_one_iff g₂).mpr
          (h₂.2.2 0 (Equiv.Perm.mem_support.mpr h₂.1.2)), mul_one]
    have hc_eq : c₁ = c₂ := hrec₁.symm.trans (congrArg (fun σ : Perm (Fin n) ↦ σ.cycleOf 0) heq
      |>.trans hrec₂)
    subst hc_eq
    exact Sigma.ext rfl (heq_of_eq (mul_left_cancel heq))
  · intro g hg
    rw [mem_movedZeroPrimeOrderSet] at hg
    let c := g.cycleOf 0
    let g' := c⁻¹ * g
    have hc_cyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf g hg.2
    have hc_0 : c 0 ≠ 0 := by
      change g.cycleOf 0 0 ≠ 0
      rw [Equiv.Perm.cycleOf_apply_self]
      exact hg.2
    have hc_dvd : orderOf c ∣ p := hg.1 ▸ Equiv.Perm.orderOf_cycleOf_dvd_orderOf g 0
    have hc_ord : orderOf c = p :=
      (hp.eq_one_or_self_of_dvd (orderOf c) hc_dvd).resolve_left
        (fun h1 ↦ hc_cyc.ne_one (orderOf_eq_one_iff.mp h1))
    have hc_ct : c.cycleType = {p} := by
      rw [hc_cyc.cycleType, ← hc_cyc.orderOf, hc_ord]
    have hfix : ∀ x ∈ c.support, g' x = x := by
      intro x hx
      have hsc : g.SameCycle 0 x :=
        (Equiv.Perm.mem_support_cycleOf_iff' hg.2).mp hx
      have hcx : c x = g x := hsc.cycleOf_apply
      simp [g', Equiv.Perm.mul_apply, ← hcx]
    have hdisj : Equiv.Perm.Disjoint c g' := fun x ↦ by
      by_cases hx : x ∈ c.support
      · exact Or.inr (hfix x hx)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hpow : g' ^ p = 1 := by
      have hmul : c * g' = g := mul_inv_cancel_left c g
      have hcomm : Commute c g' := hdisj.commute
      have hgp : (c * g') ^ p = 1 := by
        rw [hmul, ← hg.1, pow_orderOf_eq_one]
      have hcp : c ^ p = 1 := hc_ord ▸ pow_orderOf_eq_one c
      rw [hcomm.mul_pow, hcp, one_mul] at hgp
      exact hgp
    refine ⟨⟨c, g'⟩, ?_, mul_inv_cancel_left c g⟩
    rw [Finset.mem_sigma, mem_zeroPCycles, mem_complDivPrime]
    exact ⟨⟨hc_ct, hc_0⟩, ⟨hpow, hfix⟩⟩

/-- **Lemma 2** (`\label{lem2}`, `main.tex`, lines 145–168):
for prime $p$ and $n \ge p + 1$,
$$n \cdot \rho_p(n) = \rho_p(n - 1) + \rho_p(n - p) + \frac{1}{(n - p)!}.$$ -/
theorem primeOrderProp_recurrence {p n : ℕ} (hp : p.Prime) (hn : p + 1 ≤ n) :
    (n : ℚ) * primeOrderProp p n =
      primeOrderProp p (n - 1) + primeOrderProp p (n - p) + (((n - p).factorial : ℚ))⁻¹ := by
  have hn1 : 1 ≤ n := by omega
  have hpn : p ≤ n := Nat.le_of_succ_le hn
  have : NeZero n := ⟨Nat.ne_of_gt hn1⟩
  have hcard : (primeOrderSet (Fin n) p).card =
      (primeOrderSet (Fin (n - 1)) p).card +
        Nat.choose (n - 1) (p - 1) * (p - 1).factorial *
          ((primeOrderSet (Fin (n - p)) p).card + 1) := by
    rw [card_primeOrderSet_eq_fixedZero_add_movedZero n p,
      card_fixedZeroPrimeOrderSet n p, card_movedZeroPrimeOrderSet hp]
  have hchoose : Nat.choose (n - 1) (p - 1) * (p - 1).factorial * (n - p).factorial =
      (n - 1).factorial := by
    have := hp.pos
    have hsub : (n - 1) - (p - 1) = n - p := by omega
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hpn 1)
  have hfac_n : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
  have hfac_n1_ne : ((n - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hfac_np_ne : ((n - p).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - p))
  have hcast : ((primeOrderSet (Fin n) p).card : ℚ) =
      ((primeOrderSet (Fin (n - 1)) p).card : ℚ) +
        ((Nat.choose (n - 1) (p - 1) * (p - 1).factorial : ℕ) : ℚ) *
          (((primeOrderSet (Fin (n - p)) p).card : ℚ) + 1) := by
    exact_mod_cast hcard
  have hchoose_q : (Nat.choose (n - 1) (p - 1) * (p - 1).factorial : ℚ) *
      ((n - p).factorial : ℚ) = ((n - 1).factorial : ℚ) := by
    exact_mod_cast hchoose
  have hfac_n_q : (n : ℚ) * ((n - 1).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hfac_n
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [primeOrderProp_def, primeOrderProp_def, primeOrderProp_def, ← hfac_n_q, hcast]
  field_simp [hn0, hfac_n1_ne, hfac_np_ne]
  rw [← hchoose_q]
  push_cast
  ring

end PartitionAndRecurrence

section MainTheorem

private lemma primeOrderProp_trichotomy {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n →
      (n < p → primeOrderProp p n < ((p : ℚ) * ((n % p).factorial : ℚ))⁻¹) ∧
      (p ≤ n → n < 2 * p → primeOrderProp p n = ((p : ℚ) * ((n % p).factorial : ℚ))⁻¹) ∧
      (2 * p ≤ n → primeOrderProp p n < ((p : ℚ) * ((n % p).factorial : ℚ))⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos
    refine ⟨fun hlt ↦ ?_, fun hle hlt2 ↦ ?_, fun h2le ↦ ?_⟩
    · rw [primeOrderProp_eq_zero_of_lt hp hlt]
      have hp_pos : 0 < p := hp.pos
      positivity
    · rcases eq_or_lt_of_le hle with rfl | hp_lt
      · rw [Nat.mod_self, Nat.factorial_zero, Nat.cast_one, mul_one, primeOrderProp_self hp]
      · have hrec := primeOrderProp_recurrence hp hp_lt
        have hnp_lt : n - p < p := by omega
        have hzero : primeOrderProp p (n - p) = 0 := primeOrderProp_eq_zero_of_lt hp hnp_lt
        have hn1_pos : 0 < n - 1 := by omega
        have ih1 := (ih (n - 1) (Nat.sub_lt hn_pos one_pos) hn1_pos).2.1 (by omega) (by omega)
        set k := n % p
        have hk_pos : 0 < k := by
          have hdiv : n / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hmod := Nat.div_add_mod n p
          rw [hdiv, mul_one] at hmod
          omega
        have hk_eq : n - p = k := by
          have hdiv : n / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hmod := Nat.div_add_mod n p
          rw [hdiv, mul_one] at hmod
          omega
        have hn1_mod : (n - 1) % p = k - 1 := by
          have hdiv : (n - 1) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hmod := Nat.div_add_mod (n - 1) p
          rw [hdiv, mul_one] at hmod
          omega
        rw [hn1_mod] at ih1
        rw [ih1, hzero, add_zero, hk_eq] at hrec
        have hk_fac : (k : ℚ) * ((k - 1).factorial : ℚ) = (k.factorial : ℚ) := by
          exact_mod_cast Nat.mul_factorial_pred hk_pos.ne'
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hk1_0 : ((k - 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
        have hk_0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hnp_sum : (n : ℚ) = (k : ℚ) + (p : ℚ) := by exact_mod_cast (by omega : n = k + p)
        apply mul_left_cancel₀ hn0
        rw [hrec]
        field_simp [hp0, hk1_0, hk_0]
        rw [← hk_fac, hnp_sum]
        ring
    · have hp_lt : p + 1 ≤ n := by have := hp.two_le; omega
      have hrec := primeOrderProp_recurrence hp hp_lt
      have hn1_pos : 0 < n - 1 := by have := hp.two_le; omega
      have hnp_pos : 0 < n - p := by have := hp.pos; omega
      have ih1_all := ih (n - 1) (Nat.sub_lt hn_pos one_pos) hn1_pos
      have ihp_all := ih (n - p) (Nat.sub_lt hn_pos hp.pos) hnp_pos
      have ih1_le : primeOrderProp p (n - 1) ≤
          ((p : ℚ) * (((n - 1) % p).factorial : ℚ))⁻¹ := by
        rcases lt_or_ge (n - 1) p with h | h
        · exact (ih1_all.1 h).le
        · rcases lt_or_ge (n - 1) (2 * p) with h2 | h2
          · exact (ih1_all.2.1 h h2).le
          · exact (ih1_all.2.2 h2).le
      have ihp_le : primeOrderProp p (n - p) ≤
          ((p : ℚ) * (((n - p) % p).factorial : ℚ))⁻¹ := by
        rcases lt_or_ge (n - p) p with h | h
        · exact (ihp_all.1 h).le
        · rcases lt_or_ge (n - p) (2 * p) with h2 | h2
          · exact (ihp_all.2.1 h h2).le
          · exact (ihp_all.2.2 h2).le
      have hnp_mod : (n - p) % p = n % p := by
        have hadd : n = (n - p) + p := (Nat.sub_add_cancel (by omega)).symm
        conv_rhs => rw [hadd, Nat.add_mod_right]
      rw [hnp_mod] at ihp_le
      have hp_le_np : p ≤ n - p := by omega
      have hn0 : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
      by_cases hk0 : n % p = 0
      · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hk0
        obtain ⟨a, rfl⟩ := hdvd
        have ha2 : 2 ≤ a := by
          have : p * 2 ≤ p * a := by rw [mul_comm p 2]; exact h2le
          exact Nat.le_of_mul_le_mul_left this hp.pos
        have hn1_mod : (p * a - 1) % p = p - 1 := by
          have heq : p * a - 1 = p * (a - 1) + (p - 1) := by
            have := hp.pos
            zify [Nat.one_le_of_lt (by nlinarith : 0 < p * a), Nat.one_le_of_lt ha2, hp.pos]
            ring
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos one_pos)]
        rw [hn1_mod] at ih1_le
        have hpfac_ge : p ≤ p.factorial := by
          calc p = p * 1 := (mul_one p).symm
            _ ≤ p * (p - 1).factorial := Nat.mul_le_mul_left p (Nat.factorial_pos (p - 1))
            _ = p.factorial := Nat.mul_factorial_pred hp.ne_zero
        have hnp_fac_ge : p ≤ (p * a - p).factorial :=
          le_trans hpfac_ge (Nat.factorial_le hp_le_np)
        have hterm1 : ((p : ℚ) * ((p - 1).factorial : ℚ))⁻¹ ≤ (p : ℚ)⁻¹ := by
          rw [← Nat.cast_mul, Nat.mul_factorial_pred hp.ne_zero]
          exact inv_anti₀ (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hpfac_ge)
        have hterm3 : (((p * a - p).factorial : ℚ))⁻¹ ≤ (p : ℚ)⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hnp_fac_ge)
        have hrec' : (p : ℚ) * (a : ℚ) * primeOrderProp p (p * a) =
            primeOrderProp p (p * a - 1) + primeOrderProp p (p * a - p) +
              (((p * a - p).factorial : ℚ))⁻¹ := by
          simpa [Nat.cast_mul] using hrec
        have hsum_le : (p : ℚ) * (a : ℚ) * primeOrderProp p (p * a) ≤ 3 / (p : ℚ) := by
          rw [hrec']
          calc primeOrderProp p (p * a - 1) + primeOrderProp p (p * a - p) +
                (((p * a - p).factorial : ℚ))⁻¹
            _ ≤ ((p : ℚ) * ((p - 1).factorial : ℚ))⁻¹ +
                  ((p : ℚ) * ((p * a % p).factorial : ℚ))⁻¹ +
                  (((p * a - p).factorial : ℚ))⁻¹ := by linarith
            _ ≤ (p : ℚ)⁻¹ + (p : ℚ)⁻¹ + (p : ℚ)⁻¹ := by
              rw [hk0, Nat.factorial_zero, Nat.cast_one, mul_one]
              linarith
            _ = 3 / (p : ℚ) := by ring
        have h3_lt : (3 : ℚ) < (p : ℚ) * (a : ℚ) := by
          have : 4 ≤ p * a := by have := hp.two_le; nlinarith
          exact_mod_cast (by omega : 3 < p * a)
        have hlt_rhs : (p : ℚ) * (a : ℚ) * primeOrderProp p (p * a) <
            (p : ℚ) * (a : ℚ) * ((p : ℚ) * ((p * a % p).factorial : ℚ))⁻¹ := by
          rw [hk0, Nat.factorial_zero, Nat.cast_one, mul_one]
          calc (p : ℚ) * (a : ℚ) * primeOrderProp p (p * a) ≤ 3 / (p : ℚ) := hsum_le
            _ < ((p : ℚ) * (a : ℚ)) / (p : ℚ) := by
              rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hp.pos)]
              exact h3_lt
            _ = (p : ℚ) * (a : ℚ) * (p : ℚ)⁻¹ := by rw [div_eq_mul_inv]
        exact lt_of_mul_lt_mul_left hlt_rhs (by positivity)
      · set k := n % p
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hk_lt : k < p := Nat.mod_lt n hp.pos
        have hn1_mod : (n - 1) % p = k - 1 := by
          have heq : n - 1 = p * (n / p) + (k - 1) := by
            have hmod := Nat.div_add_mod n p
            omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 1 < p)]
        rw [hn1_mod] at ih1_le
        have hpk_le : p * k.factorial ≤ (n - p).factorial := by
          have hk_le_p1 : k ≤ p - 1 := Nat.le_pred_of_lt hk_lt
          have hfac1 : k.factorial ≤ (p - 1).factorial := Nat.factorial_le hk_le_p1
          have hfac2 : p * k.factorial ≤ p.factorial := by
            calc p * k.factorial ≤ p * (p - 1).factorial := Nat.mul_le_mul_left p hfac1
              _ = p.factorial := Nat.mul_factorial_pred hp.ne_zero
          exact hfac2.trans (Nat.factorial_le hp_le_np)
        have hterm3 : (((n - p).factorial : ℚ))⁻¹ ≤ ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by
          have hp_pos : 0 < p := hp.pos
          apply inv_anti₀
          · positivity
          · exact_mod_cast hpk_le
        have hk_fac : (k : ℚ) * ((k - 1).factorial : ℚ) = (k.factorial : ℚ) := by
          exact_mod_cast Nat.mul_factorial_pred hk_pos.ne'
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hk1_0 : ((k - 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
        have hk_0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hsum_le : (n : ℚ) * primeOrderProp p n ≤
            ((k : ℚ) + 2) / ((p : ℚ) * (k.factorial : ℚ)) := by
          rw [hrec]
          calc primeOrderProp p (n - 1) + primeOrderProp p (n - p) + (((n - p).factorial : ℚ))⁻¹
            _ ≤ ((p : ℚ) * ((k - 1).factorial : ℚ))⁻¹ + ((p : ℚ) * (k.factorial : ℚ))⁻¹ +
                  ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by linarith
            _ = ((k : ℚ) + 2) / ((p : ℚ) * (k.factorial : ℚ)) := by
              field_simp [hp0, hk1_0, hk_0]
              rw [← hk_fac]
              ring
        have hk2_lt_n : (k : ℚ) + 2 < (n : ℚ) := by
          have := hp.two_le
          exact_mod_cast (by omega : k + 2 < n)
        have hlt_rhs : (n : ℚ) * primeOrderProp p n <
            (n : ℚ) * ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by
          calc (n : ℚ) * primeOrderProp p n
            _ ≤ ((k : ℚ) + 2) / ((p : ℚ) * (k.factorial : ℚ)) := hsum_le
            _ < (n : ℚ) / ((p : ℚ) * (k.factorial : ℚ)) := by
              rw [div_lt_div_iff_of_pos_right (by positivity)]
              exact hk2_lt_n
            _ = (n : ℚ) * ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by rw [div_eq_mul_inv]
        exact lt_of_mul_lt_mul_left hlt_rhs hn0.le

/-- **Theorem 1, inequality** (`\label{thm:main}`, `main.tex`,
lines 72–77): for prime $p$ and positive integer $n = a p + k$ with $0 \le k < p$,
$\rho_p(n) \le \frac{1}{p \cdot k!}$. -/
theorem primeOrderProp_le {p n a k : ℕ} (hp : p.Prime) (hn : 0 < n) (hdiv : n = a * p + k)
    (hk : k < p) :
    primeOrderProp p n ≤ ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by
  have hk_mod : n % p = k := by
    rw [hdiv, mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [← hk_mod]
  have htri := primeOrderProp_trichotomy hp n hn
  rcases lt_or_ge n p with h1 | h1
  · exact (htri.1 h1).le
  · rcases lt_or_ge n (2 * p) with h2 | h2
    · exact (htri.2.1 h1 h2).le
    · exact (htri.2.2 h2).le

/-- **Theorem 1, equality for $p \le n < 2p$**: when $p \le n < 2p$, equality holds in
$\rho_p(n) \le \frac{1}{p \cdot k!}$. -/
theorem primeOrderProp_eq_of_le_of_lt_two_mul {p n a k : ℕ} (hp : p.Prime) (hdiv : n = a * p + k)
    (hk : k < p) (hle : p ≤ n) (hlt : n < 2 * p) :
    primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by
  have hk_mod : n % p = k := by
    rw [hdiv, mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [← hk_mod]
  exact (primeOrderProp_trichotomy hp n (lt_of_lt_of_le hp.pos hle)).2.1 hle hlt

/-- **Theorem 1, strict inequality for $n \ge 2p$**: when $n \ge 2p$,
$\rho_p(n) < \frac{1}{p \cdot k!}$. -/
theorem primeOrderProp_lt_of_two_mul_le {p n a k : ℕ} (hp : p.Prime) (hdiv : n = a * p + k)
    (hk : k < p) (h2le : 2 * p ≤ n) :
    primeOrderProp p n < ((p : ℚ) * (k.factorial : ℚ))⁻¹ := by
  have hk_mod : n % p = k := by
    rw [hdiv, mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [← hk_mod]
  exact (primeOrderProp_trichotomy hp n (by have := hp.pos; omega)).2.2 h2le

/-- **Theorem 1, equality characterization** (`\label{thm:main}`,
`main.tex`, lines 72–77): for prime $p$ and positive integer
$n = a p + k$ ($0 \le k < p$), equality $\rho_p(n) = \frac{1}{p \cdot k!}$ holds if and only if
$p \le n < 2p$. -/
theorem primeOrderProp_eq_iff {p n a k : ℕ} (hp : p.Prime) (hn : 0 < n) (hdiv : n = a * p + k)
    (hk : k < p) :
    primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹ ↔ p ≤ n ∧ n < 2 * p := by
  have hk_mod : n % p = k := by
    rw [hdiv, mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [← hk_mod]
  have htri := primeOrderProp_trichotomy hp n hn
  constructor
  · intro heq
    by_contra hnot
    rcases lt_or_ge n p with h1 | h1
    · exact ne_of_lt (htri.1 h1) heq
    · have h2 : 2 * p ≤ n := by omega
      exact ne_of_lt (htri.2.2 h2) heq
  · rintro ⟨hle, hlt⟩
    exact htri.2.1 hle hlt

/-- **Theorem 1** (`\label{thm:main}`, `main.tex`, lines 72–77):
for prime $p$ and positive integer $n = a p + k$ with $0 \le k < p$,
$\rho_p(n) \le \frac{1}{p \cdot k!}$ with equality if and only if $p \le n < 2p$. -/
theorem primeOrderProp_le_and_eq_iff {p n a k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hdiv : n = a * p + k) (hk : k < p) :
    primeOrderProp p n ≤ ((p : ℚ) * (k.factorial : ℚ))⁻¹ ∧
      (primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹ ↔ p ≤ n ∧ n < 2 * p) :=
  ⟨primeOrderProp_le hp hn hdiv hk, primeOrderProp_eq_iff hp hn hdiv hk⟩

/-- Remainder form of **Theorem 1**: for prime $p$ and $0 < n$,
$\rho_p(n) \le \frac{1}{p \cdot (n \bmod p)!}$ with equality iff $p \le n < 2p$. -/
theorem primeOrderProp_le_mod {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    primeOrderProp p n ≤ ((p : ℚ) * ((n % p).factorial : ℚ))⁻¹ ∧
      (primeOrderProp p n = ((p : ℚ) * ((n % p).factorial : ℚ))⁻¹ ↔ p ≤ n ∧ n < 2 * p) :=
  primeOrderProp_le_and_eq_iff hp hn (Nat.div_add_mod' n p).symm (Nat.mod_lt n hp.pos)

/-- **Theorem 1** for an arbitrary finite set `Ω` of cardinality `n`:
$|\mathcal{P}(\Omega, p)| / n! \le (p \cdot k!)^{-1}$ with equality iff $p \le n < 2p$. -/
theorem card_primeOrderSet_div_le_and_eq_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {p n a k : ℕ} (hp : p.Prime) (hn : 0 < n) (hΩ : Fintype.card Ω = n)
    (hdiv : n = a * p + k) (hk : k < p) :
    ((primeOrderSet Ω p).card : ℚ) / (n.factorial : ℚ) ≤ ((p : ℚ) * (k.factorial : ℚ))⁻¹ ∧
      (((primeOrderSet Ω p).card : ℚ) / (n.factorial : ℚ) =
          ((p : ℚ) * (k.factorial : ℚ))⁻¹ ↔
        p ≤ n ∧ n < 2 * p) := by
  rw [primeOrderProp_eq_div_of_card_eq hΩ p]
  exact primeOrderProp_le_and_eq_iff hp hn hdiv hk

/-- Concrete equality-regime value ($p \le n < 2p$): $\rho_3(4) = 1 / 3$. -/
theorem primeOrderProp_three_four : primeOrderProp 3 4 = 1 / 3 := by
  rw [primeOrderProp_eq_of_le_of_lt_two_mul Nat.prime_three
    (by decide : (4 : ℕ) = 1 * 3 + 1) (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]

/-- Concrete strict-regime value ($2p \le n$): $\rho_2(4) = 3 / 8$. -/
theorem primeOrderProp_two_four : primeOrderProp 2 4 = 3 / 8 := by
  have h21 : primeOrderProp 2 1 = 0 :=
    primeOrderProp_eq_zero_of_lt Nat.prime_two (by decide : 1 < 2)
  have h22 : primeOrderProp 2 2 = 1 / 2 := by
    rw [primeOrderProp_self Nat.prime_two]
    norm_num
  have h23 : primeOrderProp 2 3 = 1 / 2 := by
    have hrec : (3 : ℚ) * primeOrderProp 2 3 =
        primeOrderProp 2 2 + primeOrderProp 2 1 + ((Nat.factorial 1 : ℚ))⁻¹ :=
      primeOrderProp_recurrence Nat.prime_two (by decide : 2 + 1 ≤ 3)
    rw [h22, h21] at hrec
    norm_num [Nat.factorial] at hrec
    linarith
  have hrec4 : (4 : ℚ) * primeOrderProp 2 4 =
      primeOrderProp 2 3 + primeOrderProp 2 2 + ((Nat.factorial 2 : ℚ))⁻¹ :=
    primeOrderProp_recurrence Nat.prime_two (by decide : 2 + 1 ≤ 4)
  rw [h23, h22] at hrec4
  norm_num [Nat.factorial] at hrec4
  linarith

/-- Joint non-vacuity of **Theorem 1** across all three regimes (`n < p`, `p ≤ n < 2 * p`, and
`2 * p ≤ n`): concrete pairs `(3, 2)`, `(3, 4)`, and `(2, 4)` satisfy all hypotheses and exhibit
strict inequality, equality, and strict inequality respectively. -/
theorem primeOrderProp_three_cases_witness :
    (∃ p n a k : ℕ, p.Prime ∧ 0 < n ∧ n = a * p + k ∧ k < p ∧ n < p ∧
      primeOrderProp p n < ((p : ℚ) * (k.factorial : ℚ))⁻¹) ∧
    (∃ p n a k : ℕ, p.Prime ∧ 0 < n ∧ n = a * p + k ∧ k < p ∧ p ≤ n ∧ n < 2 * p ∧
      primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹) ∧
    (∃ p n a k : ℕ, p.Prime ∧ 0 < n ∧ n = a * p + k ∧ k < p ∧ 2 * p ≤ n ∧
      primeOrderProp p n < ((p : ℚ) * (k.factorial : ℚ))⁻¹) := by
  refine ⟨⟨3, 2, 0, 2, Nat.prime_three, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨3, 4, 1, 1, Nat.prime_three, by decide, by decide, by decide, by decide, by decide, ?_⟩,
    ⟨2, 4, 2, 0, Nat.prime_two, by decide, by decide, by decide, by decide, ?_⟩⟩
  · rw [primeOrderProp_eq_zero_of_lt Nat.prime_three (by decide : 2 < 3)]
    norm_num [Nat.factorial]
  · rw [primeOrderProp_three_four]
    norm_num [Nat.factorial]
  · rw [primeOrderProp_two_four]
    norm_num [Nat.factorial]

/-- Disproof of the abstract's `$p \le n < 2n$` equality condition
(`main.tex`, line 60) via the witness
`(p, n, a, k) = (2, 4, 2, 0)`, where `2 ≤ 4 ∧ 4 < 2 * 4` holds while $\rho_2(4) = 3/8 \ne 1/2$.
-/
theorem not_abstract_upper_bound_eq_iff :
    ¬ (∀ p n a k : ℕ, p.Prime → 0 < n → n = a * p + k → k < p →
        (primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹ ↔ p ≤ n ∧ n < 2 * n)) := by
  intro h
  have hiff := h 2 4 2 0 Nat.prime_two (by decide) (by decide) (by decide)
  have heq : primeOrderProp 2 4 = ((2 : ℚ) * ((0 : ℕ).factorial : ℚ))⁻¹ :=
    hiff.mpr (by decide)
  rw [primeOrderProp_two_four] at heq
  norm_num [Nat.factorial] at heq

/-- Modular congruence form of **Theorem 1** matching the abstract phrasing
(`main.tex`, line 60): if $n \equiv k \pmod p$ with
$0 \le k \le p - 1$ and $n > 0$, then $\rho_p(n) \le (p \cdot k!)^{-1}$ with equality iff
$p \le n < 2p$. -/
theorem primeOrderProp_le_and_eq_iff_modEq {p n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hmod : n ≡ k [MOD p]) (hk : k ≤ p - 1) :
    primeOrderProp p n ≤ ((p : ℚ) * (k.factorial : ℚ))⁻¹ ∧
      (primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹ ↔ p ≤ n ∧ n < 2 * p) := by
  have hk_lt : k < p := by have := hp.pos; omega
  have hmod_eq : n % p = k := by
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hk_lt] at hmod
  rw [← hmod_eq]
  exact primeOrderProp_le_mod hp hn

/-- Disproof of the literal abstract statement (`main.tex`, line 60)
in modular congruence form (`n ≡ k [MOD p]`, `k ≤ p - 1`, and `p ≤ n ∧ n < 2 * n`) at
`(p, n, k) = (2, 4, 0)`. -/
theorem not_abstract_modEq_upper_bound_eq_iff :
    ¬ (∀ p n k : ℕ, p.Prime → 0 < n → n ≡ k [MOD p] → k ≤ p - 1 →
        (primeOrderProp p n = ((p : ℚ) * (k.factorial : ℚ))⁻¹ ↔ p ≤ n ∧ n < 2 * n)) := by
  intro h
  have hiff := h 2 4 0 Nat.prime_two (by decide) (by decide : 4 ≡ 0 [MOD 2]) (by decide)
  have heq : primeOrderProp 2 4 = ((2 : ℚ) * ((0 : ℕ).factorial : ℚ))⁻¹ :=
    hiff.mpr (by decide)
  rw [primeOrderProp_two_four] at heq
  norm_num [Nat.factorial] at heq

end MainTheorem

end Papers.arxiv_2210_15355
