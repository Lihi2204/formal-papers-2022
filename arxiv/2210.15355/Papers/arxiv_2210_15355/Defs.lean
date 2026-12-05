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

public import PaperLib.GroupTheory.Order.OrderType
public import Mathlib.GroupTheory.Perm.Centralizer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Elements of Prime Order in Finite Symmetric Groups: Definitions and Base Cases

This module defines the set $\mathcal{P}(\alpha, p)$ of elements of order $p$ in the finite
symmetric group $\mathrm{Sym}(\alpha)$ (`primeOrderSet`), the power-solution set of permutations
satisfying $g^p = 1$ (`divPrimeOrderSet`), their proportions $\rho_p(n)$ (`primeOrderProp`) and
$\rho_p^*(n)$ (`divPrimeOrderProp`), and establishes the base cases ($n < p$ and $n = p$) and
cycle-counting formulas on $m$-element subsets (`cyclesOn`, `pCycleSet`, `pCycleProp`).

## Main declarations

- `Papers.arxiv_2210_15355.primeOrderSet`, `Papers.arxiv_2210_15355.primeOrderProp`,
  `Papers.arxiv_2210_15355.divPrimeOrderSet`, `Papers.arxiv_2210_15355.divPrimeOrderProp`:
  permutations of exact order $p$ and order dividing $p$, bridged to `Monoid.orderSlice`,
  `Monoid.orderType`, `Monoid.powSolSet`, and `Monoid.exponentType`.
- `Papers.arxiv_2210_15355.card_primeOrderSet_permCongr`,
  `Papers.arxiv_2210_15355.primeOrderProp_eq_div_of_card_eq`: invariance under bijections.
- `Papers.arxiv_2210_15355.primeOrderProp_eq_zero_of_lt`,
  `Papers.arxiv_2210_15355.primeOrderProp_self`,
  `Papers.arxiv_2210_15355.cyclesOn`, `Papers.arxiv_2210_15355.card_cyclesOn`,
  `Papers.arxiv_2210_15355.card_pCyclesOn`, `Papers.arxiv_2210_15355.natCard_pCycles_subtype`:
  base cases for $n < p$ and $n = p$, and the $(m - 1)!$ count of full cycles on any $m$-subset.
- `Papers.arxiv_2210_15355.pCycleSet`, `Papers.arxiv_2210_15355.pCycleProp`,
  `Papers.arxiv_2210_15355.card_pCycleSet`, `Papers.arxiv_2210_15355.pCycleProp_eq`,
  `Papers.arxiv_2210_15355.transpositionProp_eq`:
  exact count and proportion $(p \cdot (n - p)!)^{-1}$ of $p$-cycles (and transpositions) in $S_n$.

## Source correspondence

All references are to `main.tex` (`arXiv:2210.15355v1`):
- Equation `\label{e:rho}` (Section 2, lines 120–124): `primeOrderSet`, `primeOrderProp`.
- Section 1.1 (`\label{sec:review}`, lines 85–86): `divPrimeOrderSet`, `divPrimeOrderProp`.
- Section 1.2 (`\label{sec:algs}`, lines 106 and 112): `transpositionProp_eq`, `pCycleSet`,
  `pCycleProp`, `pCycleProp_eq`.
- Lemma 2 (`\label{lem1}`, Section 2, lines 126–140):
  - Part (a): `primeOrderProp_eq_zero_of_lt`, `primeOrderProp_self`.
  - Part (b): `card_pCycles_subtype`, `natCard_pCycles_subtype`, `card_pCyclesOn`.
-/

public section

namespace Papers.arxiv_2210_15355

open Equiv (Perm)

section SetsAndProportions

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The finset $\mathcal{P}(\alpha, p)$ of permutations in $\mathrm{Sym}(\alpha)$ having exact
order $p$. -/
noncomputable def primeOrderSet (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦ orderOf g = p

/-- Definitional expansion of `primeOrderSet`. -/
lemma primeOrderSet_def (p : ℕ) :
    primeOrderSet α p = Finset.univ.filter fun g : Perm α ↦ orderOf g = p := by rfl

variable {α}

/-- Membership in `primeOrderSet α p` holds iff `orderOf g = p`. -/
@[simp, grind =]
lemma mem_primeOrderSet {p : ℕ} {g : Perm α} : g ∈ primeOrderSet α p ↔ orderOf g = p := by
  simp [primeOrderSet_def]

/-- Coercing `primeOrderSet α p` to a set yields `Monoid.orderSlice p (Perm α)`. -/
@[simp]
lemma coe_primeOrderSet_eq_orderSlice (p : ℕ) :
    (primeOrderSet α p : Set (Perm α)) = Monoid.orderSlice p (Perm α) := by
  ext g
  simp [Monoid.mem_orderSlice_iff]

/-- The cardinality of `primeOrderSet α p` equals `Monoid.orderType (Perm α) p`. -/
@[simp]
lemma card_primeOrderSet_eq_orderType (p : ℕ) :
    (primeOrderSet α p).card = Monoid.orderType (Perm α) p := by
  rw [Monoid.orderType_def, ← coe_primeOrderSet_eq_orderSlice, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

/-- The identity permutation does not have prime order. -/
lemma one_notMem_primeOrderSet {p : ℕ} (hp : p.Prime) : (1 : Perm α) ∉ primeOrderSet α p := by
  simp [hp.ne_one.symm]

/-- Any equivalence `e : α ≃ β` preserves the number of elements of order `p`. -/
theorem card_primeOrderSet_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (p : ℕ) :
    (primeOrderSet α p).card = (primeOrderSet β p).card := by
  refine Finset.card_bij (fun g _ ↦ e.permCongrHom g) (fun g hg ↦ ?_) ?_ fun h hh ↦ ?_
  · rw [mem_primeOrderSet] at hg ⊢
    rw [e.permCongrHom.orderOf_eq, hg]
  · intro g₁ _ g₂ _ h
    exact e.permCongrHom.injective h
  · refine ⟨e.permCongrHom.symm h, mem_primeOrderSet.mpr ?_, by ext x; simp⟩
    rw [e.permCongrHom.symm.orderOf_eq, mem_primeOrderSet.mp hh]

variable (α)

/-- The finset of permutations $g \in \mathrm{Sym}(\alpha)$ satisfying $g^p = 1$ (order dividing
$p$). -/
def divPrimeOrderSet (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦ g ^ p = 1

/-- Definitional expansion of `divPrimeOrderSet`. -/
lemma divPrimeOrderSet_def (p : ℕ) :
    divPrimeOrderSet α p = Finset.univ.filter fun g : Perm α ↦ g ^ p = 1 := by rfl

variable {α}

/-- Membership in `divPrimeOrderSet α p` holds iff `g ^ p = 1`. -/
@[simp, grind =]
lemma mem_divPrimeOrderSet {p : ℕ} {g : Perm α} : g ∈ divPrimeOrderSet α p ↔ g ^ p = 1 := by
  simp [divPrimeOrderSet_def]

/-- Coercing `divPrimeOrderSet α p` to a set yields `Monoid.powSolSet p (Perm α)`. -/
@[simp]
lemma coe_divPrimeOrderSet_eq_powSolSet (p : ℕ) :
    (divPrimeOrderSet α p : Set (Perm α)) = Monoid.powSolSet p (Perm α) := by
  ext g
  simp [Monoid.mem_powSolSet_iff]

/-- The cardinality of `divPrimeOrderSet α p` equals `Monoid.exponentType (Perm α) p`. -/
@[simp]
lemma card_divPrimeOrderSet_eq_exponentType (p : ℕ) :
    (divPrimeOrderSet α p).card = Monoid.exponentType (Perm α) p := by
  rw [Monoid.exponentType_def, ← coe_divPrimeOrderSet_eq_powSolSet, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

/-- For prime `p`, the elements satisfying `g ^ p = 1` are precisely `1` together with the
elements of order `p`. -/
theorem divPrimeOrderSet_eq_insert_primeOrderSet {p : ℕ} (hp : p.Prime) :
    divPrimeOrderSet α p = insert 1 (primeOrderSet α p) := by
  ext g
  simp only [mem_divPrimeOrderSet, Finset.mem_insert, mem_primeOrderSet,
    ← orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h ↦ (hp.eq_one_or_self_of_dvd (orderOf g) h).imp orderOf_eq_one_iff.mp id,
    fun h ↦ h.elim (fun h1 ↦ by simp [h1]) fun hp1 ↦ hp1 ▸ dvd_rfl⟩

/-- For prime `p`, `|(divPrimeOrderSet α p)| = |(primeOrderSet α p)| + 1`. -/
theorem card_divPrimeOrderSet_eq_add_one {p : ℕ} (hp : p.Prime) :
    (divPrimeOrderSet α p).card = (primeOrderSet α p).card + 1 := by
  rw [divPrimeOrderSet_eq_insert_primeOrderSet hp,
    Finset.card_insert_of_notMem (one_notMem_primeOrderSet hp)]

/-- Every equivalence `e : α ≃ β` preserves the number of elements satisfying `g ^ p = 1`. -/
theorem card_divPrimeOrderSet_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (p : ℕ) :
    (divPrimeOrderSet α p).card = (divPrimeOrderSet β p).card := by
  refine Finset.card_bij (fun g _ ↦ e.permCongrHom g) (fun g hg ↦ ?_) ?_ fun h hh ↦ ?_
  · rw [mem_divPrimeOrderSet] at hg ⊢
    rw [← map_pow, hg, map_one]
  · intro g₁ _ g₂ _ h
    exact e.permCongrHom.injective h
  · refine ⟨e.permCongrHom.symm h, mem_divPrimeOrderSet.mpr ?_, by ext x; simp⟩
    rw [← map_pow, mem_divPrimeOrderSet.mp hh, map_one]

/-- The proportion $\rho_p(n) = |\mathcal{P}(n, p)| / n!$ of elements of order $p$ in $S_n$. -/
noncomputable def primeOrderProp (p n : ℕ) : ℚ :=
  ((primeOrderSet (Fin n) p).card : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `primeOrderProp`. -/
lemma primeOrderProp_def (p n : ℕ) :
    primeOrderProp p n = ((primeOrderSet (Fin n) p).card : ℚ) / (n.factorial : ℚ) := by rfl

/-- The proportion $\rho_p^*(n) = |\{g \in S_n \mid g^p = 1\}| / n!$ of elements in $S_n$ of
order dividing $p$. -/
def divPrimeOrderProp (p n : ℕ) : ℚ :=
  ((divPrimeOrderSet (Fin n) p).card : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `divPrimeOrderProp`. -/
lemma divPrimeOrderProp_def (p n : ℕ) :
    divPrimeOrderProp p n = ((divPrimeOrderSet (Fin n) p).card : ℚ) / (n.factorial : ℚ) := by rfl

/-- $\rho_p(n) \ge 0$. -/
lemma primeOrderProp_nonneg (p n : ℕ) : 0 ≤ primeOrderProp p n := by
  rw [primeOrderProp_def]
  positivity

/-- $\rho_p(n) \le 1$. -/
lemma primeOrderProp_le_one (p n : ℕ) : primeOrderProp p n ≤ 1 := by
  rw [primeOrderProp_def]
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hfac_pos]
  exact_mod_cast (Finset.card_le_univ (primeOrderSet (Fin n) p)).trans_eq
    (by simp [Fintype.card_perm])

/-- $\rho_p^*(n) \ge 0$. -/
lemma divPrimeOrderProp_nonneg (p n : ℕ) : 0 ≤ divPrimeOrderProp p n := by
  rw [divPrimeOrderProp_def]
  positivity

/-- $\rho_p^*(n) \le 1$. -/
lemma divPrimeOrderProp_le_one (p n : ℕ) : divPrimeOrderProp p n ≤ 1 := by
  rw [divPrimeOrderProp_def]
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hfac_pos]
  exact_mod_cast (Finset.card_le_univ (divPrimeOrderSet (Fin n) p)).trans_eq
    (by simp [Fintype.card_perm])

/-- For prime `p`, $\rho_p^*(n) = \frac{1}{n!} + \rho_p(n)$. -/
theorem divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp {p : ℕ} (hp : p.Prime) (n : ℕ) :
    divPrimeOrderProp p n = (n.factorial : ℚ)⁻¹ + primeOrderProp p n := by
  rw [divPrimeOrderProp_def, primeOrderProp_def, card_divPrimeOrderSet_eq_add_one hp,
    Nat.cast_add, Nat.cast_one, add_div, one_div, add_comm]

/-- $n! \cdot \rho_p(n) = |\mathcal{P}(n, p)|$ in $\mathbb{Q}$. -/
theorem card_primeOrderSet_eq_factorial_mul_primeOrderProp (p n : ℕ) :
    ((primeOrderSet (Fin n) p).card : ℚ) = (n.factorial : ℚ) * primeOrderProp p n := by
  rw [primeOrderProp_def]
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne]

/-- On any finite type `α` of cardinality `n`, `|(primeOrderSet α p)| / n! = primeOrderProp p n`. -/
theorem primeOrderProp_eq_div_of_card_eq {n : ℕ} (hα : Fintype.card α = n) (p : ℕ) :
    ((primeOrderSet α p).card : ℚ) / (n.factorial : ℚ) = primeOrderProp p n := by
  rw [primeOrderProp_def, card_primeOrderSet_permCongr (Fintype.equivFinOfCardEq hα) p]

/-- On any finite type `α` of cardinality `n`,
`|(divPrimeOrderSet α p)| / n! = divPrimeOrderProp p n`. -/
theorem divPrimeOrderProp_eq_div_of_card_eq {n : ℕ} (hα : Fintype.card α = n) (p : ℕ) :
    ((divPrimeOrderSet α p).card : ℚ) / (n.factorial : ℚ) = divPrimeOrderProp p n := by
  rw [divPrimeOrderProp_def, card_divPrimeOrderSet_permCongr (Fintype.equivFinOfCardEq hα) p]

end SetsAndProportions

section CycleTypeCharacterizations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For prime `p`, a permutation has order `p` iff it is nontrivial and every cycle length in
`g.cycleType` equals `p`. -/
theorem mem_primeOrderSet_iff_cycleType {p : ℕ} (hp : p.Prime) {g : Perm α} :
    orderOf g = p ↔ g ≠ 1 ∧ ∀ c ∈ g.cycleType, c = p := by
  constructor
  · intro hg
    refine ⟨fun h1 ↦ by simp [h1] at hg; exact hp.ne_one hg.symm, fun c hc ↦ ?_⟩
    have hdvd : c ∣ p := hg ▸ Equiv.Perm.dvd_of_mem_cycleType hc
    exact (hp.eq_one_or_self_of_dvd c hdvd).resolve_left
      (Equiv.Perm.one_lt_of_mem_cycleType hc).ne'
  · rintro ⟨hg1, hc⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpow : g ^ p = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr hc
    exact orderOf_eq_prime hpow hg1

/-- Every permutation of prime order `p` has cycle type `Multiset.replicate i p` for a positive
integer `i` with `i * p ≤ Fintype.card α`. -/
theorem cycleType_eq_replicate_of_orderOf_eq_prime {p : ℕ} (hp : p.Prime) {g : Perm α}
    (hg : orderOf g = p) :
    ∃ i : ℕ, 1 ≤ i ∧ i * p ≤ Fintype.card α ∧ g.cycleType = Multiset.replicate i p := by
  have hord_p : (orderOf g).Prime := hg ▸ hp
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order hord_p
  refine ⟨m + 1, Nat.le_add_left 1 m, ?_, by rwa [hg] at hm⟩
  have hsum : (m + 1) * p = g.cycleType.sum := by
    rw [hm, hg, Multiset.sum_replicate, smul_eq_mul]
  exact hsum ▸ Equiv.Perm.sum_cycleType_le g

/-- If `orderOf g = p` for prime `p` and `Fintype.card α < 2 * p`, then `g` is a single
`p`-cycle. -/
theorem isCycle_of_orderOf_eq_prime_of_lt_two_mul {p : ℕ} (hp : p.Prime) {g : Perm α}
    (hcard : Fintype.card α < 2 * p) (hg : orderOf g = p) :
    g.IsCycle ∧ g.support.card = p := by
  have hc : g.IsCycle := Equiv.Perm.isCycle_of_prime_order' (hg ▸ hp) (hg ▸ hcard)
  refine ⟨hc, ?_⟩
  rw [← hc.orderOf, hg]

/-- If `Fintype.card α < p` with `p` prime, no element of `Perm α` has order `p`. -/
theorem primeOrderSet_eq_empty_of_lt {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α < p) :
    primeOrderSet α p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨i, hi1, hip, _⟩ := cycleType_eq_replicate_of_orderOf_eq_prime hp (mem_primeOrderSet.mp hg)
  have hp_le : p ≤ Fintype.card α := by
    calc p = 1 * p := (one_mul p).symm
      _ ≤ i * p := Nat.mul_le_mul_right p hi1
      _ ≤ Fintype.card α := hip
  exact Nat.not_le_of_lt hcard hp_le

end CycleTypeCharacterizations

section LemmaOne

/-- **Lemma 2(a), first part** (`\label{lem1}`, `main.tex`, line 129): if `n < p`
with `p` prime, then `ρ_p(n) = 0`. -/
theorem primeOrderProp_eq_zero_of_lt {p n : ℕ} (hp : p.Prime) (hnp : n < p) :
    primeOrderProp p n = 0 := by
  rw [primeOrderProp_def, primeOrderSet_eq_empty_of_lt hp (by simpa using hnp), Finset.card_empty,
    Nat.cast_zero, zero_div]

/-- The finset of single cycles in `Perm α` whose support equals a given subset `Δ`. -/
def cyclesOn {α : Type*} [Fintype α] [DecidableEq α] (Δ : Finset α) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦ Multiset.card g.cycleType = 1 ∧ g.support = Δ

/-- Definitional expansion of `cyclesOn`. -/
lemma cyclesOn_def {α : Type*} [Fintype α] [DecidableEq α] (Δ : Finset α) :
    cyclesOn Δ = Finset.univ.filter fun g : Perm α ↦
      Multiset.card g.cycleType = 1 ∧ g.support = Δ := by rfl

/-- Membership in `cyclesOn Δ` characterizes `IsCycle` permutations with support `Δ`. -/
@[simp, grind =]
lemma mem_cyclesOn {α : Type*} [Fintype α] [DecidableEq α] {Δ : Finset α} {g : Perm α} :
    g ∈ cyclesOn Δ ↔ g.IsCycle ∧ g.support = Δ := by
  simp [cyclesOn_def, Equiv.Perm.card_cycleType_eq_one]

/-- For `m ≥ 2` and any subset `Δ ⊆ α` of size `m`, there are `(m - 1)!` full cycles in
`Sym(Δ)`. -/
theorem card_cycles_subtype {α : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (Δ : Finset α) (hΔ : Δ.card = m) :
    (Finset.univ.filter fun g : Perm Δ ↦
        Multiset.card g.cycleType = 1 ∧ g.support = Finset.univ).card =
      (m - 1).factorial := by
  have hcard : Fintype.card Δ = m := by simpa using hΔ
  have hfilt : (Finset.univ.filter fun g : Perm Δ ↦
        Multiset.card g.cycleType = 1 ∧ g.support = Finset.univ) =
      Finset.univ.filter fun g : Perm Δ ↦ g.cycleType = {m} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.card_cycleType_eq_one]
    constructor
    · rintro ⟨hg, hsupp⟩
      rw [hg.cycleType, hsupp, Finset.card_univ, hcard]
    · intro hct
      have hc : g.IsCycle :=
        Equiv.Perm.card_cycleType_eq_one.mp (by rw [hct, Multiset.card_singleton])
      refine ⟨hc, Finset.eq_univ_of_card _ ?_⟩
      rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_singleton, hcard]
  rw [hfilt, Equiv.Perm.card_of_cycleType_singleton (n := m) hm (le_of_eq hcard.symm),
    hcard, Nat.choose_self, mul_one]

/-- For `m ≥ 2` and any subset `Δ ⊆ α` of size `m`, there are `(m - 1)!` single cycles in
`Perm α` with support `Δ`. -/
theorem card_cyclesOn {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (Δ : Finset α) (hΔ : Δ.card = m) :
    (cyclesOn Δ).card = (m - 1).factorial := by
  rw [← card_cycles_subtype hm Δ hΔ]
  refine Finset.card_bij (fun g hg ↦ Equiv.Perm.subtypePerm g (fun x ↦ ?_)) ?_ ?_ ?_
  · exact Equiv.Perm.isInvariant_of_support_le (le_of_eq (mem_cyclesOn.mp hg).2) x
  · intro g hg
    obtain ⟨hc, hsupp⟩ := mem_cyclesOn.mp hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.card_cycleType_eq_one]
    have hof : Equiv.Perm.ofSubtype (g.subtypePerm
        (Equiv.Perm.isInvariant_of_support_le (le_of_eq hsupp))) = g := by
      rw [Equiv.Perm.ofSubtype_eq_iff]
      exact ⟨le_of_eq hsupp, fun _ ↦ rfl⟩
    refine ⟨?_, ?_⟩
    · have hct := Equiv.Perm.cycleType_ofSubtype
        (g := g.subtypePerm (Equiv.Perm.isInvariant_of_support_le (le_of_eq hsupp)))
      rw [hof] at hct
      rw [← Equiv.Perm.card_cycleType_eq_one, ← hct, Equiv.Perm.card_cycleType_eq_one]
      exact hc
    · ext ⟨x, hx⟩
      simp only [Equiv.Perm.mem_support, ne_eq, Equiv.Perm.subtypePerm_apply, Subtype.mk.injEq,
        Finset.mem_univ, iff_true]
      exact Equiv.Perm.mem_support.mp (hsupp ▸ hx)
  · intro g₁ hg₁ g₂ hg₂ heq
    have h1 := (Equiv.Perm.ofSubtype_eq_iff (g := g₁) (c := g₁)
      (Equiv.Perm.isInvariant_of_support_le (le_of_eq (mem_cyclesOn.mp hg₁).2))).mpr
      ⟨le_of_eq (mem_cyclesOn.mp hg₁).2, fun _ ↦ rfl⟩
    have h2 := (Equiv.Perm.ofSubtype_eq_iff (g := g₂) (c := g₂)
      (Equiv.Perm.isInvariant_of_support_le (le_of_eq (mem_cyclesOn.mp hg₂).2))).mpr
      ⟨le_of_eq (mem_cyclesOn.mp hg₂).2, fun _ ↦ rfl⟩
    rw [← h1, ← h2]
    congr 1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.card_cycleType_eq_one] at hu
    have hcyc_of : (Equiv.Perm.ofSubtype u).IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, Equiv.Perm.cycleType_ofSubtype,
        Equiv.Perm.card_cycleType_eq_one]
      exact hu.1
    refine ⟨Equiv.Perm.ofSubtype u, mem_cyclesOn.mpr ⟨hcyc_of, ?_⟩, ?_⟩
    · ext x
      simp only [Equiv.Perm.mem_support_ofSubtype]
      constructor
      · rintro ⟨hx, _⟩; exact hx
      · intro hx
        have hne : u ⟨x, hx⟩ ≠ ⟨x, hx⟩ := by
          rw [← Equiv.Perm.mem_support, hu.2]
          exact Finset.mem_univ _
        exact ⟨hx, by convert Equiv.Perm.mem_support.mpr hne⟩
    · ext ⟨x, hx⟩
      simp

/-- **Lemma 2(b), `Sym(Δ)` form** (`\label{lem1}`, `main.tex`, lines 131–137):
for `p` prime and any subset `Δ ⊆ α` of size `p`, there are exactly `(p - 1)!` pairwise distinct
`p`-cycles in `Sym(Δ)`. -/
theorem card_pCycles_subtype {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (Δ : Finset α) (hΔ : Δ.card = p) :
    (Finset.univ.filter fun g : Perm Δ ↦
        Multiset.card g.cycleType = 1 ∧ g.support = Finset.univ).card =
      (p - 1).factorial :=
  card_cycles_subtype hp.two_le Δ hΔ

/-- **Lemma 2(b), `Sym(Δ)` `IsCycle` form** using `Nat.card`: for `p` prime and `Δ.card = p`,
the set `{g : Perm Δ | g.IsCycle ∧ g.support = Finset.univ}` has cardinality `(p - 1)!`. -/
theorem natCard_pCycles_subtype {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (Δ : Finset α) (hΔ : Δ.card = p) :
    Nat.card {g : Perm Δ | g.IsCycle ∧ g.support = Finset.univ} = (p - 1).factorial := by
  classical
  rw [← card_pCycles_subtype hp Δ hΔ, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  congr 1
  ext g
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.Perm.card_cycleType_eq_one]

/-- **Lemma 2(b), ambient `Sym(Ω)` form**: for `p` prime and any subset `Δ ⊆ α` of size `p`,
there are exactly `(p - 1)!` `p`-cycles in `Perm α` with support `Δ`. -/
theorem card_pCyclesOn {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (Δ : Finset α) (hΔ : Δ.card = p) :
    (cyclesOn Δ).card = (p - 1).factorial :=
  card_cyclesOn hp.two_le Δ hΔ

/-- The finset of single `p`-cycles in `Perm α`. -/
def pCycleSet (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun g : Perm α ↦ g.cycleType = {p}

/-- Definitional expansion of `pCycleSet`. -/
lemma pCycleSet_def (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) :
    pCycleSet α p = Finset.univ.filter fun g : Perm α ↦ g.cycleType = {p} := by rfl

/-- Membership in `pCycleSet α p` holds iff `g.cycleType = {p}`. -/
@[simp, grind =]
lemma mem_pCycleSet {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} {g : Perm α} :
    g ∈ pCycleSet α p ↔ g.cycleType = {p} := by
  simp [pCycleSet_def]

/-- `pCycleSet α 2` consists precisely of the transpositions (`Equiv.Perm.IsSwap`) in `Perm α`. -/
lemma mem_pCycleSet_two_iff_isSwap {α : Type*} [Fintype α] [DecidableEq α] {g : Perm α} :
    g ∈ pCycleSet α 2 ↔ g.IsSwap := by
  rw [mem_pCycleSet, Equiv.Perm.isSwap_iff_cycleType]

/-- The number of `p`-cycles in `Perm α` when `p` is prime and `p ≤ Fintype.card α`. -/
theorem card_pCycleSet {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (hcard : p ≤ Fintype.card α) :
    (pCycleSet α p).card = Nat.choose (Fintype.card α) p * (p - 1).factorial := by
  rw [pCycleSet_def, Equiv.Perm.card_of_cycleType_singleton hp.two_le hcard, mul_comm]

/-- The proportion of `p`-cycles in $S_n$. -/
def pCycleProp (p n : ℕ) : ℚ :=
  ((pCycleSet (Fin n) p).card : ℚ) / (n.factorial : ℚ)

/-- Definitional expansion of `pCycleProp`. -/
lemma pCycleProp_def (p n : ℕ) :
    pCycleProp p n = ((pCycleSet (Fin n) p).card : ℚ) / (n.factorial : ℚ) := by rfl

/-- Proportion of `p`-cycles in $S_n$ (`main.tex`, line 112):
for `p ≤ n` with `p` prime, the proportion of `p`-cycles is `(p * (n - p)!)⁻¹`. -/
theorem pCycleProp_eq {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    pCycleProp p n = ((p : ℚ) * ((n - p).factorial : ℚ))⁻¹ := by
  rw [pCycleProp_def, card_pCycleSet hp (by simpa using hpn), Fintype.card_fin]
  have h1 : (p : ℚ) * ((p - 1).factorial : ℚ) = (p.factorial : ℚ) := by
    exact_mod_cast Nat.mul_factorial_pred hp.ne_zero
  have h2 : (Nat.choose n p : ℚ) * (p.factorial : ℚ) * ((n - p).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hpn
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnpf0 : ((n - p).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - p))
  have hnf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.cast_mul, div_eq_iff hnf0, ← h2, ← h1]
  field_simp [hp0, hnpf0]

/-- Proportion of transpositions in $S_n$ (`main.tex`, line 106):
for $n \ge 2$, the proportion of transpositions (`Equiv.Perm.IsSwap`) is $(2 \cdot (n - 2)!)^{-1}$.
-/
theorem transpositionProp_eq {n : ℕ} (hn : 2 ≤ n) :
    (Nat.card {g : Perm (Fin n) | g.IsSwap} : ℚ) / (n.factorial : ℚ) =
      ((2 : ℚ) * ((n - 2).factorial : ℚ))⁻¹ := by
  have hset : {g : Perm (Fin n) | g.IsSwap} = (pCycleSet (Fin n) 2 : Set (Perm (Fin n))) := by
    ext g
    simp [Equiv.Perm.isSwap_iff_cycleType]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, ← pCycleProp_def,
    pCycleProp_eq Nat.prime_two hn]
  norm_num

/-- Every $p$-cycle has order $p$. -/
theorem pCycleSet_subset_primeOrderSet (α : Type*) [Fintype α] [DecidableEq α] (p : ℕ) :
    pCycleSet α p ⊆ primeOrderSet α p := by
  intro g hg
  rw [mem_pCycleSet] at hg
  rw [mem_primeOrderSet, ← Equiv.Perm.lcm_cycleType, hg, Multiset.lcm_singleton, normalize_eq]

/-- The proportion of $p$-cycles in $S_n$ is at most $\rho_p(n)$. -/
theorem pCycleProp_le_primeOrderProp (p n : ℕ) : pCycleProp p n ≤ primeOrderProp p n := by
  rw [pCycleProp_def, primeOrderProp_def]
  gcongr
  exact pCycleSet_subset_primeOrderSet (Fin n) p

/-- Whenever $p$ is prime and $p \le n$, $\rho_p(n) > 0$. -/
theorem primeOrderProp_pos {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    0 < primeOrderProp p n := by
  refine lt_of_lt_of_le ?_ (pCycleProp_le_primeOrderProp p n)
  rw [pCycleProp_eq hp hpn]
  have hp_pos : 0 < p := hp.pos
  positivity

/-- In $S_p$, the elements of prime order $p$ are precisely the $p$-cycles, so
$|\mathcal{P}(p, p)| = (p - 1)!$. -/
theorem card_primeOrderSet_self {p : ℕ} (hp : p.Prime) :
    (primeOrderSet (Fin p) p).card = (p - 1).factorial := by
  have heq : primeOrderSet (Fin p) p = pCycleSet (Fin p) p := by
    ext g
    simp only [mem_primeOrderSet, mem_pCycleSet]
    constructor
    · intro hg
      have hlt : Fintype.card (Fin p) < 2 * p := by
        rw [Fintype.card_fin]
        have := hp.pos
        omega
      have ⟨hc, hsupp⟩ := isCycle_of_orderOf_eq_prime_of_lt_two_mul hp hlt hg
      rw [hc.cycleType, hsupp]
    · intro hct
      rw [← Equiv.Perm.lcm_cycleType, hct, Multiset.lcm_singleton, normalize_eq]
  rw [heq, card_pCycleSet hp (by simp), Fintype.card_fin, Nat.choose_self, one_mul]

/-- **Lemma 2(a), second part** (`\label{lem1}`, `main.tex`, lines 129, 138–139):
for any prime `p`, $\rho_p(p) = 1 / p$. -/
theorem primeOrderProp_self {p : ℕ} (hp : p.Prime) :
    primeOrderProp p p = (p : ℚ)⁻¹ := by
  rw [primeOrderProp_def, card_primeOrderSet_self hp]
  have h1 : (p : ℚ) * ((p - 1).factorial : ℚ) = (p.factorial : ℚ) := by
    exact_mod_cast Nat.mul_factorial_pred hp.ne_zero
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← h1]
  field_simp [hp0]

end LemmaOne

end Papers.arxiv_2210_15355
