module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Hannah E. Burson,
   Amanda Folsom, Chi-Yun Hsu, Isabella Negrini, Boya Wen, "Mock theta functions and related
   combinatorics", arXiv:2202.03329, https://arxiv.org/abs/2202.03329. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03329.PhiPropBsAnalytic

/-!
# Combinatorial Proof of Proposition 5.4 for $\phi(q)$

This module formalizes in Lean under standard Lean axioms the Section 5.3.1 combinatorial proof
of Proposition 5.4 ($\sum_{\lambda \in \mathcal{Q}_o(n)} \ell(\lambda) \le
\sum_{\lambda \in \mathcal{Q}_o(n - 1)} \ell(\lambda) +
\sum_{\lambda \in \mathcal{Q}_o(n - 4)} \ell(\lambda)$ for $n \ge 9$) for `arXiv:2202.03329v2`.

## Main declarations

- **Combinatorial maps (Section 5.3.1)**: `doNoOneSet`, `doHasOneSet`, `doSubFourGtTwoSet`,
  `doSubFourEqTwoSet`, `phiCombPhi`, `card_phiCombPhi`, `phiCombPsi`, `card_phiCombPsi`,
  `phiCombXi`, `phiCombXi_injective`, `sum_card_distinctOddPartitions_le`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2202.03329v2`), Section 5.3.1 (lines
834--862). In line 860, the display prints $\xi(n - 6, 5, 1)$ twice; the second (piecewise)
occurrence with $9 \le n \le 15$ corresponds to $(n - 4, 3, 1)$, formalized as such in `phiCombXi`.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology
namespace Papers.arxiv_2202_03329

open Finset (Icc card_bij card_disjSum card_eq_sum_ones card_filter
  card_filter_add_card_filter_not card_le_card_of_injOn card_range card_sigma disjSum
  disjoint_left mem_Icc mem_disjSum mem_filter mem_range mem_sigma prod_range_succ
  prod_range_zero sum_add_distrib sum_coe_sort sum_congr sum_const sum_filter sum_le_sum
  sum_range_succ)
open Multiset (add_cons card_cons card_erase_of_mem cons_add cons_coe cons_erase count_cons
  count_erase_of_ne count_pos erase_cons_head erase_cons_tail le_sum_of_mem length_sort mem_add
  mem_coe mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_of_mem_erase mem_singleton mem_sort
  nodup_cons nodup_singleton pairwise_sort singleton_add sort_eq sum_singleton)
open List (getD_eq_getElem getElem_mem length_append length_cons mergeSort_eq_self pairwise_append
  pairwise_cons pairwise_singleton)
open PowerSeries (X coeff coeff_X_pow)

private abbrev PS := PowerSeries ℤ
private abbrev iteL := @ite_eq_left
private abbrev iteR := @ite_eq_right
private abbrev Fr := Finset.range
private abbrev dOP := distinctOddPartitions

/-! ### Partition Families and Sorted-Part Helpers for Section 5.3.1 -/

/-- Partitions in $\mathcal{Q}_o(n)$ not containing `1`. -/
def doNoOneSet (n : ℕ) : Finset n.Partition :=
  (distinctOddPartitions n).filter fun p ↦ 1 ∉ p.parts

/-- Definitional unfolding of `doNoOneSet`. -/
theorem doNoOneSet_def (n : ℕ) :
    doNoOneSet n = (distinctOddPartitions n).filter fun p ↦ 1 ∉ p.parts := by rfl

@[simp, grind =] theorem mem_doNoOneSet {n : ℕ} {p : n.Partition} :
    p ∈ doNoOneSet n ↔ p ∈ distinctOddPartitions n ∧ 1 ∉ p.parts := by simp [doNoOneSet_def]

/-- Partitions in $\mathcal{Q}_o(n)$ containing `1`. -/
def doHasOneSet (n : ℕ) : Finset n.Partition :=
  (distinctOddPartitions n).filter fun p ↦ 1 ∈ p.parts

/-- Definitional unfolding of `doHasOneSet`. -/
theorem doHasOneSet_def (n : ℕ) :
    doHasOneSet n = (distinctOddPartitions n).filter fun p ↦ 1 ∈ p.parts := by rfl

@[simp, grind =] theorem mem_doHasOneSet {n : ℕ} {p : n.Partition} :
    p ∈ doHasOneSet n ↔ p ∈ distinctOddPartitions n ∧ 1 ∈ p.parts := by simp [doHasOneSet_def]

/-- Partitions in $\mathcal{Q}_o(m)$ satisfying `3 ≤ q.parts.card → 2 < q_{ℓ-3} - q_{ℓ-2}`. -/
def doSubFourGtTwoSet (m : ℕ) : Finset m.Partition :=
  (distinctOddPartitions m).filter fun q ↦
    3 ≤ q.parts.card → 2 < partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2)

/-- Definitional unfolding of `doSubFourGtTwoSet`. -/
theorem doSubFourGtTwoSet_def (m : ℕ) :
    doSubFourGtTwoSet m = (distinctOddPartitions m).filter fun q ↦
      3 ≤ q.parts.card → 2 < partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2) := by rfl

@[simp, grind =] theorem mem_doSubFourGtTwoSet {m : ℕ} {q : m.Partition} :
    q ∈ doSubFourGtTwoSet m ↔ q ∈ distinctOddPartitions m ∧
      (3 ≤ q.parts.card → 2 < partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2)) := by
  simp [doSubFourGtTwoSet_def]

/-- Partitions in $\mathcal{Q}_o(m)$ with `3 ≤ q.parts.card` and `q_{ℓ-3} - q_{ℓ-2} = 2`. -/
def doSubFourEqTwoSet (m : ℕ) : Finset m.Partition :=
  (distinctOddPartitions m).filter fun q ↦
    3 ≤ q.parts.card ∧ partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2) = 2

/-- Definitional unfolding of `doSubFourEqTwoSet`. -/
theorem doSubFourEqTwoSet_def (m : ℕ) :
    doSubFourEqTwoSet m = (distinctOddPartitions m).filter fun q ↦
      3 ≤ q.parts.card ∧ partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2) = 2 := by rfl

@[simp, grind =] theorem mem_doSubFourEqTwoSet {m : ℕ} {q : m.Partition} :
    q ∈ doSubFourEqTwoSet m ↔ q ∈ distinctOddPartitions m ∧
      3 ≤ q.parts.card ∧ partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2) = 2 := by
  simp [doSubFourEqTwoSet_def]

private lemma sort_nodup_of_nodup {s : Multiset ℕ} (hnd : s.Nodup) :
    (s.sort (· ≥ ·)).Nodup := by
  rw [← Multiset.coe_nodup, Multiset.sort_eq]; exact hnd

private lemma partAt_strictAnti {n : ℕ} {p : n.Partition} (hnd : p.parts.Nodup)
    {i j : ℕ} (hij : i < j) (hj : j < p.parts.card) : partAt p j < partAt p i := by
  have hle := partAt_anti p hij.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hlen : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort _
  have hLnd := sort_nodup_of_nodup hnd
  rw [partAt_eq_getD_sort, partAt_eq_getD_sort, getD_eq_getElem _ _ (by omega),
    getD_eq_getElem _ _ (by omega)] at heq
  exact absurd (hLnd.getElem_inj_iff.mp heq.symm) (by omega)

private lemma two_le_partAt_sub {n : ℕ} {p : n.Partition}
    (hp : p ∈ distinctOddPartitions n) {i j : ℕ} (hij : i < j) (hj : j < p.parts.card) :
    2 ≤ partAt p i - partAt p j := by
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hp
  have hlt := partAt_strictAnti hnd hij hj
  obtain ⟨a, ha⟩ := hodd _ (partAt_mem_parts (hij.trans hj))
  obtain ⟨b, hb⟩ := hodd _ (partAt_mem_parts hj)
  omega

private lemma mem_parts_iff_exists_partAt {n : ℕ} (p : n.Partition) {x : ℕ} :
    x ∈ p.parts ↔ ∃ i < p.parts.card, partAt p i = x := by
  constructor
  · intro hx; have hm : x ∈ p.parts.sort (· ≥ ·) := (mem_sort _).mpr hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hm
    refine ⟨i, by simpa using hi, ?_⟩
    rw [partAt_eq_getD_sort, getD_eq_getElem _ _ hi, hix]
  · rintro ⟨i, hi, rfl⟩; exact partAt_mem_parts hi

private lemma sort_eq_append_two {s : Multiset ℕ} {a b : ℕ}
    (hs : ∀ x ∈ s, a < x) (hba : b < a) :
    ((a ::ₘ b ::ₘ s).sort (· ≥ ·)) = s.sort (· ≥ ·) ++ [a, b] := by
  have heq : a ::ₘ b ::ₘ s = ((s.sort (· ≥ ·) ++ [a, b] : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.coe_add, Multiset.sort_eq, ← Multiset.cons_coe, ← Multiset.cons_coe,
      Multiset.coe_nil, add_comm, cons_add, cons_add, zero_add]
  rw [heq]; refine mergeSort_eq_self (· ≥ ·) ?_
  rw [pairwise_append]
  refine ⟨pairwise_sort s _, pairwise_cons.mpr ⟨fun y hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; omega,
    pairwise_singleton _ _⟩, fun x hx y hy ↦ ?_⟩
  have hxs := hs x ((mem_sort _).mp hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> omega

private lemma sort_eq_append_three {s : Multiset ℕ} {a b c : ℕ}
    (hs : ∀ x ∈ s, a < x) (hba : b < a) (hcb : c < b) :
    ((a ::ₘ b ::ₘ c ::ₘ s).sort (· ≥ ·)) = s.sort (· ≥ ·) ++ [a, b, c] := by
  have heq : a ::ₘ b ::ₘ c ::ₘ s = ((s.sort (· ≥ ·) ++ [a, b, c] : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.coe_add, Multiset.sort_eq, ← Multiset.cons_coe, ← Multiset.cons_coe,
      ← Multiset.cons_coe, Multiset.coe_nil, add_comm, cons_add, cons_add, cons_add, zero_add]
  rw [heq]; refine mergeSort_eq_self (· ≥ ·) ?_
  rw [pairwise_append]
  refine ⟨pairwise_sort s _, pairwise_cons.mpr ⟨fun y hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> omega,
    pairwise_cons.mpr ⟨fun y hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; omega,
    pairwise_singleton _ _⟩⟩, fun x hx y hy ↦ ?_⟩
  have hxs := hs x ((mem_sort _).mp hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> omega

private lemma sort_eq_cons_tail {s : Multiset ℕ} {a : ℕ} (ha : ∀ x ∈ s, x ≤ a) :
    (a ::ₘ s).sort (· ≥ ·) = a :: s.sort (· ≥ ·) := by
  have heq : a ::ₘ s = ((a :: s.sort (· ≥ ·) : List ℕ) : Multiset ℕ) := by
    rw [← cons_coe, Multiset.sort_eq]
  rw [heq]; exact mergeSort_eq_self (· ≥ ·)
    (pairwise_cons.mpr ⟨fun x hx ↦ ha x ((mem_sort _).mp hx), pairwise_sort s _⟩)

private lemma sort_eq_list_of_pairwise {L : List ℕ} (hL : L.Pairwise (· ≥ ·)) :
    (L : Multiset ℕ).sort (· ≥ ·) = L := by
  simpa using mergeSort_eq_self (· ≥ ·) hL

private lemma card_eq_one_parts {n : ℕ} {p : n.Partition} (hk : p.parts.card = 1) :
    p.parts = {n} := by
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hk
  have hs := p.parts_sum
  rw [ha, sum_singleton] at hs
  rw [ha, hs]

private lemma erase_two_smallest_gt {n : ℕ} {p : n.Partition} (hp : p ∈ dOP n)
    (hk : 2 ≤ p.parts.card) :
    let k := p.parts.card
    let a := partAt p (k - 2)
    let b := partAt p (k - 1)
    b < a ∧ a ∈ p.parts ∧ b ∈ p.parts.erase a ∧
      (∀ x ∈ (p.parts.erase a).erase b, a < x) ∧
      ((p.parts.erase a).erase b).card = k - 2 ∧
      p.parts = a ::ₘ b ::ₘ (p.parts.erase a).erase b ∧
      ∀ i < k - 2, partAt p i ∈ (p.parts.erase a).erase b := by
  intro k a b
  have hk' : k = p.parts.card := rfl
  obtain ⟨hnd, _⟩ := mem_distinctOddPartitions_iff.mp hp
  have hba : b < a := partAt_strictAnti hnd (by omega) (by omega)
  have ha_mem : a ∈ p.parts := partAt_mem_parts (by omega)
  have hb_mem : b ∈ p.parts := partAt_mem_parts (by omega)
  have hb_er : b ∈ p.parts.erase a := (mem_erase_of_ne hba.ne).mpr hb_mem
  have hrec : p.parts = a ::ₘ b ::ₘ (p.parts.erase a).erase b := by
    rw [cons_erase hb_er, cons_erase ha_mem]
  have ha_not : a ∉ p.parts.erase a := by
    have h1 := hnd; rw [← cons_erase ha_mem] at h1; exact (nodup_cons.mp h1).1
  have hb_not : b ∉ (p.parts.erase a).erase b := by
    have h1 := hnd.erase a; rw [← cons_erase hb_er] at h1; exact (nodup_cons.mp h1).1
  refine ⟨hba, ha_mem, hb_er, fun x hx ↦ ?_, ?_, hrec, fun i hi ↦ ?_⟩
  · have hxm : x ∈ p.parts.erase a := mem_of_mem_erase hx
    have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hxm)
    have hxb : x ≠ b := fun h ↦ hb_not (h ▸ hx)
    have hxp : x ∈ p.parts := mem_of_mem_erase hxm
    obtain ⟨i, hi, rfl⟩ := (mem_parts_iff_exists_partAt p).mp hxp
    by_contra! hle
    have hik : k - 2 ≤ i := by
      by_contra! hlt; exact absurd (partAt_strictAnti hnd hlt (by omega)) (not_lt.mpr hle)
    have : i = k - 2 ∨ i = k - 1 := by omega
    rcases this with rfl | rfl
    · exact hxa rfl
    · exact hxb rfl
  · have hc1 := Multiset.card_erase_add_one ha_mem
    have hc2 := Multiset.card_erase_add_one hb_er
    have hc3 : ((p.parts.erase a).erase b).card + 1 = (p.parts.erase a).card := hc2
    have hc4 : (p.parts.erase a).card + 1 = p.parts.card := hc1
    omega
  · have hia : partAt p i ≠ a := (partAt_strictAnti hnd hi (by omega)).ne'
    have hib : partAt p i ≠ b := (partAt_strictAnti hnd (by omega) (by omega)).ne'
    exact (mem_erase_of_ne hib).mpr ((mem_erase_of_ne hia).mpr (partAt_mem_parts (by omega)))

private lemma partAt_eq_of_append_two {n : ℕ} {p : n.Partition} {s : Multiset ℕ} {a b : ℕ}
    (hp : p.parts = a ::ₘ b ::ₘ s) (hs : ∀ x ∈ s, a < x) (hba : b < a) :
    partAt p (s.card) = a ∧ partAt p (s.card + 1) = b ∧ p.parts.card = s.card + 2 ∧
      (3 ≤ p.parts.card → partAt p (s.card - 1) = (s.sort (· ≥ ·)).getD (s.card - 1) 0) := by
  have hsort : p.parts.sort (· ≥ ·) = s.sort (· ≥ ·) ++ [a, b] := by
    rw [hp]; exact sort_eq_append_two hs hba
  have hlen : (s.sort (· ≥ ·)).length = s.card := length_sort _
  have hcard : p.parts.card = s.card + 2 := by rw [hp, card_cons, card_cons]
  refine ⟨?_, ?_, hcard, fun h3 ↦ ?_⟩
  · rw [partAt_eq_getD_sort, hsort, getD_eq_getElem _ _ (by simp [hlen])]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  · rw [partAt_eq_getD_sort, hsort, getD_eq_getElem _ _ (by simp [hlen])]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  · rw [partAt_eq_getD_sort, hsort, getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_left (by omega), getD_eq_getElem _ _ (by omega)]

private lemma partAt_append_left {n : ℕ} {p : n.Partition} {s : Multiset ℕ} {a b : ℕ}
    (hp : p.parts = a ::ₘ b ::ₘ s) (hs : ∀ x ∈ s, a < x) (hba : b < a)
    {i : ℕ} (hi : i < s.card) :
    partAt p i = (s.sort (· ≥ ·)).getD i 0 := by
  have hsort : p.parts.sort (· ≥ ·) = s.sort (· ≥ ·) ++ [a, b] := by
    rw [hp]; exact sort_eq_append_two hs hba
  have hlen : (s.sort (· ≥ ·)).length = s.card := length_sort _
  rw [partAt_eq_getD_sort, hsort, getD_eq_getElem _ _ (by simp [hlen]; omega),
    List.getElem_append_left (by omega), getD_eq_getElem _ _ (by omega)]

private lemma partAt_last_eq_one {n : ℕ} {p : n.Partition} (hp : p ∈ doHasOneSet n) :
    partAt p (p.parts.card - 1) = 1 := by
  obtain ⟨hpQ, h1⟩ := mem_doHasOneSet.mp hp
  obtain ⟨hnd, _⟩ := mem_distinctOddPartitions_iff.mp hpQ
  obtain ⟨i, hi, hpi⟩ := (mem_parts_iff_exists_partAt p).mp h1
  have hkpos : 1 ≤ p.parts.card := by omega
  by_cases hik : i = p.parts.card - 1
  · rw [← hik, hpi]
  · have hlt := partAt_strictAnti hnd (by omega : i < p.parts.card - 1) (by omega)
    have hpos : 0 < partAt p (p.parts.card - 1) := partAt_pos_iff.mpr (by omega)
    omega

private lemma two_le_card_of_doHasOneSet {n : ℕ} (hn : 2 ≤ n) {p : n.Partition}
    (hp : p ∈ doHasOneSet n) : 2 ≤ p.parts.card := by
  obtain ⟨_, h1⟩ := mem_doHasOneSet.mp hp
  by_contra hlt; push Not at hlt
  have hne : p.parts ≠ 0 := fun h0 ↦ by simp [h0] at h1
  have hk1 : p.parts.card = 1 := by have := Multiset.card_pos.mpr hne; omega
  have hsing := card_eq_one_parts hk1
  rw [hsing, mem_singleton] at h1; omega

/-! ### Section 5.3.1 Combinatorial Maps $\varphi, \psi, \xi$ -/

private lemma phi_k1_spec {n : ℕ} (hn : 9 ≤ n) {p : n.Partition}
    (hp : p ∈ doNoOneSet n) (hk : p.parts.card = 1) :
    ∃ q : (n - 4).Partition, q.parts = {n - 4} ∧ q ∈ doSubFourGtTwoSet (n - 4) ∧
      q.parts.card = 1 := by
  obtain ⟨hpQ, h1n⟩ := mem_doNoOneSet.mp hp
  obtain ⟨_, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
  have hps : p.parts = {n} := card_eq_one_parts hk
  have hn_odd : Odd n := hodd n (hps ▸ mem_singleton.mpr rfl)
  obtain ⟨t, rfl⟩ := hn_odd
  let q : (2 * t + 1 - 4).Partition :=
    ⟨{2 * t + 1 - 4}, fun {x} hx ↦ by rw [mem_singleton.mp hx]; omega, by simp⟩
  refine ⟨q, rfl, mem_doSubFourGtTwoSet.mpr ⟨mem_distinctOddPartitions_iff.mpr
    ⟨nodup_singleton _, fun x hx ↦ by rw [mem_singleton.mp hx]; exact ⟨t - 2, by omega⟩⟩,
    fun h3 ↦ by simp [q] at h3⟩, by simp [q]⟩

private lemma phi_k2_spec {n : ℕ} {p : n.Partition} (hp : p ∈ doNoOneSet n)
    (hk : 2 ≤ p.parts.card) :
    let k := p.parts.card
    let a := partAt p (k - 2)
    let b := partAt p (k - 1)
    let s := (p.parts.erase a).erase b
    ∃ q : (n - 4).Partition, q.parts = (a - 2) ::ₘ (b - 2) ::ₘ s ∧
      q ∈ doSubFourGtTwoSet (n - 4) ∧ q.parts.card = k ∧
      (∀ x ∈ s, a - 2 < x) ∧ b - 2 < a - 2 ∧ 2 ≤ q.parts.card := by
  intro k a b s
  obtain ⟨hpQ, h1n⟩ := mem_doNoOneSet.mp hp
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
  obtain ⟨hba, ha_mem, hb_er, hs_gt, hs_card, hrec, _⟩ := erase_two_smallest_gt hpQ hk
  change b < a at hba; change a ∈ p.parts at ha_mem; change b ∈ p.parts.erase a at hb_er
  change ∀ x ∈ s, a < x at hs_gt; change s.card = k - 2 at hs_card
  change p.parts = a ::ₘ b ::ₘ s at hrec
  have hb_mem : b ∈ p.parts := mem_of_mem_erase hb_er
  have ha_odd : Odd a := hodd a ha_mem
  have hb_odd : Odd b := hodd b hb_mem
  have hb3 : 3 ≤ b := by
    obtain ⟨m, hm⟩ := hb_odd
    have hb1 : b ≠ 1 := fun h1 ↦ h1n (h1 ▸ hb_mem)
    omega
  have ha5 : 5 ≤ a := by obtain ⟨ma, hma⟩ := ha_odd; obtain ⟨mb, hmb⟩ := hb_odd; omega
  have hsum : a + b + s.sum = n := by
    have := congrArg Multiset.sum hrec
    rw [p.parts_sum, Multiset.sum_cons, Multiset.sum_cons] at this
    omega
  let q_parts : Multiset ℕ := (a - 2) ::ₘ (b - 2) ::ₘ s
  have hs_nodup : s.Nodup := (hnd.erase a).erase b
  have ha2_not : a - 2 ∉ s := fun hx ↦ by have := hs_gt _ hx; omega
  have hb2_not : b - 2 ∉ s := fun hx ↦ by have := hs_gt _ hx; omega
  have hnd_q : q_parts.Nodup :=
    nodup_cons.mpr ⟨by rw [Multiset.mem_cons]; push Not; exact ⟨by omega, ha2_not⟩,
      nodup_cons.mpr ⟨hb2_not, hs_nodup⟩⟩
  have hodd_q : ∀ x ∈ q_parts, Odd x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · obtain ⟨ma, hma⟩ := ha_odd; exact ⟨ma - 1, by omega⟩
    · rcases Multiset.mem_cons.mp hx' with rfl | hxs
      · obtain ⟨mb, hmb⟩ := hb_odd; exact ⟨mb - 1, by omega⟩
      · exact hodd x (mem_of_mem_erase (mem_of_mem_erase hxs))
  have hpos_q : ∀ {x : ℕ}, x ∈ q_parts → 0 < x := fun hx ↦ (hodd_q _ hx).pos
  let q : (n - 4).Partition :=
    ⟨q_parts, hpos_q, by
      dsimp only [q_parts]; rw [Multiset.sum_cons, Multiset.sum_cons]; omega⟩
  have hs_gt2 : ∀ x ∈ s, a - 2 < x := fun x hx ↦ by have := hs_gt x hx; omega
  have hba2 : b - 2 < a - 2 := by omega
  have hcard_q : q.parts.card = k := by
    change q_parts.card = k; dsimp only [q_parts]; rw [card_cons, card_cons, hs_card]; omega
  have hgt2 : 3 ≤ q.parts.card → 2 < partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2) :=
    fun hq3 ↦ by
      have ha_q : partAt q (q.parts.card - 2) = a - 2 := by
        have h := (partAt_eq_of_append_two (p := q) rfl hs_gt2 hba2).1
        rw [hcard_q, show k - 2 = s.card by omega]; exact h
      have hkm3_q : partAt q (q.parts.card - 3) = (s.sort (· ≥ ·)).getD (s.card - 1) 0 := by
        have h := (partAt_eq_of_append_two (p := q) rfl hs_gt2 hba2).2.2.2 hq3
        rw [hcard_q, show k - 3 = s.card - 1 by omega]; exact h
      have hkm3_p : partAt p (k - 3) = (s.sort (· ≥ ·)).getD (s.card - 1) 0 := by
        have h := (partAt_eq_of_append_two (p := p) hrec hs_gt hba).2.2.2 (by omega)
        rw [show k - 3 = s.card - 1 by omega]; exact h
      have h2 := two_le_partAt_sub hpQ (by omega : k - 3 < k - 2) (by omega)
      rw [ha_q, hkm3_q, ← hkm3_p]; dsimp only [a] at h2 ⊢; omega
  exact ⟨q, rfl,
    mem_doSubFourGtTwoSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd_q, hodd_q⟩, hgt2⟩,
    hcard_q, hs_gt2, hba2, by omega⟩

private lemma phi_inv_k1_spec {n : ℕ} (hn : 9 ≤ n) {q : (n - 4).Partition}
    (hq : q ∈ doSubFourGtTwoSet (n - 4)) (hk : q.parts.card = 1) :
    ∃ p : n.Partition, p.parts = {n} ∧ p ∈ doNoOneSet n ∧ p.parts.card = 1 := by
  obtain ⟨hqQ, _⟩ := mem_doSubFourGtTwoSet.mp hq
  obtain ⟨_, hodd⟩ := mem_distinctOddPartitions_iff.mp hqQ
  have hqs : q.parts = {n - 4} := card_eq_one_parts hk
  have hn4_odd : Odd (n - 4) := hodd (n - 4) (hqs ▸ mem_singleton.mpr rfl)
  obtain ⟨t, ht⟩ := hn4_odd
  have hn_odd : Odd n := ⟨t + 2, by omega⟩
  let p : n.Partition := ⟨{n}, fun {x} hx ↦ by rw [mem_singleton.mp hx]; omega, by simp⟩
  exact ⟨p, rfl, mem_doNoOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr
    ⟨nodup_singleton _, fun x hx ↦ by rw [mem_singleton.mp hx]; exact hn_odd⟩,
    by simp [p]; omega⟩, by simp [p]⟩

private lemma phi_inv_k2_spec {n : ℕ} {q : (n - 4).Partition}
    (hq : q ∈ doSubFourGtTwoSet (n - 4)) (hk : 2 ≤ q.parts.card) :
    let k := q.parts.card
    let a := partAt q (k - 2)
    let b := partAt q (k - 1)
    let s := (q.parts.erase a).erase b
    ∃ p : n.Partition, p.parts = (a + 2) ::ₘ (b + 2) ::ₘ s ∧
      p ∈ doNoOneSet n ∧ p.parts.card = k := by
  intro k a b s
  obtain ⟨hqQ, hgt2⟩ := mem_doSubFourGtTwoSet.mp hq
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hqQ
  obtain ⟨hba, ha_mem, hb_er, hs_gt, hs_card, hrec, _⟩ := erase_two_smallest_gt hqQ hk
  change b < a at hba; change a ∈ q.parts at ha_mem; change b ∈ q.parts.erase a at hb_er
  change ∀ x ∈ s, a < x at hs_gt; change s.card = k - 2 at hs_card
  change q.parts = a ::ₘ b ::ₘ s at hrec
  have hb_mem : b ∈ q.parts := mem_of_mem_erase hb_er
  have ha_odd : Odd a := hodd a ha_mem
  have hb_odd : Odd b := hodd b hb_mem
  have ha_not : a ∉ q.parts.erase a := by
    have h1 := hnd; rw [← cons_erase ha_mem] at h1; exact (nodup_cons.mp h1).1
  have hb_not : b ∉ s := by
    have h1 := hnd.erase a; rw [← cons_erase hb_er] at h1; exact (nodup_cons.mp h1).1
  have hs_gt2 : ∀ x ∈ s, a + 2 < x := fun x hx ↦ by
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hs0 : s.card = 0 := by omega
      rw [Multiset.card_eq_zero.mp hs0] at hx
      exact Multiset.notMem_zero x hx
    have hq3 := hgt2 hk3
    obtain ⟨i, hi, rfl⟩ :=
      (mem_parts_iff_exists_partAt q).mp (mem_of_mem_erase (mem_of_mem_erase hx))
    have hi_le : i ≤ k - 3 := by
      by_contra hlt; push Not at hlt
      have : i = k - 2 ∨ i = k - 1 := by omega
      rcases this with h2 | h1
      · rw [h2] at hx; exact ha_not (mem_of_mem_erase (b := b) hx)
      · rw [h1] at hx; exact hb_not hx
    have hle := partAt_anti q hi_le
    have hq3' : 2 < partAt q (k - 3) - a := hq3
    have hx_odd : Odd (partAt q (k - 3)) := hodd _ (partAt_mem_parts (by omega))
    omega
  have hs_nodup : s.Nodup := (hnd.erase a).erase b
  have ha2_not : a + 2 ∉ s := fun hx ↦ by have := hs_gt2 _ hx; omega
  have hb2_not : b + 2 ∉ s := fun hx ↦ by have := hs_gt2 _ hx; omega
  let p_parts : Multiset ℕ := (a + 2) ::ₘ (b + 2) ::ₘ s
  have hnd_p : p_parts.Nodup :=
    nodup_cons.mpr ⟨by rw [Multiset.mem_cons]; push Not; exact ⟨by omega, ha2_not⟩,
      nodup_cons.mpr ⟨hb2_not, hs_nodup⟩⟩
  have hodd_p : ∀ x ∈ p_parts, Odd x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · obtain ⟨ma, hma⟩ := ha_odd; exact ⟨ma + 1, by omega⟩
    · rcases Multiset.mem_cons.mp hx' with rfl | hxs
      · obtain ⟨mb, hmb⟩ := hb_odd; exact ⟨mb + 1, by omega⟩
      · exact hodd x (mem_of_mem_erase (mem_of_mem_erase hxs))
  have hsum_n4 : a + b + s.sum = n - 4 := by
    have := congrArg Multiset.sum hrec
    rw [q.parts_sum, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  have h4n : 4 ≤ n := by
    by_contra hlt; have h0 : n - 4 = 0 := by omega
    have hq0 : q.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := q.parts_pos hx; have := le_sum_of_mem hx; rw [q.parts_sum] at this; omega
    rw [hq0] at hk; simp at hk
  have hsum : p_parts.sum = n := by
    dsimp only [p_parts]; rw [Multiset.sum_cons, Multiset.sum_cons]; omega
  let p : n.Partition := ⟨p_parts, fun {x} hx ↦ (hodd_p x hx).pos, hsum⟩
  have h1n : 1 ∉ p.parts := fun h1 ↦ by
    rcases Multiset.mem_cons.mp h1 with h | h1'
    · omega
    · rcases Multiset.mem_cons.mp h1' with h | hs1
      · have := q.parts_pos hb_mem; omega
      · have := hs_gt _ hs1; have := q.parts_pos ha_mem; omega
  exact ⟨p, rfl, mem_doNoOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd_p, hodd_p⟩, h1n⟩, by
    change p_parts.card = k; dsimp only [p_parts]; rw [card_cons, card_cons, hs_card]; omega⟩

/-- Length-preserving bijection $\varphi$ from partitions in $\mathcal{Q}_o(n)$ without `1` to
`doSubFourGtTwoSet (n - 4)` for `9 ≤ n`. -/
noncomputable def phiCombPhi {n : ℕ} (hn : 9 ≤ n) : doNoOneSet n ≃ doSubFourGtTwoSet (n - 4) where
  toFun p :=
    if hk : p.1.parts.card = 1 then
      ⟨(phi_k1_spec hn p.2 hk).choose, (phi_k1_spec hn p.2 hk).choose_spec.2.1⟩
    else
      have hk2 : 2 ≤ p.1.parts.card := by
        have hpos : p.1.parts ≠ 0 := fun h0 ↦ by
          have := p.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        have := Multiset.card_pos.mpr hpos; omega
      ⟨(phi_k2_spec p.2 hk2).choose, (phi_k2_spec p.2 hk2).choose_spec.2.1⟩
  invFun q :=
    if hk : q.1.parts.card = 1 then
      ⟨(phi_inv_k1_spec hn q.2 hk).choose, (phi_inv_k1_spec hn q.2 hk).choose_spec.2.1⟩
    else
      have hk2 : 2 ≤ q.1.parts.card := by
        have hpos : q.1.parts ≠ 0 := fun h0 ↦ by
          have := q.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        have := Multiset.card_pos.mpr hpos; omega
      ⟨(phi_inv_k2_spec q.2 hk2).choose, (phi_inv_k2_spec q.2 hk2).choose_spec.2.1⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    dsimp only
    by_cases hk : p.1.parts.card = 1
    · rw [dite_eq_left_of_eq_true (eq_true hk)]
      have hsp1 := (phi_k1_spec hn p.2 hk).choose_spec
      set q : doSubFourGtTwoSet (n - 4) := ⟨(phi_k1_spec hn p.2 hk).choose, hsp1.2.1⟩
      have hcard1 : q.1.parts.card = 1 := hsp1.2.2
      rw [dite_eq_left_of_eq_true (eq_true hcard1)]
      exact (phi_inv_k1_spec hn q.2 hcard1).choose_spec.1.trans (card_eq_one_parts hk).symm
    · have hk2 : 2 ≤ p.1.parts.card := by
        have hpos : p.1.parts ≠ 0 := fun h0 ↦ by
          have := p.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        have := Multiset.card_pos.mpr hpos; omega
      rw [dite_eq_right_of_eq_false (eq_false hk)]
      set q := (phi_k2_spec p.2 hk2).choose
      have hsp := (phi_k2_spec p.2 hk2).choose_spec
      have hq_mem : q ∈ doSubFourGtTwoSet (n - 4) := hsp.2.1
      have hcard_q : q.parts.card = p.1.parts.card := hsp.2.2.1
      have hnq1 : q.parts.card ≠ 1 := by omega
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnq1)]
      have hsp2 := (phi_inv_k2_spec hq_mem (by omega)).choose_spec
      rw [hsp2.1]
      set k := p.1.parts.card
      set a := partAt p.1 (k - 2); set b := partAt p.1 (k - 1)
      set s := (p.1.parts.erase a).erase b
      obtain ⟨hpQ, _⟩ := mem_doNoOneSet.mp p.2
      obtain ⟨hba, ha_mem, hb_er, hs_gt, hs_card, hrec, _⟩ := erase_two_smallest_gt hpQ hk2
      have hqa : partAt q (q.parts.card - 2) = a - 2 := by
        rw [hcard_q, show k - 2 = s.card by change s.card = k - 2 at hs_card; omega]
        exact (partAt_eq_of_append_two (p := q) hsp.1 hsp.2.2.2.1 hsp.2.2.2.2.1).1
      have hqb : partAt q (q.parts.card - 1) = b - 2 := by
        rw [hcard_q, show k - 1 = s.card + 1 by change s.card = k - 2 at hs_card; omega]
        exact (partAt_eq_of_append_two (p := q) hsp.1 hsp.2.2.2.1 hsp.2.2.2.2.1).2.1
      have hqs : (q.parts.erase (partAt q (q.parts.card - 2))).erase
          (partAt q (q.parts.card - 1)) = s := by
        rw [hqa, hqb, hsp.1, erase_cons_head, erase_cons_head]
      have ha2 : 2 ≤ a := by
        obtain ⟨_, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
        have ha_mem' : a ∈ p.1.parts := ha_mem
        have ha1 : a ≠ 1 := fun h1 ↦ (mem_doNoOneSet.mp p.2).2 (h1 ▸ ha_mem')
        obtain ⟨ma, hma⟩ := hodd a ha_mem'; omega
      have hb2 : 2 ≤ b := by
        obtain ⟨_, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
        have hb_mem' : b ∈ p.1.parts := mem_of_mem_erase hb_er
        have hb1 : b ≠ 1 := fun h1 ↦ (mem_doNoOneSet.mp p.2).2 (h1 ▸ hb_mem')
        have hb' : b = partAt p.1 (k - 1) := rfl
        obtain ⟨mb, hmb⟩ := hodd b hb_mem'; omega
      rw [hqs, hqa, hqb, Nat.sub_add_cancel ha2, Nat.sub_add_cancel hb2, ← hrec]
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext
    dsimp only
    by_cases hk : q.1.parts.card = 1
    · rw [dite_eq_left_of_eq_true (eq_true hk)]
      have hsp1 := (phi_inv_k1_spec hn q.2 hk).choose_spec
      set p : doNoOneSet n := ⟨(phi_inv_k1_spec hn q.2 hk).choose, hsp1.2.1⟩
      have hcard1 : p.1.parts.card = 1 := hsp1.2.2
      rw [dite_eq_left_of_eq_true (eq_true hcard1)]
      exact (phi_k1_spec hn p.2 hcard1).choose_spec.1.trans (card_eq_one_parts hk).symm
    · have hk2 : 2 ≤ q.1.parts.card := by
        have hpos : q.1.parts ≠ 0 := fun h0 ↦ by
          have := q.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        have := Multiset.card_pos.mpr hpos; omega
      rw [dite_eq_right_of_eq_false (eq_false hk)]
      set p := (phi_inv_k2_spec q.2 hk2).choose
      have hsp := (phi_inv_k2_spec q.2 hk2).choose_spec
      have hp_mem : p ∈ doNoOneSet n := hsp.2.1
      have hcard_p : p.parts.card = q.1.parts.card := hsp.2.2
      have hnp1 : p.parts.card ≠ 1 := by omega
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnp1)]
      have hsp2 := (phi_k2_spec hp_mem (by omega)).choose_spec
      rw [hsp2.1]
      set k := q.1.parts.card
      set a := partAt q.1 (k - 2); set b := partAt q.1 (k - 1)
      set s := (q.1.parts.erase a).erase b
      obtain ⟨hqQ, hgt2⟩ := mem_doSubFourGtTwoSet.mp q.2
      obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hqQ
      obtain ⟨hba, ha_mem, hb_er, hs_gt, hs_card, hrec, _⟩ := erase_two_smallest_gt hqQ hk2
      have ha_not : a ∉ q.1.parts.erase a := by
        have h1 := hnd; rw [← cons_erase ha_mem] at h1; exact (nodup_cons.mp h1).1
      have hb_not : b ∉ s := by
        have h1 := hnd.erase a; rw [← cons_erase hb_er] at h1; exact (nodup_cons.mp h1).1
      have hs_gt2 : ∀ x ∈ s, a + 2 < x := fun x hx ↦ by
        have hk3 : 3 ≤ k := by
          by_contra hlt
          have hs0 : s.card = 0 := by change s.card = k - 2 at hs_card; omega
          rw [Multiset.card_eq_zero.mp hs0] at hx
          exact Multiset.notMem_zero x hx
        have hq3 := hgt2 hk3
        obtain ⟨i, hi, rfl⟩ :=
          (mem_parts_iff_exists_partAt q.1).mp (mem_of_mem_erase (mem_of_mem_erase hx))
        have hi_le : i ≤ k - 3 := by
          by_contra hlt; push Not at hlt
          have : i = k - 2 ∨ i = k - 1 := by omega
          rcases this with h2 | h1
          · rw [h2] at hx; exact ha_not (mem_of_mem_erase hx)
          · rw [h1] at hx; exact hb_not hx
        have hle := partAt_anti q.1 hi_le
        have hq3' : 2 < partAt q.1 (k - 3) - a := hq3
        have hx_odd : Odd (partAt q.1 (k - 3)) := hodd _ (partAt_mem_parts (by omega))
        omega
      have hpa : partAt p (p.parts.card - 2) = a + 2 := by
        rw [hcard_p, show k - 2 = s.card by change s.card = k - 2 at hs_card; omega]
        exact (partAt_eq_of_append_two (p := p) hsp.1 hs_gt2 (by omega)).1
      have hpb : partAt p (p.parts.card - 1) = b + 2 := by
        rw [hcard_p, show k - 1 = s.card + 1 by change s.card = k - 2 at hs_card; omega]
        exact (partAt_eq_of_append_two (p := p) hsp.1 hs_gt2 (by omega)).2.1
      have hps : (p.parts.erase (partAt p (p.parts.card - 2))).erase
          (partAt p (p.parts.card - 1)) = s := by
        rw [hpa, hpb, hsp.1, erase_cons_head, erase_cons_head]
      rw [hps, hpa, hpb, Nat.add_sub_cancel, Nat.add_sub_cancel, ← hrec]

/-- `phiCombPhi` preserves the number of parts. -/
theorem card_phiCombPhi {n : ℕ} (hn : 9 ≤ n) (p : doNoOneSet n) :
    (phiCombPhi hn p).1.parts.card = p.1.parts.card := by
  dsimp only [phiCombPhi, Equiv.coe_fn_mk]
  by_cases hk : p.1.parts.card = 1
  · rw [dite_eq_left_of_eq_true (eq_true hk), (phi_k1_spec hn p.2 hk).choose_spec.2.2, hk]
  · have hk2 : 2 ≤ p.1.parts.card := by
      have hpos : p.1.parts ≠ 0 := fun h0 ↦ by
        have := p.1.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
      have := Multiset.card_pos.mpr hpos; omega
    rw [dite_eq_right_of_eq_false (eq_false hk), (phi_k2_spec p.2 hk2).choose_spec.2.2.1]

/-- Bijection $\psi : \lambda \mapsto \lambda \setminus \{1\}$ from partitions in
$\mathcal{Q}_o(n)$ containing `1` to partitions in $\mathcal{Q}_o(n - 1)$ without `1`. -/
def phiCombPsi {n : ℕ} (hn : 1 ≤ n) : doHasOneSet n ≃ doNoOneSet (n - 1) where
  toFun p :=
    ⟨⟨p.1.parts.erase 1, fun hx ↦ p.1.parts_pos (mem_of_mem_erase hx), by
        have := congrArg Multiset.sum (cons_erase (mem_doHasOneSet.mp p.2).2)
        rw [Multiset.sum_cons, p.1.parts_sum] at this; omega⟩,
      by
        obtain ⟨hpQ, h1⟩ := mem_doHasOneSet.mp p.2
        obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
        have h := Multiset.nodup_cons.mp (cons_erase h1 ▸ hnd)
        exact mem_doNoOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr
          ⟨h.2, fun x hx ↦ hodd x (mem_of_mem_erase hx)⟩, h.1⟩⟩
  invFun q :=
    ⟨⟨1 ::ₘ q.1.parts, fun {x} hx ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | hxq
        · exact one_pos
        · exact q.1.parts_pos hxq,
      by rw [Multiset.sum_cons, q.1.parts_sum]; omega⟩,
      by
        obtain ⟨hqQ, h1n⟩ := mem_doNoOneSet.mp q.2
        obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hqQ
        exact mem_doHasOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr
          ⟨Multiset.nodup_cons.mpr ⟨h1n, hnd⟩, fun x hx ↦ by
            rcases Multiset.mem_cons.mp hx with rfl | hxq <;> [exact odd_one; exact hodd x hxq]⟩,
          mem_cons_self 1 _⟩⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact cons_erase (mem_doHasOneSet.mp p.2).2
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext
    exact erase_cons_head 1 q.1.parts

/-- `phiCombPsi` decreases the number of parts by `1`. -/
theorem card_phiCombPsi {n : ℕ} (hn : 1 ≤ n) (p : doHasOneSet n) :
    p.1.parts.card = (phiCombPsi hn p).1.parts.card + 1 := by
  change p.1.parts.card = (p.1.parts.erase 1).card + 1
  exact (Multiset.card_erase_add_one (mem_doHasOneSet.mp p.2).2).symm

private lemma xi_ge9_spec {n : ℕ} (hn : 9 ≤ n) {p : n.Partition} (hp : p ∈ doHasOneSet n)
    (ha9 : 9 ≤ partAt p (p.parts.card - 2)) :
    let k := p.parts.card
    let a := partAt p (k - 2)
    let r := (p.parts.erase a).erase 1
    let t := muT (a - 1)
    let b := muB (a - 1)
    ∃ q : (n - 1).Partition, q.parts = t ::ₘ b ::ₘ 1 ::ₘ r ∧
      q ∈ doHasOneSet (n - 1) ∧ q.parts.card = k + 1 ∧
      (∀ x ∈ r, t < x) ∧ b < t ∧ 1 < b ∧ t - b ≤ 4 ∧
      partAt q (q.parts.card - 3) = t ∧ partAt q (q.parts.card - 2) = b ∧
      t + b + 1 = a := by
  intro k a r t b
  obtain ⟨hpQ, h1⟩ := mem_doHasOneSet.mp hp
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
  have hk2 : 2 ≤ k := two_le_card_of_doHasOneSet (by omega) hp
  have hb1 : partAt p (k - 1) = 1 := partAt_last_eq_one hp
  obtain ⟨_, ha_mem, _, hr_gt, hr_card, hrec, _⟩ := erase_two_smallest_gt hpQ hk2
  change a ∈ p.parts at ha_mem
  change ∀ x ∈ (p.parts.erase a).erase (partAt p (k - 1)), a < x at hr_gt
  change ((p.parts.erase a).erase (partAt p (k - 1))).card = k - 2 at hr_card
  change p.parts = a ::ₘ partAt p (k - 1) ::ₘ (p.parts.erase a).erase (partAt p (k - 1)) at hrec
  rw [hb1] at hrec hr_gt hr_card
  change ∀ x ∈ r, a < x at hr_gt; change r.card = k - 2 at hr_card
  change p.parts = a ::ₘ 1 ::ₘ r at hrec
  have ha9' : 9 ≤ a := ha9
  have ha_odd : Odd a := hodd a ha_mem
  have ha_ev : Even (a - 1) := by obtain ⟨ma, hma⟩ := ha_odd; exact ⟨ma, by omega⟩
  have ha4 : 4 ≤ a - 1 := by omega
  obtain ⟨ht_o, hb_o, hb_pos, hbt, hsum_mu, hdiff⟩ := mu_props ha_ev ha4
  change Odd t at ht_o; change Odd b at hb_o; change 0 < b at hb_pos
  change b < t at hbt; change t + b = a - 1 at hsum_mu; change t - b ≤ 4 at hdiff
  have ht_lt : t < a := by omega
  have hb1' : 1 < b := by
    obtain ⟨mb, hmb⟩ := hb_o
    by_contra hle
    have : b = 1 := by omega
    omega
  have hr_gt_t : ∀ x ∈ r, t < x := fun x hx ↦ by have := hr_gt x hx; omega
  let q_parts : Multiset ℕ := t ::ₘ b ::ₘ 1 ::ₘ r
  have hr_nd : r.Nodup := (hnd.erase a).erase 1
  have ht_nr : t ∉ r := fun hx ↦ by have := hr_gt_t _ hx; omega
  have hb_nr : b ∉ r := fun hx ↦ by have := hr_gt_t _ hx; omega
  have h1_nr : 1 ∉ r := fun hx ↦ by have := hr_gt_t _ hx; omega
  have hnd_q : q_parts.Nodup := nodup_cons.mpr
    ⟨by rw [Multiset.mem_cons, Multiset.mem_cons, not_or, not_or]
        exact ⟨hbt.ne', by omega, ht_nr⟩,
     nodup_cons.mpr ⟨by rw [Multiset.mem_cons, not_or]; exact ⟨by omega, hb_nr⟩,
      nodup_cons.mpr ⟨h1_nr, hr_nd⟩⟩⟩
  have hodd_q : ∀ x ∈ q_parts, Odd x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx1
    · exact ht_o
    · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
      · exact hb_o
      · rcases Multiset.mem_cons.mp hx2 with rfl | hxr
        · exact odd_one
        · exact hodd x (mem_of_mem_erase (mem_of_mem_erase hxr))
  have hsum_q : q_parts.sum = n - 1 := by
    have hp_sum := congrArg Multiset.sum hrec
    rw [p.parts_sum, Multiset.sum_cons, Multiset.sum_cons] at hp_sum
    dsimp only [q_parts]
    rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons]; omega
  let q : (n - 1).Partition := ⟨q_parts, fun hx ↦ (hodd_q _ hx).pos, hsum_q⟩
  have hq_mem : q ∈ doHasOneSet (n - 1) :=
    mem_doHasOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd_q, hodd_q⟩,
      mem_cons_of_mem (mem_cons_of_mem (mem_cons_self 1 r))⟩
  have hq_card : q.parts.card = k + 1 := by
    change q_parts.card = k + 1; dsimp only [q_parts]
    rw [card_cons, card_cons, card_cons, hr_card]; omega
  have hsort_q : q.parts.sort (· ≥ ·) = r.sort (· ≥ ·) ++ [t, b, 1] :=
    sort_eq_append_three hr_gt_t hbt hb1'
  have hlen : (r.sort (· ≥ ·)).length = r.card := length_sort _
  have ht_at : partAt q (q.parts.card - 3) = t := by
    rw [partAt_eq_getD_sort, hsort_q, hq_card, getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_right (by omega)]
    have hidx : k + 1 - 3 - (r.sort (· ≥ ·)).length = 0 := by omega
    simp only [hidx]; rfl
  have hb_at : partAt q (q.parts.card - 2) = b := by
    rw [partAt_eq_getD_sort, hsort_q, hq_card, getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_right (by omega)]
    have hidx : k + 1 - 2 - (r.sort (· ≥ ·)).length = 1 := by omega
    simp only [hidx]; rfl
  exact ⟨q, rfl, hq_mem, hq_card, hr_gt_t, hbt, hb1', hdiff, ht_at, hb_at, by omega⟩

private lemma xi_ge4_lt9_spec {n : ℕ} (hn : 9 ≤ n) {p : n.Partition} (hp : p ∈ doHasOneSet n)
    (hk4 : 4 ≤ p.parts.card) (ha9 : partAt p (p.parts.card - 2) < 9) :
    let k := p.parts.card
    let lam0 := partAt p 0
    let a := partAt p (k - 2)
    let s := (p.parts.erase lam0).erase a
    ∃ q : (n - 1).Partition, q.parts = (lam0 + a - 1) ::ₘ s ∧
      q ∈ doHasOneSet (n - 1) ∧ q.parts.card = k - 1 ∧
      (∀ x ∈ s, x < lam0) ∧ partAt q 0 = lam0 + a - 1 ∧
      partAt q 1 = partAt p 1 ∧ 3 ≤ a ∧ (a = 3 ∨ a = 5 ∨ a = 7) ∧
      (k = 4 → a = 7 → 8 ≤ partAt q 0 - partAt q 1) := by
  intro k lam0 a s
  have hk' : k = p.parts.card := rfl
  obtain ⟨hpQ, h1⟩ := mem_doHasOneSet.mp hp
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
  have h1_last : partAt p (k - 1) = 1 := partAt_last_eq_one hp
  have ha_lt0 : a < lam0 := partAt_strictAnti hnd (by omega) (by omega)
  have h1_lta : 1 < a := by rw [← h1_last]; exact partAt_strictAnti hnd (by omega) (by omega)
  have h0_mem : lam0 ∈ p.parts := partAt_mem_parts (by omega)
  have ha_mem : a ∈ p.parts := partAt_mem_parts (by omega)
  have ha_odd : Odd a := hodd a ha_mem
  have ha9' : a < 9 := ha9
  have ha3 : 3 ≤ a := by obtain ⟨ma, hma⟩ := ha_odd; omega
  have ha_cases : a = 3 ∨ a = 5 ∨ a = 7 := by obtain ⟨ma, hma⟩ := ha_odd; omega
  have h0_odd : Odd lam0 := hodd lam0 h0_mem
  have ha_er0 : a ∈ p.parts.erase lam0 := (mem_erase_of_ne ha_lt0.ne).mpr ha_mem
  have h0_not : lam0 ∉ p.parts.erase lam0 := by
    have h1' := hnd; rw [← cons_erase h0_mem] at h1'; exact (nodup_cons.mp h1').1
  have hs_lt : ∀ x ∈ s, x < lam0 := fun x hx ↦ by
    have hxm : x ∈ p.parts.erase lam0 := mem_of_mem_erase hx
    have hxp : x ∈ p.parts := mem_of_mem_erase hxm
    have hx_ne : x ≠ lam0 := fun h ↦ h0_not (h ▸ hxm)
    obtain ⟨i, hi, rfl⟩ := (mem_parts_iff_exists_partAt p).mp hxp
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · exact absurd rfl hx_ne
    · exact partAt_strictAnti hnd hi0 hi
  have h1_s : 1 ∈ s :=
    (mem_erase_of_ne (by omega : (1 : ℕ) ≠ a)).mpr
      ((mem_erase_of_ne (by omega : (1 : ℕ) ≠ lam0)).mpr h1)
  have hrec : p.parts = lam0 ::ₘ a ::ₘ s := by rw [cons_erase ha_er0, cons_erase h0_mem]
  have hsum : (lam0 + a - 1) + s.sum = n - 1 := by
    have := congrArg Multiset.sum hrec
    rw [p.parts_sum, Multiset.sum_cons, Multiset.sum_cons] at this; omega
  let q_parts : Multiset ℕ := (lam0 + a - 1) ::ₘ s
  have hs_nd : s.Nodup := (hnd.erase lam0).erase a
  have hnd_q : q_parts.Nodup := nodup_cons.mpr ⟨fun hx ↦ by have := hs_lt _ hx; omega, hs_nd⟩
  have hodd_q : ∀ x ∈ q_parts, Odd x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hxs
    · obtain ⟨m0, hm0⟩ := h0_odd; obtain ⟨ma, hma⟩ := ha_odd; exact ⟨m0 + ma, by omega⟩
    · exact hodd x (mem_of_mem_erase (mem_of_mem_erase hxs))
  have hsum_q : q_parts.sum = n - 1 := by dsimp only [q_parts]; rw [Multiset.sum_cons]; exact hsum
  let q : (n - 1).Partition := ⟨q_parts, fun hx ↦ (hodd_q _ hx).pos, hsum_q⟩
  have hq_mem : q ∈ doHasOneSet (n - 1) :=
    mem_doHasOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd_q, hodd_q⟩, mem_cons_of_mem h1_s⟩
  have hq_card : q.parts.card = k - 1 := by
    have hc1 := Multiset.card_erase_add_one h0_mem
    have hc2 := Multiset.card_erase_add_one ha_er0
    have hsc : s.card + 1 = (p.parts.erase lam0).card := hc2
    have hqc : q.parts.card = s.card + 1 := card_cons _ s
    omega
  have hs_le_top : ∀ x ∈ s, x ≤ lam0 + a - 1 := fun x hx ↦ by have := hs_lt x hx; omega
  have hsort_q : q.parts.sort (· ≥ ·) = (lam0 + a - 1) :: s.sort (· ≥ ·) :=
    sort_eq_cons_tail hs_le_top
  have hq0 : partAt q 0 = lam0 + a - 1 := by rw [partAt_eq_getD_sort, hsort_q]; rfl
  have hp1_s : partAt p 1 ∈ s :=
    (mem_erase_of_ne (partAt_strictAnti hnd (by omega : 1 < k - 2) (by omega)).ne').mpr
      ((mem_erase_of_ne (partAt_strictAnti hnd (by omega : 0 < 1) (by omega)).ne).mpr
        (partAt_mem_parts (by omega)))
  have hs_le_p1 : ∀ x ∈ s, x ≤ partAt p 1 := fun x hx ↦ by
    have hxp : x ∈ p.parts := mem_of_mem_erase (mem_of_mem_erase hx)
    have hx_ne : x ≠ lam0 := fun h ↦ by have := hs_lt x hx; omega
    obtain ⟨i, hi, rfl⟩ := (mem_parts_iff_exists_partAt p).mp hxp
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · exact absurd rfl hx_ne
    · exact partAt_anti p (by omega)
  have hs_sort0 : (s.sort (· ≥ ·)).getD 0 0 = partAt p 1 := by
    rcases hL : s.sort (· ≥ ·) with _ | ⟨hd, tl⟩
    · exfalso
      have hs0 : s.card = 0 := by rw [← s.length_sort (· ≥ ·), hL]; rfl
      exact absurd h1_s (Multiset.card_eq_zero.mp hs0 ▸ Multiset.notMem_zero 1)
    · have hd_mem : hd ∈ s := (mem_sort _).mp (hL ▸ List.mem_cons_self)
      have hpw := (pairwise_cons.mp (hL ▸ pairwise_sort s (· ≥ ·))).1
      have hp1_mem : partAt p 1 ∈ hd :: tl := hL ▸ (mem_sort _).mpr hp1_s
      have hhd_ge : partAt p 1 ≤ hd := by
        rcases List.mem_cons.mp hp1_mem with rfl | htl
        · exact le_rfl
        · exact hpw _ htl
      have := hs_le_p1 hd hd_mem
      change hd = partAt p 1; omega
  have hq1 : partAt q 1 = partAt p 1 := by rw [partAt_eq_getD_sort, hsort_q]; exact hs_sort0
  refine ⟨q, rfl, hq_mem, hq_card, hs_lt, hq0, hq1, ha3, ha_cases, fun hk4' ha7 ↦ ?_⟩
  have h2 := two_le_partAt_sub hpQ (by omega : 0 < 1) (by omega)
  rw [hq0, hq1, ha7]; change 2 ≤ lam0 - partAt p 1 at h2; omega

private lemma xi_k3_parts {n : ℕ} (hn : 9 ≤ n) {p : n.Partition} (hp : p ∈ doHasOneSet n)
    (hk4 : ¬ 4 ≤ p.parts.card) (ha9 : partAt p (p.parts.card - 2) < 9) :
    p.parts.card = 3 ∧ Odd n ∧
      ((partAt p 1 = 7 ∧ 17 ≤ n ∧ p.parts = {n - 8, 7, 1}) ∨
       (partAt p 1 = 5 ∧ 13 ≤ n ∧ p.parts = {n - 6, 5, 1}) ∨
       (partAt p 1 = 3 ∧ p.parts = {n - 4, 3, 1})) := by
  obtain ⟨hpQ, h1⟩ := mem_doHasOneSet.mp hp
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hpQ
  have hk2 : 2 ≤ p.parts.card := two_le_card_of_doHasOneSet (by omega) hp
  have hk3 : p.parts.card = 3 := by
    by_contra hk3'
    have hk_eq2 : p.parts.card = 2 := by omega
    have h1_last : partAt p 1 = 1 := by
      have := partAt_last_eq_one hp; rwa [hk_eq2] at this
    have hev := erase_two_smallest_gt hpQ hk2
    have h0card : ((p.parts.erase (partAt p 0)).erase (partAt p 1)).card = 0 := by
      have := hev.2.2.2.2.1; rwa [hk_eq2] at this
    have h0nil : (p.parts.erase (partAt p 0)).erase (partAt p 1) = 0 :=
      Multiset.card_eq_zero.mp h0card
    have hrec : p.parts = partAt p 0 ::ₘ {1} := by
      have hr := hev.2.2.2.2.2.1
      rw [hk_eq2] at hr
      rw [show (2 - 2 : ℕ) = 0 from rfl, show (2 - 1 : ℕ) = 1 from rfl] at hr
      rw [h0nil] at hr; rw [h1_last] at hr; exact hr
    have hsum : partAt p 0 + 1 = n := by
      have hs := congrArg Multiset.sum hrec
      rw [p.parts_sum, Multiset.sum_cons, sum_singleton] at hs
      exact hs.symm
    have ha9' : partAt p 0 < 9 := by
      have hidx : p.parts.card - 2 = 0 := by omega
      have h' : partAt p (p.parts.card - 2) < 9 := ha9
      rwa [hidx] at h'
    have hn10 : partAt p 0 + 1 ≤ 9 := Nat.succ_le_of_lt ha9'
    have h9 : 9 ≤ n := hn
    have hcontra : partAt p 0 + 1 < 10 := Nat.lt_succ_of_le hn10
    have ha8 : partAt p 0 ≤ 7 := by
      have ha_odd : Odd (partAt p 0) := hodd _ (partAt_mem_parts (by omega))
      obtain ⟨m, hm⟩ := ha_odd; omega
    omega
  have h1_last : partAt p 2 = 1 := by
    have := partAt_last_eq_one hp; rwa [hk3] at this
  have ha_odd : Odd (partAt p 1) := hodd _ (partAt_mem_parts (by omega))
  have ha_gt1 : 1 < partAt p 1 := by
    rw [← h1_last]; exact partAt_strictAnti hnd (by omega) (by omega)
  have h0_gt : partAt p 1 < partAt p 0 := partAt_strictAnti hnd (by omega) (by omega)
  have hev := erase_two_smallest_gt hpQ hk2
  have h1c : ((p.parts.erase (partAt p 1)).erase (partAt p 2)).card = 1 := by
    have := hev.2.2.2.2.1; rwa [hk3] at this
  have h0_mem_er : partAt p 0 ∈ (p.parts.erase (partAt p 1)).erase (partAt p 2) := by
    have := hev.2.2.2.2.2.2 0 (by omega); rwa [hk3] at this
  have hsing : (p.parts.erase (partAt p 1)).erase (partAt p 2) = {partAt p 0} := by
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h1c
    have : partAt p 0 ∈ ({x} : Multiset ℕ) := hx ▸ h0_mem_er
    rw [mem_singleton.mp this, hx]
  have h0_eq : p.parts = partAt p 0 ::ₘ partAt p 1 ::ₘ {1} := by
    have hr := hev.2.2.2.2.2.1
    rw [hk3] at hr
    rw [show (3 - 2 : ℕ) = 1 from rfl, show (3 - 1 : ℕ) = 2 from rfl] at hr
    rw [hsing] at hr; rw [h1_last] at hr
    rw [hr, ← singleton_add (1 : ℕ), ← singleton_add (partAt p 1), ← singleton_add (partAt p 0)]
    simp only [← singleton_add]
    ac_rfl
  have hsum : partAt p 0 + partAt p 1 + 1 = n := by
    have := congrArg Multiset.sum h0_eq
    rw [p.parts_sum, Multiset.sum_cons, Multiset.sum_cons, sum_singleton] at this; omega
  have h0_odd : Odd (partAt p 0) := hodd _ (partAt_mem_parts (by omega))
  obtain ⟨m0, hm0⟩ := h0_odd
  obtain ⟨ma, hma⟩ := ha_odd
  have hn_odd : Odd n := ⟨m0 + ma + 1, by omega⟩
  have ha9' : partAt p 1 < 9 := by rwa [hk3] at ha9
  have ha1 : partAt p 1 = 3 ∨ partAt p 1 = 5 ∨ partAt p 1 = 7 := by omega
  refine ⟨hk3, hn_odd, ?_⟩
  rcases ha1 with ha | ha | ha
  · right; right; refine ⟨ha, ?_⟩
    have h0 : partAt p 0 = n - 4 := by omega
    rw [h0_eq, h0, ha]; simp [Multiset.insert_eq_cons]
  · right; left; refine ⟨ha, by omega, ?_⟩
    have h0 : partAt p 0 = n - 6 := by omega
    rw [h0_eq, h0, ha]; simp [Multiset.insert_eq_cons]
  · left; refine ⟨ha, by omega, ?_⟩
    have h0 : partAt p 0 = n - 8 := by omega
    rw [h0_eq, h0, ha]; simp [Multiset.insert_eq_cons]

private lemma xi_two_parts_spec {n : ℕ} (hn : 9 ≤ n) (hn_odd : Odd n) :
    ∃ q : (n - 1).Partition, q.parts = {n - 2, 1} ∧ q ∈ doHasOneSet (n - 1) ∧
      q.parts.card = 2 := by
  obtain ⟨t, rfl⟩ := hn_odd
  let q_parts : Multiset ℕ := ({2 * t + 1 - 2, 1} : Multiset ℕ)
  have hnd : q_parts.Nodup := by
    dsimp only [q_parts]; rw [Multiset.insert_eq_cons]
    exact nodup_cons.mpr ⟨by simp; omega, nodup_singleton _⟩
  have hodd : ∀ x ∈ q_parts, Odd x := fun x hx ↦ by
    dsimp only [q_parts] at hx; rw [Multiset.insert_eq_cons] at hx
    rcases Multiset.mem_cons.mp hx with rfl | h1
    · exact ⟨t - 1, by omega⟩
    · rw [mem_singleton.mp h1]; exact odd_one
  let q : (2 * t + 1 - 1).Partition :=
    ⟨q_parts, fun hx ↦ (hodd _ hx).pos, by simp [q_parts, Multiset.insert_eq_cons]; omega⟩
  exact ⟨q, rfl, mem_doHasOneSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd, hodd⟩,
    by simp [q, q_parts, Multiset.insert_eq_cons]⟩, by simp [q, q_parts, Multiset.insert_eq_cons]⟩

private lemma xi_mu1_spec {n : ℕ} (hn17 : 17 ≤ n) (hm4 : n % 4 = 1) :
    ∃ q : (n - 4).Partition, q.parts = phiMuParts (n - 5) + {1} ∧
      q ∈ doSubFourEqTwoSet (n - 4) ∧ q.parts.card = 3 := by
  have hev : Even (n - 5) := ⟨(n - 5) / 2, by omega⟩
  have h4 : 4 ≤ n - 5 := by omega
  obtain ⟨ht_o, hb_o, _, hbt, hsum_mu, hdiff⟩ := mu_props hev h4
  have hdiff2 : muT (n - 5) - muB (n - 5) = 2 := by
    obtain ⟨mt, hmt⟩ := ht_o; obtain ⟨mb, hmb⟩ := hb_o; omega
  have hb5 : 5 ≤ muB (n - 5) := by omega
  let q_parts : Multiset ℕ := muT (n - 5) ::ₘ muB (n - 5) ::ₘ {1}
  have hqp_eq : phiMuParts (n - 5) + {1} = q_parts := by
    rw [muP_cons, cons_add, singleton_add]
  have hnd : q_parts.Nodup := nodup_cons.mpr ⟨by simp; omega, nodup_cons.mpr
    ⟨by simp; omega, nodup_singleton _⟩⟩
  have hodd : ∀ x ∈ q_parts, Odd x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx1
    · exact ht_o
    · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
      · exact hb_o
      · rw [mem_singleton.mp hx2]; exact odd_one
  let q : (n - 4).Partition :=
    ⟨q_parts, fun hx ↦ (hodd _ hx).pos, by
      dsimp only [q_parts]; rw [Multiset.sum_cons, Multiset.sum_cons, sum_singleton]; omega⟩
  have hsort : q.parts.sort (· ≥ ·) = [muT (n - 5), muB (n - 5), 1] := by
    change q_parts.sort (· ≥ ·) = [muT (n - 5), muB (n - 5), 1]
    exact sort_eq_list_of_pairwise (by
      refine pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> omega,
      pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; omega,
      pairwise_singleton _ _⟩⟩)
  have hcard : q.parts.card = 3 := by change q_parts.card = 3; simp [q_parts]
  have h0 : partAt q 0 = muT (n - 5) := by rw [partAt_eq_getD_sort, hsort]; rfl
  have h1 : partAt q 1 = muB (n - 5) := by rw [partAt_eq_getD_sort, hsort]; rfl
  exact ⟨q, hqp_eq.symm, mem_doSubFourEqTwoSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd, hodd⟩,
    by omega, by rw [hcard]; change partAt q 0 - partAt q 1 = 2; rw [h0, h1, hdiff2]⟩, hcard⟩

private lemma xi_mu3_spec {n : ℕ} (hn17 : 17 ≤ n) (hm4 : n % 4 = 3) :
    ∃ q : (n - 4).Partition, q.parts = phiMuParts (n - 7) + {3} ∧
      q ∈ doSubFourEqTwoSet (n - 4) ∧ q.parts.card = 3 := by
  have hn19 : 19 ≤ n := by omega
  have hev : Even (n - 7) := ⟨(n - 7) / 2, by omega⟩
  have h4 : 4 ≤ n - 7 := by omega
  obtain ⟨ht_o, hb_o, _, hbt, hsum_mu, hdiff⟩ := mu_props hev h4
  have hdiff2 : muT (n - 7) - muB (n - 7) = 2 := by
    obtain ⟨mt, hmt⟩ := ht_o; obtain ⟨mb, hmb⟩ := hb_o; omega
  have hb5 : 5 ≤ muB (n - 7) := by omega
  let q_parts : Multiset ℕ := muT (n - 7) ::ₘ muB (n - 7) ::ₘ {3}
  have hqp_eq : phiMuParts (n - 7) + {3} = q_parts := by
    rw [muP_cons, cons_add, singleton_add]
  have hnd : q_parts.Nodup := nodup_cons.mpr ⟨by simp; omega, nodup_cons.mpr
    ⟨by simp; omega, nodup_singleton _⟩⟩
  have hodd : ∀ x ∈ q_parts, Odd x := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx1
    · exact ht_o
    · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
      · exact hb_o
      · rw [mem_singleton.mp hx2]; exact ⟨1, rfl⟩
  let q : (n - 4).Partition :=
    ⟨q_parts, fun hx ↦ (hodd _ hx).pos, by
      dsimp only [q_parts]; rw [Multiset.sum_cons, Multiset.sum_cons, sum_singleton]; omega⟩
  have hsort : q.parts.sort (· ≥ ·) = [muT (n - 7), muB (n - 7), 3] := by
    change q_parts.sort (· ≥ ·) = [muT (n - 7), muB (n - 7), 3]
    exact sort_eq_list_of_pairwise (by
      refine pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> omega,
      pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; omega,
      pairwise_singleton _ _⟩⟩)
  have hcard : q.parts.card = 3 := by change q_parts.card = 3; simp [q_parts]
  have h0 : partAt q 0 = muT (n - 7) := by rw [partAt_eq_getD_sort, hsort]; rfl
  have h1 : partAt q 1 = muB (n - 7) := by rw [partAt_eq_getD_sort, hsort]; rfl
  exact ⟨q, hqp_eq.symm, mem_doSubFourEqTwoSet.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd, hodd⟩,
    by omega, by rw [hcard]; change partAt q 0 - partAt q 1 = 2; rw [h0, h1, hdiff2]⟩, hcard⟩

/-- Injection $\xi$ from `doHasOneSet n` (`9 ≤ n`) into marked partitions of `doHasOneSet (n - 1)`
and `doSubFourEqTwoSet (n - 4)`. -/
noncomputable def phiCombXi {n : ℕ} (hn : 9 ≤ n) (p : doHasOneSet n) :
    (Σ q : doHasOneSet (n - 1), Fin q.1.parts.card) ⊕
      (Σ q : doSubFourEqTwoSet (n - 4), Fin q.1.parts.card) :=
  let k := p.1.parts.card
  let a := partAt p.1 (k - 2)
  if ha9 : 9 ≤ a then
    let q : doHasOneSet (n - 1) :=
      ⟨(xi_ge9_spec hn p.2 ha9).choose, (xi_ge9_spec hn p.2 ha9).choose_spec.2.1⟩
    Sum.inl ⟨q, ⟨k, by rw [(xi_ge9_spec hn p.2 ha9).choose_spec.2.2.1]; omega⟩⟩
  else if hk4 : 4 ≤ k then
    have ha9' : partAt p.1 (p.1.parts.card - 2) < 9 := not_le.mp ha9
    let q : doHasOneSet (n - 1) :=
      ⟨(xi_ge4_lt9_spec hn p.2 hk4 ha9').choose,
        (xi_ge4_lt9_spec hn p.2 hk4 ha9').choose_spec.2.1⟩
    let idx : ℕ := if a = 3 then 0 else if a = 5 then 1 else 2
    Sum.inl ⟨q, ⟨idx, by
      have hcard : q.1.parts.card = p.1.parts.card - 1 :=
        (xi_ge4_lt9_spec hn p.2 hk4 ha9').choose_spec.2.2.1
      have hk4' : 4 ≤ p.1.parts.card := hk4
      have hq3 : 3 ≤ q.1.parts.card := by omega
      have hidx2 : idx ≤ 2 := by dsimp only [idx]; split_ifs <;> omega
      omega⟩⟩
  else
    have hn_odd : Odd n := (xi_k3_parts hn p.2 hk4 (not_le.mp ha9)).2.1
    if ha7 : partAt p.1 1 = 7 then
      let q : doHasOneSet (n - 1) :=
        ⟨(xi_two_parts_spec hn hn_odd).choose, (xi_two_parts_spec hn hn_odd).choose_spec.2.1⟩
      Sum.inl ⟨q, ⟨0, by rw [(xi_two_parts_spec hn hn_odd).choose_spec.2.2]; omega⟩⟩
    else if ha5 : partAt p.1 1 = 5 then
      let q : doHasOneSet (n - 1) :=
        ⟨(xi_two_parts_spec hn hn_odd).choose, (xi_two_parts_spec hn hn_odd).choose_spec.2.1⟩
      Sum.inl ⟨q, ⟨1, by rw [(xi_two_parts_spec hn hn_odd).choose_spec.2.2]; omega⟩⟩
    else if hn15 : n ≤ 15 then
      let q : doHasOneSet (n - 1) :=
        ⟨(xi_two_parts_spec hn hn_odd).choose, (xi_two_parts_spec hn hn_odd).choose_spec.2.1⟩
      Sum.inl ⟨q, ⟨0, by rw [(xi_two_parts_spec hn hn_odd).choose_spec.2.2]; omega⟩⟩
    else if hm4 : n % 4 = 1 then
      let q : doSubFourEqTwoSet (n - 4) :=
        ⟨(xi_mu1_spec (by omega) hm4).choose, (xi_mu1_spec (by omega) hm4).choose_spec.2.1⟩
      Sum.inr ⟨q, ⟨2, by rw [(xi_mu1_spec (by omega) hm4).choose_spec.2.2]; omega⟩⟩
    else
      have hm3 : n % 4 = 3 := by obtain ⟨t, ht⟩ := hn_odd; omega
      let q : doSubFourEqTwoSet (n - 4) :=
        ⟨(xi_mu3_spec (by omega) hm3).choose, (xi_mu3_spec (by omega) hm3).choose_spec.2.1⟩
      Sum.inr ⟨q, ⟨2, by rw [(xi_mu3_spec (by omega) hm3).choose_spec.2.2]; omega⟩⟩

private lemma xi_preimage_char {n : ℕ} (hn : 9 ≤ n) (p : doHasOneSet n) :
    (9 ≤ partAt p.1 (p.1.parts.card - 2) ∧
      ∃ q idx, phiCombXi hn p = Sum.inl ⟨q, idx⟩ ∧ 3 ≤ q.1.parts.card ∧
        idx.1 = q.1.parts.card - 1 ∧
        (q.1.parts.card = 3 → partAt q.1 0 - partAt q.1 1 ≤ 4) ∧
        partAt q.1 (q.1.parts.card - 3) + partAt q.1 (q.1.parts.card - 2) + 1 =
          partAt p.1 (p.1.parts.card - 2) ∧
        q.1.parts = partAt q.1 (q.1.parts.card - 3) ::ₘ partAt q.1 (q.1.parts.card - 2) ::ₘ
          (p.1.parts.erase (partAt p.1 (p.1.parts.card - 2)))) ∨
    (partAt p.1 (p.1.parts.card - 2) < 9 ∧ 4 ≤ p.1.parts.card ∧
      ∃ q idx, phiCombXi hn p = Sum.inl ⟨q, idx⟩ ∧ 3 ≤ q.1.parts.card ∧
        ((idx.1 = 0 ∧ partAt p.1 (p.1.parts.card - 2) = 3) ∨
         (idx.1 = 1 ∧ partAt p.1 (p.1.parts.card - 2) = 5) ∨
         (idx.1 = 2 ∧ partAt p.1 (p.1.parts.card - 2) = 7)) ∧
        (q.1.parts.card = 3 → idx.1 = q.1.parts.card - 1 → 8 ≤ partAt q.1 0 - partAt q.1 1) ∧
        partAt q.1 0 = partAt p.1 0 + partAt p.1 (p.1.parts.card - 2) - 1 ∧
        q.1.parts = partAt q.1 0 ::ₘ
          ((p.1.parts.erase (partAt p.1 0)).erase (partAt p.1 (p.1.parts.card - 2)))) ∨
    (partAt p.1 (p.1.parts.card - 2) < 9 ∧ p.1.parts.card = 3 ∧ Odd n ∧
      ((∃ q idx, phiCombXi hn p = Sum.inl ⟨q, idx⟩ ∧ q.1.parts.card = 2 ∧
          ((idx.1 = 0 ∧ 17 ≤ n ∧ p.1.parts = {n - 8, 7, 1}) ∨
           (idx.1 = 1 ∧ p.1.parts = {n - 6, 5, 1}) ∨
           (idx.1 = 0 ∧ n ≤ 15 ∧ p.1.parts = {n - 4, 3, 1}))) ∨
       (∃ q idx, phiCombXi hn p = Sum.inr ⟨q, idx⟩ ∧ 17 ≤ n ∧ p.1.parts = {n - 4, 3, 1}))) := by
  by_cases ha9 : 9 ≤ partAt p.1 (p.1.parts.card - 2)
  · left
    have hsp := (xi_ge9_spec hn p.2 ha9).choose_spec
    let q : doHasOneSet (n - 1) := ⟨(xi_ge9_spec hn p.2 ha9).choose, hsp.2.1⟩
    have hqcard : q.1.parts.card = p.1.parts.card + 1 := hsp.2.2.1
    let idx : Fin q.1.parts.card := ⟨p.1.parts.card, by rw [hqcard]; omega⟩
    have hxi : phiCombXi hn p = Sum.inl ⟨q, idx⟩ := by
      dsimp only [phiCombXi]; rw [dite_eq_left_of_eq_true (eq_true ha9)]
    have hk2 := two_le_card_of_doHasOneSet (by omega) p.2
    have hrec_er : 1 ::ₘ ((p.1.parts.erase (partAt p.1 (p.1.parts.card - 2))).erase 1) =
        p.1.parts.erase (partAt p.1 (p.1.parts.card - 2)) := by
      have h1_mem := (mem_doHasOneSet.mp p.2).2
      have h1_ne : (1 : ℕ) ≠ partAt p.1 (p.1.parts.card - 2) := by omega
      exact cons_erase ((mem_erase_of_ne h1_ne).mpr h1_mem)
    refine ⟨ha9, q, idx, hxi, by omega, by change p.1.parts.card = q.1.parts.card - 1; omega,
      fun hq3 ↦ ?_,
      by rw [hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1]; exact hsp.2.2.2.2.2.2.2.2.2, ?_⟩
    · have h0' : q.1.parts.card - 3 = 0 := by omega
      have h1' : q.1.parts.card - 2 = 1 := by omega
      have hdiff := hsp.2.2.2.2.2.2.1
      have ht_eq : partAt q.1 (q.1.parts.card - 3) = muT (partAt p.1 (p.1.parts.card - 2) - 1) :=
        hsp.2.2.2.2.2.2.2.1
      have hb_eq : partAt q.1 (q.1.parts.card - 2) = muB (partAt p.1 (p.1.parts.card - 2) - 1) :=
        hsp.2.2.2.2.2.2.2.2.1
      rw [h0'] at ht_eq; rw [h1'] at hb_eq
      rw [ht_eq, hb_eq]; exact hdiff
    · rw [hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1]
      rw [hsp.1, hrec_er]
  · push Not at ha9; by_cases hk4 : 4 ≤ p.1.parts.card
    · right; left
      have hsp := (xi_ge4_lt9_spec hn p.2 hk4 ha9).choose_spec
      let q : doHasOneSet (n - 1) := ⟨(xi_ge4_lt9_spec hn p.2 hk4 ha9).choose, hsp.2.1⟩
      let idxN := if partAt p.1 (p.1.parts.card - 2) = 3 then 0
        else if partAt p.1 (p.1.parts.card - 2) = 5 then 1 else 2
      have hcard_q : q.1.parts.card = p.1.parts.card - 1 := hsp.2.2.1
      let idx : Fin q.1.parts.card := ⟨idxN, by dsimp only [idxN]; split_ifs <;> omega⟩
      have hxi : phiCombXi hn p = Sum.inl ⟨q, idx⟩ := by
        dsimp only [phiCombXi]
        rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr ha9)),
          dite_eq_left_of_eq_true (eq_true hk4)]
      refine ⟨ha9, hk4, q, idx, hxi, by omega, ?_, fun hq3 hidx ↦ ?_, hsp.2.2.2.2.1, ?_⟩
      · rcases hsp.2.2.2.2.2.2.2.1 with ha3 | ha5 | ha7
        · left; refine ⟨?_, ha3⟩; simp [idx, idxN, ha3]
        · right; left; refine ⟨?_, ha5⟩; simp [idx, idxN, ha5]
        · right; right; refine ⟨?_, ha7⟩; simp [idx, idxN, ha7]
      · have hidx' : idxN = idx.1 := rfl
        have hidx2 : idxN = 2 := by omega
        have ha7 : partAt p.1 (p.1.parts.card - 2) = 7 := by
          rcases hsp.2.2.2.2.2.2.2.1 with h | h | h
          · simp [idxN, h] at hidx2
          · simp [idxN, h] at hidx2
          · exact h
        exact hsp.2.2.2.2.2.2.2.2 (by omega) ha7
      · rw [hsp.2.2.2.2.1]; exact hsp.1
    · right; right
      obtain ⟨hk3, hn_odd, hcases⟩ := xi_k3_parts hn p.2 hk4 ha9
      refine ⟨ha9, hk3, hn_odd, ?_⟩
      rcases hcases with ⟨ha7, hn17, hp_parts⟩ | ⟨ha5, _, hp_parts⟩ | ⟨ha3, hp_parts⟩
      · left
        have hsp := (xi_two_parts_spec hn hn_odd).choose_spec
        let q : doHasOneSet (n - 1) := ⟨(xi_two_parts_spec hn hn_odd).choose, hsp.2.1⟩
        let idx : Fin q.1.parts.card := ⟨0, by rw [hsp.2.2]; omega⟩
        refine ⟨q, idx, ?_, hsp.2.2, Or.inl ⟨rfl, hn17, hp_parts⟩⟩
        dsimp only [phiCombXi]
        rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr ha9)),
          dite_eq_right_of_eq_false (eq_false hk4), dite_eq_left_of_eq_true (eq_true ha7)]
      · left
        have hsp := (xi_two_parts_spec hn hn_odd).choose_spec
        let q : doHasOneSet (n - 1) := ⟨(xi_two_parts_spec hn hn_odd).choose, hsp.2.1⟩
        let idx : Fin q.1.parts.card := ⟨1, by rw [hsp.2.2]; omega⟩
        have ha7 : partAt p.1 1 ≠ 7 := by omega
        refine ⟨q, idx, ?_, hsp.2.2, Or.inr (Or.inl ⟨rfl, hp_parts⟩)⟩
        dsimp only [phiCombXi]
        rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr ha9)),
          dite_eq_right_of_eq_false (eq_false hk4), dite_eq_right_of_eq_false (eq_false ha7),
          dite_eq_left_of_eq_true (eq_true ha5)]
      · have ha7 : partAt p.1 1 ≠ 7 := by omega
        have ha5 : partAt p.1 1 ≠ 5 := by omega
        by_cases hn15 : n ≤ 15
        · left
          have hsp := (xi_two_parts_spec hn hn_odd).choose_spec
          let q : doHasOneSet (n - 1) := ⟨(xi_two_parts_spec hn hn_odd).choose, hsp.2.1⟩
          let idx : Fin q.1.parts.card := ⟨0, by rw [hsp.2.2]; omega⟩
          refine ⟨q, idx, ?_, hsp.2.2, Or.inr (Or.inr ⟨rfl, hn15, hp_parts⟩)⟩
          dsimp only [phiCombXi]
          rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr ha9)),
            dite_eq_right_of_eq_false (eq_false hk4), dite_eq_right_of_eq_false (eq_false ha7),
            dite_eq_right_of_eq_false (eq_false ha5), dite_eq_left_of_eq_true (eq_true hn15)]
        · right; by_cases hm4 : n % 4 = 1
          · have hsp := (xi_mu1_spec (by omega) hm4).choose_spec
            let q : doSubFourEqTwoSet (n - 4) := ⟨(xi_mu1_spec (by omega) hm4).choose, hsp.2.1⟩
            let idx : Fin q.1.parts.card := ⟨2, by rw [hsp.2.2]; omega⟩
            refine ⟨q, idx, ?_, by omega, hp_parts⟩
            dsimp only [phiCombXi]
            rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr ha9)),
              dite_eq_right_of_eq_false (eq_false hk4), dite_eq_right_of_eq_false (eq_false ha7),
              dite_eq_right_of_eq_false (eq_false ha5), dite_eq_right_of_eq_false (eq_false hn15),
              dite_eq_left_of_eq_true (eq_true hm4)]
          · have hm3 : n % 4 = 3 := by obtain ⟨t, ht⟩ := hn_odd; omega
            have hsp := (xi_mu3_spec (by omega) hm3).choose_spec
            let q : doSubFourEqTwoSet (n - 4) := ⟨(xi_mu3_spec (by omega) hm3).choose, hsp.2.1⟩
            let idx : Fin q.1.parts.card := ⟨2, by rw [hsp.2.2]; omega⟩
            refine ⟨q, idx, ?_, by omega, hp_parts⟩
            dsimp only [phiCombXi]
            rw [dite_eq_right_of_eq_false (eq_false (not_le.mpr ha9)),
              dite_eq_right_of_eq_false (eq_false hk4), dite_eq_right_of_eq_false (eq_false ha7),
              dite_eq_right_of_eq_false (eq_false ha5), dite_eq_right_of_eq_false (eq_false hn15),
              dite_eq_right_of_eq_false (eq_false hm4)]

private lemma fin_val_eq_of_heq {n₁ n₂ : ℕ} (hn : n₁ = n₂) {i₁ : Fin n₁} {i₂ : Fin n₂}
    (hi : HEq i₁ i₂) : i₁.1 = i₂.1 := by
  subst hn; exact congrArg Fin.val (eq_of_heq hi)

/-- `phiCombXi` is injective for all `9 ≤ n`. -/
theorem phiCombXi_injective {n : ℕ} (hn : 9 ≤ n) : Function.Injective (phiCombXi hn) := by
  intro p₁ p₂ heq
  apply Subtype.ext; apply Nat.Partition.ext
  have hc₁ := xi_preimage_char hn p₁
  have hc₂ := xi_preimage_char hn p₂
  rcases hc₁ with h1a | h1b | h1c <;> rcases hc₂ with h2a | h2b | h2c
  · obtain ⟨_, q₁, idx₁, hxi₁, _, _, _, ha1, hqp1⟩ := h1a
    obtain ⟨_, q₂, idx₂, hxi₂, _, _, _, ha2, hqp2⟩ := h2a
    rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
    have hq_sub : q₁ = q₂ := heq.1
    have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val hq_sub
    have ha_eq : partAt p₁.1 (p₁.1.parts.card - 2) = partAt p₂.1 (p₂.1.parts.card - 2) := by
      rw [← ha1, ← ha2, hq_eq]
    have ha_mem1 : partAt p₁.1 (p₁.1.parts.card - 2) ∈ p₁.1.parts :=
      partAt_mem_parts (by have := two_le_card_of_doHasOneSet (by omega) p₁.2; omega)
    have ha_mem2 : partAt p₂.1 (p₂.1.parts.card - 2) ∈ p₂.1.parts :=
      partAt_mem_parts (by have := two_le_card_of_doHasOneSet (by omega) p₂.2; omega)
    have her_eq : p₁.1.parts.erase (partAt p₁.1 (p₁.1.parts.card - 2)) =
        p₂.1.parts.erase (partAt p₂.1 (p₂.1.parts.card - 2)) := by
      have h1 : (q₁.1.parts.erase (partAt q₁.1 (q₁.1.parts.card - 3))).erase
            (partAt q₁.1 (q₁.1.parts.card - 2)) =
          (q₂.1.parts.erase (partAt q₂.1 (q₂.1.parts.card - 3))).erase
            (partAt q₂.1 (q₂.1.parts.card - 2)) := by rw [hq_eq]
      nth_rw 1 [hqp1] at h1
      rw [erase_cons_head, erase_cons_head] at h1
      nth_rw 1 [hqp2] at h1
      rw [erase_cons_head, erase_cons_head] at h1
      exact h1
    calc p₁.1.parts
        = partAt p₁.1 (p₁.1.parts.card - 2) ::ₘ
            p₁.1.parts.erase (partAt p₁.1 (p₁.1.parts.card - 2)) := (cons_erase ha_mem1).symm
      _ = partAt p₂.1 (p₂.1.parts.card - 2) ::ₘ
            p₂.1.parts.erase (partAt p₂.1 (p₂.1.parts.card - 2)) := by rw [her_eq, ha_eq]
      _ = p₂.1.parts := cons_erase ha_mem2
  · obtain ⟨_, q₁, idx₁, hxi₁, hq3_1, hidx1, hdiff1, _, _⟩ := h1a
    obtain ⟨_, _, q₂, idx₂, hxi₂, _, hcases2, hdiff2, _, _⟩ := h2b
    rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
    have hq_sub : q₁ = q₂ := heq.1
    have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val hq_sub
    have hidx_eq : idx₁.1 = idx₂.1 :=
      fin_val_eq_of_heq (congrArg (fun q : doHasOneSet (n - 1) ↦ q.1.parts.card) hq_sub) heq.2
    rcases hcases2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · omega
    · omega
    · have hqcard_eq : q₁.1.parts.card = q₂.1.parts.card := by rw [hq_eq]
      have hq3 : q₂.1.parts.card = 3 := by omega
      have ha := hdiff1 (by rw [hq_eq]; exact hq3)
      have hb := hdiff2 hq3 (by omega)
      have h0q : partAt q₁.1 0 = partAt q₂.1 0 := by rw [hq_eq]
      have h1q : partAt q₁.1 1 = partAt q₂.1 1 := by rw [hq_eq]
      omega
  · obtain ⟨_, q₁, idx₁, hxi₁, hq3_1, _, _, _, _⟩ := h1a
    obtain ⟨_, _, _, h1c'⟩ := h2c
    rcases h1c' with ⟨q₂, idx₂, hxi₂, hq2_2, _⟩ | ⟨q₂, idx₂, hxi₂, _⟩
    · rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
      have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val heq.1
      rw [hq_eq, hq2_2] at hq3_1; omega
    · rw [hxi₁, hxi₂] at heq; cases heq
  · obtain ⟨_, _, q₁, idx₁, hxi₁, _, hcases1, hdiff1, _, _⟩ := h1b
    obtain ⟨_, q₂, idx₂, hxi₂, hq3_2, hidx2, hdiff2, _, _⟩ := h2a
    rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
    have hq_sub : q₁ = q₂ := heq.1
    have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val hq_sub
    have hidx_eq : idx₁.1 = idx₂.1 :=
      fin_val_eq_of_heq (congrArg (fun q : doHasOneSet (n - 1) ↦ q.1.parts.card) hq_sub) heq.2
    rcases hcases1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · omega
    · omega
    · have hqcard_eq : q₁.1.parts.card = q₂.1.parts.card := by rw [hq_eq]
      have hq3 : q₁.1.parts.card = 3 := by omega
      have ha := hdiff2 (by rw [← hq_eq]; exact hq3)
      have hb := hdiff1 hq3 (by omega)
      have h0q : partAt q₁.1 0 = partAt q₂.1 0 := by rw [hq_eq]
      have h1q : partAt q₁.1 1 = partAt q₂.1 1 := by rw [hq_eq]
      omega
  · obtain ⟨_, hk1, q₁, idx₁, hxi₁, _, hcases1, _, h0_1, hqp1⟩ := h1b
    obtain ⟨_, hk2, q₂, idx₂, hxi₂, _, hcases2, _, h0_2, hqp2⟩ := h2b
    rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
    have hq_sub : q₁ = q₂ := heq.1
    have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val hq_sub
    have hidx_eq : idx₁.1 = idx₂.1 :=
      fin_val_eq_of_heq (congrArg (fun q : doHasOneSet (n - 1) ↦ q.1.parts.card) hq_sub) heq.2
    have ha_eq : partAt p₁.1 (p₁.1.parts.card - 2) = partAt p₂.1 (p₂.1.parts.card - 2) := by
      rcases hcases1 with ⟨hi1, ha1⟩ | ⟨hi1, ha1⟩ | ⟨hi1, ha1⟩ <;>
        rcases hcases2 with ⟨hi2, ha2⟩ | ⟨hi2, ha2⟩ | ⟨hi2, ha2⟩ <;> omega
    have hq0_eq : partAt q₁.1 0 = partAt q₂.1 0 := by rw [hq_eq]
    have hlam0_eq : partAt p₁.1 0 = partAt p₂.1 0 := by
      rw [h0_1, h0_2, ha_eq] at hq0_eq
      have : 3 ≤ partAt p₁.1 (p₁.1.parts.card - 2) := by
        rcases hcases1 with ⟨_, ha1⟩ | ⟨_, ha1⟩ | ⟨_, ha1⟩ <;> omega
      omega
    have her_eq : (p₁.1.parts.erase (partAt p₁.1 0)).erase (partAt p₁.1 (p₁.1.parts.card - 2)) =
        (p₂.1.parts.erase (partAt p₂.1 0)).erase (partAt p₂.1 (p₂.1.parts.card - 2)) := by
      have h1 : q₁.1.parts.erase (partAt q₁.1 0) = q₂.1.parts.erase (partAt q₂.1 0) := by
        rw [hq_eq]
      nth_rw 1 [hqp1] at h1; rw [erase_cons_head] at h1
      nth_rw 1 [hqp2] at h1; rw [erase_cons_head] at h1
      exact h1
    have hp1_nd := (mem_distinctOddPartitions_iff.mp (mem_doHasOneSet.mp p₁.2).1).1
    have hp2_nd := (mem_distinctOddPartitions_iff.mp (mem_doHasOneSet.mp p₂.2).1).1
    have hne1 : partAt p₁.1 (p₁.1.parts.card - 2) ≠ partAt p₁.1 0 :=
      (partAt_strictAnti hp1_nd (by omega) (by omega)).ne
    have hne2 : partAt p₂.1 (p₂.1.parts.card - 2) ≠ partAt p₂.1 0 :=
      (partAt_strictAnti hp2_nd (by omega) (by omega)).ne
    have hm1_0 : partAt p₁.1 0 ∈ p₁.1.parts := partAt_mem_parts (by omega)
    have hm1_a : partAt p₁.1 (p₁.1.parts.card - 2) ∈ p₁.1.parts.erase (partAt p₁.1 0) :=
      (mem_erase_of_ne hne1).mpr (partAt_mem_parts (by omega))
    have hm2_0 : partAt p₂.1 0 ∈ p₂.1.parts := partAt_mem_parts (by omega)
    have hm2_a : partAt p₂.1 (p₂.1.parts.card - 2) ∈ p₂.1.parts.erase (partAt p₂.1 0) :=
      (mem_erase_of_ne hne2).mpr (partAt_mem_parts (by omega))
    calc p₁.1.parts
        = partAt p₁.1 0 ::ₘ p₁.1.parts.erase (partAt p₁.1 0) := (cons_erase hm1_0).symm
      _ = partAt p₁.1 0 ::ₘ partAt p₁.1 (p₁.1.parts.card - 2) ::ₘ
            ((p₁.1.parts.erase (partAt p₁.1 0)).erase (partAt p₁.1 (p₁.1.parts.card - 2))) := by
          rw [cons_erase hm1_a]
      _ = partAt p₂.1 0 ::ₘ partAt p₂.1 (p₂.1.parts.card - 2) ::ₘ
            ((p₂.1.parts.erase (partAt p₂.1 0)).erase (partAt p₂.1 (p₂.1.parts.card - 2))) := by
          rw [her_eq, hlam0_eq, ha_eq]
      _ = partAt p₂.1 0 ::ₘ p₂.1.parts.erase (partAt p₂.1 0) := by rw [cons_erase hm2_a]
      _ = p₂.1.parts := cons_erase hm2_0
  · obtain ⟨_, _, q₁, idx₁, hxi₁, hq3_1, _⟩ := h1b
    obtain ⟨_, _, _, h2c'⟩ := h2c
    rcases h2c' with ⟨q₂, idx₂, hxi₂, hq2_2, _⟩ | ⟨q₂, idx₂, hxi₂, _⟩
    · rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
      have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val heq.1
      rw [hq_eq, hq2_2] at hq3_1; omega
    · rw [hxi₁, hxi₂] at heq; cases heq
  · obtain ⟨_, _, _, h1c'⟩ := h1c
    obtain ⟨_, q₂, idx₂, hxi₂, hq3_2, _⟩ := h2a
    rcases h1c' with ⟨q₁, idx₁, hxi₁, hq2_1, _⟩ | ⟨q₁, idx₁, hxi₁, _⟩
    · rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
      have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val heq.1
      rw [← hq_eq, hq2_1] at hq3_2; omega
    · rw [hxi₁, hxi₂] at heq; cases heq
  · obtain ⟨_, _, _, h1c'⟩ := h1c
    obtain ⟨_, _, q₂, idx₂, hxi₂, hq3_2, _⟩ := h2b
    rcases h1c' with ⟨q₁, idx₁, hxi₁, hq2_1, _⟩ | ⟨q₁, idx₁, hxi₁, _⟩
    · rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
      have hq_eq : q₁.1 = q₂.1 := congrArg Subtype.val heq.1
      rw [← hq_eq, hq2_1] at hq3_2; omega
    · rw [hxi₁, hxi₂] at heq; cases heq
  · obtain ⟨_, _, _, h1c'⟩ := h1c
    obtain ⟨_, _, _, h2c'⟩ := h2c
    rcases h1c' with ⟨q₁, idx₁, hxi₁, _, hcases1⟩ | ⟨q₁, idx₁, hxi₁, _, hp1⟩ <;>
      rcases h2c' with ⟨q₂, idx₂, hxi₂, _, hcases2⟩ | ⟨q₂, idx₂, hxi₂, _, hp2⟩
    · rw [hxi₁, hxi₂, Sum.inl.injEq, Sigma.ext_iff] at heq
      have hq_sub : q₁ = q₂ := heq.1
      have hidx_eq : idx₁.1 = idx₂.1 :=
        fin_val_eq_of_heq (congrArg (fun q : doHasOneSet (n - 1) ↦ q.1.parts.card) hq_sub) heq.2
      rcases hcases1 with ⟨hi1, h17_1, hp1⟩ | ⟨hi1, hp1⟩ | ⟨hi1, hn15_1, hp1⟩ <;>
        rcases hcases2 with ⟨hi2, h17_2, hp2⟩ | ⟨hi2, hp2⟩ | ⟨hi2, hn15_2, hp2⟩
      · rw [hp1, hp2]
      · omega
      · omega
      · omega
      · rw [hp1, hp2]
      · omega
      · omega
      · omega
      · rw [hp1, hp2]
    · rw [hxi₁, hxi₂] at heq; cases heq
    · rw [hxi₁, hxi₂] at heq; cases heq
    · rw [hp1, hp2]

/-- Combinatorial Beck-type inequality for distinct odd partitions: for `9 ≤ n`,
$\sum_{\lambda \in \mathcal{Q}_o(n)} \ell(\lambda) \le
\sum_{\lambda \in \mathcal{Q}_o(n - 1)} \ell(\lambda) +
\sum_{\lambda \in \mathcal{Q}_o(n - 4)} \ell(\lambda)$. -/
theorem sum_card_distinctOddPartitions_le {n : ℕ} (hn : 9 ≤ n) :
    (∑ p ∈ distinctOddPartitions n, p.parts.card) ≤
      (∑ p ∈ distinctOddPartitions (n - 1), p.parts.card) +
        (∑ p ∈ distinctOddPartitions (n - 4), p.parts.card) := by
  have hsplit_n : (∑ p ∈ distinctOddPartitions n, p.parts.card) =
      (∑ p ∈ doNoOneSet n, p.parts.card) + ∑ p ∈ doHasOneSet n, p.parts.card := by
    rw [doNoOneSet_def, doHasOneSet_def, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (distinctOddPartitions n) (fun p ↦ 1 ∈ p.parts)
      (fun p ↦ p.parts.card)).symm
  have hsplit_n1 : (∑ q ∈ distinctOddPartitions (n - 1), q.parts.card) =
      (∑ q ∈ doNoOneSet (n - 1), q.parts.card) + ∑ q ∈ doHasOneSet (n - 1), q.parts.card := by
    rw [doNoOneSet_def, doHasOneSet_def, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (distinctOddPartitions (n - 1))
      (fun q ↦ 1 ∈ q.parts) (fun q ↦ q.parts.card)).symm
  have hsplit_n4 : (∑ q ∈ distinctOddPartitions (n - 4), q.parts.card) =
      (∑ q ∈ doSubFourGtTwoSet (n - 4), q.parts.card) +
        ∑ q ∈ doSubFourEqTwoSet (n - 4), q.parts.card := by
    have hdisj : Disjoint (doSubFourGtTwoSet (n - 4)) (doSubFourEqTwoSet (n - 4)) := by
      rw [disjoint_left]; intro q hgt heq
      obtain ⟨_, h1⟩ := mem_doSubFourGtTwoSet.mp hgt
      obtain ⟨_, h2, h3⟩ := mem_doSubFourEqTwoSet.mp heq
      have := h1 h2; omega
    have hunion : doSubFourGtTwoSet (n - 4) ∪ doSubFourEqTwoSet (n - 4) ⊆
        distinctOddPartitions (n - 4) := by
      intro q hq; rcases Finset.mem_union.mp hq with h1 | h2
      · exact (mem_doSubFourGtTwoSet.mp h1).1
      · exact (mem_doSubFourEqTwoSet.mp h2).1
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset hunion |>.antisymm' (by
      refine Finset.sum_le_sum_of_subset fun q hq ↦ Finset.mem_union.mpr ?_
      by_cases h3 : 3 ≤ q.parts.card
      · by_cases h2 : partAt q (q.parts.card - 3) - partAt q (q.parts.card - 2) = 2
        · exact Or.inr (mem_doSubFourEqTwoSet.mpr ⟨hq, h3, h2⟩)
        · have hge2 := two_le_partAt_sub hq (by omega : q.parts.card - 3 < q.parts.card - 2)
            (by omega)
          exact Or.inl (mem_doSubFourGtTwoSet.mpr ⟨hq, fun _ ↦ by omega⟩)
      · exact Or.inl (mem_doSubFourGtTwoSet.mpr ⟨hq, fun h ↦ absurd h h3⟩))
  have hphi_eq : (∑ p ∈ doNoOneSet n, p.parts.card) =
      ∑ q ∈ doSubFourGtTwoSet (n - 4), q.parts.card := by
    rw [← sum_coe_sort (doNoOneSet n), ← sum_coe_sort (doSubFourGtTwoSet (n - 4))]
    exact Fintype.sum_equiv (phiCombPhi hn) _ _ fun p ↦ (card_phiCombPhi hn p).symm
  have hpsi_eq : (∑ p ∈ doHasOneSet n, p.parts.card) =
      (∑ q ∈ doNoOneSet (n - 1), q.parts.card) + (doHasOneSet n).card := by
    rw [← sum_coe_sort (doHasOneSet n), ← sum_coe_sort (doNoOneSet (n - 1))]
    have h1 : (∑ p : doHasOneSet n, p.1.parts.card) =
        ∑ p : doHasOneSet n, ((phiCombPsi (by omega : 1 ≤ n) p).1.parts.card + 1) :=
      sum_congr rfl fun p _ ↦ card_phiCombPsi (by omega) p
    rw [h1, sum_add_distrib, sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    congr 1; exact Fintype.sum_equiv (phiCombPsi (by omega : 1 ≤ n)) _ _ fun _ ↦ rfl
  have hxi_le : (doHasOneSet n).card ≤
      (∑ q ∈ doHasOneSet (n - 1), q.parts.card) +
        ∑ q ∈ doSubFourEqTwoSet (n - 4), q.parts.card := by
    have h1 := Fintype.card_le_of_injective _ (phiCombXi_injective hn)
    rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma] at h1
    simp only [Fintype.card_fin] at h1
    rwa [← sum_coe_sort (doHasOneSet (n - 1)) (fun q ↦ q.parts.card),
      ← sum_coe_sort (doSubFourEqTwoSet (n - 4)) (fun q ↦ q.parts.card)]
  omega

end Papers.arxiv_2202_03329
