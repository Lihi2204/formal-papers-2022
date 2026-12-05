module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort

/-!
# Bracket Combinatorics and Partition Recurrence

This module develops the pure enumerative and partition-theoretic engines underlying the bracket
summation notation $\langle \mathcal{H}^{\ell} \oplus \mathcal{E}^{m-\ell} \rangle_{m,h}^{k}$
and complexity remarks of Kniahnitskaya, Ortiz, Ramirez, Shultis, and Whitlatch (arXiv:2201.09111),
proved in Lean under standard Lean axioms.

* **Bracket multinomial sum (`monotonePairSum`)**: defines the sorted-tuple multinomial sum over
  nondecreasing nonnegative tuples $(a_1, \dots, a_\ell)$ and $(b_1, \dots, b_{m-\ell})$ summing to
  $k$, together with boundary evaluations (`monotonePairSum_of_neg`, `monotonePairSum_of_gt`,
  `monotonePairSum_ofNat`).
* **Sorted-tuple multinomial and subset-partition equivalences**: proves the single-block
  multinomial identity (`sum_multinomial_monotone_eq_sum_finAntidiagonal`) by identifying fibers
  over sorted tuples with `Multiset.countPerms`, deduces the explicit antidiagonal convolution
  formula (`monotonePairSum_eq_choose_mul_sum_antidiagonal`), the subset-partition equivalence
  (`monotonePairSum_eq_sum_powersetCard`), filtered partial-sum forms
  (`sum_filter_monotonePairSum_eq_sum_finAntidiagonal`), and the full binomial expansion
  (`sum_monotonePairSum_eq_sum_finAntidiagonal_prod_add`).
* **Fixed-length integer partition recurrence**: proves
  $p_m(k) = p_{m-1}(k - 1) + p_m(k - m)$ for `Nat.Partition.exactPartsCount` when $m, k \ge 1$
  (`exactPartsCount_recurrence`).

## Main declarations

* `Papers.arxiv_2201_09111.monotonePairFinset`,
  `Papers.arxiv_2201_09111.mem_monotonePairFinset`,
  `Papers.arxiv_2201_09111.monotonePairSum`, `Papers.arxiv_2201_09111.monotonePairSum_def`,
  `Papers.arxiv_2201_09111.monotonePairSum_of_neg`,
  `Papers.arxiv_2201_09111.monotonePairSum_of_gt`,
  `Papers.arxiv_2201_09111.monotonePairSum_ofNat`.
* `Papers.arxiv_2201_09111.sum_multinomial_monotone_eq_sum_finAntidiagonal`,
  `Papers.arxiv_2201_09111.sum_finAntidiagonal_prod_sdiff_eq`,
  `Papers.arxiv_2201_09111.monotonePairSum_eq_choose_mul_sum_antidiagonal`,
  `Papers.arxiv_2201_09111.monotonePairSum_eq_sum_powersetCard`,
  `Papers.arxiv_2201_09111.sum_filter_monotonePairSum_eq_sum_finAntidiagonal`,
  `Papers.arxiv_2201_09111.sum_monotonePairSum_eq_sum_finAntidiagonal_prod_add`.
* `Papers.arxiv_2201_09111.exactPartsCount_recurrence`.
* `Papers.arxiv_2201_09111.bracketComb_example_sanity`.

## Source correspondence

Source file: `main.tex` (`arXiv:2201.09111`):

* Section 2, Notation 2 (bracket notation $\langle \mathcal{H}^{\ell} \oplus
  \mathcal{E}^{m-\ell} \rangle_{m,h}^{k}$): `monotonePairFinset`, `monotonePairSum`,
  `monotonePairSum_def`, `monotonePairSum_of_neg`, `monotonePairSum_of_gt`,
  `monotonePairSum_ofNat`.
* Section 2,  (removing the nondecreasing ordering and combining with
  $\binom{m}{\ell}$ subtree choices): `sum_multinomial_monotone_eq_sum_finAntidiagonal`,
  `monotonePairSum_eq_choose_mul_sum_antidiagonal`, `monotonePairSum_eq_sum_powersetCard`,
  `sum_filter_monotonePairSum_eq_sum_finAntidiagonal`,
  `sum_monotonePairSum_eq_sum_finAntidiagonal_prod_add`.
* Section 2, Example 1 (numerical bracket values at $m = 2$, $h = 1$, $k = 3, 4$):
  `bracketComb_example_sanity`.
* Section 2, lines 551–552 (complexity remark partition recurrence $p(k, m) = p(k - 1, m - 1) +
  p(k - m, m)$): `exactPartsCount_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_09111

/-! ### Bracket summation definitions -/

/-- The finset of pairs `(a, b)` of monotone nonnegative tuples of lengths `l` and `m - l`,
bounded above by `n` coordinatewise, whose entries sum to `n`. -/
def monotonePairFinset (m l n : ℕ) : Finset ((Fin l → ℕ) × (Fin (m - l) → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin l ↦ Finset.range (n + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin (m - l) ↦ Finset.range (n + 1))).filter
    fun ab ↦ Monotone ab.1 ∧ Monotone ab.2 ∧ (∑ i, ab.1 i) + (∑ j, ab.2 j) = n

/-- Definitional unfolding of `monotonePairFinset`. -/
theorem monotonePairFinset_def (m l n : ℕ) :
    monotonePairFinset m l n =
      ((Fintype.piFinset fun _ : Fin l ↦ Finset.range (n + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin (m - l) ↦ Finset.range (n + 1))).filter
        fun ab ↦ Monotone ab.1 ∧ Monotone ab.2 ∧ (∑ i, ab.1 i) + (∑ j, ab.2 j) = n := rfl

/-- Membership characterization for `monotonePairFinset`. -/
@[simp, grind =]
theorem mem_monotonePairFinset {m l n : ℕ} {ab : (Fin l → ℕ) × (Fin (m - l) → ℕ)} :
    ab ∈ monotonePairFinset m l n ↔
      (∀ i, ab.1 i ≤ n) ∧ (∀ j, ab.2 j ≤ n) ∧
        Monotone ab.1 ∧ Monotone ab.2 ∧ (∑ i, ab.1 i) + (∑ j, ab.2 j) = n := by
  simp [monotonePairFinset_def, and_assoc]

/-- The sorted-tuple multinomial bracket sum for weight functions `H, E : ℤ → ℕ`, subtree count `m`,
selected first-block size `l`, and total monitor count `k : ℤ`. Returns `0` when `k < 0` or
`m < l`. -/
def monotonePairSum (H E : ℤ → ℕ) (m l : ℕ) (k : ℤ) : ℕ :=
  if k < 0 ∨ m < l then 0
  else
    let n := k.toNat
    ∑ ab ∈ monotonePairFinset m l n,
      m.choose l *
        Nat.multinomial (Finset.range (n + 1))
          (fun α ↦ (Finset.univ.filter (fun j ↦ ab.1 j = α)).card) *
        Nat.multinomial (Finset.range (n + 1))
          (fun β ↦ (Finset.univ.filter (fun j ↦ ab.2 j = β)).card) *
        (∏ i : Fin l, H (ab.1 i)) * (∏ j : Fin (m - l), E (ab.2 j))

/-- Definitional unfolding of `monotonePairSum`. -/
theorem monotonePairSum_def (H E : ℤ → ℕ) (m l : ℕ) (k : ℤ) :
    monotonePairSum H E m l k =
      if k < 0 ∨ m < l then 0
      else
        let n := k.toNat
        ∑ ab ∈ monotonePairFinset m l n,
          m.choose l *
            Nat.multinomial (Finset.range (n + 1))
              (fun α ↦ (Finset.univ.filter (fun j ↦ ab.1 j = α)).card) *
            Nat.multinomial (Finset.range (n + 1))
              (fun β ↦ (Finset.univ.filter (fun j ↦ ab.2 j = β)).card) *
            (∏ i : Fin l, H (ab.1 i)) * (∏ j : Fin (m - l), E (ab.2 j)) := rfl

/-- When the total index `k` is negative, `monotonePairSum` vanishes. -/
theorem monotonePairSum_of_neg (H E : ℤ → ℕ) (m l : ℕ) {k : ℤ} (hk : k < 0) :
    monotonePairSum H E m l k = 0 := by
  rw [monotonePairSum_def]
  simp [hk]

/-- When `m < l`, `monotonePairSum` vanishes. -/
theorem monotonePairSum_of_gt (H E : ℤ → ℕ) {m l : ℕ} (hl : m < l) (k : ℤ) :
    monotonePairSum H E m l k = 0 := by
  rw [monotonePairSum_def]
  simp [hl]

/-- Explicit evaluation of `monotonePairSum` at a nonnegative integer `(n : ℤ)`. -/
theorem monotonePairSum_ofNat (H E : ℤ → ℕ) (m l n : ℕ) :
    monotonePairSum H E m l n =
      ∑ ab ∈ monotonePairFinset m l n,
        m.choose l *
          Nat.multinomial (Finset.range (n + 1))
            (fun α ↦ (Finset.univ.filter (fun j ↦ ab.1 j = α)).card) *
          Nat.multinomial (Finset.range (n + 1))
            (fun β ↦ (Finset.univ.filter (fun j ↦ ab.2 j = β)).card) *
          (∏ i : Fin l, H (ab.1 i)) * (∏ j : Fin (m - l), E (ab.2 j)) := by
  rw [monotonePairSum_def]
  split_ifs with h
  · rcases h with hneg | hl
    · omega
    · simp [Nat.choose_eq_zero_of_lt hl]
  · simp [Int.toNat_natCast]

/-! ### Multiset fibers, sorting, and single-block multinomial theorem -/

private def tupleMultiset {r : ℕ} (c : Fin r → ℕ) : Multiset ℕ :=
  Finset.univ.val.map c

private lemma tupleMultiset_card {r : ℕ} (c : Fin r → ℕ) :
    (tupleMultiset c).card = r := by
  simp [tupleMultiset]

private lemma tupleMultiset_sum {r : ℕ} (c : Fin r → ℕ) :
    (tupleMultiset c).sum = ∑ i : Fin r, c i :=
  rfl

private lemma tupleMultiset_prod_map {r : ℕ} (c : Fin r → ℕ) (w : ℕ → ℕ) :
    ((tupleMultiset c).map w).prod = ∏ i : Fin r, w (c i) := by
  rw [tupleMultiset, Multiset.map_map]; rfl

private lemma tupleMultiset_count {r : ℕ} (c : Fin r → ℕ) (α : ℕ) :
    (tupleMultiset c).count α = (Finset.univ.filter fun j : Fin r ↦ c j = α).card := by
  rw [tupleMultiset, Multiset.count_map, ← Finset.filter_val]
  change (Finset.univ.filter fun j : Fin r ↦ α = c j).card = _
  congr 1; ext j; simp [eq_comm]

private lemma tupleMultiset_comp_cast {r₁ r₂ : ℕ} (h : r₁ = r₂) (d : Fin r₂ → ℕ) :
    tupleMultiset (d ∘ Fin.cast h) = tupleMultiset d := by
  refine Multiset.ext.mpr fun α ↦ ?_
  rw [tupleMultiset_count, tupleMultiset_count]
  exact Finset.card_equiv (Fin.castOrderIso h).toEquiv fun _ ↦ by simp

private lemma tupleMultiset_of_list_ofFn {r : ℕ} (c : Fin r → ℕ) :
    (List.ofFn c : Multiset ℕ) = tupleMultiset c := by
  have hfin : (List.finRange r : Multiset (Fin r)) = Finset.univ.val := by
    refine Multiset.ext.mpr fun j ↦ ?_
    have hnd₁ : (List.finRange r : Multiset (Fin r)).Nodup :=
      Multiset.coe_nodup.mpr (List.nodup_finRange r)
    have hnd₂ : (Finset.univ : Finset (Fin r)).val.Nodup := Finset.univ.nodup
    have hm₁ : j ∈ (List.finRange r : Multiset (Fin r)) :=
      Multiset.mem_coe.mpr (List.mem_finRange j)
    have hm₂ : j ∈ (Finset.univ : Finset (Fin r)).val := Finset.mem_univ j
    rw [Multiset.count_eq_one_of_mem hnd₁ hm₁, Multiset.count_eq_one_of_mem hnd₂ hm₂]
  rw [List.ofFn_eq_map, ← Multiset.map_coe, hfin]; rfl

private def sortedTuple (m : Multiset ℕ) {r : ℕ} (hm : m.card = r) : Fin r → ℕ :=
  fun i ↦ (m.sort (· ≤ ·))[i.1]'(by simp [Multiset.length_sort, hm])

private lemma sortedTuple_eq_of_eq {m₁ m₂ : Multiset ℕ} {r : ℕ}
    (hm₁ : m₁.card = r) (hm₂ : m₂.card = r) (h : m₁ = m₂) :
    sortedTuple m₁ hm₁ = sortedTuple m₂ hm₂ := by
  subst h; rfl

private lemma sortedTuple_monotone (m : Multiset ℕ) {r : ℕ} (hm : m.card = r) :
    Monotone (sortedTuple m hm) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort m (· ≤ ·)) i.1 j.1 _ _ hlt

private lemma list_ofFn_sortedTuple (m : Multiset ℕ) {r : ℕ} (hm : m.card = r) :
    List.ofFn (sortedTuple m hm) = m.sort (· ≤ ·) := by
  refine List.ext_getElem (by simp [hm]) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn]; rfl

private lemma tupleMultiset_sortedTuple (m : Multiset ℕ) {r : ℕ} (hm : m.card = r) :
    tupleMultiset (sortedTuple m hm) = m := by
  rw [← tupleMultiset_of_list_ofFn, list_ofFn_sortedTuple, Multiset.sort_eq]

private lemma sortedTuple_tupleMultiset_eq_self {r : ℕ} {a : Fin r → ℕ} (ha : Monotone a) :
    sortedTuple (tupleMultiset a) (tupleMultiset_card a) = a := by
  apply List.ofFn_injective
  rw [list_ofFn_sortedTuple]
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (Multiset.pairwise_sort _ _) (List.sortedLE_ofFn_iff.mpr ha).pairwise ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, tupleMultiset_of_list_ofFn]

private def fiberFinset (S : Finset ℕ) (r : ℕ) (m : Multiset ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ S).filter fun c ↦ tupleMultiset c = m

private def complOrderIso {r : ℕ} (I : Finset (Fin r)) :
    Fin (r - I.card) ≃o ↥(Finset.univ \ I) :=
  (Finset.univ \ I).orderIsoOfFin
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin])

private def joinOnSubset {r : ℕ} (a : ℕ) (I : Finset (Fin r))
    (d : Fin (r - I.card) → ℕ) : Fin r → ℕ :=
  fun j ↦ if hj : j ∈ I then a
    else d ((complOrderIso I).symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)

private lemma joinOnSubset_mem {r : ℕ} (a : ℕ) (I : Finset (Fin r))
    (d : Fin (r - I.card) → ℕ) {j : Fin r} (hj : j ∈ I) :
    joinOnSubset a I d j = a := by
  simp [joinOnSubset, hj]

private lemma joinOnSubset_notMem {r : ℕ} (a : ℕ) (I : Finset (Fin r))
    (d : Fin (r - I.card) → ℕ) {j : Fin r} (hj : j ∉ I) :
    joinOnSubset a I d j =
      d ((complOrderIso I).symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩) := by
  simp [joinOnSubset, hj]

private lemma tupleMultiset_joinOnSubset {r : ℕ} (a : ℕ) (I : Finset (Fin r))
    (d : Fin (r - I.card) → ℕ) :
    tupleMultiset (joinOnSubset a I d) = Multiset.replicate I.card a + tupleMultiset d := by
  classical
  refine Multiset.ext.mpr fun α ↦ ?_
  rw [Multiset.count_add, Multiset.count_replicate, tupleMultiset_count, tupleMultiset_count]
  have hsplit : Finset.univ.filter (fun j : Fin r ↦ joinOnSubset a I d j = α) =
      (I.filter (fun j : Fin r ↦ joinOnSubset a I d j = α)) ∪
        ((Finset.univ \ I).filter (fun j : Fin r ↦ joinOnSubset a I d j = α)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (I.filter (fun j : Fin r ↦ joinOnSubset a I d j = α))
      ((Finset.univ \ I).filter (fun j : Fin r ↦ joinOnSubset a I d j = α)) :=
    Finset.disjoint_filter_filter disjoint_sdiff_self_right
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have h1 : (I.filter (fun j : Fin r ↦ joinOnSubset a I d j = α)).card =
      if a = α then I.card else 0 := by
    have hfilt : I.filter (fun j : Fin r ↦ joinOnSubset a I d j = α) =
        I.filter (fun _ : Fin r ↦ a = α) :=
      Finset.filter_congr fun j hj ↦ by rw [joinOnSubset_mem a I d hj]
    rw [hfilt]; split_ifs with h <;> simp [h]
  have h2 : ((Finset.univ \ I).filter (fun j : Fin r ↦ joinOnSubset a I d j = α)).card =
      (Finset.univ.filter fun i : Fin (r - I.card) ↦ d i = α).card := by
    refine Finset.card_bij
      (fun j hj ↦ (complOrderIso I).symm ⟨j, (Finset.mem_filter.mp hj).1⟩)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter] at hj ⊢
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj.1).2
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [joinOnSubset_notMem a I d hjI] using hj.2
    · exact congrArg Subtype.val ((complOrderIso I).symm.injective hEq)
    · rw [Finset.mem_filter] at hi
      refine ⟨(complOrderIso I i).1, Finset.mem_filter.mpr ⟨(complOrderIso I i).2, ?_⟩, ?_⟩
      · have hei : (complOrderIso I i).1 ∉ I :=
          (Finset.mem_sdiff.mp (complOrderIso I i).2).2
        rw [joinOnSubset_notMem a I d hei]
        simpa [show (⟨(complOrderIso I i).1, (complOrderIso I i).2⟩ : ↥(Finset.univ \ I)) =
          complOrderIso I i from Subtype.ext rfl] using hi.2
      · simp
  rw [h1, h2]

private lemma card_fiberFinset (S : Finset ℕ) :
    ∀ (r : ℕ) (m : Multiset ℕ), m.card = r → (∀ x ∈ m, x ∈ S) →
      (fiberFinset S r m).card = m.countPerms := by
  classical
  refine Finset.induction_on S ?_ ?_
  · intro r m hm_card hm_mem
    have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
      Finset.notMem_empty x (hm_mem x hx)
    subst hm0; simp only [Multiset.card_zero] at hm_card; subst hm_card
    have hEq : fiberFinset ∅ 0 0 = {Fin.elim0} := by
      ext c; simp only [fiberFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun h ↦ by
        subst h; exact ⟨fun i ↦ i.elim0, Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
          obtain ⟨i, _, _⟩ := Multiset.mem_map.mp hx; exact i.elim0⟩⟩
    rw [hEq, Finset.card_singleton, Multiset.countPerms_zero]
  · intro a S ha ih r m hm_card hm_mem
    let k := m.count a
    let m' := m.filter (a ≠ ·)
    have hsplit_m : Multiset.replicate k a + m' = m := by
      rw [← Multiset.filter_eq m a]; exact Multiset.filter_add_not (a = ·) m
    have hcard_m : k + m'.card = r := by
      rw [← hm_card, ← hsplit_m, Multiset.card_add, Multiset.card_replicate]
    have hm'_card : m'.card = r - k := by omega
    have hm'_mem : ∀ x ∈ m', x ∈ S := fun x hx ↦ by
      rcases Multiset.mem_filter.mp hx with ⟨hxm, hax⟩
      exact (Finset.mem_insert.mp (hm_mem x hxm)).resolve_left hax.symm
    let P := (Finset.univ : Finset (Fin r)).powersetCard k ×ˢ fiberFinset S (r - k) m'
    have hbij : (fiberFinset (insert a S) r m).card = P.card := by
      symm
      refine Finset.card_bij
        (fun p hp ↦ joinOnSubset a p.1
          (p.2 ∘ Fin.cast (by
            have hpc : p.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
            rw [hpc])))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun c hc ↦ ?_)
      · rcases p with ⟨I, d⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hpc : I.card = k := (Finset.mem_powersetCard.mp hp1).2
        rw [fiberFinset, Finset.mem_filter, Fintype.mem_piFinset] at hp2 ⊢
        refine ⟨fun j ↦ ?_, ?_⟩
        · by_cases hj : j ∈ I
          · rw [joinOnSubset_mem a I _ hj]; exact Finset.mem_insert_self a S
          · rw [joinOnSubset_notMem a I _ hj]; exact Finset.mem_insert_of_mem (hp2.1 _)
        · rw [tupleMultiset_joinOnSubset, ← hsplit_m]
          refine congrArg₂ (· + ·) (by rw [hpc]) ?_
          exact (tupleMultiset_comp_cast _ d).trans hp2.2
      · rcases p₁ with ⟨I₁, d₁⟩; rcases p₂ with ⟨I₂, d₂⟩
        rcases Finset.mem_product.mp hp₁ with ⟨hI₁, hd₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hI₂, hd₂⟩
        have hc₁ : I₁.card = k := (Finset.mem_powersetCard.mp hI₁).2
        have hc₂ : I₂.card = k := (Finset.mem_powersetCard.mp hI₂).2
        rw [fiberFinset, Finset.mem_filter, Fintype.mem_piFinset] at hd₁ hd₂
        have hIeq : I₁ = I₂ := by
          ext j
          have hj₁ : joinOnSubset a I₁ (d₁ ∘ Fin.cast (by rw [hc₁])) j = a ↔ j ∈ I₁ := by
            refine ⟨fun h ↦ ?_, fun hj ↦ joinOnSubset_mem a I₁ _ hj⟩
            by_contra hj
            rw [joinOnSubset_notMem a I₁ _ hj] at h
            exact ha (h ▸ hd₁.1 _)
          have hj₂ : joinOnSubset a I₂ (d₂ ∘ Fin.cast (by rw [hc₂])) j = a ↔ j ∈ I₂ := by
            refine ⟨fun h ↦ ?_, fun hj ↦ joinOnSubset_mem a I₂ _ hj⟩
            by_contra hj
            rw [joinOnSubset_notMem a I₂ _ hj] at h
            exact ha (h ▸ hd₂.1 _)
          rw [← hj₁, ← hj₂, hEq]
        dsimp only at hEq; subst hIeq
        refine Prod.ext rfl (funext fun i ↦ ?_)
        have hi_mem : (complOrderIso I₁ (i.cast (by rw [hc₁]))).1 ∉ I₁ :=
          (Finset.mem_sdiff.mp (complOrderIso I₁ (i.cast (by rw [hc₁]))).2).2
        have heval := congrFun hEq (complOrderIso I₁ (i.cast (by rw [hc₁]))).1
        rw [joinOnSubset_notMem a I₁ _ hi_mem, joinOnSubset_notMem a I₁ _ hi_mem] at heval
        simpa [show (⟨(complOrderIso I₁ (i.cast (by rw [hc₁]))).1, _⟩ : ↥(Finset.univ \ I₁)) =
          complOrderIso I₁ (i.cast (by rw [hc₁])) from Subtype.ext rfl] using heval
      · rw [fiberFinset, Finset.mem_filter, Fintype.mem_piFinset] at hc
        let I : Finset (Fin r) := Finset.univ.filter fun j ↦ c j = a
        have hIcard : I.card = k := by rw [← tupleMultiset_count c a, hc.2]
        let d : Fin (r - k) → ℕ := fun i ↦ c (complOrderIso I (i.cast (by rw [hIcard]))).1
        have hd_mem : ∀ i, d i ∈ S := fun i ↦ by
          have hmem := hc.1 (complOrderIso I (i.cast (by rw [hIcard]))).1
          have hne : c (complOrderIso I (i.cast (by rw [hIcard]))).1 ≠ a := fun heq ↦
            (Finset.mem_sdiff.mp (complOrderIso I (i.cast (by rw [hIcard]))).2).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          exact (Finset.mem_insert.mp hmem).resolve_left hne
        have hc_eq : joinOnSubset a I (fun i ↦ c (complOrderIso I i).1) = c := by
          ext j
          by_cases hj : j ∈ I
          · rw [joinOnSubset_mem a I _ hj]; exact (Finset.mem_filter.mp hj).2.symm
          · rw [joinOnSubset_notMem a I _ hj]; simp
        have hd_eq : tupleMultiset d = m' := by
          let d' : Fin (r - I.card) → ℕ := fun i ↦ c (complOrderIso I i).1
          have hcomp : tupleMultiset d = tupleMultiset d' := by
            refine Multiset.ext.mpr fun α ↦ ?_
            rw [tupleMultiset_count, tupleMultiset_count]
            exact Finset.card_equiv (Fin.castOrderIso (by rw [hIcard])).toEquiv
              fun _ ↦ by simp [d, d']
          have hsum_d' : Multiset.replicate I.card a + tupleMultiset d' =
              Multiset.replicate k a + m' := by
            rw [← tupleMultiset_joinOnSubset, hc_eq, hc.2, hsplit_m]
          have hrep : Multiset.replicate I.card a = Multiset.replicate k a :=
            congrArg (fun n ↦ Multiset.replicate n a) hIcard
          rw [hrep] at hsum_d'
          exact hcomp.trans (add_left_cancel hsum_d')
        refine ⟨(I, d), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I,
          hIcard⟩, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hd_mem, hd_eq⟩⟩, ?_⟩
        have hd_cast : d ∘ Fin.cast (by rw [hIcard]) = fun i ↦ c (complOrderIso I i).1 := by
          ext i; simp [d]
        rw [hd_cast, hc_eq]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ih (r - k) m' hm'_card hm'_mem, ← hm_card, Multiset.countPerms_filter_ne a m]

/-- Single-Block Sorted-Tuple Multinomial Theorem: summing `multinomial * ∏ w (a i)` over all
nondecreasing `r`-tuples `a` summing to `p` equals the unrestricted sum of `∏ w (c i)` over
`Finset.finAntidiagonal r p`. -/
theorem sum_multinomial_monotone_eq_sum_finAntidiagonal (w : ℕ → ℕ) (r p : ℕ) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.range (p + 1)).filter
        (fun a ↦ Monotone a ∧ ∑ i, a i = p),
      Nat.multinomial (Finset.range (p + 1))
        (fun α ↦ (Finset.univ.filter (fun j ↦ a j = α)).card) *
        ∏ i : Fin r, w (a i) =
      ∑ c ∈ Finset.finAntidiagonal r p, ∏ i : Fin r, w (c i) := by
  let M : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (p + 1)).filter
      (fun a ↦ Monotone a ∧ ∑ i, a i = p)
  let canonSort : (Fin r → ℕ) → (Fin r → ℕ) :=
    fun c ↦ sortedTuple (tupleMultiset c) (tupleMultiset_card c)
  have hmaps : Set.MapsTo canonSort (Finset.finAntidiagonal r p) M := by
    intro c hc
    rw [Finset.mem_coe, Finset.mem_finAntidiagonal] at hc
    have hsum : ∑ i : Fin r, canonSort c i = p := by
      rw [← tupleMultiset_sum, tupleMultiset_sortedTuple, tupleMultiset_sum, hc]
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
      sortedTuple_monotone _ _, hsum⟩
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hprod : ∀ c ∈ Finset.finAntidiagonal r p,
      ∏ i : Fin r, w (c i) = ∏ i : Fin r, w (canonSort c i) := by
    intro c _
    rw [← tupleMultiset_prod_map, ← tupleMultiset_prod_map, tupleMultiset_sortedTuple]
  symm
  rw [Finset.sum_congr rfl hprod]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun c ↦ ∏ i : Fin r, w (canonSort c i))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_filter.mp ha
  have hfib_eq :
      (Finset.finAntidiagonal r p).filter (fun c ↦ canonSort c = a) =
        fiberFinset (Finset.range (p + 1)) r (tupleMultiset a) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_finAntidiagonal, fiberFinset, Fintype.mem_piFinset,
      Finset.mem_range]
    refine ⟨fun ⟨hcsum, hca⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le ?_, ?_⟩, fun ⟨_, hcm⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [← hcsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    · rw [← hca, tupleMultiset_sortedTuple]
    · rw [← tupleMultiset_sum, hcm, tupleMultiset_sum, ha'.2.2]
    · exact (sortedTuple_eq_of_eq _ _ hcm).trans (sortedTuple_tupleMultiset_eq_self ha'.2.1)
  have hcongr :
      ∑ c ∈ (Finset.finAntidiagonal r p).filter (fun c ↦ canonSort c = a),
        ∏ i : Fin r, w (canonSort c i) =
      ((Finset.finAntidiagonal r p).filter (fun c ↦ canonSort c = a)).card *
        ∏ i : Fin r, w (a i) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
  rw [hcongr, hfib_eq, card_fiberFinset (Finset.range (p + 1)) r (tupleMultiset a)
    (tupleMultiset_card a) (fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Fintype.mem_piFinset.mp ha'.1 i)]
  congr 1
  rw [Multiset.countPerms, ← Finsupp.multinomial_of_support_subset (s := Finset.range (p + 1))
    (fun x hx ↦ by
      rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply, Multiset.count_ne_zero] at hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Fintype.mem_piFinset.mp ha'.1 i)]
  exact Nat.multinomial_congr fun α _ ↦ by
    rw [Multiset.toFinsupp_apply, tupleMultiset_count]

/-! ### Subset-partition equivalence and convolution formulas -/

/-- Splitting `Fin m` along any `l`-element subset `I` equates the subset-product sum over
`Finset.finAntidiagonal m n` with the antidiagonal convolution of block sums of lengths `l` and
`m - l`. -/
theorem sum_finAntidiagonal_prod_sdiff_eq (H E : ℤ → ℕ) {m l : ℕ}
    {I : Finset (Fin m)} (hI : I.card = l) (n : ℕ) :
    ∑ c ∈ Finset.finAntidiagonal m n,
        (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)) =
      ∑ pq ∈ Finset.antidiagonal n,
        (∑ c₁ ∈ Finset.finAntidiagonal l pq.1, ∏ i : Fin l, H (c₁ i)) *
          (∑ c₂ ∈ Finset.finAntidiagonal (m - l) pq.2, ∏ j : Fin (m - l), E (c₂ j)) := by
  have hIc : (Finset.univ \ I : Finset (Fin m)).card = m - l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI]
  let e₁ := I.orderIsoOfFin hI
  let e₂ := (Finset.univ \ I).orderIsoOfFin hIc
  let splitSum : (Fin m → ℕ) → ℕ × ℕ := fun c ↦ (∑ j ∈ I, c j, ∑ j ∈ Finset.univ \ I, c j)
  have hmaps : Set.MapsTo splitSum (Finset.finAntidiagonal m n) (Finset.antidiagonal n) := by
    intro c hc
    rw [Finset.mem_coe, Finset.mem_finAntidiagonal] at hc
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    dsimp only [splitSum]
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ I), hc]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun c ↦ (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)))]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun c _ ↦ (fun i ↦ c (e₁ i).1, fun j ↦ c (e₂ j).1))
    (fun c hc ↦ ?_) (fun c₁ _ c₂ _ hEq ↦ ?_) (fun c₁₂ hc₁₂ ↦ ?_) (fun c _ ↦ ?_)
  · rw [Finset.mem_filter] at hc
    have h1 : ∑ i : Fin l, c (e₁ i).1 = ∑ j ∈ I, c j :=
      (Fintype.sum_equiv e₁.toEquiv (fun i ↦ c (e₁ i).1) (fun x : I ↦ c x.1) fun _ ↦ rfl).trans
        (Finset.sum_coe_sort I c)
    have h2 : ∑ j : Fin (m - l), c (e₂ j).1 = ∑ j ∈ Finset.univ \ I, c j :=
      (Fintype.sum_equiv e₂.toEquiv (fun j ↦ c (e₂ j).1) (fun x : ↥(Finset.univ \ I) ↦ c x.1)
        fun _ ↦ rfl).trans (Finset.sum_coe_sort (Finset.univ \ I) c)
    have hsp := congrArg Prod.fst hc.2
    have hsq := congrArg Prod.snd hc.2
    exact Finset.mem_product.mpr ⟨Finset.mem_finAntidiagonal.mpr (h1.trans hsp),
      Finset.mem_finAntidiagonal.mpr (h2.trans hsq)⟩
  · ext k
    by_cases hk : k ∈ I
    · have hc1 := congrFun (congrArg Prod.fst hEq) (e₁.symm ⟨k, hk⟩)
      simpa using hc1
    · have hk' : k ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      have hc2 := congrFun (congrArg Prod.snd hEq) (e₂.symm ⟨k, hk'⟩)
      simpa using hc2
  · rcases c₁₂ with ⟨c₁, c₂⟩
    rw [Finset.mem_product, Finset.mem_finAntidiagonal, Finset.mem_finAntidiagonal] at hc₁₂
    let c : Fin m → ℕ := fun k ↦
      if hk : k ∈ I then c₁ (e₁.symm ⟨k, hk⟩)
      else c₂ (e₂.symm ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    have hce1 : ∀ i, c (e₁ i).1 = c₁ i := fun i ↦ by
      have hi : (e₁ i).1 ∈ I := (e₁ i).2
      simp [c, hi]
    have hce2 : ∀ j, c (e₂ j).1 = c₂ j := fun j ↦ by
      have hj : (e₂ j).1 ∉ I := (Finset.mem_sdiff.mp (e₂ j).2).2
      simp [c, hj]
    have hsum1 : ∑ j ∈ I, c j = pq.1 := by
      rw [← Finset.sum_coe_sort I c]
      exact (Fintype.sum_equiv e₁.toEquiv (fun i ↦ c (e₁ i).1) (fun x : I ↦ c x.1)
        fun _ ↦ rfl).symm.trans ((Finset.sum_congr rfl fun i _ ↦ hce1 i).trans hc₁₂.1)
    have hsum2 : ∑ j ∈ Finset.univ \ I, c j = pq.2 := by
      rw [← Finset.sum_coe_sort (Finset.univ \ I) c]
      exact (Fintype.sum_equiv e₂.toEquiv (fun j ↦ c (e₂ j).1)
        (fun x : ↥(Finset.univ \ I) ↦ c x.1) fun _ ↦ rfl).symm.trans
        ((Finset.sum_congr rfl fun j _ ↦ hce2 j).trans hc₁₂.2)
    have hsum_tot : ∑ k : Fin m, c k = n := by
      rw [← Finset.sum_sdiff (Finset.subset_univ I), hsum1, hsum2, add_comm, hpq]
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr hsum_tot,
      Prod.ext hsum1 hsum2⟩, Prod.ext (funext hce1) (funext hce2)⟩
  · have hp1 : ∏ j ∈ I, H (c j) = ∏ i : Fin l, H (c (e₁ i).1) :=
      (Finset.prod_coe_sort I (fun j ↦ H (c j))).symm.trans
        (Fintype.prod_equiv e₁.toEquiv (fun i ↦ H (c (e₁ i).1))
          (fun x : I ↦ H (c x.1)) fun _ ↦ rfl).symm
    have hp2 : ∏ j ∈ Finset.univ \ I, E (c j) = ∏ j : Fin (m - l), E (c (e₂ j).1) :=
      (Finset.prod_coe_sort (Finset.univ \ I) (fun j ↦ E (c j))).symm.trans
        (Fintype.prod_equiv e₂.toEquiv (fun j ↦ E (c (e₂ j).1))
          (fun x : ↥(Finset.univ \ I) ↦ E (c x.1)) fun _ ↦ rfl).symm
    rw [hp1, hp2]

/-- Explicit antidiagonal convolution identity for `monotonePairSum`: for `l ≤ m`,
`monotonePairSum H E m l n` equals `m.choose l` times the convolution of unrestricted block sums
over `Finset.finAntidiagonal l` and `Finset.finAntidiagonal (m - l)`. -/
theorem monotonePairSum_eq_choose_mul_sum_antidiagonal (H E : ℤ → ℕ) {m l : ℕ}
    (hl : l ≤ m) (n : ℕ) :
    monotonePairSum H E m l n =
      m.choose l * ∑ pq ∈ Finset.antidiagonal n,
        (∑ c₁ ∈ Finset.finAntidiagonal l pq.1, ∏ i : Fin l, H (c₁ i)) *
          (∑ c₂ ∈ Finset.finAntidiagonal (m - l) pq.2, ∏ j : Fin (m - l), E (c₂ j)) := by
  rw [monotonePairSum_def]
  have hcond : ¬ ((n : ℤ) < 0 ∨ m < l) := by omega
  simp only [hcond, ↓reduceIte, Int.toNat_natCast]
  let block (r p : ℕ) : Finset (Fin r → ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (p + 1)).filter
      (fun a ↦ Monotone a ∧ ∑ i, a i = p)
  let sumPair : (Fin l → ℕ) × (Fin (m - l) → ℕ) → ℕ × ℕ :=
    fun ab ↦ (∑ i, ab.1 i, ∑ j, ab.2 j)
  have hmaps : Set.MapsTo sumPair (monotonePairFinset m l n) (Finset.antidiagonal n) := by
    intro ab hab
    rw [Finset.mem_coe, mem_monotonePairFinset] at hab
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    exact hab.2.2.2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  have hp1_le : pq.1 ≤ n := by omega
  have hp2_le : pq.2 ≤ n := by omega
  have hfib : (monotonePairFinset m l n).filter (fun ab ↦ sumPair ab = pq) =
      block l pq.1 ×ˢ block (m - l) pq.2 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_monotonePairFinset, Finset.mem_product, block,
      Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, sumPair, Prod.ext_iff]
    constructor
    · rintro ⟨⟨ha_le, hb_le, ha_mono, hb_mono, _⟩, ha_sum, hb_sum⟩
      refine ⟨⟨fun i ↦ ?_, ha_mono, ha_sum⟩, ⟨fun j ↦ ?_, hb_mono, hb_sum⟩⟩
      · rw [← ha_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      · rw [← hb_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    · rintro ⟨⟨ha_le, ha_mono, ha_sum⟩, ⟨hb_le, hb_mono, hb_sum⟩⟩
      exact ⟨⟨fun i ↦ (ha_le i).trans hp1_le, fun j ↦ (hb_le j).trans hp2_le, ha_mono, hb_mono,
        by rw [ha_sum, hb_sum, hpq]⟩, ha_sum, hb_sum⟩
  rw [hfib, Finset.sum_product]
  have hcongr_inner :
      (∑ a ∈ block l pq.1, ∑ b ∈ block (m - l) pq.2,
        m.choose l *
          Nat.multinomial (Finset.range (n + 1))
            (fun α ↦ (Finset.univ.filter (fun j ↦ a j = α)).card) *
          Nat.multinomial (Finset.range (n + 1))
            (fun β ↦ (Finset.univ.filter (fun j ↦ b j = β)).card) *
          (∏ i : Fin l, H (a i)) * (∏ j : Fin (m - l), E (b j))) =
      m.choose l *
        ((∑ a ∈ block l pq.1,
            Nat.multinomial (Finset.range (pq.1 + 1))
              (fun α ↦ (Finset.univ.filter (fun j ↦ a j = α)).card) *
              (∏ i : Fin l, H (a i))) *
          (∑ b ∈ block (m - l) pq.2,
            Nat.multinomial (Finset.range (pq.2 + 1))
              (fun β ↦ (Finset.univ.filter (fun j ↦ b j = β)).card) *
              (∏ j : Fin (m - l), E (b j)))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_filter.mp ha
    have hm1 : Nat.multinomial (Finset.range (n + 1))
          (fun α ↦ (Finset.univ.filter (fun j ↦ a j = α)).card) =
        Nat.multinomial (Finset.range (pq.1 + 1))
          (fun α ↦ (Finset.univ.filter (fun j ↦ a j = α)).card) := by
      symm
      refine Nat.multinomial_congr_of_sdiff (Finset.range_mono (by omega)) (fun α hα ↦ ?_)
        fun _ _ ↦ rfl
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hα
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have hj_le : a j ≤ pq.1 := Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp ha'.1 j))
      omega
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := Finset.mem_filter.mp hb
    have hm2 : Nat.multinomial (Finset.range (n + 1))
          (fun β ↦ (Finset.univ.filter (fun j ↦ b j = β)).card) =
        Nat.multinomial (Finset.range (pq.2 + 1))
          (fun β ↦ (Finset.univ.filter (fun j ↦ b j = β)).card) := by
      symm
      refine Nat.multinomial_congr_of_sdiff (Finset.range_mono (by omega)) (fun β hβ ↦ ?_)
        fun _ _ ↦ rfl
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hβ
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have hj_le : b j ≤ pq.2 := Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp hb'.1 j))
      omega
    rw [hm1, hm2]
    ring
  rw [hcongr_inner,
    sum_multinomial_monotone_eq_sum_finAntidiagonal (fun x : ℕ ↦ H x) l pq.1,
    sum_multinomial_monotone_eq_sum_finAntidiagonal (fun x : ℕ ↦ E x) (m - l) pq.2]

/-- Subset-Partition Equivalence Theorem: for `l ≤ m`, `monotonePairSum H E m l n` equals the sum
over all compositions `c ∈ Finset.finAntidiagonal m n` and all `l`-element subsets `I` of `Fin m`
of `(∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j))`. -/
theorem monotonePairSum_eq_sum_powersetCard (H E : ℤ → ℕ) {m l : ℕ} (hl : l ≤ m) (n : ℕ) :
    monotonePairSum H E m l n =
      ∑ c ∈ Finset.finAntidiagonal m n,
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard l,
          (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)) := by
  rw [monotonePairSum_eq_choose_mul_sum_antidiagonal H E hl n, Finset.sum_comm]
  have hconst :
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard l,
        ∑ c ∈ Finset.finAntidiagonal m n,
          (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)) =
      ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard l,
        ∑ pq ∈ Finset.antidiagonal n,
          (∑ c₁ ∈ Finset.finAntidiagonal l pq.1, ∏ i : Fin l, H (c₁ i)) *
            (∑ c₂ ∈ Finset.finAntidiagonal (m - l) pq.2, ∏ j : Fin (m - l), E (c₂ j)) :=
    Finset.sum_congr rfl fun I hI ↦
      sum_finAntidiagonal_prod_sdiff_eq H E (Finset.mem_powersetCard.mp hI).2 n
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Filtered sum over `l ≤ m` of `monotonePairSum` equals the sum over `Finset.finAntidiagonal m n`
and subsets `I : Finset (Fin m)` whose cardinality satisfies `p`. -/
theorem sum_filter_monotonePairSum_eq_sum_finAntidiagonal (H E : ℤ → ℕ) (m n : ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ l ∈ (Finset.range (m + 1)).filter p, monotonePairSum H E m l n =
      ∑ c ∈ Finset.finAntidiagonal m n,
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun I ↦ p I.card),
          (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)) := by
  have h1 :
      ∑ l ∈ (Finset.range (m + 1)).filter p, monotonePairSum H E m l n =
        ∑ l ∈ (Finset.range (m + 1)).filter p,
          ∑ c ∈ Finset.finAntidiagonal m n,
            ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard l,
              (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    exact monotonePairSum_eq_sum_powersetCard H E hl_le n
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmaps : Set.MapsTo Finset.card
      (((Finset.univ : Finset (Fin m)).powerset.filter (fun I ↦ p I.card)) : Set (Finset (Fin m)))
      ((Finset.range (m + 1)).filter p) := by
    intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.card_le_univ I |>.trans_eq (Fintype.card_fin m)), hI.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun I ↦ (∏ j ∈ I, H (c j)) * (∏ j ∈ Finset.univ \ I, E (c j)))]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlp : p l := (Finset.mem_filter.mp hl).2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext I
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  grind

/-- Full sum over `0 ≤ l ≤ m` of `monotonePairSum` collapses via `Finset.prod_add` to the product
of `H (c j) + E (c j)` over `Finset.finAntidiagonal m n`. -/
theorem sum_monotonePairSum_eq_sum_finAntidiagonal_prod_add (H E : ℤ → ℕ) (m n : ℕ) :
    ∑ l ∈ Finset.range (m + 1), monotonePairSum H E m l n =
      ∑ c ∈ Finset.finAntidiagonal m n, ∏ j : Fin m, (H (c j) + E (c j)) := by
  have hfilt : (Finset.range (m + 1)).filter (fun _ ↦ True) = Finset.range (m + 1) := by
    ext; simp
  have h := sum_filter_monotonePairSum_eq_sum_finAntidiagonal H E m n (fun _ ↦ True)
  rw [hfilt] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpow : (Finset.univ : Finset (Fin m)).powerset.filter (fun _ ↦ True) =
      (Finset.univ : Finset (Fin m)).powerset := by ext; simp
  rw [hpow, ← Finset.prod_add (fun j : Fin m ↦ H (c j)) (fun j : Fin m ↦ E (c j)) Finset.univ]

/-! ### Fixed-length integer partition recurrence -/

private lemma multiset_sum_sub_one {s : Multiset ℕ} (hs : ∀ a ∈ s, 1 ≤ a) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha1 : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs1 : ∀ b ∈ s, 1 ≤ b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have hih := ih hs1
    omega

private lemma multiset_sum_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

/-- Fixed-length integer partition recurrence: for `m ≥ 1` and `k ≥ 1`, the number of partitions
of `k` into `m` parts equals the number of partitions of `k - 1` into `m - 1` parts (those with a
part equal to `1`) plus the number of partitions of `k - m` into `m` parts (those with all parts
at least `2`). -/
theorem exactPartsCount_recurrence {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Nat.Partition.exactPartsCount m k =
      Nat.Partition.exactPartsCount (m - 1) (k - 1) +
        Nat.Partition.exactPartsCount m (k - m) := by
  classical
  rcases lt_or_ge k m with hkm | hmk
  · have h1 : Nat.Partition.exactPartsCount m k = 0 :=
      Nat.Partition.exactPartsCount_eq_zero_of_lt hkm
    have h2 : Nat.Partition.exactPartsCount (m - 1) (k - 1) = 0 :=
      Nat.Partition.exactPartsCount_eq_zero_of_lt (by omega)
    have hsub0 : k - m = 0 := Nat.sub_eq_zero_of_le hkm.le
    have h3 : Nat.Partition.exactPartsCount m (k - m) = 0 := by
      simp [hsub0, Nat.Partition.exactPartsCount_zero_right, show m ≠ 0 by omega]
    omega
  · rw [Nat.Partition.exactPartsCount_def, Nat.Partition.exactPartsCount_def,
      Nat.Partition.exactPartsCount_def]
    let P : Finset (Nat.Partition k) := Finset.univ.filter fun p ↦ p.parts.card = m
    let P₁ : Finset (Nat.Partition k) := P.filter fun p ↦ 1 ∈ p.parts
    let P₂ : Finset (Nat.Partition k) := P.filter fun p ↦ 1 ∉ p.parts
    have hsplit : P₁.card + P₂.card = P.card :=
      Finset.card_filter_add_card_filter_not (s := P) (p := fun p ↦ 1 ∈ p.parts)
    let Q₁ : Finset (Nat.Partition (k - 1)) :=
      Finset.univ.filter fun q ↦ q.parts.card = m - 1
    let Q₂ : Finset (Nat.Partition (k - m)) :=
      Finset.univ.filter fun q ↦ q.parts.card = m
    have hP1 : P₁.card = Q₁.card := by
      let e := Nat.Partition.partitionWithPartEquiv (n := k) (a := 1) le_rfl hk
      refine Finset.card_bij (fun p hp ↦ e ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun q hq ↦ ?_)
      · have hp' := Finset.mem_filter.mp hp
        have hpP := Finset.mem_filter.mp hp'.1
        simp only [Q₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts,
          Multiset.card_erase_of_mem hp'.2, hpP.2, Nat.pred_eq_sub_one]
      · exact congrArg Subtype.val (e.injective hEq)
      · have hq' := (Finset.mem_filter.mp hq).2
        refine ⟨(e.symm q).1, ?_, e.apply_symm_apply q⟩
        simp only [P₁, P, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.card_cons,
          Multiset.mem_cons, hq']
        exact ⟨by omega, Or.inl rfl⟩
    have hP2 : P₂.card = Q₂.card := by
      refine Finset.card_bij
        (fun p hp ↦
          ⟨p.parts.map (· - 1),
            fun hb ↦ by
              obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
              have ha_pos := p.parts_pos ha
              have ha_ne1 : a ≠ 1 := fun h1 ↦ (Finset.mem_filter.mp hp).2 (h1 ▸ ha)
              omega,
            by
              have hp_card : p.parts.card = m :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have hs := multiset_sum_sub_one (fun a ha ↦ p.parts_pos ha)
              rw [p.parts_sum, hp_card] at hs; omega⟩)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun q hq ↦ ?_)
      · have hp_card : p.parts.card = m :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        simp [Q₂, hp_card]
      · have hmap := congrArg Nat.Partition.parts hEq
        dsimp only at hmap
        have hmap_add := congrArg (Multiset.map (· + 1)) hmap
        have hid1 : (p₁.parts.map (· - 1)).map (· + 1) = p₁.parts := by
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id p₁.parts]
          exact Multiset.map_congr rfl fun a ha ↦ Nat.sub_add_cancel (p₁.parts_pos ha)
        have hid2 : (p₂.parts.map (· - 1)).map (· + 1) = p₂.parts := by
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id p₂.parts]
          exact Multiset.map_congr rfl fun a ha ↦ Nat.sub_add_cancel (p₂.parts_pos ha)
        rw [hid1, hid2] at hmap_add
        exact Nat.Partition.ext hmap_add
      · have hq' := (Finset.mem_filter.mp hq).2
        let p : Nat.Partition k :=
          ⟨q.parts.map (· + 1),
            fun ha ↦ by
              obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
              omega,
            by rw [multiset_sum_add_one, q.parts_sum, hq', Nat.sub_add_cancel hmk]⟩
        have hp_card : p.parts.card = m := by simp [p, hq']
        have hp_not1 : 1 ∉ p.parts := fun h1 ↦ by
          obtain ⟨b, hb, hb1⟩ := Multiset.mem_map.mp h1
          have := q.parts_pos hb
          omega
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_card⟩,
          hp_not1⟩, ?_⟩
        refine Nat.Partition.ext ?_
        change (q.parts.map (· + 1)).map (· - 1) = q.parts
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id q.parts]
        exact Multiset.map_congr rfl fun b _ ↦ Nat.add_sub_cancel b 1
    change P.card = Q₁.card + Q₂.card
    rw [← hsplit, hP1, hP2]

/-! ### Concrete benchmark sanity check -/

/-- Sanity check reproducing the numerical bracket evaluations for $m = 2$, $h = 1$, $k = 3, 4$,
yielding $N(2, 2, 4) = 11 + 4 + 6 + 12 + 0 = 33$, together with the partition count recurrence at
$m = 2$, $k = 5$. -/
theorem bracketComb_example_sanity :
    let H : ℤ → ℕ := fun k ↦ if k = 1 then 2 else 0
    let E : ℤ → ℕ := fun k ↦
      if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 3 else if k = 3 then 1 else 0
    monotonePairSum H E 2 0 4 = 11 ∧
      monotonePairSum H E 2 1 4 = 4 ∧
      monotonePairSum H E 2 0 3 = 6 ∧
      monotonePairSum H E 2 1 3 = 12 ∧
      monotonePairSum H E 2 2 3 = 0 ∧
      Nat.Partition.exactPartsCount 2 5 =
        Nat.Partition.exactPartsCount 1 4 + Nat.Partition.exactPartsCount 2 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact exactPartsCount_recurrence (by decide) (by decide)

end Papers.arxiv_2201_09111
