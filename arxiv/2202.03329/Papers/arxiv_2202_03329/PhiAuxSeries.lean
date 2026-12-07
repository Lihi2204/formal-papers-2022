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

public import Papers.arxiv_2202_03329.SeriesDefs

/-!
# Combinatorial Interpretations and Partial Positivity for $\phi(q)$

This module formalizes in Lean under standard Lean axioms the combinatorial interpretations of
$F_2(q)$ and $F_3(q)$, the combinatorial proof of partial coefficient positivity for
$2 F_3(q) - F_2(q)$, and its Cauchy-product corollary with $\sum_{n=1}^\infty q^{n^2}$.

## Main declarations

- `partAt`, `phiASet`, `coeff_phiF2PS_eq_card_phiASet`,
  `coeff_phiF2PS_eq_sum_card_distinctOddPartitions`, `seriesNonneg_phiF2PS`.
- `phiMuParts`, `phiMu`, `phiUSet`, `phiBSet`, `coeff_phiF3PS_eq_card_phiBSet_sub`,
  `seriesNonneg_phiF3PS`.
- `phiPsi`, `card_filter_phiPsi_eq_le_two`, `four_le_coeff_two_mul_phiF3PS_sub_phiF2PS`,
  `seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS`,
  `seriesNonnegExcept_two_mul_phiF3PS_sub_phiF2PS_mul_squaresSumPS`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2202.03329v2`), Section 5 (lines
598--619, 647, 837) and Section 5.2 (lines 652--829). In lines 792, 818, 825, subcase
$\xi_1 = \xi_2 = c - 1, \xi_3 = c - 3$ at $c \in \{8, 10\}$ overlaps $\mu(3c - 4)$ and witness
tuples at $(n, k) = (45, 5), (46, 4)$ repeat a part; placing $c \le 10$ in $\mathcal{E}(n)$,
running the injection for $n \ge 56$, and checking $n < 56$ directly proves the stated bounds.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology
namespace Papers.arxiv_2202_03329
open Finset (Icc card_attach card_bij card_eq_sum_card_fiberwise card_eq_sum_ones card_filter
  card_filter_add_card_filter_not card_image_of_injOn card_le_card_of_injOn card_le_one
  card_singleton coe_insert coe_singleton disjoint_left eq_empty_iff_forall_notMem
  filter_eq_empty_iff filter_eq_self filter_subset inter_eq_right inter_subset_right mem_Icc
  mem_biUnion mem_coe mem_filter mem_image mem_product mem_range mem_sdiff mem_sigma mem_union
  mem_union_left mem_union_right mem_univ nonempty_iff_ne_empty notMem_empty prod_range_succ
  prod_range_zero sum_add_distrib sum_bij sum_comm sum_congr sum_const
  sum_eq_card_fixedPoints_of_signReversing sum_eq_zero sum_fiberwise_of_maps_to sum_filter
  sum_filter_add_sum_filter_not sum_ite_mem sum_le_sum sum_le_sum_of_subset
  sum_le_sum_of_subset_of_nonneg sum_mul sum_product sum_product' sum_range_succ sum_sdiff
  sum_sub_distrib)
open Multiset (add_cons card_cons card_erase_of_mem coe_sort cons_add cons_coe cons_erase
  cons_swap count_eq_zero count_filter count_pos eq_zero_iff_forall_notMem erase_cons_head
  erase_cons_tail filter_cons_of_neg filter_cons_of_pos filter_zero insert_eq_cons le_sum_of_mem
  length_sort mem_add mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_of_mem_erase mem_sort
  mem_toFinset nodup_iff_count_le_one nodup_zero pairwise_sort singleton_add sort_eq sum_singleton
  sum_zero toFinset_card_of_nodup)
open List (filter_cons foldl_append foldl_cons foldl_nil getD_cons_succ getD_cons_zero
  getD_eq_getElem getElem_mem length_attach map_append map_cons mem_flatMap mem_map
  mergeSort_eq_self nodup_attach nodup_flatMap not_mem_nil pairwise_cons pairwise_singleton
  range_add range_succ range_zero replicate sum_append)
open PowerSeries (X mk coeff coeff_X_pow coeff_X_pow_mul' coeff_mk coeff_mul coeff_one invOfUnit
  mul_invOfUnit)
open PowerSeries.WithPiTopology (continuous_coeff tendsto_iff_coeff_tendsto)
private abbrev PS := PowerSeries ℤ
private abbrev Ap := Σ k : ℕ, k.Partition × ℕ
private abbrev Ut := Σ m : ℕ, m.Partition × ℕ × ℕ
private abbrev iteL := @ite_eq_left
private abbrev iteR := @ite_eq_right
private abbrev Fr := Finset.range
private abbrev dOP := distinctOddPartitions
private noncomputable abbrev oDP := oddDistinctProdPS

/-! ### Sorted Part Indexing and Multiset Helpers -/

/-- The `i`-th largest part (`0`-indexed, `0` for `i ≥ p.parts.card`) of `p : n.Partition`. -/
def partAt {n : ℕ} (p : n.Partition) (i : ℕ) : ℕ := (YoungDiagram.ofPartition p).rowLen i
/-- Definitional unfolding of `partAt`. -/
theorem partAt_def {n : ℕ} (p : n.Partition) (i : ℕ) :
    partAt p i = (YoungDiagram.ofPartition p).rowLen i := by rfl
/-- `partAt p i` agrees with the `i`-th entry of `p.parts.sort (· ≥ ·)`. -/
theorem partAt_eq_getD_sort {n : ℕ} (p : n.Partition) (i : ℕ) :
    partAt p i = (p.parts.sort (· ≥ ·)).getD i 0 := YoungDiagram.rowLen_ofPartition p i
@[simp] theorem partAt_zero_eq_largestPart {n : ℕ} (p : n.Partition) :
    partAt p 0 = p.largestPart := p.largestPart_eq_rowLen_zero.symm
/-- `partAt p` is antitone in the index `i`. -/
theorem partAt_anti {n : ℕ} (p : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    partAt p j ≤ partAt p i := (YoungDiagram.ofPartition p).rowLen_anti i j hij
/-- `partAt p i = 0` holds if and only if `p.parts.card ≤ i`. -/
theorem partAt_eq_zero_iff {n : ℕ} {p : n.Partition} {i : ℕ} :
    partAt p i = 0 ↔ p.parts.card ≤ i := by
  rw [partAt_def, ← YoungDiagram.colLen_zero_ofPartition p, ← not_lt,
    ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, not_lt, Nat.le_zero]
/-- `0 < partAt p i` holds if and only if `i < p.parts.card`. -/
theorem partAt_pos_iff {n : ℕ} {p : n.Partition} {i : ℕ} :
    0 < partAt p i ↔ i < p.parts.card := by
  rw [pos_iff_ne_zero, ne_eq, partAt_eq_zero_iff, not_le]
/-- For `i < p.parts.card`, `partAt p i` belongs to `p.parts`. -/
theorem partAt_mem_parts {n : ℕ} {p : n.Partition} {i : ℕ} (hi : i < p.parts.card) :
    partAt p i ∈ p.parts := by
  have hl : i < (p.parts.sort (· ≥ ·)).length := by simpa using hi
  rw [partAt_eq_getD_sort, getD_eq_getElem _ _ hl]; exact (mem_sort (· ≥ ·)).mp (getElem_mem hl)

/-- Internal helper `PA` for Section 5 $\phi$ series. -/
def PA (s : Multiset ℕ) (i : ℕ) : ℕ :=
  (s.sort (· ≥ ·)).getD i 0

/-- Internal helper `pa_zero` for Section 5 $\phi$ series. -/
@[simp] theorem pa_zero (i : ℕ) : PA 0 i = 0 := by simp [PA]

/-- Internal helper `partAt_eq_pa` for Section 5 $\phi$ series. -/
theorem partAt_eq_pa {n : ℕ} (p : n.Partition) (i : ℕ) : partAt p i = PA p.parts i :=
  partAt_eq_getD_sort p i

private lemma sort_cons_ge {a : ℕ} {s : Multiset ℕ} (ha : ∀ x ∈ s, x ≤ a) :
    (a ::ₘ s).sort (· ≥ ·) = a :: s.sort (· ≥ ·) :=
  (show a ::ₘ s = ((a :: s.sort (· ≥ ·) : List ℕ) : Multiset ℕ) by
    rw [← cons_coe, sort_eq]) ▸ mergeSort_eq_self (· ≥ ·)
      (pairwise_cons.mpr ⟨fun x hx ↦ ha x ((mem_sort _).mp hx), pairwise_sort s _⟩)

/-- Internal helper `pa_cons0` for Section 5 $\phi$ series. -/
theorem pa_cons0 {a : ℕ} {s : Multiset ℕ} (ha : ∀ x ∈ s, x ≤ a) : PA (a ::ₘ s) 0 = a := by
  rw [PA, sort_cons_ge ha]; rfl

/-- Internal helper `pa_consS` for Section 5 $\phi$ series. -/
theorem pa_consS {a : ℕ} {s : Multiset ℕ} (ha : ∀ x ∈ s, x ≤ a) (i : ℕ) :
    PA (a ::ₘ s) (i + 1) = PA s i := by rw [PA, sort_cons_ge ha]; rfl

/-- Internal helper `pa0_mem` for Section 5 $\phi$ series. -/
theorem pa0_mem {s : Multiset ℕ} (hs : s ≠ 0) : PA s 0 ∈ s := by
  have hl : 0 < (s.sort (· ≥ ·)).length := by rw [length_sort, Multiset.card_pos]; exact hs
  rw [PA, getD_eq_getElem _ _ hl]; exact (mem_sort _).mp (getElem_mem hl)

/-- Internal helper `le_pa0` for Section 5 $\phi$ series. -/
theorem le_pa0 {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : x ≤ PA s 0 := by
  have hs : s ≠ 0 := fun h0 ↦ by simp [h0] at hx
  rcases hL : s.sort (· ≥ ·) with _ | ⟨hd, tl⟩
  · exfalso; have := congrArg List.length hL; simp [hs] at this
  · have hsort := pairwise_cons.mp (hL ▸ pairwise_sort s (· ≥ ·)); rw [PA, hL, getD_cons_zero]
    rcases List.mem_cons.mp (hL ▸ (mem_sort _).mpr hx) with rfl | hxtl <;>
      [exact le_rfl; exact hsort.1 x hxtl]

/-- Internal helper `pa_er0` for Section 5 $\phi$ series. -/
theorem pa_er0 {s : Multiset ℕ} (hs : s ≠ 0) (i : ℕ) :
    PA (s.erase (PA s 0)) i = PA s (i + 1) := by
  have hle : ∀ x ∈ s.erase (PA s 0), x ≤ PA s 0 := fun x hx ↦ le_pa0 (mem_of_mem_erase hx)
  simpa [cons_erase (pa0_mem hs)] using (pa_consS hle i).symm

/-- Internal helper `lt_pa0_nd` for Section 5 $\phi$ series. -/
theorem lt_pa0_nd {s : Multiset ℕ} (hnd : s.Nodup) {x : ℕ} (hx : x ∈ s.erase (PA s 0)) :
    x < PA s 0 := by
  have hs : s ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have h := Multiset.nodup_cons.mp (cons_erase (pa0_mem hs) ▸ hnd)
  exact lt_of_le_of_ne (le_pa0 (mem_of_mem_erase hx)) (fun h' ↦ h.1 (h' ▸ hx))

/-- Internal helper `pa1_lt_pa0` for Section 5 $\phi$ series. -/
theorem pa1_lt_pa0 {s : Multiset ℕ} (hs : s ≠ 0) (hnd : s.Nodup) (hpos : ∀ x ∈ s, 0 < x) :
    PA s 1 < PA s 0 := by
  rw [← pa_er0 hs 0]; by_cases he : s.erase (PA s 0) = 0
  · rw [he, pa_zero]; exact hpos _ (pa0_mem hs)
  · exact lt_pa0_nd hnd (pa0_mem he)

/-! ### Combinatorial Interpretations of $F_2(q)$ -/

/-- The finite set $A(n) := \{(\lambda, (a)) \vdash n \mid \lambda \in \mathcal{Q}_o,\,
a \text{ odd},\, a \notin \lambda\}$. -/
def phiASet (n : ℕ) : Finset (Σ k : ℕ, k.Partition × ℕ) :=
  ((Finset.range (n + 1)).sigma fun k ↦ distinctOddPartitions k ×ˢ Finset.Icc 1 n).filter
    fun x ↦ Odd x.2.2 ∧ x.2.2 ∉ x.2.1.parts ∧ x.1 + x.2.2 = n
/-- Definitional unfolding of `phiASet`. -/
theorem phiASet_def (n : ℕ) : phiASet n =
    ((Finset.range (n + 1)).sigma fun k ↦ distinctOddPartitions k ×ˢ Finset.Icc 1 n).filter
      fun x ↦ Odd x.2.2 ∧ x.2.2 ∉ x.2.1.parts ∧ x.1 + x.2.2 = n := by rfl
@[simp, grind =] theorem mem_phiASet {n : ℕ} {x : Σ k : ℕ, k.Partition × ℕ} :
    x ∈ phiASet n ↔ x.2.1 ∈ distinctOddPartitions x.1 ∧
      Odd x.2.2 ∧ x.2.2 ∉ x.2.1.parts ∧ x.1 + x.2.2 = n := by
  rw [phiASet_def, mem_filter, mem_sigma, mem_product, mem_range, mem_Icc]
  exact ⟨fun ⟨⟨_, hp, _⟩, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, ⟨m, hm⟩, hn, hs⟩ ↦
    ⟨⟨by omega, hp, ⟨by omega, by omega⟩⟩, ⟨m, hm⟩, hn, hs⟩⟩
@[simp] theorem phiASet_zero : phiASet 0 = ∅ := by
  ext x; simp only [mem_phiASet, notMem_empty, iff_false, not_and]; rintro _ ⟨m, hm⟩ _ hs; omega

/-- Internal helper `aPair_ext` for Section 5 $\phi$ series. -/
theorem aPair_ext {x y : Σ k : ℕ, k.Partition × ℕ} (hp : x.2.1.parts = y.2.1.parts)
    (ha : x.2.2 = y.2.2) : x = y := by
  rcases x with ⟨k₁, p₁, _⟩; rcases y with ⟨k₂, p₂, _⟩; dsimp at hp ha
  have hk : k₁ = k₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hp]
  subst hk ha; exact congrArg (Sigma.mk k₁) (Prod.ext (Nat.Partition.ext hp) rfl)
private lemma card_dOP_mem_eq_notMem {n a : ℕ} (ha : Odd a) (han : a ≤ n) :
    ((dOP n).filter (fun p ↦ a ∈ p.parts)).card =
      ((dOP (n - a)).filter (fun q ↦ a ∉ q.parts)).card := by
  refine card_bij (fun p hp ↦ ⟨p.parts.erase a, fun hx ↦ p.parts_pos (mem_of_mem_erase hx), by
      have := congrArg Multiset.sum (cons_erase (mem_filter.mp hp).2)
      rw [Multiset.sum_cons, p.parts_sum] at this; omega⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
  · obtain ⟨hpQ, ham⟩ := mem_filter.mp hp
    obtain ⟨hnd, ho⟩ := mem_distinctOddPartitions_iff.mp hpQ
    have h := Multiset.nodup_cons.mp (cons_erase ham ▸ hnd)
    exact mem_filter.mpr ⟨mem_distinctOddPartitions_iff.mpr
      ⟨h.2, fun x hx ↦ ho x (mem_of_mem_erase hx)⟩, h.1⟩
  · ext : 1; have he : p₁.parts.erase a = p₂.parts.erase a := congrArg Nat.Partition.parts heq
    rw [← cons_erase (mem_filter.mp hp₁).2, ← cons_erase (mem_filter.mp hp₂).2, he]
  · obtain ⟨hqQ, hn⟩ := mem_filter.mp hq; obtain ⟨hnd, ho⟩ := mem_distinctOddPartitions_iff.mp hqQ
    refine ⟨⟨a ::ₘ q.parts, fun hx ↦ ?_, by rw [Multiset.sum_cons, q.parts_sum]; omega⟩, ?_,
      by ext : 1; simp⟩
    · rcases Multiset.mem_cons.mp hx with rfl | hxq <;> [exact ha.pos; exact q.parts_pos hxq]
    · rw [mem_filter, mem_distinctOddPartitions_iff]
      refine ⟨⟨Multiset.nodup_cons.mpr ⟨hn, hnd⟩, fun x hx ↦ ?_⟩, mem_cons_self a _⟩
      rcases Multiset.mem_cons.mp hx with rfl | hxq <;> [exact ha; exact ho x hxq]
private lemma oddProd_mul_inv (m : ℕ) :
    oDP * invOfUnit (1 + X ^ (2 * m + 1)) 1 =
      mk fun k ↦ (((dOP k).filter (fun p ↦ 2 * m + 1 ∉ p.parts)).card : ℤ) := by
  set a := 2 * m + 1; set H : PS := mk fun k ↦ (((dOP k).filter (fun p ↦ a ∉ p.parts)).card : ℤ)
  have hmul : (1 + (X : PS) ^ a) * H = oDP := by
    ext k; rw [add_mul, one_mul, map_add, coeff_mk, coeff_X_pow_mul', coeff_oddDistinctProdPS,
      qOddCount_def]
    by_cases hak : a ≤ k
    · rw [iteL hak, coeff_mk, ← card_dOP_mem_eq_notMem ⟨m, rfl⟩ hak, ← Nat.cast_add, add_comm,
        card_filter_add_card_filter_not]
    · rw [iteR hak, _root_.add_zero]; congr 2; exact filter_eq_self.mpr fun p _ hm ↦
        hak (by simpa [p.parts_sum] using le_sum_of_mem hm)
  have hi := mul_invOfUnit (1 + (X : PS) ^ a) 1 (by simp [a])
  calc oDP * invOfUnit (1 + X ^ a) 1 = H * ((1 + (X : PS) ^ a) * invOfUnit (1 + X ^ a) 1) := by
        rw [← hmul]; ring
    _ = H := by rw [hi, mul_one]
private lemma card_phiASet_eq_sum_range (n : ℕ) :
    (phiASet n).card = ∑ m ∈ Fr n, if 2 * m + 1 ≤ n then
      ((dOP (n - (2 * m + 1))).filter (fun p ↦ 2 * m + 1 ∉ p.parts)).card else 0 := by
  have hm : ∀ x ∈ phiASet n, (x.2.2 - 1) / 2 ∈ Fr n := fun x hx ↦ by
    obtain ⟨_, ⟨m, hm⟩, _, hs⟩ := mem_phiASet.mp hx; rw [mem_range]; omega
  rw [card_eq_sum_card_fiberwise hm]; refine sum_congr rfl fun m _ ↦ ?_
  by_cases hmn : 2 * m + 1 ≤ n
  · rw [iteL hmn]; symm
    refine card_bij (fun p _ ↦ ⟨n - (2 * m + 1), p, 2 * m + 1⟩)
      (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨hpQ, hn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_phiASet.mpr ⟨hpQ, ⟨m, rfl⟩, hn, by dsimp; omega⟩, by dsimp; omega⟩
    · injection h with _ hq; exact (Prod.mk.inj hq).1
    · obtain ⟨hxA, _⟩ := mem_filter.mp hx; rcases x with ⟨k, p, a⟩
      obtain ⟨hpQ, ⟨m', hm'⟩, hn, hs⟩ := mem_phiASet.mp hxA; dsimp at *
      have hm_eq : m' = m := by omega
      have hk_eq : k = n - (2 * m + 1) := by omega
      subst hm_eq hk_eq hm'; exact ⟨p, mem_filter.mpr ⟨hpQ, hn⟩, rfl⟩
  · rw [iteR hmn, Finset.card_eq_zero, filter_eq_empty_iff]
    intro x hx _; obtain ⟨_, ⟨m', hm'⟩, _, hs⟩ := mem_phiASet.mp hx; omega

/-- $F_2(q)$ is the generating series for $|A(n)|$. -/
theorem coeff_phiF2PS_eq_card_phiASet (n : ℕ) :
    PowerSeries.coeff n phiF2PS = ((phiASet n).card : ℤ) := by
  rw [phiF2PS_def]; have hsum := summable_X_pow_mul_invOfUnit 2 1 (by omega)
  have hc : Continuous fun G : PS ↦ oDP * G := continuous_const.mul continuous_id
  have hmul : oDP * (∑' m : ℕ, (X : PS) ^ (2 * m + 1) * invOfUnit (1 + X ^ (2 * m + 1)) 1) =
      ∑' m : ℕ, oDP * ((X : PS) ^ (2 * m + 1) * invOfUnit (1 + X ^ (2 * m + 1)) 1) := by
    simpa [Function.comp_def] using hsum.map_tsum (AddMonoidHom.mulLeft oDP) hc
  have hcf := (hsum.map (AddMonoidHom.mulLeft oDP) hc).map_tsum (coeff n) (continuous_coeff ℤ n)
  dsimp only [Function.comp_def, AddMonoidHom.coe_mulLeft] at hcf; rw [hmul, hcf]
  have ht (m : ℕ) : coeff n (oDP * ((X : PS) ^ (2 * m + 1) * invOfUnit (1 + X ^ (2 * m + 1)) 1)) =
      if 2 * m + 1 ≤ n then (((dOP (n - (2 * m + 1))).filter
        (fun p ↦ 2 * m + 1 ∉ p.parts)).card : ℤ) else 0 := by
    rw [show oDP * ((X : PS) ^ (2 * m + 1) * invOfUnit (1 + X ^ (2 * m + 1)) 1) =
      (X : PS) ^ (2 * m + 1) * (oDP * invOfUnit (1 + X ^ (2 * m + 1)) 1) by ring,
      oddProd_mul_inv m, coeff_X_pow_mul']
    by_cases hm : 2 * m + 1 ≤ n <;> simp [hm]
  simp_rw [ht]; rw [tsum_eq_sum (s := Fr n) fun m hm ↦ by
      rw [mem_range] at hm; exact ite_eq_right_iff.mpr fun h ↦ by omega,
    card_phiASet_eq_sum_range, Nat.cast_sum]
  exact sum_congr rfl fun m _ ↦ by split_ifs <;> simp

/-- The `n`-th coefficient of $F_2(q)$ equals the total number of parts across all partitions in
$\mathcal{Q}_o(n)$. -/
theorem coeff_phiF2PS_eq_sum_card_distinctOddPartitions (n : ℕ) :
    PowerSeries.coeff n phiF2PS = ∑ p ∈ distinctOddPartitions n, (p.parts.card : ℤ) := by
  rw [coeff_phiF2PS_eq_card_phiASet, card_phiASet_eq_sum_range, ← Nat.cast_sum]; congr 1
  have ht : ∀ m ∈ Fr n, (if 2 * m + 1 ≤ n then ((dOP (n - (2 * m + 1))).filter
      (fun p ↦ 2 * m + 1 ∉ p.parts)).card else 0) =
      ((dOP n).filter (fun p ↦ 2 * m + 1 ∈ p.parts)).card := fun m _ ↦ by
    by_cases hmn : 2 * m + 1 ≤ n
    · rw [iteL hmn, card_dOP_mem_eq_notMem ⟨m, rfl⟩ hmn]
    · rw [iteR hmn, eq_comm, Finset.card_eq_zero, filter_eq_empty_iff]
      intro p _ hm; exact hmn (by simpa [p.parts_sum] using le_sum_of_mem hm)
  rw [sum_congr rfl ht]; simp_rw [card_filter]; rw [sum_comm]; refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hnd, hodd⟩ := mem_distinctOddPartitions_iff.mp hp
  rw [← card_filter, ← toFinset_card_of_nodup hnd]
  refine card_bij (fun m _ ↦ 2 * m + 1) (fun m hm ↦ mem_toFinset.mpr (mem_filter.mp hm).2)
    (fun _ _ _ _ h ↦ by omega) fun a ha ↦ ?_
  have ham := mem_toFinset.mp ha; obtain ⟨m, rfl⟩ := hodd a ham
  have hle : 2 * m + 1 ≤ n := by simpa [p.parts_sum] using le_sum_of_mem ham
  exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega), ham⟩, rfl⟩

@[simp] theorem coeff_zero_phiF2PS : PowerSeries.coeff 0 phiF2PS = 0 := by
  simp [coeff_phiF2PS_eq_card_phiASet]

/-- $F_2(q)$ has non-negative coefficients. -/
theorem seriesNonneg_phiF2PS : SeriesNonneg phiF2PS :=
  seriesNonneg_iff.mpr fun n ↦ by rw [coeff_phiF2PS_eq_card_phiASet]; exact Nat.cast_nonneg _

/-! ### Combinatorial Interpretation and Non-Negativity of $F_3(q)$ -/

/-- Multiset of parts of the minimal-difference two-part distinct odd partition $\mu(c)$
(`c / 2 ± 1` if `4 ∣ c`, `c / 2 ± 2` otherwise). -/
def phiMuParts (c : ℕ) : Multiset ℕ :=
  if c % 4 = 0 then {c / 2 + 1, c / 2 - 1} else {c / 2 + 2, c / 2 - 2}
/-- Definitional unfolding of `phiMuParts`. -/
theorem phiMuParts_def (c : ℕ) : phiMuParts c =
    if c % 4 = 0 then {c / 2 + 1, c / 2 - 1} else {c / 2 + 2, c / 2 - 2} := by rfl
/-- Internal helper `muT` for Section 5 $\phi$ series. -/
def muT (c : ℕ) : ℕ := if c % 4 = 0 then c / 2 + 1 else c / 2 + 2

/-- Internal helper `muB` for Section 5 $\phi$ series. -/
def muB (c : ℕ) : ℕ := if c % 4 = 0 then c / 2 - 1 else c / 2 - 2

/-- Internal helper `muP_cons` for Section 5 $\phi$ series. -/
theorem muP_cons (c : ℕ) : phiMuParts c = muT c ::ₘ {muB c} := by
  rw [phiMuParts_def, muT, muB]; split_ifs <;> rfl

/-- Internal helper `mu_props` for Section 5 $\phi$ series. -/
theorem mu_props {c : ℕ} (hc_ev : Even c) (hc4 : 4 ≤ c) :
    Odd (muT c) ∧ Odd (muB c) ∧ 0 < muB c ∧ muB c < muT c ∧ muT c + muB c = c ∧
      muT c - muB c ≤ 4 := by
  obtain ⟨m, rfl⟩ := hc_ev; rw [muT, muB]; by_cases h4 : (m + m) % 4 = 0
  · rw [iteL h4, iteL h4]
    exact ⟨⟨m / 2, by omega⟩, ⟨m / 2 - 1, by omega⟩, by omega, by omega, by omega, by omega⟩
  · rw [iteR h4, iteR h4]
    exact ⟨⟨(m + 1) / 2, by omega⟩, ⟨(m - 1) / 2 - 1, by omega⟩, by omega, by omega, by omega,
      by omega⟩

/-- The two-part distinct odd partition $\mu(c)$ for even `c ≥ 4`. -/
def phiMu (c : ℕ) (hc_even : Even c) (hc4 : 4 ≤ c) : c.Partition where
  parts := phiMuParts c
  parts_pos := fun {x} hx ↦ by
    obtain ⟨_, _, hb, _, _, _⟩ := mu_props hc_even hc4; rw [muP_cons] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx' <;>
      [omega; (rw [Multiset.mem_singleton.mp hx']; exact hb)]
  parts_sum := by
    rw [muP_cons, Multiset.sum_cons, sum_singleton]; exact (mu_props hc_even hc4).2.2.2.2.1

@[simp] theorem phiMu_parts (c : ℕ) (hc_even : Even c) (hc4 : 4 ≤ c) :
    (phiMu c hc_even hc4).parts = phiMuParts c := by rfl

/-- For even `c ≥ 4`, `phiMu c` belongs to `distinctOddPartitions c`. -/
theorem phiMu_mem_distinctOddPartitions (c : ℕ) (hc_even : Even c) (hc4 : 4 ≤ c) :
    phiMu c hc_even hc4 ∈ distinctOddPartitions c := by
  obtain ⟨ht_o, hb_o, _, hlt, _, _⟩ := mu_props hc_even hc4
  rw [mem_distinctOddPartitions_iff, phiMu_parts, muP_cons]
  refine ⟨Multiset.nodup_cons.mpr ⟨by rw [Multiset.mem_singleton]; omega,
    Multiset.nodup_singleton _⟩, fun x hx ↦ ?_⟩
  rcases Multiset.mem_cons.mp hx with rfl | hx' <;>
    [exact ht_o; (rw [Multiset.mem_singleton.mp hx']; exact hb_o)]

/-- Internal helper `pa_muP` for Section 5 $\phi$ series. -/
theorem pa_muP {c : ℕ} (hc_ev : Even c) (hc4 : 4 ≤ c) :
    PA (phiMuParts c) 0 = muT c ∧ PA (phiMuParts c) 1 = muB c := by
  have hlt := (mu_props hc_ev hc4).2.2.2.1
  have hle : ∀ x ∈ ({muB c} : Multiset ℕ), x ≤ muT c := fun x hx ↦ by
    rw [Multiset.mem_singleton.mp hx]; omega
  rw [muP_cons, pa_cons0 hle, pa_consS hle 0]; refine ⟨rfl, ?_⟩
  rw [show ({muB c} : Multiset ℕ) = (([muB c] : List ℕ) : Multiset ℕ) from rfl, PA, coe_sort,
    mergeSort_eq_self (· ≥ ·) (pairwise_singleton _ _)]; rfl

/-- The ambient finite set
$U(n) := \{(\lambda, (c^d)) \vdash n \mid \lambda \text{ has odd parts},\, c \text{ even},\,
d \text{ odd},\, \lambda_1 - \lambda_2 \le c\}$. -/
def phiUSet (n : ℕ) : Finset (Σ m : ℕ, m.Partition × ℕ × ℕ) :=
  ((Finset.range (n + 1)).sigma fun m ↦
      Nat.Partition.odds m ×ˢ (Finset.Icc 2 n ×ˢ Finset.Icc 1 n)).filter
    fun y ↦ Even y.2.2.1 ∧ 2 ≤ y.2.2.1 ∧ Odd y.2.2.2 ∧
      y.1 + y.2.2.1 * y.2.2.2 = n ∧ partAt y.2.1 0 - partAt y.2.1 1 ≤ y.2.2.1

/-- Definitional unfolding of `phiUSet`. -/
theorem phiUSet_def (n : ℕ) : phiUSet n =
    ((Finset.range (n + 1)).sigma fun m ↦
        Nat.Partition.odds m ×ˢ (Finset.Icc 2 n ×ˢ Finset.Icc 1 n)).filter
      fun y ↦ Even y.2.2.1 ∧ 2 ≤ y.2.2.1 ∧ Odd y.2.2.2 ∧
        y.1 + y.2.2.1 * y.2.2.2 = n ∧ partAt y.2.1 0 - partAt y.2.1 1 ≤ y.2.2.1 := by rfl

@[simp, grind =] theorem mem_phiUSet {n : ℕ} {y : Σ m : ℕ, m.Partition × ℕ × ℕ} :
    y ∈ phiUSet n ↔
      Even y.2.2.1 ∧ 2 ≤ y.2.2.1 ∧ Odd y.2.2.2 ∧ y.1 + y.2.2.1 * y.2.2.2 = n ∧
        (∀ x ∈ y.2.1.parts, Odd x) ∧ partAt y.2.1 0 - partAt y.2.1 1 ≤ y.2.2.1 := by
  rw [phiUSet_def, mem_filter, mem_sigma, mem_product, mem_product, mem_range, mem_Icc, mem_Icc,
    Nat.Partition.odds, Nat.Partition.restricted, mem_filter]
  refine ⟨fun ⟨⟨_, ⟨_, hodd⟩, _⟩, hc, hc2, hd, hs, hdiff⟩ ↦
    ⟨hc, hc2, hd, hs, fun x hx ↦ Nat.not_even_iff_odd.mp (hodd x hx), hdiff⟩, ?_⟩
  rintro ⟨hc, hc2, ⟨t, ht⟩, hs, hodd, hdiff⟩
  exact ⟨⟨by omega, ⟨mem_univ _, fun x hx ↦ Nat.not_even_iff_odd.mpr (hodd x hx)⟩,
    ⟨hc2, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hc, hc2, ⟨t, ht⟩, hs, hdiff⟩

/-- The finite set $B(n) := \{(\lambda, (c^d)) \in U(n) \mid \lambda \in \mathcal{Q}_o,\,
\lambda \ne \mu(c)\}$. -/
def phiBSet (n : ℕ) : Finset (Σ m : ℕ, m.Partition × ℕ × ℕ) :=
  (phiUSet n).filter fun y ↦
    y.2.1.parts.Nodup ∧ ¬ (4 ≤ y.2.2.1 ∧ y.2.1.parts = phiMuParts y.2.2.1)

/-- Definitional unfolding of `phiBSet`. -/
theorem phiBSet_def (n : ℕ) : phiBSet n =
    (phiUSet n).filter fun y ↦
      y.2.1.parts.Nodup ∧ ¬ (4 ≤ y.2.2.1 ∧ y.2.1.parts = phiMuParts y.2.2.1) := by rfl

@[simp, grind =] theorem mem_phiBSet {n : ℕ} {y : Σ m : ℕ, m.Partition × ℕ × ℕ} :
    y ∈ phiBSet n ↔ y ∈ phiUSet n ∧
      y.2.1.parts.Nodup ∧ ¬ (4 ≤ y.2.2.1 ∧ y.2.1.parts = phiMuParts y.2.2.1) := mem_filter

/-- `phiBSet n` is a subset of `phiUSet n`. -/
theorem phiBSet_subset_phiUSet (n : ℕ) : phiBSet n ⊆ phiUSet n := filter_subset _ _

/-- Internal helper `mkU` for Section 5 $\phi$ series. -/
def mkU (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (c d : ℕ) : Σ m : ℕ, m.Partition × ℕ × ℕ :=
  ⟨s.sum, { parts := s, parts_pos := fun {x} hx ↦ hs x hx, parts_sum := rfl }, c, d⟩

/-- Internal helper `uTriple_ext` for Section 5 $\phi$ series. -/
theorem uTriple_ext {x y : Σ m : ℕ, m.Partition × ℕ × ℕ} (hp : x.2.1.parts = y.2.1.parts)
    (hc : x.2.2.1 = y.2.2.1) (hd : x.2.2.2 = y.2.2.2) : x = y := by
  rcases x with ⟨m₁, p₁, _, _⟩; rcases y with ⟨m₂, p₂, _, _⟩; dsimp at hp hc hd
  have hm : m₁ = m₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, hp]
  subst hm hc hd; exact congrArg (Sigma.mk m₁) (Prod.ext (Nat.Partition.ext hp) rfl)

/-- Internal helper `mkU_fst` for Section 5 $\phi$ series. -/
@[simp] theorem mkU_fst (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (c d : ℕ) :
    (mkU s hs c d).1 = s.sum := by rfl

/-- Internal helper `mkU_parts` for Section 5 $\phi$ series. -/
@[simp] theorem mkU_parts (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (c d : ℕ) :
    (mkU s hs c d).2.1.parts = s := by rfl

/-- Internal helper `mkU_c` for Section 5 $\phi$ series. -/
@[simp] theorem mkU_c (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (c d : ℕ) :
    (mkU s hs c d).2.2.1 = c := by rfl

/-- Internal helper `mkU_d` for Section 5 $\phi$ series. -/
@[simp] theorem mkU_d (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (c d : ℕ) :
    (mkU s hs c d).2.2.2 = d := by rfl

/-- Internal helper `altGeomPS` for Section 5 $\phi$ series. -/
def altGeomPS (c : ℕ) : PowerSeries ℤ :=
  mk fun r ↦ if c ∣ r ∧ 1 ≤ r / c then (-1 : ℤ) ^ (r / c - 1) else 0

/-- Internal helper `altGeomPS_mul` for Section 5 $\phi$ series. -/
theorem altGeomPS_mul {c : ℕ} (hc : 1 ≤ c) :
    (X : PowerSeries ℤ) ^ c * invOfUnit (1 + X ^ c) 1 = altGeomPS c := by
  have hm : (1 + (X : PS) ^ c) * altGeomPS c = (X : PS) ^ c := by
    ext n; rw [add_mul, one_mul, map_add, altGeomPS, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
    by_cases hd : c ∣ n
    · obtain ⟨q, rfl⟩ := hd; rcases q with _ | _ | q'
      · simp [show 0 ≠ c by omega]
      · simp [Nat.div_self hc]
      · have hle : c ≤ c * (q' + 2) := Nat.le_mul_of_pos_right c (by omega)
        have hsub : c * (q' + 2) - c = c * (q' + 1) := by rw [Nat.mul_succ]; omega
        rw [iteL hle, coeff_mk, hsub, Nat.mul_div_right _ hc, Nat.mul_div_right _ hc,
          iteL ⟨⟨q' + 2, rfl⟩, by omega⟩, iteL ⟨⟨q' + 1, rfl⟩, by omega⟩,
          iteR (by nlinarith)]; simp [pow_succ]
    · have hne : n ≠ c := fun h ↦ hd (h ▸ dvd_rfl)
      rw [iteR (fun h ↦ absurd h.1 hd), zero_add, iteR hne]; by_cases hle : c ≤ n
      · have h2 : ¬ c ∣ (n - c) := fun h ↦
          hd (by simpa [Nat.sub_add_cancel hle] using dvd_add h dvd_rfl)
        rw [iteL hle, coeff_mk, iteR fun h ↦ absurd h.1 h2]
      · exact iteR hle
  have hi := mul_invOfUnit (1 + (X : PS) ^ c) 1 (by simp [show c ≠ 0 by omega])
  calc (X : PS) ^ c * invOfUnit (1 + X ^ c) 1
      = altGeomPS c * ((1 + (X : PS) ^ c) * invOfUnit (1 + X ^ c) 1) := by nth_rw 1 [← hm]; ring
    _ = altGeomPS c := by rw [hi, mul_one]
private def phiF3RawSet (n : ℕ) : Finset (Multiset ℕ × ℕ × ℕ) :=
  (((Fr (n + 1)).biUnion fun j ↦ (dOP j).image Nat.Partition.parts) ×ˢ
      (Icc 2 n ×ˢ Icc 1 n)).filter
    fun x ↦ Even x.2.1 ∧ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ x.1.sum + x.2.1 * x.2.2 = n
private lemma mem_phiF3RawSet {n : ℕ} {x : Multiset ℕ × ℕ × ℕ} : x ∈ phiF3RawSet n ↔
    x.1.Nodup ∧ (∀ y ∈ x.1, Odd y) ∧ Even x.2.1 ∧ 2 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
      x.1.sum + x.2.1 * x.2.2 = n := by
  rcases x with ⟨s, c, k⟩; simp only [phiF3RawSet, mem_filter, mem_product, mem_biUnion,
    mem_range, mem_image, mem_Icc]
  refine ⟨fun ⟨⟨⟨_, _, p, hp, he⟩, _⟩, h⟩ ↦ ?_, fun ⟨hnd, ho, hc, hc2, hk, hs⟩ ↦ ?_⟩
  · obtain ⟨hnd, ho⟩ := mem_distinctOddPartitions_iff.mp hp; subst he; exact ⟨hnd, ho, h⟩
  · let p : s.sum.Partition := ⟨s, fun {y} hy ↦ (ho y hy).pos, rfl⟩
    have h1 : c ≤ c * k := Nat.le_mul_of_pos_right c hk
    have h2 : k ≤ c * k := Nat.le_mul_of_pos_left k (by omega)
    exact ⟨⟨⟨s.sum, by omega, p, mem_distinctOddPartitions_iff.mpr ⟨hnd, ho⟩, rfl⟩,
      ⟨hc2, by omega⟩, ⟨hk, by omega⟩⟩, hc, hc2, hk, hs⟩
private lemma coeff_phiF3PS_eq_sum_raw {n : ℕ} :
    coeff n phiF3PS = ∑ x ∈ phiF3RawSet n, (-1 : ℤ) ^ (x.2.2 - 1) := by
  rw [phiF3PS_def, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j r ↦ coeff j oDP * coeff r _) n]
  have hsum := (summable_X_pow_mul_invOfUnit 2 2 (by omega)).congr fun m ↦
    altGeomPS_mul (c := 2 * m + 2) (by omega)
  have hrew : (∑' m : ℕ, (X : PS) ^ (2 * m + 2) * invOfUnit (1 + X ^ (2 * m + 2)) 1) =
      ∑' m : ℕ, altGeomPS (2 * m + 2) := tsum_congr fun m ↦ altGeomPS_mul (by omega)
  rw [← sum_fiberwise_of_maps_to (s := phiF3RawSet n) (t := Fr (n + 1)) (g := fun x ↦ x.1.sum)
    (fun x hx ↦ by have := (mem_phiF3RawSet.mp hx).2.2.2.2.2; rw [mem_range]; omega)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [coeff_oddDistinctProdPS, hrew, hsum.map_tsum _ (continuous_coeff ℤ (n - j)),
    tsum_eq_sum (s := Fr (n - j)) fun m hm ↦ by
      rw [mem_range] at hm; rw [altGeomPS, coeff_mk, ite_eq_right_iff]; rintro ⟨_, hq⟩
      have := (Nat.le_mul_of_pos_right (2 * m + 2) hq).trans (Nat.mul_div_le (n - j) (2 * m + 2))
      omega,
    qOddCount_def, card_eq_sum_ones, Nat.cast_sum, sum_mul]
  let Mj : Finset ℕ := (Fr (n - j)).filter fun m ↦
    (2 * m + 2) ∣ (n - j) ∧ 1 ≤ (n - j) / (2 * m + 2)
  have hsm : (∑ m ∈ Fr (n - j), coeff (n - j) (altGeomPS (2 * m + 2))) =
      ∑ m ∈ Mj, (-1 : ℤ) ^ ((n - j) / (2 * m + 2) - 1) := by
    rw [sum_filter]; exact sum_congr rfl fun m _ ↦ by rw [altGeomPS, coeff_mk]
  simp_rw [Nat.cast_one, one_mul, hsm, ← sum_product']
  refine sum_bij (fun pm _ ↦ (pm.1.parts, 2 * pm.2 + 2, (n - j) / (2 * pm.2 + 2)))
    (fun pm hpm ↦ ?_) (fun _ _ _ _ he ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hp, hm⟩ := mem_product.mp hpm; obtain ⟨_, hd, hq⟩ := mem_filter.mp hm
    obtain ⟨hnd, ho⟩ := mem_distinctOddPartitions_iff.mp hp; have hmul := Nat.mul_div_cancel' hd
    have hjn : j ≤ n := by rw [mem_range] at hj; omega
    exact mem_filter.mpr ⟨mem_phiF3RawSet.mpr ⟨hnd, ho, ⟨pm.2 + 1, by ring⟩,
      by change 2 ≤ 2 * pm.2 + 2; omega, hq, by rw [pm.1.parts_sum, hmul]; omega⟩, pm.1.parts_sum⟩
  · obtain ⟨hp_eq, hck⟩ := Prod.mk.inj he
    exact Prod.ext (Nat.Partition.ext hp_eq) (by have := (Prod.mk.inj hck).1; omega)
  · obtain ⟨hxR, hxj⟩ := mem_filter.mp hx; rcases x with ⟨s, c, k⟩; dsimp at hxj; subst hxj
    obtain ⟨hnd, ho, ⟨m', hm'⟩, hc2, hk, hs'⟩ := mem_phiF3RawSet.mp hxR; dsimp at *
    let p : s.sum.Partition := ⟨s, fun {y} hy ↦ (ho y hy).pos, rfl⟩
    have hcr : c * k = n - s.sum := by omega
    have hdiv : (n - s.sum) / c = k := by rw [← hcr, Nat.mul_div_right k (by omega)]
    have hcm : 2 * (m' - 1) + 2 = c := by omega
    have hcle : c ≤ n - s.sum := by nlinarith
    exact ⟨(p, m' - 1), mem_product.mpr ⟨mem_distinctOddPartitions_iff.mpr ⟨hnd, ho⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨k, by rw [hcm, hcr]⟩,
        by rw [hcm, hdiv]; exact hk⟩⟩, by simp [p, hcm, hdiv]⟩

@[simp] theorem coeff_zero_phiF3PS : PowerSeries.coeff 0 phiF3PS = 0 := by
  rw [coeff_phiF3PS_eq_sum_raw]; exact sum_eq_zero fun x hx ↦ by
    obtain ⟨_, _, _, hc2, hk1, hs⟩ := mem_phiF3RawSet.mp hx
    have : 2 ≤ x.2.1 * x.2.2 := Nat.le_trans hc2 (Nat.le_mul_of_pos_right _ hk1); exfalso; omega

/-- Internal helper `shP` for Section 5 $\phi$ series. -/
def shP (s : Multiset ℕ) (v : ℕ) : Multiset ℕ :=
  if v = 0 then s else v ::ₘ s.erase (PA s 0)
/-- Definitional unfolding of `shP`. -/
theorem shP_def (s : Multiset ℕ) (v : ℕ) :
    shP s v = if v = 0 then s else v ::ₘ s.erase (PA s 0) := by rfl
/-- Rewriting `shP s v` when `v ≠ 0`. -/
theorem shP_of_pos {s : Multiset ℕ} {v : ℕ} (hv : v ≠ 0) :
    shP s v = v ::ₘ s.erase (PA s 0) := by rw [shP_def, iteR hv]
/-- Internal helper `shP_props` for Section 5 $\phi$ series. -/
theorem shP_props {s : Multiset ℕ} {v : ℕ} (hs_ne : s ≠ 0) (hnd : s.Nodup)
    (hs_pos : ∀ x ∈ s, 0 < x) (hs_odd : ∀ x ∈ s, Odd x) (hv_pos : 0 < v) (hv_odd : Odd v)
    (hv_gt : PA s 1 < v) :
    (∀ x ∈ shP s v, 0 < x) ∧ (shP s v).Nodup ∧ (∀ x ∈ shP s v, Odd x) ∧
      (shP s v).sum + PA s 0 = s.sum + v ∧ PA (shP s v) 0 = v ∧ PA (shP s v) 1 = PA s 1 := by
  have hdef : shP s v = v ::ₘ s.erase (PA s 0) := shP_of_pos hv_pos.ne'
  have hcons := cons_erase (pa0_mem hs_ne)
  have hlt : ∀ x ∈ s.erase (PA s 0), x < v := fun x hx ↦ by
    have := le_pa0 hx; rw [pa_er0 hs_ne 0, zero_add] at this; omega
  have hle : ∀ x ∈ s.erase (PA s 0), x ≤ v := fun x hx ↦ (hlt x hx).le
  rw [hdef]; refine ⟨fun x hx ↦ ?_, Multiset.nodup_cons.mpr ⟨fun h ↦ (lt_irrefl v) (hlt v h),
    (Multiset.nodup_cons.mp (hcons ▸ hnd)).2⟩, fun x hx ↦ ?_, ?_, pa_cons0 hle,
    by rw [pa_consS hle 0, pa_er0 hs_ne 0]⟩
  · rcases Multiset.mem_cons.mp hx with rfl | hxe <;> [exact hv_pos;
      exact hs_pos x (mem_of_mem_erase hxe)]
  · rcases Multiset.mem_cons.mp hx with rfl | hxe <;> [exact hv_odd;
      exact hs_odd x (mem_of_mem_erase hxe)]
  · have hsum_c := congrArg Multiset.sum hcons; rw [Multiset.sum_cons] at hsum_c ⊢; omega
/-- Internal helper `shP_back` for Section 5 $\phi$ series. -/
theorem shP_back {s : Multiset ℕ} {v w : ℕ} (hs_ne : s ≠ 0) (hv_pos : 0 < v)
    (hw_pos : 0 < w) (hw_eq : w = PA s 0) (hms0 : PA (shP s v) 0 = v) :
    shP (shP s v) w = s := by
  rw [shP_of_pos hw_pos.ne', hms0, shP_of_pos hv_pos.ne', erase_cons_head, hw_eq]
  exact cons_erase (pa0_mem hs_ne)
private def phiF3Inv (x : Multiset ℕ × ℕ × ℕ) : Multiset ℕ × ℕ × ℕ :=
  let s := x.1; let c := x.2.1; let k := x.2.2
  if Even k then if s = 0 then (if 4 ≤ c then (phiMuParts c, c, k - 1) else x)
    else (shP s (PA s 0 + c), c, k - 1)
  else if c < PA s 0 - PA s 1 then (shP s (PA s 0 - c), c, k + 1)
  else if 4 ≤ c ∧ s = phiMuParts c then (0, c, k + 1) else x
private lemma neg_one_pow_sub_flip {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (k + 1 - 1) = -((-1 : ℤ) ^ (k - 1)) := by
  rcases k with _ | k' <;> [omega; simp [pow_succ]]
private lemma phiF3Inv_shift_aux {n c k k' v w : ℕ} {s : Multiset ℕ}
    (hs0 : s ≠ 0) (hnd : s.Nodup) (hpos : ∀ y ∈ s, 0 < y) (hodd : ∀ y ∈ s, Odd y)
    (hc_ev : Even c) (hc2 : 2 ≤ c) (hk1 : 1 ≤ k) (hk'1 : 1 ≤ k') (hv_pos : 0 < v) (hv_odd : Odd v)
    (hv_gt : PA s 1 < v) (hw : w = PA s 0) (hsum' : (shP s v).sum + c * k' = n)
    (hk_diff : k' + 1 = k ∨ k + 1 = k') :
    let s' := shP s v
    s' ≠ 0 ∧ (s', c, k') ∈ phiF3RawSet n ∧ (s', c, k') ≠ (s, c, k) ∧ shP s' w = s ∧
      (-1 : ℤ) ^ (k' - 1) = -((-1 : ℤ) ^ (k - 1)) ∧ PA s' 0 = v ∧ PA s' 1 = PA s 1 := by
  obtain ⟨_, hnd', hodd', _, h0', h1'⟩ := shP_props hs0 hnd hpos hodd hv_pos hv_odd hv_gt
  set s' := shP s v
  have hs'_ne : s' ≠ 0 := fun h0 ↦ by rw [h0, pa_zero] at h0'; omega
  have hmem : (s', c, k') ∈ phiF3RawSet n :=
    mem_phiF3RawSet.mpr ⟨hnd', hodd', hc_ev, hc2, hk'1, hsum'⟩
  have hne : (s', c, k') ≠ (s, c, k) := fun h ↦ by
    have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
  have hback := shP_back hs0 hv_pos (by rw [hw]; exact hpos _ (pa0_mem hs0)) hw h0'
  have hfl : (-1 : ℤ) ^ (k' - 1) = -((-1 : ℤ) ^ (k - 1)) := by
    rcases hk_diff with h | h
    · have := neg_one_pow_sub_flip hk'1; rw [h] at this; exact neg_eq_iff_eq_neg.mp this.symm
    · rw [← h]; exact neg_one_pow_sub_flip hk1
  exact ⟨hs'_ne, hmem, hne, hback, hfl, h0', h1'⟩

/-- For `1 ≤ n`, the `n`-th coefficient of $F_3(q)$ equals $|B(n)| - \varepsilon(n)$, where
$\varepsilon(n) = 1$ if `4 ∣ n` and `0` otherwise. -/
theorem coeff_phiF3PS_eq_card_phiBSet_sub {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n phiF3PS = ((phiBSet n).card : ℤ) - if 4 ∣ n then 1 else 0 := by
  rw [coeff_phiF3PS_eq_sum_raw]
  let P : Multiset ℕ × ℕ × ℕ → Prop := fun x ↦ ¬ (x.1 = 0 ∧ x.2.1 = 2 ∧ Even x.2.2)
  let S := (phiF3RawSet n).filter P; let Sc := (phiF3RawSet n).filter (fun x ↦ ¬ P x)
  rw [← sum_filter_add_sum_filter_not (phiF3RawSet n) P (fun x ↦ (-1 : ℤ) ^ (x.2.2 - 1))]
  change (∑ x ∈ S, (-1 : ℤ) ^ (x.2.2 - 1)) + (∑ x ∈ Sc, (-1 : ℤ) ^ (x.2.2 - 1)) = _
  have hSc : (∑ x ∈ Sc, (-1 : ℤ) ^ (x.2.2 - 1)) = -(if 4 ∣ n then (1 : ℤ) else 0) := by
    by_cases hdvd4 : 4 ∣ n
    · obtain ⟨t, rfl⟩ := hdvd4
      have hsing : Sc = {(0, 2, 2 * t)} := by
        ext ⟨s, c, k⟩; simp only [Sc, P, not_not, mem_filter, mem_phiF3RawSet,
          Finset.mem_singleton,
          Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, _, _, _, _, hsum⟩, hs0, hc2, _⟩ ↦
          ⟨hs0, hc2, by subst hs0 hc2; dsimp at hsum; omega⟩, fun ⟨h1, h2, h3⟩ ↦ by
            subst h1 h2 h3; exact ⟨⟨by simp, by simp, ⟨1, rfl⟩, by omega, by omega,
              by simp; omega⟩, rfl, rfl, ⟨t, by omega⟩⟩⟩
      rw [hsing, Finset.sum_singleton, iteL ⟨t, rfl⟩]; dsimp
      rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, pow_add, pow_mul]; norm_num
    · rw [iteR hdvd4, neg_zero]; refine sum_eq_zero fun ⟨s, c, k⟩ hx ↦ ?_
      obtain ⟨hxR, hnotP⟩ := mem_filter.mp hx; simp only [P, not_not] at hnotP
      obtain ⟨rfl, rfl, ⟨t, rfl⟩⟩ := hnotP
      have hsum := (mem_phiF3RawSet.mp hxR).2.2.2.2.2; simp at hsum
      exact absurd ⟨t, by omega⟩ hdvd4
  have hS_inv : ∀ x ∈ S, phiF3Inv x ∈ S ∧ phiF3Inv (phiF3Inv x) = x ∧
      (phiF3Inv x = x → (-1 : ℤ) ^ (x.2.2 - 1) = 1) ∧
      (phiF3Inv x ≠ x → (-1 : ℤ) ^ ((phiF3Inv x).2.2 - 1) = -((-1 : ℤ) ^ (x.2.2 - 1))) ∧
      (phiF3Inv x = x ↔ Odd x.2.2 ∧ PA x.1 0 - PA x.1 1 ≤ x.2.1 ∧
        ¬ (4 ≤ x.2.1 ∧ x.1 = phiMuParts x.2.1)) := by
    rintro ⟨s, c, k⟩ hx; obtain ⟨hxR, hxP⟩ := mem_filter.mp hx
    obtain ⟨hnd, ho, hc_ev, hc2, hk1, hsum⟩ := mem_phiF3RawSet.mp hxR
    have hpos : ∀ y ∈ s, 0 < y := fun y hy ↦ (ho y hy).pos; dsimp [P] at *
    by_cases hk_ev : Even k
    · have hk2 : 2 ≤ k := by obtain ⟨t, rfl⟩ := hk_ev; omega
      have hk_sub_odd : ¬ Even (k - 1) :=
        Nat.not_even_iff_odd.mpr (by obtain ⟨t, rfl⟩ := hk_ev; exact ⟨t - 1, by omega⟩)
      have hk_not_odd : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_ev; by_cases hs0 : s = 0
      · subst hs0; have hc4 : 4 ≤ c := by
          obtain ⟨m, rfl⟩ := hc_ev; by_contra hlt; exact hxP ⟨rfl, by omega, hk_ev⟩
        have hmu_pr := mu_props hc_ev hc4; have hmu_ms := pa_muP hc_ev hc4
        have hmu_nd :=
            mem_distinctOddPartitions_iff.mp (phiMu_mem_distinctOddPartitions c hc_ev hc4)
        have hdiff_le : ¬ (c < PA (phiMuParts c) 0 - PA (phiMuParts c) 1) := by
          rw [hmu_ms.1, hmu_ms.2]; omega
        have hne : (phiMuParts c, c, k - 1) ≠ (0, c, k) := fun h ↦ by
          have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
        have hsum_mu : (phiMuParts c).sum = c := by
          rw [muP_cons, Multiset.sum_cons, sum_singleton, hmu_pr.2.2.2.2.1]
        have hsum' : (phiMuParts c).sum + c * (k - 1) = n := by
          rw [hsum_mu]; rcases k with _ | k' <;> [omega; (simp [Nat.mul_succ] at hsum ⊢; omega)]
        have hfl := neg_one_pow_sub_flip (k := k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hfl
        rw [show phiF3Inv (0, c, k) = (phiMuParts c, c, k - 1) by simp [phiF3Inv, hk_ev, hc4]]
        exact ⟨mem_filter.mpr ⟨mem_phiF3RawSet.mpr ⟨hmu_nd.1, hmu_nd.2, hc_ev, hc2,
            by dsimp; omega, hsum'⟩, fun h ↦ absurd h.2.2 hk_sub_odd⟩,
          by simp [phiF3Inv, hk_sub_odd, hdiff_le, hc4, show k - 1 + 1 = k by omega],
          fun h ↦ absurd h hne, fun _ ↦ neg_eq_iff_eq_neg.mp hfl.symm,
          ⟨fun h ↦ absurd h hne, fun h ↦ absurd h.1 hk_not_odd⟩⟩
      · have hs1_gt := pa1_lt_pa0 hs0 hnd hpos
        have hv_odd : Odd (PA s 0 + c) := by
          obtain ⟨a, ha⟩ := ho _ (pa0_mem hs0); obtain ⟨b, hb⟩ := hc_ev; exact ⟨a + b, by omega⟩
        have hs'_sum : (shP s (PA s 0 + c)).sum + c * (k - 1) = n := by
          have hsp := (shP_props hs0 hnd hpos ho (by omega) hv_odd (by omega)).2.2.2.1
          rcases k with _ | k' <;> [omega; (rw [Nat.mul_succ] at hsum; dsimp; omega)]
        obtain ⟨_, hmem', hne, hback, hfl, h0', h1'⟩ :=
          phiF3Inv_shift_aux hs0 hnd hpos ho hc_ev hc2
          hk1 (by omega) (by omega) hv_odd (by omega) rfl hs'_sum (Or.inl (by omega))
        set s' := shP s (PA s 0 + c)
        have hdiff' : c < PA s' 0 - PA s' 1 := by rw [h0', h1']; omega
        have hback' : shP s' (PA s' 0 - c) = s := by
          simpa [show PA s' 0 - c = PA s 0 by rw [h0']; omega] using hback
        rw [show phiF3Inv (s, c, k) = (s', c, k - 1) by simp [phiF3Inv, hk_ev, hs0, s']]
        exact ⟨mem_filter.mpr ⟨hmem', fun h ↦ absurd h.2.2 hk_sub_odd⟩,
          by simp [phiF3Inv, hk_sub_odd, hdiff', hback', show k - 1 + 1 = k by omega],
          fun h ↦ absurd h hne, fun _ ↦ hfl, ⟨fun h ↦ absurd h hne, fun h ↦
            absurd h.1 hk_not_odd⟩⟩
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk_ev
      have hk_succ_ev : Even (k + 1) := by obtain ⟨t, rfl⟩ := hk_odd; exact ⟨t + 1, by omega⟩
      by_cases hdiff : c < PA s 0 - PA s 1
      · have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, pa_zero] at hdiff; omega
        have hv_odd : Odd (PA s 0 - c) := by
          obtain ⟨a, ha⟩ := ho _ (pa0_mem hs0); obtain ⟨b, hb⟩ := hc_ev; exact ⟨a - b, by omega⟩
        have hs'_sum : (shP s (PA s 0 - c)).sum + c * (k + 1) = n := by
          have hsp := (shP_props hs0 hnd hpos ho (by omega) hv_odd (by omega)).2.2.2.1
          have hcs : c ≤ s.sum := (by omega : c ≤ PA s 0).trans (le_sum_of_mem (pa0_mem hs0))
          rw [Nat.mul_succ]; omega
        obtain ⟨hs'_ne, hmem', hne, hback, hfl, h0', _⟩ :=
          phiF3Inv_shift_aux hs0 hnd hpos ho hc_ev
          hc2 hk1 (by omega) (by omega) hv_odd (by omega) rfl hs'_sum (Or.inr rfl)
        set s' := shP s (PA s 0 - c)
        have hback' : shP s' (PA s' 0 + c) = s := by
          simpa [show PA s' 0 + c = PA s 0 by rw [h0']; omega] using hback
        rw [show phiF3Inv (s, c, k) = (s', c, k + 1) by simp [phiF3Inv, hk_ev, hdiff, s']]
        exact ⟨mem_filter.mpr ⟨hmem', fun h ↦ absurd h.1 hs'_ne⟩,
          by simp [phiF3Inv, hk_succ_ev, hs'_ne, hback'], fun h ↦ absurd h hne,
          fun _ ↦ hfl, ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩⟩
      · by_cases hmu : 4 ≤ c ∧ s = phiMuParts c
        · obtain ⟨hc4, rfl⟩ := hmu
          have hmu_sum : (phiMuParts c).sum = c := by
            rw [muP_cons, Multiset.sum_cons, sum_singleton, (mu_props hc_ev hc4).2.2.2.2.1]
          have hne : ((0 : Multiset ℕ), c, k + 1) ≠ (phiMuParts c, c, k) := fun h ↦ by
            have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
          have hsum_eq : (0 : Multiset ℕ).sum + c * (k + 1) = n := by
            rw [hmu_sum] at hsum; rw [Nat.mul_succ]; simp; omega
          rw [show phiF3Inv (phiMuParts c, c, k) = (0, c, k + 1) by
            simp [phiF3Inv, hk_ev, hdiff, hc4]]
          exact ⟨mem_filter.mpr ⟨mem_phiF3RawSet.mpr ⟨by simp, by simp, hc_ev, hc2,
              by dsimp; omega, hsum_eq⟩, fun h ↦ by dsimp at h; omega⟩,
            by simp [phiF3Inv, hk_succ_ev, hc4], fun h ↦ absurd h hne,
            fun _ ↦ neg_one_pow_sub_flip hk1,
            ⟨fun h ↦ absurd h hne, fun h ↦ absurd ⟨hc4, rfl⟩ h.2.2⟩⟩
        · have hinv1 : phiF3Inv (s, c, k) = (s, c, k) := by simp [phiF3Inv, hk_ev, hdiff, hmu]
          refine ⟨by rw [hinv1]; exact hx, by rw [hinv1, hinv1], fun _ ↦ ?_,
            fun hne ↦ absurd hinv1 hne, ⟨fun _ ↦ ⟨hk_odd, by omega, hmu⟩, fun _ ↦ hinv1⟩⟩
          obtain ⟨t, rfl⟩ := hk_odd; rw [show 2 * t + 1 - 1 = 2 * t by omega, pow_mul]; norm_num
  have hS_eq := sum_eq_card_fixedPoints_of_signReversing S (fun x ↦ (-1 : ℤ) ^ (x.2.2 - 1))
    phiF3Inv (fun x hx ↦ (hS_inv x hx).1) (fun x hx ↦ (hS_inv x hx).2.1)
    (fun x hx ↦ (hS_inv x hx).2.2.1) (fun x hx ↦ (hS_inv x hx).2.2.2.1)
  have hcard : (S.filter (fun x ↦ phiF3Inv x = x)).card = (phiBSet n).card := by
    refine card_bij (fun x hx ↦ mkU x.1 (fun z hz ↦
        ((mem_phiF3RawSet.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.1 z hz).pos)
        x.2.1 x.2.2) (fun x hx ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨hxS, hfx⟩ := mem_filter.mp hx
      obtain ⟨hd_odd, hle, hnmu⟩ := ((hS_inv x hxS).2.2.2.2).mp hfx
      obtain ⟨hnd, hodd, hc_ev, hc2, _, hsum⟩ := mem_phiF3RawSet.mp (mem_filter.mp hxS).1
      rw [mem_phiBSet, mem_phiUSet]; refine ⟨⟨hc_ev, hc2, hd_odd, hsum, hodd, ?_⟩, hnd, hnmu⟩
      rw [partAt_eq_pa, partAt_eq_pa, mkU_parts]; exact hle
    · exact Prod.ext (congrArg (fun u ↦ u.2.1.parts) h)
        (Prod.ext (congrArg (fun u ↦ u.2.2.1) h) (congrArg (fun u ↦ u.2.2.2) h))
    · obtain ⟨hyU, hnd, hnmu⟩ := mem_phiBSet.mp hy
      obtain ⟨hc_ev, hc2, hd_odd, hsum, hodd, hle⟩ := mem_phiUSet.mp hyU
      let x : Multiset ℕ × ℕ × ℕ := (y.2.1.parts, y.2.2.1, y.2.2.2)
      have hxS : x ∈ S := mem_filter.mpr ⟨mem_phiF3RawSet.mpr
        ⟨hnd, hodd, hc_ev, hc2, hd_odd.pos, by rw [y.2.1.parts_sum]; exact hsum⟩,
        fun h ↦ Nat.not_even_iff_odd.mpr hd_odd h.2.2⟩
      rw [partAt_eq_pa, partAt_eq_pa] at hle; exact ⟨x, mem_filter.mpr
        ⟨hxS, ((hS_inv x hxS).2.2.2.2).mpr ⟨hd_odd, hle, hnmu⟩⟩, uTriple_ext rfl rfl rfl⟩
  rw [hS_eq, hcard, hSc]; ring

/-- $F_3(q)$ has non-negative coefficients. -/
theorem seriesNonneg_phiF3PS : SeriesNonneg phiF3PS :=
  seriesNonneg_iff.mpr fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [coeff_phiF3PS_eq_card_phiBSet_sub hn]; by_cases hdvd : 4 ∣ n
      · rw [iteL hdvd]; obtain ⟨t, rfl⟩ := hdvd
        have hmem : (⟨0, default, 4 * t, 1⟩ : Ut) ∈ phiBSet (4 * t) := by
          rw [mem_phiBSet, mem_phiUSet]; dsimp
          refine ⟨⟨⟨2 * t, by omega⟩, by omega, ⟨0, rfl⟩, by omega, by simp, ?_⟩, by simp, ?_⟩
          · rw [partAt_eq_pa, partAt_eq_pa]; simp
          · rintro ⟨hc4, hmu⟩
            have hpr := mu_props ⟨2 * t, by omega⟩ hc4; have := congrArg Multiset.sum hmu
            rw [muP_cons, Multiset.sum_cons, sum_singleton] at this; simp at this; omega
        have hpos : 1 ≤ (phiBSet (4 * t)).card := Finset.card_pos.mpr ⟨_, hmem⟩; omega
      · rw [iteR hdvd, sub_zero]; exact Nat.cast_nonneg _


/-- Definitional unfolding of `PA`. -/
theorem pa_def (s : Multiset ℕ) (i : ℕ) : PA s i = (s.sort (· ≥ ·)).getD i 0 := by rfl

/-- Definitional unfolding of `muT`. -/
theorem muT_def (c : ℕ) : muT c = if c % 4 = 0 then c / 2 + 1 else c / 2 + 2 := by rfl

/-- Definitional unfolding of `muB`. -/
theorem muB_def (c : ℕ) : muB c = if c % 4 = 0 then c / 2 - 1 else c / 2 - 2 := by rfl

/-- Definitional unfolding of `altGeomPS`. -/
theorem altGeomPS_def (c : ℕ) :
    altGeomPS c = PowerSeries.mk fun r ↦
      if c ∣ r ∧ 1 ≤ r / c then (-1 : ℤ) ^ (r / c - 1) else 0 := by rfl

end Papers.arxiv_2202_03329
