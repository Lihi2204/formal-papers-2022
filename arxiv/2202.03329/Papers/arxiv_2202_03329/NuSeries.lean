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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2202_03329.SeriesDefs
import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The Mock Theta Function $\nu$: Bijection and $q$-Series Identities

This module formalizes in Lean under standard Lean axioms the combinatorial bijections, bivariate
and univariate $q$-series identities, Beck-type part-excess theorems, and Euler-type pentagonal
parity theorems for Ramanujan's third-order mock theta function $\nu(q)$.

## Main declarations

- **Bijection**: `aNuEquivANuTwo`, `firstRow_aNuEquivANuTwo`, `card_rest_aNuEquivANuTwo`,
  `rank_aNuEquivANuTwo`, `aNuCount_eq_aNuTwoCount`, `example_nu_decomposition_twenty`.
- **$q$-series**: `bNuBivarSeries_eq_tsum_div`, `bNuBivarSeries_eq_aNuTwoBivarSeries`,
  `aNuBivarSeries_eq_tsum_qPochhammer`, `aNuSeries_eq_aNuTwoSeries`, `bNuSeries_eq_aNuTwoSeries`,
  `aNuSeries_eq_bNuSeries`, `mockThetaNu_neg_eq_aNuTwoSeries`, `mockThetaNu_neg_eq_bNuSeries`,
  `aNuTwoBivarSeries_eq_tsum_aNuTwoBivar`, `aNuBivarSeries_eq_tsum_aNuBivar`,
  `bNuBivarSeries_eq_tsum_bNuBivar`, `bNuBivar_eq_aNuTwoBivar`, `bNuCount_eq_aNuTwoCount`,
  `bNuCount_eq_aNuCount`.
- **Excess & derivatives**: `nuExcess_eq_sum_rank`, `nuExcess_eq_sum_oddPartCount_sub_one`,
  `nuExcess_nonneg`, `nuExcess_nonneg_via_aNuSet`,
  `hasDerivAt_aNuBivarSeries_sub_bNuBivarSeries_one`, `tsum_nuExcess_eq_tsum_qPochhammer_deriv`.
- **Franklin involution**: `nuPentagonalError`, `tildeANuSet`, `nuFranklinInvolution`,
  `odd_card_nuFranklinInvolution_iff`, `card_aNuSet_even_eq_odd_add_pentagonal`,
  `card_aNuTwoSet_even_eq_odd_add_pentagonal`, `odd_nuExcess_iff_eight_mul_pentagonal`.

## Source correspondence

`main.tex` (`arXiv:2202.03329v1`), Section 4
(, lines 378--549): Lemma 4.1, Example 3, Theorem 4.2, Theorem 4.3,
Corollary 4.4, and Remark (lines 547--549).

## Formalization Notes

None.
-/

public section
open scoped BigOperators Finset
namespace Papers.arxiv_2202_03329
open TauCeti Filter Metric Real
open Finset (card_bij card_image_of_injOn card_insert_of_notMem card_union_of_disjoint
  disjoint_filter disjoint_filter_filter disjoint_left erase_subset even_sum filter_eq_empty_iff
  filter_singleton filter_subset filter_union insert_nonempty le_sup mem_biUnion mem_image
  mem_insert mem_insert_self mem_powerset mem_sdiff mem_union mem_val min'_le min'_mem mul_sum
  notMem_empty prod_congr prod_const prod_mul_distrib prod_one_add prod_pow_eq_pow_sum
  prod_range_succ range_one range_val sdiff_disjoint sdiff_union_of_subset sum_add_distrib
  sum_attach sum_coe_sort sum_congr sum_const sum_eq_multiset_sum sum_fiberwise_of_maps_to
  sum_filter sum_image sum_insert sum_le_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg
  sum_pair sum_range_succ sum_sdiff sum_sub_distrib univ_eq_attach)
open Multiset (card_add card_le_card card_map coe_card coe_nodup count_add count_cons
  count_cons_self count_eq_zero_of_notMem count_erase_of_ne count_filter count_pos count_replicate
  count_replicate_self count_sub eq_of_le_of_card_le filter_add filter_add_not filter_eq_nil
  le_iff_subset length_sort mem_coe mem_of_mem_filter mem_replicate mem_sort mem_toFinset
  nodup_iff_count_le_one pairwise_sort sum_add sum_coe sum_replicate)
open List (countP_append countP_congr countP_cons countP_eq_length_filter countP_eq_zero
  countP_le_length countP_map ext_getElem getElem_cons_succ getElem_cons_zero getElem_map
  getElem_mem getElem_range length_cons length_map length_range mergeSort_eq_self pairwise_cons
  pairwise_le_range pairwise_singleton range_add)
private abbrev mulLeL := @mul_le_mul_of_nonneg_left
private abbrev mulLeR := @mul_le_mul_of_nonneg_right
private abbrev mulLe1 := @mul_le_of_le_one_right
private abbrev Frge := Finset.range
private abbrev Mrep := @Multiset.replicate ℕ

/-! ### Staircase Characterization and Bijection $\mathcal{A}_\nu \simeq \mathcal{A}_{\nu,2}$ -/

/-- Internal helper `evSt` for Section 4 $\nu$-series identities. -/
def evSt (ℓ : ℕ) : Multiset ℕ := (Multiset.range ℓ).map (2 * · + 2)
/-- Internal helper `card_evSt` for Section 4 $\nu$-series identities. -/
theorem card_evSt (ℓ : ℕ) : (evSt ℓ).card = ℓ := by simp [evSt]
private lemma nodup_evSt (ℓ : ℕ) : (evSt ℓ).Nodup :=
  (Multiset.nodup_range ℓ).map fun _ _ h ↦ by omega
private lemma mem_evSt {ℓ x : ℕ} : x ∈ evSt ℓ ↔ Even x ∧ 0 < x ∧ x ≤ 2 * ℓ := by
  simp only [evSt, Multiset.mem_map, Multiset.mem_range]
  exact ⟨fun ⟨i, _, h⟩ ↦ h ▸ ⟨⟨i + 1, by ring⟩, by omega, by omega⟩,
    fun ⟨⟨m, _⟩, _, _⟩ ↦ ⟨m - 1, by omega, by omega⟩⟩
/-- Internal helper `sum_evSt` for Section 4 $\nu$-series identities. -/
theorem sum_evSt (ℓ : ℕ) : (evSt ℓ).sum = ℓ * (ℓ + 1) := by
  induction ℓ with | zero => simp [evSt] | succ k ih =>
    simp only [evSt, Multiset.range_succ, Multiset.map_cons, Multiset.sum_cons] at ih ⊢; linarith
/-- Internal helper `parts_ev_odd` for Section 4 $\nu$-series identities. -/
theorem parts_ev_odd {n : ℕ} (p : n.Partition) :
    p.parts = p.parts.filter Even + p.parts.filter Odd := by
  simpa [show (fun a : ℕ ↦ ¬ Even a) = Odd from funext fun _ ↦ propext Nat.not_even_iff_odd]
    using (filter_add_not Even p.parts).symm
/-- Internal helper `mem_aNu_st` for Section 4 $\nu$-series identities. -/
theorem mem_aNu_st {n : ℕ} {p : n.Partition} : p ∈ aNuSet n ↔
    p.parts.filter Even = evSt (evenPartCount p) ∧
      ∀ a ∈ p.parts.filter Odd, a ≤ 2 * evenPartCount p + 1 := by
  rw [mem_aNuSet]; refine ⟨?_, ?_⟩
  · rintro ⟨hdist, hdown⟩; set ℓ := evenPartCount p
    have hℓ : (p.parts.filter Even).card = ℓ := evenPartCount_def p ▸ rfl
    have hnd : (p.parts.filter Even).Nodup := nodup_iff_count_le_one.mpr fun a ↦ by
      rw [count_filter]; split_ifs with he
      · exact (em _).elim (hdist a · he) fun h ↦ by simp [h]
      · omega
    have hle : ∀ x ∈ p.parts.filter Even, x ≤ 2 * ℓ := fun x hx ↦ by
      by_contra hgt; push Not at hgt; obtain ⟨hxm, k, rfl⟩ := Multiset.mem_filter.mp hx
      have hc := card_le_card <| (le_iff_subset (nodup_evSt (ℓ + 1))).mpr fun e he ↦
        let ⟨he', hep, _⟩ := mem_evSt.mp he; Multiset.mem_filter.mpr
          ⟨if h : e = k + k then h ▸ hxm else hdown _ hxm e (by omega) he' hep, he'⟩
      rw [card_evSt, hℓ] at hc; omega
    have heq := eq_of_le_of_card_le ((le_iff_subset hnd).mpr fun x hx ↦
      let ⟨hm, he⟩ := Multiset.mem_filter.mp hx; mem_evSt.mpr ⟨he, p.parts_pos hm, hle x hx⟩)
      (by rw [card_evSt, hℓ])
    refine ⟨heq, fun a ha ↦ ?_⟩; obtain ⟨ham, _, rfl⟩ := Multiset.mem_filter.mp ha
    by_contra hgt; push Not at hgt
    have hme : 2 * ℓ + 2 ∈ p.parts.filter Even := Multiset.mem_filter.mpr
      ⟨hdown _ ham _ (by omega) ⟨ℓ + 1, by ring⟩ (by omega), ⟨ℓ + 1, by ring⟩⟩
    rw [heq, mem_evSt] at hme; omega
  · rintro ⟨heq, hodd⟩; set ℓ := evenPartCount p
    have hsp : p.parts = evSt ℓ + p.parts.filter Odd := by rw [← heq, ← parts_ev_odd]
    refine ⟨fun a _ hae ↦ ?_, fun a ham e _ hee hep ↦ ?_⟩
    · rw [hsp, count_add, count_eq_zero_of_notMem fun h ↦
        Nat.not_even_iff_odd.mpr (Multiset.mem_filter.mp h).2 hae, add_zero]
      exact nodup_iff_count_le_one.mp (nodup_evSt _) a
    · rw [hsp]; refine Multiset.mem_add.mpr (Or.inl (mem_evSt.mpr ⟨hee, hep, ?_⟩))
      rw [hsp, Multiset.mem_add] at ham
      exact ham.elim (fun hae ↦ by have := (mem_evSt.mp hae).2.2; omega) fun hao ↦ by
        obtain ⟨_, rfl⟩ := hee; have := hodd a hao; omega
/-- Internal helper `mk_mem_aNu` for Section 4 $\nu$-series identities. -/
theorem mk_mem_aNu {n ℓ : ℕ} {o : Multiset ℕ} (ho : ∀ a ∈ o, Odd a)
    (hle : ∀ a ∈ o, a ≤ 2 * ℓ + 1) (hs : ℓ * (ℓ + 1) + o.sum = n) :
    ∃ p : n.Partition, p ∈ aNuSet n ∧ p.parts = evSt ℓ + o ∧
      evenPartCount p = ℓ ∧ p.parts.filter Odd = o := by
  let p : n.Partition := ⟨evSt ℓ + o, fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
    (fun he ↦ (mem_evSt.mp he).2.1) (fun ho' ↦ by obtain ⟨_, rfl⟩ := ho a ho'; omega),
    by rw [sum_add, sum_evSt, hs]⟩
  have hfe : p.parts.filter Even = evSt ℓ := by
    dsimp [p]; rw [filter_add, Multiset.filter_eq_self.mpr fun _ hx ↦ (mem_evSt.mp hx).1,
      filter_eq_nil.mpr fun a ha he ↦ Nat.not_even_iff_odd.mpr (ho a ha) he, add_zero]
  have hfo : p.parts.filter Odd = o := by
    dsimp [p]; rw [filter_add, filter_eq_nil.mpr fun _ hx ho' ↦
      Nat.not_even_iff_odd.mpr ho' (mem_evSt.mp hx).1, zero_add, Multiset.filter_eq_self.mpr ho]
  have hℓ : evenPartCount p = ℓ := by rw [evenPartCount_def, hfe, card_evSt]
  exact ⟨p, mem_aNu_st.mpr ⟨by rw [hfe, hℓ], by rw [hfo, hℓ]; exact hle⟩, rfl, hℓ, hfo⟩
/-- Internal helper `card_rest_le` for Section 4 $\nu$-series identities. -/
theorem card_rest_le {n : ℕ} {F : OddFerrersDiagram n} (hF : F ∈ aNuTwoSet n) :
    F.rest.parts.card ≤ F.firstRow := by
  have hle : F.rest.parts ≤ (Multiset.range F.firstRow).map (2 * · + 1) :=
    (le_iff_subset (mem_aNuTwoSet.mp hF)).mpr fun a ha ↦ by
      obtain ⟨m, rfl⟩ := F.rest_odd a ha; have := F.rest_bound _ ha
      exact Multiset.mem_map.mpr ⟨m, Multiset.mem_range.mpr (by omega), rfl⟩
  simpa using card_le_card hle
private def cL (m : ℕ) (rs : List ℕ) : List ℕ := (List.range m).map fun j ↦ rs.countP (j < ·)
private lemma sGE_cL (m : ℕ) (rs : List ℕ) : (cL m rs).SortedGE := by
  refine (pairwise_le_range.map _ fun i j hij ↦ ?_).sortedGE; change rs.countP (j < ·) ≤ _
  induction rs with | nil => simp | cons _ _ _ =>
    simp only [countP_cons, decide_eq_true_eq]; split_ifs <;> omega
private lemma sum_cL {m : ℕ} {rs : List ℕ} (hb : ∀ x ∈ rs, x ≤ m) : (cL m rs).sum = rs.sum := by
  have hr (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ j ∈ Frge m, f j := by
    rw [sum_eq_multiset_sum, range_val, Multiset.range, Multiset.map_coe, sum_coe]
  induction rs with | nil => simp [cL] | cons x xs ih =>
    have hx := hb x List.mem_cons_self
    have h1 : ∑ j ∈ Frge m, (if j < x then 1 else 0) = x := by
      rw [← sum_filter, show (Frge m).filter (· < x) = Frge x by ext; simp; omega]; simp
    simp only [cL, hr] at ih ⊢; rw [List.sum_cons, ← h1,
      ← ih fun y hy ↦ hb y (List.mem_cons_of_mem _ hy), ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by
      simp only [countP_cons, decide_eq_true_eq]; split_ifs <;> omega
private lemma cL_cL {m : ℕ} {rs : List ℕ} (ha : rs.SortedGE) (hb : ∀ x ∈ rs, x ≤ m) :
    cL rs.length (cL m rs) = rs := by
  have hcnt {xs : List ℕ} (hs : xs.SortedGE) {i : ℕ} (hi : i < xs.length) (j : ℕ) :
      i < xs.countP (j < ·) ↔ j < xs[i] := by
    induction xs generalizing i with | nil => simp at hi | cons x xs ih =>
      obtain ⟨hxg, hxs⟩ := pairwise_cons.mp hs.pairwise; rcases i with _ | i'
      · simp only [getElem_cons_zero, countP_cons, decide_eq_true_eq]
        refine ⟨fun hp ↦ by by_contra hle; push Not at hle; rw [countP_eq_zero.mpr fun y hy ↦ by
          have := hxg y hy; simp; omega] at hp; split_ifs at hp <;> omega, fun hj ↦ by simp [hj]⟩
      · simp only [length_cons, Nat.succ_lt_succ_iff, getElem_cons_succ, countP_cons,
          decide_eq_true_eq] at hi ⊢
        have hih := ih hxs.sortedGE hi; have hlx := hxg _ (getElem_mem hi)
        exact ⟨fun hlt ↦ by split_ifs at hlt <;> [exact hih.mp (by omega); omega], fun hj ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hj hlx) h]; omega⟩
  refine ext_getElem (by simp [cL]) fun i _ hi₂ ↦ ?_; simp only [cL, getElem_map, getElem_range]
  have hle : rs[i] ≤ m := hb _ (getElem_mem hi₂)
  have hcp : ((List.range m).map fun j ↦ rs.countP (j < ·)).countP (i < ·) =
      (List.range m).countP (· < rs[i]) := by
    rw [countP_map]; exact countP_congr fun j _ ↦ by simp [hcnt ha hi₂ j]
  rw [hcp, show m = rs[i] + (m - rs[i]) by omega, range_add, countP_append,
    countP_eq_length_filter, List.filter_eq_self.mpr fun j hj ↦ decide_eq_true
      (List.mem_range.mp hj), length_range, countP_eq_zero.mpr fun j hj ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj; simp, add_zero]
private def addSt : List ℕ → List ℕ | [] => [] | r :: rs => (2 * (r + rs.length) + 1) :: addSt rs
private def subSt : List ℕ → List ℕ | [] => [] | x :: xs => (x / 2 - xs.length) :: subSt xs
private lemma len_addSt (rs : List ℕ) : (addSt rs).length = rs.length := by
  induction rs <;> simp [addSt, *]
private lemma len_subSt (L : List ℕ) : (subSt L).length = L.length := by
  induction L <;> simp [subSt, *]
private lemma addSt_pr (rs : List ℕ) : (addSt rs).sum = 2 * rs.sum + rs.length ^ 2 ∧
    (∀ a ∈ addSt rs, Odd a) ∧ subSt (addSt rs) = rs := by
  induction rs with | nil => simp [addSt, subSt] | cons r rs ih =>
    refine ⟨by simp [addSt, ih.1]; ring, fun a ha ↦ (List.mem_cons.mp ha).elim
      (· ▸ ⟨r + rs.length, rfl⟩) (ih.2.1 a), by simp [addSt, subSt, len_addSt, ih.2.2]; omega⟩
private lemma addSt_pw {rs : List ℕ} (ha : rs.SortedGE) : (addSt rs).Pairwise (· > ·) := by
  have hlt {r : ℕ} {rs : List ℕ} (ha : (r :: rs).SortedGE) :
      ∀ a ∈ addSt rs, a < 2 * (r + rs.length) + 1 := by
    induction rs generalizing r with | nil => simp [addSt] | cons s ss ih =>
      intro a hm; have := (pairwise_cons.mp ha.pairwise).1 s List.mem_cons_self
      rcases List.mem_cons.mp hm with rfl | hm' <;>
        [skip; have := ih (pairwise_cons.mp ha.pairwise).2.sortedGE a hm'] <;> simp <;> omega
  induction rs with | nil => simp [addSt] | cons _ _ ih =>
    exact pairwise_cons.mpr ⟨hlt ha, ih (pairwise_cons.mp ha.pairwise).2.sortedGE⟩
private lemma subSt_pr {L : List ℕ} (hs : L.Pairwise (· > ·)) (ho : ∀ a ∈ L, Odd a) :
    addSt (subSt L) = L ∧ (subSt L).SortedGE := by
  have hhd {x : ℕ} {xs : List ℕ} (hs : (x :: xs).Pairwise (· > ·)) (ho : ∀ a ∈ x :: xs, Odd a) :
      xs.length ≤ x / 2 := by
    induction xs generalizing x with | nil => simp | cons y ys ih =>
      have := (pairwise_cons.mp hs).1 y List.mem_cons_self
      have hyo : ∀ a ∈ y :: ys, Odd a := fun a ha ↦ ho a (List.mem_cons_of_mem _ ha)
      have := ih (pairwise_cons.mp hs).2 hyo; obtain ⟨_, _⟩ := ho x List.mem_cons_self
      obtain ⟨_, _⟩ := hyo y List.mem_cons_self; simp only [length_cons]; omega
  induction L with | nil => exact ⟨rfl, List.Pairwise.nil.sortedGE⟩ | cons x xs ih =>
    have := hhd hs ho; have hxso : ∀ a ∈ xs, Odd a := fun a ha ↦ ho a (List.mem_cons_of_mem _ ha)
    obtain ⟨ih1, ih2⟩ := ih (pairwise_cons.mp hs).2 hxso; obtain ⟨_, _⟩ := ho x List.mem_cons_self
    refine ⟨by simp only [subSt, addSt, len_subSt, ih1]; congr 1; omega, ?_⟩
    rcases xs with _ | ⟨y, ys⟩; · exact (pairwise_singleton (· ≥ ·) _).sortedGE
    have := (pairwise_cons.mp hs).1 y List.mem_cons_self; obtain ⟨_, _⟩ :=
        hxso y List.mem_cons_self
    have hh : y / 2 - ys.length ≤ x / 2 - (y :: ys).length := by simp only [length_cons]; omega
    have hpw := pairwise_cons.mp ih2.pairwise
    refine (pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih2.pairwise⟩).sortedGE; simp only [subSt] at hz hpw
    exact (List.mem_cons.mp hz).elim (· ▸ hh) fun h ↦ (hpw.1 z h).trans hh
private lemma aNu2_sort {n : ℕ} (F : aNuTwoSet n) :
    let L := F.1.rest.parts.sort (· ≥ ·)
    L.length ≤ F.1.firstRow ∧ L.Pairwise (· > ·) ∧ (∀ a ∈ L, Odd a) ∧
      (∀ r ∈ subSt L, r ≤ F.1.firstRow - L.length) := by
  set L := F.1.rest.parts.sort (· ≥ ·); have hstr : L.Pairwise (· > ·) :=
    (((pairwise_sort F.1.rest.parts (· ≥ ·)).sortedGE).sortedGT_of_nodup
      (coe_nodup.mp (by rw [Multiset.sort_eq]; exact mem_aNuTwoSet.mp F.2))).pairwise
  have ho : ∀ a ∈ L, Odd a := fun a ha ↦ F.1.rest_odd a ((mem_sort (· ≥ ·)).mp ha)
  refine ⟨by rw [length_sort]; exact card_rest_le F.2, hstr, ho, fun r hr ↦ ?_⟩
  cases hL : L with | nil => simp [hL, subSt] at hr | cons x xs =>
    have hb := F.1.rest_bound x ((mem_sort (· ≥ ·)).mp (by change x ∈ L; rw [hL]; simp))
    have hh : x / 2 - xs.length ≤ F.1.firstRow - (x :: xs).length := by simp; omega
    have ha := (subSt_pr (hL ▸ hstr) (hL ▸ ho)).2.pairwise; simp only [hL, subSt, pairwise_cons]
      at hr ha ⊢; exact (List.mem_cons.mp hr).elim (· ▸ hh) fun h ↦ (ha.1 r h).trans hh
private lemma sum_2add1 (xs : List ℕ) : (xs.map (2 * · + 1)).sum = 2 * xs.sum + xs.length := by
  induction xs <;> simp [*]; omega
private lemma map_div2_2add1 {L : List ℕ} (ho : ∀ x ∈ L, Odd x) :
    (L.map (· / 2)).map (2 * · + 1) = L := List.map_map.symm ▸ (List.map_congr_left (g := id)
  fun x hx ↦ by obtain ⟨_, _⟩ := ho x hx; dsimp; omega).trans (List.map_id L)
private lemma sum_sort_eq (s : Multiset ℕ) : (s.sort (· ≥ ·)).sum = s.sum := by
  rw [← sum_coe, Multiset.sort_eq]
private def toANu2 {n : ℕ} (p : aNuSet n) : OddFerrersDiagram n :=
  let ℓ := evenPartCount p.1; let o := p.1.parts.filter Odd
  let cs := (o.sort (· ≥ ·)).map (· / 2); let lam := addSt (cL ℓ cs)
  have hcb : ∀ c ∈ cs, c ≤ ℓ := fun c hc ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have := (mem_aNu_st.mp p.2).2 x ((mem_sort (· ≥ ·)).mp hx); omega
  have htot : (ℓ + o.card) + lam.sum = n := by
    have h1 : lam.sum = 2 * (cL ℓ cs).sum + ℓ ^ 2 := by rw [(addSt_pr _).1]; simp [cL]
    have h2 := sum_cL hcb; have hm0 := congrArg List.sum (map_div2_2add1 (L := o.sort (· ≥ ·))
      fun x hx ↦ (Multiset.mem_filter.mp ((mem_sort (· ≥ ·)).mp hx)).2)
    rw [sum_2add1, length_map, length_sort, sum_sort_eq] at hm0
    have h4 : (p.1.parts.filter Even).sum = ℓ * (ℓ + 1) := by rw [(mem_aNu_st.mp p.2).1, sum_evSt]
    have h5 : (p.1.parts.filter Even).sum + o.sum = n := by
      rw [← sum_add, ← parts_ev_odd, p.1.parts_sum]
    dsimp only [cs, ℓ] at *; nlinarith
  have hbd (rs : List ℕ) (m : ℕ) (hb : ∀ r ∈ rs, r ≤ m) :
      ∀ u ∈ addSt rs, u < 2 * (rs.length + m) := by
    induction rs with | nil => simp [addSt] | cons r rs ih =>
      intro u hu; simp only [length_cons]; rcases List.mem_cons.mp hu with rfl | hu'
      · have := hb r List.mem_cons_self; omega
      · exact (ih (fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)) u hu').trans_le (by omega)
  ⟨ℓ + o.card, ⟨(lam : Multiset ℕ), fun {a} ha ↦ by
      obtain ⟨_, rfl⟩ := (addSt_pr _).2.1 a (mem_coe.mp ha); omega, by rw [sum_coe]; omega⟩,
    by omega, fun a ha ↦ (addSt_pr _).2.1 a (mem_coe.mp ha), fun a ha ↦ by
      simpa [cL] using hbd (cL ℓ cs) o.card (fun r hr ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
        exact countP_le_length.trans (by simp [cs, length_sort])) a (mem_coe.mp ha)⟩
private def ofANu2 {n : ℕ} (F : aNuTwoSet n) : n.Partition :=
  let k := F.1.firstRow; let L := F.1.rest.parts.sort (· ≥ ·); let ℓ := L.length
  let cs := cL (k - ℓ) (subSt L); let M := cs.map (2 * · + 1)
  let ⟨hℓ, hLs, hLo, hrs⟩ := aNu2_sort F
  ⟨evSt ℓ + (M : Multiset ℕ), fun {a} ha ↦ (Multiset.mem_add.mp ha).elim
    (fun he ↦ (mem_evSt.mp he).2.1)
    (fun ho ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp (mem_coe.mp ho); omega), by
    have h1 : (M : Multiset ℕ).sum = 2 * cs.sum + (k - ℓ) := by
      rw [sum_coe]; dsimp only [M]; rw [sum_2add1]; simp [cs, cL]
    have h2 := sum_cL hrs; have hrec := congrArg List.sum (subSt_pr hLs hLo).1
    rw [(addSt_pr _).1, len_subSt, sum_sort_eq] at hrec
    have h4 := F.1.firstRow_add_sum_rest; have h5 := Nat.add_sub_of_le hℓ
    rw [sum_add, sum_evSt]; dsimp only [cs, k, ℓ, L] at *; nlinarith⟩
private lemma ofANu2_pr {n : ℕ} (F : aNuTwoSet n) :
    let L := F.1.rest.parts.sort (· ≥ ·)
    let M := (cL (F.1.firstRow - L.length) (subSt L)).map (2 * · + 1)
    ofANu2 F ∈ aNuSet n ∧ evenPartCount (ofANu2 F) = L.length ∧
      (ofANu2 F).parts.filter Odd = (M : Multiset ℕ) := by
  set L := F.1.rest.parts.sort (· ≥ ·); set M := (cL (F.1.firstRow - L.length) (subSt L)).map (2 *
    · + 1)
  have hs : L.length * (L.length + 1) + (M : Multiset ℕ).sum = n := by
    have hp : (evSt L.length + (M : Multiset ℕ)).sum = n := (ofANu2 F).parts_sum
    rwa [sum_add, sum_evSt] at hp
  obtain ⟨q, hqm, hqp, hqe, hqo⟩ := mk_mem_aNu
    (fun a ha ↦ by obtain ⟨c, _, rfl⟩ := List.mem_map.mp (mem_coe.mp ha); exact ⟨c, rfl⟩)
    (fun a ha ↦ by
      obtain ⟨j, hc, rfl⟩ := List.mem_map.mp (mem_coe.mp ha)
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      have : (subSt L).countP (k < ·) ≤ (subSt L).length := countP_le_length
      rw [len_subSt] at this; omega) hs
  exact (Nat.Partition.ext hqp.symm : ofANu2 F = q) ▸ ⟨hqm, hqe, hqo⟩

/-- Explicit bijection $\mathcal{A}_\nu(n) \simeq \mathcal{A}_{\nu,2}(n)$ decomposing an odd
Ferrers diagram $F = (k, \lambda) \in \mathcal{A}_{\nu,2}(n)$ into an odd staircase subdiagram
mapped to even parts $\{2, 4, \ldots, 2\ell\}$ and a shifted remainder diagram conjugated into odd
parts $\le 2\ell + 1$. -/
def aNuEquivANuTwo (n : ℕ) : aNuSet n ≃ aNuTwoSet n where
  toFun p := ⟨toANu2 p, mem_aNuTwoSet.mpr <| coe_nodup.mpr <| (addSt_pw (sGE_cL _ _)).imp (·.ne')⟩
  invFun F := ⟨ofANu2 F, (ofANu2_pr F).1⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    set ℓ := evenPartCount p.1; set o := p.1.parts.filter Odd
    set M := o.sort (· ≥ ·); set cs := M.map (· / 2); set lam := addSt (cL ℓ cs)
    have hcs_s : cs.SortedGE := ((pairwise_sort o (· ≥ ·)).map _
      fun a b (hab : a ≥ b) ↦ (Nat.div_le_div_right hab : a / 2 ≥ b / 2)).sortedGE
    have hcb : ∀ c ∈ cs, c ≤ ℓ := fun c hc ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      have := (mem_aNu_st.mp p.2).2 x ((mem_sort (· ≥ ·)).mp hx); omega
    have hls : (lam : Multiset ℕ).sort (· ≥ ·) = lam := mergeSort_eq_self (· ≥ ·)
      (((addSt_pw (sGE_cL ℓ cs)).imp le_of_lt).sortedGE).pairwise
    change evSt ((lam : Multiset ℕ).sort (· ≥ ·)).length +
      ((cL ((ℓ + o.card) - ((lam : Multiset ℕ).sort (· ≥ ·)).length)
        (subSt ((lam : Multiset ℕ).sort (· ≥ ·)))).map (2 * · + 1) : Multiset ℕ) = _
    rw [hls, show lam.length = ℓ by rw [len_addSt]; simp [cL], Nat.add_sub_cancel_left,
      (addSt_pr _).2.2, ← (by simp [cs, M] : cs.length = o.card), cL_cL hcs_s hcb,
      map_div2_2add1 fun x hx ↦ (Multiset.mem_filter.mp ((mem_sort (· ≥ ·)).mp hx)).2,
      Multiset.sort_eq, ← (mem_aNu_st.mp p.2).1, ← parts_ev_odd]
  right_inv F := by
    apply Subtype.ext; set L := F.1.rest.parts.sort (· ≥ ·); obtain ⟨hℓ, hLs, hLo, hrs⟩ :=
      aNu2_sort F
    set cs := cL (F.1.firstRow - L.length) (subSt L); set M := cs.map (2 * · + 1)
    obtain ⟨_, hℓe, hfo⟩ := ofANu2_pr F
    have hMs : (M : Multiset ℕ).sort (· ≥ ·) = M := mergeSort_eq_self (· ≥ ·)
      (((sGE_cL _ _).pairwise.map _
        fun a b (h : a ≥ b) ↦ (by omega : 2 * a + 1 ≥ 2 * b + 1)).sortedGE).pairwise
    have hcr : M.map (· / 2) = cs := List.map_map.symm ▸
      (List.map_congr_left (g := id) fun c _ ↦ by dsimp; omega).trans (List.map_id cs)
    refine OddFerrersDiagram.ext ?_ ?_
    · change evenPartCount (ofANu2 F) + ((ofANu2 F).parts.filter Odd).card = _
      rw [hℓe, hfo, coe_card, length_map]; simp only [cL, length_map, length_range]
      exact Nat.add_sub_of_le hℓ
    · change (addSt (cL (evenPartCount (ofANu2 F))
        (((ofANu2 F).parts.filter Odd).sort (· ≥ ·) |>.map (· / 2))) : Multiset ℕ) = _
      rw [hℓe, hfo, hMs, hcr, ← len_subSt L, cL_cL (subSt_pr hLs hLo).2 hrs,
        (subSt_pr hLs hLo).1, Multiset.sort_eq]

/-- Under `aNuEquivANuTwo`, the top row length `firstRow` equals the total number of parts. -/
@[simp] theorem firstRow_aNuEquivANuTwo {n : ℕ} (p : aNuSet n) :
    (aNuEquivANuTwo n p).1.firstRow = p.1.parts.card := by
  change evenPartCount p.1 + (p.1.parts.filter Odd).card = _
  rw [← oddPartCount_def, add_comm, oddPartCount_add_evenPartCount]

/-- Under `aNuEquivANuTwo`, the number of parts of `rest` equals `evenPartCount`. -/
@[simp] theorem card_rest_aNuEquivANuTwo {n : ℕ} (p : aNuSet n) :
    (aNuEquivANuTwo n p).1.rest.parts.card = evenPartCount p.1 := by
  change (addSt (cL (evenPartCount p.1) _) : Multiset ℕ).card = _; simp [len_addSt, cL]

/-- Under `aNuEquivANuTwo`, the diagram rank equals `(oddPartCount p : ℤ) - 1`. -/
@[simp] theorem rank_aNuEquivANuTwo {n : ℕ} (p : aNuSet n) :
    (aNuEquivANuTwo n p).1.rank = (oddPartCount p.1 : ℤ) - 1 := by
  rw [OddFerrersDiagram.rank_def, card_rest_aNuEquivANuTwo, firstRow_aNuEquivANuTwo]
  have := oddPartCount_add_evenPartCount p.1; omega

/-- Equality of total counts $a_\nu(n) = a_{\nu,2}(n)$ induced by `aNuEquivANuTwo`. -/
theorem aNuCount_eq_aNuTwoCount (n : ℕ) : aNuCount n = aNuTwoCount n := by
  rw [aNuCount_def, aNuTwoCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (aNuEquivANuTwo n)

/-- Concrete decomposition of $F = (5, (9, 5, 1)) \in \mathcal{A}_{\nu,2}(20)$ into the partition
$\pi = (6, 5, 4, 3, 2) \in \mathcal{A}_\nu(20)$ with even staircase $(6, 4, 2)$ and odd remainder
$(5, 3)$. -/
theorem example_nu_decomposition_twenty :
    ∃ (F : OddFerrersDiagram 20) (hF : F ∈ aNuTwoSet 20),
      F.firstRow = 5 ∧ F.rest.parts = ({9, 5, 1} : Multiset ℕ) ∧
        ((aNuEquivANuTwo 20).symm ⟨F, hF⟩).1.parts = ({6, 5, 4, 3, 2} : Multiset ℕ) ∧
        ((aNuEquivANuTwo 20).symm ⟨F, hF⟩).1.parts.filter Even = ({6, 4, 2} : Multiset ℕ) ∧
        ((aNuEquivANuTwo 20).symm ⟨F, hF⟩).1.parts.filter Odd = ({5, 3} : Multiset ℕ) := by
  let F : OddFerrersDiagram 20 := ⟨5, ⟨{9, 5, 1}, by decide, by decide⟩, by omega, by decide,
    by decide⟩
  have hF : F ∈ aNuTwoSet 20 := by rw [mem_aNuTwoSet]; decide
  have hsort : F.rest.parts.sort (· ≥ ·) = [9, 5, 1] := mergeSort_eq_self (· ≥ ·) (by decide)
  have hparts : ((aNuEquivANuTwo 20).symm ⟨F, hF⟩).1.parts = ({6, 5, 4, 3, 2} : Multiset ℕ) := by
    change evSt (F.rest.parts.sort (· ≥ ·)).length +
      ((cL (F.firstRow - (F.rest.parts.sort (· ≥ ·)).length)
        (subSt (F.rest.parts.sort (· ≥ ·)))).map (2 * · + 1) : Multiset ℕ) = _
    rw [hsort]; decide
  exact ⟨F, hF, rfl, rfl, hparts, by rw [hparts]; decide, by rw [hparts]; decide⟩

/-! ### Bivariate and Univariate $q$-Series Identities -/

private lemma nsq_lt1 {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg q]
/-- Internal helper `one_sub_ne_zero` for Section 4 $\nu$-series identities. -/
theorem one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 :=
  fun h ↦ by rw [← sub_eq_zero.mp h, norm_one] at hw; exact lt_irrefl 1 hw
/-- Internal helper `nrm_mul_pow_le` for Section 4 $\nu$-series identities. -/
theorem nrm_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (k : ℕ) : ‖z * q ^ k‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_pow]; exact mulLe1 (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)
private lemma sum_tsum_le {f : ℕ → ℂ} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ k, ‖f k‖ ≤ C * r ^ k) : Summable f ∧ ‖∑' k, f k‖ ≤ C * ∑' k : ℕ, r ^ k :=
  let hg := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  let hs := Summable.of_norm_bounded hg hb
  ⟨hs, (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hb hg).trans_eq tsum_mul_left)⟩
/-- Internal helper `pow_q2_bd` for Section 4 $\nu$-series identities. -/
theorem pow_q2_bd {q : ℂ} (hq : ‖q‖ < 1) (A : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, max 1 A ^ k * ‖q‖ ^ (k ^ 2) ≤ B * r ^ k := by
  set M := max 1 A; have h1M : 1 ≤ M := le_max_left 1 A
  have h0 : Tendsto (fun k : ℕ ↦ M * ‖q‖ ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
  obtain ⟨K₀, hK₀⟩ := (h0.eventually (ge_mem_nhds hr0)).exists_forall_of_atTop
  refine ⟨(M / r) ^ K₀, by positivity, fun k ↦ ?_⟩; rcases lt_or_ge k K₀ with hk | hk
  · exact ((mulLe1 (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)).trans
      (pow_le_pow_right₀ h1M hk.le)).trans <| (by rw [← mul_pow, div_mul_cancel₀ _ hr0.ne'] :
        M ^ K₀ = (M / r) ^ K₀ * r ^ K₀).trans_le <|
      mulLeL (pow_le_pow_of_le_one hr0.le hr1 hk.le) (by positivity)
  · rw [show ‖q‖ ^ (k ^ 2) = (‖q‖ ^ k) ^ k by rw [← pow_mul, sq], ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (hK₀ k hk) k).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((one_le_div hr0).mpr (hr1.trans h1M))))
/-- Internal helper `norm_qP_ge` for Section 4 $\nu$-series identities. -/
theorem norm_qP_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {Q : ℂ} (hQ : ‖Q‖ < 1)
    {u : ℂ} (hu : ‖u‖ ≤ r) (m : ℕ) :
    0 < qPochhammerInf r ‖Q‖ ∧ qPochhammerInf r ‖Q‖ ≤ ‖qPochhammer u Q m‖ := by
  have ht0 := norm_nonneg Q; have hQn : ‖(‖Q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hfin (n : ℕ) : qPochhammer r ‖Q‖ n ≤ ‖qPochhammer u Q n‖ := by
    induction n with | zero => simp [qPochhammer_zero] | succ k ih =>
      rw [qPochhammer_succ, qPochhammer_succ, norm_mul]
      have h1 : ‖u * Q ^ k‖ ≤ r * ‖Q‖ ^ k := by
        rw [norm_mul, norm_pow]; exact mulLeR hu (pow_nonneg ht0 k)
      have h2 := norm_sub_norm_le (1 : ℂ) (u * Q ^ k); rw [norm_one] at h2
      exact mul_le_mul ih (by linarith)
        (sub_nonneg.mpr ((mulLe1 hr0 (pow_le_one₀ ht0 hQ.le)).trans hr1.le)) (norm_nonneg _)
  refine ⟨lt_of_le_of_ne (ge_of_tendsto (tendsto_qPochhammer hQn r) <| Eventually.of_forall
      fun k ↦ (qPochhammer_pos hr1 ht0 hQ.le k).le)
    (qPochhammerInf_ne_zero_of_norm_lt_one hQn hrn).symm, ?_⟩
  refine le_trans (b := qPochhammer r ‖Q‖ m) ?_ (hfin m)
  rw [qPochhammerInf_eq_qPochhammer_mul hQn r m]
  exact mulLe1 (qPochhammer_pos hr1 ht0 hQ.le m).le <|
    le_of_tendsto (tendsto_qPochhammer hQn _) <| Eventually.of_forall fun k ↦ by
      rw [qPochhammer_def]; exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr <|
        (mulLe1 (mul_nonneg hr0 (pow_nonneg ht0 m)) (pow_le_one₀ ht0 hQ.le)).trans
          ((mulLe1 hr0 (pow_le_one₀ ht0 hQ.le)).trans hr1.le))
        fun _ _ ↦ sub_le_self _ (by positivity)
private lemma qP_exp_le {q w : ℂ} (hq : ‖q‖ < 1) {R : ℝ} (hw : ‖w‖ ≤ R) (k : ℕ) :
    ‖qPochhammer w q k‖ ≤ exp (R / (1 - ‖q‖)) :=
  (QCalculus.norm_qPochhammer_le_exp _ hq k).trans <| exp_le_exp.mpr <|
    div_le_div_of_nonneg_right hw (sub_pos.mpr hq).le
private lemma bNuT_bd {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), ‖w‖ ≤ R → ∀ k : ℕ,
      ‖w * q ^ k * qPochhammer (-w * q ^ (k + 1)) q k *
        qPochhammerInf (-w * q ^ (2 * k + 2)) (q ^ 2)‖ ≤ C * ‖w‖ * ‖q‖ ^ k := by
  have hq2 := nsq_lt1 hq
  refine ⟨exp (R / (1 - ‖q‖)) * ((1 + max 0 R) * exp (R / (1 - ‖q ^ 2‖))), by positivity,
    fun w hw k ↦ ?_⟩
  have ha (m : ℕ) : ‖-w * q ^ m‖ ≤ R := by
    rw [norm_mul, norm_neg, ← norm_mul]; exact (nrm_mul_pow_le hq w m).trans hw
  have hb2 : ‖qPochhammerInf (-w * q ^ (2 * k + 2)) (q ^ 2)‖ ≤
      (1 + max 0 R) * exp (R / (1 - ‖q ^ 2‖)) := by
    refine (norm_qPochhammerInf_le hq2 _).trans (mul_le_mul ?_ ?_ (exp_pos _).le (by positivity))
    · have := norm_sub_le (1 : ℂ) (-w * q ^ (2 * k + 2)); rw [norm_one] at this
      linarith [ha (2 * k + 2), le_max_right 0 R]
    · exact exp_le_exp.mpr <| div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (norm_nonneg _) hq2.le).trans (ha _)) (sub_pos.mpr hq2).le
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  exact (mul_le_mul (mulLeL (qP_exp_le hq (ha (k + 1)) k) (by positivity)) hb2 (norm_nonneg _)
    (by positivity)).trans_eq (by ring)
private lemma aNu2T_bd {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), ‖w‖ ≤ R → ∀ k : ℕ,
      ‖qPochhammer (-w * q) (q ^ 2) k * w * q ^ k‖ ≤ C * ‖w‖ * ‖q‖ ^ k := by
  have hq2 := nsq_lt1 hq; refine ⟨exp (R / (1 - ‖q ^ 2‖)), by positivity, fun w hw k ↦ ?_⟩
  have hb := qP_exp_le hq2 (w := -w * q) (R := R)
    (by rw [norm_mul, norm_neg]; exact (mulLe1 (norm_nonneg w) hq.le).trans hw) k
  rw [norm_mul, norm_mul, norm_pow]; exact mulLeR (mulLeR hb (norm_nonneg w)) (by positivity)
private lemma bNuDivT_bd {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ), ‖w‖ ≤ R → ∀ k : ℕ,
      ‖w ^ (k + 1) * q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1)‖ ≤ C * ‖w‖ * ‖q‖ ^ k := by
  have hq2 := nsq_lt1 hq; have c0p := (norm_qP_ge (norm_nonneg q) hq hq2 le_rfl 0).1
  obtain ⟨B, _, hB⟩ := pow_q2_bd hq R zero_lt_one le_rfl
  refine ⟨B / qPochhammerInf ‖q‖ ‖q ^ 2‖, by positivity, fun w hw k ↦ ?_⟩
  have hwk : ‖w‖ ^ k * ‖q‖ ^ (k ^ 2) ≤ B := (mulLeR (pow_le_pow_left₀ (norm_nonneg w)
    (hw.trans (le_max_right 1 R)) k) (by positivity)).trans (by simpa using hB k)
  rw [norm_div, norm_mul, norm_pow, norm_pow, pow_add, pow_add, pow_one,
    show ‖w‖ ^ k * ‖w‖ * (‖q‖ ^ (k ^ 2) * ‖q‖ ^ k) / ‖qPochhammer q (q ^ 2) (k + 1)‖ =
      (‖w‖ ^ k * ‖q‖ ^ (k ^ 2)) * (1 / ‖qPochhammer q (q ^ 2) (k + 1)‖) * ‖w‖ * ‖q‖ ^ k by ring,
    show (B / qPochhammerInf ‖q‖ ‖q ^ 2‖) * ‖w‖ * ‖q‖ ^ k =
      B * (1 / qPochhammerInf ‖q‖ ‖q ^ 2‖) * ‖w‖ * ‖q‖ ^ k by ring]
  have := one_div_le_one_div_of_le c0p (norm_qP_ge (norm_nonneg q) hq hq2 le_rfl (k + 1)).2
  gcongr
/-- Internal helper `summable_bNuDiv` for Section 4 $\nu$-series identities. -/
theorem summable_bNuDiv {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun k : ℕ ↦ w ^ (k + 1) * q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1) :=
  (sum_tsum_le (norm_nonneg q) hq ((bNuDivT_bd hq ‖w‖).choose_spec.2 w le_rfl)).1
private lemma tsum_le_bd {q : ℂ} (hq : ‖q‖ < 1) {F : ℂ → ℂ} {f : ℂ → ℕ → ℂ}
    (hF : ∀ w, F w = ∑' k, f w k)
    (hb : ∀ R, ∃ C, 0 ≤ C ∧ ∀ w, ‖w‖ ≤ R → ∀ k, ‖f w k‖ ≤ C * ‖w‖ * ‖q‖ ^ k) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w, ‖w‖ ≤ R → ‖F w‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := hb R
  refine ⟨C * ∑' k : ℕ, ‖q‖ ^ k, mul_nonneg hC0 (tsum_nonneg fun _ ↦ by positivity),
    fun w hw ↦ ?_⟩
  rw [hF w]; exact (sum_tsum_le (norm_nonneg q) hq (hC w hw)).2.trans_eq (by ring)
private lemma eq_qdiff {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {F G : ℂ → ℂ}
    (hF : ∀ z, q * F z = z * q + (1 + z * q) * F (z * q ^ 2))
    (hG : ∀ z, q * G z = z * q + (1 + z * q) * G (z * q ^ 2))
    (hFb : ∀ R, ∃ C, 0 ≤ C ∧ ∀ w, ‖w‖ ≤ R → ‖F w‖ ≤ C * ‖w‖)
    (hGb : ∀ R, ∃ C, 0 ≤ C ∧ ∀ w, ‖w‖ ≤ R → ‖G w‖ ≤ C * ‖w‖) (z : ℂ) : F z = G z := by
  have hq2 := nsq_lt1 hq; let Δ : ℂ → ℂ := fun w ↦ F w - G w
  have hit (N : ℕ) (w : ℂ) :
      q ^ N * Δ w = qPochhammer (-w * q) (q ^ 2) N * Δ (w * (q ^ 2) ^ N) := by
    induction N generalizing w with | zero => simp [qPochhammer_zero] | succ N ih =>
      have hst : q * Δ w = (1 + w * q) * Δ (w * q ^ 2) := by
        dsimp [Δ]; linear_combination hF w - hG w
      rw [show q ^ (N + 1) * Δ w = (1 + w * q) * (q ^ N * Δ (w * q ^ 2)) by
        rw [pow_succ, mul_assoc, hst]; ring, ih (w * q ^ 2), qPochhammer_succ_left]; ring_nf
  obtain ⟨C₁, _, hC₁⟩ := hFb ‖z‖; obtain ⟨C₂, _, hC₂⟩ := hGb ‖z‖
  let C := C₁ + C₂; let M := exp (‖-z * q‖ / (1 - ‖q ^ 2‖))
  have hqp : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hbd (N : ℕ) : ‖Δ z‖ ≤ M * C * ‖z‖ * ‖q‖ ^ N := by
    have hn := congrArg norm (hit N z); rw [norm_mul, norm_pow, norm_mul] at hn
    have hzq : ‖z * (q ^ 2) ^ N‖ ≤ ‖z‖ := nrm_mul_pow_le hq2 z N
    have h2 : ‖Δ (z * (q ^ 2) ^ N)‖ ≤ C * ‖z‖ * ‖q‖ ^ (2 * N) :=
      (norm_sub_le (F _) (G _)).trans <| by
        rw [show C * ‖z‖ * ‖q‖ ^ (2 * N) = C₁ * ‖z * (q ^ 2) ^ N‖ + C₂ * ‖z * (q ^ 2) ^ N‖ by
          rw [norm_mul, norm_pow, norm_pow, ← pow_mul, mul_comm 2 N]; dsimp [C]; ring]
        exact add_le_add (hC₁ _ hzq) (hC₂ _ hzq)
    refine le_of_mul_le_mul_left ?_ (pow_pos hqp N); rw [hn]
    exact (mul_le_mul (QCalculus.norm_qPochhammer_le_exp (-z * q) hq2 N) h2 (norm_nonneg _)
      (by positivity)).trans_eq (by rw [two_mul, pow_add]; ring)
  have ht : Tendsto (fun N : ℕ ↦ M * C * ‖z‖ * ‖q‖ ^ N) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hqp.le hq)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' ht hbd))
private lemma bNu_qdiff {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    q * bNuBivarSeries z q = z * q + (1 + z * q) * bNuBivarSeries (z * q ^ 2) q := by
  have hq2 := nsq_lt1 hq
  let v : ℕ → ℂ → ℂ := fun k w ↦ w * q ^ k * qPochhammer (-w * q ^ (k + 1)) q k *
    qPochhammerInf (-w * q ^ (2 * k + 2)) (q ^ 2)
  let T : ℕ → ℂ := fun K ↦ z * q * (1 - q ^ (K + 1)) * qPochhammer (-z * q ^ (K + 3)) q K *
    qPochhammerInf (-z * q ^ (2 * K + 4)) (q ^ 2)
  have htel (K : ℕ) :
      (∑ k ∈ Frge (K + 1), (q * v k z - (1 + z * q) * v k (z * q ^ 2))) = T K := by
    induction K with
    | zero =>
      simp only [range_one, Finset.sum_singleton, v, T, pow_zero, mul_one, zero_add,
        qPochhammer_zero, pow_one]
      have hsh := qPochhammerInf_eq_mul_shift hq2 (-z * q ^ 2)
      rw [show -z * q ^ 2 * q ^ 2 = -z * q ^ 4 by ring] at hsh
      rw [show -(z * q ^ 2) * q ^ 2 = -z * q ^ 4 by ring, hsh]; ring
    | succ K ih =>
      rw [sum_range_succ, ih]; dsimp only [T, v]
      have hI1 := qPochhammerInf_eq_mul_shift hq2 (-z * q ^ (2 * K + 4))
      have hP1 := qPochhammer_succ_left (-z * q ^ (K + 1 + 1)) q K
      have hs1 := qPochhammer_succ (-z * q ^ (K + 3)) q K
      have hs2 := qPochhammer_succ_left (-z * q ^ (K + 3)) q K
      rw [show -z * q ^ (K + 3) * q = -z * q ^ (K + 4) by ring] at hs2
      rw [show -z * q ^ (2 * K + 4) * q ^ 2 = -z * q ^ (2 * K + 6) by ring] at hI1
      rw [show -z * q ^ (K + 1 + 1) * q = -z * q ^ (K + 3) by ring] at hP1
      rw [show 2 * (K + 1) + 2 = 2 * K + 4 by omega,
        show -(z * q ^ 2) * q ^ (2 * K + 4) = -z * q ^ (2 * K + 6) by ring,
        show -z * q ^ (2 * (K + 1) + 4) = -z * q ^ (2 * K + 6) by ring,
        show -(z * q ^ 2) * q ^ (K + 1 + 1) = -z * q ^ (K + 4) by ring,
        show -z * q ^ (K + 1 + 3) = -z * q ^ (K + 4) by ring,
        hI1, hP1, qPochhammer_succ (-z * q ^ (K + 4)) q K]
      linear_combination z * q * (1 + z * q ^ (2 * K + 4)) *
        qPochhammerInf (-z * q ^ (2 * K + 6)) (q ^ 2) * (hs2 - hs1)
  have hsum (w : ℂ) :=
    (sum_tsum_le (norm_nonneg q) hq ((bNuT_bd hq ‖w‖).choose_spec.2 w le_rfl)).1
  have htend_sum := ((((hsum z).hasSum.mul_left q).sub ((hsum (z * q ^ 2)).hasSum.mul_left
    (1 + z * q))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have htend_T : Tendsto T atTop (nhds (z * q)) := by
    have hq0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have hw1 : Tendsto (fun K : ℕ ↦ -z * q ^ (K + 3)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -z)).mul (hq0.comp (tendsto_add_atTop_nat 3))
    have hw2 : Tendsto (fun K : ℕ ↦ -z * q ^ (2 * K + 4)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := -z)).mul
        (hq0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a _ ↦ by omega⟩))
    have ht_fin : Tendsto (fun K ↦ qPochhammer (-z * q ^ (K + 3)) q K) atTop (nhds 1) := by
      have h2 := tendsto_qPochhammerInf_of_tendsto_zero hq
        (by simpa using hw1.mul hq0 : Tendsto (fun K ↦ -z * q ^ (K + 3) * q ^ K) atTop (nhds 0))
      have hdiv := (tendsto_qPochhammerInf_of_tendsto_zero hq hw1).div h2 one_ne_zero
      rw [div_one] at hdiv; refine hdiv.congr' ?_
      filter_upwards [h2.eventually_ne one_ne_zero] with K hne
      rw [Pi.div_apply, qPochhammerInf_eq_qPochhammer_mul hq _ K, mul_div_cancel_right₀ _ hne]
    simpa [T] using (((tendsto_const_nhds (x := z * q)).mul ((tendsto_const_nhds (x := (1 : ℂ)))
      |>.sub (hq0.comp (tendsto_add_atTop_nat 1)))).mul ht_fin).mul
      (tendsto_qPochhammerInf_of_tendsto_zero hq2 hw2)
  change Tendsto (fun K ↦ ∑ k ∈ Frge (K + 1), _) _ _ at htend_sum
  rw [funext htel, ← bNuBivarSeries_def, ← bNuBivarSeries_def] at htend_sum
  linear_combination tendsto_nhds_unique htend_sum htend_T

/-- Bivariate $q$-series identity
$B_\nu(z; q) = \sum_{k=0}^\infty \frac{z^{k+1} q^{k^2+k}}{(q; q^2)_{k+1}}$
valid for all $\lVert q \rVert < 1$ and $z \in \mathbb{C}$. -/
theorem bNuBivarSeries_eq_tsum_div {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    bNuBivarSeries z q =
      ∑' k : ℕ, z ^ (k + 1) * q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [bNuBivarSeries_def, tsum_eq_single 0, tsum_eq_single 0] <;>
      [simp [qPochhammer_zero, qPochhammer_one];
        (intro k hk; have := Nat.pos_of_ne_zero hk; rw [zero_pow (by positivity)]; simp);
        (intro k hk; rw [zero_pow hk]; simp)]
  · refine eq_qdiff hq hq0 (bNu_qdiff hq) (fun w ↦ ?_)
      (tsum_le_bd hq (fun w ↦ bNuBivarSeries_def w q) (bNuT_bd hq))
      (tsum_le_bd hq (fun _ ↦ rfl) (bNuDivT_bd hq)) z
    have hte (k : ℕ) : q * (w ^ (k + 1) * q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1)) -
        (w * q ^ 2) ^ (k + 1) * q ^ (k ^ 2 + k) / qPochhammer q (q ^ 2) (k + 1) =
        w ^ (k + 1) * q ^ (k ^ 2 + k + 1) / qPochhammer q (q ^ 2) k := by
      have hne := one_sub_ne_zero (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega) : ‖q ^ (2 * k + 1)‖ < 1)
      rw [mul_div_assoc', ← sub_div, show qPochhammer q (q ^ 2) (k + 1) =
          qPochhammer q (q ^ 2) k * (1 - q ^ (2 * k + 1)) by rw [qPochhammer_succ]; ring_nf,
        show q * (w ^ (k + 1) * q ^ (k ^ 2 + k)) - (w * q ^ 2) ^ (k + 1) * q ^ (k ^ 2 + k) =
          w ^ (k + 1) * q ^ (k ^ 2 + k + 1) * (1 - q ^ (2 * k + 1)) by ring,
        mul_div_mul_right _ _ hne]
    have hs1 := summable_bNuDiv hq w; have hs2 := summable_bNuDiv hq (w * q ^ 2)
    have hdiff := (hs1.mul_left q).tsum_sub hs2
    rw [tsum_mul_left, tsum_congr hte, (((hs1.mul_left q).sub hs2).congr hte).tsum_eq_zero_add]
      at hdiff
    simp only [pow_one, zero_pow two_ne_zero, zero_add, qPochhammer_zero, div_one] at hdiff
    rw [show (∑' j : ℕ, w ^ (j + 1 + 1) * q ^ ((j + 1) ^ 2 + (j + 1) + 1) /
          qPochhammer q (q ^ 2) (j + 1)) = w * q * ∑' j : ℕ, (w * q ^ 2) ^ (j + 1) *
          q ^ (j ^ 2 + j) / qPochhammer q (q ^ 2) (j + 1) by
        rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by rw [mul_div_assoc']; congr 1; ring]
      at hdiff; linear_combination -hdiff

/-- Bivariate $q$-series identity $B_\nu(z; q) = A_{\nu,2}(z; q)$ for $\lVert q \rVert < 1$ and
$z \in \mathbb{C}$. -/
theorem bNuBivarSeries_eq_aNuTwoBivarSeries {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    bNuBivarSeries z q = aNuTwoBivarSeries z q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [bNuBivarSeries_def, aNuTwoBivarSeries_def, tsum_eq_single 0, tsum_eq_single 0]
      <;> [simp [qPochhammer_zero]; (intro k hk; rw [zero_pow hk]; simp);
        (intro k hk; rw [zero_pow hk]; simp)]
  · refine eq_qdiff hq hq0 (bNu_qdiff hq) (fun w ↦ ?_)
      (tsum_le_bd hq (fun w ↦ bNuBivarSeries_def w q) (bNuT_bd hq))
      (tsum_le_bd hq (fun w ↦ aNuTwoBivarSeries_def w q) (aNu2T_bd hq)) z
    have hs := (sum_tsum_le (norm_nonneg q) hq ((aNu2T_bd hq ‖w‖).choose_spec.2 w le_rfl)).1
    rw [aNuTwoBivarSeries_def, aNuTwoBivarSeries_def, hs.tsum_eq_zero_add, mul_add,
      ← tsum_mul_left, ← tsum_mul_left]; simp only [qPochhammer_zero, one_mul, pow_zero, mul_one]
    congr 1; · ring
    exact tsum_congr fun j ↦ by rw [qPochhammer_succ_left]; ring_nf

/-- Internal helper `sum_aNuT` for Section 4 $\nu$-series identities. -/
theorem sum_aNuT {q w : ℂ} {r : ℝ} (hq : ‖q‖ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hwr : ‖w * q‖ ≤ r) :
    Summable (fun k : ℕ ↦ w ^ k * q ^ (k ^ 2 + k) / qPochhammer (w * q) (q ^ 2) (k + 1)) ∧
      ‖aNuBivarSeries w q‖ ≤ (1 / qPochhammerInf r ‖q ^ 2‖) * ∑' k : ℕ, r ^ k := by
  have hq2 := nsq_lt1 hq; obtain ⟨c0p, _⟩ := norm_qP_ge hr0 hr1 hq2 hwr 0
  rw [aNuBivarSeries_def]; refine sum_tsum_le hr0 hr1 fun k ↦ ?_
  rw [norm_div, one_div_mul_eq_div, show w ^ k * q ^ (k ^ 2 + k) = (w * q) ^ k * q ^ (k ^ 2) by
    ring, norm_mul, norm_pow, norm_pow]
  exact div_le_div₀ (by positivity) ((mulLe1 (by positivity)
    (pow_le_one₀ (norm_nonneg q) hq.le)).trans (pow_le_pow_left₀ (norm_nonneg _) hwr k)) c0p
    (norm_qP_ge hr0 hr1 hq2 hwr (k + 1)).2

/-- Bivariate $q$-series identity $A_\nu(z; q) = \sum_{k=0}^\infty (-q; q^2)_k z^k q^k$ for
$\lVert q \rVert < 1$ and $\lVert z q \rVert < 1$. -/
theorem aNuBivarSeries_eq_tsum_qPochhammer {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    aNuBivarSeries z q = ∑' k : ℕ, qPochhammer (-q) (q ^ 2) k * z ^ k * q ^ k := by
  have hq2 := nsq_lt1 hq; set r : ℝ := ‖z * q‖; have hr0 : 0 ≤ r := norm_nonneg _
  let R : ℂ → ℂ := fun w ↦ ∑' k : ℕ, qPochhammer (-q) (q ^ 2) k * w ^ k * q ^ k
  obtain ⟨c0p, _⟩ := norm_qP_ge hr0 hzq hq2 le_rfl 0
  set c₀ := qPochhammerInf r ‖q ^ 2‖; let Mq := exp (‖-q‖ / (1 - ‖q ^ 2‖))
  have hsh {w : ℂ} (hwr : ‖w * q‖ ≤ r) : ‖w * q ^ 2 * q‖ ≤ r := by
    rw [show w * q ^ 2 * q = (w * q) * q ^ 2 by ring]
    simpa using (nrm_mul_pow_le hq2 _ 1).trans hwr
  have hAb {w : ℂ} (hwr : ‖w * q‖ ≤ r) := sum_aNuT hq hr0 hzq hwr
  have hRb {w : ℂ} (hwr : ‖w * q‖ ≤ r) :
      Summable (fun k : ℕ ↦ qPochhammer (-q) (q ^ 2) k * w ^ k * q ^ k) ∧
        ‖R w‖ ≤ Mq * ∑' k : ℕ, r ^ k := sum_tsum_le hr0 hzq fun k ↦ by
    rw [show qPochhammer (-q) (q ^ 2) k * w ^ k * q ^ k = qPochhammer (-q) (q ^ 2) k * (w * q) ^ k
      by ring, norm_mul, norm_pow]
    exact mul_le_mul (QCalculus.norm_qPochhammer_le_exp (-q) hq2 k)
      (pow_le_pow_left₀ (norm_nonneg _) hwr k) (by positivity) (by positivity)
  have hAs {w : ℂ} (hwr : ‖w * q‖ ≤ r) :
      (1 - w * q) * aNuBivarSeries w q = 1 + w * q ^ 2 * aNuBivarSeries (w * q ^ 2) q := by
    have h1w := one_sub_ne_zero (hwr.trans_lt hzq)
    rw [aNuBivarSeries_def, aNuBivarSeries_def, (hAb hwr).1.tsum_eq_zero_add, mul_add,
      ← tsum_mul_left, ← tsum_mul_left]
    simp only [pow_zero, zero_pow two_ne_zero, zero_add, one_mul, qPochhammer_one]
    rw [mul_div_cancel₀ _ h1w]; congr 1; refine tsum_congr fun j ↦ ?_
    rw [qPochhammer_succ_left (w * q) (q ^ 2) (j + 1)]; field_simp [h1w]; ring_nf
  have hRs {w : ℂ} (hwr : ‖w * q‖ ≤ r) : (1 - w * q) * R w = 1 + w * q ^ 2 * R (w * q ^ 2) := by
    have h0 := (hRb hwr).1.tsum_eq_zero_add; dsimp only [R] at h0 ⊢
    have hsp : (∑' j : ℕ, qPochhammer (-q) (q ^ 2) (j + 1) * w ^ (j + 1) * q ^ (j + 1)) =
        w * q * R w + w * q ^ 2 * R (w * q ^ 2) := by
      dsimp only [R]; rw [← tsum_mul_left, ← tsum_mul_left,
        ← ((hRb hwr).1.mul_left (w * q)).tsum_add ((hRb (hsh hwr)).1.mul_left (w * q ^ 2))]
      exact tsum_congr fun j ↦ by rw [qPochhammer_succ]; ring
    simp only [qPochhammer_zero, pow_zero, mul_one] at h0; linear_combination h0 + hsp
  let Δ : ℂ → ℂ := fun w ↦ aNuBivarSeries w q - R w
  have hit (N : ℕ) {w : ℂ} (hwr : ‖w * q‖ ≤ r) :
      qPochhammer (w * q) (q ^ 2) N * Δ w = w ^ N * q ^ (N ^ 2 + N) * Δ (w * (q ^ 2) ^ N) := by
    induction N generalizing w with | zero => simp [qPochhammer_zero] | succ N ih =>
      have hst : (1 - w * q) * Δ w = w * q ^ 2 * Δ (w * q ^ 2) := by
        dsimp [Δ]; linear_combination hAs hwr - hRs hwr
      rw [show qPochhammer (w * q) (q ^ 2) (N + 1) * Δ w =
          w * q ^ 2 * (qPochhammer (w * q ^ 2 * q) (q ^ 2) N * Δ (w * q ^ 2)) by
        rw [qPochhammer_succ_left, show w * q * q ^ 2 = w * q ^ 2 * q by ring]
        linear_combination qPochhammer (w * q ^ 2 * q) (q ^ 2) N * hst, ih (hsh hwr)]; ring_nf
  let B := (1 / c₀ + Mq) * ∑' k : ℕ, r ^ k
  have hbd (N : ℕ) : c₀ * ‖Δ z‖ ≤ B * r ^ N := by
    have hn := congrArg norm (hit N (le_rfl : ‖z * q‖ ≤ r)); rw [norm_mul, norm_mul] at hn
    have hwrN : ‖z * (q ^ 2) ^ N * q‖ ≤ r := by
      rw [show z * (q ^ 2) ^ N * q = (z * q) * (q ^ 2) ^ N by ring]; exact nrm_mul_pow_le hq2 _ N
    have hΔN : ‖Δ (z * (q ^ 2) ^ N)‖ ≤ B :=
      (norm_sub_le _ _).trans (by dsimp [B]; linear_combination (hAb hwrN).2 + (hRb hwrN).2)
    have hnum : ‖z ^ N * q ^ (N ^ 2 + N)‖ ≤ r ^ N := by
      rw [show z ^ N * q ^ (N ^ 2 + N) = (z * q) ^ N * q ^ (N ^ 2) by ring,
        norm_mul, norm_pow, norm_pow]
      exact mulLe1 (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
    exact (mulLeR (norm_qP_ge hr0 hzq hq2 le_rfl N).2 (norm_nonneg _)).trans (hn.trans_le
      ((mul_le_mul hnum hΔN (norm_nonneg _) (pow_nonneg hr0 N)).trans_eq (mul_comm _ _)))
  have ht : Tendsto (fun N : ℕ ↦ B * r ^ N) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hzq)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right (ge_of_tendsto' ht hbd) c0p))

/-- Univariate mock theta identity $A_\nu(q) = A_{\nu,2}(q)$ for $\lVert q \rVert < 1$. -/
theorem aNuSeries_eq_aNuTwoSeries {q : ℂ} (hq : ‖q‖ < 1) : aNuSeries q = aNuTwoSeries q := by
  rw [← aNuBivarSeries_one, aNuBivarSeries_eq_tsum_qPochhammer hq (by simpa using hq),
    aNuTwoSeries_def]; simp

/-- Univariate mock theta identity $B_\nu(q) = A_{\nu,2}(q)$ for $\lVert q \rVert < 1$. -/
theorem bNuSeries_eq_aNuTwoSeries {q : ℂ} (hq : ‖q‖ < 1) : bNuSeries q = aNuTwoSeries q := by
  rw [← bNuBivarSeries_one, ← aNuTwoBivarSeries_one, bNuBivarSeries_eq_aNuTwoBivarSeries hq]

/-- Univariate mock theta identity $A_\nu(q) = B_\nu(q)$ for $\lVert q \rVert < 1$. -/
theorem aNuSeries_eq_bNuSeries {q : ℂ} (hq : ‖q‖ < 1) : aNuSeries q = bNuSeries q :=
  (aNuSeries_eq_aNuTwoSeries hq).trans (bNuSeries_eq_aNuTwoSeries hq).symm

/-- Univariate identity $\nu(-q) = A_{\nu,2}(q)$ for $\lVert q \rVert < 1$. -/
theorem mockThetaNu_neg_eq_aNuTwoSeries {q : ℂ} (hq : ‖q‖ < 1) :
    mockThetaNu (-q) = aNuTwoSeries q := (aNuSeries_def q).symm ▸ aNuSeries_eq_aNuTwoSeries hq

/-- Univariate identity $\nu(-q) = B_\nu(q)$ for $\lVert q \rVert < 1$. -/
theorem mockThetaNu_neg_eq_bNuSeries {q : ℂ} (hq : ‖q‖ < 1) : mockThetaNu (-q) = bNuSeries q :=
  (aNuSeries_def q).symm ▸ aNuSeries_eq_bNuSeries hq
/-! ### Combinatorial Generating Series and Bivariate Coefficient Equalities -/

private lemma prod_1add_sum {R : Type*} [CommSemiring R] {k : ℕ} (f : ℕ → R) :
    (∏ j ∈ Frge k, (1 + f j)) = ∑ A : {A : Finset ℕ // A ∈ (Frge k).powerset}, ∏ j ∈ A.1, f j :=
  by rw [prod_one_add, univ_eq_attach, sum_attach _ (fun A ↦ ∏ j ∈ A, f j)]
private lemma qP_neg_sum (w Q : ℂ) (k : ℕ) : qPochhammer (-w) Q k =
    ∑ A : {A : Finset ℕ // A ∈ (Frge k).powerset}, ∏ j ∈ A.1, (w * Q ^ j) := by
  rw [← prod_1add_sum]; induction k with | zero => simp [qPochhammer_zero] | succ k ih =>
    rw [qPochhammer_succ, prod_range_succ, ih]; ring
private lemma prod_1add_le {q : ℂ} (hq : ‖q‖ < 1) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℕ)
    (hf : StrictMono f) (k : ℕ) :
    (∏ j ∈ Frge k, (1 + c * ‖q‖ ^ f j)) ≤ exp (c * ∑' j : ℕ, ‖q‖ ^ j) := by
  refine (prod_one_add_le_exp_sum _ fun _ ↦ by positivity).trans (exp_le_exp.mpr ?_)
  rw [← mul_sum]; refine mulLeL ((sum_le_sum fun j _ ↦ pow_le_pow_of_le_one (norm_nonneg q)
    hq.le (hf.id_le j)).trans ((summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum _
    fun _ _ ↦ by positivity)) hc
private lemma hasSum_qPI {Q : ℂ} (hQ : ‖Q‖ < 1) (w : ℂ) :
    (Summable (fun S : Finset ℕ ↦ ‖∏ j ∈ S, (w * Q ^ j)‖) ∧
        (∑' S : Finset ℕ, ‖∏ j ∈ S, (w * Q ^ j)‖) ≤ exp (‖w‖ * ∑' j : ℕ, ‖Q‖ ^ j)) ∧
      HasSum (fun S : Finset ℕ ↦ ∏ j ∈ S, (w * Q ^ j)) (qPochhammerInf (-w) Q) := by
  let B := exp (‖w‖ * ∑' j : ℕ, ‖Q‖ ^ j)
  have hmem (𝓕 : Finset (Finset ℕ)) {M : ℕ} (hM : (𝓕.biUnion id).sup id < M) :
      𝓕 ⊆ (Frge M).powerset := fun S hS ↦ mem_powerset.mpr fun j hj ↦
    Finset.mem_range.mpr <| lt_of_le_of_lt (le_sup (f := id) (mem_biUnion.mpr ⟨S, hS, hj⟩)) hM
  have hB (𝓕 : Finset (Finset ℕ)) : (∑ S ∈ 𝓕, ‖∏ j ∈ S, (w * Q ^ j)‖) ≤ B :=
    ((sum_le_sum_of_subset_of_nonneg (hmem 𝓕 (Nat.lt_succ_self _)) fun _ _ _ ↦
        norm_nonneg _).trans_eq
      ((sum_congr rfl fun _ _ ↦ by simp [norm_prod, norm_pow]).trans (prod_one_add _).symm)).trans
      (prod_1add_le hQ ‖w‖ (norm_nonneg w) id strictMono_id _)
  have hn : Summable fun S : Finset ℕ ↦ ‖∏ j ∈ S, (w * Q ^ j)‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hB
  have hs := hn.of_norm
  have ht := hs.hasSum.comp <| tendsto_atTop_atTop.mpr fun 𝓕 : Finset (Finset ℕ) ↦
    ⟨(𝓕.biUnion id).sup id + 1, fun M hM ↦ hmem 𝓕 hM⟩
  change Tendsto (fun M ↦ ∑ S ∈ (Frge M).powerset, ∏ j ∈ S, (w * Q ^ j)) _ _ at ht
  simp only [show ∀ M, (∑ S ∈ (Frge M).powerset, ∏ j ∈ S, (w * Q ^ j)) = qPochhammer (-w) Q M from
    fun M ↦ by rw [qP_neg_sum, univ_eq_attach, sum_attach _ (fun S ↦ ∏ j ∈ S, (w * Q ^ j))]] at ht
  exact ⟨⟨hn, hn.tsum_le_of_sum_le hB⟩,
    tendsto_nhds_unique ht (tendsto_qPochhammer hQ (-w)) ▸ hs.hasSum⟩
private lemma tsum_biv {α : Type*} {γ : ℕ → Type*} (S : ∀ n : ℕ, Finset (γ n))
    (st : ∀ {n}, γ n → ℕ) (c : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (hc : ∀ (R : Type) [CommSemiring R] (n : ℕ) (φ : ℕ → R),
      (∑ m ∈ Frge (M n), (c m n : R) * φ m) = ∑ y ∈ S n, φ (st y))
    (e : α ≃ Σ n : ℕ, S n) {z q : ℂ} {g : α → ℂ} (hg : Summable fun x ↦ ‖g x‖)
    (hw : ∀ x : α, g x = z ^ st (e x).2.1 * q ^ (e x).1) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Frge (M n), (c m n : ℝ) * ‖z‖ ^ m) * ‖q‖ ^ n) ∧
      (∑' x : α, g x) = ∑' n : ℕ, (∑ m ∈ Frge (M n), (c m n : ℂ) * z ^ m) * q ^ n := by
  have hs (n : ℕ) (y : S n) : g (e.symm ⟨n, y⟩) = z ^ st y.1 * q ^ n := by
    have h := hw (e.symm ⟨n, y⟩); rwa [e.apply_symm_apply] at h
  have hgn := (e.symm.summable_iff (f := fun x ↦ ‖g x‖)).mpr hg
  have hgs := (e.symm.summable_iff (f := g)).mpr hg.of_norm
  refine ⟨((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hgn).2.congr fun n ↦ ?_, ?_⟩
  · rw [tsum_fintype, hc ℝ n (‖z‖ ^ ·), sum_mul, ← sum_coe_sort (S n)]
    exact sum_congr rfl fun y _ ↦ by rw [hs, norm_mul, norm_pow, norm_pow]
  · rw [← e.symm.tsum_eq g]
    refine (hgs.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).trans (tsum_congr fun n ↦ ?_)
    rw [tsum_fintype, hc ℂ n (z ^ ·), sum_mul, ← sum_coe_sort (S n)]
    exact sum_congr rfl fun y _ ↦ hs n y
private abbrev ANu2P := Σ k : ℕ, {A : Finset ℕ // A ∈ (Frge k).powerset}
private def aNu2Inv {n : ℕ} (F : aNuTwoSet n) : ANu2P :=
  ⟨F.1.firstRow, ⟨(Frge F.1.firstRow).filter (2 * · + 1 ∈ F.1.rest.parts),
    mem_powerset.mpr (filter_subset _ _)⟩⟩
private lemma aNu2Sig_ext {u v : Σ n : ℕ, aNuTwoSet n} (h1 : u.1 = v.1)
    (h2 : u.2.1.rest.parts = v.2.1.rest.parts) : u = v := by
  rcases u with ⟨_, _, _⟩; rcases v with ⟨_, _, _⟩; dsimp at h1 h2; subst h1
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (OddFerrersDiagram.eq_of_rest_parts_eq h2)))
private def aNu2Sig : ANu2P ≃ Σ n : ℕ, aNuTwoSet n where
  toFun x := ⟨x.1 + ∑ j ∈ x.2.1, (2 * j + 1), ⟨⟨x.1, ⟨x.2.1.val.map (2 * · + 1),
    fun ha ↦ by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha; omega,
    by rw [← sum_eq_multiset_sum]; omega⟩, by omega,
    fun _ ha ↦ by obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp ha; exact ⟨j, rfl⟩,
    fun _ ha ↦ by obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp ha
                  have := Finset.mem_range.mp (mem_powerset.mp x.2.2 hj); omega⟩,
    mem_aNuTwoSet.mpr (x.2.1.nodup.map fun _ _ h ↦ by omega)⟩⟩
  invFun y := aNu2Inv y.2
  left_inv := fun ⟨k, ⟨A, hA⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (Finset.ext fun j ↦ by
    simp only [aNu2Inv, Finset.mem_filter, Finset.mem_range, Multiset.mem_map, mem_val]
    exact ⟨fun ⟨_, i, hi, heq⟩ ↦ (by omega : i = j) ▸ hi,
      fun hj ↦ ⟨Finset.mem_range.mp (mem_powerset.mp hA hj), j, hj, rfl⟩⟩)))
  right_inv := fun ⟨n, F⟩ ↦ by
    have hp : (aNu2Inv F).2.1.val.map (2 * · + 1) = F.1.rest.parts := by
      refine (Multiset.Nodup.ext ((aNu2Inv F).2.1.nodup.map fun _ _ h ↦ by omega)
        (mem_aNuTwoSet.mp F.2)).mpr fun a ↦ ?_
      simp only [aNu2Inv, Multiset.mem_map, mem_val, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨j, ⟨_, hm⟩, heq⟩ ↦ heq ▸ hm, fun ha ↦ by
        obtain ⟨j, rfl⟩ := F.1.rest_odd a ha; have := F.1.rest_bound _ ha
        exact ⟨j, ⟨by omega, ha⟩, rfl⟩⟩
    exact aNu2Sig_ext (by
      change F.1.firstRow + ∑ j ∈ (aNu2Inv F).2.1, (2 * j + 1) = n
      rw [sum_eq_multiset_sum, hp]; exact F.1.firstRow_add_sum_rest) hp
private lemma tsum_ANu2P {q v : ℂ} (hq : ‖q‖ < 1) (hv : ‖v‖ < 1) (c u : ℂ) :
    let g : ANu2P → ℂ := fun x ↦ c * (∏ j ∈ x.2.1, (u * q ^ (2 * j + 1))) * v ^ x.1
    Summable (fun x ↦ ‖g x‖) ∧
      (∑' x, g x) = ∑' k : ℕ, c * qPochhammer (-u * q) (q ^ 2) k * v ^ k := by
  intro g; have hgn : Summable (fun x : ANu2P ↦ ‖g x‖) := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ((summable_geometric_of_lt_one (norm_nonneg v)
      hv).mul_left (‖c‖ * exp (‖u‖ * ∑' j : ℕ, ‖q‖ ^ j))).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_⟩
    rw [tsum_fintype, show (∑ A : {A // A ∈ (Frge k).powerset}, ‖g ⟨k, A⟩‖) =
        ‖c‖ * (∏ j ∈ Frge k, (1 + ‖u‖ * ‖q‖ ^ (2 * j + 1))) * ‖v‖ ^ k by
      rw [prod_1add_sum, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by dsimp [g]; simp [norm_prod, norm_pow]]
    exact mulLeR (mulLeL (prod_1add_le hq ‖u‖ (norm_nonneg u) (2 * · + 1)
      (fun _ _ h ↦ by dsimp; omega) k) (norm_nonneg c)) (by positivity)
  refine ⟨hgn, ?_⟩; rw [hgn.of_norm.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun k ↦ ?_; rw [tsum_fintype, show -u * q = -(u * q) by ring,
    qP_neg_sum (u * q) (q ^ 2) k, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by dsimp [g]; congr 2; exact prod_congr rfl fun _ _ ↦ by ring
/-- Internal helper `nParts_le` for Section 4 $\nu$-series identities. -/
theorem nParts_le {n : ℕ} (p : ZeroAllowedDistinctPartition n) : p.numParts ≤ n + 1 := by
  rw [ZeroAllowedDistinctPartition.numParts_def]
  have he : (p.parts.erase 0).card ≤ n := (by simp : (p.parts.erase 0).card =
    ∑ _ ∈ p.parts.erase 0, 1).trans_le <| (sum_le_sum fun _ hx ↦ Nat.pos_of_ne_zero
    (Finset.ne_of_mem_erase hx)).trans <| (Finset.sum_le_sum_of_subset
    (erase_subset 0 p.parts)).trans_eq p.sum_eq
  by_cases h0 : 0 ∈ p.parts <;> [(have := Finset.card_erase_add_one h0; omega);
    (rw [Finset.erase_eq_of_notMem h0] at he; omega)]
private lemma sum_filt_mul {α R : Type*} [CommSemiring R] (S : Finset α) (f : α → ℕ)
    {M : ℕ} (hM : ∀ x ∈ S, f x < M) (φ : ℕ → R) :
    (∑ m ∈ Frge M, (((S.filter fun x ↦ f x = m).card : ℕ) : R) * φ m) = ∑ x ∈ S, φ (f x) := by
  rw [← sum_fiberwise_of_maps_to fun x hx ↦ Finset.mem_range.mpr (hM x hx)]
  exact sum_congr rfl fun _ _ ↦ by
    rw [sum_congr rfl fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
/-- Internal helper `sum_aNuB_mul` for Section 4 $\nu$-series identities. -/
theorem sum_aNuB_mul {R : Type*} [CommSemiring R] (n : ℕ) (φ : ℕ → R) :
    (∑ m ∈ Finset.range (n + 1), (aNuBivar m n : R) * φ m) = ∑ p ∈ aNuSet n, φ p.parts.card := by
  simp_rw [aNuBivar_def]
  refine sum_filt_mul (aNuSet n) (·.parts.card) (fun p _ ↦ Nat.lt_succ_of_le ?_) φ
  have hle (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with | empty => simp | cons a s ih =>
      have := h a (Multiset.mem_cons_self a s)
      have := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx); simp; omega
  exact (hle _ fun _ hx ↦ p.parts_pos hx).trans_eq p.parts_sum
/-- Internal helper `sum_aNu2B_mul` for Section 4 $\nu$-series identities. -/
theorem sum_aNu2B_mul {R : Type*} [CommSemiring R] (n : ℕ) (φ : ℕ → R) :
    (∑ m ∈ Finset.range (n + 2), (aNuTwoBivar m n : R) * φ m) =
      ∑ F ∈ aNuTwoSet n, φ F.numRows := by
  simp_rw [aNuTwoBivar_def]; refine sum_filt_mul (aNuTwoSet n) (·.numRows) (fun F hF ↦ ?_) φ
  rw [OddFerrersDiagram.numRows_def]; have := card_rest_le hF; have := F.firstRow_le; omega
/-- Internal helper `sum_bNuB_mul` for Section 4 $\nu$-series identities. -/
theorem sum_bNuB_mul {R : Type*} [CommSemiring R] (n : ℕ) (φ : ℕ → R) :
    (∑ m ∈ Finset.range (n + 2), (bNuBivar m n : R) * φ m) = ∑ p ∈ bNuSet n, φ p.numParts := by
  simp_rw [bNuBivar_def]
  exact sum_filt_mul (bNuSet n) (·.numParts) (fun p _ ↦ Nat.lt_succ_of_le (nParts_le p)) φ

/-- Combinatorial generating-series expansion
$A_{\nu,2}(z; q) = \sum_{n=0}^\infty \left(\sum_{m=0}^{n+1} a_{\nu,2}(m, n) z^m\right) q^n$
for $\lVert q \rVert < 1$ and $z \in \mathbb{C}$, together with absolute summability in $n$. -/
theorem aNuTwoBivarSeries_eq_tsum_aNuTwoBivar {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 2), (aNuTwoBivar m n : ℝ) * ‖z‖ ^ m) *
        ‖q‖ ^ n) ∧
      aNuTwoBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ Finset.range (n + 2), (aNuTwoBivar m n : ℂ) * z ^ m) * q ^ n := by
  obtain ⟨hgn, h1⟩ := tsum_ANu2P hq hq z z
  obtain ⟨hsn, hts⟩ := tsum_biv aNuTwoSet OddFerrersDiagram.numRows aNuTwoBivar (· + 2)
    (fun R _ ↦ sum_aNu2B_mul) aNu2Sig (z := z) (q := q) hgn fun x ↦ by
      rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
      simp only [aNu2Sig, Equiv.coe_fn_mk, OddFerrersDiagram.numRows_def, Multiset.card_map,
        Finset.card_val, pow_add]; ring
  refine ⟨hsn, ?_⟩; dsimp only at h1; rw [aNuTwoBivarSeries_def, ← hts, h1]
  exact tsum_congr fun _ ↦ by ring

/-- Combinatorial generating-series expansion
$A_\nu(z; q) = \sum_{n=0}^\infty \left(\sum_{m=0}^n a_\nu(m, n) z^m\right) q^n$
for $\lVert q \rVert < 1$ and $\lVert z q \rVert < 1$, together with absolute summability in $n$.
-/
theorem aNuBivarSeries_eq_tsum_aNuBivar {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 1), (aNuBivar m n : ℝ) * ‖z‖ ^ m) * ‖q‖ ^ n) ∧
      aNuBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ Finset.range (n + 1), (aNuBivar m n : ℂ) * z ^ m) * q ^ n := by
  obtain ⟨hgn, h1⟩ := tsum_ANu2P hq hzq 1 1
  let e : ANu2P ≃ Σ n : ℕ, aNuSet n :=
    aNu2Sig.trans (Equiv.sigmaCongrRight fun n ↦ (aNuEquivANuTwo n).symm)
  obtain ⟨hsn, hts⟩ := tsum_biv aNuSet (fun p ↦ p.parts.card) aNuBivar (· + 1)
    (fun R _ ↦ sum_aNuB_mul) e (z := z) (q := q) hgn fun x ↦ by
      have hc : (e x).2.1.parts.card = x.1 := by
        have h := firstRow_aNuEquivANuTwo ((aNuEquivANuTwo (aNu2Sig x).1).symm (aNu2Sig x).2)
        rw [Equiv.apply_symm_apply] at h; exact h.symm
      simp only [one_mul, prod_pow_eq_pow_sum, mul_pow, hc]
      change _ = z ^ x.1 * q ^ (x.1 + ∑ j ∈ x.2.1, (2 * j + 1)); rw [pow_add]; ring
  refine ⟨hsn, ?_⟩; dsimp only at h1; rw [aNuBivarSeries_eq_tsum_qPochhammer hq hzq, ← hts, h1]
  exact tsum_congr fun _ ↦ by rw [show (-1 : ℂ) * q = -q by ring]; ring

private abbrev BNuP := Σ _ : ANu2P, Finset ℕ
private def bNuP (k : ℕ) (A S : Finset ℕ) : Finset ℕ :=
  insert k (A.image (k + 1 + ·) ∪ S.image (2 * k + 2 + 2 * ·))
private lemma bNuP_pr {k : ℕ} {A : Finset ℕ} (hAk : ∀ i ∈ A, i < k) (S : Finset ℕ) :
    let P := bNuP k A S
    P.Nonempty ∧ P.card = 1 + A.card + S.card ∧
      (∑ x ∈ P, x) = k + (∑ i ∈ A, (k + 1 + i)) + (∑ j ∈ S, (2 * k + 2 + 2 * j)) ∧
      (∀ x ∈ P, k ≤ x) ∧ (∀ a ∈ P, Odd a → a < 2 * k) := by
  have hk : k ∉ A.image (k + 1 + ·) ∪ S.image (2 * k + 2 + 2 * ·) := by
    simp only [mem_union, mem_image, not_or]; constructor <;> rintro ⟨_, _, _⟩ <;> omega
  have hd : Disjoint (A.image (k + 1 + ·)) (S.image (2 * k + 2 + 2 * ·)) := by
    rw [disjoint_left]; rintro x hx hy; simp only [mem_image] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨_, _, _⟩ := hy; have := hAk i hi; omega
  have hA : Set.InjOn (k + 1 + ·) A := fun _ _ _ _ h ↦ by dsimp at h; omega
  have hS : Set.InjOn (2 * k + 2 + 2 * ·) S := fun _ _ _ _ h ↦ by dsimp at h; omega
  refine ⟨insert_nonempty _ _, by dsimp only [bNuP]; rw [card_insert_of_notMem hk,
    card_union_of_disjoint hd, card_image_of_injOn hA, card_image_of_injOn hS]; ring,
    by dsimp only [bNuP]; rw [sum_insert hk, Finset.sum_union hd, sum_image hA, sum_image hS,
      add_assoc], fun x hx ↦ ?_, fun a ha ⟨_, _⟩ ↦ ?_⟩ <;>
    (simp only [bNuP, mem_insert, mem_union, mem_image] at *; rcases ‹_› with rfl | ⟨i, hi, rfl⟩ |
      ⟨_, _, rfl⟩ <;> [(try omega); (try (have := hAk i hi; omega)); omega])
private lemma bNuSig_ext {u v : Σ n : ℕ, bNuSet n} (h1 : u.1 = v.1)
    (h2 : u.2.1.parts = v.2.1.parts) : u = v := by
  rcases u with ⟨_, _, _⟩; rcases v with ⟨_, _, _⟩; dsimp at h1 h2; subst h1
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (ZeroAllowedDistinctPartition.ext h2)))
private def bNuSig : BNuP ≃ Σ n : ℕ, bNuSet n where
  toFun x :=
    let hp := bNuP_pr (fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp x.1.2.2 hi)) x.2
    let p : ZeroAllowedDistinctPartition _ := ⟨bNuP x.1.1 x.1.2.1 x.2, hp.1, hp.2.2.1⟩
    have hm : p.smallestPart = x.1.1 := le_antisymm
      (p.smallestPart_le_of_mem (mem_insert_self _ _)) (hp.2.2.2.1 _ p.smallestPart_mem)
    ⟨_, ⟨p, mem_bNuSet.mpr fun a ha ho ↦ by rw [hm]; exact hp.2.2.2.2 a ha ho⟩⟩
  invFun y := let k := y.2.1.smallestPart
    ⟨⟨k, ⟨(Frge k).filter (k + 1 + · ∈ y.2.1.parts), mem_powerset.mpr (filter_subset _ _)⟩⟩,
      (y.2.1.parts.filter (2 * k + 2 ≤ ·)).image fun x ↦ (x - (2 * k + 2)) / 2⟩
  left_inv := fun ⟨⟨k, ⟨A, hA⟩⟩, S⟩ ↦ by
    have hAk : ∀ i ∈ A, i < k := fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp hA hi)
    have hp := bNuP_pr hAk S
    let p : ZeroAllowedDistinctPartition _ := ⟨bNuP k A S, hp.1, hp.2.2.1⟩
    have hm : p.smallestPart = k := le_antisymm
      (p.smallestPart_le_of_mem (mem_insert_self k _)) (hp.2.2.2.1 _ p.smallestPart_mem)
    have hAe : ((Frge p.smallestPart).filter fun i ↦ p.smallestPart + 1 + i ∈ bNuP k A S) =
        A := by
      rw [hm]; ext i
      simp only [Finset.mem_filter, Finset.mem_range, bNuP, mem_insert, mem_union, mem_image]
      refine ⟨fun ⟨_, hm'⟩ ↦ ?_, fun hi ↦ ⟨hAk i hi, Or.inr (Or.inl ⟨i, hi, rfl⟩)⟩⟩
      rcases hm' with _ | ⟨i', hi', _⟩ | ⟨_, _, _⟩ <;>
        [omega; exact (by omega : i' = i) ▸ hi'; omega]
    have hpe {x y : ANu2P} (hk : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
      rcases x with ⟨_, _, _⟩; rcases y with ⟨_, _, _⟩; dsimp at hk h2; subst hk
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))
    refine Sigma.ext (hpe hm hAe) (heq_of_eq ?_)
    change ((bNuP k A S).filter (2 * p.smallestPart + 2 ≤ ·)).image
      (fun u ↦ (u - (2 * p.smallestPart + 2)) / 2) = S
    rw [hm]; ext j; simp only [mem_image, Finset.mem_filter, bNuP, mem_insert, mem_union]
    refine ⟨?_, fun hj ↦ ⟨2 * k + 2 + 2 * j, ⟨Or.inr (Or.inr ⟨j, hj, rfl⟩), by omega⟩, by omega⟩⟩
    rintro ⟨u, ⟨hu, _⟩, rfl⟩; rcases hu with rfl | ⟨i, hi, rfl⟩ | ⟨j', hj', rfl⟩ <;>
      [omega; (have := hAk i hi; omega);
        rwa [show (2 * k + 2 + 2 * j' - (2 * k + 2)) / 2 = j' by omega]]
  right_inv := fun ⟨n, p⟩ ↦ by
    set k := p.1.smallestPart; set A := (Frge k).filter (k + 1 + · ∈ p.1.parts)
    set S := (p.1.parts.filter (2 * k + 2 ≤ ·)).image fun x ↦ (x - (2 * k + 2)) / 2
    have hev {u : ℕ} (hu : u ∈ p.1.parts) (hg : 2 * k ≤ u) : Even u := by
      by_contra hne; have := mem_bNuSet.mp p.2 u hu (Nat.not_even_iff_odd.mp hne); omega
    have hP : bNuP k A S = p.1.parts := Finset.ext fun x ↦ by
      simp only [bNuP, mem_insert, mem_union, mem_image, A, S, Finset.mem_filter,
        Finset.mem_range]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (rfl | ⟨_, ⟨_, hm⟩, rfl⟩ | ⟨_, ⟨u, ⟨hu, _⟩, rfl⟩, rfl⟩)
        · exact p.1.smallestPart_mem
        · exact hm
        · obtain ⟨m, rfl⟩ := hev hu (by omega)
          rwa [show 2 * k + 2 + 2 * ((m + m - (2 * k + 2)) / 2) = m + m by omega]
      · rcases eq_or_lt_of_le (p.1.smallestPart_le_of_mem hx) with rfl | _
        · exact Or.inl rfl
        · rcases le_or_gt x (2 * k) with _ | _
          · exact Or.inr (Or.inl ⟨x - (k + 1), ⟨by omega,
              by rwa [show k + 1 + (x - (k + 1)) = x by omega]⟩, by omega⟩)
          · obtain ⟨m, rfl⟩ := hev hx (by omega)
            exact Or.inr (Or.inr ⟨(m + m - (2 * k + 2)) / 2, ⟨m + m, ⟨hx, by omega⟩, rfl⟩, by
              omega⟩)
    have hs := (bNuP_pr (k := k) (A := A)
      (fun _ hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1) S).2.2.1
    exact bNuSig_ext (by rwa [hP, p.1.sum_eq, eq_comm] at hs) hP

/-- Combinatorial generating-series expansion
$B_\nu(z; q) = \sum_{n=0}^\infty \left(\sum_{m=0}^{n+1} b_\nu(m, n) z^m\right) q^n$
for $\lVert q \rVert < 1$ and $z \in \mathbb{C}$, together with absolute summability in $n$. -/
theorem bNuBivarSeries_eq_tsum_bNuBivar {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ ↦ (∑ m ∈ Finset.range (n + 2), (bNuBivar m n : ℝ) * ‖z‖ ^ m) * ‖q‖ ^ n) ∧
      bNuBivarSeries z q =
        ∑' n : ℕ, (∑ m ∈ Finset.range (n + 2), (bNuBivar m n : ℂ) * z ^ m) * q ^ n := by
  have hq2 := nsq_lt1 hq
  let g : BNuP → ℂ := fun x ↦ z ^ (1 + x.1.2.1.card + x.2.card) *
    q ^ (x.1.1 + (∑ i ∈ x.1.2.1, (x.1.1 + 1 + i)) + (∑ j ∈ x.2, (2 * x.1.1 + 2 + 2 * j)))
  have hgp (x : ANu2P) (S : Finset ℕ) : g ⟨x, S⟩ = z * q ^ x.1 *
      (∏ i ∈ x.2.1, (z * q ^ (x.1 + 1 + i))) *
      (∏ j ∈ S, (z * q ^ (2 * x.1 + 2) * (q ^ 2) ^ j)) := by
    rcases x with ⟨k, ⟨A, _⟩⟩; dsimp only [g]
    rw [show (∏ i ∈ A, (z * q ^ (k + 1 + i))) = z ^ A.card * q ^ (∑ i ∈ A, (k + 1 + i)) by
        rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum],
      show (∏ j ∈ S, (z * q ^ (2 * k + 2) * (q ^ 2) ^ j)) = z ^ S.card *
          q ^ (∑ j ∈ S, (2 * k + 2 + 2 * j)) by rw [prod_congr rfl fun j _ ↦ (by ring :
            z * q ^ (2 * k + 2) * (q ^ 2) ^ j = z * q ^ (2 * k + 2 + 2 * j)), prod_mul_distrib,
          prod_const, prod_pow_eq_pow_sum], pow_add, pow_add, pow_add, pow_add, pow_one]; ring
  have hgn : Summable (fun x : BNuP ↦ ‖g x‖) := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    let E₂ := exp (‖z‖ * ∑' j : ℕ, ‖q ^ 2‖ ^ j)
    have hSb (x : ANu2P) : Summable (fun S : Finset ℕ ↦ ‖g ⟨x, S⟩‖) ∧
        (∑' S : Finset ℕ, ‖g ⟨x, S⟩‖) ≤
          ‖z * q ^ x.1 * ∏ i ∈ x.2.1, (z * q ^ (x.1 + 1 + i))‖ * E₂ := by
      have h1 := (hasSum_qPI hq2 (z * q ^ (2 * x.1 + 2))).1
      have hf (S : Finset ℕ) : ‖g ⟨x, S⟩‖ = ‖z * q ^ x.1 * ∏ i ∈ x.2.1, (z * q ^ (x.1 + 1 + i))‖ *
          ‖∏ j ∈ S, (z * q ^ (2 * x.1 + 2) * (q ^ 2) ^ j)‖ := by rw [hgp, norm_mul]
      refine ⟨(h1.1.mul_left _).congr fun S ↦ (hf S).symm, ?_⟩; rw [tsum_congr hf, tsum_mul_left]
      exact mulLeL (h1.2.trans (exp_le_exp.mpr <| mulLeR (nrm_mul_pow_le hq z (2 * x.1 + 2))
        (tsum_nonneg fun _ ↦ by positivity))) (norm_nonneg _)
    refine ⟨fun x ↦ (hSb x).1, ?_⟩
    rw [summable_sigma_of_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ((summable_geometric_of_lt_one (norm_nonneg q)
      hq).mul_left (‖z‖ * exp (‖z‖ * ∑' j : ℕ, ‖q‖ ^ j) * E₂)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_⟩
    rw [tsum_fintype]; refine (sum_le_sum fun A _ ↦ (hSb ⟨k, A⟩).2).trans ?_
    rw [← sum_mul, show (∑ A : {A // A ∈ (Frge k).powerset},
        ‖z * q ^ k * ∏ i ∈ A.1, (z * q ^ (k + 1 + i))‖) =
        ‖z‖ * ‖q‖ ^ k * ∏ i ∈ Frge k, (1 + ‖z‖ * ‖q‖ ^ (k + 1 + i)) by
      rw [prod_1add_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp [norm_pow, norm_prod],
      show ‖z‖ * exp (‖z‖ * ∑' j : ℕ, ‖q‖ ^ j) * E₂ * ‖q‖ ^ k =
        ‖z‖ * ‖q‖ ^ k * exp (‖z‖ * ∑' j : ℕ, ‖q‖ ^ j) * E₂ by ring]
    gcongr; exact prod_1add_le hq ‖z‖ (norm_nonneg z) (k + 1 + ·) (fun _ _ h ↦ by dsimp; omega) k
  obtain ⟨hsn, hts⟩ := tsum_biv bNuSet ZeroAllowedDistinctPartition.numParts bNuBivar (· + 2)
    (fun R _ ↦ sum_bNuB_mul) bNuSig (z := z) (q := q) hgn fun x ↦ by
      have hc := (bNuP_pr (fun _ hi ↦ Finset.mem_range.mp (mem_powerset.mp x.1.2.2 hi)) x.2).2.1
      change g x = z ^ (bNuSig x).2.1.numParts * q ^ _
      rw [ZeroAllowedDistinctPartition.numParts_def]
      dsimp only [bNuSig, Equiv.coe_fn_mk, g]; rw [hc]
  have h1 : (∑' x : BNuP, g x) = bNuBivarSeries z q := by
    have hn := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hgn
    have hx : Summable (fun x : ANu2P ↦ ∑' S : Finset ℕ, g ⟨x, S⟩) :=
      Summable.of_norm_bounded hn.2 fun x ↦ norm_tsum_le_tsum_norm (hn.1 x)
    rw [hgn.of_norm.tsum_sigma' (fun x ↦ (hn.1 x).of_norm),
      hx.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), bNuBivarSeries_def]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, show -z * q ^ (k + 1) = -(z * q ^ (k + 1)) by ring,
      qP_neg_sum (z * q ^ (k + 1)) q k, mul_sum, sum_mul]
    refine sum_congr rfl fun A _ ↦ ?_
    have hS := (hasSum_qPI hq2 (z * q ^ (2 * k + 2))).2.tsum_eq; simp_rw [hgp ⟨k, A⟩]
    rw [tsum_mul_left, show -z * q ^ (2 * k + 2) = -(z * q ^ (2 * k + 2)) by ring, ← hS]
    congr 2; exact prod_congr rfl fun _ _ ↦ by ring
  exact ⟨hsn, h1.symm.trans hts⟩

/-- Internal helper `nu_eq_tsum_eq` for Section 4 $\nu$-series identities. -/
theorem nu_eq_tsum_eq {a b : ℕ → ℂ} (ha : Summable fun n ↦ ‖a n‖ * (1 / 2 : ℝ) ^ n)
    (hb : Summable fun n ↦ ‖b n‖ * (1 / 2 : ℝ) ^ n)
    (heq : ∀ z : ℂ, ‖z‖ < 1 / 2 → (∑' n, a n * z ^ n) = ∑' n, b n * z ^ n) : a = b := by
  have hp {c : ℕ → ℂ} (hc : Summable fun n ↦ ‖c n‖ * (1 / 2 : ℝ) ^ n) : HasFPowerSeriesAt
      (fun z ↦ ∑' n, c n * z ^ n) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [mem_ball, dist_zero_right] at hz
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add, mul_comm (z ^ _)]
    exact (Summable.of_norm_bounded hc fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mulLeL (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg _)).hasSum
  exact (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ a b).mp <|
    (hp ha).eq_formalMultilinearSeries_of_eventually (hp hb) <| by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      rw [mem_ball, dist_zero_right] at hz; exact heq z hz


end Papers.arxiv_2202_03329
