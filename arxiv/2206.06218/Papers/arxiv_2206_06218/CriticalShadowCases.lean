module

public import Papers.arxiv_2206_06218.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical Shadow Cases `3 ≤ r ≤ s + 1` and `r = 0`

This module provides shared counting helpers and proves Cases 1 (`3 ≤ r ≤ s + 1`) and 2 (`r = 0`)
of the critical-shadow bound (`ν(∂ ℱ) = s + 1`) for Hongliang Lu and Xuechun Zhang, *"A proof of
Frankl-Kupavskii's conjecture on edge-union condition"* (`arXiv:2206.06218v2`), anchored to
`main.tex`:

1. **Shared helpers**: triple shadow inclusion, shifted minimum-element insertion, disjoint
   transversal-triple counting (`card_disjoint_biUnion_transversal`), and disjoint pair-triple
   counting (`card_disjoint_biUnion_pairs`).
2. **Case 1 (`3 ≤ r ≤ s + 1`)**: `case1_critical_shadow` bounds `#ℱ ≤ extremalBound n s` via
   shifted `2`-graph containment, secant convexity of the cubic upper bound on `[3, s + 1]`, and
   exact endpoint comparisons at `r = 3` and `r = s + 1`.
3. **Case 2 (`r = 0`)**: `case2_critical_shadow` establishes Claims 1 and 2 on the offset nested
   matching `finOffsetNestedMatching n 1 (s + 1)`, handles the small cases `s = 3` (`84 - 50 ≤ 35`
   and `84 - 49 = 35`) and `s = 4` (`165 - 81 = 84`), and proves `#ℱ ≤ #(extremalF3 n s)` for
   `5 ≤ s`.

## Main declarations

- `pair_bc_mem_shadow`, `insert_zero_mem_of_mem_shadow`, `card_triple_of_lt_cs`,
  `triple_mem_powersetCard_finInitialSegment`, `biUnion_triple_eq`, `card_biUnion_sized_two`,
  `card_sdiff_add_le_of_subset`, `card_pair_matching_le_one`, `card_disjoint_biUnion_transversal`:
  shared helpers for the critical-shadow analysis.
- `case1_critical_shadow`: critical-shadow bound when `3 ≤ shiftedCriticalParam (∂ ℱ) ≤ s + 1`.
- `case2_critical_shadow`: critical-shadow bound when `shiftedCriticalParam (∂ ℱ) = 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2206.06218v2`):

- Section 3 (, Case 1, lines 360–402): `case1_critical_shadow`.
- Section 3 (, Case 2, Claims 1–2, lines 448–496): `case2_critical_shadow`.
-/

public section

namespace Papers.arxiv_2206_06218

open Finset
open scoped FinsetFamily Nat

/-! ### 1. Shared rational-binomial, triple-shadow, and matching-counting helpers -/

private lemma choose_two_cast_rat_cs (m : ℕ) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have h : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
      exact (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hq : ((m + 1).choose 2 : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢; linarith

private lemma choose_three_cast_rat_cs (m : ℕ) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  rcases m with _ | _ | m
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    have hdesc : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    rw [hdesc, show (3)! = 6 by decide] at h
    have hq : (6 : ℚ) * ((m + 2).choose 3 : ℚ) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h.symm
    push_cast at hq ⊢; linarith

/-- Dropping the smallest element `a` from `{a, b, c}` (`a < b < c`) yields `{b, c} ∈ ∂ ℱ`. -/
theorem pair_bc_mem_shadow {n : ℕ} {ℱ : Finset (Finset (Fin n))} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (he : ({a, b, c} : Finset (Fin n)) ∈ ℱ) :
    ({b, c} : Finset (Fin n)) ∈ ∂ ℱ := by
  refine mem_shadow_iff_insert_mem.mpr ⟨a, ?_, he⟩
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨hab.ne, (hab.trans hbc).ne⟩

/-- In a left-compressed family `ℱ` on `Fin n` (`0 < n`), inserting `0` into `e ∈ ∂ ℱ` (`0 ∉ e`)
stays in `ℱ`. -/
theorem insert_zero_mem_of_mem_shadow {n : ℕ} (hn : 0 < n) {ℱ : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed ℱ) {e : Finset (Fin n)} (he : e ∈ ∂ ℱ) (h0 : (⟨0, hn⟩ : Fin n) ∉ e) :
    insert ⟨0, hn⟩ e ∈ ℱ :=
  (mem_vertexLink.mp (by
    rw [vertexLink_zero_eq_deleteVertices_shadow hn hlc]
    exact mem_deleteVertices.mpr ⟨he, disjoint_singleton_right.mpr h0⟩)).2

/-- Strictly increasing triples `a < b < c` have cardinality `3`. -/
theorem card_triple_of_lt_cs {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : #({a, b, c} : Finset α) = 3 := by
  rw [card_insert_of_notMem, card_pair hbc.ne]
  simp [hab.ne, (hab.trans hbc).ne]

/-- If `a < b < c` and `c.val < k`, then `{a, b, c} ∈ (finInitialSegment n k).powersetCard 3`. -/
theorem triple_mem_powersetCard_finInitialSegment {n k : ℕ} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) (hc : c.val < k) :
    ({a, b, c} : Finset (Fin n)) ∈ (finInitialSegment n k).powersetCard 3 := by
  refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, card_triple_of_lt_cs hab hbc⟩
  rw [mem_finInitialSegment]
  simp only [mem_insert, mem_singleton] at hx
  have h1 : a.val < b.val := hab
  have h2 : b.val < c.val := hbc
  rcases hx with rfl | rfl | rfl <;> omega

/-- Union of a three-element collection `{a, b, c}`. -/
theorem biUnion_triple_eq {α : Type*} [DecidableEq α] (a b c : Finset α) :
    ({a, b, c} : Finset (Finset α)).biUnion id = a ∪ b ∪ c := by
  ext x
  simp only [mem_biUnion, mem_insert, mem_singleton, id_eq, mem_union]
  exact ⟨fun ⟨s, hs, hx⟩ ↦ hs.elim (fun h ↦ Or.inl (Or.inl (h ▸ hx)))
      fun h' ↦ h'.elim (fun h ↦ Or.inl (Or.inr (h ▸ hx))) (fun h ↦ Or.inr (h ▸ hx)),
    fun hx ↦ hx.elim (fun h ↦ h.elim (fun h1 ↦ ⟨a, Or.inl rfl, h1⟩)
      (fun h2 ↦ ⟨b, Or.inr (Or.inl rfl), h2⟩)) (fun h3 ↦ ⟨c, Or.inr (Or.inr rfl), h3⟩)⟩

/-- Union cardinality of a `2`-uniform pairwise-disjoint matching `ℳ`. -/
theorem card_biUnion_sized_two {α : Type*} [DecidableEq α] {ℳ : Finset (Finset α)}
    (hsz : (ℳ : Set (Finset α)).Sized 2) (hpd : (ℳ : Set (Finset α)).PairwiseDisjoint id) :
    #(ℳ.biUnion id) = 2 * #ℳ := by
  rw [card_biUnion hpd]
  have hsum : ∑ u ∈ ℳ, #(id u) = ∑ _u ∈ ℳ, 2 := sum_congr rfl fun u hu ↦ hsz hu
  rw [hsum]; simp [mul_comm]

/-- Disjointness of `B` and `ℱ` inside `U` yields `#ℱ + #B ≤ #U`. -/
theorem card_sdiff_add_le_of_subset {α : Type*} {ℱ U B : Finset α}
    (hℱU : ℱ ⊆ U) (hBU : B ⊆ U) (hdisj : Disjoint B ℱ) : #ℱ + #B ≤ #U := by
  classical
  have hle := card_le_card (union_subset hℱU hBU)
  rwa [card_union_of_disjoint hdisj.symm] at hle

/-- Contradiction from two disjoint distinct members in a family with `setMatchingNum ≤ 1`. -/
theorem card_pair_matching_le_one {α : Type*} {ℱ : Finset (Finset α)}
    {f₁ f₂ : Finset α} (h1 : f₁ ∈ ℱ) (h2 : f₂ ∈ ℱ) (hd : Disjoint f₁ f₂) (hne : f₁ ≠ f₂)
    (hν : setMatchingNum ℱ ≤ 1) : False := by
  classical
  have hM : IsSetMatching {f₁, f₂} ℱ := by
    rw [isSetMatching_iff]
    refine ⟨fun g hg ↦ ?_, fun g₁ hg₁ g₂ hg₂ hgn ↦ ?_⟩
    · rcases mem_insert.mp hg with rfl | hg'
      · exact h1
      · exact mem_singleton.mp hg' ▸ h2
    · rcases mem_insert.mp hg₁ with rfl | hg₁' <;> rcases mem_insert.mp hg₂ with rfl | hg₂'
      · exact (hgn rfl).elim
      · exact mem_singleton.mp hg₂' ▸ hd
      · exact mem_singleton.mp hg₁' ▸ hd.symm
      · rw [mem_singleton.mp hg₁', mem_singleton.mp hg₂'] at hgn; exact (hgn rfl).elim
  have hle := le_setMatchingNum_of_isSetMatching hM
  rw [card_pair hne] at hle
  omega

/-- Counting non-`ℱ` transversal `3`-sets across edge triples from a matching `ℳ`. -/
theorem card_disjoint_biUnion_transversal {α : Type*} [DecidableEq α]
    {ℳ ℱ : Finset (Finset α)} (hsz : (ℳ : Set (Finset α)).Sized 2)
    (hpd : (ℳ : Set (Finset α)).PairwiseDisjoint id)
    (hclaim : ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, ∀ e₃ ∈ ℳ, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1) :
    let F_triple : Finset (Finset α) :=
      (ℳ.powersetCard 3).biUnion fun Q ↦
        (((Q.biUnion id).powersetCard 3).filter fun f ↦ ∀ e ∈ Q, ¬ Disjoint f e) \ ℱ
    Disjoint F_triple ℱ ∧ 4 * (#ℳ).choose 3 ≤ #F_triple ∧
      ∀ f ∈ F_triple, f ⊆ ℳ.biUnion id ∧ #f = 3 ∧ #{e ∈ ℳ | ¬ Disjoint f e} = 3 := by
  dsimp only
  set T : Finset (Finset α) → Finset (Finset α) := fun Q ↦
    (((Q.biUnion id).powersetCard 3).filter fun f ↦ ∀ e ∈ Q, ¬ Disjoint f e) \ ℱ
  have hhit_eq : ∀ Q ∈ ℳ.powersetCard 3, ∀ f ∈ T Q, {e ∈ ℳ | ¬ Disjoint f e} = Q := by
    intro Q hQ f hf
    obtain ⟨hQsub, _⟩ := mem_powersetCard.mp hQ
    obtain ⟨hfsub, _⟩ := mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp hf).1).1
    have hfhit : ∀ e ∈ Q, ¬ Disjoint f e := (mem_filter.mp (mem_sdiff.mp hf).1).2
    ext e; simp only [mem_filter]
    refine ⟨fun ⟨heℳ, hnd⟩ ↦ ?_, fun heQ ↦ ⟨hQsub heQ, hfhit e heQ⟩⟩
    obtain ⟨x, hxf, hxe⟩ := not_disjoint_iff.mp hnd
    obtain ⟨e', he'Q, hxe'⟩ := mem_biUnion.mp (hfsub hxf)
    by_contra hneQ
    exact disjoint_left.mp (hpd heℳ (hQsub he'Q) (fun h ↦ hneQ (h ▸ he'Q))) hxe hxe'
  have hpd_T : (ℳ.powersetCard 3 : Set (Finset (Finset α))).PairwiseDisjoint T :=
    fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ disjoint_left.mpr fun f hf₁ hf₂ ↦
      hne ((hhit_eq Q₁ (mem_coe.mp hQ₁) f hf₁).symm.trans (hhit_eq Q₂ (mem_coe.mp hQ₂) f hf₂))
  have hT_ge : ∀ Q ∈ ℳ.powersetCard 3, 4 ≤ #(T Q) := by
    intro Q hQ
    obtain ⟨hQsub, hQ3⟩ := mem_powersetCard.mp hQ
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hQ3
    have he₁ : e₁ ∈ ℳ := hQsub (mem_insert_self _ _)
    have he₂ : e₂ ∈ ℳ := hQsub (mem_insert_of_mem (mem_insert_self _ _))
    have he₃ : e₃ ∈ ℳ := hQsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hfilt : (((({e₁, e₂, e₃} : Finset (Finset α)).biUnion id).powersetCard 3).filter
        fun f ↦ ∀ e ∈ ({e₁, e₂, e₃} : Finset (Finset α)), ¬ Disjoint f e) =
        ((e₁ ∪ e₂ ∪ e₃).powersetCard 3).filter
          fun f ↦ ¬ Disjoint f e₁ ∧ ¬ Disjoint f e₂ ∧ ¬ Disjoint f e₃ := by
      rw [biUnion_triple_eq]
      ext f; simp only [mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    have h4 := (four_le_card_transversal_three_pairs_sdiff ℱ (hsz he₁) (hsz he₂) (hsz he₃)
      (hpd he₁ he₂ h12) (hpd he₁ he₃ h13) (hpd he₂ he₃ h23)
      (hclaim e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23)).2
    simpa only [T, hfilt] using h4
  refine ⟨disjoint_left.mpr fun f hf ↦ by
      obtain ⟨Q, _, hfQ⟩ := mem_biUnion.mp hf; exact (mem_sdiff.mp hfQ).2, ?_, ?_⟩
  · calc 4 * (#ℳ).choose 3
      _ = ∑ _Q ∈ ℳ.powersetCard 3, 4 := by simp [mul_comm]
      _ ≤ ∑ Q ∈ ℳ.powersetCard 3, #(T Q) := sum_le_sum hT_ge
      _ = #((ℳ.powersetCard 3).biUnion T) := (card_biUnion hpd_T).symm
  · intro f hf
    obtain ⟨Q, hQ, hfQ⟩ := mem_biUnion.mp hf
    obtain ⟨hQsub, hQ3⟩ := mem_powersetCard.mp hQ
    obtain ⟨hfsub, hf3⟩ := mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp hfQ).1).1
    exact ⟨hfsub.trans (biUnion_subset_biUnion_of_subset_left id hQsub), hf3,
      by rw [hhit_eq Q hQ f hfQ, hQ3]⟩

private lemma card_disjoint_biUnion_pairs {α : Type*} [DecidableEq α]
    {ℳ : Finset (Finset α)} (hsz : (ℳ : Set (Finset α)).Sized 2)
    (hpd : (ℳ : Set (Finset α)).PairwiseDisjoint id) :
    let F_pair : Finset (Finset α) :=
      (ℳ.powersetCard 2).biUnion fun P ↦ (P.biUnion id).powersetCard 3
    (#F_pair) = 4 * (#ℳ).choose 2 ∧
      ∀ f ∈ F_pair, f ⊆ ℳ.biUnion id ∧ #f = 3 ∧ #{e ∈ ℳ | ¬ Disjoint f e} = 2 := by
  dsimp only
  set S : Finset (Finset α) → Finset (Finset α) := fun P ↦ (P.biUnion id).powersetCard 3
  have hhit_eq : ∀ P ∈ ℳ.powersetCard 2, ∀ f ∈ S P, {e ∈ ℳ | ¬ Disjoint f e} = P := by
    intro P hP f hf
    obtain ⟨hPsub, hP2⟩ := mem_powersetCard.mp hP
    obtain ⟨hfsub, hf3⟩ := mem_powersetCard.mp hf
    obtain ⟨e₁, e₂, _, rfl⟩ := card_eq_two.mp hP2
    have he₁ : e₁ ∈ ℳ := hPsub (mem_insert_self _ _)
    have he₂ : e₂ ∈ ℳ := hPsub (mem_insert_of_mem (mem_singleton_self _))
    have hhit₁ : ¬ Disjoint f e₁ := fun hd ↦ by
      have hle := (card_le_card (s := f) (t := e₂) fun x hx ↦ by
        obtain ⟨e', he', hxe'⟩ := mem_biUnion.mp (hfsub hx)
        rcases mem_insert.mp he' with rfl | he'2
        · exact (disjoint_left.mp hd hx hxe').elim
        · exact mem_singleton.mp he'2 ▸ hxe').trans_eq (hsz he₂)
      omega
    have hhit₂ : ¬ Disjoint f e₂ := fun hd ↦ by
      have hle := (card_le_card (s := f) (t := e₁) fun x hx ↦ by
        obtain ⟨e', he', hxe'⟩ := mem_biUnion.mp (hfsub hx)
        rcases mem_insert.mp he' with rfl | he'2
        · exact hxe'
        · rw [mem_singleton.mp he'2] at hxe'; exact (disjoint_left.mp hd hx hxe').elim).trans_eq
          (hsz he₁)
      omega
    ext e; simp only [mem_filter, mem_insert, mem_singleton]
    refine ⟨fun ⟨heℳ, hnd⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨he₁, hhit₁⟩)
      (fun h ↦ h ▸ ⟨he₂, hhit₂⟩)⟩
    obtain ⟨x, hxf, hxe⟩ := not_disjoint_iff.mp hnd
    obtain ⟨e', he'P, hxe'⟩ := mem_biUnion.mp (hfsub hxf)
    by_contra hneP
    have hne' : e ≠ e' := by
      rcases mem_insert.mp he'P with rfl | he'2
      · exact fun h ↦ hneP (Or.inl h)
      · rw [mem_singleton.mp he'2]; exact fun h ↦ hneP (Or.inr h)
    exact disjoint_left.mp (hpd heℳ (hPsub he'P) hne') hxe hxe'
  have hpd_S : (ℳ.powersetCard 2 : Set (Finset (Finset α))).PairwiseDisjoint S :=
    fun P₁ hP₁ P₂ hP₂ hne ↦ disjoint_left.mpr fun f hf₁ hf₂ ↦
      hne ((hhit_eq P₁ (mem_coe.mp hP₁) f hf₁).symm.trans (hhit_eq P₂ (mem_coe.mp hP₂) f hf₂))
  have hS_card : ∀ P ∈ ℳ.powersetCard 2, #(S P) = 4 := by
    intro P hP
    obtain ⟨hPsub, hP2⟩ := mem_powersetCard.mp hP
    obtain ⟨e₁, e₂, hne, rfl⟩ := card_eq_two.mp hP2
    have hbiu : ({e₁, e₂} : Finset (Finset α)).biUnion id = e₁ ∪ e₂ := by ext x; simp
    have hd : Disjoint e₁ e₂ :=
      hpd (hPsub (mem_insert_self _ _)) (hPsub (mem_insert_of_mem (mem_singleton_self _))) hne
    have h4 : #(e₁ ∪ e₂) = 4 := by
      rw [card_union_of_disjoint hd, hsz (hPsub (mem_insert_self _ _)),
        hsz (hPsub (mem_insert_of_mem (mem_singleton_self _)))]
    change #((({e₁, e₂} : Finset (Finset α)).biUnion id).powersetCard 3) = 4
    rw [hbiu, card_powersetCard, h4]; decide
  refine ⟨by rw [card_biUnion hpd_S, sum_congr rfl hS_card]; simp [mul_comm], fun f hf ↦ ?_⟩
  obtain ⟨P, hP, hfP⟩ := mem_biUnion.mp hf
  obtain ⟨hPsub, hP2⟩ := mem_powersetCard.mp hP
  obtain ⟨hfsub, hf3⟩ := mem_powersetCard.mp hfP
  exact ⟨hfsub.trans (biUnion_subset_biUnion_of_subset_left id hPsub), hf3,
    by rw [hhit_eq P hP f hfP, hP2]⟩

/-! ### 2. Case 1: `3 ≤ r ≤ s + 1` -/

private def case1Poly (n s : ℕ) (t : ℚ) : ℚ :=
  (1 / 3 : ℚ) * t ^ 3 + ((n : ℚ) / 2 - 1) * t ^ 2 -
    ((n : ℚ) / 2 + 2 * (s : ℚ) ^ 2 + 3 * (s : ℚ) + 1 / 3) * t +
    (4 / 3 : ℚ) * (s : ℚ) ^ 3 + 4 * (s : ℚ) ^ 2 + (11 / 3 : ℚ) * (s : ℚ) + 1

private lemma case1_bound_eq_poly {n s r : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s + 1)
    (hn : 2 * s + 2 ≤ n) :
    ((r.choose 2 * (n - (2 * s + 3 - r)) + (2 * s + 3 - r).choose 3 : ℕ) : ℚ) =
      case1Poly n s (r : ℚ) := by
  push_cast
  rw [choose_two_cast_rat_cs, choose_three_cast_rat_cs,
    Nat.cast_sub (by omega : 2 * s + 3 - r ≤ n), Nat.cast_sub (by omega : r ≤ 2 * s + 3)]
  push_cast; unfold case1Poly; ring

private lemma case1_poly_le_max {n s r : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    (hr3 : 3 ≤ r) (hrs : r ≤ s + 1) :
    case1Poly n s (r : ℚ) ≤ max (case1Poly n s 3) (case1Poly n s ((s + 1 : ℕ) : ℚ)) := by
  have hr3q : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
  have hrsq : (r : ℚ) ≤ (s : ℚ) + 1 := by exact_mod_cast hrs
  have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
  have hnq : 2 * (s : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hn
  have hid :
      (((s : ℚ) + 1 - (r : ℚ)) * case1Poly n s 3 +
          ((r : ℚ) - 3) * case1Poly n s ((s + 1 : ℕ) : ℚ) -
          ((s : ℚ) - 2) * case1Poly n s (r : ℚ)) =
        ((r : ℚ) - 3) * ((s : ℚ) + 1 - (r : ℚ)) * ((s : ℚ) - 2) *
          (((r : ℚ) + (s : ℚ) + 4) / 3 + (n : ℚ) / 2 - 1) := by
    unfold case1Poly; push_cast; ring
  have hnonneg :
      0 ≤ ((r : ℚ) - 3) * ((s : ℚ) + 1 - (r : ℚ)) * ((s : ℚ) - 2) *
        (((r : ℚ) + (s : ℚ) + 4) / 3 + (n : ℚ) / 2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  set M := max (case1Poly n s 3) (case1Poly n s ((s + 1 : ℕ) : ℚ))
  have h1 : ((s : ℚ) + 1 - (r : ℚ)) * case1Poly n s 3 ≤ ((s : ℚ) + 1 - (r : ℚ)) * M :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h2 : ((r : ℚ) - 3) * case1Poly n s ((s + 1 : ℕ) : ℚ) ≤ ((r : ℚ) - 3) * M :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  nlinarith

private lemma case1_poly_max_le_extremal {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n) :
    max (case1Poly n s 3) (case1Poly n s ((s + 1 : ℕ) : ℚ)) ≤ (extremalBound n s : ℚ) := by
  have hF2 : case1Poly n s ((s + 1 : ℕ) : ℚ) = (#(extremalF2 n s) : ℚ) := by
    rw [card_extremalF2_rat (by omega)]; unfold case1Poly; push_cast; ring
  have hF2_le : (#(extremalF2 n s) : ℚ) ≤ (extremalBound n s : ℚ) := by
    exact_mod_cast card_extremalF2_le_extremalBound n s
  have hF3_le : (#(extremalF3 n s) : ℚ) ≤ (extremalBound n s : ℚ) := by
    exact_mod_cast card_extremalF3_le_extremalBound n s
  refine max_le ?_ (hF2.symm ▸ hF2_le)
  by_cases hns : 3 * n ≤ 2 * s ^ 2 + 5 * s
  · have hnsq : 3 * (n : ℚ) ≤ 2 * (s : ℚ) ^ 2 + 5 * (s : ℚ) := by exact_mod_cast hns
    have hdiff : (#(extremalF3 n s) : ℚ) - case1Poly n s 3 =
        2 * (s : ℚ) ^ 2 + 5 * (s : ℚ) - 3 * (n : ℚ) := by
      rw [card_extremalF3_rat (by omega)]; unfold case1Poly; ring
    linarith
  · have hnsq : 2 * (s : ℚ) ^ 2 + 5 * (s : ℚ) < 3 * (n : ℚ) := by
      have : 2 * s ^ 2 + 5 * s < 3 * n := by omega
      exact_mod_cast this
    set t : ℚ := (s : ℚ) - 3
    have ht : 0 ≤ t := by
      have hs3q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
      linarith
    have hs_eq : (s : ℚ) = t + 3 := by ring
    have hcoeff : (0 : ℚ) < (s : ℚ) ^ 2 + (s : ℚ) - 6 := by rw [hs_eq]; nlinarith
    have hdiff : case1Poly n s ((s + 1 : ℕ) : ℚ) - case1Poly n s 3 =
        ((s : ℚ) ^ 2 + (s : ℚ) - 6) / 2 * (n : ℚ) -
          (5 / 3 : ℚ) * (s : ℚ) ^ 3 + (s : ℚ) ^ 2 + (14 / 3 : ℚ) * (s : ℚ) := by
      unfold case1Poly; push_cast; ring
    have hfac : ((s : ℚ) ^ 2 + (s : ℚ) - 6) * (2 * (s : ℚ) ^ 2 + 5 * (s : ℚ)) / 6 -
        (5 / 3 : ℚ) * (s : ℚ) ^ 3 + (s : ℚ) ^ 2 + (14 / 3 : ℚ) * (s : ℚ) =
        (2 * t ^ 4 + 21 * t ^ 3 + 80 * t ^ 2 + 127 * t + 66) / 6 := by
      rw [hs_eq]; ring
    have hlow : (0 : ℚ) < (2 * t ^ 4 + 21 * t ^ 3 + 80 * t ^ 2 + 127 * t + 66) / 6 := by
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : 0 ≤ t ^ 3 := by rw [pow_succ]; exact mul_nonneg ht2 ht
      have ht4 : 0 ≤ t ^ 4 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact mul_nonneg ht2 ht2
      linarith
    have hstep : case1Poly n s 3 ≤ case1Poly n s ((s + 1 : ℕ) : ℚ) := by nlinarith
    exact hstep.trans (hF2.symm ▸ hF2_le)

/-- Case 1 (`3 ≤ r ≤ s + 1`) of Lemma 3.5: if `∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) r`, then
`#ℱ ≤ extremalBound n s`. -/
theorem case1_critical_shadow {n s r : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hsub_A : ∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) r) (hr3 : 3 ≤ r) (hrs : r ≤ s + 1) :
    #ℱ ≤ extremalBound n s := by
  set k : ℕ := 2 * s + 3 - r
  set A : Finset (Finset (Fin n)) := (finInitialSegment n k).powersetCard 3
  set B : Finset (Finset (Fin n)) :=
    ((finInitialSegment n r).powersetCard 2 ×ˢ (univ \ finInitialSegment n k)).image
      fun p ↦ insert p.2 p.1
  have hℱsub : ℱ ⊆ A ∪ B := by
    intro e he
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz he)
    by_cases hck : c.val < k
    · exact mem_union_left B (triple_mem_powersetCard_finInitialSegment hab hbc hck)
    · have hbc_A := (mem_shiftedMatchingGraph_pair_iff hbc).mp
        (hsub_A (pair_bc_mem_shadow hab hbc he))
      have hbr : b.val < r := hbc_A.elim id fun h ↦ by omega
      have ha_r : a.val < r := lt_trans hab hbr
      refine mem_union_right A (mem_image.mpr ⟨({a, b}, c), mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨fun x hx ↦ ?_, card_pair hab.ne⟩,
          mem_sdiff.mpr ⟨mem_univ c, by rw [mem_finInitialSegment]; exact hck⟩⟩, ?_⟩)
      · rw [mem_finInitialSegment]
        rcases mem_insert.mp hx with rfl | hx'
        · exact ha_r
        · exact mem_singleton.mp hx' ▸ hbr
      · ext x; simp only [mem_insert, mem_singleton]; tauto
  have hBcard : #B ≤ r.choose 2 * (n - k) := by
    calc #B
      _ ≤ #((finInitialSegment n r).powersetCard 2 ×ˢ (univ \ finInitialSegment n k)) :=
          card_image_le
      _ = r.choose 2 * (n - k) := by
          rw [card_product, card_powersetCard, card_finInitialSegment_of_le (by omega),
            card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_finInitialSegment_of_le (by omega)]
  have hcard : #ℱ ≤ r.choose 2 * (n - k) + k.choose 3 := by
    have hA : #A = k.choose 3 := by rw [card_powersetCard, card_finInitialSegment_of_le (by omega)]
    calc #ℱ ≤ #(A ∪ B) := card_le_card hℱsub
      _ ≤ #A + #B := card_union_le A B
      _ ≤ r.choose 2 * (n - k) + k.choose 3 := by omega
  have hq : (#ℱ : ℚ) ≤ (extremalBound n s : ℚ) := calc (#ℱ : ℚ)
    _ ≤ ((r.choose 2 * (n - (2 * s + 3 - r)) + (2 * s + 3 - r).choose 3 : ℕ) : ℚ) := by
        exact_mod_cast hcard
    _ = case1Poly n s (r : ℚ) := case1_bound_eq_poly hr3 hrs hn
    _ ≤ max (case1Poly n s 3) (case1Poly n s ((s + 1 : ℕ) : ℚ)) :=
        case1_poly_le_max hs hn hr3 hrs
    _ ≤ (extremalBound n s : ℚ) := case1_poly_max_le_extremal hs hn
  exact_mod_cast hq

/-! ### 3. Case 2: `r = 0` -/

private lemma case2_claim1 {n s : ℕ} (hs : 3 ≤ s) (h2s3 : 2 * s + 3 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℱ)
    (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hℳsub : finOffsetNestedMatching n 1 (s + 1) (by omega) ⊆
      deleteVertices (∂ ℱ) (finInitialSegment n 1)) :
    let ℳ := finOffsetNestedMatching n 1 (s + 1) (by omega)
    ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint ((e₁ ∪ e₂).powersetCard 3) ℱ := by
  dsimp only
  set ℳ := finOffsetNestedMatching n 1 (s + 1) (by omega)
  have hszℳ := sized_finOffsetNestedMatching n 1 (s + 1) (by omega)
  have hpdℳ := pairwiseDisjoint_finOffsetNestedMatching n 1 (s + 1) (by omega)
  have h0_not : ∀ e ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ e := fun e he h0 ↦
    disjoint_left.mp (mem_deleteVertices.mp (hℳsub he)).2 h0
      (mem_finInitialSegment.mpr Nat.zero_lt_one)
  intro e₁ he₁ e₂ he₂ hne
  rw [disjoint_left]
  intro f hf hfℱ
  obtain ⟨hfsub, hf3⟩ := mem_powersetCard.mp hf
  set ℳ' := (ℳ.erase e₁).erase e₂
  have hM'sub : ℳ' ⊆ ℳ := (erase_subset _ _).trans (erase_subset _ _)
  set M := insert f (ℳ'.image (insert (⟨0, by omega⟩ : Fin n)))
  have hMsub : M ⊆ ℱ := fun g hg ↦ by
    rcases mem_insert.mp hg with rfl | hg'
    · exact hfℱ
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hg'
      exact insert_zero_mem_of_mem_shadow (by omega) hlc
        (mem_deleteVertices.mp (hℳsub (hM'sub he))).1 (h0_not e (hM'sub he))
  have hℳ'_card : #ℳ' = s - 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, he₂⟩), card_erase_of_mem he₁,
      card_finOffsetNestedMatching]; omega
  have hMcard : #M ≤ s := calc #M
    _ ≤ #(ℳ'.image (insert (⟨0, by omega⟩ : Fin n))) + 1 := card_insert_le _ _
    _ ≤ #ℳ' + 1 := Nat.add_le_add_right card_image_le 1
    _ = s := by omega
  have hf0 : (⟨0, by omega⟩ : Fin n) ∉ f := fun h0 ↦
    (mem_union.mp (hfsub h0)).elim (h0_not e₁ he₁) (h0_not e₂ he₂)
  have hdisj_f_M' : Disjoint f (ℳ'.biUnion id) := disjoint_left.mpr fun x hxf hxM ↦ by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxM
    have hd := (disjoint_union_left.mpr
      ⟨hpdℳ he₁ (hM'sub he) (mem_erase.mp (mem_of_mem_erase he)).1.symm,
       hpdℳ he₂ (hM'sub he) (mem_erase.mp he).1.symm⟩).mono_left hfsub
    exact disjoint_left.mp hd hxf hxe
  have h0_not_M' : (⟨0, by omega⟩ : Fin n) ∉ ℳ'.biUnion id := fun h ↦ by
    obtain ⟨e, he, h0⟩ := mem_biUnion.mp h; exact h0_not e (hM'sub he) h0
  have hunion_sub : insert (⟨0, by omega⟩ : Fin n) (f ∪ ℳ'.biUnion id) ⊆ M.biUnion id := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < #ℳ')
      exact mem_biUnion.mpr ⟨insert ⟨0, by omega⟩ e₀,
        mem_insert_of_mem (mem_image_of_mem _ he₀), mem_insert_self _ _⟩
    · rcases mem_union.mp hx' with hxf | hxM'
      · exact mem_biUnion.mpr ⟨f, mem_insert_self _ _, hxf⟩
      · obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxM'
        exact mem_biUnion.mpr ⟨insert ⟨0, by omega⟩ e,
          mem_insert_of_mem (mem_image_of_mem _ he), mem_insert_of_mem hxe⟩
  have hbiu_card : #(ℳ'.biUnion id) = 2 * (s - 1) := by
    rw [card_biUnion_sized_two (hszℳ.mono hM'sub) (hpdℳ.subset hM'sub), hℳ'_card]
  have h0not : (⟨0, by omega⟩ : Fin n) ∉ f ∪ ℳ'.biUnion id :=
    fun h ↦ (mem_union.mp h).elim hf0 h0_not_M'
  have hbig : 2 * s + 2 ≤ #(M.biUnion id) := calc 2 * s + 2
    _ = #(insert (⟨0, by omega⟩ : Fin n) (f ∪ ℳ'.biUnion id)) := by
        rw [card_insert_of_notMem h0not, card_union_of_disjoint hdisj_f_M', hf3, hbiu_card]; omega
    _ ≤ #(M.biUnion id) := card_le_card hunion_sub
  have hle := hu.card_biUnion_le_of_subset hMsub hMcard
  omega

private lemma case2_claim2 {n s : ℕ} (hs : 3 ≤ s) (h2s3 : 2 * s + 3 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hℳsub : finOffsetNestedMatching n 1 (s + 1) (by omega) ⊆
      deleteVertices (∂ ℱ) (finInitialSegment n 1)) :
    let ℳ := finOffsetNestedMatching n 1 (s + 1) (by omega)
    ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, ∀ e₃ ∈ ℳ, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      setMatchingNum (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃)) ≤ 1 := by
  dsimp only
  set ℳ := finOffsetNestedMatching n 1 (s + 1) (by omega)
  have hszℳ := sized_finOffsetNestedMatching n 1 (s + 1) (by omega)
  have hpdℳ := pairwiseDisjoint_finOffsetNestedMatching n 1 (s + 1) (by omega)
  have h0_not : ∀ e ∈ ℳ, (⟨0, by omega⟩ : Fin n) ∉ e := fun e he h0 ↦
    disjoint_left.mp (mem_deleteVertices.mp (hℳsub he)).2 h0
      (mem_finInitialSegment.mpr Nat.zero_lt_one)
  intro e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23
  by_contra hgt
  obtain ⟨N', hN', hN'card⟩ := exists_isSetMatching_card_eq_setMatchingNum
    (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃))
  obtain ⟨N, hNN', hN2⟩ := exists_subset_card_eq (by omega : 2 ≤ #N')
  have hN := hN'.subset hNN'
  obtain ⟨f₁, f₂, hfne, rfl⟩ := card_eq_two.mp hN2
  obtain ⟨hf₁ℱ, hf₁sub⟩ := mem_filter.mp (hN.1 (mem_insert_self _ _))
  obtain ⟨hf₂ℱ, hf₂sub⟩ := mem_filter.mp (hN.1 (mem_insert_of_mem (mem_singleton_self _)))
  have hfdisj : Disjoint f₁ f₂ :=
    hN.2 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hfne
  set ℳ' := ((ℳ.erase e₁).erase e₂).erase e₃
  have hM'sub : ℳ' ⊆ ℳ := ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
  set M := insert f₁ (insert f₂ (ℳ'.image (insert (⟨0, by omega⟩ : Fin n))))
  have hMsub : M ⊆ ℱ := fun g hg ↦ by
    rcases mem_insert.mp hg with rfl | hg1
    · exact hf₁ℱ
    · rcases mem_insert.mp hg1 with rfl | hg2
      · exact hf₂ℱ
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hg2
        exact insert_zero_mem_of_mem_shadow (by omega) hlc
          (mem_deleteVertices.mp (hℳsub (hM'sub he))).1 (h0_not e (hM'sub he))
  have hℳ'_card : #ℳ' = s - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, he₃⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨h12.symm, he₂⟩), card_erase_of_mem he₁,
      card_finOffsetNestedMatching]; omega
  have hMcard : #M ≤ s := calc #M
    _ ≤ #(insert f₂ (ℳ'.image (insert (⟨0, by omega⟩ : Fin n)))) + 1 := card_insert_le _ _
    _ ≤ #(ℳ'.image (insert (⟨0, by omega⟩ : Fin n))) + 2 :=
        Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ #ℳ' + 2 := Nat.add_le_add_right card_image_le 2
    _ = s := by omega
  have hdisj_base : Disjoint (f₁ ∪ f₂) (ℳ'.biUnion id) := disjoint_left.mpr fun x hx12 hxM ↦ by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxM
    have hd : Disjoint (insert (⟨0, by omega⟩ : Fin n) (e₁ ∪ e₂ ∪ e₃)) e :=
      disjoint_insert_left.mpr ⟨h0_not e (hM'sub he), disjoint_union_left.mpr
        ⟨disjoint_union_left.mpr
          ⟨hpdℳ he₁ (hM'sub he) (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase he))).1.symm,
           hpdℳ he₂ (hM'sub he) (mem_erase.mp (mem_of_mem_erase he)).1.symm⟩,
         hpdℳ he₃ (hM'sub he) (mem_erase.mp he).1.symm⟩⟩
    exact disjoint_left.mp (hd.mono_left (union_subset hf₁sub hf₂sub)) hx12 hxe
  have hunion_sub : (f₁ ∪ f₂) ∪ ℳ'.biUnion id ⊆ M.biUnion id := by
    intro x hx
    rcases mem_union.mp hx with hx12 | hxM'
    · rcases mem_union.mp hx12 with hx1 | hx2
      · exact mem_biUnion.mpr ⟨f₁, mem_insert_self _ _, hx1⟩
      · exact mem_biUnion.mpr ⟨f₂, mem_insert_of_mem (mem_insert_self _ _), hx2⟩
    · obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxM'
      exact mem_biUnion.mpr ⟨insert ⟨0, by omega⟩ e,
        mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ he)), mem_insert_of_mem hxe⟩
  have hbiu_card : #(ℳ'.biUnion id) = 2 * (s - 2) := by
    rw [card_biUnion_sized_two (hszℳ.mono hM'sub) (hpdℳ.subset hM'sub), hℳ'_card]
  have hbig : 2 * s + 2 ≤ #(M.biUnion id) := calc 2 * s + 2
    _ = #((f₁ ∪ f₂) ∪ ℳ'.biUnion id) := by
        rw [card_union_of_disjoint hdisj_base, card_union_of_disjoint hfdisj,
          hsz hf₁ℱ, hsz hf₂ℱ, hbiu_card]; omega
    _ ≤ #(M.biUnion id) := card_le_card hunion_sub
  have hle := hu.card_biUnion_le_of_subset hMsub hMcard
  omega

private def case2S3ForbidA : Finset (Finset (Fin 9)) :=
  ((univ : Finset (Fin 9)).powersetCard 3).filter fun g ↦
    ∀ x ∈ g, (2 : Fin 9) ≤ x ∨ ((1 : Fin 9) ≤ x ∧ 2 ≤ #(g.filter fun y ↦ (3 : Fin 9) ≤ y))

private def case2S3ForbidB : Finset (Finset (Fin 9)) :=
  ((univ : Finset (Fin 9)).powersetCard 3).filter fun g ↦
    2 ≤ #(g.filter fun y ↦ (5 : Fin 9) ≤ y) ∨
    g ∈ ({{1, 4, 6}, {1, 4, 7}, {1, 3, 7}} : Finset (Finset (Fin 9))) ∨
    ∃ i : Fin 4, ∃ j : Fin 4, i < j ∧
      g ⊆ ({⟨1 + i.val, by omega⟩, ⟨8 - i.val, by omega⟩,
            ⟨1 + j.val, by omega⟩, ⟨8 - j.val, by omega⟩} : Finset (Fin 9))

private lemma card_case2S3ForbidA : #case2S3ForbidA = 50 := by decide

private lemma card_case2S3ForbidB : #case2S3ForbidB = 49 := by decide

private lemma case2_s_eq_three {n : ℕ} (hn : 9 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 3) (hlc : IsLeftCompressed ℱ)
    (hℱsub : ℱ ⊆ (finInitialSegment n 9).powersetCard 3)
    (hclaim1 : ∀ e₁ ∈ finOffsetNestedMatching n 1 4 (by omega),
      ∀ e₂ ∈ finOffsetNestedMatching n 1 4 (by omega), e₁ ≠ e₂ →
        Disjoint ((e₁ ∪ e₂).powersetCard 3) ℱ)
    (hclaim2 : ∀ e₁ ∈ finOffsetNestedMatching n 1 4 (by omega),
      ∀ e₂ ∈ finOffsetNestedMatching n 1 4 (by omega),
      ∀ e₃ ∈ finOffsetNestedMatching n 1 4 (by omega),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
        setMatchingNum (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃)) ≤ 1) :
    #ℱ ≤ #(extremalF3 n 3) := by
  let emb : Fin 9 ↪o Fin n := Fin.castLEOrderEmb hn
  let 𝒢 : Finset (Finset (Fin 9)) :=
    ((univ : Finset (Fin 9)).powersetCard 3).filter fun g ↦ g.map emb.toEmbedding ∈ ℱ
  have hcard_eq : #ℱ = #𝒢 := by
    have hmap_pre : ∀ f ∈ ℱ,
        (f.preimage emb.toEmbedding emb.toEmbedding.injective.injOn).map emb.toEmbedding = f := by
      intro f hf
      have hf9 := (mem_powersetCard.mp (hℱsub hf)).1
      ext y; simp only [mem_map, mem_preimage]
      exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ ha, fun hy ↦
        ⟨⟨y.val, mem_finInitialSegment.mp (hf9 hy)⟩, hy, Fin.ext rfl⟩⟩
    refine Finset.card_nbij'
      (fun f ↦ f.preimage emb.toEmbedding emb.toEmbedding.injective.injOn)
      (fun g ↦ g.map emb.toEmbedding) ?_ (fun _ hg ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp hg)).2)
      (fun f hf ↦ hmap_pre f (mem_coe.mp hf)) (fun _ _ ↦ by ext x; simp [mem_preimage, mem_map])
    intro f hf
    have hfℱ : f ∈ ℱ := mem_coe.mp hf
    have hf3 : #f = 3 := (mem_powersetCard.mp (hℱsub hfℱ)).2
    have hpre3 : #(f.preimage emb.toEmbedding emb.toEmbedding.injective.injOn) = 3 := by
      have h := card_map emb.toEmbedding
        (s := f.preimage emb.toEmbedding emb.toEmbedding.injective.injOn)
      rw [hmap_pre f hfℱ, hf3] at h; exact h.symm
    rw [mem_coe, mem_filter, mem_powersetCard_univ, hmap_pre f hfℱ]
    exact ⟨hpre3, hfℱ⟩
  have h𝒢_notMem_mono : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 9},
      a₁ < b₁ → b₁ < c₁ → a₂ < b₂ → b₂ < c₂ → a₁ ≤ a₂ → b₁ ≤ b₂ → c₁ ≤ c₂ →
      ({a₁, b₁, c₁} : Finset (Fin 9)) ∉ 𝒢 → ({a₂, b₂, c₂} : Finset (Fin 9)) ∉ 𝒢 := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ h1 h1' h2 h2' ha hb hc hnot hmem
    have hm1 : ({a₁, b₁, c₁} : Finset (Fin 9)).map emb.toEmbedding = {emb a₁, emb b₁, emb c₁} := by
      ext x; simp
    have hm2 : ({a₂, b₂, c₂} : Finset (Fin 9)).map emb.toEmbedding = {emb a₂, emb b₂, emb c₂} := by
      ext x; simp
    have hnotℱ : ({emb a₁, emb b₁, emb c₁} : Finset (Fin n)) ∉ ℱ := fun h ↦
      hnot (mem_filter.mpr ⟨mem_powersetCard_univ.mpr (card_triple_of_lt_cs h1 h1'), hm1.symm ▸ h⟩)
    exact notMem_of_isLeftCompressed_triple hlc (emb.lt_iff_lt.mpr h1) (emb.lt_iff_lt.mpr h1')
      (emb.lt_iff_lt.mpr h2) (emb.lt_iff_lt.mpr h2') (emb.le_iff_le.mpr ha)
      (emb.le_iff_le.mpr hb) (emb.le_iff_le.mpr hc) hnotℱ (hm2 ▸ (mem_filter.mp hmem).2)
  have hF3_eq : #(extremalF3 n 3) = 35 := by rw [card_extremalF3 (by omega)]; decide
  have hU_card : #((univ : Finset (Fin 9)).powersetCard 3) = 84 := by decide
  rw [hcard_eq, hF3_eq]
  by_cases h056 : ({0, 5, 6} : Finset (Fin 9)) ∈ 𝒢
  · have h134 : ({1, 3, 4} : Finset (Fin 9)) ∉ 𝒢 := fun hmem ↦ by
      let e₁ : Finset (Fin n) := {⟨1, by omega⟩, ⟨8, by omega⟩}
      let e₂ : Finset (Fin n) := {⟨3, by omega⟩, ⟨6, by omega⟩}
      let e₃ : Finset (Fin n) := {⟨4, by omega⟩, ⟨5, by omega⟩}
      have hne12 : e₁ ≠ e₂ := fun h ↦ by
        have hm : (⟨1, by omega⟩ : Fin n) ∈ e₂ := h ▸ mem_insert_self _ _
        simp only [e₂, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
      have hne13 : e₁ ≠ e₃ := fun h ↦ by
        have hm : (⟨1, by omega⟩ : Fin n) ∈ e₃ := h ▸ mem_insert_self _ _
        simp only [e₃, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
      have hne23 : e₂ ≠ e₃ := fun h ↦ by
        have hm : (⟨3, by omega⟩ : Fin n) ∈ e₃ := h ▸ mem_insert_self _ _
        simp only [e₃, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
      let f₁ := ({0, 5, 6} : Finset (Fin 9)).map emb.toEmbedding
      let f₂ := ({1, 3, 4} : Finset (Fin 9)).map emb.toEmbedding
      have hfdisj : Disjoint f₁ f₂ := (disjoint_map _).mpr (by decide)
      have hfne : f₁ ≠ f₂ := fun h ↦ by
        have hc : #f₂ = 3 := hsz (mem_filter.mp hmem).2
        have hd := hfdisj; rw [h, disjoint_self_iff_empty] at hd; rw [hd, card_empty] at hc; omega
      refine card_pair_matching_le_one (f₁ := f₁) (f₂ := f₂)
        (mem_filter.mpr ⟨(mem_filter.mp h056).2, fun x hx ↦ ?_⟩)
        (mem_filter.mpr ⟨(mem_filter.mp hmem).2, fun x hx ↦ ?_⟩) hfdisj hfne
        (hclaim2 e₁ (mem_finOffsetNestedMatching.mpr ⟨⟨0, by omega⟩, rfl⟩)
          e₂ (mem_finOffsetNestedMatching.mpr ⟨⟨2, by omega⟩, rfl⟩)
          e₃ (mem_finOffsetNestedMatching.mpr ⟨⟨3, by omega⟩, rfl⟩) hne12 hne13 hne23)
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
        · exact mem_insert_of_mem (mem_union_left _
            (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))))
      · obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_insert_self _ _)))
        · exact mem_insert_of_mem (mem_union_right _ (mem_insert_self _ _))
    have hB_disj : Disjoint case2S3ForbidA 𝒢 := disjoint_left.mpr fun g hgB hg𝒢 ↦ by
      obtain ⟨hg3, hgcond⟩ := mem_filter.mp hgB
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (mem_powersetCard.mp hg3).2
      have ha1 : (1 : Fin 9) ≤ a :=
        (hgcond a (mem_insert_self _ _)).elim (le_trans (by decide)) And.left
      have hb3 : (3 : Fin 9) ≤ b := by
        rcases hgcond a (mem_insert_self _ _) with h2a | ⟨_, h2f⟩
        · change 3 ≤ b.val; have : 2 ≤ a.val := h2a; have : a.val < b.val := hab; omega
        · by_contra hlt
          have hsub : ({a, b, c} : Finset (Fin 9)).filter (fun y ↦ (3 : Fin 9) ≤ y) ⊆ {c} :=
            fun y hy ↦ by
              obtain ⟨hy3, hyge⟩ := mem_filter.mp hy
              simp only [mem_insert, mem_singleton] at hy3
              rcases hy3 with rfl | rfl | rfl
              · exact (not_lt.mpr hyge (hab.trans (lt_of_not_ge hlt))).elim
              · exact (not_lt.mpr hyge (lt_of_not_ge hlt)).elim
              · exact mem_singleton_self _
          have hle := (card_le_card hsub).trans_eq (card_singleton c)
          omega
      have hc4 : (4 : Fin 9) ≤ c := by
        change 4 ≤ c.val; have : 3 ≤ b.val := hb3; have : b.val < c.val := hbc; omega
      exact h𝒢_notMem_mono (by decide) (by decide) hab hbc ha1 hb3 hc4 h134 hg𝒢
    have hle := card_sdiff_add_le_of_subset (ℱ := 𝒢) (B := case2S3ForbidA) (filter_subset _ _)
      (filter_subset _ _) hB_disj
    rw [hU_card, card_case2S3ForbidA] at hle; omega
  · have hpair_not : ∀ i j : Fin 4, i < j → ∀ g : Finset (Fin 9), #g = 3 →
        g ⊆ {⟨1 + i.val, by omega⟩, ⟨8 - i.val, by omega⟩,
          ⟨1 + j.val, by omega⟩, ⟨8 - j.val, by omega⟩} → g ∉ 𝒢 := fun i j hij g hg3 hgsub hg𝒢 ↦ by
      let e₁ : Finset (Fin n) := {⟨1 + i.val, by omega⟩, ⟨8 - i.val, by omega⟩}
      let e₂ : Finset (Fin n) := {⟨1 + j.val, by omega⟩, ⟨8 - j.val, by omega⟩}
      have hne : e₁ ≠ e₂ := fun h ↦ by
        have hm : (⟨1 + i.val, by omega⟩ : Fin n) ∈ e₂ := h ▸ mem_insert_self _ _
        simp only [e₂, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
      have hgm : g.map emb.toEmbedding ∈ (e₁ ∪ e₂).powersetCard 3 :=
        mem_powersetCard.mpr ⟨fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
          have hy' := hgsub hy
          simp only [mem_insert, mem_singleton] at hy'
          rcases hy' with rfl | rfl | rfl | rfl
          · exact mem_union_left _ (mem_insert_self _ _)
          · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
          · exact mem_union_right _ (mem_insert_self _ _)
          · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)),
          by rw [card_map, hg3]⟩
      exact disjoint_left.mp (hclaim1 e₁ (mem_finOffsetNestedMatching.mpr ⟨i, by simp [e₁]⟩)
        e₂ (mem_finOffsetNestedMatching.mpr ⟨j, by simp [e₂]⟩) hne) hgm (mem_filter.mp hg𝒢).2
    have h145 : ({1, 4, 5} : Finset (Fin 9)) ∉ 𝒢 :=
      hpair_not ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) {1, 4, 5} (by decide) fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have h136 : ({1, 3, 6} : Finset (Fin 9)) ∉ 𝒢 :=
      hpair_not ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) {1, 3, 6} (by decide) fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hB_disj : Disjoint case2S3ForbidB 𝒢 := disjoint_left.mpr fun g hgB hg𝒢 ↦ by
      obtain ⟨hgU, hcond⟩ := mem_filter.mp hgB
      have hg3 : #g = 3 := (mem_powersetCard.mp hgU).2
      rcases hcond with hge2 | hg4 | ⟨i, j, hij, hgsub⟩
      · obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple hg3
        have hb5 : (5 : Fin 9) ≤ b := by
          by_contra hlt
          have hsub : ({a, b, c} : Finset (Fin 9)).filter (fun y ↦ (5 : Fin 9) ≤ y) ⊆ {c} :=
            fun y hy ↦ by
              obtain ⟨hy3, hyge⟩ := mem_filter.mp hy
              simp only [mem_insert, mem_singleton] at hy3
              rcases hy3 with rfl | rfl | rfl
              · exact (not_lt.mpr hyge (hab.trans (lt_of_not_ge hlt))).elim
              · exact (not_lt.mpr hyge (lt_of_not_ge hlt)).elim
              · exact mem_singleton_self _
          have hle := (card_le_card hsub).trans_eq (card_singleton c)
          omega
        have hc6 : (6 : Fin 9) ≤ c := by
          change 6 ≤ c.val; have : 5 ≤ b.val := hb5; have : b.val < c.val := hbc; omega
        exact h𝒢_notMem_mono (by decide) (by decide) hab hbc (Fin.zero_le a) hb5 hc6 h056 hg𝒢
      · simp only [mem_insert, mem_singleton] at hg4
        rcases hg4 with rfl | rfl | rfl
        · exact h𝒢_notMem_mono (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) h145 hg𝒢
        · exact h𝒢_notMem_mono (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) h145 hg𝒢
        · exact h𝒢_notMem_mono (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) h136 hg𝒢
      · exact hpair_not i j hij g hg3 hgsub hg𝒢
    have hle := card_sdiff_add_le_of_subset (ℱ := 𝒢) (B := case2S3ForbidB) (filter_subset _ _)
      (filter_subset _ _) hB_disj
    rw [hU_card, card_case2S3ForbidB] at hle; omega

private lemma case2_s_eq_four {n : ℕ} (h11 : 11 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 3) (hlc : IsLeftCompressed ℱ)
    (hℱsub : ℱ ⊆ (finInitialSegment n 11).powersetCard 3)
    (hB_no0 : ∃ B ⊆ (finInitialSegment n 11).powersetCard 3,
      Disjoint B ℱ ∧ 80 ≤ #B ∧ ∀ f ∈ B, (⟨0, by omega⟩ : Fin n) ∉ f)
    (hclaim2 : ∀ e₁ ∈ finOffsetNestedMatching n 1 5 (by omega),
      ∀ e₂ ∈ finOffsetNestedMatching n 1 5 (by omega),
      ∀ e₃ ∈ finOffsetNestedMatching n 1 5 (by omega),
      e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
        setMatchingNum (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃)) ≤ 1) :
    #ℱ ≤ #(extremalF3 n 4) := by
  have hF3_eq : #(extremalF3 n 4) = 84 := by rw [card_extremalF3 (by omega)]; decide
  rw [hF3_eq]
  let f₀ : Finset (Fin n) := {⟨0, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩}
  by_cases hf₀ : f₀ ∈ ℱ
  · have h123 : ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) ∉ ℱ :=
      fun hmem ↦ by
        let e₁ : Finset (Fin n) := {⟨1, by omega⟩, ⟨10, by omega⟩}
        let e₂ : Finset (Fin n) := {⟨2, by omega⟩, ⟨9, by omega⟩}
        let e₃ : Finset (Fin n) := {⟨3, by omega⟩, ⟨8, by omega⟩}
        have hne12 : e₁ ≠ e₂ := fun h ↦ by
          have hm : (⟨1, by omega⟩ : Fin n) ∈ e₂ := h ▸ mem_insert_self _ _
          simp only [e₂, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
        have hne13 : e₁ ≠ e₃ := fun h ↦ by
          have hm : (⟨1, by omega⟩ : Fin n) ∈ e₃ := h ▸ mem_insert_self _ _
          simp only [e₃, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
        have hne23 : e₂ ≠ e₃ := fun h ↦ by
          have hm : (⟨2, by omega⟩ : Fin n) ∈ e₃ := h ▸ mem_insert_self _ _
          simp only [e₃, mem_insert, mem_singleton, Fin.ext_iff] at hm; omega
        let f₁ : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
        have hfdisj : Disjoint f₀ f₁ := disjoint_left.mpr fun x hx₀ hx₁ ↦ by
          simp only [f₀, f₁, mem_insert, mem_singleton, Fin.ext_iff] at hx₀ hx₁; omega
        have hfne : f₀ ≠ f₁ := fun h ↦ by
          have hd := hfdisj; rw [h, disjoint_self_iff_empty] at hd
          have hc : #f₁ = 3 := hsz hmem; rw [hd, card_empty] at hc; omega
        refine card_pair_matching_le_one (f₁ := f₀) (f₂ := f₁)
          (mem_filter.mpr ⟨hf₀, fun x hx ↦ ?_⟩) (mem_filter.mpr ⟨hmem, fun x hx ↦ ?_⟩)
          hfdisj hfne
          (hclaim2 e₁ (mem_finOffsetNestedMatching.mpr ⟨⟨0, by omega⟩, rfl⟩)
            e₂ (mem_finOffsetNestedMatching.mpr ⟨⟨1, by omega⟩, rfl⟩)
            e₃ (mem_finOffsetNestedMatching.mpr ⟨⟨2, by omega⟩, rfl⟩) hne12 hne13 hne23)
        · simp only [f₀, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_left _
              (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))))
          · exact mem_insert_of_mem (mem_union_left _
              (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))))
        · simp only [f₁, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_insert_self _ _)))
          · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_insert_self _ _)))
          · exact mem_insert_of_mem (mem_union_right _ (mem_insert_self _ _))
    have h0_mem : ∀ f ∈ ℱ, (⟨0, by omega⟩ : Fin n) ∈ f := fun f hf ↦ by
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz hf)
      by_contra hnot0
      have ha1 : 1 ≤ a.val := by
        by_contra hlt
        have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hnot0 (ha0 ▸ mem_insert_self _ _)
      have h1 : a.val < b.val := hab
      have h2 : b.val < c.val := hbc
      exact notMem_of_isLeftCompressed_triple hlc (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
        hab hbc (by simpa [Fin.le_def] using ha1) (by simp [Fin.le_def]; omega)
        (by simp [Fin.le_def]; omega) h123 hf
    have hlink_sub : vertexLink ℱ ⟨0, by omega⟩ ⊆
        ((finInitialSegment n 11).erase ⟨0, by omega⟩).powersetCard 2 := fun e he ↦ by
      obtain ⟨h0e, hins⟩ := mem_vertexLink.mp he
      obtain ⟨hsub11, hcard3⟩ := mem_powersetCard.mp (hℱsub hins)
      rw [card_insert_of_notMem h0e] at hcard3
      exact mem_powersetCard.mpr ⟨fun x hx ↦ mem_erase.mpr
        ⟨fun hxeq ↦ h0e (hxeq ▸ hx), hsub11 (mem_insert_of_mem hx)⟩, by omega⟩
    have hℱ_eq : #ℱ = #(vertexLink ℱ ⟨0, by omega⟩) := by
      rw [card_vertexLink]; congr 1; ext f; simp only [mem_filter, iff_self_and]; exact h0_mem f
    have hle : #(vertexLink ℱ ⟨0, by omega⟩) ≤ (10 : ℕ).choose 2 :=
      (card_le_card hlink_sub).trans_eq (by
        rw [card_powersetCard, card_erase_of_mem (mem_finInitialSegment.mpr (by dsimp; omega)),
          card_finInitialSegment_of_le h11])
    have h45 : (10 : ℕ).choose 2 = 45 := by decide
    omega
  · obtain ⟨B, hBsub, hBdisj, hB80, hBno0⟩ := hB_no0
    have hf₀_U : f₀ ∈ (finInitialSegment n 11).powersetCard 3 :=
      triple_mem_powersetCard_finInitialSegment (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
        (by dsimp; omega)
    have hle := card_sdiff_add_le_of_subset hℱsub (insert_subset hf₀_U hBsub)
      (disjoint_insert_left.mpr ⟨hf₀, hBdisj⟩)
    rw [card_insert_of_notMem (fun h ↦ hBno0 f₀ h (mem_insert_self _ _)), card_powersetCard,
      card_finInitialSegment_of_le h11] at hle
    have h165 : (11 : ℕ).choose 3 = 165 := by decide
    omega

/-- Case 2 (`r = 0`) of Lemma 3.5: if `setMatchingNum (∂ ℱ) = s + 1` and
`shiftedCriticalParam (∂ ℱ) = 0`, then `#ℱ ≤ extremalBound n s`. -/
theorem case2_critical_shadow {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hshad : setMatchingNum (∂ ℱ) = s + 1) (hr0 : shiftedCriticalParam (∂ ℱ) = 0) :
    #ℱ ≤ extremalBound n s := by
  have hszS := hsz.shadow
  have hlcS := hlc.shadow
  have h2s3 : 2 * s + 3 ≤ n := by
    by_contra hlt
    have h1 := one_le_shiftedCriticalParam_of_eq_two_mul hszS (by omega) (by omega)
    omega
  have hsub_A : ∂ ℱ ⊆ shiftedMatchingGraph n (s + 1) 0 := by
    have h := subset_shiftedMatchingGraph_of_isLeftCompressed hszS hlcS; rwa [hshad, hr0] at h
  have hℱsub : ℱ ⊆ (finInitialSegment n (2 * s + 3)).powersetCard 3 := fun e he ↦ by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz he)
    have hbc_A := (mem_shiftedMatchingGraph_pair_iff hbc).mp
      (hsub_A (pair_bc_mem_shadow hab hbc he))
    exact triple_mem_powersetCard_finInitialSegment hab hbc (by rcases hbc_A with h | h <;> omega)
  have hdel1 : s + 1 ≤ setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 1)) := by
    have h1 := le_setMatchingNum_deleteVertices_add_card (∂ ℱ) (finInitialSegment n 1)
    have h2 := setMatchingNum_deleteVertices_le (∂ ℱ) (finInitialSegment n 1)
    rw [hshad, card_finInitialSegment_of_le (by omega)] at h1
    rw [hshad] at h2
    by_contra hlt
    have hle := le_shiftedCriticalParam (𝒢 := ∂ ℱ) (i := 1) (by omega)
    omega
  generalize hℳ_def : finOffsetNestedMatching n 1 (s + 1) (by omega) = ℳ
  have hℳsub : ℳ ⊆ deleteVertices (∂ ℱ) (finInitialSegment n 1) := by
    rw [← hℳ_def]
    exact finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed
      hszS hlcS hdel1 (by omega)
  have hclaim1_raw := case2_claim1 hs h2s3 hlc hu (hℳ_def.symm ▸ hℳsub)
  have hclaim2_raw := case2_claim2 hs h2s3 hsz hlc hu (hℳ_def.symm ▸ hℳsub)
  have hclaim1 : ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, e₁ ≠ e₂ → Disjoint ((e₁ ∪ e₂).powersetCard 3) ℱ := by
    rw [← hℳ_def]; exact hclaim1_raw
  have hclaim2 : ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, ∀ e₃ ∈ ℳ, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      setMatchingNum (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃)) ≤ 1 := by
    rw [← hℳ_def]; exact hclaim2_raw
  by_cases hs3 : s = 3
  · subst hs3
    have hclaim1' : ∀ e₁ ∈ finOffsetNestedMatching n 1 4 (by omega),
        ∀ e₂ ∈ finOffsetNestedMatching n 1 4 (by omega), e₁ ≠ e₂ →
          Disjoint ((e₁ ∪ e₂).powersetCard 3) ℱ := by
      rw [hℳ_def]; exact hclaim1
    have hclaim2' : ∀ e₁ ∈ finOffsetNestedMatching n 1 4 (by omega),
        ∀ e₂ ∈ finOffsetNestedMatching n 1 4 (by omega),
        ∀ e₃ ∈ finOffsetNestedMatching n 1 4 (by omega),
        e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
          setMatchingNum (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃)) ≤ 1 := by
      rw [hℳ_def]; exact hclaim2
    exact (case2_s_eq_three h2s3 hsz hlc hℱsub hclaim1' hclaim2').trans
      (card_extremalF3_le_extremalBound n 3)
  · have hℳ_card : #ℳ = s + 1 := by rw [← hℳ_def, card_finOffsetNestedMatching]
    have hszℳ : (ℳ : Set (Finset (Fin n))).Sized 2 := by
      rw [← hℳ_def]; exact sized_finOffsetNestedMatching n 1 (s + 1) (by omega)
    have hpdℳ : (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id := by
      rw [← hℳ_def]; exact pairwiseDisjoint_finOffsetNestedMatching n 1 (s + 1) (by omega)
    have hℳ_sub_seg : ℳ.biUnion id ⊆ finInitialSegment n (2 * s + 3) := by
      rw [← hℳ_def]
      exact biUnion_subset.mpr fun e he x hx ↦ by
        obtain ⟨i, rfl⟩ := mem_finOffsetNestedMatching.mp he
        rw [mem_finInitialSegment]
        rcases mem_insert.mp hx with rfl | hx'
        · dsimp; omega
        · rw [mem_singleton.mp hx']; dsimp; omega
    have h0_not_ℳ : (⟨0, by omega⟩ : Fin n) ∉ ℳ.biUnion id := fun h ↦ by
      obtain ⟨e, he, h0⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (mem_deleteVertices.mp (hℳsub he)).2 h0
        (mem_finInitialSegment.mpr Nat.zero_lt_one)
    have hclaim2' : ∀ e₁ ∈ ℳ, ∀ e₂ ∈ ℳ, ∀ e₃ ∈ ℳ, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
        setMatchingNum (ℱ.filter fun f ↦ f ⊆ e₁ ∪ e₂ ∪ e₃) ≤ 1 :=
      fun e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23 ↦
        (setMatchingNum_mono fun f hf ↦ mem_filter.mpr
          ⟨(mem_filter.mp hf).1, (mem_filter.mp hf).2.trans (subset_insert _ _)⟩).trans
          (hclaim2 e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23)
    have hFp := card_disjoint_biUnion_pairs hszℳ hpdℳ
    dsimp only at hFp
    generalize hFp_def :
      ((ℳ.powersetCard 2).biUnion fun P ↦ (P.biUnion id).powersetCard 3) = F_pair at hFp
    obtain ⟨hFp_card, hFp_prop⟩ := hFp
    obtain ⟨F_triple, _, hFt_disj, hFt_card, hFt_prop⟩ :
        ∃ F_triple, F_triple = _ ∧ Disjoint F_triple ℱ ∧ 4 * (#ℳ).choose 3 ≤ #F_triple ∧
          ∀ f ∈ F_triple, f ⊆ ℳ.biUnion id ∧ #f = 3 ∧ #{e ∈ ℳ | ¬ Disjoint f e} = 3 :=
      ⟨_, rfl, card_disjoint_biUnion_transversal hszℳ hpdℳ hclaim2'⟩
    have hFp_disj : Disjoint F_pair ℱ := disjoint_left.mpr fun f hf ↦ by
      rw [← hFp_def] at hf
      obtain ⟨P, hP, hfP⟩ := mem_biUnion.mp hf
      obtain ⟨hPsub, hP2⟩ := mem_powersetCard.mp hP
      obtain ⟨e₁, e₂, hne, rfl⟩ := card_eq_two.mp hP2
      have hbiu : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by ext x; simp
      exact disjoint_left.mp (hclaim1 e₁ (hPsub (mem_insert_self _ _))
        e₂ (hPsub (mem_insert_of_mem (mem_singleton_self _))) hne) (hbiu ▸ hfP)
    have hFpFt_disj : Disjoint F_pair F_triple := disjoint_left.mpr fun f hfp hft ↦ by
      have h2 := (hFp_prop f hfp).2.2
      have h3 := (hFt_prop f hft).2.2
      exact absurd (h2.symm.trans h3) (by decide)
    have hB_sub : F_pair ∪ F_triple ⊆ (finInitialSegment n (2 * s + 3)).powersetCard 3 :=
      fun f hf ↦ (mem_union.mp hf).elim
        (fun h ↦ mem_powersetCard.mpr ⟨(hFp_prop f h).1.trans hℳ_sub_seg, (hFp_prop f h).2.1⟩)
        (fun h ↦ mem_powersetCard.mpr ⟨(hFt_prop f h).1.trans hℳ_sub_seg, (hFt_prop f h).2.1⟩)
    have hB_disj : Disjoint (F_pair ∪ F_triple) ℱ := disjoint_union_left.mpr ⟨hFp_disj, hFt_disj⟩
    have hB_card : 4 * (s + 1).choose 2 + 4 * (s + 1).choose 3 ≤ #(F_pair ∪ F_triple) := by
      rw [card_union_of_disjoint hFpFt_disj, hFp_card, hℳ_card]
      rw [hℳ_card] at hFt_card; omega
    have hB_no0 : ∀ f ∈ F_pair ∪ F_triple, (⟨0, by omega⟩ : Fin n) ∉ f := fun f hf h0 ↦
      (mem_union.mp hf).elim (fun h ↦ h0_not_ℳ ((hFp_prop f h).1 h0))
        (fun h ↦ h0_not_ℳ ((hFt_prop f h).1 h0))
    have htot := card_sdiff_add_le_of_subset hℱsub hB_sub hB_disj
    rw [card_powersetCard, card_finInitialSegment_of_le h2s3] at htot
    by_cases hs4 : s = 4
    · subst hs4
      have h80 : 4 * (4 + 1).choose 2 + 4 * (4 + 1).choose 3 = 80 := by decide
      have hclaim2_4 : ∀ e₁ ∈ finOffsetNestedMatching n 1 5 (by omega),
          ∀ e₂ ∈ finOffsetNestedMatching n 1 5 (by omega),
          ∀ e₃ ∈ finOffsetNestedMatching n 1 5 (by omega),
          e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
            setMatchingNum (ℱ.filter fun f ↦ f ⊆ insert ⟨0, by omega⟩ (e₁ ∪ e₂ ∪ e₃)) ≤ 1 := by
        rw [hℳ_def]; exact hclaim2
      exact (case2_s_eq_four h2s3 hsz hlc hℱsub
        ⟨F_pair ∪ F_triple, hB_sub, hB_disj, by omega, hB_no0⟩ hclaim2_4).trans
        (card_extremalF3_le_extremalBound n 4)
    · have hle_F3 : #ℱ ≤ #(extremalF3 n s) := by
        rw [card_extremalF3 (by omega)]
        have hq : (#ℱ : ℚ) ≤ ((2 * s + 1).choose 3 : ℚ) := by
          have htot_q : (#ℱ : ℚ) + 4 * ((s + 1).choose 2 : ℚ) + 4 * ((s + 1).choose 3 : ℚ) ≤
              ((2 * s + 3).choose 3 : ℚ) := by
            have hnat :
                #ℱ + 4 * (s + 1).choose 2 + 4 * (s + 1).choose 3 ≤ (2 * s + 3).choose 3 := by
              omega
            exact_mod_cast hnat
          rw [choose_two_cast_rat_cs, choose_three_cast_rat_cs, choose_three_cast_rat_cs] at htot_q
          rw [choose_three_cast_rat_cs]
          push_cast at htot_q ⊢
          have hs5q : (5 : ℚ) ≤ (s : ℚ) := by exact_mod_cast (by omega : 5 ≤ s)
          have hdiff : ((2 * (s : ℚ) + 3) * (2 * (s : ℚ) + 3 - 1) * (2 * (s : ℚ) + 3 - 2) / 6 -
              4 * (((s : ℚ) + 1) * ((s : ℚ) + 1 - 1) / 2) -
              4 * (((s : ℚ) + 1) * ((s : ℚ) + 1 - 1) * ((s : ℚ) + 1 - 2) / 6)) -
              (2 * (s : ℚ) + 1) * (2 * (s : ℚ) + 1 - 1) * (2 * (s : ℚ) + 1 - 2) / 6 =
              -(1 / 3 : ℚ) * (2 * ((s : ℚ) - 5) ^ 3 + 24 * ((s : ℚ) - 5) ^ 2 +
                82 * ((s : ℚ) - 5) + 57) := by
            ring
          nlinarith [sq_nonneg ((s : ℚ) - 5)]
        exact_mod_cast hq
      exact hle_F3.trans (card_extremalF3_le_extremalBound n s)

end Papers.arxiv_2206_06218
