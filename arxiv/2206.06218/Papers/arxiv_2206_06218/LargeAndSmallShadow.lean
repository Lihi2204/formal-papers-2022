module

public import Papers.arxiv_2206_06218.Defs

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large-Shadow and Small-Shadow Lemmas for Frankl–Kupavskii's Union Conjecture

This module formalizes Lemmas 3.2 and 3.3 from Hongliang Lu and Xuechun Zhang, *"A proof of
Frankl-Kupavskii's conjecture on edge-union condition"* (`arXiv:2206.06218v2`), anchored to
`main.tex`, together with a reusable shadow-structure counting
bound and cubic secant-convexity inequality:

1. **Large-shadow case (`ν(∂ ℱ) ≥ s + 2`)**: `lemma_large_shadow` handles `3 ≤ s`,
   `2 * s + 4 ≤ n`, `3`-uniform left-compressed `ℱ` satisfying `HasUnionProperty s (2 * s + 1)`,
   `2 ≤ setMatchingNum ℱ`, and `s + 2 ≤ setMatchingNum (∂ ℱ)`. The proof establishes
   `{1, 2, 3} ∈ ℱ`, shows `setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 4)) ≤ s - 2`
   (whence `setMatchingNum (∂ ℱ) = s + 2` and `4 ≤ shiftedCriticalParam (∂ ℱ)`), bounds the
   non-`extremalF2` part via `vertexLink ℱ 0 \ vertexLink (extremalF2 n s) 0` (covering both
   `r ≤ s + 1` and the boundary `r = s + 2` where `n - s - 2` can exceed `s.choose 2`), and
   lower-bounds `#(extremalF2 n s \ ℱ)` strictly above `max (s.choose 2) (n - s - 2)`.
2. **Shifted-shadow counting bound & cubic secant inequality**:
   `card_le_of_shadow_subset_shiftedMatchingGraph` bounds `#ℱ` whenever
   `∂ ℱ ⊆ shiftedMatchingGraph n m r`, and `rat_cubic_secant_le_max` bounds convex cubics on
   `[a, b]` by their endpoints.
3. **Small-shadow case (`ν(∂ ℱ) ≤ s`)**: `lemma_small_shadow` proves `#ℱ ≤ extremalBound n s`
   for `3 ≤ s`, `2 * s + 2 ≤ n`, and `3`-uniform left-compressed `ℱ` with
   `setMatchingNum (∂ ℱ) ≤ s`.

## Main declarations

- `card_le_of_shadow_subset_shiftedMatchingGraph`: cardinality bound on `3`-uniform families from
  `∂ ℱ ⊆ shiftedMatchingGraph n m r`.
- `rat_cubic_secant_le_max`: endpoint maximum bound on `ℚ` for cubics
  `x ↦ (1 / 3) * x ^ 3 + (n / 2 - 1) * x ^ 2 + b₁ * x + b₀` over `[a, c]`.
- `lemma_large_shadow`: upper bound `#ℱ ≤ extremalBound n s` when `3 ≤ s`, `2 * s + 4 ≤ n`,
  `2 ≤ setMatchingNum ℱ`, and `s + 2 ≤ setMatchingNum (∂ ℱ)`.
- `lemma_small_shadow`: upper bound `#ℱ ≤ extremalBound n s` when `3 ≤ s`, `2 * s + 2 ≤ n`,
  and `setMatchingNum (∂ ℱ) ≤ s`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2206.06218v2`):

- Section 3 (, lines 244–305): `lemma_large_shadow`.
- Section 3 (, lines 309–329): `lemma_small_shadow` (strengthened by omitting
  the unused `U(s, 2s + 1)` hypothesis), using `card_le_of_shadow_subset_shiftedMatchingGraph`
  and `rat_cubic_secant_le_max`.
-/

public section

namespace Papers.arxiv_2206_06218

open Finset
open scoped FinsetFamily Nat

/-! ### 1. Reusable shadow-graph counting bound and cubic endpoint inequality -/

section Helpers

private lemma choose_two_cast_rat (m : ℕ) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  rcases m with _ | m
  · simp
  · have h : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
      exact Nat.even_mul_pred_self (m + 1) |>.two_dvd
    have hq : ((m + 1).choose 2 : ℚ) * 2 = ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by exact_mod_cast h
    push_cast at hq ⊢
    linarith

private lemma choose_three_cast_rat (m : ℕ) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  rcases m with _ | _ | m
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    have hdesc : (m + 2).descFactorial 3 = (m + 2) * (m + 1) * m := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hdesc, show (3)! = 6 by decide] at h
    have hq : (6 : ℚ) * ((m + 2).choose 3 : ℚ) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (m : ℚ) := by
      exact_mod_cast h.symm
    push_cast at hq ⊢
    linarith

/-- Whenever `r ≤ m`, `2 * m - r + 1 ≤ n`, and the lower shadow `∂ ℱ` of a `3`-uniform family
`ℱ` is contained in `shiftedMatchingGraph n m r`, the cardinality of `ℱ` satisfies
`#ℱ ≤ r.choose 2 * (n - (2 * m - r + 1)) + (2 * m - r + 1).choose 3`. -/
theorem card_le_of_shadow_subset_shiftedMatchingGraph {n m r : ℕ} (hrm : r ≤ m)
    (hkn : 2 * m - r + 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hsub : ∂ ℱ ⊆ shiftedMatchingGraph n m r) :
    #ℱ ≤ r.choose 2 * (n - (2 * m - r + 1)) + (2 * m - r + 1).choose 3 := by
  let k : ℕ := 2 * m - r + 1
  let P_r : Finset (Fin n) := finInitialSegment n r
  let P_k : Finset (Fin n) := finInitialSegment n k
  let ℱ_in : Finset (Finset (Fin n)) := ℱ.filter fun e ↦ ∀ x ∈ e, x.val < k
  let ℱ_out : Finset (Finset (Fin n)) := ℱ.filter fun e ↦ ∃ x ∈ e, k ≤ x.val
  have hdisj : Disjoint ℱ_in ℱ_out := by
    rw [disjoint_filter]
    intro e _ h1 h2
    obtain ⟨x, hxe, hxk⟩ := h2
    exact absurd (h1 x hxe) (Nat.not_lt.mpr hxk)
  have hunion : ℱ_in ∪ ℱ_out = ℱ := by
    ext e
    simp only [ℱ_in, ℱ_out, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
    by_cases hall : ∀ x ∈ e, x.val < k
    · exact Or.inl ⟨he, hall⟩
    · push Not at hall
      exact Or.inr ⟨he, hall⟩
  have hcard_in : #ℱ_in ≤ k.choose 3 := by
    have hsub_in : ℱ_in ⊆ P_k.powersetCard 3 := by
      intro e he
      obtain ⟨heℱ, hall⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨fun x hx ↦ mem_finInitialSegment.mpr (hall x hx), hsz heℱ⟩
    calc #ℱ_in
      _ ≤ #(P_k.powersetCard 3) := card_le_card hsub_in
      _ = (#P_k).choose 3 := card_powersetCard 3 P_k
      _ = k.choose 3 := by rw [card_finInitialSegment_of_le hkn]
  have hcard_out : #ℱ_out ≤ r.choose 2 * (n - k) := by
    let S : Finset (Finset (Fin n)) := (P_r.powersetCard 2) ×ˢ (Finset.univ \ P_k)
      |>.image fun p ↦ insert p.2 p.1
    have hsub_out : ℱ_out ⊆ S := by
      intro e he
      obtain ⟨heℱ, x₀, hx₀e, hx₀k⟩ := mem_filter.mp he
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz heℱ)
      have hkc : k ≤ c.val := by
        simp only [mem_insert, mem_singleton] at hx₀e
        have hab_val : a.val < b.val := hab
        have hbc_val : b.val < c.val := hbc
        rcases hx₀e with rfl | rfl | rfl <;> omega
      have hbc_shad : ({b, c} : Finset (Fin n)) ∈ ∂ ℱ := by
        refine mem_shadow_iff_insert_mem.mpr ⟨a, ?_, ?_⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hab.ne, (hab.trans hbc).ne⟩
        · exact heℱ
      have hbc_graph := mem_shiftedMatchingGraph_pair_iff hbc |>.mp (hsub hbc_shad)
      have hbr : b.val < r := by
        rcases hbc_graph with h | h
        · exact h
        · exfalso
          change c.val < k at h
          omega
      have har : a.val < r := Nat.lt_trans hab hbr
      have heq_ins : insert c ({a, b} : Finset (Fin n)) = {a, b, c} := by
        ext z
        simp only [mem_insert, mem_singleton]
        tauto
      refine mem_image.mpr ⟨({a, b}, c), mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
        heq_ins⟩
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl <;> exact mem_finInitialSegment.mpr (by assumption)
      · exact card_pair hab.ne
      · exact mem_sdiff.mpr
          ⟨mem_univ c, fun hcP ↦ Nat.not_lt.mpr hkc (mem_finInitialSegment.mp hcP)⟩
    have hrn : r ≤ n := by omega
    calc #ℱ_out
      _ ≤ #S := card_le_card hsub_out
      _ ≤ #((P_r.powersetCard 2) ×ˢ (Finset.univ \ P_k)) := card_image_le
      _ = #(P_r.powersetCard 2) * #(Finset.univ \ P_k) := card_product _ _
      _ = r.choose 2 * (n - k) := by
          rw [card_powersetCard, card_finInitialSegment_of_le hrn,
            card_sdiff_of_subset (subset_univ P_k), card_univ, Fintype.card_fin,
            card_finInitialSegment_of_le hkn]
  have hsplit : #ℱ = #ℱ_in + #ℱ_out := by
    rw [← hunion, card_union_of_disjoint hdisj]
  rw [hsplit, Nat.add_comm]
  exact Nat.add_le_add hcard_out hcard_in

/-- Secant-convexity bound on `ℚ`: for `2 ≤ n` and any cubic
`f x = (1 / 3) * x ^ 3 + (n / 2 - 1) * x ^ 2 + b₁ * x + b₀` on `[a, c]`,
`f x ≤ max (f a) (f c)` for all `a ≤ x ≤ c`. -/
theorem rat_cubic_secant_le_max {n a x c b₁ b₀ : ℚ} (hn : 2 ≤ n)
    (hax : a ≤ x) (hxc : x ≤ c) (ha0 : 0 ≤ a) :
    let f : ℚ → ℚ := fun t ↦ (1 / 3) * t ^ 3 + (n / 2 - 1) * t ^ 2 + b₁ * t + b₀
    f x ≤ max (f a) (f c) := by
  intro f
  rcases eq_or_lt_of_le (hax.trans hxc) with hac_eq | hac
  · have hxa : x = a := by linarith
    rw [hxa]
    exact le_max_left _ _
  · have hdiff : (c - x) * f a + (x - a) * f c - (c - a) * f x =
        (c - x) * (x - a) * (c - a) * ((1 / 3) * (a + x + c) + (n / 2 - 1)) := by
      dsimp only [f]
      ring
    have hnonneg_fac : 0 ≤ (c - x) * (x - a) * (c - a) * ((1 / 3) * (a + x + c) + (n / 2 - 1)) := by
      have h1 : 0 ≤ c - x := sub_nonneg.mpr hxc
      have h2 : 0 ≤ x - a := sub_nonneg.mpr hax
      have h3 : 0 ≤ c - a := sub_nonneg.mpr (hax.trans hxc)
      have h4 : 0 ≤ (1 / 3 : ℚ) * (a + x + c) + (n / 2 - 1) := by nlinarith
      positivity
    have hconv : (c - a) * f x ≤ (c - x) * f a + (x - a) * f c := by linarith
    have hmax : (c - x) * f a + (x - a) * f c ≤ (c - a) * max (f a) (f c) := by
      have h1 : 0 ≤ c - x := sub_nonneg.mpr hxc
      have h2 : 0 ≤ x - a := sub_nonneg.mpr hax
      have ha_m : (c - x) * f a ≤ (c - x) * max (f a) (f c) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1
      have hc_m : (x - a) * f c ≤ (x - a) * max (f a) (f c) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) h2
      linarith
    have hca : 0 < c - a := sub_pos.mpr hac
    exact le_of_mul_le_mul_left (hconv.trans hmax) hca

end Helpers

/-! ### 2. Lemma 3.2: large-shadow case (`ν(∂ ℱ) ≥ s + 2`) -/

section LargeShadow

private lemma triple_zero_one_two_mem_of_two_le_setMatchingNum {n : ℕ} (hn : 6 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hν : 2 ≤ setMatchingNum ℱ) :
    ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) ∈ ℱ := by
  obtain ⟨M', hM', hM'card⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  obtain ⟨M, hMM', hMcard⟩ := Finset.exists_subset_card_eq (hM'card.symm ▸ hν)
  have hM : IsSetMatching M ℱ := hM'.subset hMM'
  obtain ⟨e₁, e₂, hne, hMeq⟩ := Finset.card_eq_two.mp hMcard
  have he₁M : e₁ ∈ M := hMeq ▸ mem_insert_self e₁ {e₂}
  have he₂M : e₂ ∈ M := hMeq ▸ mem_insert_of_mem (mem_singleton_self e₂)
  have hdisj : Disjoint e₁ e₂ := hM.2 he₁M he₂M hne
  let z : Fin n := ⟨0, by omega⟩
  have hzero : ∃ e ∈ ℱ, z ∉ e := by
    by_cases hz₁ : z ∈ e₁
    · exact ⟨e₂, hM.1 he₂M, fun hz₂ ↦ disjoint_left.mp hdisj hz₁ hz₂⟩
    · exact ⟨e₁, hM.1 he₁M, hz₁⟩
  obtain ⟨e, heℱ, hze⟩ := hzero
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz heℱ)
  have haz : a ≠ z := fun h ↦ hze (h ▸ mem_insert_self a {b, c})
  have ha0 : 1 ≤ a.val := by
    have : a.val ≠ 0 := fun h ↦ haz (Fin.ext h)
    omega
  have ha_val : a.val < b.val := hab
  have hb_val : b.val < c.val := hbc
  exact mem_of_isLeftCompressed_triple hlc
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab hbc
    (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
    (Fin.le_def.mpr (by dsimp; omega)) heℱ

private lemma setMatchingNum_delete_four_shadow_le {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 4 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hν : 2 ≤ setMatchingNum ℱ) :
    setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 4)) ≤ s - 2 := by
  by_contra hgt
  have hs1 : s - 1 ≤ setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 4)) := by omega
  obtain ⟨M', hM', hM'card⟩ :=
    exists_isSetMatching_card_eq_setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 4))
  obtain ⟨M, hMM', hMcard⟩ := Finset.exists_subset_card_eq (hM'card.symm ▸ hs1)
  have hM : IsSetMatching M (deleteVertices (∂ ℱ) (finInitialSegment n 4)) := hM'.subset hMM'
  let z : Fin n := ⟨0, by omega⟩
  let base : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hbase_mem : base ∈ ℱ :=
    triple_zero_one_two_mem_of_two_le_setMatchingNum (by omega) hsz hlc hν
  have hlink : ∀ e ∈ M, insert z e ∈ ℱ := fun e heM ↦ by
    obtain ⟨he_shad, he_disj⟩ := mem_deleteVertices.mp (hM.1 heM)
    have hz_not : z ∉ e := fun hz ↦
      disjoint_left.mp he_disj hz (mem_finInitialSegment.mpr (by dsimp [z]; omega))
    have he_link : e ∈ vertexLink ℱ z := by
      rw [vertexLink_zero_eq_deleteVertices_shadow (by omega) hlc]
      exact mem_deleteVertices.mpr ⟨he_shad, disjoint_singleton_right.mpr hz_not⟩
    exact (mem_vertexLink.mp he_link).2
  let M' : Finset (Finset (Fin n)) := insert base (M.image (insert z))
  have hM'_sub : M' ⊆ ℱ := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hfimg
    · exact hbase_mem
    · obtain ⟨e, heM, rfl⟩ := mem_image.mp hfimg
      exact hlink e heM
  have hM'_card : #M' ≤ s := by
    calc #M'
      _ ≤ #(M.image (insert z)) + 1 := card_insert_le _ _
      _ ≤ #M + 1 := Nat.add_le_add_right card_image_le 1
      _ = s := by rw [hMcard]; omega
  have hdisj_seg : ∀ e ∈ M, Disjoint e (finInitialSegment n 4) := fun e heM ↦
    (mem_deleteVertices.mp (hM.1 heM)).2
  have hbase_sub : finInitialSegment n 4 ⊆ M'.biUnion id := by
    intro x hx
    rw [mem_finInitialSegment] at hx
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with h0 | h1 | h2 | h3
    · have hMne : M.Nonempty := card_pos.mp (by rw [hMcard]; omega)
      obtain ⟨e, heM⟩ := hMne
      refine mem_biUnion.mpr ⟨insert z e, mem_insert_of_mem (mem_image_of_mem _ heM), ?_⟩
      exact (Fin.ext h0 : x = z) ▸ mem_insert_self z e
    · refine mem_biUnion.mpr ⟨base, mem_insert_self _ _, ?_⟩
      exact (Fin.ext h1 : x = ⟨1, by omega⟩) ▸ mem_insert_self _ _
    · refine mem_biUnion.mpr ⟨base, mem_insert_self _ _, ?_⟩
      exact (Fin.ext h2 : x = ⟨2, by omega⟩) ▸ mem_insert_of_mem (mem_insert_self _ _)
    · refine mem_biUnion.mpr ⟨base, mem_insert_self _ _, ?_⟩
      exact (Fin.ext h3 : x = ⟨3, by omega⟩) ▸
        mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hM_sub : M.biUnion id ⊆ M'.biUnion id := by
    intro x hx
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨insert z e, mem_insert_of_mem (mem_image_of_mem _ heM),
      mem_insert_of_mem hxe⟩
  have hdisj_bi : Disjoint (finInitialSegment n 4) (M.biUnion id) := by
    rw [disjoint_left]
    intro x hxseg hxbi
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxbi
    exact disjoint_left.mp (hdisj_seg e heM) hxe hxseg
  have hsz_shad : (∂ ℱ : Set (Finset (Fin n))).Sized 2 := hsz.shadow
  have hM_bi_card : #(M.biUnion id) = 2 * (s - 1) := by
    rw [card_biUnion fun A hA B hB hne ↦ hM.2 hA hB hne]
    calc ∑ e ∈ M, #e
      _ = ∑ _e ∈ M, 2 := sum_congr rfl fun e he ↦ hsz_shad (mem_deleteVertices.mp (hM.1 he)).1
      _ = #M * 2 := by simp
      _ = 2 * (s - 1) := by rw [hMcard, Nat.mul_comm]
  have hunion_card : #(M'.biUnion id) ≥ 2 * s + 2 := by
    have hsub : finInitialSegment n 4 ∪ M.biUnion id ⊆ M'.biUnion id :=
      union_subset hbase_sub hM_sub
    calc 2 * s + 2
      _ = 4 + 2 * (s - 1) := by omega
      _ = #(finInitialSegment n 4) + #(M.biUnion id) := by
          rw [card_finInitialSegment_of_le (by omega), hM_bi_card]
      _ = #(finInitialSegment n 4 ∪ M.biUnion id) := (card_union_of_disjoint hdisj_bi).symm
      _ ≤ #(M'.biUnion id) := card_le_card hsub
  have hle := hu.card_biUnion_le_of_subset hM'_sub hM'_card
  omega

private lemma disjoint_vertexLink_one_of_matching_delete_two {n s : ℕ} (hs : 2 ≤ s)
    (hn : 2 * s + 2 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized 3) (hlc : IsLeftCompressed ℱ)
    (hu : HasUnionProperty s (2 * s + 1) ℱ) {M₀ : Finset (Finset (Fin n))}
    (hM₀ : IsSetMatching M₀ (deleteVertices (∂ ℱ) (finInitialSegment n 2))) (hM₀card : #M₀ = s) :
    Disjoint (vertexLink ℱ ⟨1, by omega⟩) M₀ := by
  rw [disjoint_left]
  intro e he_link heM₀
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hsz_shad : (∂ ℱ : Set (Finset (Fin n))).Sized 2 := hsz.shadow
  have hv1_e : insert v1 e ∈ ℱ := (mem_vertexLink.mp he_link).2
  have hlink0 : ∀ f ∈ M₀, insert v0 f ∈ ℱ := fun f hfM ↦ by
    obtain ⟨hf_shad, hf_disj⟩ := mem_deleteVertices.mp (hM₀.1 hfM)
    have hv0_not : v0 ∉ f := fun hv ↦
      disjoint_left.mp hf_disj hv (mem_finInitialSegment.mpr (by dsimp [v0]; omega))
    have hf_link : f ∈ vertexLink ℱ v0 := by
      rw [vertexLink_zero_eq_deleteVertices_shadow (by omega) hlc]
      exact mem_deleteVertices.mpr ⟨hf_shad, disjoint_singleton_right.mpr hv0_not⟩
    exact (mem_vertexLink.mp hf_link).2
  let M' : Finset (Finset (Fin n)) := insert (insert v1 e) ((M₀.erase e).image (insert v0))
  have hM'_sub : M' ⊆ ℱ := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hgimg
    · exact hv1_e
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp hgimg
      exact hlink0 f (mem_of_mem_erase hf)
  have hM'_card : #M' ≤ s := by
    calc #M'
      _ ≤ #((M₀.erase e).image (insert v0)) + 1 := card_insert_le _ _
      _ ≤ #(M₀.erase e) + 1 := Nat.add_le_add_right card_image_le 1
      _ = #M₀ := card_erase_add_one heM₀
      _ = s := hM₀card
  have hseg_sub : finInitialSegment n 2 ⊆ M'.biUnion id := by
    intro x hx
    rw [mem_finInitialSegment] at hx
    rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
    · have hne : (M₀.erase e).Nonempty := by
        rw [← card_pos, card_erase_of_mem heM₀, hM₀card]
        omega
      obtain ⟨f, hf⟩ := hne
      refine mem_biUnion.mpr ⟨insert v0 f, mem_insert_of_mem (mem_image_of_mem _ hf), ?_⟩
      exact (Fin.ext h0 : x = v0) ▸ mem_insert_self v0 f
    · refine mem_biUnion.mpr ⟨insert v1 e, mem_insert_self _ _, ?_⟩
      exact (Fin.ext h1 : x = v1) ▸ mem_insert_self v1 e
  have hM₀_sub : M₀.biUnion id ⊆ M'.biUnion id := by
    intro x hx
    obtain ⟨f, hfM, hxf⟩ := mem_biUnion.mp hx
    by_cases hfe : f = e
    · exact mem_biUnion.mpr ⟨insert v1 e, mem_insert_self _ _, mem_insert_of_mem (hfe ▸ hxf)⟩
    · exact mem_biUnion.mpr ⟨insert v0 f,
        mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hfe, hfM⟩)), mem_insert_of_mem hxf⟩
  have hdisj_bi : Disjoint (finInitialSegment n 2) (M₀.biUnion id) := by
    rw [disjoint_left]
    intro x hxseg hxbi
    obtain ⟨f, hfM, hxf⟩ := mem_biUnion.mp hxbi
    exact disjoint_left.mp (mem_deleteVertices.mp (hM₀.1 hfM)).2 hxf hxseg
  have hM₀_bi_card : #(M₀.biUnion id) = 2 * s := by
    rw [card_biUnion fun A hA B hB hne ↦ hM₀.2 hA hB hne]
    calc ∑ f ∈ M₀, #f
      _ = ∑ _f ∈ M₀, 2 := sum_congr rfl fun f hf ↦ hsz_shad (mem_deleteVertices.mp (hM₀.1 hf)).1
      _ = #M₀ * 2 := by simp
      _ = 2 * s := by rw [hM₀card, Nat.mul_comm]
  have hunion_card : #(M'.biUnion id) ≥ 2 * s + 2 := by
    have hsub : finInitialSegment n 2 ∪ M₀.biUnion id ⊆ M'.biUnion id :=
      union_subset hseg_sub hM₀_sub
    calc 2 * s + 2
      _ = 2 + 2 * s := by omega
      _ = #(finInitialSegment n 2) + #(M₀.biUnion id) := by
          rw [card_finInitialSegment_of_le (by omega), hM₀_bi_card]
      _ = #(finInitialSegment n 2 ∪ M₀.biUnion id) := (card_union_of_disjoint hdisj_bi).symm
      _ ≤ #(M'.biUnion id) := card_le_card hsub
  have hle := hu.card_biUnion_le_of_subset hM'_sub hM'_card
  omega

private lemma triple_one_two_two_mul_succ_notMem {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 4 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hm3 : s - 1 ≤ setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 3))) :
    ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2 * s + 1, by omega⟩} : Finset (Fin n)) ∉ ℱ := by
  intro hmem
  have hsz_shad : (∂ ℱ : Set (Finset (Fin n))).Sized 2 := hsz.shadow
  have hlc_shad : IsLeftCompressed (∂ ℱ) := hlc.shadow
  have hbound : 3 + 2 * (s - 1) ≤ n := by omega
  let M₁ : Finset (Finset (Fin n)) := finOffsetNestedMatching n 3 (s - 1) hbound
  have hM₁_sub : M₁ ⊆ deleteVertices (∂ ℱ) (finInitialSegment n 3) :=
    finOffsetNestedMatching_subset_deleteVertices_of_isLeftCompressed hsz_shad hlc_shad hm3 hbound
  have hM₁_disj : (M₁ : Set (Finset (Fin n))).PairwiseDisjoint id :=
    pairwiseDisjoint_finOffsetNestedMatching n 3 (s - 1) hbound
  let v0 : Fin n := ⟨0, by omega⟩
  let bad : Finset (Fin n) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2 * s + 1, by omega⟩}
  have hlink0 : ∀ f ∈ M₁, insert v0 f ∈ ℱ := fun f hf ↦ by
    obtain ⟨hf_shad, hf_disj⟩ := mem_deleteVertices.mp (hM₁_sub hf)
    have hv0_not : v0 ∉ f := fun hv ↦
      disjoint_left.mp hf_disj hv (mem_finInitialSegment.mpr (by dsimp [v0]; omega))
    have hf_link : f ∈ vertexLink ℱ v0 := by
      rw [vertexLink_zero_eq_deleteVertices_shadow (by omega) hlc]
      exact mem_deleteVertices.mpr ⟨hf_shad, disjoint_singleton_right.mpr hv0_not⟩
    exact (mem_vertexLink.mp hf_link).2
  let M' : Finset (Finset (Fin n)) := insert bad (M₁.image (insert v0))
  have hM'_sub : M' ⊆ ℱ := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hgimg
    · exact hmem
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp hgimg
      exact hlink0 f hf
  have hM'_card : #M' ≤ s := by
    calc #M'
      _ ≤ #(M₁.image (insert v0)) + 1 := card_insert_le _ _
      _ ≤ #M₁ + 1 := Nat.add_le_add_right card_image_le 1
      _ = (s - 1) + 1 := by rw [card_finOffsetNestedMatching]
      _ = s := by omega
  let S₀ : Finset (Fin n) := {v0, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2 * s + 1, by omega⟩}
  have hS₀_card : #S₀ = 4 := by
    have h01 : v0 ≠ ⟨1, by omega⟩ := by simp [v0, Fin.ext_iff]
    have h02 : v0 ≠ ⟨2, by omega⟩ := by simp [v0, Fin.ext_iff]
    have h0b : v0 ≠ ⟨2 * s + 1, by omega⟩ := by simp [v0, Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h1b : (⟨1, by omega⟩ : Fin n) ≠ ⟨2 * s + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have h2b : (⟨2, by omega⟩ : Fin n) ≠ ⟨2 * s + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h2b]
    · simp [h12, h1b]
    · simp [h01, h02, h0b]
  have hS₀_sub : S₀ ⊆ M'.biUnion id := by
    intro x hx
    simp only [S₀, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hne : M₁.Nonempty := card_pos.mp (by rw [card_finOffsetNestedMatching]; omega)
      obtain ⟨f, hf⟩ := hne
      exact mem_biUnion.mpr ⟨insert v0 f, mem_insert_of_mem (mem_image_of_mem _ hf),
        mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨bad, mem_insert_self _ _, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨bad, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
    · exact mem_biUnion.mpr ⟨bad, mem_insert_self _ _,
        mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  have hM₁_sub_bi : M₁.biUnion id ⊆ M'.biUnion id := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨insert v0 f, mem_insert_of_mem (mem_image_of_mem _ hf),
      mem_insert_of_mem hxf⟩
  have hdisj_S₀ : Disjoint S₀ (M₁.biUnion id) := by
    rw [disjoint_left]
    intro x hxS₀ hxM₁
    obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hxM₁
    obtain ⟨i, rfl⟩ := mem_finOffsetNestedMatching.mp hf
    have hx_bounds : 3 ≤ x.val ∧ x.val ≤ 2 * s := by
      dsimp only [id] at hxf
      rw [mem_insert, mem_singleton] at hxf
      rcases hxf with rfl | rfl <;> dsimp <;> omega
    simp only [S₀, mem_insert, mem_singleton] at hxS₀
    rcases hxS₀ with rfl | rfl | rfl | rfl <;> (dsimp [v0] at hx_bounds; omega)
  have hM₁_bi_card : #(M₁.biUnion id) = 2 * (s - 1) := by
    rw [card_biUnion hM₁_disj]
    calc ∑ f ∈ M₁, #f
      _ = ∑ _f ∈ M₁, 2 := sum_congr rfl fun f hf ↦ hsz_shad (mem_deleteVertices.mp (hM₁_sub hf)).1
      _ = #M₁ * 2 := by simp
      _ = 2 * (s - 1) := by rw [card_finOffsetNestedMatching, Nat.mul_comm]
  have hunion_card : #(M'.biUnion id) ≥ 2 * s + 2 := by
    calc 2 * s + 2
      _ = 4 + 2 * (s - 1) := by omega
      _ = #S₀ + #(M₁.biUnion id) := by rw [hS₀_card, hM₁_bi_card]
      _ = #(S₀ ∪ M₁.biUnion id) := (card_union_of_disjoint hdisj_S₀).symm
      _ ≤ #(M'.biUnion id) := card_le_card (union_subset hS₀_sub hM₁_sub_bi)
  have hle := hu.card_biUnion_le_of_subset hM'_sub hM'_card
  omega

private lemma mem_extremalF2_insert_zero_of_lt {n s : ℕ}
    {v0 u v : Fin n} (hv0 : v0.val = 0) (hv0_not : v0 ∉ ({u, v} : Finset (Fin n)))
    (huv : u < v) (hu_lt : u.val < s + 1) :
    ({u, v} : Finset (Fin n)) ∈ vertexLink (extremalF2 n s) v0 := by
  rw [mem_vertexLink]
  refine ⟨hv0_not, ?_⟩
  rw [mem_extremalF2]
  have hcard3 : #(insert v0 ({u, v} : Finset (Fin n))) = 3 := by
    rw [card_insert_of_notMem hv0_not, card_pair huv.ne]
  refine ⟨hcard3, ?_⟩
  have hsub_seg : ({v0, u} : Finset (Fin n)) ⊆
      insert v0 {u, v} ∩ finInitialSegment n (s + 1) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨mem_insert_self _ _, mem_finInitialSegment.mpr (by omega)⟩
    · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),
        mem_finInitialSegment.mpr hu_lt⟩
  have hv0u_ne : v0 ≠ u := fun h ↦ hv0_not (h ▸ mem_insert_self _ _)
  calc 2
    _ = #({v0, u} : Finset (Fin n)) := (card_pair hv0u_ne).symm
    _ ≤ #(insert v0 {u, v} ∩ finInitialSegment n (s + 1)) := card_le_card hsub_seg

private lemma large_shadow_diff_upper {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 4 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hm_eq : setMatchingNum (∂ ℱ) = s + 2)
    (hr_ge4 : 4 ≤ shiftedCriticalParam (∂ ℱ))
    (hdel_sub : deleteVertices ℱ {⟨0, by omega⟩} ⊆
      deleteVertices (extremalF2 n s) {⟨0, by omega⟩}) :
    #(ℱ \ extremalF2 n s) ≤ max (s.choose 2) (n - s - 2) := by
  let v0 : Fin n := ⟨0, by omega⟩
  have hsz_shad : (∂ ℱ : Set (Finset (Fin n))).Sized 2 := hsz.shadow
  let r : ℕ := shiftedCriticalParam (∂ ℱ)
  have hshad_sub : ∂ ℱ ⊆ shiftedMatchingGraph n (s + 2) r := by
    rw [← hm_eq]
    exact subset_shiftedMatchingGraph_of_isLeftCompressed hsz_shad hlc.shadow
  rw [card_sdiff_eq_card_vertexLink_sdiff hdel_sub]
  by_cases hr_le1 : r ≤ s + 1
  · let S_r : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
      s + 1 ≤ x.val ∧ x.val < 2 * s + 5 - r
    have hsub_r : vertexLink ℱ v0 \ vertexLink (extremalF2 n s) v0 ⊆ S_r.powersetCard 2 := by
      intro e he
      obtain ⟨he_link, he_notF2⟩ := mem_sdiff.mp he
      have he_graph := hshad_sub (vertexLink_subset_shadow ℱ v0 he_link)
      have hv0_not : v0 ∉ e := (mem_vertexLink.mp he_link).1
      obtain ⟨u, v, huv, rfl⟩ := exists_sorted_pair (sized_vertexLink hsz v0 he_link)
      have hu_ge : s + 1 ≤ u.val := by
        by_contra hlt
        exact he_notF2 (mem_extremalF2_insert_zero_of_lt rfl hv0_not huv (by omega))
      have huv_cond := (mem_shiftedMatchingGraph_pair_iff huv).mp he_graph
      have hv_lt : v.val < 2 * s + 5 - r := by
        rcases huv_cond with hur | hvk
        · exfalso; omega
        · convert hvk using 1; omega
      have hu_lt : u.val < 2 * s + 5 - r := lt_trans huv hv_lt
      have hv_ge : s + 1 ≤ v.val := le_trans hu_ge (le_of_lt huv)
      refine mem_powersetCard.mpr ⟨?_, card_pair huv.ne⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hu_ge, hu_lt⟩
      · exact mem_filter.mpr ⟨mem_univ _, hv_ge, hv_lt⟩
    have hSr_card : #S_r ≤ s + 4 - r := by
      have him : S_r.image Fin.val ⊆ Finset.Ico (s + 1) (2 * s + 5 - r) := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
        exact mem_Ico.mpr (mem_filter.mp hx).2
      calc #S_r
        _ = #(S_r.image Fin.val) := (card_image_of_injective _ Fin.val_injective).symm
        _ ≤ #(Finset.Ico (s + 1) (2 * s + 5 - r)) := card_le_card him
        _ = (2 * s + 5 - r) - (s + 1) := Nat.card_Ico _ _
        _ ≤ s + 4 - r := by omega
    calc #(vertexLink ℱ v0 \ vertexLink (extremalF2 n s) v0)
      _ ≤ #(S_r.powersetCard 2) := card_le_card hsub_r
      _ = (#S_r).choose 2 := card_powersetCard 2 S_r
      _ ≤ (s + 4 - r).choose 2 := Nat.choose_le_choose 2 hSr_card
      _ ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
      _ ≤ max (s.choose 2) (n - s - 2) := le_max_left _ _
  · have hr_le : r ≤ s + 2 := (shiftedCriticalParam_le (∂ ℱ)).trans_eq hm_eq
    have hr_eq : r = s + 2 := by omega
    let w : Fin n := ⟨s + 1, by omega⟩
    let T : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ s + 2 ≤ v.val
    have hsub_T : vertexLink ℱ v0 \ vertexLink (extremalF2 n s) v0 ⊆ T.image (fun v ↦ {w, v}) := by
      intro e he
      obtain ⟨he_link, he_notF2⟩ := mem_sdiff.mp he
      have he_graph := hshad_sub (vertexLink_subset_shadow ℱ v0 he_link)
      have hv0_not : v0 ∉ e := (mem_vertexLink.mp he_link).1
      obtain ⟨u, v, huv, rfl⟩ := exists_sorted_pair (sized_vertexLink hsz v0 he_link)
      have hu_ge : s + 1 ≤ u.val := by
        by_contra hlt
        exact he_notF2 (mem_extremalF2_insert_zero_of_lt rfl hv0_not huv (by omega))
      have huv_cond := (mem_shiftedMatchingGraph_pair_iff huv).mp he_graph
      have hu_le : u.val ≤ s + 1 := by
        rcases huv_cond with hur | hvk
        · rw [hr_eq] at hur; omega
        · rw [hr_eq] at hvk
          have huv_val : u.val < v.val := huv
          have : v.val < s + 3 := by omega
          omega
      have hu_eq : u = w := Fin.ext (by dsimp [w]; omega)
      have hv_ge : s + 2 ≤ v.val := by
        have huv_val : u.val < v.val := huv
        omega
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv_ge⟩, by rw [hu_eq]⟩
    have hT_card : #T ≤ n - s - 2 := by
      have him : T.image Fin.val ⊆ Finset.Ico (s + 2) n := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
        exact mem_Ico.mpr ⟨(mem_filter.mp hx).2, x.isLt⟩
      calc #T
        _ = #(T.image Fin.val) := (card_image_of_injective _ Fin.val_injective).symm
        _ ≤ #(Finset.Ico (s + 2) n) := card_le_card him
        _ = n - (s + 2) := Nat.card_Ico _ _
        _ = n - s - 2 := by omega
    calc #(vertexLink ℱ v0 \ vertexLink (extremalF2 n s) v0)
      _ ≤ #(T.image (fun v ↦ ({w, v} : Finset (Fin n)))) := card_le_card hsub_T
      _ ≤ #T := card_image_le
      _ ≤ n - s - 2 := hT_card
      _ ≤ max (s.choose 2) (n - s - 2) := le_max_right _ _

private lemma large_shadow_diff_lower {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 4 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℱ)
    (hbad_mem : ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2 * s + 1, by omega⟩} : Finset (Fin n)) ∉ ℱ) :
    max (s.choose 2) (n - s - 2) < #(extremalF2 n s \ ℱ) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let P₁ : Finset (Fin n) := (finInitialSegment n (s + 1)).erase v0
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 * s + 1 ≤ j.val
  let S₂ : Finset (Finset (Fin n)) := (P₁.powersetCard 2 ×ˢ J).image fun p ↦ insert p.2 p.1
  have hS₂_sub : S₂ ⊆ extremalF2 n s \ ℱ := by
    intro e he
    obtain ⟨⟨B, j⟩, hBj, rfl⟩ := mem_image.mp he
    obtain ⟨hB, hj⟩ := mem_product.mp hBj
    obtain ⟨hBP₁, hB2⟩ := mem_powersetCard.mp hB
    have hj_ge : 2 * s + 1 ≤ j.val := (mem_filter.mp hj).2
    have hB_bounds : ∀ x ∈ B, 1 ≤ x.val ∧ x.val < s + 1 := fun x hx ↦ by
      have hx_er := hBP₁ hx
      have hx_ne : x ≠ v0 := ne_of_mem_erase hx_er
      have hx_lt : x.val < s + 1 := mem_finInitialSegment.mp (mem_of_mem_erase hx_er)
      have hx0 : x.val ≠ 0 := fun h ↦ hx_ne (Fin.ext h)
      omega
    have hjB : j ∉ B := fun hmem ↦ by
      have := (hB_bounds j hmem).2
      omega
    have hcard3 : #(insert j B) = 3 := by
      rw [card_insert_of_notMem hjB, hB2]
    have hF2 : insert j B ∈ extremalF2 n s := by
      rw [mem_extremalF2]
      refine ⟨hcard3, ?_⟩
      have hBsub : B ⊆ insert j B ∩ finInitialSegment n (s + 1) := fun x hx ↦
        mem_inter.mpr ⟨mem_insert_of_mem hx, mem_finInitialSegment.mpr (hB_bounds x hx).2⟩
      exact hB2.ge.trans (card_le_card hBsub)
    have hnotℱ : insert j B ∉ ℱ := by
      obtain ⟨a, b, hab, rfl⟩ := exists_sorted_pair hB2
      have ha_b := hB_bounds a (mem_insert_self a {b})
      have hb_b := hB_bounds b (mem_insert_of_mem (mem_singleton_self b))
      have hbj : b < j := Fin.lt_def.mpr (by omega)
      have heq_ins : insert j ({a, b} : Finset (Fin n)) = {a, b, j} := by
        ext z; simp only [mem_insert, mem_singleton]; tauto
      rw [heq_ins]
      exact notMem_of_isLeftCompressed_triple hlc
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab hbj
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr (by dsimp; omega)) hbad_mem
    exact mem_sdiff.mpr ⟨hF2, hnotℱ⟩
  have hS₂_card : #S₂ = s.choose 2 * (n - 2 * s - 1) := by
    have hinj : Set.InjOn (fun p : Finset (Fin n) × Fin n ↦ insert p.2 p.1)
        (P₁.powersetCard 2 ×ˢ J : Finset (Finset (Fin n) × Fin n)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_coe, mem_product, mem_powersetCard, mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨⟨hB₁, _⟩, ⟨_, hj₁⟩⟩
      rcases hp₂ with ⟨⟨hB₂, _⟩, ⟨_, hj₂⟩⟩
      dsimp only at heq
      have hB₁_lt : ∀ x ∈ p₁.1, x.val < s + 1 := fun x hx ↦
        mem_finInitialSegment.mp (mem_of_mem_erase (hB₁ hx))
      have hB₂_lt : ∀ x ∈ p₂.1, x.val < s + 1 := fun x hx ↦
        mem_finInitialSegment.mp (mem_of_mem_erase (hB₂ hx))
      have hj_eq : p₁.2 = p₂.2 := by
        have hp1_mem : p₁.2 ∈ insert p₂.2 p₂.1 := heq ▸ mem_insert_self _ _
        rcases mem_insert.mp hp1_mem with h | h
        · exact h
        · exfalso; have := hB₂_lt p₁.2 h; omega
      have hB_eq : p₁.1 = p₂.1 := by
        have hp1_not : p₁.2 ∉ p₁.1 := fun h ↦ by have := hB₁_lt p₁.2 h; omega
        have hp2_not : p₂.2 ∉ p₂.1 := fun h ↦ by have := hB₂_lt p₂.2 h; omega
        have her := congrArg (fun S : Finset (Fin n) ↦ S.erase p₂.2) heq
        rwa [← hj_eq, erase_insert hp1_not, hj_eq, erase_insert hp2_not] at her
      exact Prod.ext hB_eq hj_eq
    have hP₁_card : #P₁ = s := by
      rw [card_erase_of_mem (mem_finInitialSegment.mpr (by dsimp [v0]; omega)),
        card_finInitialSegment_of_le (by omega)]
      omega
    have hJ_card : #J = n - 2 * s - 1 := by
      have him : J.image Fin.val = Finset.Ico (2 * s + 1) n := by
        ext k
        simp only [J, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
        exact ⟨fun ⟨x, hx, hxk⟩ ↦ ⟨hxk ▸ hx, hxk ▸ x.isLt⟩,
          fun ⟨hk1, hk2⟩ ↦ ⟨⟨k, hk2⟩, hk1, rfl⟩⟩
      rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
      omega
    rw [card_image_of_injOn hinj, card_product, card_powersetCard, hP₁_card, hJ_card]
  have hS₂_le := card_le_card hS₂_sub
  rw [hS₂_card] at hS₂_le
  have hs_choose_ge : s ≤ s.choose 2 := by
    have h2 : 2 * s ≤ s.choose 2 * 2 := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self s).two_dvd]
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    omega
  have hlt1 : s.choose 2 < s.choose 2 * (n - 2 * s - 1) := by
    have hpos : 0 < s.choose 2 := by omega
    have h3 : 3 ≤ n - 2 * s - 1 := by omega
    nlinarith
  have hlt2 : n - s - 2 < s.choose 2 * (n - 2 * s - 1) := by
    have hm1 : s * (n - 2 * s - 1) ≤ s.choose 2 * (n - 2 * s - 1) :=
      Nat.mul_le_mul_right _ hs_choose_ge
    have hm2 : (n - 2 * s - 1) + 3 * (s - 1) ≤ s * (n - 2 * s - 1) := by
      have h3 : 3 ≤ n - 2 * s - 1 := by omega
      have hmul : 3 * (s - 1) ≤ (s - 1) * (n - 2 * s - 1) := by nlinarith
      have hdecomp : s * (n - 2 * s - 1) = (n - 2 * s - 1) + (s - 1) * (n - 2 * s - 1) := by
        calc s * (n - 2 * s - 1)
          _ = ((s - 1) + 1) * (n - 2 * s - 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = (n - 2 * s - 1) + (s - 1) * (n - 2 * s - 1) := by ring
      omega
    omega
  exact max_lt (lt_of_lt_of_le hlt1 hS₂_le) (lt_of_lt_of_le hlt2 hS₂_le)

/-- **Lemma 3.2 (Large-shadow case)**: if `3 ≤ s`, `2 * s + 4 ≤ n`, and `ℱ` is a `3`-uniform,
left-compressed family on `Fin n` satisfying `HasUnionProperty s (2 * s + 1)`,
`2 ≤ setMatchingNum ℱ`, and `s + 2 ≤ setMatchingNum (∂ ℱ)`, then `#ℱ ≤ extremalBound n s`. -/
theorem lemma_large_shadow {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 4 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hu : HasUnionProperty s (2 * s + 1) ℱ)
    (hν : 2 ≤ setMatchingNum ℱ) (hshad : s + 2 ≤ setMatchingNum (∂ ℱ)) :
    #ℱ ≤ extremalBound n s := by
  have hsz_shad : (∂ ℱ : Set (Finset (Fin n))).Sized 2 := hsz.shadow
  have hlc_shad : IsLeftCompressed (∂ ℱ) := hlc.shadow
  have hdel4 : setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 4)) ≤ s - 2 :=
    setMatchingNum_delete_four_shadow_le hs hn hsz hlc hu hν
  have hbound4 := le_setMatchingNum_deleteVertices_add_card (∂ ℱ) (finInitialSegment n 4)
  rw [card_finInitialSegment_of_le (by omega)] at hbound4
  have hm_eq : setMatchingNum (∂ ℱ) = s + 2 := by omega
  have hdel4_eq : setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 4)) = s - 2 := by omega
  have hr_ge4 : 4 ≤ shiftedCriticalParam (∂ ℱ) :=
    le_shiftedCriticalParam (by rw [hdel4_eq, hm_eq]; omega)
  have hdel3_ge : s - 1 ≤ setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 3)) := by
    have hb := le_setMatchingNum_deleteVertices_add_card (∂ ℱ) (finInitialSegment n 3)
    rw [card_finInitialSegment_of_le (by omega)] at hb
    omega
  have hdel2_ge : s ≤ setMatchingNum (deleteVertices (∂ ℱ) (finInitialSegment n 2)) := by
    have hb := le_setMatchingNum_deleteVertices_add_card (∂ ℱ) (finInitialSegment n 2)
    rw [card_finInitialSegment_of_le (by omega)] at hb
    omega
  have h2s2 : 2 + 2 * s ≤ n := by omega
  let ℳ : Finset (Finset (Fin n)) := finOffsetNestedMatching n 2 s h2s2
  have hℳ_ism : IsSetMatching ℳ (deleteVertices (∂ ℱ) (finInitialSegment n 2)) :=
    isSetMatching_finOffsetNestedMatching_deleteVertices_of_isLeftCompressed hsz_shad hlc_shad
      hdel2_ge h2s2
  have hdisj_link1 : Disjoint (vertexLink ℱ ⟨1, by omega⟩) ℳ :=
    disjoint_vertexLink_one_of_matching_delete_two (by omega) (by omega) hsz hlc hu hℳ_ism
      (card_finOffsetNestedMatching n 2 s h2s2)
  have hpair_last : ({⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩} : Finset (Fin n)) ∈ ℳ := by
    have hmem : ({⟨2 + (s - 1), by omega⟩, ⟨2 + 2 * s - 1 - (s - 1), by omega⟩} :
        Finset (Fin n)) ∈ ℳ :=
      mem_finOffsetNestedMatching.mpr ⟨⟨s - 1, by omega⟩, rfl⟩
    convert hmem using 1
    ext x
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    omega
  have hnot_triple_mid : ({⟨1, by omega⟩, ⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩} : Finset (Fin n)) ∉
      ℱ := by
    intro hmem
    have h1not : (⟨1, by omega⟩ : Fin n) ∉
        ({⟨s + 1, by omega⟩, ⟨s + 2, by omega⟩} : Finset (Fin n)) := by
      simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]
      omega
    exact disjoint_left.mp hdisj_link1 (mem_vertexLink.mpr ⟨h1not, hmem⟩) hpair_last
  have hdel_sub : deleteVertices ℱ {⟨0, by omega⟩} ⊆
      deleteVertices (extremalF2 n s) {⟨0, by omega⟩} := by
    intro e he
    obtain ⟨heℱ, he_disj⟩ := mem_deleteVertices.mp he
    have hv0_not : (⟨0, by omega⟩ : Fin n) ∉ e := disjoint_singleton_right.mp he_disj
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted_triple (hsz heℱ)
    have ha1 : 1 ≤ a.val := by
      have ha_ne : a ≠ ⟨0, by omega⟩ := fun h ↦ hv0_not (h ▸ mem_insert_self _ _)
      have : a.val ≠ 0 := fun h ↦ ha_ne (Fin.ext h)
      omega
    have hb_lt : b.val < s + 1 := by
      by_contra hge
      have hbc_val : b.val < c.val := hbc
      exact hnot_triple_mid (mem_of_isLeftCompressed_triple hlc
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hab hbc
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr (by dsimp; omega)) heℱ)
    have ha_lt : a.val < s + 1 := Nat.lt_trans hab hb_lt
    refine mem_deleteVertices.mpr ⟨mem_extremalF2.mpr ⟨hsz heℱ, ?_⟩, he_disj⟩
    have hsub_seg : ({a, b} : Finset (Fin n)) ⊆ {a, b, c} ∩ finInitialSegment n (s + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨mem_insert_self _ _, mem_finInitialSegment.mpr ha_lt⟩
      · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),
          mem_finInitialSegment.mpr hb_lt⟩
    calc 2
      _ = #({a, b} : Finset (Fin n)) := (card_pair hab.ne).symm
      _ ≤ #({a, b, c} ∩ finInitialSegment n (s + 1)) := card_le_card hsub_seg
  have hdiff_upper := large_shadow_diff_upper hs hn hsz hlc hm_eq hr_ge4 hdel_sub
  have hbad_mem := triple_one_two_two_mul_succ_notMem hs hn hsz hlc hu hdel3_ge
  have hdiff_lower := large_shadow_diff_lower hs hn hlc hbad_mem
  have hcard_lt : #ℱ < #(extremalF2 n s) := by
    have h1 := card_sdiff_add_card_inter ℱ (extremalF2 n s)
    have h2 := card_sdiff_add_card_inter (extremalF2 n s) ℱ
    rw [inter_comm] at h2
    omega
  exact (le_of_lt hcard_lt).trans (card_extremalF2_le_extremalBound n s)

end LargeShadow

/-! ### 3. Lemma 3.3: small-shadow case (`ν(∂ ℱ) ≤ s`) -/

section SmallShadow

private lemma small_shadow_poly_bound {n s m r : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    (hm_le : m ≤ s) (hr_le : r ≤ m) :
    ((r.choose 2 * (n - (2 * m - r + 1)) + (2 * m - r + 1).choose 3 : ℕ) : ℚ) ≤
      max (#(extremalF2 n s) : ℚ) (#(extremalF3 n s) : ℚ) := by
  have hkn : 2 * m - r + 1 ≤ n := by omega
  have hrm2 : r ≤ 2 * m := by omega
  have h1 : ((r.choose 2 * (n - (2 * m - r + 1)) + (2 * m - r + 1).choose 3 : ℕ) : ℚ) =
      (r.choose 2 : ℚ) * ((n : ℚ) - (2 * (m : ℚ) - (r : ℚ) + 1)) +
        ((2 * m - r + 1).choose 3 : ℚ) := by
    push_cast [Nat.cast_sub hkn, Nat.cast_sub hrm2]
    ring
  have hpoly : (r.choose 2 : ℚ) * ((n : ℚ) - (2 * (m : ℚ) - (r : ℚ) + 1)) +
      ((2 * m - r + 1).choose 3 : ℚ) =
      (1 / 3 : ℚ) * (r : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * (r : ℚ) ^ 2 +
        (-((n : ℚ) / 2 - (m : ℚ) + 2 * (m : ℚ) ^ 2 - 2 / 3)) * (r : ℚ) +
        (4 / 3 * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ)) := by
    rw [choose_two_cast_rat, choose_three_cast_rat]
    push_cast [Nat.cast_sub hrm2]
    ring
  have hsecant := rat_cubic_secant_le_max (n := (n : ℚ)) (a := 0) (x := (r : ℚ)) (c := (m : ℚ))
    (b₁ := -((n : ℚ) / 2 - (m : ℚ) + 2 * (m : ℚ) ^ 2 - 2 / 3))
    (b₀ := 4 / 3 * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ))
    (by exact_mod_cast (by omega : 2 ≤ n))
    (Nat.cast_nonneg r) (Nat.cast_le.mpr hr_le) le_rfl
  dsimp only at hsecant
  have hf0_le : (4 / 3 : ℚ) * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ) ≤ (#(extremalF3 n s) : ℚ) := by
    rw [card_extremalF3_rat (by omega)]
    have hm_q : (m : ℚ) ≤ (s : ℚ) := Nat.cast_le.mpr hm_le
    have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hdiff : (4 / 3 : ℚ) * (s : ℚ) ^ 3 - 1 / 3 * (s : ℚ) -
        ((4 / 3 : ℚ) * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ)) =
        ((s : ℚ) - (m : ℚ)) * ((4 / 3 : ℚ) * ((s : ℚ) ^ 2 + (s : ℚ) * (m : ℚ) + (m : ℚ) ^ 2) -
          1 / 3) := by ring
    have hs_q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    have hfac1 : 0 ≤ (s : ℚ) - (m : ℚ) := sub_nonneg.mpr hm_q
    have hfac2 : 0 ≤ (4 / 3 : ℚ) * ((s : ℚ) ^ 2 + (s : ℚ) * (m : ℚ) + (m : ℚ) ^ 2) - 1 / 3 := by
      have hs2 : 9 ≤ (s : ℚ) ^ 2 := by nlinarith
      have hm2 : 0 ≤ (s : ℚ) * (m : ℚ) + (m : ℚ) ^ 2 := by positivity
      linarith
    have hnn := mul_nonneg hfac1 hfac2
    linarith
  have hfm_le : (1 / 3 : ℚ) * (m : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * (m : ℚ) ^ 2 +
      (-((n : ℚ) / 2 - (m : ℚ) + 2 * (m : ℚ) ^ 2 - 2 / 3)) * (m : ℚ) +
      (4 / 3 * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ)) ≤ (#(extremalF2 n s) : ℚ) := by
    rw [card_extremalF2_rat (by omega)]
    have hm_simp : (1 / 3 : ℚ) * (m : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * (m : ℚ) ^ 2 +
        (-((n : ℚ) / 2 - (m : ℚ) + 2 * (m : ℚ) ^ 2 - 2 / 3)) * (m : ℚ) +
        (4 / 3 * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ)) =
        (m : ℚ) * ((m : ℚ) - 1) * (3 * (n : ℚ) - 2 * (m : ℚ) - 2) / 6 := by ring
    have hs_simp : -(1 / 3 : ℚ) * (s : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * (s : ℚ) ^ 2 +
        ((n : ℚ) / 2 - 2 / 3) * (s : ℚ) =
        ((s : ℚ) + 1) * (s : ℚ) * (3 * (n : ℚ) - 2 * (s : ℚ) - 4) / 6 := by ring
    rw [hm_simp, hs_simp]
    have hs_le : (m : ℚ) ≤ (s : ℚ) := Nat.cast_le.mpr hm_le
    have hs_q : (3 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    have hn_q : 2 * (s : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast hn
    have hstep : (m : ℚ) * ((m : ℚ) - 1) * (3 * (n : ℚ) - 2 * (m : ℚ) - 2) ≤
        (s : ℚ) * ((s : ℚ) - 1) * (3 * (n : ℚ) - 2 * (s : ℚ) - 2) := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with h0 | hpos
      · have hm0 : (m : ℚ) = 0 := by exact_mod_cast h0.symm
        rw [hm0]
        have hs1 : 0 ≤ (s : ℚ) - 1 := by linarith
        have hlin : 0 ≤ 3 * (n : ℚ) - 2 * (s : ℚ) - 2 := by linarith
        have hprod : 0 ≤ (s : ℚ) * ((s : ℚ) - 1) * (3 * (n : ℚ) - 2 * (s : ℚ) - 2) := by
          positivity
        linarith
      · have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hpos
        have hdiff_ms : (s : ℚ) * ((s : ℚ) - 1) * (3 * (n : ℚ) - 2 * (s : ℚ) - 2) -
            (m : ℚ) * ((m : ℚ) - 1) * (3 * (n : ℚ) - 2 * (m : ℚ) - 2) =
            ((s : ℚ) - (m : ℚ)) * ((3 * (n : ℚ) - 6 * (s : ℚ) - 6) * ((s : ℚ) + (m : ℚ) - 1) +
              2 * ((s : ℚ) - (m : ℚ)) * ((s : ℚ) + (m : ℚ)) + 2 * (s : ℚ) ^ 2 +
              4 * (s : ℚ) * (m : ℚ) + (6 * (m : ℚ) - 4)) := by ring
        have hs_m : 0 ≤ (s : ℚ) - (m : ℚ) := sub_nonneg.mpr hs_le
        have hsm1 : 0 ≤ (s : ℚ) + (m : ℚ) - 1 := by linarith
        have hn3 : 0 ≤ 3 * (n : ℚ) - 6 * (s : ℚ) - 6 := by linarith
        have h1' : 0 ≤ (3 * (n : ℚ) - 6 * (s : ℚ) - 6) * ((s : ℚ) + (m : ℚ) - 1) :=
          mul_nonneg hn3 hsm1
        have h2' : 0 ≤ 2 * ((s : ℚ) - (m : ℚ)) * ((s : ℚ) + (m : ℚ)) := by positivity
        have h3' : 0 ≤ 2 * (s : ℚ) ^ 2 + 4 * (s : ℚ) * (m : ℚ) + (6 * (m : ℚ) - 4) := by
          have ha : 0 ≤ 2 * (s : ℚ) ^ 2 := by positivity
          have hb : 0 ≤ 4 * (s : ℚ) * (m : ℚ) := by positivity
          linarith
        have hfac2 : 0 ≤ (3 * (n : ℚ) - 6 * (s : ℚ) - 6) * ((s : ℚ) + (m : ℚ) - 1) +
            2 * ((s : ℚ) - (m : ℚ)) * ((s : ℚ) + (m : ℚ)) + 2 * (s : ℚ) ^ 2 +
            4 * (s : ℚ) * (m : ℚ) + (6 * (m : ℚ) - 4) := by linarith
        have hnn := mul_nonneg hs_m hfac2
        linarith
    have hs_gap : (s : ℚ) * ((s : ℚ) - 1) * (3 * (n : ℚ) - 2 * (s : ℚ) - 2) ≤
        ((s : ℚ) + 1) * (s : ℚ) * (3 * (n : ℚ) - 2 * (s : ℚ) - 4) := by
      have hdiff_s : ((s : ℚ) + 1) * (s : ℚ) * (3 * (n : ℚ) - 2 * (s : ℚ) - 4) -
          (s : ℚ) * ((s : ℚ) - 1) * (3 * (n : ℚ) - 2 * (s : ℚ) - 2) =
          6 * (s : ℚ) * ((n : ℚ) - (s : ℚ) - 1) := by ring
      have hpos_gap : 0 ≤ 6 * (s : ℚ) * ((n : ℚ) - (s : ℚ) - 1) := by
        have h1' : 0 ≤ 6 * (s : ℚ) := by linarith
        have h2' : 0 ≤ (n : ℚ) - (s : ℚ) - 1 := by linarith
        exact mul_nonneg h1' h2'
      linarith
    linarith
  have hz : (1 / 3 : ℚ) * (0 : ℚ) ^ 3 + ((n : ℚ) / 2 - 1) * 0 ^ 2 +
      (-((n : ℚ) / 2 - (m : ℚ) + 2 * (m : ℚ) ^ 2 - 2 / 3)) * 0 +
      (4 / 3 * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ)) =
      (4 / 3 : ℚ) * (m : ℚ) ^ 3 - 1 / 3 * (m : ℚ) := by ring
  rw [h1, hpoly]
  refine hsecant.trans ?_
  rw [hz]
  exact max_le (hf0_le.trans (le_max_right _ _)) (hfm_le.trans (le_max_left _ _))

/-- **Lemma 3.3 (Small-shadow case)**: if `3 ≤ s`, `2 * s + 2 ≤ n`, and `ℱ` is a `3`-uniform,
left-compressed family on `Fin n` with `setMatchingNum (∂ ℱ) ≤ s`, then
`#ℱ ≤ extremalBound n s`. -/
theorem lemma_small_shadow {n s : ℕ} (hs : 3 ≤ s) (hn : 2 * s + 2 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized 3)
    (hlc : IsLeftCompressed ℱ) (hshad : setMatchingNum (∂ ℱ) ≤ s) :
    #ℱ ≤ extremalBound n s := by
  have hsz_shad : (∂ ℱ : Set (Finset (Fin n))).Sized 2 := hsz.shadow
  let m : ℕ := setMatchingNum (∂ ℱ)
  let r : ℕ := shiftedCriticalParam (∂ ℱ)
  have hr_le : r ≤ m := shiftedCriticalParam_le (∂ ℱ)
  have hshad_sub : ∂ ℱ ⊆ shiftedMatchingGraph n m r :=
    subset_shiftedMatchingGraph_of_isLeftCompressed hsz_shad hlc.shadow
  have hcard_nat : #ℱ ≤ r.choose 2 * (n - (2 * m - r + 1)) + (2 * m - r + 1).choose 3 :=
    card_le_of_shadow_subset_shiftedMatchingGraph hr_le (by omega) hsz hshad_sub
  have hq_le : (#ℱ : ℚ) ≤ max (#(extremalF2 n s) : ℚ) (#(extremalF3 n s) : ℚ) :=
    ((Nat.cast_le (α := ℚ)).mpr hcard_nat).trans (small_shadow_poly_bound hs hn hshad hr_le)
  have hmax_nat : #ℱ ≤ max #(extremalF2 n s) #(extremalF3 n s) := by
    rcases le_max_iff.mp hq_le with h2 | h3
    · exact le_max_of_le_left (by exact_mod_cast h2)
    · exact le_max_of_le_right (by exact_mod_cast h3)
  exact hmax_nat.trans (max_le (card_extremalF2_le_extremalBound n s)
    (card_extremalF3_le_extremalBound n s))

end SmallShadow

end Papers.arxiv_2206_06218
