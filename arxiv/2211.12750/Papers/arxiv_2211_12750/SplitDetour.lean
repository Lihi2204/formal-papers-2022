module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12750.SplitMatroids

import Mathlib.Tactic.TautoSet

/-!
# Alternating Detour and Common-Color Intersection Bound on Split Matroids

This module formalizes the stuck quadrant analysis, the `(2m + 1)`-step alternating symmetric
exchange detour, and the common-color cardinality inequality outside the double symmetric
difference for elementary split matroids from Section 3.2 of Kristóf Bérczi, Bence Mátravölgyi,
and Tamás Schwarcz, *Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.isFeasibleExchange_elementarySplit_of_tight`:
  hyperedge-tightness criterion for feasibility of a single symmetric exchange in an elementary
  split matroid.
- `Papers.arxiv_2211_12750.Obstruction4.ncard_quadrants_eq`:
  equal positive cardinalities of the four stuck cross-intersection quadrants.
- `Papers.arxiv_2211_12750.Obstruction4.exists_detour_isExchangeSeq`:
  construction of the `(2m + 1)`-step alternating symmetric exchange sequence from `P'` to `P₂`
  using a chosen element `z` twice and every element of `(P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1)` once.
- `Papers.arxiv_2211_12750.Obstruction4.two_le_ncard_inter_sdiff`:
  proof that at least two elements of `(P₁.1 ∩ P₂.1) ∪ (P₁.2 ∩ P₂.2)` lie outside
  `symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)`.

## Source correspondence

In `weighted.tex`:
- Section 3.2 (, line 261, item c)): `Obstruction4.ncard_quadrants_eq`.
- Section 3.2 (, line 263): `Obstruction4.exists_detour_isExchangeSeq`.
- Section 3.2 (, , lines 265–302):
  `Obstruction4.two_le_ncard_inter_sdiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid

/-! ### 1. Hyperedge indicator arithmetic and single-step tightness criterion -/

section StepHelpers

variable {α : Type*}

private noncomputable def memNat (H : Set α) (x : α) : ℕ := by
  classical exact if x ∈ H then 1 else 0

private lemma memNat_of_mem {H : Set α} {x : α} (hx : x ∈ H) : memNat H x = 1 := by
  classical simp [memNat, hx]

private lemma memNat_of_notMem {H : Set α} {x : α} (hx : x ∉ H) : memNat H x = 0 := by
  classical simp [memNat, hx]

private lemma ncard_insert_sdiff_eq {X : Set α} (hX : X.Finite) {u v : α}
    (hu : u ∈ X) (hv : v ∉ X) : (insert v (X \ {u})).ncard = X.ncard := by
  have hv' : v ∉ X \ {u} := fun h ↦ hv h.1
  rw [ncard_insert_of_notMem hv' (hX.subset sdiff_subset)]
  have := ncard_sdiff_singleton_add_one hu hX
  omega

private lemma ncard_insert_sdiff_inter_add {X H : Set α} (hX : X.Finite) {u v : α}
    (hu : u ∈ X) (hv : v ∉ X) :
    (insert v (X \ {u}) ∩ H).ncard + memNat H u = (X ∩ H).ncard + memNat H v := by
  have hv' : v ∉ X \ {u} := fun h ↦ hv h.1
  by_cases huH : u ∈ H
  · have hs : ((X \ {u}) ∩ H).ncard + 1 = (X ∩ H).ncard := by
      have hEq : (X \ {u}) ∩ H = (X ∩ H) \ {u} := by tauto_set
      rw [hEq]
      exact ncard_sdiff_singleton_add_one ⟨hu, huH⟩ (hX.subset inter_subset_left)
    by_cases hvH : v ∈ H
    · have hEq : insert v (X \ {u}) ∩ H = insert v ((X \ {u}) ∩ H) := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      rw [hEq, ncard_insert_of_notMem (fun (h : v ∈ (X \ {u}) ∩ H) ↦ hv' h.1)
        ((hX.subset sdiff_subset).subset inter_subset_left),
        memNat_of_mem huH, memNat_of_mem hvH]
      omega
    · have hEq : insert v (X \ {u}) ∩ H = (X \ {u}) ∩ H := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      rw [hEq, memNat_of_mem huH, memNat_of_notMem hvH]
      omega
  · have hEq0 : (X \ {u}) ∩ H = X ∩ H := by
      ext z; simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]; grind
    by_cases hvH : v ∈ H
    · have hEq : insert v (X \ {u}) ∩ H = insert v (X ∩ H) := by
        rw [← hEq0]
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      have hvnot : v ∉ X ∩ H := fun h ↦ hv h.1
      rw [hEq, ncard_insert_of_notMem hvnot (hX.subset inter_subset_left),
        memNat_of_notMem huH, memNat_of_mem hvH]
    · have hEq : insert v (X \ {u}) ∩ H = X ∩ H := by
        rw [← hEq0]
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
      rw [hEq, memNat_of_notMem huH, memNat_of_notMem hvH]

/-- Sufficient hyperedge-tightness criterion for a feasible symmetric exchange in an elementary
split matroid: exchanging `e ∈ P.1` with `f ∈ P.2` is feasible whenever `insert f (P.1 \ {e})` and
`insert e (P.2 \ {f})` are each tight on at least one defining hyperedge. -/
theorem isFeasibleExchange_elementarySplit_of_tight
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P : Set α × Set α} {e f : α}
    (hP : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P)
    (he : e ∈ P.1) (hf : f ∈ P.2)
    (ht1 : ∃ i, IsHyperedgeTight (insert f (P.1 \ {e})) (H i) (rkBound i))
    (ht2 : ∃ j, IsHyperedgeTight (insert e (P.2 \ {f})) (H j) (rkBound j)) :
    IsFeasibleExchange (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P e f := by
  have hB1 := elementarySplitMatroid_isBase_iff.mp hP.isBase_fst
  have hB2 := elementarySplitMatroid_isBase_iff.mp hP.isBase_snd
  have henot2 : e ∉ P.2 := hP.disjoint.notMem_of_mem_left he
  have hfnot1 : f ∉ P.1 := hP.disjoint.notMem_of_mem_right hf
  obtain ⟨i, hi⟩ := ht1
  obtain ⟨j, hj⟩ := ht2
  refine ⟨⟨he, henot2⟩, ⟨hf, hfnot1⟩,
    elementarySplitMatroid_isBase_of_tight
      (insert_subset (hB2.1 hf) (sdiff_subset.trans hB1.1))
      ((ncard_insert_sdiff_eq (hS.subset hB1.1) he hfnot1).trans hB1.2.1) hi,
    elementarySplitMatroid_isBase_of_tight
      (insert_subset (hB1.1 he) (sdiff_subset.trans hB2.1))
      ((ncard_insert_sdiff_eq (hS.subset hB2.1) hf henot2).trans hB2.2.1) hj⟩

end StepHelpers

/-! ### 2. Stuck quadrant partition and `(2m + 1)`-step alternating detour -/

section AlternatingDetour

variable {α : Type*}

private lemma Obstruction4.rot180 {q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {P P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P P' P₂ i₁ i₂ i₃ i₄) :
    Obstruction4 H rkBound P P' P₂ i₃ i₄ i₁ i₂ where
  ne12 := obs.ne34
  ne13 := obs.ne13.symm
  ne14 := obs.ne23.symm
  ne23 := obs.ne14.symm
  ne24 := obs.ne24.symm
  ne34 := obs.ne12
  tightP_1 := obs.tightP_3
  tightP_3 := obs.tightP_1
  tightP'_1 := obs.tightP'_3
  tightP'_3 := obs.tightP'_1
  tightP₂_1 := obs.tightP₂_3
  tightP₂_3 := obs.tightP₂_1
  tightP_2 := obs.tightP_4
  tightP_4 := obs.tightP_2
  tightP'_2 := obs.tightP'_4
  tightP'_4 := obs.tightP'_2
  tightP₂_2 := obs.tightP₂_4
  tightP₂_4 := obs.tightP₂_2
  sub_symmDiff := fun _ hx ↦ by
    rw [symmDiff_comm (H i₃) (H i₁), symmDiff_comm (H i₄) (H i₂)]
    exact obs.sub_symmDiff hx
  quad12 := obs.quad34
  quad34 := obs.quad12
  quad14 := by obtain ⟨x, hx⟩ := obs.quad23; exact ⟨x, ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  quad23 := by obtain ⟨x, hx⟩ := obs.quad14; exact ⟨x, ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩

private lemma stuck_quadrant_profiles
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₁ P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄)
    (hP' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P')
    (hsubR : P'.1 ∩ P₂.2 ⊆ P₁.1 ∩ P₂.2) (hsubB : P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1)
    (hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1,
      ¬ IsFeasibleExchange
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P' e f) :
    (∀ e ∈ P'.1 ∩ P₂.2,
      (e ∈ H i₁ ∧ e ∈ H i₂ ∧ e ∉ H i₃ ∧ e ∉ H i₄) ∨
        (e ∉ H i₁ ∧ e ∉ H i₂ ∧ e ∈ H i₃ ∧ e ∈ H i₄)) ∧
      (∀ f ∈ P'.2 ∩ P₂.1,
        (f ∈ H i₁ ∧ f ∉ H i₂ ∧ f ∉ H i₃ ∧ f ∈ H i₄) ∨
          (f ∉ H i₁ ∧ f ∈ H i₂ ∧ f ∈ H i₃ ∧ f ∉ H i₄)) := by
  have hB'1 := elementarySplitMatroid_isBase_iff.mp hP'.isBase_fst
  have hB'2 := elementarySplitMatroid_isBase_iff.mp hP'.isBase_snd
  have not_same : ∀ {e f : α} (he : e ∈ P'.1 ∩ P₂.2) (hf : f ∈ P'.2 ∩ P₂.1) (i j : Fin q),
      IsHyperedgeTight P'.1 (H i) (rkBound i) → e ∈ H i → f ∈ H i →
      IsHyperedgeTight P'.2 (H j) (rkBound j) → e ∈ H j → f ∈ H j → False := by
    intro e f he hf i j hti hei hfi htj hej hfj
    have hfnot1 : f ∉ P'.1 := hP'.disjoint.notMem_of_mem_right hf.1
    have henot2 : e ∉ P'.2 := hP'.disjoint.notMem_of_mem_left he.1
    have s1 := ncard_insert_sdiff_inter_add (H := H i) (hS.subset hB'1.1) he.1 hfnot1
    have s2 := ncard_insert_sdiff_inter_add (H := H j) (hS.subset hB'2.1) hf.1 henot2
    rw [memNat_of_mem hei, memNat_of_mem hfi, hti] at s1
    rw [memNat_of_mem hfj, memNat_of_mem hej, htj] at s2
    exact hstuck e he f hf (isFeasibleExchange_elementarySplit_of_tight hP' he.1 hf.1
      ⟨i, by rw [isHyperedgeTight_iff]; omega⟩ ⟨j, by rw [isHyperedgeTight_iff]; omega⟩)
  refine ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩
  · have hsd := obs.sub_symmDiff (Or.inl (hsubR he))
    rcases hsd.1 with ⟨he1, hen3⟩ | ⟨he3, hen1⟩ <;>
      rcases hsd.2 with ⟨he2, hen4⟩ | ⟨he4, hen2⟩
    · exact Or.inl ⟨he1, he2, hen3, hen4⟩
    · obtain ⟨b₁₄, hb₁₄⟩ := obs.quad14
      exact False.elim (not_same he hb₁₄.1.1 i₁ i₄ obs.tightP'_1 he1 hb₁₄.1.2
        obs.tightP'_4 he4 hb₁₄.2)
    · obtain ⟨b₂₃, hb₂₃⟩ := obs.quad23
      exact False.elim (not_same he hb₂₃.1.1 i₃ i₂ obs.tightP'_3 he3 hb₂₃.2
        obs.tightP'_2 he2 hb₂₃.1.2)
    · exact Or.inr ⟨hen1, hen2, he3, he4⟩
  · have hsd := obs.sub_symmDiff (Or.inr (hsubB hf))
    rcases hsd.1 with ⟨hf1, hfn3⟩ | ⟨hf3, hfn1⟩ <;>
      rcases hsd.2 with ⟨hf2, hfn4⟩ | ⟨hf4, hfn2⟩
    · obtain ⟨a₁₂, ha₁₂⟩ := obs.quad12
      exact False.elim (not_same ha₁₂.1.1 hf i₁ i₂ obs.tightP'_1 ha₁₂.1.2 hf1
        obs.tightP'_2 ha₁₂.2 hf2)
    · exact Or.inl ⟨hf1, hfn2, hfn3, hf4⟩
    · exact Or.inr ⟨hfn1, hf2, hf3, hfn4⟩
    · obtain ⟨a₃₄, ha₃₄⟩ := obs.quad34
      exact False.elim (not_same ha₃₄.1.1 hf i₃ i₄ obs.tightP'_3 ha₃₄.1.2 hf3
        obs.tightP'_4 ha₃₄.2 hf4)

private lemma same_tight_cross_ncard {A₁ B₁ A₂ B₂ C : Set α}
    (hA₁ : A₁.Finite) (hA₂ : A₂.Finite)
    (hd₁ : A₁ \ A₂ = A₁ ∩ B₂) (hd₂ : A₂ \ A₁ = B₁ ∩ A₂)
    (ht : (A₁ ∩ C).ncard = (A₂ ∩ C).ncard) :
    ((A₁ ∩ B₂) ∩ C).ncard = ((B₁ ∩ A₂) ∩ C).ncard := by
  have s1 := ncard_inter_add_ncard_sdiff_eq_ncard (A₁ ∩ C) A₂ (hA₁.subset inter_subset_left)
  have s2 := ncard_inter_add_ncard_sdiff_eq_ncard (A₂ ∩ C) A₁ (hA₂.subset inter_subset_left)
  have hi : (A₁ ∩ C) ∩ A₂ = (A₂ ∩ C) ∩ A₁ := by tauto_set
  have hs1 : (A₁ ∩ C) \ A₂ = (A₁ ∩ B₂) ∩ C := by rw [← hd₁]; tauto_set
  have hs2 : (A₂ ∩ C) \ A₁ = (B₁ ∩ A₂) ∩ C := by rw [← hd₂]; tauto_set
  rw [hi, hs1] at s1; rw [hs2] at s2; omega

/-- For a stuck basis pair `P'` satisfying `Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄` with
`P'.1 ∩ P₂.2 ⊆ P₁.1 ∩ P₂.2` and `P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1`, the cross-intersections `P'.1 ∩ P₂.2`
and `P'.2 ∩ P₂.1` partition into four nonempty quadrants of equal positive cardinality. -/
theorem Obstruction4.ncard_quadrants_eq
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₁ P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄)
    (hP' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P')
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc' : AreCompatible P' P₂)
    (hsubR : P'.1 ∩ P₂.2 ⊆ P₁.1 ∩ P₂.2) (hsubB : P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1)
    (hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1,
      ¬ IsFeasibleExchange
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P' e f) :
    let m := (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂).ncard
    1 ≤ m ∧
      P'.1 ∩ P₂.2 = (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂) ∪ (P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄) ∧
      P'.2 ∩ P₂.1 = (P'.2 ∩ P₂.1 ∩ H i₁ ∩ H i₄) ∪ (P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃) ∧
      (P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄).ncard = m ∧
      (P'.2 ∩ P₂.1 ∩ H i₁ ∩ H i₄).ncard = m ∧
      (P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃).ncard = m ∧
      (P'.1 ∩ P₂.2).ncard = 2 * m := by
  intro m
  obtain ⟨profR, profB⟩ := stuck_quadrant_profiles obs hP' hsubR hsubB hstuck
  have hP'1fin : P'.1.Finite := hS.subset (elementarySplitMatroid_isBase_iff.mp hP'.isBase_fst).1
  have hP'2fin : P'.2.Finite := hS.subset (elementarySplitMatroid_isBase_iff.mp hP'.isBase_snd).1
  have hP₂1fin : P₂.1.Finite := hS.subset (elementarySplitMatroid_isBase_iff.mp hP₂.isBase_fst).1
  have hP₂2fin : P₂.2.Finite := hS.subset (elementarySplitMatroid_isBase_iff.mp hP₂.isBase_snd).1
  have hm_pos : 1 ≤ m :=
    (ncard_pos (((hP'1fin.subset inter_subset_left).subset inter_subset_left).subset
      inter_subset_left)).mpr obs.quad12
  have hDR_eq : P'.1 ∩ P₂.2 = (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂) ∪ (P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄) := by
    ext e; refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.1.1) (fun h' ↦ h'.1.1)⟩
    exact (profR e he).elim (fun h ↦ Or.inl ⟨⟨he, h.1⟩, h.2.1⟩)
      (fun h ↦ Or.inr ⟨⟨he, h.2.2.1⟩, h.2.2.2⟩)
  have hDB_eq : P'.2 ∩ P₂.1 = (P'.2 ∩ P₂.1 ∩ H i₁ ∩ H i₄) ∪ (P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃) := by
    ext f; refine ⟨fun hf ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.1.1) (fun h' ↦ h'.1.1)⟩
    exact (profB f hf).elim (fun h ↦ Or.inl ⟨⟨hf, h.1⟩, h.2.2.2⟩)
      (fun h ↦ Or.inr ⟨⟨hf, h.2.1⟩, h.2.2.1⟩)
  have hDR1 : (P'.1 ∩ P₂.2) ∩ H i₁ = P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂ := by
    ext e; refine ⟨fun ⟨he, h1⟩ ↦ ?_, fun h ↦ ⟨h.1.1, h.1.2⟩⟩
    exact (profR e he).elim (fun h ↦ ⟨⟨he, h1⟩, h.2.1⟩) (fun h ↦ absurd h1 h.1)
  have hDR2 : (P'.1 ∩ P₂.2) ∩ H i₂ = P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂ := by
    ext e; refine ⟨fun ⟨he, h2⟩ ↦ ?_, fun h ↦ ⟨h.1.1, h.2⟩⟩
    exact (profR e he).elim (fun h ↦ ⟨⟨he, h.1⟩, h2⟩) (fun h ↦ absurd h2 h.2.1)
  have hDR3 : (P'.1 ∩ P₂.2) ∩ H i₃ = P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄ := by
    ext e; refine ⟨fun ⟨he, h3⟩ ↦ ?_, fun h ↦ ⟨h.1.1, h.1.2⟩⟩
    exact (profR e he).elim (fun h ↦ absurd h3 h.2.2.1) (fun h ↦ ⟨⟨he, h3⟩, h.2.2.2⟩)
  have hDB1 : (P'.2 ∩ P₂.1) ∩ H i₁ = P'.2 ∩ P₂.1 ∩ H i₁ ∩ H i₄ := by
    ext f; refine ⟨fun ⟨hf, h1⟩ ↦ ?_, fun h ↦ ⟨h.1.1, h.1.2⟩⟩
    exact (profB f hf).elim (fun h ↦ ⟨⟨hf, h1⟩, h.2.2.2⟩) (fun h ↦ absurd h1 h.1)
  have hDB2 : (P'.2 ∩ P₂.1) ∩ H i₂ = P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃ := by
    ext f; refine ⟨fun ⟨hf, h2⟩ ↦ ?_, fun h ↦ ⟨h.1.1, h.1.2⟩⟩
    exact (profB f hf).elim (fun h ↦ absurd h2 h.2.1) (fun h ↦ ⟨⟨hf, h2⟩, h.2.2.1⟩)
  have hDB3 : (P'.2 ∩ P₂.1) ∩ H i₃ = P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃ := by
    ext f; refine ⟨fun ⟨hf, h3⟩ ↦ ?_, fun h ↦ ⟨h.1.1, h.2⟩⟩
    exact (profB f hf).elim (fun h ↦ absurd h3 h.2.2.1) (fun h ↦ ⟨⟨hf, h.2.1⟩, h3⟩)
  have heq1 := same_tight_cross_ncard (C := H i₁) hP'1fin hP₂1fin
    (hc'.fst_sdiff_fst hP' hP₂) (by rw [hc'.fst_sdiff_fst' hP' hP₂, inter_comm])
    (obs.tightP'_1.trans obs.tightP₂_1.symm)
  have heq3 := same_tight_cross_ncard (C := H i₃) hP'1fin hP₂1fin
    (hc'.fst_sdiff_fst hP' hP₂) (by rw [hc'.fst_sdiff_fst' hP' hP₂, inter_comm])
    (obs.tightP'_3.trans obs.tightP₂_3.symm)
  have heq2 := same_tight_cross_ncard (C := H i₂) hP'2fin hP₂2fin
    (hc'.snd_sdiff_snd hP' hP₂) (by rw [hc'.snd_sdiff_snd' hP' hP₂, inter_comm])
    (obs.tightP'_2.trans obs.tightP₂_2.symm)
  rw [hDR1, hDB1] at heq1
  rw [hDR3, hDB3] at heq3
  rw [hDB2, hDR2] at heq2
  have hdj_DR : Disjoint (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂) (P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄) :=
    disjoint_left.mpr fun e he12 he34 ↦ (profR e he12.1.1).elim
      (fun h ↦ h.2.2.1 he34.1.2) (fun h ↦ h.1 he12.1.2)
  have hcard_DR : (P'.1 ∩ P₂.2).ncard = 2 * m := by
    conv_lhs => rw [hDR_eq]
    rw [ncard_union_eq hdj_DR
      (((hP'1fin.subset inter_subset_left).subset inter_subset_left).subset inter_subset_left)
      (((hP'1fin.subset inter_subset_left).subset inter_subset_left).subset inter_subset_left)]
    dsimp only [m]; omega
  exact ⟨hm_pos, hDR_eq, hDB_eq, by dsimp only [m]; omega, by dsimp only [m]; omega,
    by dsimp only [m]; omega, hcard_DR⟩

private lemma exists_nodup_list_of_finite {X : Set α} (hX : X.Finite) :
    ∃ l : List α, l.Nodup ∧ l.length = X.ncard ∧ ∀ x, x ∈ l ↔ x ∈ X := by
  suffices ∀ n (Y : Set α), Y.Finite → Y.ncard = n →
      ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ x ∈ Y from
    this X.ncard X hX rfl
  intro n; induction n with
  | zero =>
    intro Y hY h0
    rw [(ncard_eq_zero hY).mp h0]
    exact ⟨[], List.nodup_nil, rfl, fun x ↦ by simp⟩
  | succ n ih =>
    intro Y hY hn
    obtain ⟨a, ha⟩ := (ncard_pos hY).mp (by omega)
    have hcard := ncard_sdiff_singleton_add_one ha hY
    obtain ⟨l, hnd, hlen, hmem⟩ := ih (Y \ {a}) (hY.subset sdiff_subset) (by omega)
    have hanot : a ∉ l := fun h ↦ (hmem a).mp h |>.2 rfl
    refine ⟨a :: l, List.nodup_cons.mpr ⟨hanot, hnd⟩, by simp [hlen], fun x ↦ ?_⟩
    rw [List.mem_cons, hmem]
    classical exact ⟨fun h ↦ h.elim (fun rfl_x ↦ rfl_x ▸ ha) (fun h' ↦ h'.1),
      fun hxY ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hxY, hxa⟩⟩

private def interleave : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => x :: y :: interleave xs ys

private lemma length_interleave {xs ys : List α} (h : xs.length = ys.length) :
    (interleave xs ys).length = 2 * xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs' ih =>
    rcases ys with _ | ⟨y, ys'⟩
    · simp at h
    · simp only [List.length_cons] at h ⊢
      rw [interleave, List.length_cons, List.length_cons, ih (by omega)]; omega

private lemma mem_interleave_iff {xs ys : List α} (h : xs.length = ys.length) (a : α) :
    a ∈ interleave xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs generalizing ys with
  | nil =>
    cases List.eq_nil_of_length_eq_zero h.symm
    simp [interleave]
  | cons x xs' ih =>
    rcases ys with _ | ⟨y, ys'⟩
    · simp at h
    · simp only [List.length_cons] at h
      have hih := ih (ys := ys') (by omega)
      simp only [interleave, List.mem_cons, hih]
      tauto

private lemma nodup_interleave {xs ys : List α} (h : xs.length = ys.length)
    (hxs : xs.Nodup) (hys : ys.Nodup) (hdj : ∀ a ∈ xs, a ∉ ys) :
    (interleave xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => exact List.nodup_nil
  | cons x xs' ih =>
    rcases ys with _ | ⟨y, ys'⟩
    · simp at h
    · simp only [List.length_cons] at h
      obtain ⟨hx_not, hxs'⟩ := List.nodup_cons.mp hxs
      obtain ⟨hy_not, hys'⟩ := List.nodup_cons.mp hys
      have hxy : x ≠ y := fun hEq ↦ hdj x List.mem_cons_self (hEq ▸ List.mem_cons_self)
      have hx_not_int : x ∉ interleave xs' ys' := by
        rw [mem_interleave_iff (by omega)]
        exact fun hm ↦ hm.elim hx_not fun hy' ↦
          hdj x List.mem_cons_self (List.mem_cons_of_mem _ hy')
      have hy_not_int : y ∉ interleave xs' ys' := by
        rw [mem_interleave_iff (by omega)]
        exact fun hm ↦ hm.elim (fun hx' ↦ hdj y (List.mem_cons_of_mem _ hx') List.mem_cons_self)
          hy_not
      rw [interleave, List.nodup_cons, List.nodup_cons]
      exact ⟨fun hm ↦ (List.mem_cons.mp hm).elim hxy hx_not_int, hy_not_int,
        ih (by omega) hxs' hys' fun a ha hy' ↦
          hdj a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hy')⟩

private lemma memNat_setOf_cons {a : α} {as : List α} (ha : a ∉ as) (w : α) :
    memNat {x | x ∈ a :: as} w = memNat ({a} : Set α) w + memNat {x | x ∈ as} w := by
  by_cases hwa : w = a
  · subst hwa
    rw [memNat_of_mem (H := {x | x ∈ w :: as}) List.mem_cons_self,
      memNat_of_mem (H := ({w} : Set α)) rfl, memNat_of_notMem (H := {x | x ∈ as}) ha]
  · have hiff : w ∈ a :: as ↔ w ∈ as := by simp [hwa]
    rw [memNat_of_notMem (H := ({a} : Set α)) (by simpa using hwa), zero_add]
    by_cases hwas : w ∈ as
    · rw [memNat_of_mem (H := {x | x ∈ a :: as}) (hiff.mpr hwas),
        memNat_of_mem (H := {x | x ∈ as}) hwas]
    · rw [memNat_of_notMem (H := {x | x ∈ a :: as}) (mt hiff.mp hwas),
        memNat_of_notMem (H := {x | x ∈ as}) hwas]

private lemma elemUseCount_zip_nodup {M : Matroid α} {P₁ P₂ : Set α × Set α}
    {ls₁ ls₂ : List α}
    (hseq : IsExchangeSeq M P₁ (List.zip ls₁ ls₂) P₂)
    (hlen : ls₁.length = ls₂.length)
    (hnd₁ : ls₁.Nodup) (hnd₂ : ls₂.Nodup) (w : α) :
    elemUseCount (List.zip ls₁ ls₂) w =
      memNat {x | x ∈ ls₁} w + memNat {x | x ∈ ls₂} w := by
  induction ls₁ generalizing P₁ ls₂ with
  | nil =>
    cases List.eq_nil_of_length_eq_zero hlen.symm
    simp [memNat_of_notMem]
  | cons a as ih =>
    rcases ls₂ with _ | ⟨b, bs⟩
    · simp at hlen
    · simp only [List.length_cons] at hlen
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd₁
      obtain ⟨hb_not, hbs_nd⟩ := List.nodup_cons.mp hnd₂
      obtain ⟨_, hf, hrest⟩ := isExchangeSeq_cons_iff.mp hseq
      have hab : a ≠ b := hf.ne
      have hrec := ih hrest (by omega) has_nd hbs_nd
      rw [List.zip_cons_cons, memNat_setOf_cons ha_not w, memNat_setOf_cons hb_not w]
      by_cases hwa : a = w
      · subst hwa
        rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl), hrec,
          memNat_of_mem (H := ({a} : Set α)) rfl,
          memNat_of_notMem (H := ({b} : Set α)) (by simpa using hab)]; omega
      · by_cases hwb : b = w
        · subst hwb
          rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl), hrec,
            memNat_of_notMem (H := ({a} : Set α)) (by simpa using Ne.symm hwa),
            memNat_of_mem (H := ({b} : Set α)) rfl]; omega
        · rw [elemUseCount_cons_of_ne (p := (a, b)) hwa hwb, hrec,
            memNat_of_notMem (H := ({a} : Set α)) (by simpa using Ne.symm hwa),
            memNat_of_notMem (H := ({b} : Set α)) (by simpa using Ne.symm hwb)]; omega

private lemma setOf_mem_cons_sdiff {a : α} {l : List α} (hnd : (a :: l).Nodup) :
    {x | x ∈ a :: l} \ {a} = {x | x ∈ l} := by
  have ha : a ∉ l := (List.nodup_cons.mp hnd).1
  ext x; simp only [mem_sdiff, List.mem_cons, mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, fun hEq ↦ ha (hEq ▸ h)⟩⟩

private def midPair (P₂ : Set α × Set α) (z : α) (remR remB : Set α) : Set α × Set α :=
  ((P₂.1 \ insert z remB) ∪ remR, (P₂.2 \ remR) ∪ insert z remB)

private lemma symmExchange_start_eq_midPair {M : Matroid α} {P' P₂ : Set α × Set α}
    (hP' : IsBasisPair M P') (hP₂ : IsBasisPair M P₂) (hc' : AreCompatible P' P₂)
    {z b₀ : α} (hz : z ∈ P'.1 ∩ P₂.1) (hb₀ : b₀ ∈ P'.2 ∩ P₂.1) :
    symmExchange P' z b₀ = midPair P₂ z (P'.1 ∩ P₂.2) ((P'.2 ∩ P₂.1) \ {b₀}) := by
  have h1 : insert b₀ (P'.1 \ {z}) =
      (P₂.1 \ insert z ((P'.2 ∩ P₂.1) \ {b₀})) ∪ (P'.1 ∩ P₂.2) := by
    ext x
    simp only [mem_insert_iff, mem_sdiff, mem_union, mem_inter_iff, mem_singleton_iff]
    have hxU : x ∈ P'.1 ∪ P'.2 ↔ x ∈ P₂.1 ∪ P₂.2 := Eq.to_iff (congr_arg (x ∈ ·) hc')
    have hd1 : ¬ (x ∈ P'.1 ∧ x ∈ P'.2) := fun ⟨h1, h2⟩ ↦ hP'.disjoint.notMem_of_mem_left h1 h2
    have hd2 : ¬ (x ∈ P₂.1 ∧ x ∈ P₂.2) := fun ⟨h1, h2⟩ ↦ hP₂.disjoint.notMem_of_mem_left h1 h2
    have hzb₀ : z ≠ b₀ := fun h ↦ hP'.disjoint.notMem_of_mem_left hz.1 (h ▸ hb₀.1)
    grind
  have h2 : insert z (P'.2 \ {b₀}) =
      (P₂.2 \ (P'.1 ∩ P₂.2)) ∪ insert z ((P'.2 ∩ P₂.1) \ {b₀}) := by
    ext x
    simp only [mem_insert_iff, mem_sdiff, mem_union, mem_inter_iff, mem_singleton_iff]
    have hxU : x ∈ P'.1 ∪ P'.2 ↔ x ∈ P₂.1 ∪ P₂.2 := Eq.to_iff (congr_arg (x ∈ ·) hc')
    have hd1 : ¬ (x ∈ P'.1 ∧ x ∈ P'.2) := fun ⟨h1, h2⟩ ↦ hP'.disjoint.notMem_of_mem_left h1 h2
    have hd2 : ¬ (x ∈ P₂.1 ∧ x ∈ P₂.2) := fun ⟨h1, h2⟩ ↦ hP₂.disjoint.notMem_of_mem_left h1 h2
    grind
  exact Prod.ext h1 h2

private lemma symmExchange_midPair_step {P₂ : Set α × Set α} (hdj₂ : Disjoint P₂.1 P₂.2)
    {z : α} (hz : z ∈ P₂.1) {remR remB : Set α}
    (hremR : remR ⊆ P₂.2) (hremB : remB ⊆ P₂.1) (hz_notB : z ∉ remB)
    {u v : α} (hu : u ∈ remR) (hv : v ∈ remB) :
    u ∈ (midPair P₂ z remR remB).1 ∧ v ∈ (midPair P₂ z remR remB).2 ∧
      symmExchange (midPair P₂ z remR remB) u v =
        midPair P₂ z (remR \ {u}) (remB \ {v}) := by
  have hv_ne_z : v ≠ z := fun h ↦ hz_notB (h ▸ hv)
  refine ⟨Or.inr hu, Or.inr (Or.inr hv), Prod.ext ?_ ?_⟩
  · ext x
    simp only [midPair, symmExchange_fst, mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    have : x ∈ remR → x ∉ P₂.1 := fun h ↦ hdj₂.notMem_of_mem_right (hremR h)
    grind
  · ext x
    simp only [midPair, symmExchange_snd, mem_insert_iff, mem_sdiff, mem_union, mem_singleton_iff]
    have : x ∈ remB → x ∉ P₂.2 := fun h ↦ hdj₂.notMem_of_mem_left (hremB h)
    have : z ∉ P₂.2 := hdj₂.notMem_of_mem_left hz
    grind

private lemma symmExchange_midPair_end {P₂ : Set α × Set α} (hdj₂ : Disjoint P₂.1 P₂.2)
    {z y : α} (hz : z ∈ P₂.1) (hy : y ∈ P₂.2) :
    y ∈ (midPair P₂ z {y} ∅).1 ∧ z ∈ (midPair P₂ z {y} ∅).2 ∧
      symmExchange (midPair P₂ z {y} ∅) y z = P₂ := by
  have hynot1 : y ∉ P₂.1 := hdj₂.notMem_of_mem_right hy
  have hznot2 : z ∉ P₂.2 := hdj₂.notMem_of_mem_left hz
  refine ⟨Or.inr rfl, Or.inr (Or.inl rfl), Prod.ext ?_ ?_⟩
  · ext x
    simp only [midPair, symmExchange_fst, mem_insert_iff, mem_sdiff, mem_union,
      mem_singleton_iff, mem_empty_iff_false, or_false]; grind
  · ext x
    simp only [midPair, symmExchange_snd, mem_insert_iff, mem_sdiff, mem_union,
      mem_singleton_iff, mem_empty_iff_false, or_false]; grind

private lemma midPair_nil_seq
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ : Set α × Set α} {z y : α}
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hz : z ∈ P₂.1) (hy : y ∈ P₂.2)
    (hcur : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (midPair P₂ z {x | x ∈ [y]} {x | x ∈ ([] : List α)})) :
    IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (midPair P₂ z {x | x ∈ [y]} {x | x ∈ ([] : List α)}) [(y, z)] P₂ := by
  have hcur_eq : midPair P₂ z {x | x ∈ [y]} {x | x ∈ ([] : List α)} = midPair P₂ z {y} ∅ := by
    have hr : {x : α | x ∈ [y]} = {y} := by ext x; simp
    have hb : {x : α | x ∈ ([] : List α)} = ∅ := by ext x; simp
    rw [hr, hb]
  obtain ⟨hy1, hz2, hend⟩ := symmExchange_midPair_end hP₂.disjoint hz hy
  rw [← hcur_eq] at hy1 hz2 hend
  have hf : IsFeasibleExchange (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (midPair P₂ z {x | x ∈ [y]} {x | x ∈ ([] : List α)}) y z :=
    ⟨⟨hy1, hcur.disjoint.notMem_of_mem_left hy1⟩,
      ⟨hz2, hcur.disjoint.notMem_of_mem_right hz2⟩,
      by rw [← symmExchange_fst, hend]; exact hP₂.isBase_fst,
      by rw [← symmExchange_snd, hend]; exact hP₂.isBase_snd⟩
  have hnil : IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (symmExchange (midPair P₂ z {x | x ∈ [y]} {x | x ∈ ([] : List α)}) y z) [] P₂ := by
    rw [hend]; exact .nil hP₂
  exact .cons hcur hf hnil

private lemma midPair_cons_seq
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ : Set α × Set α} {z u w : α} {rs ws : List α}
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hz : z ∈ P₂.1)
    (hndR : (u :: rs).Nodup) (hndB : (w :: ws).Nodup)
    (hsubR : {x | x ∈ u :: rs} ⊆ P₂.2) (hsubB : {x | x ∈ w :: ws} ⊆ P₂.1 \ {z})
    (hcur : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws}))
    (htR : ∃ i, ((midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws}).1 ∩ H i).ncard +
      memNat (H i) w = rkBound i + memNat (H i) u)
    (htB : ∃ j, ((midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws}).2 ∩ H j).ncard +
      memNat (H j) u = rkBound j + memNat (H j) w)
    (hk : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        (midPair P₂ z {x | x ∈ rs} {x | x ∈ ws}) →
      (∀ k, ((midPair P₂ z {x | x ∈ rs} {x | x ∈ ws}).1 ∩ H k).ncard + memNat (H k) u =
        ((midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws}).1 ∩ H k).ncard + memNat (H k) w) →
      (∀ k, ((midPair P₂ z {x | x ∈ rs} {x | x ∈ ws}).2 ∩ H k).ncard + memNat (H k) w =
        ((midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws}).2 ∩ H k).ncard + memNat (H k) u) →
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        (midPair P₂ z {x | x ∈ rs} {x | x ∈ ws}) (List.zip rs (ws ++ [z])) P₂) :
    IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
      (midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws})
      (List.zip (u :: rs) ((w :: ws) ++ [z])) P₂ := by
  let cur := midPair P₂ z {x | x ∈ u :: rs} {x | x ∈ w :: ws}
  let nxt := midPair P₂ z {x | x ∈ rs} {x | x ∈ ws}
  obtain ⟨hu_cur, hw_cur, hstep⟩ := symmExchange_midPair_step hP₂.disjoint hz hsubR
    (fun x hx ↦ (hsubB hx).1) (fun hm ↦ (hsubB hm).2 rfl) List.mem_cons_self List.mem_cons_self
  rw [setOf_mem_cons_sdiff hndR, setOf_mem_cons_sdiff hndB] at hstep
  have hstep1 : insert w (cur.1 \ {u}) = nxt.1 := congr_arg Prod.fst hstep
  have hstep2 : insert u (cur.2 \ {w}) = nxt.2 := congr_arg Prod.snd hstep
  have hcur1_fin : cur.1.Finite :=
    hS.subset (elementarySplitMatroid_isBase_iff.mp hcur.isBase_fst).1
  have hcur2_fin : cur.2.Finite :=
    hS.subset (elementarySplitMatroid_isBase_iff.mp hcur.isBase_snd).1
  have hw_not1 : w ∉ cur.1 := hcur.disjoint.notMem_of_mem_right hw_cur
  have hu_not2 : u ∉ cur.2 := hcur.disjoint.notMem_of_mem_left hu_cur
  have hd1 : ∀ k, (nxt.1 ∩ H k).ncard + memNat (H k) u =
      (cur.1 ∩ H k).ncard + memNat (H k) w := fun k ↦ by
    have h := ncard_insert_sdiff_inter_add (H := H k) hcur1_fin hu_cur hw_not1
    rwa [hstep1] at h
  have hd2 : ∀ k, (nxt.2 ∩ H k).ncard + memNat (H k) w =
      (cur.2 ∩ H k).ncard + memNat (H k) u := fun k ↦ by
    have h := ncard_insert_sdiff_inter_add (H := H k) hcur2_fin hw_cur hu_not2
    rwa [hstep2] at h
  obtain ⟨i, hi⟩ := htR
  obtain ⟨j, hj⟩ := htB
  have hf := isFeasibleExchange_elementarySplit_of_tight hcur hu_cur hw_cur
    ⟨i, by rw [isHyperedgeTight_iff]; dsimp only [cur] at hstep1 hd1; rw [hstep1]
           have := hd1 i; omega⟩
    ⟨j, by rw [isHyperedgeTight_iff]; dsimp only [cur] at hstep2 hd2; rw [hstep2]
           have := hd2 j; omega⟩
  have htail := hk (hstep ▸ hf.isBasisPair_symmExchange hcur) hd1 hd2
  rw [← hstep] at htail
  exact .cons hcur hf htail

private lemma detour_tail_caseA
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ : Set α × Set α} {i₁ i₂ i₃ : Fin q} {z : α}
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hz : z ∈ P₂.1) (bs' : List α) :
    ∀ (y : α) (xs₁' xs₂' ds' : List α),
      xs₁'.length = bs'.length → xs₂'.length = bs'.length → ds'.length = bs'.length →
      (y :: interleave xs₁' xs₂').Nodup → (interleave bs' ds').Nodup →
      {x | x ∈ y :: interleave xs₁' xs₂'} ⊆ P₂.2 →
      {x | x ∈ interleave bs' ds'} ⊆ P₂.1 \ {z} →
      (y ∉ H i₁ ∧ y ∉ H i₂ ∧ y ∈ H i₃) →
      (∀ x ∈ xs₁', x ∈ H i₁ ∧ x ∈ H i₂ ∧ x ∉ H i₃) →
      (∀ x ∈ xs₂', x ∉ H i₁ ∧ x ∉ H i₂ ∧ x ∈ H i₃) →
      (∀ b ∈ bs', b ∈ H i₁ ∧ b ∉ H i₂ ∧ b ∉ H i₃) →
      (∀ d ∈ ds', d ∉ H i₁ ∧ d ∈ H i₂ ∧ d ∈ H i₃) →
      let cur := midPair P₂ z {x | x ∈ y :: interleave xs₁' xs₂'} {x | x ∈ interleave bs' ds'}
      IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) cur →
      (cur.1 ∩ H i₁).ncard + 1 = rkBound i₁ →
      (cur.1 ∩ H i₃).ncard = rkBound i₃ →
      (cur.2 ∩ H i₂).ncard = rkBound i₂ →
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) cur
        (List.zip (y :: interleave xs₁' xs₂') (interleave bs' ds' ++ [z])) P₂ := by
  induction bs' with
  | nil =>
    intro y xs₁' xs₂' ds' hl1 hl2 hld _ _ hsubR _ _ _ _ _ _ cur hcur _ _ _
    cases List.eq_nil_of_length_eq_zero hl1
    cases List.eq_nil_of_length_eq_zero hl2
    cases List.eq_nil_of_length_eq_zero hld
    exact midPair_nil_seq hP₂ hz (hsubR List.mem_cons_self) hcur
  | cons b₁ bs'' ih =>
    intro y xs₁' xs₂' ds' hl1 hl2 hld hndR hndB hsubR hsubB hy hxs1 hxs2 hbs hds
      cur hcur ht1 ht3 ht2
    rcases xs₁' with _ | ⟨a₁, xs₁''⟩; · simp at hl1
    rcases xs₂' with _ | ⟨c₁, xs₂''⟩; · simp at hl2
    rcases ds' with _ | ⟨d₁, ds''⟩; · simp at hld
    simp only [List.length_cons] at hl1 hl2 hld
    dsimp only [cur, interleave] at ht1 ht3 ht2 hcur hndR hndB hsubR hsubB ⊢
    have hb₁ := hbs b₁ List.mem_cons_self
    have ha₁ := hxs1 a₁ List.mem_cons_self
    have hc₁ := hxs2 c₁ List.mem_cons_self
    have hd₁ := hds d₁ List.mem_cons_self
    have hndR1 := (List.nodup_cons.mp hndR).2
    have hndR2 := (List.nodup_cons.mp hndR1).2
    have hndB1 := (List.nodup_cons.mp hndB).2
    have hndB2 := (List.nodup_cons.mp hndB1).2
    have hsubR1 : {x | x ∈ a₁ :: c₁ :: interleave xs₁'' xs₂''} ⊆ P₂.2 :=
      fun x hx ↦ hsubR (List.mem_cons_of_mem y hx)
    have hsubR2 : {x | x ∈ c₁ :: interleave xs₁'' xs₂''} ⊆ P₂.2 :=
      fun x hx ↦ hsubR1 (List.mem_cons_of_mem a₁ hx)
    have hsubB1 : {x | x ∈ d₁ :: interleave bs'' ds''} ⊆ P₂.1 \ {z} :=
      fun x hx ↦ hsubB (List.mem_cons_of_mem b₁ hx)
    have hsubB2 : {x | x ∈ interleave bs'' ds''} ⊆ P₂.1 \ {z} :=
      fun x hx ↦ hsubB1 (List.mem_cons_of_mem d₁ hx)
    refine midPair_cons_seq hP₂ hz hndR hndB hsubR hsubB hcur
      ⟨i₁, by rw [memNat_of_notMem hy.1, memNat_of_mem hb₁.1]; omega⟩
      ⟨i₂, by rw [memNat_of_notMem hy.2.1, memNat_of_notMem hb₁.2.1]; omega⟩
      fun hS' hd1_1 hd2_1 ↦ ?_
    have c1_1 := hd1_1 i₁; have c1_3 := hd1_1 i₃; have c1_2 := hd2_1 i₂
    rw [memNat_of_notMem hy.1, memNat_of_mem hb₁.1] at c1_1
    rw [memNat_of_mem hy.2.2, memNat_of_notMem hb₁.2.2] at c1_3
    rw [memNat_of_notMem hb₁.2.1, memNat_of_notMem hy.2.1] at c1_2
    refine midPair_cons_seq hP₂ hz hndR1 hndB1 hsubR1 hsubB1 hS'
      ⟨i₃, by rw [memNat_of_notMem ha₁.2.2, memNat_of_mem hd₁.2.2]; omega⟩
      ⟨i₂, by rw [memNat_of_mem ha₁.2.1, memNat_of_mem hd₁.2.1]; omega⟩
      fun hS'' hd1_2 hd2_2 ↦ ?_
    have c2_1 := hd1_2 i₁; have c2_3 := hd1_2 i₃; have c2_2 := hd2_2 i₂
    rw [memNat_of_mem ha₁.1, memNat_of_notMem hd₁.1] at c2_1
    rw [memNat_of_notMem ha₁.2.2, memNat_of_mem hd₁.2.2] at c2_3
    rw [memNat_of_mem hd₁.2.1, memNat_of_mem ha₁.2.1] at c2_2
    exact ih c₁ xs₁'' xs₂'' ds'' (by omega) (by omega) (by omega) hndR2 hndB2 hsubR2 hsubB2 hc₁
      (fun x hx ↦ hxs1 x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hxs2 x (List.mem_cons_of_mem _ hx))
      (fun b hb ↦ hbs b (List.mem_cons_of_mem _ hb))
      (fun d hd ↦ hds d (List.mem_cons_of_mem _ hd))
      hS'' (by omega) (by omega) (by omega)

private lemma detour_tail_caseB
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₂ : Set α × Set α} {i₁ i₂ i₄ : Fin q} {z : α}
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hz : z ∈ P₂.1) (bs' : List α) :
    ∀ (y : α) (xs₁' xs₂' ds' : List α),
      xs₁'.length = bs'.length → xs₂'.length = bs'.length → ds'.length = bs'.length →
      (y :: interleave xs₁' xs₂').Nodup → (interleave bs' ds').Nodup →
      {x | x ∈ y :: interleave xs₁' xs₂'} ⊆ P₂.2 →
      {x | x ∈ interleave bs' ds'} ⊆ P₂.1 \ {z} →
      (y ∈ H i₁ ∧ y ∈ H i₂ ∧ y ∉ H i₄) →
      (∀ x ∈ xs₁', x ∉ H i₁ ∧ x ∉ H i₂ ∧ x ∈ H i₄) →
      (∀ x ∈ xs₂', x ∈ H i₁ ∧ x ∈ H i₂ ∧ x ∉ H i₄) →
      (∀ b ∈ bs', b ∈ H i₁ ∧ b ∉ H i₂ ∧ b ∈ H i₄) →
      (∀ d ∈ ds', d ∉ H i₁ ∧ d ∈ H i₂ ∧ d ∉ H i₄) →
      let cur := midPair P₂ z {x | x ∈ y :: interleave xs₁' xs₂'} {x | x ∈ interleave bs' ds'}
      IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) cur →
      (cur.1 ∩ H i₁).ncard = rkBound i₁ →
      (cur.2 ∩ H i₂).ncard + 1 = rkBound i₂ →
      (cur.2 ∩ H i₄).ncard = rkBound i₄ →
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) cur
        (List.zip (y :: interleave xs₁' xs₂') (interleave bs' ds' ++ [z])) P₂ := by
  induction bs' with
  | nil =>
    intro y xs₁' xs₂' ds' hl1 hl2 hld _ _ hsubR _ _ _ _ _ _ cur hcur _ _ _
    cases List.eq_nil_of_length_eq_zero hl1
    cases List.eq_nil_of_length_eq_zero hl2
    cases List.eq_nil_of_length_eq_zero hld
    exact midPair_nil_seq hP₂ hz (hsubR List.mem_cons_self) hcur
  | cons b₁ bs'' ih =>
    intro y xs₁' xs₂' ds' hl1 hl2 hld hndR hndB hsubR hsubB hy hxs1 hxs2 hbs hds
      cur hcur ht1 ht2 ht4
    rcases xs₁' with _ | ⟨c₁, xs₁''⟩; · simp at hl1
    rcases xs₂' with _ | ⟨a₁, xs₂''⟩; · simp at hl2
    rcases ds' with _ | ⟨d₁, ds''⟩; · simp at hld
    simp only [List.length_cons] at hl1 hl2 hld
    dsimp only [cur, interleave] at ht1 ht2 ht4 hcur hndR hndB hsubR hsubB ⊢
    have hb₁ := hbs b₁ List.mem_cons_self
    have hc₁ := hxs1 c₁ List.mem_cons_self
    have ha₁ := hxs2 a₁ List.mem_cons_self
    have hd₁ := hds d₁ List.mem_cons_self
    have hndR1 := (List.nodup_cons.mp hndR).2
    have hndR2 := (List.nodup_cons.mp hndR1).2
    have hndB1 := (List.nodup_cons.mp hndB).2
    have hndB2 := (List.nodup_cons.mp hndB1).2
    have hsubR1 : {x | x ∈ c₁ :: a₁ :: interleave xs₁'' xs₂''} ⊆ P₂.2 :=
      fun x hx ↦ hsubR (List.mem_cons_of_mem y hx)
    have hsubR2 : {x | x ∈ a₁ :: interleave xs₁'' xs₂''} ⊆ P₂.2 :=
      fun x hx ↦ hsubR1 (List.mem_cons_of_mem c₁ hx)
    have hsubB1 : {x | x ∈ d₁ :: interleave bs'' ds''} ⊆ P₂.1 \ {z} :=
      fun x hx ↦ hsubB (List.mem_cons_of_mem b₁ hx)
    have hsubB2 : {x | x ∈ interleave bs'' ds''} ⊆ P₂.1 \ {z} :=
      fun x hx ↦ hsubB1 (List.mem_cons_of_mem d₁ hx)
    refine midPair_cons_seq hP₂ hz hndR hndB hsubR hsubB hcur
      ⟨i₁, by rw [memNat_of_mem hy.1, memNat_of_mem hb₁.1]; omega⟩
      ⟨i₂, by rw [memNat_of_mem hy.2.1, memNat_of_notMem hb₁.2.1]; omega⟩
      fun hS' hd1_1 hd2_1 ↦ ?_
    have c1_1 := hd1_1 i₁; have c1_2 := hd2_1 i₂; have c1_4 := hd2_1 i₄
    rw [memNat_of_mem hy.1, memNat_of_mem hb₁.1] at c1_1
    rw [memNat_of_notMem hb₁.2.1, memNat_of_mem hy.2.1] at c1_2
    rw [memNat_of_mem hb₁.2.2, memNat_of_notMem hy.2.2] at c1_4
    refine midPair_cons_seq hP₂ hz hndR1 hndB1 hsubR1 hsubB1 hS'
      ⟨i₁, by rw [memNat_of_notMem hc₁.1, memNat_of_notMem hd₁.1]; omega⟩
      ⟨i₄, by rw [memNat_of_mem hc₁.2.2, memNat_of_notMem hd₁.2.2]; omega⟩
      fun hS'' hd1_2 hd2_2 ↦ ?_
    have c2_1 := hd1_2 i₁; have c2_2 := hd2_2 i₂; have c2_4 := hd2_2 i₄
    rw [memNat_of_notMem hc₁.1, memNat_of_notMem hd₁.1] at c2_1
    rw [memNat_of_mem hd₁.2.1, memNat_of_notMem hc₁.2.1] at c2_2
    rw [memNat_of_notMem hd₁.2.2, memNat_of_mem hc₁.2.2] at c2_4
    exact ih a₁ xs₁'' xs₂'' ds'' (by omega) (by omega) (by omega) hndR2 hndB2 hsubR2 hsubB2 ha₁
      (fun x hx ↦ hxs1 x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hxs2 x (List.mem_cons_of_mem _ hx))
      (fun b hb ↦ hbs b (List.mem_cons_of_mem _ hb))
      (fun d hd ↦ hds d (List.mem_cons_of_mem _ hd))
      hS'' (by omega) (by omega) (by omega)

private lemma exists_detour_z_fst_12
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₁ P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄)
    (hP' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P')
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc' : AreCompatible P' P₂)
    (hsubR : P'.1 ∩ P₂.2 ⊆ P₁.1 ∩ P₂.2) (hsubB : P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1)
    (hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1,
      ¬ IsFeasibleExchange
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P' e f)
    {z : α} (hzP : z ∈ P'.1 ∩ P₂.1) (hz1 : z ∈ H i₁) (hzn2 : z ∉ H i₂)
    (hz_nsd : z ∉ symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)) :
    ∃ seq,
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        P' seq P₂ ∧
      seq.length = (P'.1 ∩ P₂.2).ncard + 1 ∧
      elemUseCount seq z = 2 ∧
      (∀ x ∈ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1), elemUseCount seq x = 1) ∧
      ∀ x, x ≠ z → x ∉ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1) → elemUseCount seq x = 0 := by
  obtain ⟨profR, profB⟩ := stuck_quadrant_profiles obs hP' hsubR hsubB hstuck
  obtain ⟨hm_pos, hDR_eq, hDB_eq, hc_34, hc_14, hc_23, hDR_card⟩ :=
    obs.ncard_quadrants_eq hP' hP₂ hc' hsubR hsubB hstuck
  set m := (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂).ncard
  have hP'1fin : P'.1.Finite := hS.subset (elementarySplitMatroid_isBase_iff.mp hP'.isBase_fst).1
  have hP'2fin : P'.2.Finite := hS.subset (elementarySplitMatroid_isBase_iff.mp hP'.isBase_snd).1
  obtain ⟨as, has_nd, has_len, has_mem⟩ := exists_nodup_list_of_finite
    (((hP'1fin.subset inter_subset_left).subset inter_subset_left).subset inter_subset_left :
      (P'.1 ∩ P₂.2 ∩ H i₁ ∩ H i₂).Finite)
  obtain ⟨cs, hcs_nd, hcs_len, hcs_mem⟩ := exists_nodup_list_of_finite
    (((hP'1fin.subset inter_subset_left).subset inter_subset_left).subset inter_subset_left :
      (P'.1 ∩ P₂.2 ∩ H i₃ ∩ H i₄).Finite)
  obtain ⟨bs, hbs_nd, hbs_len, hbs_mem⟩ := exists_nodup_list_of_finite
    (((hP'2fin.subset inter_subset_left).subset inter_subset_left).subset inter_subset_left :
      (P'.2 ∩ P₂.1 ∩ H i₁ ∩ H i₄).Finite)
  obtain ⟨ds, hds_nd, hds_len, hds_mem⟩ := exists_nodup_list_of_finite
    (((hP'2fin.subset inter_subset_left).subset inter_subset_left).subset inter_subset_left :
      (P'.2 ∩ P₂.1 ∩ H i₂ ∩ H i₃).Finite)
  change as.length = m at has_len
  rw [hc_34] at hcs_len; rw [hc_14] at hbs_len; rw [hc_23] at hds_len
  have ha_prof : ∀ x ∈ as, x ∈ H i₁ ∧ x ∈ H i₂ ∧ x ∉ H i₃ ∧ x ∉ H i₄ := fun x hx ↦
    (profR x ((has_mem x).mp hx).1.1).resolve_right fun h ↦ h.1 ((has_mem x).mp hx).1.2
  have hc_prof : ∀ x ∈ cs, x ∉ H i₁ ∧ x ∉ H i₂ ∧ x ∈ H i₃ ∧ x ∈ H i₄ := fun x hx ↦
    (profR x ((hcs_mem x).mp hx).1.1).resolve_left fun h ↦ h.2.2.1 ((hcs_mem x).mp hx).1.2
  have hb_prof : ∀ x ∈ bs, x ∈ H i₁ ∧ x ∉ H i₂ ∧ x ∉ H i₃ ∧ x ∈ H i₄ := fun x hx ↦
    (profB x ((hbs_mem x).mp hx).1.1).resolve_right fun h ↦ h.1 ((hbs_mem x).mp hx).1.2
  have hd_prof : ∀ x ∈ ds, x ∉ H i₁ ∧ x ∈ H i₂ ∧ x ∈ H i₃ ∧ x ∉ H i₄ := fun x hx ↦
    (profB x ((hds_mem x).mp hx).1.1).resolve_left fun h ↦ h.2.1 ((hds_mem x).mp hx).1.2
  rcases as with _ | ⟨a₀, as'⟩; · simp at has_len; omega
  rcases cs with _ | ⟨c₀, cs'⟩; · simp at hcs_len; omega
  rcases bs with _ | ⟨b₀, bs'⟩; · simp at hbs_len; omega
  rcases ds with _ | ⟨d₀, ds'⟩; · simp at hds_len; omega
  simp only [List.length_cons] at has_len hcs_len hbs_len hds_len
  have hb₀_mem : b₀ ∈ P'.2 ∩ P₂.1 := ((hbs_mem b₀).mp List.mem_cons_self).1.1
  have hz_not_DR : z ∉ P'.1 ∩ P₂.2 := fun h ↦ hP₂.disjoint.notMem_of_mem_left hzP.2 h.2
  have hz_not_DB : z ∉ P'.2 ∩ P₂.1 := fun h ↦ hP'.disjoint.notMem_of_mem_left hzP.1 h.1
  let ys := interleave (b₀ :: bs') (d₀ :: ds')
  have hys_len : ys.length = 2 * m := by
    rw [length_interleave (by simp [hbs_len, hds_len]), List.length_cons]; omega
  have hys_set : {x | x ∈ ys} = P'.2 ∩ P₂.1 := by
    ext x; change x ∈ ys ↔ x ∈ P'.2 ∩ P₂.1
    rw [mem_interleave_iff (by simp [hbs_len, hds_len]), hbs_mem, hds_mem]
    conv_rhs => rw [hDB_eq]
    rfl
  have hys_nd : ys.Nodup := nodup_interleave (by simp [hbs_len, hds_len]) hbs_nd hds_nd
    fun x hx hy ↦ (hb_prof x hx).2.1 (hd_prof x hy).2.1
  have hys_nd1 : (d₀ :: interleave bs' ds').Nodup := (List.nodup_cons.mp hys_nd).2
  have hys_nd2 : (interleave bs' ds').Nodup := (List.nodup_cons.mp hys_nd1).2
  have hDB_sdiff_b₀ : (P'.2 ∩ P₂.1) \ {b₀} = {x | x ∈ d₀ :: interleave bs' ds'} := by
    rw [← hys_set]; exact setOf_mem_cons_sdiff hys_nd
  have hsubB1 : {x | x ∈ d₀ :: interleave bs' ds'} ⊆ P₂.1 \ {z} := by
    rw [← hDB_sdiff_b₀]; exact fun x hx ↦ ⟨hx.1.2, fun hEq ↦ hz_not_DB (hEq ▸ hx.1)⟩
  have hsubB2 : {x | x ∈ interleave bs' ds'} ⊆ P₂.1 \ {z} :=
    fun x hx ↦ hsubB1 (List.mem_cons_of_mem d₀ hx)
  have hex_xs : ∃ xs : List α, xs.Nodup ∧ xs.length = 2 * m ∧ {x | x ∈ xs} = P'.1 ∩ P₂.2 ∧
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        P' (List.zip (z :: xs) (ys ++ [z])) P₂ := by
    have hS0_eq := symmExchange_start_eq_midPair hP' hP₂ hc' hzP hb₀_mem
    rw [hDB_sdiff_b₀] at hS0_eq
    have hb₀_not1 : b₀ ∉ P'.1 := hP'.disjoint.notMem_of_mem_right hb₀_mem.1
    have hz_not2 : z ∉ P'.2 := hP'.disjoint.notMem_of_mem_left hzP.1
    have hb₀_p := hb_prof b₀ List.mem_cons_self
    have hd₀_p := hd_prof d₀ List.mem_cons_self
    have ha₀_p := ha_prof a₀ List.mem_cons_self
    have hc₀_p := hc_prof c₀ List.mem_cons_self
    have s0_1 := ncard_insert_sdiff_inter_add (H := H i₁) hP'1fin hzP.1 hb₀_not1
    have s0_2 := ncard_insert_sdiff_inter_add (H := H i₂) hP'2fin hb₀_mem.1 hz_not2
    rw [memNat_of_mem hz1, memNat_of_mem hb₀_p.1, obs.tightP'_1] at s0_1
    rw [memNat_of_notMem hb₀_p.2.1, memNat_of_notMem hzn2, obs.tightP'_2] at s0_2
    have hf0 := isFeasibleExchange_elementarySplit_of_tight hP' hzP.1 hb₀_mem.1
      ⟨i₁, by rw [isHyperedgeTight_iff]; omega⟩ ⟨i₂, by rw [isHyperedgeTight_iff]; omega⟩
    by_cases hz3 : z ∈ H i₃
    · let xs := interleave (a₀ :: as') (c₀ :: cs')
      have hxs_nd : xs.Nodup := nodup_interleave (by simp [has_len, hcs_len]) has_nd hcs_nd
        fun x hx hy ↦ (hc_prof x hy).1 (ha_prof x hx).1
      have hxs_len : xs.length = 2 * m := by
        rw [length_interleave (by simp [has_len, hcs_len]), List.length_cons]; omega
      have hxs_set : {x | x ∈ xs} = P'.1 ∩ P₂.2 := by
        ext x; change x ∈ xs ↔ x ∈ P'.1 ∩ P₂.2
        rw [mem_interleave_iff (by simp [has_len, hcs_len]), has_mem, hcs_mem]
        conv_rhs => rw [hDR_eq]
        rfl
      refine ⟨xs, hxs_nd, hxs_len, hxs_set, ?_⟩
      have s0_3 := ncard_insert_sdiff_inter_add (H := H i₃) hP'1fin hzP.1 hb₀_not1
      rw [memNat_of_mem hz3, memNat_of_notMem hb₀_p.2.2.1, obs.tightP'_3] at s0_3
      rw [← hxs_set] at hS0_eq
      have hsubR0 : {x | x ∈ xs} ⊆ P₂.2 := hxs_set.symm ▸ inter_subset_right
      dsimp only [xs, ys, interleave] at hS0_eq hxs_nd hsubR0 ⊢
      have hS₀_bp := hS0_eq ▸ hf0.isBasisPair_symmExchange hP'
      rw [← symmExchange_fst, congr_arg Prod.fst hS0_eq] at s0_1 s0_3
      rw [← symmExchange_snd, congr_arg Prod.snd hS0_eq] at s0_2
      refine .cons hP' hf0 (hS0_eq.symm ▸
        midPair_cons_seq hP₂ hzP.2 hxs_nd hys_nd1 hsubR0 hsubB1 hS₀_bp
          ⟨i₃, by rw [memNat_of_notMem ha₀_p.2.2.1, memNat_of_mem hd₀_p.2.2.1]; omega⟩
          ⟨i₂, by rw [memNat_of_mem ha₀_p.2.1, memNat_of_mem hd₀_p.2.1]; omega⟩
          fun hS₁ hd1 hd2 ↦ ?_)
      have c1_1 := hd1 i₁; have c1_3 := hd1 i₃; have c1_2 := hd2 i₂
      rw [memNat_of_mem ha₀_p.1, memNat_of_notMem hd₀_p.1] at c1_1
      rw [memNat_of_notMem ha₀_p.2.2.1, memNat_of_mem hd₀_p.2.2.1] at c1_3
      rw [memNat_of_mem hd₀_p.2.1, memNat_of_mem ha₀_p.2.1] at c1_2
      exact detour_tail_caseA hP₂ hzP.2 bs' c₀ as' cs' ds' (by omega) (by omega) (by omega)
        (List.nodup_cons.mp hxs_nd).2 hys_nd2
        (fun x hx ↦ hsubR0 (List.mem_cons_of_mem a₀ hx)) hsubB2
        ⟨hc₀_p.1, hc₀_p.2.1, hc₀_p.2.2.1⟩
        (fun x hx ↦ ⟨(ha_prof x (List.mem_cons_of_mem _ hx)).1,
          (ha_prof x (List.mem_cons_of_mem _ hx)).2.1,
          (ha_prof x (List.mem_cons_of_mem _ hx)).2.2.1⟩)
        (fun x hx ↦ ⟨(hc_prof x (List.mem_cons_of_mem _ hx)).1,
          (hc_prof x (List.mem_cons_of_mem _ hx)).2.1,
          (hc_prof x (List.mem_cons_of_mem _ hx)).2.2.1⟩)
        (fun b hb ↦ ⟨(hb_prof b (List.mem_cons_of_mem _ hb)).1,
          (hb_prof b (List.mem_cons_of_mem _ hb)).2.1,
          (hb_prof b (List.mem_cons_of_mem _ hb)).2.2.1⟩)
        (fun d hd ↦ ⟨(hd_prof d (List.mem_cons_of_mem _ hd)).1,
          (hd_prof d (List.mem_cons_of_mem _ hd)).2.1,
          (hd_prof d (List.mem_cons_of_mem _ hd)).2.2.1⟩)
        hS₁ (by omega) (by omega) (by omega)
    · have hzn4 : z ∉ H i₄ := fun hz4 ↦ hz_nsd ⟨Or.inl ⟨hz1, hz3⟩, Or.inr ⟨hz4, hzn2⟩⟩
      let xs := interleave (c₀ :: cs') (a₀ :: as')
      have hxs_nd : xs.Nodup := nodup_interleave (by simp [has_len, hcs_len]) hcs_nd has_nd
        fun x hx hy ↦ (hc_prof x hx).1 (ha_prof x hy).1
      have hxs_len : xs.length = 2 * m := by
        rw [length_interleave (by simp [has_len, hcs_len]), List.length_cons]; omega
      have hxs_set : {x | x ∈ xs} = P'.1 ∩ P₂.2 := by
        ext x; change x ∈ xs ↔ x ∈ P'.1 ∩ P₂.2
        rw [mem_interleave_iff (by simp [has_len, hcs_len]), hcs_mem, has_mem]
        conv_rhs => rw [hDR_eq, union_comm]
        rfl
      refine ⟨xs, hxs_nd, hxs_len, hxs_set, ?_⟩
      have s0_4 := ncard_insert_sdiff_inter_add (H := H i₄) hP'2fin hb₀_mem.1 hz_not2
      rw [memNat_of_mem hb₀_p.2.2.2, memNat_of_notMem hzn4, obs.tightP'_4] at s0_4
      rw [← hxs_set] at hS0_eq
      have hsubR0 : {x | x ∈ xs} ⊆ P₂.2 := hxs_set.symm ▸ inter_subset_right
      dsimp only [xs, ys, interleave] at hS0_eq hxs_nd hsubR0 ⊢
      have hS₀_bp := hS0_eq ▸ hf0.isBasisPair_symmExchange hP'
      rw [← symmExchange_fst, congr_arg Prod.fst hS0_eq] at s0_1
      rw [← symmExchange_snd, congr_arg Prod.snd hS0_eq] at s0_2 s0_4
      refine .cons hP' hf0 (hS0_eq.symm ▸
        midPair_cons_seq hP₂ hzP.2 hxs_nd hys_nd1 hsubR0 hsubB1 hS₀_bp
          ⟨i₁, by rw [memNat_of_notMem hc₀_p.1, memNat_of_notMem hd₀_p.1]; omega⟩
          ⟨i₄, by rw [memNat_of_mem hc₀_p.2.2.2, memNat_of_notMem hd₀_p.2.2.2]; omega⟩
          fun hS₁ hd1 hd2 ↦ ?_)
      have c1_1 := hd1 i₁; have c1_2 := hd2 i₂; have c1_4 := hd2 i₄
      rw [memNat_of_notMem hc₀_p.1, memNat_of_notMem hd₀_p.1] at c1_1
      rw [memNat_of_mem hd₀_p.2.1, memNat_of_notMem hc₀_p.2.1] at c1_2
      rw [memNat_of_notMem hd₀_p.2.2.2, memNat_of_mem hc₀_p.2.2.2] at c1_4
      exact detour_tail_caseB hP₂ hzP.2 bs' a₀ cs' as' ds' (by omega) (by omega) (by omega)
        (List.nodup_cons.mp hxs_nd).2 hys_nd2
        (fun x hx ↦ hsubR0 (List.mem_cons_of_mem c₀ hx)) hsubB2
        ⟨ha₀_p.1, ha₀_p.2.1, ha₀_p.2.2.2⟩
        (fun x hx ↦ ⟨(hc_prof x (List.mem_cons_of_mem _ hx)).1,
          (hc_prof x (List.mem_cons_of_mem _ hx)).2.1,
          (hc_prof x (List.mem_cons_of_mem _ hx)).2.2.2⟩)
        (fun x hx ↦ ⟨(ha_prof x (List.mem_cons_of_mem _ hx)).1,
          (ha_prof x (List.mem_cons_of_mem _ hx)).2.1,
          (ha_prof x (List.mem_cons_of_mem _ hx)).2.2.2⟩)
        (fun b hb ↦ ⟨(hb_prof b (List.mem_cons_of_mem _ hb)).1,
          (hb_prof b (List.mem_cons_of_mem _ hb)).2.1,
          (hb_prof b (List.mem_cons_of_mem _ hb)).2.2.2⟩)
        (fun d hd ↦ ⟨(hd_prof d (List.mem_cons_of_mem _ hd)).1,
          (hd_prof d (List.mem_cons_of_mem _ hd)).2.1,
          (hd_prof d (List.mem_cons_of_mem _ hd)).2.2.2⟩)
        hS₁ (by omega) (by omega) (by omega)
  obtain ⟨xs, hxs_nd, hxs_len, hxs_set, hseq⟩ := hex_xs
  have hlen_ls : (z :: xs).length = (ys ++ [z]).length := by
    rw [List.length_cons, List.length_append, List.length_singleton, hxs_len, hys_len]
  have hnd1 : (z :: xs).Nodup :=
    List.nodup_cons.mpr ⟨fun hm ↦ hz_not_DR (hxs_set ▸ hm), hxs_nd⟩
  have hnd2 : (ys ++ [z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hys_nd, List.nodup_singleton z, fun a ha b hb hEq ↦ ?_⟩
    rw [List.mem_singleton.mp hb] at hEq
    exact hz_not_DB (hEq ▸ hys_set ▸ ha)
  have hset1 : {x | x ∈ z :: xs} = insert z (P'.1 ∩ P₂.2) := by rw [← hxs_set]; ext x; simp
  have hset2 : {x | x ∈ ys ++ [z]} = insert z (P'.2 ∩ P₂.1) := by
    rw [← hys_set]; ext x; simp [or_comm]
  have hcnt := fun w ↦ elemUseCount_zip_nodup hseq hlen_ls hnd1 hnd2 w
  simp only [hset1, hset2] at hcnt
  have hdj_cross : Disjoint (P'.1 ∩ P₂.2) (P'.2 ∩ P₂.1) :=
    hP'.disjoint.mono inter_subset_left inter_subset_left
  refine ⟨List.zip (z :: xs) (ys ++ [z]), hseq, ?_, ?_, fun x hx ↦ ?_, fun x hxz hxnot ↦ ?_⟩
  · rw [List.length_zip, hlen_ls, List.length_append, List.length_singleton, hys_len,
      hDR_card, min_self]
  · rw [hcnt z, memNat_of_mem (H := insert z (P'.1 ∩ P₂.2)) (Or.inl rfl),
      memNat_of_mem (H := insert z (P'.2 ∩ P₂.1)) (Or.inl rfl)]
  · rw [hcnt x]
    rcases hx with hxR | hxB
    · have hne : x ≠ z := fun h ↦ hz_not_DR (h ▸ hxR)
      rw [memNat_of_mem (H := insert z (P'.1 ∩ P₂.2)) (Or.inr hxR),
        memNat_of_notMem (H := insert z (P'.2 ∩ P₂.1))
          (fun h ↦ h.elim hne (hdj_cross.notMem_of_mem_left hxR))]
    · have hne : x ≠ z := fun h ↦ hz_not_DB (h ▸ hxB)
      rw [memNat_of_notMem (H := insert z (P'.1 ∩ P₂.2))
          (fun h ↦ h.elim hne (hdj_cross.notMem_of_mem_right hxB)),
        memNat_of_mem (H := insert z (P'.2 ∩ P₂.1)) (Or.inr hxB)]
  · rw [hcnt x,
      memNat_of_notMem (H := insert z (P'.1 ∩ P₂.2))
        (fun h ↦ h.elim hxz fun hR ↦ hxnot (Or.inl hR)),
      memNat_of_notMem (H := insert z (P'.2 ∩ P₂.1))
        (fun h ↦ h.elim hxz fun hB ↦ hxnot (Or.inr hB))]

private lemma exists_detour_z_fst
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₁ P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄)
    (hP' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P')
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc' : AreCompatible P' P₂)
    (hsubR : P'.1 ∩ P₂.2 ⊆ P₁.1 ∩ P₂.2) (hsubB : P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1)
    (hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1,
      ¬ IsFeasibleExchange
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P' e f)
    {z : α} (hzP : z ∈ P'.1 ∩ P₂.1)
    (hz_nsd : z ∉ symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)) :
    ∃ seq,
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        P' seq P₂ ∧
      seq.length = (P'.1 ∩ P₂.2).ncard + 1 ∧
      elemUseCount seq z = 2 ∧
      (∀ x ∈ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1), elemUseCount seq x = 1) ∧
      ∀ x, x ≠ z → x ∉ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1) → elemUseCount seq x = 0 := by
  have hB'1 := elementarySplitMatroid_isBase_iff.mp hP'.isBase_fst
  have hB₂2 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_snd
  have hd13 := isHyperedgeTight_double (hS.subset hB'1.1)
    ((hS.subset (hHS i₁)).subset inter_subset_left) hB'1.2.1.le (hinter i₁ i₃ obs.ne13)
    obs.tightP'_1 obs.tightP'_3
  have hd24 := isHyperedgeTight_double (hS.subset hB₂2.1)
    ((hS.subset (hHS i₂)).subset inter_subset_left) hB₂2.2.1.le (hinter i₂ i₄ obs.ne24)
    obs.tightP₂_2 obs.tightP₂_4
  have hz_u13 : z ∈ H i₁ ∪ H i₃ := hd13.2.2 hzP.1
  have hz_ni24 : z ∉ H i₂ ∩ H i₄ := fun h ↦ hP₂.disjoint.notMem_of_mem_left hzP.2 (hd24.2.1 h)
  have hcase : (z ∈ H i₁ ∧ z ∉ H i₂) ∨ (z ∈ H i₃ ∧ z ∉ H i₄) := by
    by_cases h1 : z ∈ H i₁
    · by_cases h2 : z ∈ H i₂
      · have hn4 : z ∉ H i₄ := fun h4 ↦ hz_ni24 ⟨h2, h4⟩
        by_cases h3 : z ∈ H i₃
        · exact Or.inr ⟨h3, hn4⟩
        · exact absurd ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, hn4⟩⟩ hz_nsd
      · exact Or.inl ⟨h1, h2⟩
    · have h3 : z ∈ H i₃ := hz_u13.resolve_left h1
      by_cases h4 : z ∈ H i₄
      · have hn2 : z ∉ H i₂ := fun h2 ↦ hz_ni24 ⟨h2, h4⟩
        exact absurd ⟨Or.inr ⟨h3, h1⟩, Or.inr ⟨h4, hn2⟩⟩ hz_nsd
      · exact Or.inr ⟨h3, h4⟩
  rcases hcase with ⟨hz1, hzn2⟩ | ⟨hz3, hzn4⟩
  · exact exists_detour_z_fst_12 obs hP' hP₂ hc' hsubR hsubB hstuck hzP hz1 hzn2 hz_nsd
  · have hz_nsd' : z ∉ symmDiff (H i₃) (H i₁) ∩ symmDiff (H i₄) (H i₂) := by
      rwa [symmDiff_comm (H i₃) (H i₁), symmDiff_comm (H i₄) (H i₂)]
    exact exists_detour_z_fst_12 obs.rot180 hP' hP₂ hc' hsubR hsubB hstuck hzP hz3 hzn4 hz_nsd'

/-- Alternating `(2m + 1)`-step detour from a stuck basis pair `P'` to `P₂`: for every element
`z ∈ ((P'.1 ∩ P₂.1) ∪ (P'.2 ∩ P₂.2)) \ (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))`,
there exists a valid symmetric exchange sequence transforming `P'` into `P₂` of length
`(P'.1 ∩ P₂.2).ncard + 1` that uses `z` twice, uses every element of
`(P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1)` once, and uses no other elements. -/
theorem Obstruction4.exists_detour_isExchangeSeq
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₁ P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄)
    (hP' : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P')
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc' : AreCompatible P' P₂)
    (hsubR : P'.1 ∩ P₂.2 ⊆ P₁.1 ∩ P₂.2) (hsubB : P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1)
    (hstuck : ∀ e ∈ P'.1 ∩ P₂.2, ∀ f ∈ P'.2 ∩ P₂.1,
      ¬ IsFeasibleExchange
        (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P' e f)
    {z : α} (hz : z ∈ ((P'.1 ∩ P₂.1) ∪ (P'.2 ∩ P₂.2)) \
      (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))) :
    ∃ seq,
      IsExchangeSeq (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl)
        P' seq P₂ ∧
      seq.length = (P'.1 ∩ P₂.2).ncard + 1 ∧
      elemUseCount seq z = 2 ∧
      (∀ x ∈ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1), elemUseCount seq x = 1) ∧
      ∀ x, x ≠ z → x ∉ (P'.1 ∩ P₂.2) ∪ (P'.2 ∩ P₂.1) → elemUseCount seq x = 0 := by
  rcases hz.1 with hz1 | hz2
  · exact exists_detour_z_fst obs hP' hP₂ hc' hsubR hsubB hstuck hz1 hz.2
  · have hz_nsd_sw : z ∉ symmDiff (H i₄) (H i₂) ∩ symmDiff (H i₁) (H i₃) := by
      rw [symmDiff_comm (H i₄) (H i₂), inter_comm]; exact hz.2
    have hstuck_sw : ∀ e ∈ P'.swap.1 ∩ P₂.swap.2, ∀ f ∈ P'.swap.2 ∩ P₂.swap.1,
        ¬ IsFeasibleExchange
          (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P'.swap e f :=
      fun e he f hf hex ↦ hstuck f hf e he hex.swap_colors
    obtain ⟨s, hs, hlen, hcz, hc1, hc0⟩ := exists_detour_z_fst obs.swap hP'.swap hP₂.swap
      hc'.swap hsubB hsubR hstuck_sw hz2 hz_nsd_sw
    refine ⟨s.map Prod.swap, hs.swap_colors, ?_, ?_, fun x hx ↦ ?_, fun x hxz hxnot ↦ ?_⟩
    · rw [List.length_map, hlen, Prod.fst_swap, Prod.snd_swap,
        ← hc'.ncard_fst_inter_snd_eq hP' hP₂]
    · rw [elemUseCount_map_swap, hcz]
    · rw [elemUseCount_map_swap]; exact hc1 x (hx.elim Or.inr Or.inl)
    · rw [elemUseCount_map_swap]
      exact hc0 x hxz fun h ↦ hxnot (h.elim Or.inr Or.inl)

end AlternatingDetour

/-! ### 3. Common-color cardinality inequality outside the symmetric differences -/

section IntersectionBound

variable {α : Type*}

/-- Cardinality lower bound on common-color elements outside the double symmetric difference:
under `Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄` with `P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1`, at least
two elements of `(P₁.1 ∩ P₂.1) ∪ (P₁.2 ∩ P₂.2)` lie outside
`symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)` (and hence `1 ≤ (P₁.1 ∩ P₂.1).ncard`). -/
theorem Obstruction4.two_le_ncard_inter_sdiff
    {S : Set α} {hS : S.Finite} {r q : ℕ} {H : Fin q → Set α} {rkBound : Fin q → ℕ}
    {hrS : r ≤ S.ncard} {hHS : ∀ i, H i ⊆ S}
    {hinter : ∀ i j, i ≠ j → (H i ∩ H j).ncard + r ≤ rkBound i + rkBound j}
    {hcompl : ∀ i, r ≤ (S \ H i).ncard + rkBound i}
    {P₁ P' P₂ : Set α × Set α} {i₁ i₂ i₃ i₄ : Fin q}
    (obs : Obstruction4 H rkBound P₁ P' P₂ i₁ i₂ i₃ i₄)
    (hP₁ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₁)
    (hP₂ : IsBasisPair (elementarySplitMatroid S hS r H rkBound hrS hHS hinter hcompl) P₂)
    (hc : AreCompatible P₁ P₂) (hsubB : P'.2 ∩ P₂.1 ⊆ P₁.2 ∩ P₂.1) :
    2 ≤ (((P₁.1 ∩ P₂.1) ∪ (P₁.2 ∩ P₂.2)) \
      (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))).ncard ∧
      1 ≤ (P₁.1 ∩ P₂.1).ncard := by
  have hB₁1 := elementarySplitMatroid_isBase_iff.mp hP₁.isBase_fst
  have hB₁2 := elementarySplitMatroid_isBase_iff.mp hP₁.isBase_snd
  have hB₂1 := elementarySplitMatroid_isBase_iff.mp hP₂.isBase_fst
  have hP₁1fin : P₁.1.Finite := hS.subset hB₁1.1
  have hP₁2fin : P₁.2.Finite := hS.subset hB₁2.1
  have hP₂1fin : P₂.1.Finite := hS.subset hB₂1.1
  have slack_side : ∀ (a b : Fin q), a ≠ b →
      IsHyperedgeTight P₁.2 (H b) (rkBound b) → IsHyperedgeTight P₂.1 (H a) (rkBound a) →
      (∃ x ∈ P'.2 ∩ P₂.1, x ∉ H a ∧ x ∉ H b) →
      ((P₁.2 ∩ P₂.2) ∩ H a).ncard + 1 ≤ ((P₁.1 ∩ P₂.1) ∩ H a).ncard := by
    intro a b hab htb hta ⟨x, hx', hna, hnb⟩
    have hx1 : x ∈ P₁.2 ∩ P₂.1 := hsubB hx'
    have hnot_tight : (P₁.2 ∩ H a).ncard ≠ rkBound a := fun hEq ↦ by
      have hd := isHyperedgeTight_double hP₁2fin
        ((hS.subset (hHS a)).subset inter_subset_left) hB₁2.2.1.le (hinter a b hab) hEq htb
      exact (hd.2.2 hx1.1).elim hna hnb
    have hlt : (P₁.2 ∩ H a).ncard + 1 ≤ rkBound a :=
      Nat.succ_le_of_lt (lt_of_le_of_ne (hB₁2.2.2 a) hnot_tight)
    have spB := ncard_inter_add_ncard_sdiff_eq_ncard (P₁.2 ∩ H a) P₂.2
      (hP₁2fin.subset inter_subset_left)
    have spR := ncard_inter_add_ncard_sdiff_eq_ncard (P₂.1 ∩ H a) P₁.1
      (hP₂1fin.subset inter_subset_left)
    have e1 : (P₁.2 ∩ H a) ∩ P₂.2 = (P₁.2 ∩ P₂.2) ∩ H a := by
      ext z; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have e2 : (P₁.2 ∩ H a) \ P₂.2 = (P₁.2 ∩ P₂.1) ∩ H a := by
      rw [← hc.snd_sdiff_snd hP₁ hP₂]
      ext z; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have e3 : (P₂.1 ∩ H a) ∩ P₁.1 = (P₁.1 ∩ P₂.1) ∩ H a := by
      ext z; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h3, h1⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    have e4 : (P₂.1 ∩ H a) \ P₁.1 = (P₁.2 ∩ P₂.1) ∩ H a := by
      rw [inter_comm P₁.2 P₂.1, ← hc.fst_sdiff_fst' hP₁ hP₂]
      ext z; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [e1, e2] at spB; rw [e3, e4, hta] at spR; omega
  have hslack1 : ((P₁.2 ∩ P₂.2) ∩ H i₁).ncard + 1 ≤ ((P₁.1 ∩ P₂.1) ∩ H i₁).ncard := by
    obtain ⟨x, hx⟩ := obs.quad23
    have hsd := obs.sub_symmDiff (Or.inr (hsubB hx.1.1))
    exact slack_side i₁ i₄ obs.ne14 obs.tightP_4 obs.tightP₂_1
      ⟨x, hx.1.1, (hsd.1.resolve_left fun h ↦ h.2 hx.2).2,
        (hsd.2.resolve_right fun h ↦ h.2 hx.1.2).2⟩
  have hslack3 : ((P₁.2 ∩ P₂.2) ∩ H i₃).ncard + 1 ≤ ((P₁.1 ∩ P₂.1) ∩ H i₃).ncard := by
    obtain ⟨y, hy⟩ := obs.quad14
    have hsd := obs.sub_symmDiff (Or.inr (hsubB hy.1.1))
    exact slack_side i₃ i₂ obs.ne23.symm obs.tightP_2 obs.tightP₂_3
      ⟨y, hy.1.1, (hsd.1.resolve_right fun h ↦ h.2 hy.1.2).2,
        (hsd.2.resolve_left fun h ↦ h.2 hy.2).2⟩
  let IR := P₁.1 ∩ P₂.1
  let IB := P₁.2 ∩ P₂.2
  change (IB ∩ H i₁).ncard + 1 ≤ (IR ∩ H i₁).ncard at hslack1
  change (IB ∩ H i₃).ncard + 1 ≤ (IR ∩ H i₃).ncard at hslack3
  have hIRfin : IR.Finite := hP₁1fin.subset inter_subset_left
  have hIBfin : IB.Finite := hP₁2fin.subset inter_subset_left
  have hdR1 := isHyperedgeTight_double hP₁1fin
    ((hS.subset (hHS i₁)).subset inter_subset_left) hB₁1.2.1.le (hinter i₁ i₃ obs.ne13)
    obs.tightP_1 obs.tightP_3
  have hIR_union : (IR ∩ H i₁) ∪ (IR ∩ H i₃) = IR := by
    rw [← inter_union_distrib_left]
    exact inter_eq_self_of_subset_left (inter_subset_left.trans hdR1.2.2)
  have hIR_inter : (IR ∩ H i₁) ∩ (IR ∩ H i₃) = IR ∩ (H i₁ ∩ H i₃) :=
    (inter_inter_distrib_left IR (H i₁) (H i₃)).symm
  have modIR := ncard_union_add_ncard_inter (IR ∩ H i₁) (IR ∩ H i₃)
    (hIRfin.subset inter_subset_left) (hIRfin.subset inter_subset_left)
  rw [hIR_union, hIR_inter] at modIR
  have spIB := ncard_inter_add_ncard_sdiff_eq_ncard IB (H i₁ ∪ H i₃) hIBfin
  have hIB_u : (IB ∩ (H i₁ ∪ H i₃)).ncard ≤ (IB ∩ H i₁).ncard + (IB ∩ H i₃).ncard := by
    rw [inter_union_distrib_left]; exact ncard_union_le (IB ∩ H i₁) (IB ∩ H i₃)
  have hIR_eq_IB : IR.ncard = IB.ncard := hc.ncard_fst_inter_fst_eq hP₁ hP₂
  have htwo_sum : 2 ≤ (IR ∩ (H i₁ ∩ H i₃)).ncard + (IB \ (H i₁ ∪ H i₃)).ncard := by omega
  have hdj_witness : Disjoint (IR ∩ (H i₁ ∩ H i₃)) (IB \ (H i₁ ∪ H i₃)) :=
    disjoint_left.mpr fun x hxR hxB ↦ hP₁.disjoint.notMem_of_mem_left hxR.1.1 hxB.1.1
  have hsub_target : (IR ∩ (H i₁ ∩ H i₃)) ∪ (IB \ (H i₁ ∪ H i₃)) ⊆
      (IR ∪ IB) \ (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄)) := by
    rintro x (⟨hxIR, hx1, hx3⟩ | ⟨hxIB, hxnot13⟩)
    · exact ⟨Or.inl hxIR, fun hsd ↦ hsd.1.elim (fun h ↦ h.2 hx3) (fun h ↦ h.2 hx1)⟩
    · exact ⟨Or.inr hxIB, fun hsd ↦ hsd.1.elim (fun h ↦ hxnot13 (Or.inl h.1))
        (fun h ↦ hxnot13 (Or.inr h.1))⟩
  have hfin_target : ((IR ∪ IB) \ (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))).Finite :=
    (hIRfin.union hIBfin).subset sdiff_subset
  have hle_target := (ncard_union_eq hdj_witness
    (hIRfin.subset inter_subset_left) (hIBfin.subset sdiff_subset)).symm.trans_le
    (ncard_le_ncard hsub_target hfin_target)
  have h2le : 2 ≤ ((IR ∪ IB) \ (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))).ncard := by
    omega
  have hle_IRIB : ((IR ∪ IB) \ (symmDiff (H i₁) (H i₃) ∩ symmDiff (H i₂) (H i₄))).ncard ≤
      IR.ncard + IB.ncard :=
    (ncard_le_ncard sdiff_subset (hIRfin.union hIBfin)).trans (ncard_union_le IR IB)
  exact ⟨h2le, by change 1 ≤ IR.ncard; omega⟩

end IntersectionBound

end Papers.arxiv_2211_12750
