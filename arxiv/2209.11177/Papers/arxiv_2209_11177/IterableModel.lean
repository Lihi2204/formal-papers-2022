module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, "Uniform Reliability for
   Unbounded Homomorphism-Closed Graph Queries", arXiv:2209.11177,
   https://arxiv.org/abs/2209.11177. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11177.PureBipartite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Multi-Step Iteration of Iterable Critical Models (Section 6, Part III)

Formalizes `n`-step iteration and its subinstance-minimality in Section 6 and Appendix `apx:iter`
(`iter.tex:220–694`) of Antoine Amarilli, *"Uniform Reliability for Unbounded Homomorphism-Closed
Graph Queries"* (`arXiv:2209.11177`), proved solely under standard Lean axioms:

## Main definitions

* `CriticalModel.uIter`, `CriticalModel.vIter`, `CriticalModel.nStepSpec`,
  `CriticalModel.nStepIteration`: `n`-step iteration of a critical model (**Definition 6.5**,
  `iter.tex:220–255`).

## Main results

* `CriticalModel.nStepIteration_isSubinstanceMinimal`: for every `n > 0`, if all critical models of
  `Q` are iterable, the `n`-step iteration of any critical model satisfies `Q` and is
  subinstance-minimal (**Proposition 6.6**, `iter.tex:257–694`).
-/

public section

namespace Papers.arxiv_2209_11177

section IterableModel

variable {σ : Type} [DecidableEq σ]

/-! ### Definition 6.5 & Proposition 6.6: `n`-step iteration (`iter.tex:220–694`) -/

/-- Left element `u_i` (`0 ≤ i < n`) of the `n`-step iteration, identifying `u_0 = M.u`
(`iter.tex:240–241`). -/
@[expose]
def CriticalModel.uIter {Q : Query σ} (M : CriticalModel Q) (i : ℕ) : ℕ :=
  if i = 0 then M.u else M.uPrime + 2 * i

/-- Right element `v_j` (`0 ≤ j < n`) of the `n`-step iteration, identifying `v_{n-1} = M.v`
(`iter.tex:240–241`). -/
@[expose]
def CriticalModel.vIter {Q : Query σ} (M : CriticalModel Q) (n j : ℕ) : ℕ :=
  if j + 1 = n then M.v else M.uPrime + 2 * j + 1

@[simp]
theorem CriticalModel.uIter_zero {Q : Query σ} (M : CriticalModel Q) :
    M.uIter 0 = M.u := rfl

theorem CriticalModel.uIter_of_ne_zero {Q : Query σ} (M : CriticalModel Q) {i : ℕ} (hi : i ≠ 0) :
    M.uIter i = M.uPrime + 2 * i := ite_eq_right hi

theorem CriticalModel.uPrime_lt_uIter_of_ne_zero {Q : Query σ} (M : CriticalModel Q) {i : ℕ}
    (hi : i ≠ 0) : M.uPrime < M.uIter i := by
  rw [M.uIter_of_ne_zero hi]; omega

@[simp]
theorem CriticalModel.vIter_of_add_one_eq {Q : Query σ} (M : CriticalModel Q) {n j : ℕ}
    (h : j + 1 = n) : M.vIter n j = M.v := ite_eq_left h

theorem CriticalModel.vIter_of_add_one_ne {Q : Query σ} (M : CriticalModel Q) {n j : ℕ}
    (h : j + 1 ≠ n) : M.vIter n j = M.uPrime + 2 * j + 1 := ite_eq_right h

theorem CriticalModel.uPrime_lt_vIter_of_add_one_ne {Q : Query σ} (M : CriticalModel Q) {n j : ℕ}
    (h : j + 1 ≠ n) : M.uPrime < M.vIter n j := by
  rw [M.vIter_of_add_one_ne h]; omega

theorem CriticalModel.uIter_inj {Q : Query σ} (M : CriticalModel Q) {i₁ i₂ : ℕ}
    (h : M.uIter i₁ = M.uIter i₂) : i₁ = i₂ := by
  have hu := M.uv_lt_uPrime.1
  dsimp [uIter] at h; split_ifs at h <;> omega

theorem CriticalModel.vIter_inj {Q : Query σ} (M : CriticalModel Q) {n j₁ j₂ : ℕ}
    (h : M.vIter n j₁ = M.vIter n j₂) : j₁ = j₂ := by
  have hv := M.uv_lt_uPrime.2.1
  dsimp [vIter] at h; split_ifs at h <;> omega

theorem CriticalModel.uIter_ne_vIter {Q : Query σ} (M : CriticalModel Q) (n i j : ℕ) :
    M.uIter i ≠ M.vIter n j := by
  obtain ⟨hu, hv, _⟩ := M.uv_lt_uPrime; have := M.uv_ne
  dsimp [uIter, vIter]; split_ifs <;> omega

/-- `PureBipSpec` for the `n`-step iteration of `M` (`n ≥ 1`, `iter.tex:238–253`). -/
@[expose, simps]
def CriticalModel.nStepSpec {Q : Query σ} (M : CriticalModel Q) (n : ℕ) : PureBipSpec M where
  U := (Finset.range n).image M.uIter
  V := (Finset.range n).image (M.vIter n)
  E := (Finset.range n).image (fun i ↦ (M.uIter i, M.vIter n i)) ∪
    (Finset.range (n - 1)).image (fun i ↦ (M.uIter (i + 1), M.vIter n i))
  L a := if a = M.u then leftCopyElems M.I M.u M.v else M.satT
  R b := if b = M.v then rightCopyElems M.I M.u M.v else M.satW
  disj_UV := by
    refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hy
    exact M.uIter_ne_vIter n i j heq.symm
  U_fresh a ha hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have hlt := M.dom_lt_uPrime h1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases h0 : i = 0
    · subst h0; exact h2 (by simp)
    · have := M.uPrime_lt_uIter_of_ne_zero h0; omega
  V_fresh b hb hd := by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    have hlt := M.dom_lt_uPrime h1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    by_cases h0 : j + 1 = n
    · exact h2 (by simp [h0])
    · have := M.uPrime_lt_vIter_of_add_one_ne h0; omega
  E_sub {p} hp := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp ⊢
    rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨⟨i, hi, rfl⟩, ⟨i, hi, rfl⟩⟩
    · exact ⟨⟨i + 1, by omega, rfl⟩, ⟨i, by omega, rfl⟩⟩
  L_sub {a} _ := by split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]
  R_sub {b} _ := by split_ifs <;> [exact Finset.Subset.rfl; exact Finset.filter_subset _ _]

/-- **Definition 6.5** (`iter.tex:220–265`): the **`n`-step iteration** of a pure critical model
`M` (for `n > 0`; totalized to `M.I` at `n = 0`). -/
@[expose]
def CriticalModel.nStepIteration {Q : Query σ} (M : CriticalModel Q) (n : ℕ) : DBInstance σ :=
  if n = 0 then M.I else (M.nStepSpec n).inst

@[simp]
theorem CriticalModel.nStepIteration_zero {Q : Query σ} (M : CriticalModel Q) :
    M.nStepIteration 0 = M.I := rfl

theorem CriticalModel.nStepIteration_of_ne_zero {Q : Query σ} (M : CriticalModel Q) {n : ℕ}
    (hn : n ≠ 0) : M.nStepIteration n = (M.nStepSpec n).inst := ite_eq_right hn

theorem CriticalModel.nStepIteration_one {Q : Query σ} (M : CriticalModel Q)
    (hξ : Q.criticalExtraWeight = 0) : M.nStepIteration 1 = M.I := by
  rw [M.pure_decomp hξ]
  ext F
  simp only [nStepIteration, Nat.one_ne_zero, ↓reduceIte, PureBipSpec.mem_inst,
    PureBipSpec.mem_allEdges, nStepSpec, Finset.range_one, Nat.sub_self, Finset.range_zero,
    Finset.image_singleton, Finset.image_empty, Finset.union_empty, uIter, vIter,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
    exists_eq_left, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (hb | ⟨x, y, (⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨w, hw, rfl, rfl⟩, hF⟩)
    · exact Or.inl (Or.inl (Or.inl hb))
    · exact Or.inl (Or.inl (Or.inr hF))
    · exact Or.inl (Or.inr ⟨t, ht, hF⟩)
    · exact Or.inr ⟨w, hw, hF⟩
  · rintro (((hb | hc) | ⟨t, ht, hF⟩) | ⟨w, hw, hF⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨M.u, M.v, Or.inl (Or.inl ⟨rfl, rfl⟩), hc⟩
    · exact Or.inr ⟨M.u, t, Or.inl (Or.inr ⟨t, ht, rfl, rfl⟩), hF⟩
    · exact Or.inr ⟨w, M.v, Or.inr ⟨w, hw, rfl, rfl⟩, hF⟩

private theorem CriticalModel.query_nStepIteration_two {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) (hξ : Q.criticalExtraWeight = 0) (hit : M.IsIterable) :
    Q (M.nStepIteration 2) := by
  -- `M.iteration` differs from `(M.nStepSpec 2).inst` (up to renaming `(u', v') ↦ (u_1, v_0)`)
  -- only by optional garbage edges `(u', tElem)` and `(wElem, v')` of weight `< Θ`
  -- (`iter.tex:515`).
  obtain ⟨ht_mem, hFL_cov, hsatT, _, _⟩ := M.tElem_mem hξ
  obtain ⟨hw_mem, hFR_cov, hsatW, _, _⟩ := M.wElem_mem hξ
  obtain ⟨hu, hv, huv'⟩ := M.uv_lt_uPrime
  have ht_lt : M.tElem < M.uPrime := M.dom_lt_uPrime (Finset.mem_filter.mp ht_mem).1
  have hw_lt : M.wElem < M.uPrime := M.dom_lt_uPrime (Finset.mem_filter.mp hw_mem).1
  have hcov_u't : coveringFacts M.iteration M.uPrime M.tElem ⊆
      ((coveringFacts M.I M.u M.tElem).erase M.FL).image (Fact.map (replaceConst M.u M.uPrime))
        := by
    intro F hF
    obtain ⟨hFi, hFu', hFt⟩ := (mem_coveringFacts_iff_uses ht_lt.ne').mp hF
    rw [M.iteration_eq_fineDissoc_union] at hFi
    rcases Finset.mem_union.mp hFi with hfd | hnew
    · have htu : M.tElem ≠ M.u := (Finset.mem_filter.mp ht_mem).2.2.1.1.1.symm
      have htv : M.tElem ≠ M.v := (Finset.mem_filter.mp ht_mem).2.1
      have hcf := (M.fineDissoc_coveringFacts.2.2.2.2.2.2 M.tElem htu htv ht_lt.ne
        (ht_lt.trans huv').ne).2.2.2
      have hmem : F ∈ coveringFacts M.fineDissoc M.uPrime M.tElem :=
        (mem_coveringFacts_iff_uses ht_lt.ne').mpr ⟨hfd, hFu', hFt⟩
      rw [hcf] at hmem
      obtain ⟨G, hGc, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hGe, hGu, hGt⟩ := (mem_coveringFacts_iff_uses htu.symm).mp hGc
      obtain ⟨hGne, hGI⟩ := Finset.mem_erase.mp hGe
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨hGne, (mem_coveringFacts_iff_uses htu.symm).mpr ⟨hGI, hGu, hGt⟩⟩)
    · have := (mem_instantiateEdgeType_uses hnew M.tElem).mp hFt; omega
  have hcov_wv' : coveringFacts M.iteration M.wElem M.vPrime ⊆
      ((coveringFacts M.I M.wElem M.v).erase M.FR).image (Fact.map (replaceConst M.v M.vPrime))
        := by
    intro F hF
    obtain ⟨hFi, hFw, hFv'⟩ := (mem_coveringFacts_iff_uses (hw_lt.trans huv').ne).mp hF
    rw [M.iteration_eq_fineDissoc_union] at hFi
    rcases Finset.mem_union.mp hFi with hfd | hnew
    · have hwu : M.wElem ≠ M.u := (Finset.mem_filter.mp hw_mem).2.1
      have hwv : M.wElem ≠ M.v := (Finset.mem_filter.mp hw_mem).2.2.1.1.1
      have hcf := (M.fineDissoc_coveringFacts.2.2.2.2.2.2 M.wElem hwu hwv hw_lt.ne
        (hw_lt.trans huv').ne).2.2.1
      have hmem : F ∈ coveringFacts M.fineDissoc M.wElem M.vPrime :=
        (mem_coveringFacts_iff_uses (hw_lt.trans huv').ne).mpr ⟨hfd, hFw, hFv'⟩
      rw [hcf] at hmem
      obtain ⟨G, hGc, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hGe, hGw, hGv⟩ := (mem_coveringFacts_iff_uses hwv).mp hGc
      obtain ⟨hGne, hGI⟩ := Finset.mem_erase.mp hGe
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
        ⟨hGne, (mem_coveringFacts_iff_uses hwv).mpr ⟨hGI, hGw, hGv⟩⟩)
    · have := (mem_instantiateEdgeType_uses hnew M.wElem).mp hFw; omega
  have htype_u't : edgeType M.iteration M.uPrime M.tElem ⊂ M.edgeSig := by
    have hcard_lt : edgeWeight M.iteration M.uPrime M.tElem < Q.criticalWeight := by
      have hcI : (coveringFacts M.I M.u M.tElem).card = Q.criticalWeight := by
        rw [← edgeWeight_eq_card_coveringFacts, edgeWeight_eq_card_edgeType,
          (Finset.mem_filter.mp ht_mem).2.2.1.2]
        exact M.card_edgeSig
      rw [edgeWeight_eq_card_coveringFacts]
      calc (coveringFacts M.iteration M.uPrime M.tElem).card
          ≤ (((coveringFacts M.I M.u M.tElem).erase M.FL).image
              (Fact.map (replaceConst M.u M.uPrime))).card := Finset.card_le_card hcov_u't
        _ ≤ ((coveringFacts M.I M.u M.tElem).erase M.FL).card := Finset.card_image_le
        _ < (coveringFacts M.I M.u M.tElem).card := Finset.card_erase_lt_of_mem hFL_cov
        _ = Q.criticalWeight := hcI
    have hsub : edgeType M.iteration M.uPrime M.tElem ⊆ M.edgeSig := by
      intro ⟨R, b⟩ hlbl
      have hmem : (if b then ⟨R, M.uPrime, M.tElem⟩ else ⟨R, M.tElem, M.uPrime⟩) ∈
          coveringFacts M.iteration M.uPrime M.tElem := by
        cases b <;> exact mem_coveringFacts.mpr
          ⟨ht_lt.ne', (mem_edgeType.mp hlbl).2, by simp⟩
      have himg : (if b then (R, true) else (R, false)) ∈
          edgeType (M.I.erase M.FL) M.u M.tElem := by
        refine (edgeType_image_replace_left (Finset.mem_filter.mp ht_mem).2.2.1.1.1
          ht_lt.ne' hu.ne _).mp ?_
        obtain ⟨G, hGe, heq⟩ := Finset.mem_image.mp (hcov_u't hmem)
        obtain ⟨hGne, hGc⟩ := Finset.mem_erase.mp hGe
        obtain ⟨hGI, hGu, hGt⟩ := (mem_coveringFacts_iff_uses
          (Finset.mem_filter.mp ht_mem).2.2.1.1.1).mp hGc
        have hGc' : G ∈ coveringFacts (M.I.erase M.FL) M.u M.tElem :=
          (mem_coveringFacts_iff_uses (Finset.mem_filter.mp ht_mem).2.2.1.1.1).mpr
            ⟨Finset.mem_erase.mpr ⟨hGne, hGI⟩, hGu, hGt⟩
        cases b <;> exact mem_edgeType.mpr ⟨ht_lt.ne', Finset.mem_image.mpr ⟨G, hGc', heq⟩⟩
      have h0 := edgeType_mono (Finset.erase_subset M.FL M.I) M.u M.tElem himg
      rw [(Finset.mem_filter.mp ht_mem).2.2.1.2] at h0
      cases b <;> exact h0
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hcard_lt.ne ?_⟩
    rw [edgeWeight_eq_card_edgeType, heq, M.card_edgeSig]
  have htype_wv' : edgeType M.iteration M.wElem M.vPrime ⊂ M.edgeSig := by
    have hcard_lt : edgeWeight M.iteration M.wElem M.vPrime < Q.criticalWeight := by
      have hcI : (coveringFacts M.I M.wElem M.v).card = Q.criticalWeight := by
        rw [← edgeWeight_eq_card_coveringFacts, edgeWeight_eq_card_edgeType,
          (Finset.mem_filter.mp hw_mem).2.2.1.2]
        exact M.card_edgeSig
      rw [edgeWeight_eq_card_coveringFacts]
      calc (coveringFacts M.iteration M.wElem M.vPrime).card
          ≤ (((coveringFacts M.I M.wElem M.v).erase M.FR).image
              (Fact.map (replaceConst M.v M.vPrime))).card := Finset.card_le_card hcov_wv'
        _ ≤ ((coveringFacts M.I M.wElem M.v).erase M.FR).card := Finset.card_image_le
        _ < (coveringFacts M.I M.wElem M.v).card := Finset.card_erase_lt_of_mem hFR_cov
        _ = Q.criticalWeight := hcI
    have hsub : edgeType M.iteration M.wElem M.vPrime ⊆ M.edgeSig := by
      intro ⟨R, b⟩ hlbl
      have hmem : (if b then ⟨R, M.wElem, M.vPrime⟩ else ⟨R, M.vPrime, M.wElem⟩) ∈
          coveringFacts M.iteration M.wElem M.vPrime := by
        cases b <;> exact mem_coveringFacts.mpr
          ⟨(hw_lt.trans huv').ne, (mem_edgeType.mp hlbl).2, by simp⟩
      have himg : (if b then (R, true) else (R, false)) ∈
          edgeType (M.I.erase M.FR) M.wElem M.v := by
        refine (edgeType_image_replace_right (Finset.mem_filter.mp hw_mem).2.2.1.1.1
          (hw_lt.trans huv').ne (hv.trans huv').ne _).mp ?_
        obtain ⟨G, hGe, heq⟩ := Finset.mem_image.mp (hcov_wv' hmem)
        obtain ⟨hGne, hGc⟩ := Finset.mem_erase.mp hGe
        obtain ⟨hGI, hGw, hGv⟩ := (mem_coveringFacts_iff_uses
          (Finset.mem_filter.mp hw_mem).2.2.1.1.1).mp hGc
        have hGc' : G ∈ coveringFacts (M.I.erase M.FR) M.wElem M.v :=
          (mem_coveringFacts_iff_uses (Finset.mem_filter.mp hw_mem).2.2.1.1.1).mpr
            ⟨Finset.mem_erase.mpr ⟨hGne, hGI⟩, hGw, hGv⟩
        cases b <;> exact mem_edgeType.mpr
          ⟨(hw_lt.trans huv').ne, Finset.mem_image.mpr ⟨G, hGc', heq⟩⟩
      have h0 := edgeType_mono (Finset.erase_subset M.FR M.I) M.wElem M.v himg
      rw [(Finset.mem_filter.mp hw_mem).2.2.1.2] at h0
      cases b <;> exact h0
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hcard_lt.ne
      (by rw [edgeWeight_eq_card_edgeType, heq, M.card_edgeSig])⟩
  let rem : Finset (ℕ × ℕ) := {(M.uPrime, M.tElem), (M.wElem, M.vPrime)}
  let base := max (freshBase M.iteration) (M.vPrime + 1)
  have hwf : ∀ p ∈ rem, p.1 ≠ p.2 ∧ p.1 < base ∧ p.2 < base ∧ (p.2, p.1) ∉ rem := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [rem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · rw [Finset.mem_singleton.mp hp']
      refine ⟨by omega, by omega, by omega, ?_⟩
      simp only [rem, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  obtain ⟨inst, d, _, hQi⟩ := DanglingExt.exists_seq_weight_or_extra hQ hit M.card_edgeSig
    M.edgeSig_nonempty rem base (le_max_left _ _) hwf
    (fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact htype_u't.subset
      · rw [Finset.mem_singleton.mp hp']; exact htype_wv'.subset)
    (fun p hp ↦ Or.inl (by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact htype_u't
      · rw [Finset.mem_singleton.mp hp']; exact htype_wv'))
  rw [nStepIteration, ite_eq_right (by omega)]
  refine hQ hQi ?_
  set u₁ := M.uIter 1
  set v₀ := M.vIter 2 0
  let h (x : ℕ) : ℕ := if x = M.uPrime then u₁ else if x = M.vPrime then v₀ else x
  have hfix : ∀ z ∈ dom M.I, h z = z := fun z hz ↦ by
    have := M.dom_lt_uPrime hz; simp [h, show z ≠ M.uPrime by omega, show z ≠ M.vPrime by omega]
  have hedge2 {x y : ℕ} (hxy : (x, y) ∈ (M.nStepSpec 2).allEdges) :
      M.edgeSig ⊆ edgeType (M.nStepSpec 2).inst x y := fun ⟨R, b⟩ hlbl ↦
    mem_edgeType.mpr ⟨((M.nStepSpec 2).allEdges_irrefl_asym hxy).1,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x, y), hxy,
        by cases b <;> exact Finset.mem_image_of_mem _ hlbl⟩)⟩
  have hmem_uv₀ : (M.u, v₀) ∈ (M.nStepSpec 2).allEdges :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, by simp, by simp [uIter, v₀]⟩)))
  have hmem_u₁v₀ : (u₁, v₀) ∈ (M.nStepSpec 2).allEdges :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)))
  have hmem_u₁v : (u₁, M.v) ∈ (M.nStepSpec 2).allEdges :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨1, by simp, by simp [u₁, vIter]⟩)))
  have hmem_uL {t : ℕ} (ht : t ∈ leftCopyElems M.I M.u M.v) :
      (M.u, t) ∈ (M.nStepSpec 2).allEdges :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨M.u, Finset.mem_image.mpr ⟨0, by simp, by simp [uIter]⟩,
        Finset.mem_image.mpr ⟨t, by simp [nStepSpec, ht], rfl⟩⟩))
  have hmem_u₁L {t : ℕ} (ht : t ∈ M.satT) : (u₁, t) ∈ (M.nStepSpec 2).allEdges := by
    have hne : u₁ ≠ M.u := by dsimp [u₁, uIter]; omega
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨u₁, Finset.mem_image.mpr ⟨1, by simp, rfl⟩,
        Finset.mem_image.mpr ⟨t, by simp [hne, ht], rfl⟩⟩))
  have hmem_vR {w : ℕ} (hw : w ∈ rightCopyElems M.I M.u M.v) :
      (w, M.v) ∈ (M.nStepSpec 2).allEdges :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨M.v, Finset.mem_image.mpr ⟨1, by simp, by simp⟩,
        Finset.mem_image.mpr ⟨w, by simp [hw], rfl⟩⟩)
  have hmem_v₀R {w : ℕ} (hw : w ∈ M.satW) : (w, v₀) ∈ (M.nStepSpec 2).allEdges := by
    have hne : v₀ ≠ M.v := by dsimp [v₀, vIter]; omega
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨v₀, Finset.mem_image.mpr ⟨0, by simp, rfl⟩,
        Finset.mem_image.mpr ⟨w, by simp [hne, hw], rfl⟩⟩)
  refine d.hasHom h (fun F hF ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hFi0, hnc⟩ := Finset.mem_sdiff.mp hF
    rcases M.mem_iteration.mp hFi0 with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨hFI, hncI⟩ := Finset.mem_sdiff.mp h0
      rw [Fact.map_congr (h :=
        id) (hfix _ (fst_mem_dom hFI)) (hfix _ (snd_mem_dom hFI)), Fact.map_id]
      have hdecomp := M.pure_decomp hξ
      rw [hdecomp] at hFI
      simp only [Finset.mem_union, Finset.mem_biUnion] at hFI
      rcases hFI with ((hb | hc) | ⟨t, ht, hFt⟩) | ⟨w, hw, hFw⟩
      · exact Finset.mem_union_left _ hb
      · exact absurd (instantiateEdgeType_edgeType M.I M.u M.v ▸ hc) hncI
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(M.u, t), hmem_uL ht, hFt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(w, M.v), hmem_vR hw, hFw⟩)
    · refine map_mem_of_edgeType_subset ?_ h1
      rw [hfix M.u M.tight.1.1.fst_mem_dom, show h M.vPrime = v₀ by simp [h, huv'.ne']]
      exact hedge2 hmem_uv₀
    · refine map_mem_of_edgeType_subset ?_ h2
      rw [show h M.uPrime = u₁ by simp [h], show h M.vPrime = v₀ by simp [h, huv'.ne']]
      exact hedge2 hmem_u₁v₀
    · refine map_mem_of_edgeType_subset ?_ h3
      rw [show h M.uPrime = u₁ by simp [h], hfix M.v M.tight.1.1.snd_mem_dom]
      exact hedge2 hmem_u₁v
    · obtain ⟨G, hGe, rfl⟩ := Finset.mem_image.mp h4
      have hGL := (Finset.mem_erase.mp hGe).2
      rw [(M.pure_incident_eq_copy hξ).1] at hGL
      obtain ⟨t, ht, hGt⟩ := Finset.mem_biUnion.mp hGL
      by_cases hteq : t = M.tElem
      · subst hteq
        exfalso
        refine hnc (Finset.mem_biUnion.mpr ⟨(M.uPrime, M.tElem), by simp [rem],
          (mem_coveringFacts_iff_uses ht_lt.ne').mpr ⟨hFi0, ?_, ?_⟩⟩)
        · exact (map_replaceConst_uses (M.not_uses_prime (coveringFacts_subset _ _ _ hGt)).1).mpr
            (Or.inl ⟨rfl, ((mem_coveringFacts_iff_uses
              (Finset.mem_filter.mp ht).2.2.1.1.1).mp hGt).2.1⟩)
        · exact (map_replaceConst_uses (M.not_uses_prime (coveringFacts_subset _ _ _ hGt)).1).mpr
            (Or.inr ⟨(Finset.mem_filter.mp ht).2.2.1.1.1.symm, ht_lt.ne,
              ((mem_coveringFacts_iff_uses (Finset.mem_filter.mp ht).2.2.1.1.1).mp hGt).2.2⟩)
      · have hts : t ∈ M.satT := hsatT ▸ Finset.mem_erase.mpr ⟨hteq, ht⟩
        rw [← instantiateEdgeType_edgeType, (Finset.mem_filter.mp ht).2.2.1.2] at hGt
        obtain ⟨⟨R₁, b₁⟩, hlbl, rfl⟩ := Finset.mem_image.mp hGt
        have hmap : ((if b₁ then (⟨R₁, M.u, t⟩ : Fact σ) else ⟨R₁, t, M.u⟩).map
            (replaceConst M.u M.uPrime)).map h =
            if b₁ then ⟨R₁, u₁, t⟩ else ⟨R₁, t, u₁⟩ := by
          have hft := hfix t (Finset.mem_filter.mp ht).1
          have hne := (Finset.mem_filter.mp ht).2.2.1.1.1.symm
          cases b₁ <;> simp [replaceConst_of_ne hne, hft, show h M.uPrime = u₁ by simp [h]]
        rw [hmap]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(u₁, t), hmem_u₁L hts, Finset.mem_image_of_mem _ hlbl⟩)
    · obtain ⟨G, hGe, rfl⟩ := Finset.mem_image.mp h5
      have hGR := (Finset.mem_erase.mp hGe).2
      rw [(M.pure_incident_eq_copy hξ).2] at hGR
      obtain ⟨w, hw, hGw⟩ := Finset.mem_biUnion.mp hGR
      by_cases hweq : w = M.wElem
      · subst hweq
        exfalso
        refine hnc (Finset.mem_biUnion.mpr ⟨(M.wElem, M.vPrime), by simp [rem],
          (mem_coveringFacts_iff_uses (hw_lt.trans huv').ne).mpr ⟨hFi0, ?_, ?_⟩⟩)
        · exact (map_replaceConst_uses (M.not_uses_prime (coveringFacts_subset _ _ _ hGw)).2).mpr
            (Or.inr ⟨(Finset.mem_filter.mp hw).2.2.1.1.1, (hw_lt.trans huv').ne,
              ((mem_coveringFacts_iff_uses (Finset.mem_filter.mp hw).2.2.1.1.1).mp hGw).2.1⟩)
        · exact (map_replaceConst_uses (M.not_uses_prime (coveringFacts_subset _ _ _ hGw)).2).mpr
            (Or.inl ⟨rfl, ((mem_coveringFacts_iff_uses
              (Finset.mem_filter.mp hw).2.2.1.1.1).mp hGw).2.2⟩)
      · have hws : w ∈ M.satW := hsatW ▸ Finset.mem_erase.mpr ⟨hweq, hw⟩
        rw [← instantiateEdgeType_edgeType, (Finset.mem_filter.mp hw).2.2.1.2] at hGw
        obtain ⟨⟨R₁, b₁⟩, hlbl, rfl⟩ := Finset.mem_image.mp hGw
        have hmap : ((if b₁ then (⟨R₁, w, M.v⟩ : Fact σ) else ⟨R₁, M.v, w⟩).map
            (replaceConst M.v M.vPrime)).map h =
            if b₁ then ⟨R₁, w, v₀⟩ else ⟨R₁, v₀, w⟩ := by
          have hfw := hfix w (Finset.mem_filter.mp hw).1
          have hne := (Finset.mem_filter.mp hw).2.2.1.1.1
          cases b₁ <;>
            simp [replaceConst_of_ne hne, hfw, show h M.vPrime = v₀ by simp [h, huv'.ne']]
        rw [hmap]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(w, v₀), hmem_v₀R hws, Finset.mem_image_of_mem _ hlbl⟩)
  · rcases Finset.mem_insert.mp (d.L_sub hp).1 with rfl | hp'
    · exact ⟨v₀, htype_u't.subset.trans
        (by rw [show h M.uPrime = u₁ by simp [h]]; exact hedge2 hmem_u₁v₀)⟩
    · rw [Finset.mem_singleton.mp hp']
      exact ⟨M.v, htype_wv'.subset.trans
        (by rw [hfix _ (Finset.mem_filter.mp hw_mem).1]; exact hedge2 (hmem_vR hw_mem))⟩
  · rcases Finset.mem_insert.mp (d.R_sub hp).1 with rfl | hp'
    · exact ⟨M.u, htype_u't.subset.trans
        (by rw [hfix _ (Finset.mem_filter.mp ht_mem).1]; exact hedge2 (hmem_uL ht_mem))⟩
    · rw [Finset.mem_singleton.mp hp']
      exact ⟨M.u, htype_wv'.subset.trans
        (by rw [show h M.vPrime = v₀ by simp [h, huv'.ne']]; exact hedge2 hmem_uv₀)⟩
  · refine ⟨M.u, v₀, ?_⟩
    rcases Finset.mem_insert.mp (d.D_sub hp).1 with rfl | hp'
    · exact htype_u't.subset.trans (hedge2 hmem_uv₀)
    · rw [Finset.mem_singleton.mp hp']; exact htype_wv'.subset.trans (hedge2 hmem_uv₀)

private theorem CriticalModel.not_query_nStep_ssubset {Q : Query σ} (hQ : Q.IsHomClosed)
    (M : CriticalModel Q) (hξ : Q.criticalExtraWeight = 0) {n : ℕ} (hn : 0 < n)
    {J : DBInstance σ} (hJ : J ⊂ (M.nStepSpec n).inst) : ¬ Q J := by
  intro hQJ
  obtain ⟨F, hFS, hFJ⟩ := Finset.exists_of_ssubset hJ
  have hJS := hJ.subset
  obtain ⟨_, _, _, hτ1, hsatT_c⟩ := M.tElem_mem hξ
  obtain ⟨_, _, _, hω1, hsatW_c⟩ := M.wElem_mem hξ
  let S := M.nStepSpec n
  have hnot_full {p : ℕ × ℕ} (hp : p ∈ S.allEdges)
      (hFp : F ∈ instantiateEdgeType M.edgeSig p.1 p.2) : edgeType J p.1 p.2 ≠ M.edgeSig := by
    intro heq
    obtain ⟨⟨R, b⟩, hlbl, rfl⟩ := Finset.mem_image.mp hFp
    have hm : (R, b) ∈ edgeType J p.1 p.2 := heq ▸ hlbl
    cases b <;> exact hFJ (mem_edgeType.mp hm).2
  have hcut_diag (i : ℕ) (hi : i < n) (rem₂ : Finset (ℕ × ℕ))
      (hskip : edgeType J (M.uIter i) (M.vIter n i) ≠ M.edgeSig ∨
        (M.uIter i, M.vIter n i) ∈ rem₂)
      (hr2_sub : rem₂ ⊆ S.E.filter fun p ↦ edgeType J p.1 p.2 = M.edgeSig)
      (hr2_lex : ∀ p ∈ rem₂,
        let cL := ((S.L p.1).filter fun t ↦ edgeType J p.1 t = M.edgeSig).card +
          (S.V.filter fun b' ↦ b' ≠ p.2 ∧ (p.1, b') ∈ S.E ∧ edgeType J p.1 b' = M.edgeSig).card
        let cR := ((S.R p.2).filter fun w ↦ edgeType J w p.2 = M.edgeSig).card +
          (S.U.filter fun a' ↦ a' ≠ p.1 ∧ (a', p.2) ∈ S.E ∧ edgeType J a' p.2 = M.edgeSig).card
        LexLt (cL, cR) (M.tau, M.omega)) : False := by
    let fU (a : ℕ) : ℕ := if a ∈ (Finset.range (i + 1)).image M.uIter then M.u else M.uPrime
    let fV (b : ℕ) : ℕ := if b ∈ (Finset.range i).image (M.vIter n) then M.vPrime else M.v
    have hfU (k : ℕ) : fU (M.uIter k) = if k ≤ i then M.u else M.uPrime := by
      simp only [fU, Finset.mem_image, Finset.mem_range]
      by_cases hk : k ≤ i
      · rw [ite_eq_left ⟨k, by omega, rfl⟩, ite_eq_left hk]
      · rw [ite_eq_right (fun ⟨m, hm, he⟩ ↦ by have := M.uIter_inj he; omega), ite_eq_right hk]
    have hfV (k : ℕ) : fV (M.vIter n k) = if k < i then M.vPrime else M.v := by
      simp only [fV, Finset.mem_image, Finset.mem_range]
      by_cases hk : k < i
      · rw [ite_eq_left ⟨k, hk, rfl⟩, ite_eq_left hk]
      · rw [ite_eq_right (fun ⟨m, hm, he⟩ ↦ by have := M.vIter_inj he; omega), ite_eq_right hk]
    refine M.not_query_pureFineSpec hQ
      (PureBipSpec.query_target_of_cut hQ hξ S M.pureFineSpec M.pureFineSpec_rich hJS hQJ
        rem₂ hr2_sub hr2_lex fU fV (fun a ha ↦ ?_) (fun b hb ↦ ?_) (fun p hp hfull hnr ↦ ?_))
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      rw [hfU]
      by_cases hk : k ≤ i
      · simp only [ite_eq_left hk, pureFineSpec_U, pureFineSpec_L, Finset.mem_insert_self,
          true_and, ↓reduceIte]
        exact fun t ht _ ↦ S.L_sub ha ht
      · have hne : M.uIter k ≠ M.u := fun h ↦ by
          have := M.uIter_inj (h.trans M.uIter_zero.symm); omega
        exact ⟨by simp [hk], fun _ ht _ ↦ by
          simpa [hk, S, hne, M.uv_lt_uPrime.1.ne'] using ht⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
      have hklt := Finset.mem_range.mp hk
      rw [hfV]
      by_cases hki : k < i
      · have hne : M.vIter n k ≠ M.v := fun h ↦ by
          have := M.vIter_inj (h.trans (show M.v = M.vIter n (n - 1) by simp [vIter]; omega))
          omega
        exact ⟨by simp [hki], fun _ hw _ ↦ by simpa [hki, S,
          hne, (M.uv_lt_uPrime.2.1.trans M.uv_lt_uPrime.2.2).ne'] using hw⟩
      · simp only [ite_eq_right hki, pureFineSpec_V, pureFineSpec_R, Finset.mem_insert,
          Finset.mem_singleton, or_true, true_and, ↓reduceIte]
        exact fun w hw _ ↦ S.R_sub hb hw
    · rcases Finset.mem_union.mp hp with hd | ho
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
        dsimp only; rw [hfU, hfV]
        by_cases hki : k < i
        · simp [hki, hki.le]
        · have hne : k ≠ i := fun r ↦ by subst r; exact hskip.elim (fun h ↦ h hfull) hnr
          simp [hki, show ¬ k ≤ i by omega]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ho
        dsimp only; rw [hfU, hfV]
        by_cases hki : k < i
        · simp [hki, show k + 1 ≤ i by omega]
        · simp [hki, show ¬ (k + 1 ≤ i) by omega]
  have hVL_card (i : ℕ) (hi : i < n) :
      (S.V.filter fun b' ↦ b' ≠ M.vIter n i ∧ (M.uIter i, b') ∈ S.E).card ≤
        if i = 0 then 0 else 1 := by
    by_cases hi0 : i = 0
    · subst hi0; rw [ite_eq_left rfl, Nat.le_zero, Finset.card_eq_zero]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun b' hb' ↦ ?_
      obtain ⟨_, hne, hE⟩ := Finset.mem_filter.mp hb'
      rcases Finset.mem_union.mp hE with hd | ho
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hd
        have := M.uIter_inj (Prod.mk.inj hk).1; subst this; exact hne (Prod.mk.inj hk).2.symm
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ho
        have := M.uIter_inj (Prod.mk.inj hk).1; omega
    · rw [ite_eq_right hi0]
      refine (Finset.card_le_card (t := {M.vIter n (i - 1)}) fun b' hb' ↦ ?_).trans (by simp)
      obtain ⟨_, hne, hE⟩ := Finset.mem_filter.mp hb'
      rcases Finset.mem_union.mp hE with hd | ho
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hd
        have := M.uIter_inj (Prod.mk.inj hk).1; subst this
        exact absurd (Prod.mk.inj hk).2.symm hne
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ho
        have : k = i - 1 := by have := M.uIter_inj (Prod.mk.inj hk).1; omega
        subst this; exact Finset.mem_singleton.mpr (Prod.mk.inj hk).2.symm
  have hUR_card (i : ℕ) (hi : i < n) :
      (S.U.filter fun a' ↦ a' ≠ M.uIter i ∧ (a', M.vIter n i) ∈ S.E).card ≤
        if i + 1 = n then 0 else 1 := by
    by_cases hin : i + 1 = n
    · rw [ite_eq_left hin, Nat.le_zero, Finset.card_eq_zero]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun a' ha' ↦ ?_
      obtain ⟨_, hne, hE⟩ := Finset.mem_filter.mp ha'
      rcases Finset.mem_union.mp hE with hd | ho
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hd
        have := M.vIter_inj (Prod.mk.inj hk).2; subst this; exact hne (Prod.mk.inj hk).1.symm
      · obtain ⟨k, hk0, hk⟩ := Finset.mem_image.mp ho
        have := Finset.mem_range.mp hk0
        have := M.vIter_inj (Prod.mk.inj hk).2; omega
    · rw [ite_eq_right hin]
      refine (Finset.card_le_card (t := {M.uIter (i + 1)}) fun a' ha' ↦ ?_).trans (by simp)
      obtain ⟨_, hne, hE⟩ := Finset.mem_filter.mp ha'
      rcases Finset.mem_union.mp hE with hd | ho
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hd
        have := M.vIter_inj (Prod.mk.inj hk).2; subst this
        exact absurd (Prod.mk.inj hk).1.symm hne
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ho
        have := M.vIter_inj (Prod.mk.inj hk).2; subst this
        exact Finset.mem_singleton.mpr (Prod.mk.inj hk).1.symm
  have hL_card (i : ℕ) : (S.L (M.uIter i)).card = if i = 0 then M.tau else M.tau - 1 := by
    by_cases hi0 : i = 0
    · subst hi0; simp [S, tau_eq_card_leftCopyElems]
    · have hne : M.uIter i ≠ M.u := fun h ↦
        hi0 (M.uIter_inj (h.trans M.uIter_zero.symm))
      simp [S, hi0, hne, hsatT_c]
  have hR_card (i : ℕ) : (S.R (M.vIter n i)).card = if i + 1 = n then M.omega else M.omega - 1 := by
    by_cases hin : i + 1 = n
    · simp [S, hin, omega_eq_card_rightCopyElems]
    · have hne : M.vIter n i ≠ M.v := fun h ↦ by
        have := M.vIter_inj (h.trans (show M.v = M.vIter n (n - 1) by simp [vIter]; omega))
        omega
      simp [S, hin, hne, hsatW_c]
  rcases Finset.mem_union.mp hFS with hb | he
  · -- Missing base fact: map `J` to `M.I.erase F`.
    refine M.minimal.2 (Finset.erase_ssubset (Finset.mem_filter.mp hb).1) (hQ hQJ ?_)
    have hhom := PureBipSpec.isHom_mkHom S (M.nStepSpec 1) (fun _ ↦ M.u) (fun _ ↦ M.v)
      (fun a ha ↦ ⟨Finset.mem_image.mpr ⟨0, by simp, by simp⟩,
        by simpa using S.L_sub ha⟩)
      (fun b hb' ↦ ⟨Finset.mem_image.mpr ⟨0, by simp, by simp⟩,
        by simpa using S.R_sub hb'⟩)
      (fun _ _ ↦ Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨0, by simp, by simp⟩))
    have hI1 : (M.nStepSpec 1).inst = M.I := by simpa [nStepIteration] using M.nStepIteration_one hξ
    obtain ⟨mU, mV, mD⟩ := S.mkHom_apply (fun _ ↦ M.u) (fun _ ↦ M.v)
    refine ⟨S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v), fun G hGJ ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ ?_, hI1 ▸ hhom (hJS hGJ)⟩⟩
    rcases Finset.mem_union.mp (hJS hGJ) with hGb | hGe
    · have cB := M.copyElems_sub_dom_sdiff.2.2
      rw [Fact.map_congr (h := id) (mD _ (cB (fst_mem_dom hGb))) (mD _ (cB (snd_mem_dom hGb))),
        Fact.map_id] at heq
      exact hFJ (heq ▸ hGJ)
    · obtain ⟨p, hp, hGp⟩ := Finset.mem_biUnion.mp hGe
      have huses : (G.map (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v))).Uses M.u ∨
          (G.map (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v))).Uses M.v := by
        have hGp' : G.map (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v)) ∈
            instantiateEdgeType M.edgeSig (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v) p.1)
              (S.mkHom (fun _ ↦ M.u) (fun _ ↦ M.v) p.2) := by
          rw [← map_instantiateEdgeType]; exact Finset.mem_image_of_mem _ hGp
        rw [PureBipSpec.mem_allEdges] at hp
        rcases hp with (hE' | ⟨_, ha', _, _, rfl⟩) | ⟨_, hb', _, _, rfl⟩
        · exact Or.inl (by rw [mU _ (S.E_sub hE').1] at hGp'
                           exact (mem_instantiateEdgeType_uses hGp' M.u).mpr (Or.inl rfl))
        · exact Or.inl (by rw [mU _ ha'] at hGp'
                           exact (mem_instantiateEdgeType_uses hGp' M.u).mpr (Or.inl rfl))
        · exact Or.inr (by rw [mV _ hb'] at hGp'
                           exact (mem_instantiateEdgeType_uses hGp' M.v).mpr (Or.inr rfl))
      rw [heq] at huses
      obtain ⟨_, hnu, hnv⟩ := Finset.mem_filter.mp hb; tauto
  · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he
    have hnf := hnot_full hp hFp
    rw [PureBipSpec.mem_allEdges] at hp
    rcases hp with (hpE | ⟨a, ha, t, ht, rfl⟩) | ⟨b, hb', w, hw, rfl⟩
    · rcases Finset.mem_union.mp hpE with hd | ho
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
        exact hcut_diag i (Finset.mem_range.mp hi) ∅ (Or.inl hnf) (by simp) (by simp)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
        have hilt := Finset.mem_range.mp hi
        -- Cut along off-diagonal `(u_{i+1}, v_i)`.
        let fU (a : ℕ) : ℕ := if a ∈ (Finset.range (i + 1)).image M.uIter then M.u else M.uPrime
        let fV (b : ℕ) : ℕ := if b ∈ (Finset.range (i + 1)).image (M.vIter n) then M.vPrime else M.v
        have hfU (k : ℕ) : fU (M.uIter k) = if k ≤ i then M.u else M.uPrime := by
          simp only [fU, Finset.mem_image, Finset.mem_range]
          by_cases hk : k ≤ i
          · rw [ite_eq_left ⟨k, by omega, rfl⟩, ite_eq_left hk]
          · rw [ite_eq_right (fun ⟨m, _, he⟩ ↦ by have := M.uIter_inj he; omega), ite_eq_right hk]
        have hfV (k : ℕ) : fV (M.vIter n k) = if k ≤ i then M.vPrime else M.v := by
          simp only [fV, Finset.mem_image, Finset.mem_range]
          by_cases hk : k ≤ i
          · rw [ite_eq_left ⟨k, by omega, rfl⟩, ite_eq_left hk]
          · rw [ite_eq_right (fun ⟨m, _, he⟩ ↦ by have := M.vIter_inj he; omega), ite_eq_right hk]
        refine M.not_query_pureFineSpec hQ
          (PureBipSpec.query_target_of_cut hQ hξ S M.pureFineSpec M.pureFineSpec_rich hJS hQJ
            ∅ (by simp) (by simp) fU fV (fun a ha ↦ ?_) (fun b hb ↦ ?_) (fun q hq hfull _ ↦ ?_))
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha; rw [hfU]
          by_cases hk : k ≤ i
          · simp only [ite_eq_left hk, pureFineSpec_U, pureFineSpec_L, Finset.mem_insert_self,
              true_and, ↓reduceIte]
            exact fun t ht _ ↦ S.L_sub ha ht
          · have hne : M.uIter k ≠ M.u := fun h ↦ by
              have := M.uIter_inj (h.trans M.uIter_zero.symm); omega
            exact ⟨by simp [hk], fun _ ht _ ↦ by simpa [hk, S,
              hne, M.uv_lt_uPrime.1.ne'] using ht⟩
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb; rw [hfV]
          by_cases hk : k ≤ i
          · have hne : M.vIter n k ≠ M.v := fun h ↦ by
              have := M.vIter_inj (h.trans (show M.v = M.vIter n (n - 1) by simp [vIter]; omega))
              omega
            exact ⟨by simp [hk], fun _ hw _ ↦ by simpa [hk, S,
              hne, (M.uv_lt_uPrime.2.1.trans M.uv_lt_uPrime.2.2).ne'] using hw⟩
          · simp only [ite_eq_right hk, pureFineSpec_V, pureFineSpec_R, Finset.mem_insert,
              Finset.mem_singleton, or_true, true_and, ↓reduceIte]
            exact fun w hw _ ↦ S.R_sub hb hw
        · rcases Finset.mem_union.mp hq with hd | ho'
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd
            dsimp only; rw [hfU, hfV]
            by_cases hk : k ≤ i <;> simp [hk]
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ho'
            have hne : k ≠ i := fun r ↦ by subst r; exact hnf hfull
            dsimp only; rw [hfU, hfV]
            by_cases hk : k ≤ i
            · simp [hk, show k + 1 ≤ i by omega]
            · simp [hk, show ¬ (k + 1 ≤ i) by omega]
    · -- Missing left-copy fact on `(u_i, t)`: dissociate `(u_i, v_i)` by `cL < τ`.
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hilt := Finset.mem_range.mp hi
      by_cases hfull_d : edgeType J (M.uIter i) (M.vIter n i) = M.edgeSig
      · refine hcut_diag i hilt {(M.uIter i, M.vIter n i)} (Or.inr (by simp))
          (by simp only [Finset.singleton_subset_iff, Finset.mem_filter]
              exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), hfull_d⟩)
          fun q hq ↦ ?_
        rw [Finset.mem_singleton.mp hq]
        have hltL : ((S.L (M.uIter i)).filter
            fun t' ↦ edgeType J (M.uIter i) t' = M.edgeSig).card < (S.L (M.uIter i)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            fun heq ↦ hnf (Finset.mem_filter.mp ((Finset.ext_iff.mp heq t).mpr ht)).2⟩)
        have hleV : (S.V.filter fun b' ↦ b' ≠ M.vIter n i ∧ (M.uIter i, b') ∈ S.E ∧
            edgeType J (M.uIter i) b' = M.edgeSig).card ≤ if i = 0 then 0 else 1 :=
          (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1,
             (Finset.mem_filter.mp hx).2.2.1⟩).trans (hVL_card i hilt)
        rw [hL_card i] at hltL
        have := (M.tElem_mem hξ).2.2.2.1
        dsimp only
        exact Or.inl (by split_ifs at hltL hleV <;> omega)
      · exact hcut_diag i hilt ∅ (Or.inl hfull_d) (by simp) (by simp)
    · -- Missing right-copy fact on `(w, v_i)`: dissociate `(u_i, v_i)` by `cL ≤ τ, cR < ω`.
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb'
      have hilt := Finset.mem_range.mp hi
      by_cases hfull_d : edgeType J (M.uIter i) (M.vIter n i) = M.edgeSig
      · refine hcut_diag i hilt {(M.uIter i, M.vIter n i)} (Or.inr (by simp))
          (by simp only [Finset.singleton_subset_iff, Finset.mem_filter]
              exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), hfull_d⟩)
          fun q hq ↦ ?_
        rw [Finset.mem_singleton.mp hq]
        have hleL : ((S.L (M.uIter i)).filter
              fun t' ↦ edgeType J (M.uIter i) t' = M.edgeSig).card +
            (S.V.filter fun b' ↦ b' ≠ M.vIter n i ∧ (M.uIter i, b') ∈ S.E ∧
              edgeType J (M.uIter i) b' = M.edgeSig).card ≤ M.tau := by
          have h1 := (Finset.card_filter_le (S.L (M.uIter i))
            fun t' ↦ edgeType J (M.uIter i) t' = M.edgeSig).trans_eq (hL_card i)
          have h2 : (S.V.filter fun b' ↦ b' ≠ M.vIter n i ∧ (M.uIter i, b') ∈ S.E ∧
              edgeType J (M.uIter i) b' = M.edgeSig).card ≤ if i = 0 then 0 else 1 :=
            (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1,
               (Finset.mem_filter.mp hx).2.2.1⟩).trans (hVL_card i hilt)
          have := (M.tElem_mem hξ).2.2.2.1
          split_ifs at h1 h2 <;> omega
        have hltR : ((S.R (M.vIter n i)).filter
            fun w' ↦ edgeType J w' (M.vIter n i) = M.edgeSig).card < (S.R (M.vIter n i)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            fun heq ↦ hnf (Finset.mem_filter.mp ((Finset.ext_iff.mp heq w).mpr hw)).2⟩)
        have hleU : (S.U.filter fun a' ↦ a' ≠ M.uIter i ∧ (a', M.vIter n i) ∈ S.E ∧
            edgeType J a' (M.vIter n i) = M.edgeSig).card ≤ if i + 1 = n then 0 else 1 :=
          (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1,
             (Finset.mem_filter.mp hx).2.2.1⟩).trans (hUR_card i hilt)
        rw [hR_card i] at hltR
        have hcR_lt : ((S.R (M.vIter n i)).filter
              fun w' ↦ edgeType J w' (M.vIter n i) = M.edgeSig).card +
            (S.U.filter fun a' ↦ a' ≠ M.uIter i ∧ (a', M.vIter n i) ∈ S.E ∧
              edgeType J a' (M.vIter n i) = M.edgeSig).card < M.omega := by
          have := (M.wElem_mem hξ).2.2.2.1
          split_ifs at hltR hleU <;> omega
        rcases lt_or_eq_of_le hleL with hlt' | heq'
        · exact Or.inl hlt'
        · exact Or.inr ⟨heq', hcR_lt⟩
      · exact hcut_diag i hilt ∅ (Or.inl hfull_d) (by simp) (by simp)

/-- **Proposition 6.6** (`\label{prp:iterability}`, `iter.tex:307–313, 493–694`): if `Q` is
homomorphism-closed and every critical model of `Q` is iterable, then `Q.criticalExtraWeight = 0`
and, for every critical model `M` of `Q` and every `n > 0`, `M.nStepIteration n` is a
subinstance-minimal model of `Q`. -/
theorem CriticalModel.nStepIteration_isSubinstanceMinimal {Q : Query σ} (hQ : Q.IsHomClosed)
    (hall : ∀ M' : CriticalModel Q, M'.IsIterable) (M : CriticalModel Q) {n : ℕ} (hn : 0 < n) :
    Q.criticalExtraWeight = 0 ∧ Q.IsSubinstanceMinimal (M.nStepIteration n) := by
  have hξ : Q.criticalExtraWeight = 0 := criticalExtraWeight_eq_zero_of_forall_iterable hQ M hall
  refine ⟨hξ, ?_⟩
  have hmain : ∀ k : ℕ, ∀ M₀ : CriticalModel Q, Q.IsSubinstanceMinimal (M₀.nStepIteration (k +
    1)) := by
    intro k
    induction k with
    | zero =>
      intro M₀; rw [M₀.nStepIteration_one hξ]; exact M₀.minimal
    | succ k ih =>
      intro M₀
      rcases k with _ | k
      · refine ⟨M₀.query_nStepIteration_two hQ hξ (hall M₀), fun J hJ ↦ ?_⟩
        simp only [nStepIteration, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hJ
        exact M₀.not_query_nStep_ssubset hQ hξ (by omega) hJ
      · -- Inductive step `(m := k + 2) → m + 1` (`iter.tex:627–666`): `(u_{m-1}, v_{m-2})` is a
        -- clean critical tight edge in `I_m = M₀.nStepIteration m`, whose 2-step iteration maps
        -- homomorphically to `M₀.nStepIteration (m + 1)`.
        set m := k + 2
        have hmin_m : Q.IsSubinstanceMinimal (M₀.nStepSpec m).inst := by
          simpa [nStepIteration, show m ≠ 0 by omega] using ih M₀
        set S := M₀.nStepSpec m
        set a := M₀.uIter (m - 1)
        set b := M₀.vIter m (m - 2)
        have hab_E : (a, b) ∈ S.E := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m - 2, Finset.mem_range.mpr (by omega),
            by simp [a, b, show m - 2 + 1 = m - 1 by omega]⟩)
        obtain ⟨hab_ne, htab, hwab, hclean, hex, hLC, hRC, hlex⟩ := S.edge_props hab_E
        obtain ⟨⟨R₀, b₀⟩, hlbl⟩ := M₀.edgeSig_nonempty
        let FL' : Fact σ := if b₀ then ⟨R₀, a, M₀.v⟩ else ⟨R₀, M₀.v, a⟩
        let FR' : Fact σ := if b₀ then ⟨R₀, M₀.uIter (m - 2), b⟩
          else ⟨R₀, b, M₀.uIter (m - 2)⟩
        have ha_mv : (a, M₀.v) ∈ S.E := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
            by simp [a, vIter, show m - 1 + 1 = m by omega]⟩)
        have hu_b : (M₀.uIter (m - 2), b) ∈ S.E := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨m - 2, Finset.mem_range.mpr (by omega), rfl⟩)
        have hb_ne_v : b ≠ M₀.v := fun h ↦ by
          have := M₀.vIter_inj (h.trans (show M₀.v = M₀.vIter m (m - 1) by simp [vIter]; omega))
          omega
        have ha_ne_u2 : a ≠ M₀.uIter (m - 2) := fun h ↦ by have := M₀.uIter_inj h; omega
        have ha_ne_u : a ≠ M₀.u := fun h ↦ by
          have := M₀.uIter_inj (h.trans (show M₀.u = M₀.uIter 0 by simp [uIter])); omega
        have hFL'_mem : FL' ∈ leftIncidentFacts S.inst a b := mem_leftIncidentFacts.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
             ⟨(a, M₀.v), Finset.mem_union_left _ (Finset.mem_union_left _ ha_mv),
               Finset.mem_image_of_mem _ hlbl⟩),
           by cases b₀ <;> simp [FL', Fact.uses_mk],
           by cases b₀ <;> simp [FL', Fact.uses_mk, hab_ne.symm, hb_ne_v]⟩
        have hFR'_mem : FR' ∈ rightIncidentFacts S.inst a b := mem_rightIncidentFacts.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
             ⟨(M₀.uIter (m - 2), b), Finset.mem_union_left _ (Finset.mem_union_left _ hu_b),
               Finset.mem_image_of_mem _ hlbl⟩),
           by cases b₀ <;> simp [FR', Fact.uses_mk],
           by cases b₀ <;> simp [FR', Fact.uses_mk, ha_ne_u2, hab_ne]⟩
        have hnl : IsNonLeafEdge S.inst a b :=
          ⟨edgeType_nonempty_iff.mp (htab.symm ▸ M₀.edgeSig_nonempty), ⟨FL', hFL'_mem⟩,
            ⟨FR', hFR'_mem⟩⟩
        have hndissoc : ¬ Q (dissoc S.inst a b) := fun hQd ↦ by
          have hcov_ab : coveringFacts S.inst a b = instantiateEdgeType M₀.edgeSig a b := by
            have hall_ab : (a, b) ∈ S.allEdges :=
              Finset.mem_union_left _ (Finset.mem_union_left _ hab_E)
            rw [S.coveringFacts_of_UV hab_ne (Or.inl (Or.inl (S.E_sub hab_E).1)),
              ite_eq_left hall_ab]
          set md := freshBase S.inst + a + b
          let J₀ := S.inst \ coveringFacts S.inst a b
          have hJ₀_ss : J₀ ⊂ S.inst := Finset.sdiff_ssubset
            (coveringFacts_subset S.inst a b) hnl.1.2
          -- Map `dissoc S.inst a b` directly to `M₀.pureFineSpec.inst` (`iter.tex:639–644`).
          let g (x : ℕ) : ℕ :=
            if x = md then M₀.u
            else if x = md + 1 then M₀.v
            else if x = a then M₀.uPrime
            else if x = M₀.v then M₀.v
            else if x ∈ S.U then M₀.u
            else if x ∈ S.V then M₀.vPrime
            else x
          have hmd : ∀ z ∈ dom S.inst, z < md := fun z hz ↦ by
            have := (lt_freshBase_of_mem_dom hz); dsimp [md]; omega
          have hgU (i : ℕ) (hi : i < m) :
              g (M₀.uIter i) = if i = m - 1 then M₀.uPrime else M₀.u := by
            have hU : M₀.uIter i ∈ S.U := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
            have hne_v : M₀.uIter i ≠ M₀.v := fun r ↦ Finset.disjoint_left.mp S.disj_UV hU
              (r ▸ Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega),
                by simp [vIter, show m - 1 + 1 = m by omega]⟩)
            have hlt : M₀.uIter i < md := by
              have hF : (if b₀ then (⟨R₀, M₀.uIter i, M₀.vIter m i⟩ : Fact σ)
                  else ⟨R₀, M₀.vIter m i, M₀.uIter i⟩) ∈ S.inst :=
                Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))),
                  Finset.mem_image_of_mem _ hlbl⟩)
              exact hmd _ (mem_dom.mpr ⟨_, hF, by cases b₀ <;> simp [Fact.uses_mk]⟩)
            have heqa : M₀.uIter i = a ↔ i = m - 1 :=
              ⟨fun h ↦ M₀.uIter_inj h, fun h ↦ by subst h; rfl⟩
            simp [g, show M₀.uIter i ≠ md by omega, show M₀.uIter i ≠ md + 1 by omega,
              heqa, hne_v, hU]
          have hgV (j : ℕ) (hj : j < m) :
              g (M₀.vIter m j) = if j = m - 1 then M₀.v else M₀.vPrime := by
            have hV : M₀.vIter m j ∈ S.V := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
            have hne_U : M₀.vIter m j ∉ S.U := Finset.disjoint_right.mp S.disj_UV hV
            have hne_a : M₀.vIter m j ≠ a := fun r ↦ hne_U (r ▸ (S.E_sub hab_E).1)
            have hlt : M₀.vIter m j < md := by
              have hF : (if b₀ then (⟨R₀, M₀.uIter j, M₀.vIter m j⟩ : Fact σ)
                  else ⟨R₀, M₀.vIter m j, M₀.uIter j⟩) ∈ S.inst :=
                Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))),
                  Finset.mem_image_of_mem _ hlbl⟩)
              exact hmd _ (mem_dom.mpr ⟨_, hF, by cases b₀ <;> simp [Fact.uses_mk]⟩)
            have heqv : M₀.vIter m j = M₀.v ↔ j = m - 1 := ⟨fun h ↦ M₀.vIter_inj
              (h.trans (show M₀.v = M₀.vIter m (m - 1) by simp [vIter]; omega)),
              fun h ↦ by subst h; simp [vIter, show m - 1 + 1 = m by omega]⟩
            simp [g, show M₀.vIter m j ≠ md by omega, show M₀.vIter m j ≠ md + 1 by omega,
              hne_a, heqv, hne_U, hV]
          have hgD {z : ℕ} (hz : z ∈ dom M₀.I \ {M₀.u, M₀.v}) (hS : z ∈ dom S.inst) :
              g z = z := by
            have hlt := hmd z hS
            have hnU : z ∉ S.U := fun h ↦ S.U_fresh z h hz
            have hnV : z ∉ S.V := fun h ↦ S.V_fresh z h hz
            have hna : z ≠ a := fun r ↦ hnU (r ▸ (S.E_sub hab_E).1)
            have hnv : z ≠ M₀.v := fun r ↦ (Finset.mem_sdiff.mp hz).2 (by simp [r])
            simp [g, show z ≠ md by omega, show z ≠ md + 1 by omega, hna, hnv, hnU, hnV]
          have hmem_pf {x y : ℕ} (hxy : (x, y) ∈ M₀.pureFineSpec.allEdges)
              {F : Fact σ} {x₀ y₀ : ℕ} (hx : g x₀ = x) (hy : g y₀ = y)
              (hFp : F ∈ instantiateEdgeType M₀.edgeSig x₀ y₀) :
              F.map g ∈ M₀.pureFineSpec.inst := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x, y), hxy, ?_⟩)
            dsimp only; rw [← hx, ← hy, ← map_instantiateEdgeType]
            exact Finset.mem_image_of_mem _ hFp
          have he_uv' : (M₀.u, M₀.vPrime) ∈ M₀.pureFineSpec.allEdges :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
          have he_u'v : (M₀.uPrime, M₀.v) ∈ M₀.pureFineSpec.allEdges :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
          refine M₀.not_query_pureFineSpec hQ (hQ hQd ⟨g, fun F hF ↦ ?_⟩)
          simp only [dissoc_eq_dissocWith, dissocWith_eq_union, Finset.mem_union] at hF
          rcases hF with (h0 | h1) | h2
          · obtain ⟨hFS, hnc⟩ := Finset.mem_sdiff.mp h0
            obtain ⟨cL, cR, cB⟩ := M₀.copyElems_sub_dom_sdiff
            rcases Finset.mem_union.mp hFS with hb0 | he0
            · rw [Fact.map_congr (h := id) (hgD (cB (fst_mem_dom hb0)) (fst_mem_dom hFS))
                (hgD (cB (snd_mem_dom hb0)) (snd_mem_dom hFS)), Fact.map_id]
              exact Finset.mem_union_left _ hb0
            · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he0
              rw [PureBipSpec.mem_allEdges] at hp
              rcases hp with (hpE | ⟨x, hx, t, ht, rfl⟩) | ⟨y, hy, w, hw, rfl⟩
              · rcases Finset.mem_union.mp hpE with hd | ho
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
                  have hilt := Finset.mem_range.mp hi
                  by_cases him : i = m - 1
                  · exact hmem_pf he_u'v (by rw [hgU i hilt]; simp [him])
                      (by rw [hgV i hilt]; simp [him]) hFp
                  · exact hmem_pf he_uv' (by rw [hgU i hilt]; simp [him])
                      (by rw [hgV i hilt]; simp [him]) hFp
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
                  have hilt := Finset.mem_range.mp hi
                  have hne_i : i ≠ m - 2 := fun r ↦ hnc (hcov_ab ▸ by
                    subst r; change F ∈ instantiateEdgeType M₀.edgeSig (M₀.uIter (m - 2 +
                      1)) b at hFp
                    rwa [show m - 2 + 1 = m - 1 by omega] at hFp)
                  exact hmem_pf he_uv'
                    (by rw [hgU (i + 1) (by omega), ite_eq_right (by omega)])
                    (by rw [hgV i (by omega), ite_eq_right (by omega)]) hFp
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                have hilt := Finset.mem_range.mp hi
                have hgt : g t = t := hgD (cL (S.L_sub hx ht)) (mem_dom.mpr ⟨F, hFS,
                  (mem_instantiateEdgeType_uses hFp t).mpr (Or.inr rfl)⟩)
                by_cases him : i = m - 1
                · have hts : t ∈ M₀.satT := by
                    subst him
                    have hne_u : M₀.uIter (m - 1) ≠ M₀.u := fun r ↦ by
                      have := M₀.uIter_inj (r.trans M₀.uIter_zero.symm)
                      omega
                    simpa [S, nStepSpec, hne_u] using ht
                  exact hmem_pf (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨M₀.uPrime, by simp,
                      Finset.mem_image.mpr ⟨t, by simp [M₀.uv_lt_uPrime.1.ne', hts],
                        rfl⟩⟩))) (by rw [hgU i hilt]; simp [him]) hgt hFp
                · exact hmem_pf (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨M₀.u, by simp,
                      Finset.mem_image.mpr ⟨t, by simp [S.L_sub hx ht], rfl⟩⟩)))
                    (by rw [hgU i hilt]; simp [him]) hgt hFp
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                have hjlt := Finset.mem_range.mp hj
                have hgw : g w = w := hgD (cR (S.R_sub hy hw)) (mem_dom.mpr ⟨F, hFS,
                  (mem_instantiateEdgeType_uses hFp w).mpr (Or.inl rfl)⟩)
                by_cases hjm : j = m - 1
                · exact hmem_pf (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨M₀.v, by simp,
                      Finset.mem_image.mpr ⟨w, by simp [S.R_sub hy hw], rfl⟩⟩))
                    hgw (by rw [hgV j hjlt]; simp [hjm]) hFp
                · have hne_v : M₀.vIter m j ≠ M₀.v := fun r ↦ hjm (M₀.vIter_inj
                    (r.trans (show M₀.v = M₀.vIter m (m - 1) by simp [vIter]; omega)))
                  have hws : w ∈ M₀.satW := by simpa [S, nStepSpec, hne_v] using hw
                  exact hmem_pf (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨M₀.vPrime, by simp,
                      Finset.mem_image.mpr ⟨w, by simp [
                        (M₀.uv_lt_uPrime.2.1.trans M₀.uv_lt_uPrime.2.2).ne', hws], rfl⟩⟩))
                    hgw (by rw [hgV j hjlt]; simp [hjm]) hFp
          · rw [copyEdge_eq_instantiateEdgeType, htab] at h1
            exact hmem_pf he_u'v (by simpa [a] using hgU (m - 1) (by omega))
              (by simp [g, md]) h1
          · rw [copyEdge_eq_instantiateEdgeType, htab] at h2
            exact hmem_pf he_uv' (by simp [g, md])
              (by rw [show b = M₀.vIter m (m - 2) from rfl, hgV (m - 2) (by omega),
                ite_eq_right (by omega)]) h2
        have hVL_eq : (S.V.filter fun b' ↦ b' ≠ b ∧ (a, b') ∈ S.E) = {M₀.v} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨_, hne, hE⟩ ↦ ?_, fun r ↦ ?_⟩
          · simp only [S, nStepSpec, Finset.mem_union, Finset.mem_image] at hE
            rcases hE with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
            · have : i = m - 1 := M₀.uIter_inj (Prod.mk.inj hi).1
              subst this
              exact (Prod.mk.inj hi).2.symm.trans (by simp [vIter, show m - 1 + 1 = m by omega])
            · have : i = m - 2 := by have := M₀.uIter_inj (Prod.mk.inj hi).1; omega
              subst this; exact absurd (Prod.mk.inj hi).2.symm hne
          · subst r; exact ⟨(S.E_sub ha_mv).2, hb_ne_v.symm, ha_mv⟩
        have hUR_eq : (S.U.filter fun a' ↦ a' ≠ a ∧ (a', b) ∈ S.E) = {M₀.uIter (m - 2)} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨_, hne, hE⟩ ↦ ?_, fun r ↦ ?_⟩
          · simp only [S, nStepSpec, Finset.mem_union, Finset.mem_image] at hE
            rcases hE with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
            · have : i = m - 2 := M₀.vIter_inj (Prod.mk.inj hi).2
              subst this; exact (Prod.mk.inj hi).1.symm
            · have : i = m - 2 := M₀.vIter_inj (Prod.mk.inj hi).2
              subst this
              exact absurd ((Prod.mk.inj hi).1.symm.trans
                (congrArg M₀.uIter (by omega))) hne
          · subst r; exact ⟨(S.E_sub hu_b).1, ha_ne_u2.symm, hu_b⟩
        obtain ⟨_, _, _, hτ1, hsatT_c⟩ := M₀.tElem_mem hξ
        obtain ⟨_, _, _, hω1, hsatW_c⟩ := M₀.wElem_mem hξ
        have hLa : S.L a = M₀.satT := by simp [S, nStepSpec, ha_ne_u]
        have hRb : S.R b = M₀.satW := by simp [S, nStepSpec, hb_ne_v]
        have hlex_ab : lexWeight S.inst a b = Q.criticalLexWeight := by
          rw [hlex, hLa, hRb, hVL_eq, hUR_eq, hsatT_c, hsatW_c, M₀.lexWeight_eq_tau_omega]
          simp; omega
        let M' : CriticalModel Q :=
          { I := S.inst, u := a, v := b, FL := FL', FR := FR',
            minimal := hmin_m, tight := ⟨hnl, hmin_m.1, hndissoc⟩, clean := hclean,
            weight_eq := hwab, extraWeight_eq := hex.trans hξ.symm, lexWeight_eq := hlex_ab,
            FL_mem := hFL'_mem, FR_mem := hFR'_mem }
        have hQ2 : Q (M'.nStepSpec 2).inst := by
          simpa [nStepIteration] using M'.query_nStepIteration_two hQ hξ (hall M')
        have hQnext : Q (M₀.nStepSpec (m + 1)).inst := by
          let f : ℕ → ℕ := fun x ↦
            if x = M'.uIter 1 then M₀.uIter (m - 1)
            else if x = a then M₀.uIter m
            else if x = M'.vIter 2 0 then M₀.vIter (m + 1) (m - 1)
            else if x = M₀.v then M₀.v
            else if h : ∃ j < m - 1, M₀.vIter m j = x then M₀.vIter (m + 1) h.choose
            else x
          refine hQ hQ2 ⟨f, ?_⟩
          have hu1_eq : M'.uIter 1 = freshBase S.inst + 2 := rfl
          have hv0_eq : M'.vIter 2 0 = freshBase S.inst + 1 := rfl
          have hsig' : M'.edgeSig = M₀.edgeSig := htab
          have hLC' : leftCopyElems M'.I a b = M₀.satT ∪ {M₀.v} := by
            change leftCopyElems S.inst a b = _; rw [hLC, hLa, hVL_eq]
          have hRC' : rightCopyElems M'.I a b = M₀.satW ∪ {M₀.uIter (m - 2)} := by
            change rightCopyElems S.inst a b = _; rw [hRC, hRb, hUR_eq]
          have ht' : M'.tElem = M₀.v := by
            have hva : M₀.v ≠ a := fun r ↦
              Finset.disjoint_left.mp S.disj_UV (r ▸ (S.E_sub hab_E).1) (S.E_sub ha_mv).2
            cases b₀
            · exact M'.tElem_of_fst_ne hva
            · exact M'.tElem_of_fst_eq rfl
          have hw' : M'.wElem = M₀.uIter (m - 2) := by
            have hu2b : M₀.uIter (m - 2) ≠ b := fun r ↦
              Finset.disjoint_left.mp S.disj_UV (S.E_sub hu_b).1 (r ▸ (S.E_sub hab_E).2)
            cases b₀
            · exact M'.wElem_of_snd_ne hu2b
            · exact M'.wElem_of_snd_eq rfl
          have hsatT' : M'.satT = M₀.satT := by
            rw [(M'.tElem_mem hξ).2.2.1, hLC', ht']
            have hnv : M₀.v ∉ M₀.satT := M₀.u_notMem_satTW.2.2.1
            ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
            exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_right hn, fun h ↦ ⟨fun r ↦ hnv (r ▸ h), Or.inl h⟩⟩
          have hsatW' : M'.satW = M₀.satW := by
            rw [(M'.wElem_mem hξ).2.2.1, hRC', hw']
            have hnu : M₀.uIter (m - 2) ∉ M₀.satW := fun h ↦
              S.U_fresh _ (S.E_sub hu_b).1
                (M₀.copyElems_sub_dom_sdiff.2.1 (Finset.filter_subset _ _ h))
            ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
            exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_right hn, fun h ↦ ⟨fun r ↦ hnu (r ▸ h), Or.inl h⟩⟩
          have hfb' : ∀ z ∈ dom S.inst, z < freshBase S.inst := fun _ hz ↦
            lt_freshBase_of_mem_dom hz
          have ha_dom : a ∈ dom S.inst := hnl.1.fst_mem_dom
          have hb_dom : b ∈ dom S.inst := hnl.1.snd_mem_dom
          have hf_u1 : f (M'.uIter 1) = M₀.uIter (m - 1) := by simp [f]
          have hf_a : f a = M₀.uIter m := by
            have h1 : a ≠ M'.uIter 1 := by have := hfb' a ha_dom; rw [hu1_eq]; omega
            simp [f, h1]
          have hf_v0' : f (M'.vIter 2 0) = M₀.vIter (m + 1) (m - 1) := by
            have h1 : M'.vIter 2 0 ≠ M'.uIter 1 := by rw [hu1_eq, hv0_eq]; omega
            have h2 : M'.vIter 2 0 ≠ a := by have := hfb' a ha_dom; rw [hv0_eq]; omega
            simp [f, h1, h2]
          have hf_b : f b = M₀.vIter (m + 1) (m - 2) := by
            have hlt := hfb' b hb_dom
            have h1 : b ≠ M'.uIter 1 := by rw [hu1_eq]; omega
            have h2 : b ≠ M'.vIter 2 0 := by rw [hv0_eq]; omega
            have hex' : ∃ j < m - 1, M₀.vIter m j = b := ⟨m - 2, by omega, rfl⟩
            have hj := M₀.vIter_inj hex'.choose_spec.2
            simp only [f, ite_eq_right h1, ite_eq_right hab_ne.symm, ite_eq_right h2,
              ite_eq_right hb_ne_v, dite_eq_left hex', hj]
          have hf_v : f M₀.v = M₀.v := by
            have hv_dom : M₀.v ∈ dom S.inst := mem_dom.mpr ⟨FL',
              (mem_leftIncidentFacts.mp hFL'_mem).1, by cases b₀ <;> simp [FL', Fact.uses_mk]⟩
            have hlt := hfb' M₀.v hv_dom
            have h1 : M₀.v ≠ M'.uIter 1 := by rw [hu1_eq]; omega
            have h2' : M₀.v ≠ a := fun r ↦
              Finset.disjoint_left.mp S.disj_UV (r ▸ (S.E_sub hab_E).1) (S.E_sub ha_mv).2
            have h3 : M₀.v ≠ M'.vIter 2 0 := by rw [hv0_eq]; omega
            simp [f, h1, h2', h3]
          have hf_ui (i : ℕ) (hi : i < m - 1) : f (M₀.uIter i) = M₀.uIter i := by
            have hU : M₀.uIter i ∈ S.U :=
              Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hdom : M₀.uIter i ∈ dom S.inst := mem_dom.mpr
              ⟨if b₀ then ⟨R₀, M₀.uIter i, M₀.vIter m i⟩
                 else ⟨R₀, M₀.vIter m i, M₀.uIter i⟩,
               Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,
                 Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                   (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))),
                 Finset.mem_image_of_mem _ hlbl⟩),
               by cases b₀ <;> simp [Fact.uses_mk]⟩
            have hlt := hfb' _ hdom
            have h1 : M₀.uIter i ≠ M'.uIter 1 := by rw [hu1_eq]; omega
            have h2 : M₀.uIter i ≠ a := fun h ↦ by have := M₀.uIter_inj h; omega
            have h3 : M₀.uIter i ≠ M'.vIter 2 0 := by rw [hv0_eq]; omega
            have h4 : M₀.uIter i ≠ M₀.v := fun r ↦
              Finset.disjoint_left.mp S.disj_UV hU (r ▸ (S.E_sub ha_mv).2)
            have h5 : ¬ ∃ j < m - 1, M₀.vIter m j = M₀.uIter i := fun ⟨j, hj, he⟩ ↦
              Finset.disjoint_left.mp S.disj_UV hU
                (he ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
            simp only [f, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right h4, dite_eq_right h5]
          have hf_vj (j : ℕ) (hj : j < m - 1) : f (M₀.vIter m j) = M₀.vIter (m + 1) j := by
            have hV : M₀.vIter m j ∈ S.V :=
              Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hdom : M₀.vIter m j ∈ dom S.inst := mem_dom.mpr
              ⟨if b₀ then ⟨R₀, M₀.uIter j, M₀.vIter m j⟩
                 else ⟨R₀, M₀.vIter m j, M₀.uIter j⟩,
               Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,
                 Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                   (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))),
                 Finset.mem_image_of_mem _ hlbl⟩),
               by cases b₀ <;> simp [Fact.uses_mk]⟩
            have hlt := hfb' _ hdom
            have h1 : M₀.vIter m j ≠ M'.uIter 1 := by rw [hu1_eq]; omega
            have h2 : M₀.vIter m j ≠ a := fun r ↦
              Finset.disjoint_right.mp S.disj_UV hV (r ▸ (S.E_sub hab_E).1)
            have h3 : M₀.vIter m j ≠ M'.vIter 2 0 := by rw [hv0_eq]; omega
            have h4 : M₀.vIter m j ≠ M₀.v := fun r ↦ by
              have := M₀.vIter_inj (r.trans
                (show M₀.v = M₀.vIter m (m - 1) by simp [vIter]; omega)); omega
            have hex' : ∃ j' < m - 1, M₀.vIter m j' = M₀.vIter m j := ⟨j, hj, rfl⟩
            have hje := M₀.vIter_inj hex'.choose_spec.2
            simp only [f, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right h4, dite_eq_left hex', hje]
          have hf_dom {z : ℕ} (hz : z ∈ dom M₀.I \ {M₀.u, M₀.v}) : f z = z := by
            have hltM := M₀.dom_lt_uPrime (Finset.mem_sdiff.mp hz).1
            have hfb_le : M₀.uPrime ≤ freshBase S.inst := by
              have ha_ge : M₀.uPrime ≤ a := by
                simp only [a, uIter, show m - 1 ≠ 0 by omega, ↓reduceIte]; omega
              exact ha_ge.trans (hfb' a ha_dom).le
            have h1 : z ≠ M'.uIter 1 := by rw [hu1_eq]; omega
            have h2 : z ≠ a := fun r ↦ S.U_fresh z (r ▸ (S.E_sub hab_E).1) hz
            have h3 : z ≠ M'.vIter 2 0 := by rw [hv0_eq]; omega
            have h4 : z ≠ M₀.v := fun r ↦ (Finset.mem_sdiff.mp hz).2 (by simp [r])
            have h5 : ¬ ∃ j < m - 1, M₀.vIter m j = z := fun ⟨j, hj, r⟩ ↦
              S.V_fresh z (r ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) hz
            simp only [f, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
              ite_eq_right h4, dite_eq_right h5]
          set Sn := M₀.nStepSpec (m + 1)
          have hsend {x₀ y₀ x y : ℕ} (hx : f x₀ = x) (hy : f y₀ = y)
              (hxy : (x, y) ∈ Sn.allEdges)
              {F : Fact σ} (hFp : F ∈ instantiateEdgeType M₀.edgeSig x₀ y₀) :
              F.map f ∈ Sn.inst := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x, y), hxy, ?_⟩)
            dsimp only; rw [← hx, ← hy, ← map_instantiateEdgeType]
            exact Finset.mem_image_of_mem _ hFp
          have hSn_diag (i : ℕ) (hi : i < m + 1) :
              (M₀.uIter i, M₀.vIter (m + 1) i) ∈ Sn.allEdges :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))))
          have hSn_off (i : ℕ) (hi : i < m) :
              (M₀.uIter (i + 1), M₀.vIter (m + 1) i) ∈ Sn.allEdges :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
          have hSn_L (i : ℕ) (hi : i < m + 1) {t : ℕ} (ht : t ∈ Sn.L (M₀.uIter i)) :
              (M₀.uIter i, t) ∈ Sn.allEdges :=
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨M₀.uIter i, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi),
                Finset.mem_image_of_mem _ ht⟩))
          have hSn_R (j : ℕ) (hj : j < m + 1) {w : ℕ} (hw : w ∈ Sn.R (M₀.vIter (m + 1) j)) :
              (w, M₀.vIter (m + 1) j) ∈ Sn.allEdges :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨M₀.vIter (m + 1) j, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj),
                Finset.mem_image_of_mem _ hw⟩)
          have hSn_Ls (i : ℕ) (hi : i < m + 1) {t : ℕ} (ht : t ∈ M₀.satT) :
              (M₀.uIter i, t) ∈ Sn.allEdges :=
            hSn_L i hi (by dsimp [Sn, nStepSpec]; split_ifs
                           · exact Finset.filter_subset _ _ ht
                           · exact ht)
          have hSn_Rs (j : ℕ) (hj : j < m + 1) {w : ℕ} (hw : w ∈ M₀.satW) :
              (w, M₀.vIter (m + 1) j) ∈ Sn.allEdges :=
            hSn_R j hj (by dsimp [Sn, nStepSpec]; split_ifs
                           · exact Finset.filter_subset _ _ hw
                           · exact hw)
          obtain ⟨cL, cR, cB⟩ := M₀.copyElems_sub_dom_sdiff
          intro F hF
          rcases Finset.mem_union.mp hF with hpb | hpe
          · obtain ⟨hFS, hna, hnb⟩ := Finset.mem_filter.mp hpb
            rcases Finset.mem_union.mp hFS with hb0 | he0
            · rw [Fact.map_congr (h := id) (hf_dom (cB (fst_mem_dom hb0)))
                (hf_dom (cB (snd_mem_dom hb0))), Fact.map_id]
              exact Finset.mem_union_left _ hb0
            · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp he0
              have hnp1a : p.1 ≠ a := fun r ↦ hna (by
                change F.Uses a; rw [← r]
                exact (mem_instantiateEdgeType_uses hFp p.1).mpr (Or.inl rfl))
              have hnp2b : p.2 ≠ b := fun r ↦ hnb (by
                change F.Uses b; rw [← r]
                exact (mem_instantiateEdgeType_uses hFp p.2).mpr (Or.inr rfl))
              rw [PureBipSpec.mem_allEdges] at hp
              rcases hp with (hpE | ⟨x, hx, t, ht, rfl⟩) | ⟨y, hy, w, hw, rfl⟩
              · rcases Finset.mem_union.mp hpE with hd | ho
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
                  have hilt := Finset.mem_range.mp hi
                  have him : i < m - 1 := by
                    by_contra hge; exact hnp1a (by dsimp [a]; congr 1; omega)
                  exact hsend (hf_ui i him) (hf_vj i him) (hSn_diag i (by omega)) hFp
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
                  have hilt := Finset.mem_range.mp hi
                  have him : i + 1 < m - 1 := by
                    by_contra hge; exact hnp2b (by dsimp [b]; congr 1; omega)
                  exact hsend (hf_ui (i + 1) him) (hf_vj i (by omega))
                    (hSn_off i (by omega)) hFp
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                have hilt := Finset.mem_range.mp hi
                have him : i < m - 1 := by
                  by_contra hge; exact hnp1a (by dsimp [a]; congr 1; omega)
                exact hsend (hf_ui i him) (hf_dom (cL (S.L_sub hx ht)))
                  (hSn_L i (by omega) ht) hFp
              · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                have hjlt := Finset.mem_range.mp hj
                by_cases hjm : j = m - 1
                · have hv_eq : M₀.vIter m j = M₀.v := by subst hjm; simp [vIter]; omega
                  have hvn_eq : M₀.v = M₀.vIter (m + 1) m := by simp [vIter]
                  have hwd : w ∈ dom M₀.I \ {M₀.u, M₀.v} := cR (S.R_sub hy hw)
                  rw [hv_eq] at hFp hw
                  exact hsend (hf_dom hwd) (hf_v.trans hvn_eq)
                    (hSn_R m (by omega) (by rw [← hvn_eq]; exact hw)) hFp
                · have hjm' : j < m - 1 := by omega
                  have hnv : M₀.vIter m j ≠ M₀.v := fun r ↦ hjm (M₀.vIter_inj
                    (r.trans (show M₀.v = M₀.vIter m (m - 1) by simp [vIter]; omega)))
                  have hws : w ∈ M₀.satW := by simpa [S, nStepSpec, hnv] using hw
                  exact hsend (hf_dom (cR (S.R_sub hy hw))) (hf_vj j hjm')
                    (hSn_Rs j (by omega) hws) hFp
          · obtain ⟨p, hp, hFp⟩ := Finset.mem_biUnion.mp hpe
            rw [hsig'] at hFp
            have hMu : M'.u = a := rfl
            have hMv : M'.v = b := rfl
            have hMI : M'.I = S.inst := rfl
            simp only [PureBipSpec.mem_allEdges, nStepSpec_U, nStepSpec_V, nStepSpec_E,
              nStepSpec_L, nStepSpec_R, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
            rcases hp with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨_, ⟨i, hi, rfl⟩, t, ht, rfl⟩) |
                ⟨_, ⟨j, hj, rfl⟩, w, hw, rfl⟩
            · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
              · have h0 : M'.uIter 0 = a := rfl
                rw [h0] at hFp
                exact hsend hf_a hf_v0' (by simpa [show m - 1 + 1 = m by omega] using
                  (hSn_off (m - 1) (by omega))) hFp
              · have h1 : M'.vIter 2 1 = b := rfl
                rw [h1] at hFp
                exact hsend hf_u1 hf_b (by simpa [show m - 2 + 1 = m - 1 by omega] using
                  (hSn_off (m - 2) (by omega))) hFp
            · have : i = 0 := by omega
              subst this
              exact hsend hf_u1 hf_v0' (hSn_diag (m - 1) (by omega)) hFp
            · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
              · have h0 : M'.uIter 0 = a := rfl
                rw [h0, hMu, ite_eq_left rfl, hMv, hLC'] at ht
                rw [h0] at hFp
                rcases Finset.mem_union.mp ht with hts | htv
                · exact hsend hf_a (hf_dom (cL (Finset.filter_subset _ _ hts)))
                    (hSn_Ls m (by omega) hts) hFp
                · rw [Finset.mem_singleton.mp htv] at hFp
                  have hvn : M₀.v = M₀.vIter (m + 1) m := by simp [vIter]
                  exact hsend hf_a (hf_v.trans hvn) (hSn_diag m (by omega)) hFp
              · have hne' : M'.uIter 1 ≠ a := by
                  have := hfb' a ha_dom; rw [hu1_eq]; omega
                rw [hMu, ite_eq_right hne', hsatT'] at ht
                exact hsend hf_u1 (hf_dom (cL (Finset.filter_subset _ _ ht)))
                  (hSn_Ls (m - 1) (by omega) ht) hFp
            · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
              · have hne' : M'.vIter 2 0 ≠ b := by
                  have := hfb' b hb_dom; rw [hv0_eq]; omega
                rw [hMv, ite_eq_right hne', hsatW'] at hw
                exact hsend (hf_dom (cR (Finset.filter_subset _ _ hw))) hf_v0'
                  (hSn_Rs (m - 1) (by omega) hw) hFp
              · have h1 : M'.vIter 2 1 = b := rfl
                rw [h1, hMv, ite_eq_left rfl, hMu, hRC'] at hw
                rw [h1] at hFp
                rcases Finset.mem_union.mp hw with hws | hwu
                · exact hsend (hf_dom (cR (Finset.filter_subset _ _ hws))) hf_b
                    (hSn_Rs (m - 2) (by omega) hws) hFp
                · rw [Finset.mem_singleton.mp hwu] at hFp
                  exact hsend (hf_ui (m - 2) (by omega)) hf_b
                    (hSn_diag (m - 2) (by omega)) hFp
        refine ⟨by simpa [nStepIteration, show m + 1 ≠ 0 by omega] using hQnext, fun J hJ ↦ ?_⟩
        simp only [nStepIteration, show m + 1 ≠ 0 by omega, ↓reduceIte] at hJ
        exact M₀.not_query_nStep_ssubset hQ hξ (by omega) hJ
  simpa [Nat.sub_add_cancel hn] using hmain (n - 1) M


end IterableModel

end Papers.arxiv_2209_11177
