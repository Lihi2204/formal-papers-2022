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

public import Papers.arxiv_2211_12750.WheelTwoIntervals

import Mathlib.Tactic.Linarith

/-!
# Opposite-Orientation Exchanges for Four-Interval Wheel Colorings

This module formalizes the four-interval opposite-orientation exchange theorem (Section 4,
Lemma 5: colorings with at most `4` spoke intervals) on `wheelMatroid m` (`3 ≤ m`) from Kristóf
Bérczi, Bence Mátravölgyi, and Tamás Schwarcz, *Weighted exchange distance of basis pairs*
(`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.exists_isExchangeSeq_wheelMatroid_of_intervalCount_le_four`: for any
  two colorings `P₁, P₂` of `wheelMatroid m` (`3 ≤ m`) with opposite orientations where `P₁` has
  at most `4` spoke intervals, and any nonnegative weight function `w` on `(wheelMatroid m).E`,
  there exists a valid symmetric exchange sequence from `P₁` to `P₂` of length at most `m`, total
  weight at most `setWeight w (wheelMatroid m).E`, and using every edge at most twice.

## Source correspondence

In `weighted.tex`:
- Section 4, Lemma 5 (, lines 349–444):
  `exists_isExchangeSeq_wheelMatroid_of_intervalCount_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Opposite-orientation exchanges for four intervals and the `≤ 4` theorem -/

section FourIntervalOppositeOrientation

private lemma symmDiff_eq_symmDiff_symmDiff {α : Type*} (A B C : Set α) :
    symmDiff B C = symmDiff (symmDiff A B) (symmDiff A C) := by
  ext e
  simp only [symmDiff_def, mem_union, mem_sdiff]
  tauto

private lemma ncard_pos_sdiff_neg_le {m : ℕ} (hm : 3 ≤ m) (T S₂ : Set (Fin m)) :
    ((wheelColoring hm .pos T).1 \ (wheelColoring hm .neg S₂).1).ncard ≤ T.ncard + S₂.ncard := by
  have hsub : (wheelColoring hm .pos T).1 \ (wheelColoring hm .neg S₂).1 ⊆
      wheelSpoke m '' T ∪ wheelRimEdge hm '' S₂ := by
    rintro e ⟨he₁, he₂⟩
    have hE := wheelTree_subset_edgeSet hm .pos T he₁
    rw [edgeSet_wheelGraph hm] at hE
    rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, (wheelSpoke_mem_wheelTree_iff hm .pos T i).mp he₁, rfl⟩
    · rw [wheelColoring_fst, wheelRimEdge_mem_wheelTree_neg_iff, not_not] at he₂
      exact Or.inr ⟨i, he₂, rfl⟩
  refine (ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  refine (ncard_union_le _ _).trans ?_
  exact Nat.add_le_add (ncard_image_le (Set.toFinite _)) (ncard_image_le (Set.toFinite _))

private lemma two_stage_four_interval_monotone {m : ℕ} (hm : 3 ≤ m)
    {S₁ X T S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty)
    (hT : T.Nonempty) (hTc : (Set.univ \ T).Nonempty)
    (hpart : S₁ = X ∪ T) (hdjXT : Disjoint X T)
    (hcard_le : S₁.ncard + S₂.ncard ≤ m)
    {seq₂ : List (Sym2 (Option (Fin m)) × Sym2 (Option (Fin m)))}
    (hmono₂ : IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm .neg S₂)
      (wheelColoring hm .pos T) seq₂ (wheelColoring hm .neg S₂))
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e)
    (hx_le : setWeight w ((wheelSpoke m '' X ∪ wheelPhiMinus hm .pos '' X) \
        symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1) ≤
      setWeight w ((wheelSpoke m '' T ∪ wheelPhiMinus hm .pos '' T) \
        symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1)) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  have hsymXT : symmDiff S₁ X = T := by
    ext i
    simp only [hpart, symmDiff_def, mem_union, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1.resolve_left h2)
        (fun ⟨h1, h2⟩ ↦ (h2 (Or.inl h1)).elim),
      fun hiT ↦ Or.inl ⟨Or.inr hiT, hdjXT.notMem_of_mem_right hiT⟩⟩
  rw [← hsymXT] at hT hTc hmono₂
  obtain ⟨seq, hseq, hlen, huse, hw_eq⟩ :=
    exists_two_stage_monotone_wheelSeq hm .pos hS₁ hSc₁ hT hTc hmono₂
  rw [hsymXT] at hmono₂
  refine ⟨seq, hseq, ?_, ?_, huse⟩
  · have hP' := isColoring_wheelColoring hm .pos (hsymXT ▸ hT) (hsymXT ▸ hTc)
    have hP₂ := isColoring_wheelColoring hm .neg hS₂ hSc₂
    have hl₂ : seq₂.length ≤ T.ncard + S₂.ncard := by
      rw [hmono₂.length_eq,
        ← (hP'.areCompatible hP₂).ncard_sdiff_fst_eq_rank_sub hP'.isBasisPair hP₂.isBasisPair]
      exact ncard_pos_sdiff_neg_le hm T S₂
    have hS₁_card : S₁.ncard = X.ncard + T.ncard := by
      rw [hpart, ncard_union_eq hdjXT (Set.toFinite _) (Set.toFinite _)]
    omega
  · rw [hw_eq w]
    let D := symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1
    let UX := wheelSpoke m '' X ∪ wheelPhiMinus hm .pos '' X
    let UT := wheelSpoke m '' T ∪ wheelPhiMinus hm .pos '' T
    have hdjU : Disjoint UX UT := by
      rw [disjoint_left]
      rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩)
      · exact hdjXT.notMem_of_mem_left hi ((wheelSpoke_injective m heq) ▸ hj)
      · exact wheelSpoke_ne_wheelRimEdge hm i (wheelPrev hm j) heq.symm
      · exact wheelSpoke_ne_wheelRimEdge hm j (wheelPrev hm i) heq
      · exact hdjXT.notMem_of_mem_left hi ((wheelPhiMinus_injective hm .pos heq) ▸ hj)
    have hsubE : (UX \ D) ∪ (UT \ D) ⊆ (wheelMatroid m).E \ D := by
      rintro e (⟨he, heD⟩ | ⟨he, heD⟩)
      · refine ⟨?_, heD⟩
        rw [wheelMatroid_ground]
        rcases he with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
        · exact wheelSpoke_mem_edgeSet m i
        · exact wheelRimEdge_mem_edgeSet hm _
      · refine ⟨?_, heD⟩
        rw [wheelMatroid_ground]
        rcases he with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
        · exact wheelSpoke_mem_edgeSet m i
        · exact wheelRimEdge_mem_edgeSet hm _
    have hsum_le : setWeight w (UX \ D) + setWeight w (UT \ D) ≤
        setWeight w ((wheelMatroid m).E \ D) := by
      rw [← setWeight_union (hdjU.mono sdiff_subset sdiff_subset) (Set.toFinite _) (Set.toFinite _)]
      exact setWeight_mono hsubE (Set.toFinite _) (fun e he ↦ hw e he.1)
    have hP₁ := isColoring_wheelColoring hm .pos hS₁ hSc₁
    have hP₂ := isColoring_wheelColoring hm .neg hS₂ hSc₂
    have hDE : D ⊆ (wheelMatroid m).E := by
      rintro e (⟨he1, _⟩ | ⟨he2, _⟩)
      · exact hP₁.isBasisPair.subset_ground_fst he1
      · exact hP₂.isBasisPair.subset_ground_fst he2
    have hsplit := setWeight_ground_sdiff_add w hDE
    change 2 * setWeight w (UX \ D) + setWeight w D ≤ setWeight w (wheelMatroid m).E
    linarith

private lemma decompose_four_intervals {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (h4 : wheelIntervalCount hm S = 4) :
    ∃ c₁ c₃ : Fin m, c₁ ≠ c₃ ∧
      c₁ ∈ S ∧ wheelNext hm c₁ ∉ S ∧ c₃ ∈ S ∧ wheelNext hm c₃ ∉ S ∧
      let I₁ := wheelIntervalAt hm hS hSc c₁
      let I₃ := wheelIntervalAt hm hS hSc c₃
      I₁.Nonempty ∧ I₃.Nonempty ∧ Disjoint I₁ I₃ ∧ S = I₁ ∪ I₃ ∧
      wheelIntervalCount hm I₁ = 2 ∧ wheelIntervalCount hm I₃ = 2 ∧
      2 ≤ (Set.univ \ I₁).ncard ∧ 2 ≤ (Set.univ \ I₃).ncard := by
  have hc_card : {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.ncard = 2 := by
    have h := wheelIntervalCount_eq_two_mul hm S; omega
  obtain ⟨c₁, c₃, hc_ne, hc_eq⟩ := Set.ncard_eq_two.mp hc_card
  have hc₁_mem : c₁ ∈ S ∧ wheelNext hm c₁ ∉ S := by
    have : c₁ ∈ {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} := hc_eq ▸ Or.inl rfl
    exact this
  have hc₃_mem : c₃ ∈ S ∧ wheelNext hm c₃ ∉ S := by
    have : c₃ ∈ {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} := hc_eq ▸ Or.inr rfl
    exact this
  have hc₁_bnd : c₁ ∈ wheelBoundaryIndices hm S := by rw [mem_wheelBoundaryIndices_iff]; tauto
  have hc₃_bnd : c₃ ∈ wheelBoundaryIndices hm S := by rw [mem_wheelBoundaryIndices_iff]; tauto
  obtain ⟨a₁, ha₁_bnd, ha₁_step⟩ := exists_wheelStepBnd_eq hm hS hSc hc₁_bnd
  obtain ⟨a₃, ha₃_bnd, ha₃_step⟩ := exists_wheelStepBnd_eq hm hS hSc hc₃_bnd
  let I₁ := wheelIntervalAt hm hS hSc c₁
  let I₃ := wheelIntervalAt hm hS hSc c₃
  have hS_eq : S = I₁ ∪ I₃ := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (union_subset (wheelIntervalAt_subset_of_mem hm hS hSc hc₁_mem.1)
        (wheelIntervalAt_subset_of_mem hm hS hSc hc₃_mem.1))
    have hbz := wheelNextBnd_mem hm hS hSc z
    have hbz_S : wheelNextBnd hm hS hSc z ∈ S := (mem_iff_wheelNextBnd_mem hm hS hSc z).mp hz
    have hbz_next : wheelNext hm (wheelNextBnd hm hS hSc z) ∉ S := by
      rw [mem_wheelBoundaryIndices_iff] at hbz; tauto
    have hmem2 : wheelNextBnd hm hS hSc z ∈ ({c₁, c₃} : Set (Fin m)) :=
      hc_eq ▸ ⟨hbz_S, hbz_next⟩
    exact hmem2
  have hdj : Disjoint I₁ I₃ := wheelIntervalAt_disjoint hm hS hSc hc_ne
  obtain ⟨x₀, _, hx₀S⟩ := id hSc
  have hc₁_compl : 2 ≤ (Set.univ \ I₁).ncard := by
    have hsub : ({x₀, c₃} : Set (Fin m)) ⊆ Set.univ \ I₁ := by
      rintro y (rfl | rfl)
      · exact ⟨trivial, fun hy ↦ hx₀S (hS_eq ▸ Or.inl hy)⟩
      · exact ⟨trivial, hdj.notMem_of_mem_right (self_mem_wheelIntervalAt hm hS hSc hc₃_bnd)⟩
    have hne : x₀ ≠ c₃ := fun h ↦ hx₀S (h ▸ hc₃_mem.1)
    have hle := ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne] at hle
  have hc₃_compl : 2 ≤ (Set.univ \ I₃).ncard := by
    have hsub : ({x₀, c₁} : Set (Fin m)) ⊆ Set.univ \ I₃ := by
      rintro y (rfl | rfl)
      · exact ⟨trivial, fun hy ↦ hx₀S (hS_eq ▸ Or.inr hy)⟩
      · exact ⟨trivial, hdj.notMem_of_mem_left (self_mem_wheelIntervalAt hm hS hSc hc₁_bnd)⟩
    have hne : x₀ ≠ c₁ := fun h ↦ hx₀S (h ▸ hc₁_mem.1)
    have hle := ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne] at hle
  exact ⟨c₁, c₃, hc_ne, hc₁_mem.1, hc₁_mem.2, hc₃_mem.1, hc₃_mem.2,
    ⟨c₁, self_mem_wheelIntervalAt hm hS hSc hc₁_bnd⟩,
    ⟨c₃, self_mem_wheelIntervalAt hm hS hSc hc₃_bnd⟩,
    hdj, hS_eq,
    (wheelBoundaryIndices_wheelIntervalAt hm hS hSc ha₁_bnd hc₁_bnd ha₁_step).2.2,
    (wheelBoundaryIndices_wheelIntervalAt hm hS hSc ha₃_bnd hc₃_bnd ha₃_step).2.2,
    hc₁_compl, hc₃_compl⟩

private lemma exists_seq_of_four_intervals_card_le {m : ℕ} (hm : 3 ≤ m)
    {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty)
    (h4 : wheelIntervalCount hm S₁ = 4)
    (hcard_le : S₁.ncard + S₂.ncard ≤ m)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  obtain ⟨c₁, c₃, hc_ne, hc₁S, hnc₁S, hc₃S, hnc₃S,
    hI₁_ne, hI₃_ne, hdj, hS₁_eq, hI₁_cnt, hI₃_cnt, hI₁_c2, hI₃_c2⟩ :=
    decompose_four_intervals hm hS₁ hSc₁ h4
  let I₁ := wheelIntervalAt hm hS₁ hSc₁ c₁
  let I₃ := wheelIntervalAt hm hS₁ hSc₁ c₃
  let D := symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .neg S₂).1
  let x₁ := setWeight w ((wheelSpoke m '' I₁ ∪ wheelPhiMinus hm .pos '' I₁) \ D)
  let x₃ := setWeight w ((wheelSpoke m '' I₃ ∪ wheelPhiMinus hm .pos '' I₃) \ D)
  -- Symmetric subgoal when flipping `X` (leaving `T = {c}`) with `x(X) ≤ x(T)`:
  have hbranch : ∀ (X T : Set (Fin m)) (c : Fin m),
      S₁ = X ∪ T → Disjoint X T → T = wheelIntervalAt hm hS₁ hSc₁ c →
      c ∈ S₁ → wheelNext hm c ∉ S₁ → T.Nonempty → wheelIntervalCount hm T = 2 →
      2 ≤ (Set.univ \ T).ncard →
      setWeight w ((wheelSpoke m '' X ∪ wheelPhiMinus hm .pos '' X) \ D) ≤
        setWeight w ((wheelSpoke m '' T ∪ wheelPhiMinus hm .pos '' T) \ D) →
      ∃ seq, IsExchangeSeq (wheelMatroid m)
          (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
        seq.length ≤ m ∧
        seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
        ∀ e, elemUseCount seq e ≤ 2 := by
    intro X T c hpart hdjXT hT_def hcS hncS hT_ne hT_cnt hT_c2 hx_le
    have hTc : (Set.univ \ T).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    by_cases hT2 : 2 ≤ T.ncard
    · obtain ⟨seq₂, hmono₂⟩ := exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le
        hm hT_cnt hT2 hT_c2 hS₂ hSc₂
      exact two_stage_four_interval_monotone hm hS₁ hSc₁ hS₂ hSc₂ hT_ne hTc hpart hdjXT
        hcard_le hmono₂ hw hx_le
    · have hT1 : T.ncard = 1 := by
        have hp := (Set.ncard_pos (Set.toFinite _)).mpr hT_ne; omega
      have hc_bnd : c ∈ wheelBoundaryIndices hm S₁ := by rw [mem_wheelBoundaryIndices_iff]; tauto
      have hcT : c ∈ T := hT_def ▸ self_mem_wheelIntervalAt hm hS₁ hSc₁ hc_bnd
      have hT_eq_c : T = {c} := by
        obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hT1
        have hcy : c = y := by rw [hy] at hcT; exact hcT
        exact hcy ▸ hy
      let a := wheelPrev hm c
      have ha_notS₁ : a ∉ S₁ := by
        by_contra haS₁
        have ha_not_bnd : a ∉ wheelBoundaryIndices hm S₁ := by
          rw [mem_wheelBoundaryIndices_iff, not_not]
          exact iff_of_true haS₁ (by simpa [a] using hcS)
        have haT : a ∈ T := by
          rw [hT_def, mem_wheelIntervalAt, wheelNextBnd_of_notMem hm hS₁ hSc₁ ha_not_bnd,
            wheelNext_wheelPrev, wheelNextBnd_of_mem hm hS₁ hSc₁ hc_bnd]
        rw [hT_eq_c, mem_singleton_iff] at haT
        exact wheelPrev_ne_self hm c haT
      by_cases hmem : a ∈ S₂ ∨ c ∈ S₂
      · obtain ⟨seq₂, hmono₂⟩ :=
          exists_isStrictlyMonotoneSeq_of_singleton_and_mem hm hS₂ hSc₂ hmem
        rw [← hT_eq_c] at hmono₂
        exact two_stage_four_interval_monotone hm hS₁ hSc₁ hS₂ hSc₂ hT_ne hTc hpart hdjXT
          hcard_le hmono₂ hw hx_le
      · push Not at hmem
        obtain ⟨ha₂, hc₂⟩ := hmem
        by_cases hlt_m : S₁.ncard + S₂.ncard < m
        · -- `r₁ + r₂ < m`: batch-flip `X` then apply optimal 3-step detour on `{c}`
          obtain ⟨seq₁, hmono₁⟩ := exists_isStrictlyMonotoneSeq_of_same_orientation hm .pos
            hS₁ hSc₁ (singleton_nonempty c) (singleton_boundaries hm c).1
          let UX := wheelSpoke m '' X ∪ wheelPhiMinus hm .pos '' X
          let UT := wheelSpoke m '' T ∪ wheelPhiMinus hm .pos '' T
          have hUX_eq :
              symmDiff (wheelColoring hm .pos S₁).1 (wheelColoring hm .pos {c}).1 = UX := by
            have hss : symmDiff S₁ ({c} : Set (Fin m)) = X := by
              rw [← hT_eq_c]; ext i
              simp only [hpart, symmDiff_def, mem_union, mem_sdiff]
              exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h1.resolve_right h2)
                  (fun ⟨h1, h2⟩ ↦ (h2 (Or.inr h1)).elim),
                fun hiX ↦ Or.inl ⟨Or.inl hiX, hdjXT.notMem_of_mem_left hiX⟩⟩
            simpa [UX, hss] using symmDiff_wheelTree_same_orientation hm .pos S₁ {c}
          have hlen₁ : seq₁.length = X.ncard := by
            have hdj_sp : Disjoint (wheelSpoke m '' X) (wheelPhiMinus hm .pos '' X) := by
              refine (disjoint_range_wheelSpoke_wheelRimEdge hm).mono (image_subset_range _ _) ?_
              rintro _ ⟨i, _, rfl⟩; exact mem_range_self _
            have hc_UX : UX.ncard = 2 * X.ncard := by
              rw [ncard_union_eq hdj_sp (Set.toFinite _) (Set.toFinite _),
                Set.ncard_image_of_injective _ (wheelSpoke_injective m),
                Set.ncard_image_of_injective _ (wheelPhiMinus_injective hm .pos), two_mul]
            have hP₁_col := isColoring_wheelColoring hm .pos hS₁ hSc₁
            have hP'_col := isColoring_wheelColoring hm .pos (singleton_nonempty c)
              (singleton_boundaries hm c).1
            have hc_c := hP₁_col.areCompatible hP'_col
            have hdj_cr : Disjoint ((wheelColoring hm .pos S₁).1 ∩ (wheelColoring hm .pos {c}).2)
                ((wheelColoring hm .pos {c}).1 ∩ (wheelColoring hm .pos S₁).2) :=
              hP₁_col.isBasisPair.disjoint.mono inter_subset_left inter_subset_right
            rw [← hUX_eq, hc_c.symmDiff_fst_eq hP₁_col.isBasisPair hP'_col.isBasisPair,
              ncard_union_eq hdj_cr (Set.toFinite _) (Set.toFinite _),
              inter_comm (wheelColoring hm .pos {c}).1 (wheelColoring hm .pos S₁).2,
              ← hc_c.ncard_fst_inter_snd_eq hP₁_col.isBasisPair hP'_col.isBasisPair,
              ← hc_c.fst_sdiff_fst hP₁_col.isBasisPair hP'_col.isBasisPair,
              hc_c.ncard_sdiff_fst_eq_rank_sub hP₁_col.isBasisPair hP'_col.isBasisPair] at hc_UX
            have hl := hmono₁.length_eq
            omega
          let e_a := wheelSpoke m a
          let e_d := wheelRimEdge hm c
          let u := if w e_d ≤ w e_a then e_d else e_a
          have hu_mem : u ∈ ({e_d, e_a} : Set _) := by dsimp only [u]; split_ifs <;> simp
          obtain ⟨seq₂, hseq₂, hlen₂, hu2, hle1, _, hw₂⟩ :=
            exists_detour_seqs_of_singleton hm hS₂ hSc₂ ha₂ hc₂ u hu_mem
          have hX_sub : X ⊆ S₁ := hpart ▸ subset_union_left
          have hea_notU : e_a ∉ UX ∪ UT := by
            rintro ((⟨i, hi, heq⟩ | ⟨i, _, heq⟩) | (⟨i, hi, heq⟩ | ⟨i, _, heq⟩))
            · exact ha_notS₁ ((wheelSpoke_injective m heq) ▸ hX_sub hi)
            · exact wheelSpoke_ne_wheelRimEdge hm a (wheelPrev hm i) heq.symm
            · exact ha_notS₁ ((wheelSpoke_injective m heq) ▸ (hpart ▸ Or.inr hi))
            · exact wheelSpoke_ne_wheelRimEdge hm a (wheelPrev hm i) heq.symm
          have hed_notU : e_d ∉ UX ∪ UT := by
            rintro ((⟨i, _, heq⟩ | ⟨i, hi, heq⟩) | (⟨i, _, heq⟩ | ⟨i, hi, heq⟩))
            · exact wheelSpoke_ne_wheelRimEdge hm i c heq
            · have hi_eq : i = wheelNext hm c := by
                have := wheelRimEdge_injective hm heq
                rw [← this, wheelNext_wheelPrev]
              exact hncS (hi_eq ▸ hX_sub hi)
            · exact wheelSpoke_ne_wheelRimEdge hm i c heq
            · have hi_eq : i = wheelNext hm c := by
                have := wheelRimEdge_injective hm heq
                rw [← this, wheelNext_wheelPrev]
              exact hncS (hi_eq ▸ (hpart ▸ Or.inr hi))
          have hu_notUX : u ∉ UX := by
            rcases hu_mem with hu_eq | hu_eq
            · rw [hu_eq]; exact fun h ↦ hed_notU (Or.inl h)
            · rw [hu_eq]; exact fun h ↦ hea_notU (Or.inl h)
          have hseq₁_u0 : elemUseCount seq₁ u = 0 := by
            have hP₁_col := isColoring_wheelColoring hm .pos hS₁ hSc₁
            have hP'_col := isColoring_wheelColoring hm .pos (singleton_nonempty c)
              (singleton_boundaries hm c).1
            have hsym := (hP₁_col.areCompatible hP'_col).symmDiff_fst_eq
              hP₁_col.isBasisPair hP'_col.isBasisPair
            exact hmono₁.elemUseCount_eq_zero_of_notMem fun hmem ↦
              hu_notUX (hUX_eq ▸ hsym ▸ by
                simpa [inter_comm (wheelColoring hm .pos {c}).1] using hmem)
          refine ⟨seq₁ ++ seq₂, hmono₁.isExchangeSeq.append hseq₂, ?_, ?_, fun e ↦ ?_⟩
          · have hS₁_card : S₁.ncard = X.ncard + 1 := by
              rw [hpart, ncard_union_eq hdjXT (Set.toFinite _) (Set.toFinite _), hT1]
            rw [List.length_append, hlen₁, hlen₂]; omega
          · rw [seqWeight_append, hmono₁.seqWeight_eq_setWeight_symmDiff w, hw₂ w, hUX_eq]
            have hC_eq : symmDiff (wheelColoring hm .pos {c}).1 (wheelColoring hm .neg S₂).1 =
                symmDiff UX D := by
              rw [← hUX_eq]
              exact symmDiff_eq_symmDiff_symmDiff
                (wheelColoring hm .pos S₁).1 (wheelColoring hm .pos {c}).1
                (wheelColoring hm .neg S₂).1
            rw [hC_eq]
            have hUX_split : setWeight w UX = setWeight w (UX \ D) + setWeight w (UX ∩ D) := by
              conv_lhs => rw [(sdiff_union_inter UX D).symm]
              exact setWeight_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2)
                (Set.toFinite _) (Set.toFinite _)
            have hD_split : setWeight w D = setWeight w (D \ UX) + setWeight w (UX ∩ D) := by
              have heq : D = (D \ UX) ∪ (UX ∩ D) := by
                rw [inter_comm]; exact (sdiff_union_inter D UX).symm
              conv_lhs => rw [heq]
              exact setWeight_union (disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1)
                (Set.toFinite _) (Set.toFinite _)
            have hUD_split : setWeight w (symmDiff UX D) =
                setWeight w (UX \ D) + setWeight w (D \ UX) := by
              rw [symmDiff_def]
              exact setWeight_union (disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
                (Set.toFinite _) (Set.toFinite _)
            have hdjU : Disjoint UX UT := by
              rw [disjoint_left]
              rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩)
              · exact hdjXT.notMem_of_mem_left hi ((wheelSpoke_injective m heq) ▸ hj)
              · exact wheelSpoke_ne_wheelRimEdge hm i (wheelPrev hm j) heq.symm
              · exact wheelSpoke_ne_wheelRimEdge hm j (wheelPrev hm i) heq
              · exact hdjXT.notMem_of_mem_left hi ((wheelPhiMinus_injective hm .pos heq) ▸ hj)
            have hea_notD : e_a ∉ D := by
              simp only [e_a, D, wheelColoring_fst, symmDiff_def, mem_union, mem_sdiff,
                wheelSpoke_mem_wheelTree_iff]
              exact fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ha_notS₁ h1) (fun ⟨h2, _⟩ ↦ ha₂ h2)
            have hed_notD : e_d ∉ D := by
              have h1 : e_d ∈ (wheelColoring hm .pos S₁).1 :=
                (wheelRimEdge_mem_wheelTree_pos_iff hm S₁ c).mpr hncS
              have h2 : e_d ∈ (wheelColoring hm .neg S₂).1 :=
                (wheelRimEdge_mem_wheelTree_neg_iff hm S₂ c).mpr hc₂
              exact fun h ↦ h.elim (fun ⟨_, hn2⟩ ↦ hn2 h2) (fun ⟨_, hn1⟩ ↦ hn1 h1)
            have hdj_pair : Disjoint ((UX \ D) ∪ (UT \ D)) ({e_a, e_d} : Set _) := by
              rw [disjoint_right]
              rintro e (rfl | rfl) (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact hea_notU (Or.inl h1)
              · exact hea_notU (Or.inr h2)
              · exact hed_notU (Or.inl h1)
              · exact hed_notU (Or.inr h2)
            have hsub4 : ((UX \ D) ∪ (UT \ D)) ∪ ({e_a, e_d} : Set _) ⊆
                (wheelMatroid m).E \ D := by
              rintro e ((⟨he, heD⟩ | ⟨he, heD⟩) | (rfl | rfl))
              · refine ⟨?_, heD⟩; rw [wheelMatroid_ground]
                rcases he with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
                · exact wheelSpoke_mem_edgeSet m i
                · exact wheelRimEdge_mem_edgeSet hm _
              · refine ⟨?_, heD⟩; rw [wheelMatroid_ground]
                rcases he with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
                · exact wheelSpoke_mem_edgeSet m i
                · exact wheelRimEdge_mem_edgeSet hm _
              · exact ⟨wheelMatroid_ground m ▸ wheelSpoke_mem_edgeSet m a, hea_notD⟩
              · exact ⟨wheelMatroid_ground m ▸ wheelRimEdge_mem_edgeSet hm c, hed_notD⟩
            have h4_le := setWeight_mono hsub4 (Set.toFinite _) (fun e he ↦ hw e he.1)
            rw [setWeight_union hdj_pair (Set.toFinite _) (Set.toFinite _),
              setWeight_union (hdjU.mono sdiff_subset sdiff_subset)
                (Set.toFinite _) (Set.toFinite _),
              setWeight_insert (mem_singleton_iff.not.mpr (wheelSpoke_ne_wheelRimEdge hm a c))
                (Set.toFinite _), setWeight_singleton] at h4_le
            have hP₁_col := isColoring_wheelColoring hm .pos hS₁ hSc₁
            have hP₂_col := isColoring_wheelColoring hm .neg hS₂ hSc₂
            have hDE : D ⊆ (wheelMatroid m).E := by
              rintro e (⟨he1, _⟩ | ⟨he2, _⟩)
              · exact hP₁_col.isBasisPair.subset_ground_fst he1
              · exact hP₂_col.isBasisPair.subset_ground_fst he2
            have hsplit := setWeight_ground_sdiff_add w hDE
            have h2u : 2 * w u ≤ w e_a + w e_d := by
              dsimp only [u]; split_ifs <;> linarith
            linarith
          · rw [elemUseCount_append]
            by_cases heu : e = u
            · rw [heu, hseq₁_u0, hu2]
            · exact Nat.add_le_add (hmono₁.elemUseCount_le_one e) (hle1 e heu)
        · -- `r₁ + r₂ = m`: swap colors to `B₁ = univ \ S₁`, `B₂ = univ \ S₂`!
          have hsum_eq : S₁.ncard + S₂.ncard = m := by omega
          let B₁ := Set.univ \ S₁
          let B₂ := Set.univ \ S₂
          have hB₁c : (Set.univ \ B₁).Nonempty := by
            rwa [show Set.univ \ B₁ = S₁ from by ext z; simp [B₁]]
          have hB₂c : (Set.univ \ B₂).Nonempty := by
            rwa [show Set.univ \ B₂ = S₂ from by ext z; simp [B₂]]
          have hB_sum : B₁.ncard + B₂.ncard ≤ m := by
            have ht₁ := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S₁
              (Set.toFinite _)
            have ht₂ := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S₂
              (Set.toFinite _)
            rw [univ_inter, Set.ncard_univ, Nat.card_fin] at ht₁ ht₂
            change (Set.univ \ S₁).ncard + (Set.univ \ S₂).ncard ≤ m
            omega
          have hB₁_4 : wheelIntervalCount hm B₁ = 4 := by
            rw [show B₁ = Set.univ \ S₁ from rfl, wheelIntervalCount_compl, h4]
          obtain ⟨b₁, b₃, hb_ne, hb₁B, hnb₁B, hb₃B, hnb₃B,
            hJ₁_ne, hJ₃_ne, hdjJ, hB₁_eq, hJ₁_cnt, hJ₃_cnt, hJ₁_c2, hJ₃_c2⟩ :=
            decompose_four_intervals hm hSc₁ hB₁c hB₁_4
          let J₁ := wheelIntervalAt hm hSc₁ hB₁c b₁
          let J₃ := wheelIntervalAt hm hSc₁ hB₁c b₃
          -- Notice `a ∈ B₁ ∧ wheelNext hm a = c ∉ B₁`, so `a ∈ {b₁, b₃}`!
          have ha_posB : a ∈ B₁ ∧ wheelNext hm a ∉ B₁ :=
            ⟨⟨trivial, ha_notS₁⟩, fun ⟨_, h⟩ ↦ h (by simpa [a] using hcS)⟩
          have hc_bndB : c ∈ wheelBoundaryIndices hm B₁ := by
            rw [mem_wheelBoundaryIndices_iff]
            exact fun hiff ↦ (hiff.mpr ⟨trivial, hncS⟩).2 hcS
          have ha_bndB : a ∈ wheelBoundaryIndices hm B₁ := by
            rw [mem_wheelBoundaryIndices_iff]; tauto
          -- Crucial non-2-cycle fact: `wheelStepBnd hm hSc₁ hB₁c c ≠ a`!
          have hstep_c_ne_a : wheelStepBnd hm hSc₁ hB₁c c ≠ a := by
            intro hca
            have hac_step : wheelStepBnd hm hSc₁ hB₁c a = c := by
              rw [wheelStepBnd_def, show wheelNext hm a = c from wheelNext_wheelPrev hm c,
                wheelNextBnd_of_mem hm hSc₁ hB₁c hc_bndB]
            have horb_sub : ∀ r : ℕ,
                (wheelStepBnd hm hSc₁ hB₁c)^[r] a ∈ ({a, c} : Set (Fin m)) := by
              intro r; induction r with
              | zero => exact Or.inl rfl
              | succ r ih =>
                rw [Function.iterate_succ_apply']
                rcases ih with h | h
                · rw [h, hac_step]; exact Or.inr rfl
                · rw [h, hca]; exact Or.inl rfl
            have hbnd_sub : wheelBoundaryIndices hm B₁ ⊆ {a, c} := fun y hy ↦ by
              obtain ⟨r, rfl⟩ := exists_wheelStepBnd_iterate_eq hm hSc₁ hB₁c ha_bndB hy
              exact horb_sub (r + 1)
            have hle := ncard_le_ncard hbnd_sub (Set.toFinite _)
            rw [Set.ncard_pair (wheelPrev_ne_self hm c), ← wheelIntervalCount_def, hB₁_4] at hle
            omega
          -- Every component `J ∈ {J₁, J₃}` admits a strictly monotone sequence to `B₂`!
          have hJ_mono : ∀ (b : Fin m), b = b₁ ∨ b = b₃ →
              ∃ seq₂, IsStrictlyMonotoneSeq (wheelMatroid m) (wheelColoring hm .neg B₂)
                (wheelColoring hm .pos (wheelIntervalAt hm hSc₁ hB₁c b)) seq₂
                (wheelColoring hm .neg B₂) := by
            intro b hb_or
            let J := wheelIntervalAt hm hSc₁ hB₁c b
            have hJ_cnt : wheelIntervalCount hm J = 2 := by
              rcases hb_or with rfl | rfl <;> assumption
            have hJ_c2 : 2 ≤ (Set.univ \ J).ncard := by
              rcases hb_or with rfl | rfl <;> assumption
            have hJ_ne : J.Nonempty := by
              rcases hb_or with rfl | rfl <;> assumption
            by_cases hJ2 : 2 ≤ J.ncard
            · exact exists_isStrictlyMonotoneSeq_of_intervalCount_eq_two_and_two_le
                hm hJ_cnt hJ2 hJ_c2 hSc₂ hB₂c
            · have hJ1 : J.ncard = 1 := by
                have hp := (Set.ncard_pos (Set.toFinite _)).mpr hJ_ne; omega
              have hb_bnd : b ∈ wheelBoundaryIndices hm B₁ := by
                rcases hb_or with rfl | rfl
                · rw [mem_wheelBoundaryIndices_iff]; tauto
                · rw [mem_wheelBoundaryIndices_iff]; tauto
              have hbJ : b ∈ J := self_mem_wheelIntervalAt hm hSc₁ hB₁c hb_bnd
              have hJ_eq_b : J = {b} := by
                obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hJ1
                have hby : b = y := by rw [hy] at hbJ; exact hbJ
                exact hby ▸ hy
              rw [show wheelIntervalAt hm hSc₁ hB₁c b = {b} from hJ_eq_b]
              by_cases hba : b = a
              · subst hba
                exact exists_isStrictlyMonotoneSeq_of_singleton_and_mem hm hSc₂ hB₂c
                  (Or.inr ⟨trivial, ha₂⟩)
              · -- Since `a ∈ B₁ = J₁ ∪ J₃` with `wheelNext a ∉ B₁`, `a` is the OTHER `b_i`,
                -- and `wheelNext hm c ∈ B₁ \ J_a = J`!
                have hnc_in_B₁ : wheelNext hm c ∈ Set.univ \ S₁ := ⟨trivial, hncS⟩
                have hnc_not_Ja : wheelNext hm c ∉ wheelIntervalAt hm hSc₁ hB₁c a :=
                  fun h ↦ hstep_c_ne_a h
                have ha_in_pair : a = b₁ ∨ a = b₃ := by
                  have ha_in_B₁ : a ∈ Set.univ \ S₁ := ha_posB.1
                  rw [hB₁_eq] at ha_in_B₁
                  rcases ha_in_B₁ with ha₁ | ha₃
                  · exact Or.inl ((wheelNextBnd_of_mem hm hSc₁ hB₁c ha_bndB).symm.trans ha₁)
                  · exact Or.inr ((wheelNextBnd_of_mem hm hSc₁ hB₁c ha_bndB).symm.trans ha₃)
                have hnc_in_J : wheelNext hm c ∈ J := by
                  have hnc_union := hnc_in_B₁
                  rw [hB₁_eq] at hnc_union
                  rcases hb_or with rfl | rfl <;> rcases ha_in_pair with rfl | rfl
                  · exact (hba rfl).elim
                  · exact hnc_union.resolve_right hnc_not_Ja
                  · exact hnc_union.resolve_left hnc_not_Ja
                  · exact (hba rfl).elim
                rw [hJ_eq_b, mem_singleton_iff] at hnc_in_J
                refine exists_isStrictlyMonotoneSeq_of_singleton_and_mem hm hSc₂ hB₂c (Or.inl ?_)
                rw [← hnc_in_J, wheelPrev_wheelNext]
                exact ⟨trivial, hc₂⟩
          let DB := symmDiff (wheelColoring hm .pos B₁).1 (wheelColoring hm .neg B₂).1
          let z₁ := setWeight w ((wheelSpoke m '' J₁ ∪ wheelPhiMinus hm .pos '' J₁) \ DB)
          let z₃ := setWeight w ((wheelSpoke m '' J₃ ∪ wheelPhiMinus hm .pos '' J₃) \ DB)
          have hB_res : ∃ seqB, IsExchangeSeq (wheelMatroid m)
              (wheelColoring hm .pos B₁) seqB (wheelColoring hm .neg B₂) ∧
              seqB.length ≤ m ∧
              seqWeight w seqB ≤ setWeight w (wheelMatroid m).E ∧
              ∀ e, elemUseCount seqB e ≤ 2 := by
            by_cases hz : z₁ ≤ z₃
            · obtain ⟨seq₂, hmono₂⟩ := hJ_mono b₃ (Or.inr rfl)
              exact two_stage_four_interval_monotone hm hSc₁ hB₁c hSc₂ hB₂c hJ₃_ne
                ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hB₁_eq hdjJ hB_sum hmono₂ hw hz
            · obtain ⟨seq₂, hmono₂⟩ := hJ_mono b₁ (Or.inl rfl)
              exact two_stage_four_interval_monotone hm hSc₁ hB₁c hSc₂ hB₂c hJ₁_ne
                ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
                (union_comm J₁ J₃ ▸ hB₁_eq) hdjJ.symm hB_sum hmono₂ hw (le_of_not_ge hz)
          obtain ⟨seqB, hseqB, hlenB, hwB, huseB⟩ := hB_res
          have hswap := hseqB.swap_colors
          rw [wheelColoring_swap, wheelColoring_swap,
            show Set.univ \ B₁ = S₁ from by ext z; simp [B₁],
            show Set.univ \ B₂ = S₂ from by ext z; simp [B₂]] at hswap
          exact ⟨seqB.map Prod.swap, hswap, by simpa using hlenB, by simpa using hwB,
            fun e ↦ by simpa using huseB e⟩
  by_cases hx : x₁ ≤ x₃
  · exact hbranch I₁ I₃ c₃ hS₁_eq hdj rfl hc₃S hnc₃S hI₃_ne hI₃_cnt hI₃_c2 hx
  · exact hbranch I₃ I₁ c₁ (union_comm I₁ I₃ ▸ hS₁_eq) hdj.symm rfl hc₁S hnc₁S hI₁_ne hI₁_cnt
      hI₁_c2 (le_of_not_ge hx)

private lemma exists_seq_of_intervalCount_eq_four_pos {m : ℕ} (hm : 3 ≤ m)
    {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hS₂ : S₂.Nonempty) (hSc₂ : (Set.univ \ S₂).Nonempty)
    (h4 : wheelIntervalCount hm S₁ = 4)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m)
        (wheelColoring hm .pos S₁) seq (wheelColoring hm .neg S₂) ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  by_cases hle : S₁.ncard + S₂.ncard ≤ m
  · exact exists_seq_of_four_intervals_card_le hm hS₁ hSc₁ hS₂ hSc₂ h4 hle hw
  · have hcompl_le : (Set.univ \ S₁).ncard + (Set.univ \ S₂).ncard ≤ m := by
      have ht₁ := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S₁ (Set.toFinite _)
      have ht₂ := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S₂ (Set.toFinite _)
      rw [univ_inter, Set.ncard_univ, Nat.card_fin] at ht₁ ht₂
      omega
    obtain ⟨seq, hseq, hlen, hw_le, huse⟩ := exists_seq_of_four_intervals_card_le hm
      hSc₁ (by rwa [show Set.univ \ (Set.univ \ S₁) = S₁ from by ext z; simp])
      hSc₂ (by rwa [show Set.univ \ (Set.univ \ S₂) = S₂ from by ext z; simp])
      (by rw [wheelIntervalCount_compl, h4]) hcompl_le hw
    have hswap := hseq.swap_colors
    rw [wheelColoring_swap, wheelColoring_swap,
      show Set.univ \ (Set.univ \ S₁) = S₁ from by ext z; simp,
      show Set.univ \ (Set.univ \ S₂) = S₂ from by ext z; simp] at hswap
    exact ⟨seq.map Prod.swap, hswap, by simpa using hlen, by simpa using hw_le,
      fun e ↦ by simpa using huse e⟩

/-- For any two colorings `P₁, P₂` of `wheelMatroid m` (`3 ≤ m`) with opposite orientations where
`P₁` has at most `4` spoke intervals, and any nonnegative weight function `w` on
`(wheelMatroid m).E`, there exists a valid symmetric exchange sequence from `P₁` to `P₂` of
length at most `m`, total weight at most `setWeight w (wheelMatroid m).E`, and using every edge at
most twice. -/
theorem exists_isExchangeSeq_wheelMatroid_of_intervalCount_le_four {m : ℕ} (hm : 3 ≤ m)
    {P₁ P₂ : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (h₁ : IsColoring (wheelMatroid m) P₁) (h₂ : IsColoring (wheelMatroid m) P₂)
    (hne : wheelOrientationOf hm h₁ ≠ wheelOrientationOf hm h₂)
    (hle4 : wheelIntervalCount hm (wheelRedSpokes m P₁) ≤ 4)
    {w : Sym2 (Option (Fin m)) → ℝ} (hw : ∀ e ∈ (wheelMatroid m).E, 0 ≤ w e) :
    ∃ seq, IsExchangeSeq (wheelMatroid m) P₁ seq P₂ ∧
      seq.length ≤ m ∧
      seqWeight w seq ≤ setWeight w (wheelMatroid m).E ∧
      ∀ e, elemUseCount seq e ≤ 2 := by
  let S₁ := wheelRedSpokes m P₁
  let S₂ := wheelRedSpokes m P₂
  have hS₁ : S₁.Nonempty := h₁.wheelRedSpokes_nonempty hm
  have hSc₁ : (Set.univ \ S₁).Nonempty := h₁.compl_wheelRedSpokes_nonempty hm
  have hS₂ : S₂.Nonempty := h₂.wheelRedSpokes_nonempty hm
  have hSc₂ : (Set.univ \ S₂).Nonempty := h₂.compl_wheelRedSpokes_nonempty hm
  have hpos_case : ∀ (A₁ A₂ : Set (Fin m)),
      A₁.Nonempty → (Set.univ \ A₁).Nonempty →
      A₂.Nonempty → (Set.univ \ A₂).Nonempty →
      wheelIntervalCount hm A₁ ≤ 4 →
      ∀ (w' : Sym2 (Option (Fin m)) → ℝ), (∀ e ∈ (wheelMatroid m).E, 0 ≤ w' e) →
      ∃ seq, IsExchangeSeq (wheelMatroid m)
          (wheelColoring hm .pos A₁) seq (wheelColoring hm .neg A₂) ∧
        seq.length ≤ m ∧
        seqWeight w' seq ≤ setWeight w' (wheelMatroid m).E ∧
        ∀ e, elemUseCount seq e ≤ 2 := by
    intro A₁ A₂ hA₁ hAc₁ hA₂ hAc₂ hle w' hw'
    have hge2 := two_le_wheelIntervalCount hm hA₁ hAc₁
    obtain ⟨q, hq⟩ := even_wheelIntervalCount hm A₁
    have h24 : wheelIntervalCount hm A₁ = 2 ∨ wheelIntervalCount hm A₁ = 4 := by omega
    rcases h24 with h2 | h4
    · exact exists_seq_of_intervalCount_eq_two_pos hm hA₁ hAc₁ hA₂ hAc₂ h2 hw'
    · exact exists_seq_of_intervalCount_eq_four_pos hm hA₁ hAc₁ hA₂ hAc₂ h4 hw'
  have hP₁_eq := (wheelColoring_wheelOrientationOf hm h₁).symm
  have hP₂_eq := (wheelColoring_wheelOrientationOf hm h₂).symm
  cases ho₁ : wheelOrientationOf hm h₁ <;> cases ho₂ : wheelOrientationOf hm h₂
  · exact (hne (ho₁.trans ho₂.symm)).elim
  · rw [hP₁_eq, hP₂_eq, ho₁, ho₂]
    exact hpos_case S₁ S₂ hS₁ hSc₁ hS₂ hSc₂ hle4 w hw
  · rw [hP₁_eq, hP₂_eq, ho₁, ho₂]
    let iso := graphicMatroidIso (wheelReflectIso hm)
    have hR₁_ne : (wheelRev m '' S₁).Nonempty := hS₁.image _
    have hRc₁_ne : (Set.univ \ (wheelRev m '' S₁)).Nonempty := by
      rw [← wheelRev_image_compl]; exact hSc₁.image _
    have hR₂_ne : (wheelRev m '' S₂).Nonempty := hS₂.image _
    have hRc₂_ne : (Set.univ \ (wheelRev m '' S₂)).Nonempty := by
      rw [← wheelRev_image_compl]; exact hSc₂.image _
    have hw_g : ∀ e ∈ (graphicMatroid (SimpleGraph.wheelGraph m)).E, 0 ≤ w e := by
      simpa [← wheelMatroid_def m] using hw
    obtain ⟨seq₀, hseq₀, hlen₀, hw₀, huse₀⟩ := hpos_case (wheelRev m '' S₁) (wheelRev m '' S₂)
      hR₁_ne hRc₁_ne hR₂_ne hRc₂_ne (by simpa using hle4) (isoPullbackWeight iso w)
      (by simpa [← wheelMatroid_def m] using isoPullbackWeight_nonneg iso hw_g)
    have hseq₀_g : IsExchangeSeq (graphicMatroid (SimpleGraph.wheelGraph m))
        (wheelColoring hm .pos (wheelRev m '' S₁)) seq₀
        (wheelColoring hm .neg (wheelRev m '' S₂)) :=
      wheelMatroid_def m ▸ hseq₀
    have himg₁ : (iso.image (wheelColoring hm .pos (wheelRev m '' S₁)).1,
        iso.image (wheelColoring hm .pos (wheelRev m '' S₁)).2) = wheelColoring hm .neg S₁ := by
      rw [graphicMatroidIso_wheelReflectIso_wheelColoring, WheelOrientation.flip_pos,
        ← image_comp, show wheelRev m ∘ wheelRev m = id from funext (wheelRev_wheelRev m),
        image_id]
    have himg₂ : (iso.image (wheelColoring hm .neg (wheelRev m '' S₂)).1,
        iso.image (wheelColoring hm .neg (wheelRev m '' S₂)).2) = wheelColoring hm .pos S₂ := by
      rw [graphicMatroidIso_wheelReflectIso_wheelColoring, WheelOrientation.flip_neg,
        ← image_comp, show wheelRev m ∘ wheelRev m = id from funext (wheelRev_wheelRev m),
        image_id]
    have hmap := hseq₀_g.map_iso iso
    rw [himg₁, himg₂] at hmap
    refine ⟨isoMapSeq iso seq₀, hmap, (hseq₀_g.length_isoMapSeq iso).trans_le hlen₀, ?_,
      hseq₀_g.elemUseCount_isoMapSeq_le iso huse₀⟩
    rw [hseq₀_g.seqWeight_isoMapSeq iso w]
    have hE_img : iso.image (graphicMatroid (SimpleGraph.wheelGraph m)).E =
        (graphicMatroid (SimpleGraph.wheelGraph m)).E := iso.image_ground
    have hw_E : setWeight w (graphicMatroid (SimpleGraph.wheelGraph m)).E =
        setWeight (isoPullbackWeight iso w) (graphicMatroid (SimpleGraph.wheelGraph m)).E := by
      conv_lhs => rw [← hE_img]
      exact setWeight_iso_image iso w Subset.rfl
    rw [wheelMatroid_def m] at hw₀ ⊢
    linarith
  · exact (hne (ho₁.trans ho₂.symm)).elim

end FourIntervalOppositeOrientation

end Papers.arxiv_2211_12750
