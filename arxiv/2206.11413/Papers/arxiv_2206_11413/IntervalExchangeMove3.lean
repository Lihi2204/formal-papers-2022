module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.IntervalExchangeMoves

/-!
# Accelerated First-Return Reduction Moves (Moves 3a and 3b)

This module proves validity and first-return correctness for Moves 3a and 3b of accelerated
first-return induction (`move3a_valid`, `move3b_valid`), using source/target flip duality for
Move 3b.

## Main results

* `Papers.arxiv_2206_11413.move3a_valid`: validity and first-return correctness for Move 3a
  (`a < R`, `cut = M - a`).
* `Papers.arxiv_2206_11413.move3b_valid`: validity and first-return correctness for Move 3b
  (`b < S`, `cut = M - b`).
-/

public section

namespace Papers.arxiv_2206_11413

/-- Validity and first-return property for Move 3a (`a < R`, `cut = M - a`). -/
theorem move3a_valid {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bA : WeightedBand}
    (hbA : bA ∈ bands) (hsA : bA.srcStart + bA.len = M)
    (huniqA : ∀ b ∈ bands, b.srcStart + b.len = M → b = bA)
    (ha_lt_R : bA.len < M - (bA.tgtStart + bA.len)) :
    let cut := M - bA.len
    let newBands := move3aBands bands M cut bA.tgtStart bA.weight
    IsValidWeightedIET cut newBands ∧ IsFirstReturn bands newBands cut := by
  intro cut newBands
  have ha_pos := hv.len_pos bA hbA
  have hwA_pos := hv.weight_pos bA hbA
  have hother_src : ∀ b ∈ bands, b.srcStart + b.len ≠ M → b.srcStart + b.len ≤ cut := by
    intro b hb hne
    have hbne : b ≠ bA := fun h => hne (h ▸ hsA)
    have hpos := hv.len_pos b hb
    have hsle := hv.src_le b hb
    by_contra hgt; push Not at hgt
    exact hv.src_disjoint_mem hb hbA hbne (x := b.srcStart + b.len - 1)
      ⟨(WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩⟩
  have hother_tgt_disj : ∀ b ∈ bands, b.srcStart + b.len ≠ M →
      b.tgtStart + b.len ≤ bA.tgtStart ∨ bA.tgtStart + bA.len ≤ b.tgtStart := by
    intro b hb hne
    have hbne : b ≠ bA := fun h => hne (h ▸ hsA)
    have hpos := hv.len_pos b hb
    by_contra hnot; push Not at hnot
    exact hv.tgt_disjoint_mem hb hbA hbne (y := max b.tgtStart bA.tgtStart)
      ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
       (WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩⟩
  have hv' : IsValidWeightedIET cut newBands := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · simp [hcs] at hcb
      · simp only [hcs, ↓reduceIte] at hcb
        by_cases h1 : c.tgtStart + c.len ≤ cut
        · simp only [h1, ↓reduceIte, List.mem_singleton] at hcb; rcases hcb with rfl
          exact hv.len_pos b hc
        · simp only [h1, ↓reduceIte] at hcb
          by_cases h2 : cut ≤ c.tgtStart
          · simp only [h2, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact hv.len_pos c hc
          · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcb
            rcases hcb with rfl | rfl <;> dsimp <;> omega
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · simp [hcs] at hcb
      · simp only [hcs, ↓reduceIte] at hcb
        have hwp := hv.weight_pos c hc
        by_cases h1 : c.tgtStart + c.len ≤ cut
        · simp only [h1, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact hwp
        · simp only [h1, ↓reduceIte] at hcb
          by_cases h2 : cut ≤ c.tgtStart
          · simp only [h2, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; dsimp; omega
          · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcb
            rcases hcb with rfl | rfl <;> dsimp <;> omega
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · simp [hcs] at hcb
      · have hs := hother_src c hc hcs
        simp only [hcs, ↓reduceIte] at hcb
        by_cases h1 : c.tgtStart + c.len ≤ cut
        · simp only [h1, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact hs
        · simp only [h1, ↓reduceIte] at hcb
          by_cases h2 : cut ≤ c.tgtStart
          · simp only [h2, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact hs
          · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcb
            rcases hcb with rfl | rfl <;> dsimp <;> omega
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := List.mem_flatMap.mp hb
      by_cases hcs : c.srcStart + c.len = M
      · simp [hcs] at hcb
      · have htle := hv.tgt_le c hc
        simp only [hcs, ↓reduceIte] at hcb
        by_cases h1 : c.tgtStart + c.len ≤ cut
        · simp only [h1, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; exact h1
        · simp only [h1, ↓reduceIte] at hcb
          by_cases h2 : cut ≤ c.tgtStart
          · simp only [h2, ↓reduceIte, List.mem_singleton] at hcb; subst hcb; dsimp; omega
          · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcb
            rcases hcb with rfl | rfl <;> dsimp <;> omega
    · intro x hx
      apply existsUnique_fin_of_cover_disjoint (fun b => b.inSrc x)
      · obtain ⟨j, hj, _⟩ := hv.src_part x (by omega)
        have hj' := (WeightedBand.inSrc_iff _ _).mp hj
        simp only [Fin.getElem_fin] at hj'
        have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
          intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
        by_cases h1 : bands[j.1].tgtStart + bands[j.1].len ≤ cut
        · exact ⟨bands[j.1],
            List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1]⟩, hj⟩
        · by_cases h2 : cut ≤ bands[j.1].tgtStart
          · let bj' : WeightedBand :=
              WeightedBand.mk bands[j.1].srcStart
                (bands[j.1].tgtStart - cut + bA.tgtStart)
                bands[j.1].len (bands[j.1].weight + bA.weight)
            refine ⟨bj', List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2,
              by simp [hjs, h1, h2, bj']⟩, ?_⟩
            exact (WeightedBand.inSrc_iff _ _).mpr hj'
          · by_cases hside : x < bands[j.1].srcStart + (cut - bands[j.1].tgtStart)
            · let bL : WeightedBand :=
                WeightedBand.mk bands[j.1].srcStart bands[j.1].tgtStart
                  (cut - bands[j.1].tgtStart) bands[j.1].weight
              refine ⟨bL, List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2,
                by simp [hjs, h1, h2, bL]⟩, ?_⟩
              exact (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, hside⟩
            · let bR : WeightedBand :=
                { srcStart := bands[j.1].srcStart + (cut - bands[j.1].tgtStart),
                  tgtStart := bA.tgtStart,
                  len := bands[j.1].tgtStart + bands[j.1].len - cut,
                  weight := bands[j.1].weight + bA.weight }
              refine ⟨bR, List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2,
                by simp [hjs, h1, h2, bR]⟩, ?_⟩
              exact (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bR]; omega, by dsimp [bR]; omega⟩
      · simp only [newBands, move3aBands_eq_flatMap]
        apply flatMap_disjoint bands _ (fun (b : WeightedBand) => b.inSrc x)
        · intro c _ p q' hpq ⟨h1, h2⟩
          have hp := p.isLt
          have hq := q'.isLt
          by_cases hcs : c.srcStart + c.len = M
          · simp only [hcs, ↓reduceIte, List.length_nil] at hp; omega
          · by_cases hc1 : c.tgtStart + c.len ≤ cut
            · simp only [hcs, hc1, ↓reduceIte, List.length_singleton] at hp hq
              exact absurd (Fin.ext (by omega)) hpq
            · by_cases hc2 : cut ≤ c.tgtStart
              · simp only [hcs, hc1, hc2, ↓reduceIte, List.length_singleton] at hp hq
                exact absurd (Fin.ext (by omega)) hpq
              · simp only [hcs, hc1, hc2, ↓reduceIte, List.length_cons, List.length_nil] at hp hq
                have hne : p.1 ≠ q'.1 := fun h => hpq (Fin.ext h)
                rw [WeightedBand.inSrc_iff] at h1 h2
                simp only [Fin.getElem_fin, hcs, hc1, hc2, ↓reduceIte] at h1 h2
                rcases (by omega : p.1 = 0 ∧ q'.1 = 1 ∨ p.1 = 1 ∧ q'.1 = 0) with
                  ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
                · simp only [hp0, hq1, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
                  omega
                · simp only [hp1, hq0, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
                  omega
        · intro p q' hpq b₁ hb₁ b₂ hb₂ ⟨h1, h2⟩
          have hsub : ∀ (c b : WeightedBand),
              b ∈ (if c.srcStart + c.len = M then []
                else if c.tgtStart + c.len ≤ cut then [c]
                else if cut ≤ c.tgtStart then
                  [WeightedBand.mk c.srcStart (c.tgtStart - cut + bA.tgtStart)
                    c.len (c.weight + bA.weight)]
                else
                  [WeightedBand.mk c.srcStart c.tgtStart (cut - c.tgtStart) c.weight,
                   WeightedBand.mk (c.srcStart + (cut - c.tgtStart)) bA.tgtStart
                     (c.tgtStart + c.len - cut) (c.weight + bA.weight)]) →
              b.inSrc x → c.inSrc x := by
            intro c b hb hbx
            have hbx' := (WeightedBand.inSrc_iff _ _).mp hbx
            by_cases hcs : c.srcStart + c.len = M
            · simp [hcs] at hb
            · simp only [hcs, ↓reduceIte] at hb
              by_cases hc1 : c.tgtStart + c.len ≤ cut
              · simp only [hc1, ↓reduceIte, List.mem_singleton] at hb; subst hb; exact hbx
              · simp only [hc1, ↓reduceIte] at hb
                by_cases hc2 : cut ≤ c.tgtStart
                · simp only [hc2, ↓reduceIte, List.mem_singleton] at hb; subst hb
                  exact (WeightedBand.inSrc_iff _ _).mpr hbx'
                · simp only [hc2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl <;>
                    exact (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp at hbx'; omega,
                      by dsimp at hbx'; omega⟩
          exact hv.src_disjoint hpq ⟨hsub _ b₁ hb₁ h1, hsub _ b₂ hb₂ h2⟩
    · intro y hy
      apply existsUnique_fin_of_cover_disjoint (fun b => b.inTgt y)
      · by_cases hyA : bA.inTgt y
        · have hyA' := (WeightedBand.inTgt_iff _ _).mp hyA
          obtain ⟨j, hj, _⟩ := hv.tgt_part (y - bA.tgtStart + cut) (by omega)
          have hj' := (WeightedBand.inTgt_iff _ _).mp hj
          simp only [Fin.getElem_fin] at hj'
          have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
            intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
          have h1 : ¬ (bands[j.1].tgtStart + bands[j.1].len ≤ cut) := by omega
          by_cases h2 : cut ≤ bands[j.1].tgtStart
          · let bj' : WeightedBand :=
              WeightedBand.mk bands[j.1].srcStart
                (bands[j.1].tgtStart - cut + bA.tgtStart)
                bands[j.1].len (bands[j.1].weight + bA.weight)
            refine ⟨bj', List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2,
              by simp [hjs, h1, h2, bj']⟩, ?_⟩
            exact (WeightedBand.inTgt_iff _ _).mpr ⟨by dsimp [bj']; omega, by dsimp [bj']; omega⟩
          · let bR : WeightedBand :=
              { srcStart := bands[j.1].srcStart + (cut - bands[j.1].tgtStart),
                tgtStart := bA.tgtStart,
                len := bands[j.1].tgtStart + bands[j.1].len - cut,
                weight := bands[j.1].weight + bA.weight }
            refine ⟨bR, List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2,
              by simp [hjs, h1, h2, bR]⟩, ?_⟩
            exact (WeightedBand.inTgt_iff _ _).mpr ⟨by dsimp [bR]; omega, by dsimp [bR]; omega⟩
        · obtain ⟨j, hj, _⟩ := hv.tgt_part y (by omega)
          have hj' := (WeightedBand.inTgt_iff _ _).mp hj
          simp only [Fin.getElem_fin] at hj'
          have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
            intro h; have := huniqA _ (List.getElem_mem j.2) h
            rw [this] at hj'; exact hyA ((WeightedBand.inTgt_iff _ _).mpr hj')
          by_cases h1 : bands[j.1].tgtStart + bands[j.1].len ≤ cut
          · exact ⟨bands[j.1],
              List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1]⟩, hj⟩
          · have h2 : ¬ (cut ≤ bands[j.1].tgtStart) := by omega
            let bL : WeightedBand :=
              WeightedBand.mk bands[j.1].srcStart bands[j.1].tgtStart
                (cut - bands[j.1].tgtStart) bands[j.1].weight
            refine ⟨bL, List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2,
              by simp [hjs, h1, h2, bL]⟩, ?_⟩
            exact (WeightedBand.inTgt_iff _ _).mpr ⟨by dsimp [bL]; omega, by dsimp [bL]; omega⟩
      · simp only [newBands, move3aBands_eq_flatMap]
        apply flatMap_disjoint bands _ (fun (b : WeightedBand) => b.inTgt y)
        · intro c hc p q' hpq ⟨h1, h2⟩
          have hp := p.isLt
          have hq := q'.isLt
          by_cases hcs : c.srcStart + c.len = M
          · simp only [hcs, ↓reduceIte, List.length_nil] at hp; omega
          · have hdisjA := hother_tgt_disj c hc hcs
            have htle := hv.tgt_le c hc
            by_cases hc1 : c.tgtStart + c.len ≤ cut
            · simp only [hcs, hc1, ↓reduceIte, List.length_singleton] at hp hq
              exact absurd (Fin.ext (by omega)) hpq
            · by_cases hc2 : cut ≤ c.tgtStart
              · simp only [hcs, hc1, hc2, ↓reduceIte, List.length_singleton] at hp hq
                exact absurd (Fin.ext (by omega)) hpq
              · simp only [hcs, hc1, hc2, ↓reduceIte, List.length_cons, List.length_nil] at hp hq
                have hne : p.1 ≠ q'.1 := fun h => hpq (Fin.ext h)
                rw [WeightedBand.inTgt_iff] at h1 h2
                simp only [Fin.getElem_fin, hcs, hc1, hc2, ↓reduceIte] at h1 h2
                rcases (by omega : p.1 = 0 ∧ q'.1 = 1 ∨ p.1 = 1 ∧ q'.1 = 0) with
                  ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
                · simp only [hp0, hq1, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
                  omega
                · simp only [hp1, hq0, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
                  omega
        · intro p q' hpq b₁ hb₁ b₂ hb₂ ⟨h1, h2⟩
          have hcls : ∀ (idx : Fin bands.length) (b : WeightedBand),
              b ∈ (if bands[idx].srcStart + bands[idx].len = M then []
                else if bands[idx].tgtStart + bands[idx].len ≤ cut then [bands[idx]]
                else if cut ≤ bands[idx].tgtStart then
                  [WeightedBand.mk bands[idx].srcStart
                    (bands[idx].tgtStart - cut + bA.tgtStart)
                    bands[idx].len (bands[idx].weight + bA.weight)]
                else
                  [WeightedBand.mk bands[idx].srcStart bands[idx].tgtStart
                    (cut - bands[idx].tgtStart) bands[idx].weight,
                  { srcStart := bands[idx].srcStart + (cut - bands[idx].tgtStart),
                    tgtStart := bA.tgtStart,
                    len := bands[idx].tgtStart + bands[idx].len - cut,
                    weight := bands[idx].weight + bA.weight }]) →
              b.inTgt y →
              (¬ bA.inTgt y ∧ bands[idx].inTgt y) ∨
              (bA.inTgt y ∧ bands[idx].inTgt (y - bA.tgtStart + cut)) := by
            intro idx b hb hby
            have hby' := (WeightedBand.inTgt_iff _ _).mp hby
            by_cases hcs : bands[idx].srcStart + bands[idx].len = M
            · simp only [hcs, ↓reduceIte, List.not_mem_nil] at hb
            · have hdisjA := hother_tgt_disj _ (List.getElem_mem idx.2) hcs
              have htle := hv.tgt_le _ (List.getElem_mem idx.2)
              simp only [hcs, ↓reduceIte] at hb
              by_cases hc1 : bands[idx].tgtStart + bands[idx].len ≤ cut
              · simp only [hc1, ↓reduceIte, List.mem_singleton] at hb; subst hb
                simp only [Fin.getElem_fin] at hby'
                exact Or.inl ⟨fun h => by have := (WeightedBand.inTgt_iff _ _).mp h; omega, hby⟩
              · simp only [hc1, ↓reduceIte] at hb
                by_cases hc2 : cut ≤ bands[idx].tgtStart
                · simp only [hc2, ↓reduceIte, List.mem_singleton] at hb; subst hb; dsimp at hby'
                  simp only [Fin.getElem_fin] at hby' hc2
                  exact Or.inr ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
                    (WeightedBand.inTgt_iff _ _).mpr ⟨by simp only [Fin.getElem_fin]; omega,
                      by simp only [Fin.getElem_fin]; omega⟩⟩
                · simp only [hc2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl <;> dsimp at hby' <;>
                    simp only [Fin.getElem_fin] at hby' hc1 hc2
                  · exact Or.inl ⟨fun h => by have := (WeightedBand.inTgt_iff _ _).mp h; omega,
                      (WeightedBand.inTgt_iff _ _).mpr ⟨by simp only [Fin.getElem_fin]; omega,
                        by simp only [Fin.getElem_fin]; omega⟩⟩
                  · exact Or.inr ⟨(WeightedBand.inTgt_iff _ _).mpr ⟨by omega, by omega⟩,
                      (WeightedBand.inTgt_iff _ _).mpr ⟨by simp only [Fin.getElem_fin]; omega,
                        by simp only [Fin.getElem_fin]; omega⟩⟩
          rcases hcls p b₁ hb₁ h1 with ⟨hp1, hpt⟩ | ⟨hp1, hpt⟩ <;>
            rcases hcls q' b₂ hb₂ h2 with ⟨hq1, hqt⟩ | ⟨hq1, hqt⟩
          · exact hv.tgt_disjoint hpq ⟨hpt, hqt⟩
          · exact hp1 hq1
          · exact hq1 hp1
          · exact hv.tgt_disjoint hpq ⟨hpt, hqt⟩
  have hfr : IsFirstReturn bands newBands cut := by
    rw [isFirstReturn_iff]
    intro y hy
    obtain ⟨j, hj, _⟩ := hv.src_part y (by omega)
    have hj' := (WeightedBand.inSrc_iff _ _).mp hj
    simp only [Fin.getElem_fin] at hj'
    have hjs : bands[j.1].srcStart + bands[j.1].len ≠ M := by
      intro h; have := huniqA _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
    set z := y - bands[j.1].srcStart + bands[j.1].tgtStart
    have htl := hv.tgt_le _ (List.getElem_mem j.2)
    by_cases hz : z < cut
    · by_cases h1 : bands[j.1].tgtStart + bands[j.1].len ≤ cut
      · have hmem : bands[j.1] ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1]⟩
        refine ⟨1, le_refl 1, ?_⟩
        rw [weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hj]
      · have h2 : ¬ (cut ≤ bands[j.1].tgtStart) := by omega
        let bL : WeightedBand :=
          WeightedBand.mk bands[j.1].srcStart bands[j.1].tgtStart
            (cut - bands[j.1].tgtStart) bands[j.1].weight
        have hmem : bL ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1, h2, bL]⟩
        have hkin : bL.inSrc y :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bL]; omega⟩
        refine ⟨1, le_refl 1, ?_⟩
        rw [weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hkin]
    · have h1 : ¬ (bands[j.1].tgtStart + bands[j.1].len ≤ cut) := by omega
      have hzin : bA.inSrc z := (WeightedBand.inSrc_iff _ _).mpr ⟨by omega, by omega⟩
      refine ⟨2, by omega, ?_⟩
      rw [weightedSteps_succ, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj]
      dsimp only
      rw [weightedSteps_one, weightedStep_eq_of_mem_band hv hbA hzin]
      by_cases h2 : cut ≤ bands[j.1].tgtStart
      · let bj' : WeightedBand :=
          WeightedBand.mk bands[j.1].srcStart
            (bands[j.1].tgtStart - cut + bA.tgtStart)
            bands[j.1].len (bands[j.1].weight + bA.weight)
        have hmem : bj' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1, h2, bj']⟩
        have hkin : bj'.inSrc y := (WeightedBand.inSrc_iff _ _).mpr hj'
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
        exact Prod.ext (by dsimp only [bj', z]; omega) rfl
      · let bR : WeightedBand :=
          { srcStart := bands[j.1].srcStart + (cut - bands[j.1].tgtStart),
            tgtStart := bA.tgtStart,
            len := bands[j.1].tgtStart + bands[j.1].len - cut,
            weight := bands[j.1].weight + bA.weight }
        have hmem : bR ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjs, h1, h2, bR]⟩
        have hkin : bR.inSrc y :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bR]; omega, by dsimp [bR]; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
        exact Prod.ext (by dsimp only [bR, z]; omega) rfl
  exact ⟨hv', hfr⟩

/-- Duality identity: `move3bBands` is the source/target flip of `move3aBands`. -/
theorem move3bBands_eq_flip_move3a (bands : List WeightedBand) (M cut sB wB : ℕ) :
    move3bBands bands M cut sB wB =
      (move3aBands (bands.map WeightedBand.flip) M cut sB wB).map WeightedBand.flip := by
  induction bands with
  | nil => rfl
  | cons c cs ih =>
    simp only [move3bBands_eq_flatMap, move3aBands_eq_flatMap, List.map_cons, List.flatMap_cons,
      List.map_append] at ih ⊢
    rw [← ih]
    congr 1
    simp only [WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart, WeightedBand.flip_len]
    split_ifs <;> simp [WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart,
      WeightedBand.flip_len, WeightedBand.flip_weight, WeightedBand.ext_iff]

/-- Validity and first-return property for Move 3b (`b < S`, `cut = M - b`), proved by duality
with Move 3a. -/
theorem move3b_valid {M : ℕ} {bands : List WeightedBand}
    (hv : IsValidWeightedIET M bands) {bB : WeightedBand}
    (hbB : bB ∈ bands) (htB : bB.tgtStart + bB.len = M)
    (huniqB : ∀ b ∈ bands, b.tgtStart + b.len = M → b = bB)
    (hb_lt_S : bB.len < M - (bB.srcStart + bB.len)) :
    let cut := M - bB.len
    let newBands := move3bBands bands M cut bB.srcStart bB.weight
    IsValidWeightedIET cut newBands ∧ IsFirstReturn bands newBands cut := by
  intro cut newBands
  have h3a := move3a_valid hv.flip (bA := bB.flip)
    (List.mem_map.mpr ⟨bB, hbB, rfl⟩) (by simp [htB])
    (fun b hb hbe => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      simp only [WeightedBand.flip_srcStart, WeightedBand.flip_len] at hbe
      exact congrArg WeightedBand.flip (huniqB c hc hbe))
    (by simp [hb_lt_S])
  have hv' : IsValidWeightedIET cut newBands := by
    change IsValidWeightedIET cut (move3bBands bands M cut bB.srcStart bB.weight)
    rw [move3bBands_eq_flip_move3a]
    simpa [WeightedBand.flip_srcStart, WeightedBand.flip_tgtStart, WeightedBand.flip_len,
      WeightedBand.flip_weight] using h3a.1.flip
  have hfr : IsFirstReturn bands newBands cut := by
    rw [isFirstReturn_iff]
    intro y hy
    by_cases hyB : bB.inSrc y
    · have hyB' := (WeightedBand.inSrc_iff _ _).mp hyB
      set z := y - bB.srcStart + cut
      have hz_lt : z < M := by omega
      obtain ⟨j, hj, _⟩ := hv.src_part z hz_lt
      have hj' := (WeightedBand.inSrc_iff _ _).mp hj
      simp only [Fin.getElem_fin] at hj'
      have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
        intro h; have := huniqB _ (List.getElem_mem j.2) h; rw [this] at hj'; omega
      have h1 : ¬ (bands[j.1].srcStart + bands[j.1].len ≤ cut) := by omega
      refine ⟨2, by omega, ?_⟩
      rw [weightedSteps_succ, weightedStep_eq_of_mem_band hv hbB hyB]
      dsimp only
      have hz_eq : y - bB.srcStart + bB.tgtStart = z := by omega
      rw [hz_eq, weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj]
      by_cases h2 : cut ≤ bands[j.1].srcStart
      · let bj' : WeightedBand :=
          WeightedBand.mk (bands[j.1].srcStart - cut + bB.srcStart)
            bands[j.1].tgtStart bands[j.1].len (bands[j.1].weight + bB.weight)
        have hmem : bj' ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1, h2, bj']⟩
        have hkin : bj'.inSrc y :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bj']; omega, by dsimp [bj']; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
        exact Prod.ext (by dsimp only [bj', z]; omega) (by dsimp only [bj', z]; omega)
      · let bR : WeightedBand :=
          { srcStart := bB.srcStart,
            tgtStart := bands[j.1].tgtStart + (cut - bands[j.1].srcStart),
            len := bands[j.1].srcStart + bands[j.1].len - cut,
            weight := bands[j.1].weight + bB.weight }
        have hmem : bR ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1, h2, bR]⟩
        have hkin : bR.inSrc y :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨by dsimp [bR]; omega, by dsimp [bR]; omega⟩
        rw [weightedStep_eq_of_mem_band hv' hmem hkin]
        exact Prod.ext (by dsimp only [bR, z]; omega) (by dsimp only [bR, z]; omega)
    · obtain ⟨j, hj, _⟩ := hv.src_part y (by omega)
      have hj' := (WeightedBand.inSrc_iff _ _).mp hj
      simp only [Fin.getElem_fin] at hj'
      have hjt : bands[j.1].tgtStart + bands[j.1].len ≠ M := by
        intro h; have := huniqB _ (List.getElem_mem j.2) h
        rw [this] at hj'; exact hyB ((WeightedBand.inSrc_iff _ _).mpr hj')
      by_cases h1 : bands[j.1].srcStart + bands[j.1].len ≤ cut
      · have hmem : bands[j.1] ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1]⟩
        refine ⟨1, le_refl 1, ?_⟩
        rw [weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hj]
      · have h2 : ¬ (cut ≤ bands[j.1].srcStart) := by omega
        let bL : WeightedBand :=
          WeightedBand.mk bands[j.1].srcStart bands[j.1].tgtStart
            (cut - bands[j.1].srcStart) bands[j.1].weight
        have hmem : bL ∈ newBands :=
          List.mem_flatMap.mpr ⟨bands[j.1], List.getElem_mem j.2, by simp [hjt, h1, h2, bL]⟩
        have hkin : bL.inSrc y :=
          (WeightedBand.inSrc_iff _ _).mpr ⟨hj'.1, by dsimp [bL]; omega⟩
        refine ⟨1, le_refl 1, ?_⟩
        rw [weightedSteps_one, weightedStep_eq_of_mem_band hv (List.getElem_mem j.2) hj,
          weightedStep_eq_of_mem_band hv' hmem hkin]
  exact ⟨hv', hfr⟩

end Papers.arxiv_2206_11413
