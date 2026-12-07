module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (v2),
   https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05411.VariationalBound

/-!
# Spacing-Based Lower Bound (Lemmas 1–2) for `arxiv-2204.05411`

Formalizes Section 4 (overestimation of finite Pareto approximations), 2D Pareto frontier
ordering and `maxSpacingShift` properties, and Appendix D Lemmas 1–2 (including strict
non-dominated, bounding-box, and constrained MOO containment) for `arXiv:2204.05411v2`, under
standard Lean axioms.

## Main declarations

- Section 4 (L387): `unconstrainedNonDomRegion_subset_of_subset`,
  `pf2esIntegrand_le_of_subset_front`.
- 2D Frontier Ordering & `maxSpacingShift`: `exists_strictOrdered_enum_of_isParetoFront2`,
  `maxSpacingShift_spec_of_isParetoFront2`, `sortedCoords_shiftFront`,
  `maxSpacingShift_shiftFront`.
- Appendix D Lemma 1 (L924–926): `lemma1_exists_two_dominated_by_shift`.
- Appendix D Lemma 2 (L934–937): `lemma2_shifted_nonDom_subset_exact`,
  `lemma2_shifted_nonDom_subset_strictNonDom`, `lemma2_box_subset_exact`,
  `lemma2_feasibleNonDom_subset_exact`.

## Source correspondence

Formalized from `sample_paper.tex` (`arXiv:2204.05411v2`):
- Section 4 (L387–392), Appendix D Lemma 1 (L924–926), Lemma 2 (, L934–937),
  and the CMOO extension remark (L955).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05411

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### Section 4 (L387): Overestimation of Unshifted Finite Pareto Approximations -/

section FiniteOverestimation

/-- A finite sub-frontier `Ftilde ⊆ F` yields a larger non-dominated region
`A(F) ⊆ A(Ftilde)` (Section 4, L387). -/
theorem unconstrainedNonDomRegion_subset_of_subset {M : ℕ} {Ftilde F : Set (Fin M → ℝ)}
    (hsub : Ftilde ⊆ F) :
    unconstrainedNonDomRegion F ⊆ unconstrainedNonDomRegion Ftilde :=
  unconstrainedNonDomRegion_anti hsub

/-- Overestimation of the pointwise $\{\text{PF}\}^2$ES integrand for unshifted sub-frontiers
`Ftilde ⊆ F` (Section 4, L387): `pf2esIntegrand (ν.real (A F)) ≤ pf2esIntegrand (ν.real (A Ftilde))`
whenever `ν` is a probability measure with `ν.real (A Ftilde) < 1`. -/
theorem pf2esIntegrand_le_of_subset_front {M : ℕ} {ν : Measure (Fin M → ℝ)}
    [IsProbabilityMeasure ν] {Ftilde F : Set (Fin M → ℝ)} (hsub : Ftilde ⊆ F)
    (hlt : ν.real (unconstrainedNonDomRegion Ftilde) < 1) :
    pf2esIntegrand (ν.real (unconstrainedNonDomRegion F)) ≤
      pf2esIntegrand (ν.real (unconstrainedNonDomRegion Ftilde)) :=
  pf2esIntegrand_mono measureReal_nonneg hlt
    (measureReal_mono (unconstrainedNonDomRegion_subset_of_subset hsub))

end FiniteOverestimation

/-! ### 2D Pareto Frontier Ordering & `maxSpacingShift` Characterization -/

section FrontierOrdering2D

private lemma strictAnti_second_of_isParetoFront2 {F : Set (Fin 2 → ℝ)} (hF : IsParetoFront F)
    {x y : Fin 2 → ℝ} (hx : x ∈ F) (hy : y ∈ F) (h0 : x 0 < y 0) : y 1 < x 1 := by
  by_contra hle
  have hyx1 : x 1 ≤ y 1 := not_lt.mp hle
  have hle_xy : x ≤ y := fun k ↦ by
    fin_cases k
    · exact h0.le
    · exact hyx1
  have hne : x ≠ y := fun h ↦ (by rw [h] at h0; exact lt_irrefl _ h0)
  exact (isParetoFront_iff.mp hF) x hx y hy (lt_of_le_of_ne hle_xy hne)

private lemma coord0_injOn_of_isParetoFront2 {F : Set (Fin 2 → ℝ)} (hF : IsParetoFront F) :
    Set.InjOn (fun f : Fin 2 → ℝ ↦ f 0) F := by
  intro x hx y hy h0
  rcases lt_trichotomy (x 1) (y 1) with h1 | h1 | h1
  · have hlt : x < y := by
      refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> [exact h0.le; exact h1.le]) ?_
      intro heq; rw [heq] at h1; exact lt_irrefl _ h1
    exact absurd hlt ((isParetoFront_iff.mp hF) x hx y hy)
  · ext k; fin_cases k <;> assumption
  · have hlt : y < x := by
      refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> [exact h0.symm.le; exact h1.le]) ?_
      intro heq; rw [heq] at h1; exact lt_irrefl _ h1
    exact absurd hlt ((isParetoFront_iff.mp hF) y hy x hx)

private lemma coord1_injOn_of_isParetoFront2 {F : Set (Fin 2 → ℝ)} (hF : IsParetoFront F) :
    Set.InjOn (fun f : Fin 2 → ℝ ↦ f 1) F := by
  intro x hx y hy h1
  rcases lt_trichotomy (x 0) (y 0) with h0 | h0 | h0
  · have hlt : x < y := by
      refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> [exact h0.le; exact h1.le]) ?_
      intro heq; rw [heq] at h0; exact lt_irrefl _ h0
    exact absurd hlt ((isParetoFront_iff.mp hF) x hx y hy)
  · ext k; fin_cases k <;> assumption
  · have hlt : y < x := by
      refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> [exact h0.le; exact h1.symm.le]) ?_
      intro heq; rw [heq] at h0; exact lt_irrefl _ h0
    exact absurd hlt ((isParetoFront_iff.mp hF) y hy x hx)

private lemma sortedCoords_eq_image_sort (F : Finset (Fin 2 → ℝ)) (k : Fin 2)
    (hinj : Set.InjOn (fun f : Fin 2 → ℝ ↦ f k) (F : Set (Fin 2 → ℝ))) :
    sortedCoords F k = (let := Classical.decEq ℝ; (F.image (fun f ↦ f k)).sort (· ≤ ·)) := by
  classical
  rw [sortedCoords_def]
  have heq_val : F.val.map (fun f ↦ f k) = (F.image (fun f ↦ f k)).val := by
    symm
    exact Finset.image_val_of_injOn hinj
  rw [heq_val]
  rfl

/-- Given a finite 2D Pareto frontier `F : Finset (Fin 2 → ℝ)`, its `0`-th and `1`-st coordinate
lists `sortedCoords F 0` and `sortedCoords F 1` are strictly increasing (`List.SortedLT`), and
there is an enumeration `p : Fin F.card → (Fin 2 → ℝ)` with `Set.range p = F`,
`p i 0 < p j 0 ∧ p j 1 < p i 1` whenever `i < j`,
`sortedCoords F 0 = List.ofFn (fun i ↦ p i 0)`, and
`sortedCoords F 1 = List.ofFn (fun i ↦ p ⟨F.card - 1 - i.1, _⟩ 1)`. -/
theorem exists_strictOrdered_enum_of_isParetoFront2 (F : Finset (Fin 2 → ℝ))
    (hF : IsParetoFront (F : Set (Fin 2 → ℝ))) :
    (sortedCoords F 0).SortedLT ∧
    (sortedCoords F 1).SortedLT ∧
    ∃ p : Fin F.card → (Fin 2 → ℝ),
      Set.range p = (F : Set (Fin 2 → ℝ)) ∧
      (∀ {i j : Fin F.card}, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1) ∧
      sortedCoords F 0 = List.ofFn (fun i ↦ p i 0) ∧
      sortedCoords F 1 =
        List.ofFn (fun i : Fin F.card ↦ p ⟨F.card - 1 - i.1, by omega⟩ 1) := by
  classical
  have hinj0 : Set.InjOn (fun f : Fin 2 → ℝ ↦ f 0) (F : Set (Fin 2 → ℝ)) :=
    coord0_injOn_of_isParetoFront2 hF
  have hinj1 : Set.InjOn (fun f : Fin 2 → ℝ ↦ f 1) (F : Set (Fin 2 → ℝ)) :=
    coord1_injOn_of_isParetoFront2 hF
  have hs0_eq : sortedCoords F 0 = (F.image (fun f ↦ f 0)).sort (· ≤ ·) :=
    sortedCoords_eq_image_sort F 0 hinj0
  have hs1_eq : sortedCoords F 1 = (F.image (fun f ↦ f 1)).sort (· ≤ ·) :=
    sortedCoords_eq_image_sort F 1 hinj1
  have hlt0 : (sortedCoords F 0).SortedLT := by
    rw [hs0_eq]
    exact Finset.sortedLT_sort _
  have hlt1 : (sortedCoords F 1).SortedLT := by
    rw [hs1_eq]
    exact Finset.sortedLT_sort _
  have hL0_len : (sortedCoords F 0).length = F.card := length_sortedCoords F 0
  have hL0_mem : ∀ i : Fin F.card,
      (sortedCoords F 0).get ⟨i.1, by omega⟩ ∈ F.image (fun f ↦ f 0) := by
    intro i
    have hmem : (sortedCoords F 0).get ⟨i.1, by omega⟩ ∈ (F.image (fun f ↦ f 0)).sort (· ≤ ·) :=
      hs0_eq ▸ List.get_mem (sortedCoords F 0) ⟨i.1, by omega⟩
    exact (Finset.mem_sort _).mp hmem
  let p : Fin F.card → (Fin 2 → ℝ) := fun i ↦
    Classical.choose (Finset.mem_image.mp (hL0_mem i))
  have hp_mem : ∀ i, p i ∈ F := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (hL0_mem i))).1
  have hp0 : ∀ i, p i 0 = (sortedCoords F 0).get ⟨i.1, by omega⟩ := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (hL0_mem i))).2
  have hp_mono : ∀ {i j : Fin F.card}, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1 := by
    intro i j hij
    have h0 : p i 0 < p j 0 := by
      rw [hp0 i, hp0 j]
      exact hlt0.strictMono_get hij
    exact ⟨h0, strictAnti_second_of_isParetoFront2 hF (hp_mem i) (hp_mem j) h0⟩
  have hp_inj : Function.Injective p := by
    intro i j hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd (by rw [hij]) (hp_mono h).1.ne
    · rfl
    · exact absurd (by rw [hij]) (hp_mono h).1.ne'
  have hp_range : Set.range p = (F : Set (Fin 2 → ℝ)) := by
    have himg : Finset.univ.image p = F := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact hp_mem i
      · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
    calc
      Set.range p = ((Finset.univ.image p : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by
        ext y; simp
      _ = (F : Set (Fin 2 → ℝ)) := by rw [himg]
  have hs0_ofFn : sortedCoords F 0 = List.ofFn (fun i ↦ p i 0) := by
    refine List.ext_get (by rw [hL0_len, List.length_ofFn]) fun n h1 h2 ↦ ?_
    have hn : n < F.card := by omega
    rw [List.get_ofFn]
    exact (hp0 ⟨n, hn⟩).symm
  have hs1_ofFn :
      sortedCoords F 1 =
        List.ofFn (fun i : Fin F.card ↦ p ⟨F.card - 1 - i.1, by omega⟩ 1) := by
    let l₂ : List ℝ := List.ofFn (fun i : Fin F.card ↦ p ⟨F.card - 1 - i.1, by omega⟩ 1)
    have hl₂_lt : l₂.SortedLT := by
      rw [List.sortedLT_ofFn_iff]
      intro i j hij
      have hsub : (⟨F.card - 1 - j.1, by omega⟩ : Fin F.card) <
          ⟨F.card - 1 - i.1, by omega⟩ := by
        simp only [Fin.lt_def]
        omega
      exact (hp_mono hsub).2
    refine List.SortedLT.eq_of_mem_iff hlt1 hl₂_lt fun a ↦ ?_
    rw [hs1_eq, Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hf_range : f ∈ Set.range p := by rwa [hp_range]
      rcases hf_range with ⟨j, rfl⟩
      rw [List.mem_ofFn']
      refine ⟨⟨F.card - 1 - j.1, by omega⟩, ?_⟩
      dsimp only
      have hj_eq : F.card - 1 - (F.card - 1 - j.1) = j.1 := by omega
      exact congrArg (fun j' ↦ p j' 1) (Fin.ext hj_eq)
    · intro ha
      rw [List.mem_ofFn'] at ha
      rcases ha with ⟨i, rfl⟩
      exact ⟨p ⟨F.card - 1 - i.1, by omega⟩, hp_mem _, rfl⟩
  exact ⟨hlt0, hlt1, p, hp_range, hp_mono, hs0_ofFn, hs1_ofFn⟩

/-- Strict positivity, adjacent-difference bounds, and coordinatewise supremum formulas for
`maxSpacingShift F` on a 2D Pareto frontier with `2 ≤ F.card`. -/
theorem maxSpacingShift_spec_of_isParetoFront2 (F : Finset (Fin 2 → ℝ))
    (hcard : 2 ≤ F.card)
    {p : Fin F.card → (Fin 2 → ℝ)}
    (hp_range : Set.range p = (F : Set (Fin 2 → ℝ)))
    (hp_mono : ∀ {i j : Fin F.card}, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (hs0 : sortedCoords F 0 = List.ofFn (fun i ↦ p i 0))
    (hs1 : sortedCoords F 1 =
      List.ofFn (fun i : Fin F.card ↦ p ⟨F.card - 1 - i.1, by omega⟩ 1)) :
    0 < maxSpacingShift F 0 ∧
    0 < maxSpacingShift F 1 ∧
    (∀ (i : ℕ) (hi : i + 1 < F.card),
      p ⟨i + 1, hi⟩ 0 - p ⟨i, by omega⟩ 0 ≤ maxSpacingShift F 0) ∧
    (∀ (i : ℕ) (hi : i + 1 < F.card),
      p ⟨i, by omega⟩ 1 - p ⟨i + 1, hi⟩ 1 ≤ maxSpacingShift F 1) ∧
    F.sup' (Finset.card_pos.mp (by omega)) (fun f ↦ f 0) = p ⟨F.card - 1, by omega⟩ 0 ∧
    F.sup' (Finset.card_pos.mp (by omega)) (fun f ↦ f 1) = p ⟨0, by omega⟩ 1 := by
  have hlen0 : (sortedCoords F 0).length = F.card := length_sortedCoords F 0
  have hlen1 : (sortedCoords F 1).length = F.card := length_sortedCoords F 1
  have hpos0 : 0 < (sortedCoords F 0).length - 1 := by omega
  have hpos1 : 0 < (sortedCoords F 1).length - 1 := by omega
  have h0_bound : ∀ (i : ℕ) (hi : i + 1 < F.card),
      p ⟨i + 1, hi⟩ 0 - p ⟨i, by omega⟩ 0 ≤ maxSpacingShift F 0 := by
    intro i hi
    rw [maxSpacingShift_def]
    dsimp only
    rw [dite_eq_left hpos0]
    let j : Fin ((sortedCoords F 0).length - 1) := ⟨i, by omega⟩
    have hle := Finset.le_sup'
      (fun m : Fin ((sortedCoords F 0).length - 1) ↦
        (sortedCoords F 0).get ⟨m.1 + 1, by omega⟩ -
          (sortedCoords F 0).get ⟨m.1, by omega⟩)
      (Finset.mem_univ j)
    have hget1 : (sortedCoords F 0).get ⟨i + 1, by omega⟩ = p ⟨i + 1, hi⟩ 0 := by
      simp only [List.get_eq_getElem, hs0, List.getElem_ofFn]
    have hget0 : (sortedCoords F 0).get ⟨i, by omega⟩ = p ⟨i, by omega⟩ 0 := by
      simp only [List.get_eq_getElem, hs0, List.getElem_ofFn]
    dsimp only [j] at hle
    rwa [hget1, hget0] at hle
  have h1_bound : ∀ (i : ℕ) (hi : i + 1 < F.card),
      p ⟨i, by omega⟩ 1 - p ⟨i + 1, hi⟩ 1 ≤ maxSpacingShift F 1 := by
    intro i hi
    rw [maxSpacingShift_def]
    dsimp only
    rw [dite_eq_left hpos1]
    let m : ℕ := F.card - 2 - i
    have hm : m < (sortedCoords F 1).length - 1 := by omega
    let j : Fin ((sortedCoords F 1).length - 1) := ⟨m, hm⟩
    have hle := Finset.le_sup'
      (fun r : Fin ((sortedCoords F 1).length - 1) ↦
        (sortedCoords F 1).get ⟨r.1 + 1, by omega⟩ -
          (sortedCoords F 1).get ⟨r.1, by omega⟩)
      (Finset.mem_univ j)
    have hget1 : (sortedCoords F 1).get ⟨m + 1, by omega⟩ = p ⟨i, by omega⟩ 1 := by
      simp only [List.get_eq_getElem, hs1, List.getElem_ofFn]
      exact congrArg (fun j' ↦ p j' 1) (Fin.ext (by dsimp only [m]; omega))
    have hget0 : (sortedCoords F 1).get ⟨m, by omega⟩ = p ⟨i + 1, hi⟩ 1 := by
      simp only [List.get_eq_getElem, hs1, List.getElem_ofFn]
      exact congrArg (fun j' ↦ p j' 1) (Fin.ext (by dsimp only [m]; omega))
    dsimp only [j] at hle
    rwa [hget1, hget0] at hle
  have hpos_ε0 : 0 < maxSpacingShift F 0 := by
    have hlt := (hp_mono (show (⟨0, by omega⟩ : Fin F.card) < ⟨1, by omega⟩ from by
      simp [Fin.lt_def])).1
    have hb := h0_bound 0 (by omega)
    linarith
  have hpos_ε1 : 0 < maxSpacingShift F 1 := by
    have hlt := (hp_mono (show (⟨0, by omega⟩ : Fin F.card) < ⟨1, by omega⟩ from by
      simp [Fin.lt_def])).2
    have hb := h1_bound 0 (by omega)
    linarith
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hp_mem : ∀ j : Fin F.card, p j ∈ F := fun j ↦ by
    rw [← Finset.mem_coe, ← hp_range]
    exact Set.mem_range_self j
  have hsup0 : F.sup' hne (fun f ↦ f 0) = p ⟨F.card - 1, by omega⟩ 0 := by
    refine le_antisymm ?_ (Finset.le_sup' (fun f ↦ f 0) (hp_mem ⟨F.card - 1, by omega⟩))
    refine Finset.sup'_le hne (fun f ↦ f 0) fun f hf ↦ ?_
    have hf_range : f ∈ Set.range p := by rwa [hp_range]
    rcases hf_range with ⟨j, rfl⟩
    by_cases hj : j.1 = F.card - 1
    · have hj' : j = ⟨F.card - 1, by omega⟩ := Fin.ext hj
      rw [hj']
    · have hlt : j < ⟨F.card - 1, by omega⟩ := by
        simp only [Fin.lt_def]
        omega
      exact (hp_mono hlt).1.le
  have hsup1 : F.sup' hne (fun f ↦ f 1) = p ⟨0, by omega⟩ 1 := by
    refine le_antisymm ?_ (Finset.le_sup' (fun f ↦ f 1) (hp_mem ⟨0, by omega⟩))
    refine Finset.sup'_le hne (fun f ↦ f 1) fun f hf ↦ ?_
    have hf_range : f ∈ Set.range p := by rwa [hp_range]
    rcases hf_range with ⟨j, rfl⟩
    by_cases hj : j.1 = 0
    · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj']
    · have hlt : (⟨0, by omega⟩ : Fin F.card) < j := by
        simp only [Fin.lt_def]
        omega
      exact (hp_mono hlt).2.le
  exact ⟨hpos_ε0, hpos_ε1, h0_bound, h1_bound, hsup0, hsup1⟩

/-- Shifting a finite frontier `F` by a constant vector `ε` shifts every element of
`sortedCoords F k` by `ε k`. -/
theorem sortedCoords_shiftFront {M : ℕ} (F : Finset (Fin M → ℝ)) (ε : Fin M → ℝ) (k : Fin M) :
    sortedCoords (shiftFront F ε) k = (sortedCoords F k).map (· + ε k) := by
  rw [sortedCoords_def, sortedCoords_def, shiftFront_def]
  let := Classical.decEq (Fin M → ℝ)
  have himg : (F.image (fun f ↦ f + ε)).val = F.val.map (fun f ↦ f + ε) :=
    Finset.image_val_of_injOn fun _ _ _ _ h ↦ add_right_cancel h
  have hmap : (F.image (fun f ↦ f + ε)).val.map (fun f ↦ f k) =
      (F.val.map (fun f ↦ f k)).map (· + ε k) := by
    rw [himg, Multiset.map_map, Multiset.map_map]
    rfl
  dsimp only
  rw [hmap]
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (l₁ := ((F.val.map (fun f ↦ f k)).map (· + ε k)).sort (· ≤ ·))
    (l₂ := ((F.val.map (fun f ↦ f k)).sort (· ≤ ·)).map (· + ε k)) ?_ ?_ ?_
  · exact Multiset.pairwise_sort _ _
  · exact (Multiset.pairwise_sort _ _).map _ fun _ _ h ↦ by linarith
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]

/-- Translating a finite frontier by a constant vector `ε` leaves `maxSpacingShift` invariant. -/
theorem maxSpacingShift_shiftFront {M : ℕ} (F : Finset (Fin M → ℝ)) (ε : Fin M → ℝ) :
    maxSpacingShift (shiftFront F ε) = maxSpacingShift F := by
  funext k
  rw [maxSpacingShift_def, maxSpacingShift_def]
  dsimp only
  have hL : sortedCoords (shiftFront F ε) k = (sortedCoords F k).map (· + ε k) :=
    sortedCoords_shiftFront F ε k
  have hlen : (sortedCoords (shiftFront F ε) k).length = (sortedCoords F k).length := by
    rw [hL, List.length_map]
  by_cases hpos : 0 < (sortedCoords F k).length - 1
  · have hpos' : 0 < (sortedCoords (shiftFront F ε) k).length - 1 := by omega
    rw [dite_eq_left hpos', dite_eq_left hpos]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : i.1 < (sortedCoords F k).length - 1 := by omega
      refine le_trans ?_ (Finset.le_sup' (fun j : Fin ((sortedCoords F k).length - 1) ↦
        (sortedCoords F k).get ⟨j.1 + 1, by omega⟩ - (sortedCoords F k).get ⟨j.1, by omega⟩)
        (Finset.mem_univ ⟨i.1, hi⟩))
      have h1 : (sortedCoords (shiftFront F ε) k).get ⟨i.1 + 1, by omega⟩ =
          (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ + ε k := by
        simp only [hL, List.get_eq_getElem, List.getElem_map]
      have h0 : (sortedCoords (shiftFront F ε) k).get ⟨i.1, by omega⟩ =
          (sortedCoords F k).get ⟨i.1, by omega⟩ + ε k := by
        simp only [hL, List.get_eq_getElem, List.getElem_map]
      rw [h1, h0]
      linarith
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : i.1 < (sortedCoords (shiftFront F ε) k).length - 1 := by omega
      refine le_trans ?_ (Finset.le_sup'
        (fun j : Fin ((sortedCoords (shiftFront F ε) k).length - 1) ↦
          (sortedCoords (shiftFront F ε) k).get ⟨j.1 + 1, by omega⟩ -
            (sortedCoords (shiftFront F ε) k).get ⟨j.1, by omega⟩)
        (Finset.mem_univ ⟨i.1, hi⟩))
      have h1 : (sortedCoords (shiftFront F ε) k).get ⟨i.1 + 1, by omega⟩ =
          (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ + ε k := by
        simp only [hL, List.get_eq_getElem, List.getElem_map]
      have h0 : (sortedCoords (shiftFront F ε) k).get ⟨i.1, by omega⟩ =
          (sortedCoords F k).get ⟨i.1, by omega⟩ + ε k := by
        simp only [hL, List.get_eq_getElem, List.getElem_map]
      rw [h1, h0]
      linarith
  · have hpos' : ¬ 0 < (sortedCoords (shiftFront F ε) k).length - 1 := by omega
    rw [dite_eq_right hpos', dite_eq_right hpos]

end FrontierOrdering2D

/-! ### Appendix D Lemma 1, Lemma 2, and Proposition 1 -/

section AppendixD

private lemma strict_dom_pair_of_index {Ftilde : Finset (Fin 2 → ℝ)}
    {p : Fin Ftilde.card → (Fin 2 → ℝ)}
    (hp_range : Set.range p = (Ftilde : Set (Fin 2 → ℝ)))
    (hp_mono : ∀ {i j : Fin Ftilde.card}, i < j → p i 0 < p j 0 ∧ p j 1 < p i 1)
    (h0_bound : ∀ (i : ℕ) (hi : i + 1 < Ftilde.card),
      p ⟨i + 1, hi⟩ 0 - p ⟨i, by omega⟩ 0 ≤ maxSpacingShift Ftilde 0)
    (h1_bound : ∀ (i : ℕ) (hi : i + 1 < Ftilde.card),
      p ⟨i, by omega⟩ 1 - p ⟨i + 1, hi⟩ 1 ≤ maxSpacingShift Ftilde 1)
    (hpos0 : 0 < maxSpacingShift Ftilde 0) (hpos1 : 0 < maxSpacingShift Ftilde 1)
    {y : Fin 2 → ℝ} (hy_nondom : y ∈ unconstrainedNonDomRegion (Ftilde : Set (Fin 2 → ℝ)))
    {i : ℕ} (hi : i + 1 < Ftilde.card)
    (hy_ge : p ⟨i, by omega⟩ 0 ≤ y 0) (hy_le : y 0 ≤ p ⟨i + 1, hi⟩ 0) :
    p ⟨i, by omega⟩ < y + maxSpacingShift Ftilde ∧
      p ⟨i + 1, hi⟩ < y + maxSpacingShift Ftilde := by
  have hp_mem : ∀ j : Fin Ftilde.card, p j ∈ (Ftilde : Set (Fin 2 → ℝ)) := fun j ↦ by
    rw [← hp_range]; exact Set.mem_range_self j
  rw [mem_unconstrainedNonDomRegion_iff] at hy_nondom
  have hnot_i : ¬ y ≤ p ⟨i, by omega⟩ := hy_nondom _ (hp_mem ⟨i, by omega⟩)
  have hnot_i1 : ¬ y ≤ p ⟨i + 1, hi⟩ := hy_nondom _ (hp_mem ⟨i + 1, hi⟩)
  have hy1_gt_i1 : p ⟨i + 1, hi⟩ 1 < y 1 := by
    by_contra hle
    exact hnot_i1 fun k ↦ by fin_cases k <;> [exact hy_le; exact not_lt.mp hle]
  have hy0_gt_i : p ⟨i, by omega⟩ 0 < y 0 ∨ p ⟨i, by omega⟩ 1 < y 1 := by
    by_contra hboth
    push Not at hboth
    exact hnot_i fun k ↦ by fin_cases k <;> [exact hboth.1; exact hboth.2]
  have hi_lt_i1 : (⟨i, by omega⟩ : Fin Ftilde.card) < ⟨i + 1, hi⟩ := by
    simp [Fin.lt_def]
  have hp_ord := hp_mono hi_lt_i1
  have hsp0 := h0_bound i hi
  have hsp1 := h1_bound i hi
  have hi0_lt : p ⟨i, by omega⟩ 0 < y 0 + maxSpacingShift Ftilde 0 := by linarith
  have hi1_le : p ⟨i + 1, hi⟩ 0 ≤ y 0 + maxSpacingShift Ftilde 0 := by linarith
  have hy1_gt_i : p ⟨i, by omega⟩ 1 - maxSpacingShift Ftilde 1 < y 1 := by
    rcases hy0_gt_i with h0 | h1
    · linarith
    · linarith [hp_ord.2]
  have hi0_1_lt : p ⟨i, by omega⟩ 1 < y 1 + maxSpacingShift Ftilde 1 := by linarith
  have hi1_1_lt : p ⟨i + 1, hi⟩ 1 < y 1 + maxSpacingShift Ftilde 1 := by linarith
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> [exact hi0_lt.le; exact hi0_1_lt.le]) ?_
    intro heq
    have h0 := congrArg (fun v ↦ v 0) heq
    dsimp only [Pi.add_apply] at h0
    linarith
  · refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> [exact hi1_le; exact hi1_1_lt.le]) ?_
    intro heq
    have h1 := congrArg (fun v ↦ v 1) heq
    dsimp only [Pi.add_apply] at h1
    linarith

/-- **Appendix D Lemma 1 (L924–926)**: for any finite 2D Pareto frontier `Ftilde` with
`2 ≤ Ftilde.card`, any point `y ∈ A(Ftilde)` bounded coordinatewise by the maxima of `Ftilde`
satisfies `f₁ < y + maxSpacingShift Ftilde` and `f₂ < y + maxSpacingShift Ftilde` for two distinct
points `f₁ ≠ f₂` in `Ftilde`. In particular, `∃ f* ∈ Ftilde, f* ≤ y + maxSpacingShift Ftilde`
holds and `f*` is not unique. -/
theorem lemma1_exists_two_dominated_by_shift (Ftilde : Finset (Fin 2 → ℝ))
    (hF : IsParetoFront (Ftilde : Set (Fin 2 → ℝ))) (hcard : 2 ≤ Ftilde.card)
    {y : Fin 2 → ℝ} (hy : y ∈ unconstrainedNonDomRegion (Ftilde : Set (Fin 2 → ℝ)))
    (hy_max : ∀ k : Fin 2,
      y k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun f ↦ f k)) :
    (∃ f₁ ∈ Ftilde, ∃ f₂ ∈ Ftilde, f₁ ≠ f₂ ∧
      f₁ < y + maxSpacingShift Ftilde ∧ f₂ < y + maxSpacingShift Ftilde) ∧
    (∃ fstar ∈ Ftilde, fstar ≤ y + maxSpacingShift Ftilde) ∧
    ¬ (∃! fstar : Fin 2 → ℝ, fstar ∈ Ftilde ∧ fstar ≤ y + maxSpacingShift Ftilde) := by
  rcases exists_strictOrdered_enum_of_isParetoFront2 Ftilde hF with
    ⟨_, _, p, hp_range, hp_mono, hs0, hs1⟩
  rcases maxSpacingShift_spec_of_isParetoFront2 Ftilde hcard hp_range hp_mono hs0 hs1 with
    ⟨hpos0, hpos1, h0_bound, h1_bound, hsup0, hsup1⟩
  have hp_mem : ∀ j : Fin Ftilde.card, p j ∈ Ftilde := fun j ↦ by
    rw [← Finset.mem_coe, ← hp_range]
    exact Set.mem_range_self j
  have hp_inj : Function.Injective p := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd (by rw [hab]) (hp_mono h).1.ne
    · rfl
    · exact absurd (by rw [hab]) (hp_mono h).1.ne'
  have hy0_le_last : y 0 ≤ p ⟨Ftilde.card - 1, by omega⟩ 0 := by
    have h0 := hy_max 0
    rwa [hsup0] at h0
  have hy1_le_first : y 1 ≤ p ⟨0, by omega⟩ 1 := by
    have h1 := hy_max 1
    rwa [hsup1] at h1
  have hy_nondom := hy
  rw [mem_unconstrainedNonDomRegion_iff] at hy_nondom
  have extract_pair : ∃ (i : ℕ) (hi : i + 1 < Ftilde.card),
      p ⟨i, by omega⟩ < y + maxSpacingShift Ftilde ∧
      p ⟨i + 1, hi⟩ < y + maxSpacingShift Ftilde := by
    by_cases hy0_lt : y 0 < p ⟨0, by omega⟩ 0
    · exact False.elim (by
        have hnot0 : ¬ y ≤ p ⟨0, by omega⟩ := hy_nondom _ (hp_mem ⟨0, by omega⟩)
        exact hnot0 fun k ↦ by fin_cases k <;> [exact hy0_lt.le; exact hy1_le_first])
    · have hy0_ge : p ⟨0, by omega⟩ 0 ≤ y 0 := not_lt.mp hy0_lt
      let S : Finset (Fin Ftilde.card) := Finset.univ.filter fun j ↦ p j 0 ≤ y 0
      have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0_ge⟩⟩
      let jmax : Fin Ftilde.card := S.max' hS_ne
      have hjmax_mem : p jmax 0 ≤ y 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      by_cases hj_last : jmax.1 = Ftilde.card - 1
      · have hj_eq : jmax = ⟨Ftilde.card - 1, by omega⟩ := Fin.ext hj_last
        have hy0_eq : y 0 = p ⟨Ftilde.card - 1, by omega⟩ 0 := by
          rw [hj_eq] at hjmax_mem; exact le_antisymm hy0_le_last hjmax_mem
        refine ⟨Ftilde.card - 2, by omega, ?_⟩
        have hge2 : p ⟨Ftilde.card - 2, by omega⟩ 0 ≤ y 0 := by
          have hlt2 : (⟨Ftilde.card - 2, by omega⟩ : Fin Ftilde.card) <
              ⟨Ftilde.card - 1, by omega⟩ := by
            simp only [Fin.lt_def]; omega
          exact le_trans (hp_mono hlt2).1.le hy0_eq.symm.le
        have hle1 : y 0 ≤ p ⟨Ftilde.card - 2 + 1, by omega⟩ 0 := by
          have heq : (⟨Ftilde.card - 2 + 1, by omega⟩ : Fin Ftilde.card) =
              ⟨Ftilde.card - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hy0_eq]
        exact strict_dom_pair_of_index hp_range hp_mono h0_bound h1_bound hpos0 hpos1 hy
          (by omega) hge2 hle1
      · have hi1 : jmax.1 + 1 < Ftilde.card := by omega
        have hj_lt : jmax < ⟨jmax.1 + 1, hi1⟩ := by simp [Fin.lt_def]
        have hy0_le : y 0 ≤ p ⟨jmax.1 + 1, hi1⟩ 0 := by
          by_contra hlt_next
          have hmem_next : (⟨jmax.1 + 1, hi1⟩ : Fin Ftilde.card) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hlt_next).le⟩
          have hle_jmax := Finset.le_max' S _ hmem_next
          exact absurd hj_lt (not_lt.mpr hle_jmax)
        exact ⟨jmax.1, hi1,
          strict_dom_pair_of_index hp_range hp_mono h0_bound h1_bound hpos0 hpos1 hy
            hi1 hjmax_mem hy0_le⟩
  rcases extract_pair with ⟨i, hi, hp1, hp2⟩
  have hne : p ⟨i, by omega⟩ ≠ p ⟨i + 1, hi⟩ := by
    intro heq
    have hinj := hp_inj heq
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    omega
  refine ⟨⟨p ⟨i, by omega⟩, hp_mem _, p ⟨i + 1, hi⟩, hp_mem _, hne, hp1, hp2⟩,
    ⟨p ⟨i, by omega⟩, hp_mem _, hp1.le⟩, ?_⟩
  rintro ⟨f0, ⟨_, _⟩, huniq⟩
  have heq1 := huniq (p ⟨i, by omega⟩) ⟨hp_mem _, hp1.le⟩
  have heq2 := huniq (p ⟨i + 1, hi⟩) ⟨hp_mem _, hp2.le⟩
  exact hne (heq1.trans heq2.symm)

private lemma exists_mem_ge_of_not_mem_unconstrainedNonDom {M : ℕ} {F : Set (Fin M → ℝ)}
    {y : Fin M → ℝ} (hy : y ∉ unconstrainedNonDomRegion F) :
    ∃ f ∈ F, y ≤ f := by
  by_contra hno
  push Not at hno
  exact hy (mem_unconstrainedNonDomRegion_iff.mpr hno)

/-- **Appendix D Lemma 2 (L934–937, )**: given a 2D Pareto frontier
`F : Set (Fin 2 → ℝ)`, a finite subset `Ftilde ⊆ F` with `2 ≤ Ftilde.card` preserving the
coordinatewise maxima of `F` (`∀ f ∈ F, ∀ k : Fin 2, f k ≤ Ftilde.sup' _ (fun g ↦ g k)`),
and any shift vector `ε ≥ maxSpacingShift Ftilde`, the shifted non-dominated region is
contained in the true non-dominated region: `A(Ftilde + ε) ⊆ A(F)`. -/
theorem lemma2_shifted_nonDom_subset_exact (F : Set (Fin 2 → ℝ)) (hF : IsParetoFront F)
    (Ftilde : Finset (Fin 2 → ℝ)) (hsub : (Ftilde : Set (Fin 2 → ℝ)) ⊆ F)
    (hcard : 2 ≤ Ftilde.card)
    (hextrema : ∀ f ∈ F, ∀ k : Fin 2,
      f k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    {ε : Fin 2 → ℝ} (hε : maxSpacingShift Ftilde ≤ ε) :
    unconstrainedNonDomRegion (shiftFront Ftilde ε : Set (Fin 2 → ℝ)) ⊆
      unconstrainedNonDomRegion F := by
  refine Subset.trans (unconstrainedNonDomRegion_shiftFront_anti Ftilde hε) ?_
  intro y hy_shifted
  by_contra hy_not
  rcases exists_mem_ge_of_not_mem_unconstrainedNonDom hy_not with ⟨f', hf', hyf'⟩
  have hFtilde : IsParetoFront (Ftilde : Set (Fin 2 → ℝ)) := isParetoFront_subset hsub hF
  let εt : Fin 2 → ℝ := maxSpacingShift Ftilde
  let Fstar : Finset (Fin 2 → ℝ) := shiftFront Ftilde εt
  have hshift_nonneg : ∀ k : Fin 2, 0 ≤ εt k := by
    rcases exists_strictOrdered_enum_of_isParetoFront2 Ftilde hFtilde with
      ⟨_, _, p, hp_range, hp_mono, hs0, hs1⟩
    rcases maxSpacingShift_spec_of_isParetoFront2 Ftilde hcard
      hp_range hp_mono hs0 hs1 with ⟨hpos0, hpos1, _, _, _, _⟩
    intro k; fin_cases k <;> [exact hpos0.le; exact hpos1.le]
  have hFstar_front : IsParetoFront (Fstar : Set (Fin 2 → ℝ)) :=
    isParetoFront_shiftFront εt hFtilde
  have hFstar_card : 2 ≤ Fstar.card := by
    rw [card_shiftFront]; exact hcard
  have hFstar_max : ∀ k : Fin 2,
      y k ≤ Fstar.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k) := by
    intro k
    have hsup_le : Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k) + εt k ≤
        Fstar.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k) := by
      have hne : Ftilde.Nonempty := Finset.card_pos.mp (by omega)
      rcases Finset.exists_mem_eq_sup' hne (fun g ↦ g k) with ⟨g0, hg0, hsup_eq⟩
      rw [hsup_eq]
      have hmem : g0 + εt ∈ Fstar := mem_shiftFront_iff.mpr ⟨g0, hg0, rfl⟩
      exact Finset.le_sup' (fun g ↦ g k) hmem
    have hy_le_sup : y k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k) :=
      le_trans (hyf' k) (hextrema f' hf' k)
    linarith [hshift_nonneg k]
  rcases (lemma1_exists_two_dominated_by_shift Fstar hFstar_front hFstar_card
      hy_shifted hFstar_max).1 with ⟨g₁, hg₁, g₂, hg₂, hne, hlt₁, hlt₂⟩
  rw [maxSpacingShift_shiftFront] at hlt₁ hlt₂
  rcases mem_shiftFront_iff.mp hg₁ with ⟨f₁, hf₁, rfl⟩
  rcases mem_shiftFront_iff.mp hg₂ with ⟨f₂, hf₂, rfl⟩
  have hf₁_le : f₁ ≤ f' := fun k ↦ by
    have hk := hlt₁.le k
    have hk' := hyf' k
    dsimp only [Pi.add_apply] at hk
    linarith
  have hf₂_le : f₂ ≤ f' := fun k ↦ by
    have hk := hlt₂.le k
    have hk' := hyf' k
    dsimp only [Pi.add_apply] at hk
    linarith
  have hf₁_eq : f₁ = f' := isParetoFront_eq_of_le hF (hsub (Finset.mem_coe.mpr hf₁)) hf' hf₁_le
  have hf₂_eq : f₂ = f' := isParetoFront_eq_of_le hF (hsub (Finset.mem_coe.mpr hf₂)) hf' hf₂_le
  exact hne (by rw [hf₁_eq, hf₂_eq])

/-- Corollary of Appendix D Lemma 2 for the strict non-dominated region `strictNonDomRegion F`. -/
theorem lemma2_shifted_nonDom_subset_strictNonDom (F : Set (Fin 2 → ℝ)) (hF : IsParetoFront F)
    (Ftilde : Finset (Fin 2 → ℝ)) (hsub : (Ftilde : Set (Fin 2 → ℝ)) ⊆ F)
    (hcard : 2 ≤ Ftilde.card)
    (hextrema : ∀ f ∈ F, ∀ k : Fin 2,
      f k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    {ε : Fin 2 → ℝ} (hε : maxSpacingShift Ftilde ≤ ε) :
    unconstrainedNonDomRegion (shiftFront Ftilde ε : Set (Fin 2 → ℝ)) ⊆
      strictNonDomRegion F :=
  Subset.trans (lemma2_shifted_nonDom_subset_exact F hF Ftilde hsub hcard hextrema hε)
    (unconstrainedNonDomRegion_subset_strictNonDomRegion F)

/-- Bounding-box corollary of Appendix D Lemma 2: intersecting the shifted non-dominated region
with any bounding box `B` (as in hypervolume decomposition `mathcal{P}`) remains inside `A(F)`. -/
theorem lemma2_box_subset_exact (F : Set (Fin 2 → ℝ)) (hF : IsParetoFront F)
    (Ftilde : Finset (Fin 2 → ℝ)) (hsub : (Ftilde : Set (Fin 2 → ℝ)) ⊆ F)
    (hcard : 2 ≤ Ftilde.card)
    (hextrema : ∀ f ∈ F, ∀ k : Fin 2,
      f k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    {ε : Fin 2 → ℝ} (hε : maxSpacingShift Ftilde ≤ ε) (B : Set (Fin 2 → ℝ)) :
    unconstrainedNonDomRegion (shiftFront Ftilde ε : Set (Fin 2 → ℝ)) ∩ B ⊆
      unconstrainedNonDomRegion F :=
  Subset.trans Set.inter_subset_left
    (lemma2_shifted_nonDom_subset_exact F hF Ftilde hsub hcard hextrema hε)

/-- **Appendix D CMOO extension of Lemma 2 (L955)**: for constrained MOO (`C` constraints),
`feasibleNonDomRegion (shiftFront Ftilde ε) ⊆ feasibleNonDomRegion F`. -/
theorem lemma2_feasibleNonDom_subset_exact {C : ℕ} (F : Set (Fin 2 → ℝ)) (hF : IsParetoFront F)
    (Ftilde : Finset (Fin 2 → ℝ)) (hsub : (Ftilde : Set (Fin 2 → ℝ)) ⊆ F)
    (hcard : 2 ≤ Ftilde.card)
    (hextrema : ∀ f ∈ F, ∀ k : Fin 2,
      f k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    {ε : Fin 2 → ℝ} (hε : maxSpacingShift Ftilde ≤ ε) :
    feasibleNonDomRegion (C := C) (shiftFront Ftilde ε : Set (Fin 2 → ℝ)) ⊆
      feasibleNonDomRegion F := by
  intro p hp
  rw [feasibleNonDomRegion_def] at hp ⊢
  exact ⟨lemma2_shifted_nonDom_subset_exact F hF Ftilde hsub hcard hextrema hε hp.1, hp.2⟩

end AppendixD

end Papers.arxiv_2204_05411

end
