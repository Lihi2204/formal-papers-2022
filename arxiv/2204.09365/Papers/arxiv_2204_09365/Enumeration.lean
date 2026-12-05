module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Barcucci, Antonio Bernini, Stefano
   Bilotta, Renzo Pinzani, "A Construction for Variable Dimension Strong Non-Overlapping
   Matrices", arXiv:2204.09365, https://arxiv.org/abs/2204.09365, DOI:
   https://doi.org/10.4204/EPTCS.386.4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09365.Construction

/-!
# Cardinality Enumeration and Quaternary Worked Example

Exact cardinality formulas, worked quaternary matrix enumeration, slice decomposition, and
small-slice discrepancy witnesses for variable-dimension strong non-overlapping matrices
(`arXiv:2204.09365`, Section 3), proved under standard Lean axioms:

1. **Exact cardinality formulas**: any width slice with `|V s| < 2` is empty
   (`fixedDimMatricesFinset_eq_empty_of_lt_two`); when `2 ≤ h`, `T ∈ V`, `B ∈ V`, `T ≠ B`, and all
   words in `V` have length `s`, inner-row extraction gives a bijection onto `(h - 2)`-tuples in
   `V \ {T, B}` of cardinality `(|V| - 2) ^ (h - 2)` (`card_fixedDimMatricesFinset`), summing over
   `2 ≤ h ≤ m` and `s ∈ [s₀, n]` with `2 ≤ |V s|` (`card_varDimMatricesFinset`).
2. **Worked quaternary example**: verification of `exampleV3`, `exampleV5`, and `exampleWordFamily`
   over `Fin 4`, unconstrained vertical overlap witness
   `exists_unconstrained_vertical_overlap_exampleV3`, explicit evaluation of all slices for
   `2 ≤ h ≤ 4` and `3 ≤ s ≤ 5`, disjoint-union decomposition over `(2, 3)`, `(3, 3)`, `(4, 3)`,
   `(2, 5)`, `(3, 5)`, `(4, 5)` (`varDimMatricesFinset_example_eq_sigma`,
   `varDimMatricesFinset_example_slice_decomposition`), and total cardinality `10`
   (`card_varDimMatricesFinset_example`).
3. **Unfiltered-sum discrepancy witnesses**: quaternary examples with `|V 4| = 0` and `|V 4| = 1`
   where the unfiltered sum of `(|V s| - 2) ^ (h - 2)` yields `13` or `11` rather than `10`
   (`unfiltered_card_discrepancy_exampleWordFamily`,
   `unfiltered_card_discrepancy_exampleNonemptyWordFamily`).

## Main declarations

- `fixedDimMatricesFinset_eq_empty_of_lt_two`, `card_fixedDimMatricesFinset`,
  `card_varDimMatricesFinset`, `card_varDimMatricesFinset_of_two_le_card`,
  `card_varDimMatricesFinset_int_of_two_le_card`.
- `exampleV3`, `exampleV5`, `exampleWordFamily`, `exampleTop`, `exampleBottom`,
  `exampleNonemptyWordFamily`, `exists_unconstrained_vertical_overlap_exampleV3`,
  `isNonOverlappingSet_exampleV3`, `isNonOverlappingSet_exampleV5`,
  `isStrongNonOverlappingSet_exampleV3_union_exampleV5`,
  `isStrongNonOverlappingSet_iUnion_exampleWordFamily`, `isStrongNonOverlappingSet_example`,
  `isStrongNonOverlappingSet_coe_example`.
- `fixedDimMatricesFinset_example_two_three`–`fixedDimMatricesFinset_example_four_five`,
  `fixedDimMatricesFinset_example_nonempty_iff`, `varDimMatricesFinset_example_eq_sigma`,
  `varDimMatricesFinset_example_slice_decomposition`, `card_varDimMatricesFinset_example`,
  `unfiltered_card_discrepancy_exampleWordFamily`,
  `unfiltered_card_discrepancy_exampleNonemptyWordFamily`.

## Source correspondence

Corresponds to Section 3 (`Construction of the set of matrices`, lines 595–713, plus the
unconstrained vertical overlap discussion at lines 412–474) of
`Revision_for_AFL_2023.tex` (`arXiv:2204.09365`):
- Eq.  (lines 595–601): `fixedDimMatricesFinset_eq_empty_of_lt_two`,
  `card_fixedDimMatricesFinset`, `card_varDimMatricesFinset`,
  `card_varDimMatricesFinset_of_two_le_card`, `card_varDimMatricesFinset_int_of_two_le_card`.
- Worked quaternary example (`s₀ = 3`, `m = 4`, `n = 5`, lines 604–713): `exampleV3`, `exampleV5`,
  `exampleWordFamily`, `exampleTop`, `exampleBottom`, `isStrongNonOverlappingSet_example`,
  `fixedDimMatricesFinset_example_two_three`–`fixedDimMatricesFinset_example_four_five`,
  `varDimMatricesFinset_example_eq_sigma`, `varDimMatricesFinset_example_slice_decomposition`,
  `card_varDimMatricesFinset_example`.

## Formalization Notes

In Eq.  (lines 596–598 of `Revision_for_AFL_2023.tex`), the cardinality of
`\mathcal V_{m\times n}^{(\leq)}` is written as `\sum_{h\leq m} \sum_{s\leq n} (|V^s| - 2)^{h-2}`
(for `2 \leq h \leq m` and `s_0 \leq s \leq n` per Definition ). Because
each nonempty slice `\mathcal M_{h\times s}` requires two distinct rows `T^s \neq B^s` in `V^s`,
widths with `|V^s| < 2` contribute zero matrices (`fixedDimMatricesFinset_eq_empty_of_lt_two`),
whereas at `h = 2` the summand `(|V^s| - 2)^0` equals `1` (and for `|V^s| = 0` over `\mathbb{Z}`,
`(-2)^{h-2} \neq 0`). In the worked example (`s_0 = 3`, `m = 4`, `n = 5`, `|V^3| = 4`,
`|V^4| = 0`, `|V^5| = 3`), the unfiltered sum is `13` over `\mathbb{Z}` (`11` over `\mathbb{N}`),
and extending by `V^4 = \{1300\}` (`|V^4| = 1`) yields `11` over `\mathbb{Z}`, while the set has
cardinality `10` (`unfiltered_card_discrepancy_exampleWordFamily`,
`unfiltered_card_discrepancy_exampleNonemptyWordFamily`). Filtering widths by `|V^s| \geq 2` gives
the exact formula (`card_varDimMatricesFinset`), matching the unfiltered sum when `|V^s| \geq 2`
for all `s \in [s_0, n]` (`card_varDimMatricesFinset_of_two_le_card`,
`card_varDimMatricesFinset_int_of_two_le_card`).
-/

public section

namespace Papers.arxiv_2204_09365

section Cardinality
variable {α : Type*} [DecidableEq α]

/-- When `V` has fewer than two words, no distinct top and bottom rows `T ≠ B` can be chosen in
`V`, so `fixedDimMatricesFinset V T B h s` is empty. -/
theorem fixedDimMatricesFinset_eq_empty_of_lt_two {V : Finset (List α)} {T B : List α}
    {h s : ℕ} (hcard : V.card < 2) :
    fixedDimMatricesFinset V T B h s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_fixedDimMatricesFinset_iff, mem_fixedDimMatrices_iff] at hM
  rcases hM with ⟨_, hT, hB, hTB, _⟩
  have hsub : ({T, B} : Finset (List α)) ⊆ V := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_coe.mp ‹_›
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hTB] at hle
  omega

/-- Exact cardinality of the fixed-dimension matrix slice `fixedDimMatricesFinset V T B h s` when
`2 ≤ h`, `T ∈ V`, `B ∈ V`, `T ≠ B`, and every word in `V` has length `s`. -/
theorem card_fixedDimMatricesFinset {V : Finset (List α)} {T B : List α} {h s : ℕ}
    (hh : 2 ≤ h) (hT : T ∈ V) (hB : B ∈ V) (hTB : T ≠ B) (hlen : ∀ w ∈ V, w.length = s) :
    (fixedDimMatricesFinset V T B h s).card = (V.card - 2) ^ (h - 2) := by
  let inner : Finset (List α) := (V.erase T).erase B
  have hbij : (fixedDimMatricesFinset V T B h s).card =
      (Fintype.piFinset fun _ : Fin (h - 2) ↦ inner).card := by
    refine Finset.card_bij
      (fun (M : Matrix (Fin h) (Fin s) α) _ (k : Fin (h - 2)) ↦ rowWord M ⟨k.1 + 1, by omega⟩)
      (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ hfg ↦ ?_) (fun g hg ↦ ?_)
    · rw [mem_fixedDimMatricesFinset_iff, mem_fixedDimMatrices_iff] at hM
      rcases hM with ⟨_, _, _, _, _, _, hinner⟩
      refine Fintype.mem_piFinset.mpr fun k ↦ ?_
      have hk := hinner ⟨k.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      exact Finset.mem_erase.mpr ⟨hk.2.2, Finset.mem_erase.mpr ⟨hk.2.1, Finset.mem_coe.mp hk.1⟩⟩
    · rw [mem_fixedDimMatricesFinset_iff, mem_fixedDimMatrices_iff] at hM₁ hM₂
      rcases hM₁ with ⟨_, _, _, _, htop₁, hbot₁, _⟩
      rcases hM₂ with ⟨_, _, _, _, htop₂, hbot₂, _⟩
      refine eq_of_forall_rowWord_eq fun j ↦ ?_
      by_cases hj0 : j.1 = 0
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj, htop₁, htop₂]
      · by_cases hjlast : j.1 = h - 1
        · have hj : j = ⟨h - 1, by omega⟩ := Fin.ext hjlast
          rw [hj, hbot₁, hbot₂]
        · have hk := congr_fun hfg ⟨j.1 - 1, by omega⟩
          dsimp only at hk
          have hj : (⟨j.1 - 1 + 1, by omega⟩ : Fin h) = j := Fin.ext (by dsimp only; omega)
          simpa only [hj] using hk
    · have hg' : ∀ k : Fin (h - 2), g k ≠ B ∧ g k ≠ T ∧ g k ∈ V := fun k ↦ by
        obtain ⟨hneB, hk1⟩ := Finset.mem_erase.mp (Fintype.mem_piFinset.mp hg k)
        exact ⟨hneB, (Finset.mem_erase.mp hk1).1, (Finset.mem_erase.mp hk1).2⟩
      let rows : Fin h → List α := fun j ↦
        if hj0 : j.1 = 0 then T
        else if hj : j.1 < h - 1 then g ⟨j.1 - 1, by omega⟩
        else B
      have hrows_len : ∀ j : Fin h, (rows j).length = s := fun j ↦ by
        dsimp only [rows]
        split_ifs with hj0 hjlt
        · exact hlen T hT
        · exact hlen _ (hg' ⟨j.1 - 1, by omega⟩).2.2
        · exact hlen B hB
      refine ⟨ofRowWords rows hrows_len, ?_, ?_⟩
      · rw [mem_fixedDimMatricesFinset_iff, mem_fixedDimMatrices_iff]
        refine ⟨hh, Finset.mem_coe.mpr hT, Finset.mem_coe.mpr hB, hTB, by simp [rows], ?_,
          fun j hj0 hjlast ↦ ?_⟩
        · have hne : h - 1 ≠ 0 := by omega
          simp [rows, hne]
        · have hjne : j.1 ≠ 0 := by omega
          simp only [rowWord_ofRowWords, rows, hjne, hjlast, ↓reduceDIte]
          obtain ⟨hneB, hneT, hmemV⟩ := hg' ⟨j.1 - 1, by omega⟩
          exact ⟨Finset.mem_coe.mpr hmemV, hneT, hneB⟩
      · funext k
        have hlt : k.1 + 1 < h - 1 := by omega
        simp [rows, hlt]
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hBerase : B ∈ V.erase T := Finset.mem_erase.mpr ⟨hTB.symm, hB⟩
  dsimp only [inner]
  rw [Finset.card_erase_of_mem hBerase, Finset.card_erase_of_mem hT]
  rfl

/-- Exact cardinality of `varDimMatricesFinset V T B s₀ m n`, summing `(|V s| - 2) ^ (h - 2)` over
heights `2 ≤ h ≤ m` and widths `s ∈ [s₀, n]` with `2 ≤ |V s|`. -/
theorem card_varDimMatricesFinset {V : ℕ → Finset (List α)} {T B : ℕ → List α} {s₀ m n : ℕ}
    (hlen : ∀ s ∈ Finset.Icc s₀ n, ∀ w ∈ V s, w.length = s)
    (hTB : ∀ s ∈ Finset.Icc s₀ n, 2 ≤ (V s).card → T s ∈ V s ∧ B s ∈ V s ∧ T s ≠ B s) :
    (varDimMatricesFinset V T B s₀ m n).card =
      ∑ h ∈ Finset.Icc 2 m,
        ∑ s ∈ (Finset.Icc s₀ n).filter (fun s ↦ 2 ≤ (V s).card),
          ((V s).card - 2) ^ (h - 2) := by
  rw [varDimMatricesFinset_def, Finset.card_sigma, Finset.sum_product]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  dsimp only
  split_ifs with hcard
  · obtain ⟨hTs, hBs, hTBs⟩ := hTB s hs hcard
    exact card_fixedDimMatricesFinset hh2 hTs hBs hTBs (hlen s hs)
  · rw [fixedDimMatricesFinset_eq_empty_of_lt_two (by omega), Finset.card_empty]

/-- Unfiltered `ℕ` cardinality formula for `varDimMatricesFinset V T B s₀ m n` when every width
`s ∈ [s₀, n]` satisfies `2 ≤ |V s|`. -/
theorem card_varDimMatricesFinset_of_two_le_card {V : ℕ → Finset (List α)} {T B : ℕ → List α}
    {s₀ m n : ℕ} (hlen : ∀ s ∈ Finset.Icc s₀ n, ∀ w ∈ V s, w.length = s)
    (hTB : ∀ s ∈ Finset.Icc s₀ n, 2 ≤ (V s).card → T s ∈ V s ∧ B s ∈ V s ∧ T s ≠ B s)
    (hcard : ∀ s ∈ Finset.Icc s₀ n, 2 ≤ (V s).card) :
    (varDimMatricesFinset V T B s₀ m n).card =
      ∑ h ∈ Finset.Icc 2 m, ∑ s ∈ Finset.Icc s₀ n, ((V s).card - 2) ^ (h - 2) := by
  rw [card_varDimMatricesFinset hlen hTB, Finset.filter_true_of_mem hcard]

/-- Unfiltered `ℤ` cardinality formula for `varDimMatricesFinset V T B s₀ m n` when every width
`s ∈ [s₀, n]` satisfies `2 ≤ |V s|`. -/
theorem card_varDimMatricesFinset_int_of_two_le_card {V : ℕ → Finset (List α)} {T B : ℕ → List α}
    {s₀ m n : ℕ} (hlen : ∀ s ∈ Finset.Icc s₀ n, ∀ w ∈ V s, w.length = s)
    (hTB : ∀ s ∈ Finset.Icc s₀ n, 2 ≤ (V s).card → T s ∈ V s ∧ B s ∈ V s ∧ T s ≠ B s)
    (hcard : ∀ s ∈ Finset.Icc s₀ n, 2 ≤ (V s).card) :
    ((varDimMatricesFinset V T B s₀ m n).card : ℤ) =
      ∑ h ∈ Finset.Icc 2 m, ∑ s ∈ Finset.Icc s₀ n, (((V s).card : ℤ) - 2) ^ (h - 2) := by
  rw [card_varDimMatricesFinset_of_two_le_card hlen hTB hcard]
  push_cast
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Nat.cast_sub (hcard s hs), Nat.cast_ofNat]

end Cardinality

section WorkedExample

/-- The length-`3` quaternary non-overlapping word set `{110, 210, 310, 320}` over `Fin 4`. -/
@[expose] def exampleV3 : Finset (List (Fin 4)) := {[1, 1, 0], [2, 1, 0], [3, 1, 0], [3, 2, 0]}

lemma exampleV3_def :
    exampleV3 = ({[1, 1, 0], [2, 1, 0], [3, 1, 0], [3, 2, 0]} : Finset (List (Fin 4))) := rfl

/-- The length-`5` quaternary non-overlapping word set `{22000, 23000, 33000}` over `Fin 4`. -/
@[expose] def exampleV5 : Finset (List (Fin 4)) :=
  {[2, 2, 0, 0, 0], [2, 3, 0, 0, 0], [3, 3, 0, 0, 0]}

lemma exampleV5_def :
    exampleV5 = ({[2, 2, 0, 0, 0], [2, 3, 0, 0, 0], [3, 3, 0, 0, 0]} : Finset (List (Fin 4))) :=
  rfl

/-- Width-indexed family of quaternary word sets with `V 3 = exampleV3`, `V 5 = exampleV5`, and
`V s = ∅` otherwise. -/
@[expose] def exampleWordFamily (s : ℕ) : Finset (List (Fin 4)) :=
  if s = 3 then exampleV3 else if s = 5 then exampleV5 else ∅

lemma exampleWordFamily_def (s : ℕ) :
    exampleWordFamily s = if s = 3 then exampleV3 else if s = 5 then exampleV5 else ∅ := rfl

/-- Designated top row words `T 3 = [1, 1, 0]` and `T 5 = [2, 2, 0, 0, 0]` for
`exampleWordFamily`. -/
@[expose] def exampleTop (s : ℕ) : List (Fin 4) :=
  if s = 3 then [1, 1, 0] else if s = 5 then [2, 2, 0, 0, 0] else []

lemma exampleTop_def (s : ℕ) :
    exampleTop s = if s = 3 then [1, 1, 0] else if s = 5 then [2, 2, 0, 0, 0] else [] := rfl

/-- Designated bottom row words `B 3 = [3, 2, 0]` and `B 5 = [3, 3, 0, 0, 0]` for
`exampleWordFamily`. -/
@[expose] def exampleBottom (s : ℕ) : List (Fin 4) :=
  if s = 3 then [3, 2, 0] else if s = 5 then [3, 3, 0, 0, 0] else []

lemma exampleBottom_def (s : ℕ) :
    exampleBottom s = if s = 3 then [3, 2, 0] else if s = 5 then [3, 3, 0, 0, 0] else [] := rfl

/-- Width-indexed quaternary word family extending `exampleWordFamily` by `V 4 = {[1, 3, 0, 0]}`
so that every width `s ∈ [3, 5]` is nonempty. -/
@[expose] def exampleNonemptyWordFamily (s : ℕ) : Finset (List (Fin 4)) :=
  if s = 3 then exampleV3 else if s = 4 then {[1, 3, 0, 0]} else if s = 5 then exampleV5 else ∅

lemma exampleNonemptyWordFamily_def (s : ℕ) :
    exampleNonemptyWordFamily s =
      if s = 3 then exampleV3 else if s = 4 then {[1, 3, 0, 0]}
      else if s = 5 then exampleV5 else ∅ := rfl

private lemma mem_Icc_two_four_cases {h : ℕ} (hh : h ∈ Finset.Icc 2 4) :
    h = 2 ∨ h = 3 ∨ h = 4 := by rw [Finset.mem_Icc] at hh; omega

private lemma mem_Icc_three_five_cases {s : ℕ} (hs : s ∈ Finset.Icc 3 5) :
    s = 3 ∨ s = 4 ∨ s = 5 := by rw [Finset.mem_Icc] at hs; omega

private lemma exampleWordFamily_length :
    ∀ s ∈ Finset.Icc 3 5, ∀ w ∈ exampleWordFamily s, w.length = s := by
  intro s hs w hw
  rcases mem_Icc_three_five_cases hs with rfl | rfl | rfl <;> revert w hw <;> decide

private lemma exampleWordFamily_top_bottom :
    ∀ s ∈ Finset.Icc 3 5, 2 ≤ (exampleWordFamily s).card →
      exampleTop s ∈ exampleWordFamily s ∧
      exampleBottom s ∈ exampleWordFamily s ∧
      exampleTop s ≠ exampleBottom s := by
  intro s hs hcard
  rcases mem_Icc_three_five_cases hs with rfl | rfl | rfl <;> revert hcard <;> decide

private lemma exampleNonemptyWordFamily_length :
    ∀ s ∈ Finset.Icc 3 5, ∀ w ∈ exampleNonemptyWordFamily s, w.length = s := by
  intro s hs w hw
  rcases mem_Icc_three_five_cases hs with rfl | rfl | rfl <;> revert w hw <;> decide

/-- Concrete witness over `Fin 4`: two distinct non-self-overlapping `2 × 3` matrices whose row
words all belong to `exampleV3` overlap vertically when top/bottom row constraints are omitted. -/
theorem exists_unconstrained_vertical_overlap_exampleV3 :
    ∃ C D : Matrix (Fin 2) (Fin 3) (Fin 4),
      C ≠ D ∧ (∀ i, rowWord C i ∈ exampleV3) ∧ (∀ j, rowWord D j ∈ exampleV3) ∧
      ¬ IsSelfOverlapping C ∧ ¬ IsSelfOverlapping D ∧ IsOverlapping C D := by
  refine ⟨Matrix.of ![![1, 1, 0], ![2, 1, 0]], Matrix.of ![![2, 1, 0], ![3, 1, 0]],
    by decide, fun i ↦ ?_, fun j ↦ ?_, by decide, by decide, by decide⟩
  · fin_cases i <;> decide
  · fin_cases j <;> decide

/-- `exampleV3` is a non-overlapping set of quaternary words. -/
theorem isNonOverlappingSet_exampleV3 :
    List.IsNonOverlappingSet (exampleV3 : Set (List (Fin 4))) := by decide

/-- `exampleV5` is a non-overlapping set of quaternary words. -/
theorem isNonOverlappingSet_exampleV5 :
    List.IsNonOverlappingSet (exampleV5 : Set (List (Fin 4))) := by decide

/-- `exampleV3 ∪ exampleV5` is a strong non-overlapping set of quaternary words. -/
theorem isStrongNonOverlappingSet_exampleV3_union_exampleV5 :
    List.IsStrongNonOverlappingSet
      (((exampleV3 ∪ exampleV5 : Finset (List (Fin 4))) : Set (List (Fin 4)))) := by decide

/-- The union `⋃ s ≤ 5, exampleWordFamily s` is a strong non-overlapping word set. -/
theorem isStrongNonOverlappingSet_iUnion_exampleWordFamily :
    List.IsStrongNonOverlappingSet
      (⋃ s ≤ 5, (exampleWordFamily s : Set (List (Fin 4)))) := by
  refine isStrongNonOverlappingSet_exampleV3_union_exampleV5.mono fun w hw ↦ ?_
  rcases Set.mem_iUnion₂.mp hw with ⟨s, _, hws⟩
  rw [exampleWordFamily_def] at hws
  split_ifs at hws with h3 h5
  · exact Finset.mem_coe.mpr (Finset.mem_union_left exampleV5 (Finset.mem_coe.mp hws))
  · exact Finset.mem_coe.mpr (Finset.mem_union_right exampleV3 (Finset.mem_coe.mp hws))
  · simp at hws

/-- The variable-dimension matrix set constructed from `exampleWordFamily`, `exampleTop`, and
`exampleBottom` for `s₀ = 3`, `m = 4`, `n = 5` is strong non-overlapping. -/
theorem isStrongNonOverlappingSet_example :
    IsStrongNonOverlappingSet
      (varDimMatrices (fun s ↦ (exampleWordFamily s : Set (List (Fin 4))))
        exampleTop exampleBottom 3 4 5) :=
  isStrongNonOverlappingSet_varDimMatrices_of_le
    isStrongNonOverlappingSet_iUnion_exampleWordFamily

/-- Coercing `varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5` to `Set`
yields a strong non-overlapping set of variable-dimension matrices. -/
theorem isStrongNonOverlappingSet_coe_example :
    IsStrongNonOverlappingSet
      (varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5 :
        Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) (Fin 4))) := by
  rw [coe_varDimMatricesFinset]; exact isStrongNonOverlappingSet_example

/-- Explicit `2 × 3` matrix slice of the quaternary worked example (`1` matrix). -/
theorem fixedDimMatricesFinset_example_two_three :
    fixedDimMatricesFinset (exampleWordFamily 3) (exampleTop 3) (exampleBottom 3) 2 3 =
      {Matrix.of ![![1, 1, 0], ![3, 2, 0]]} := by decide

/-- Explicit `3 × 3` matrix slice of the quaternary worked example (`2` matrices). -/
theorem fixedDimMatricesFinset_example_three_three :
    fixedDimMatricesFinset (exampleWordFamily 3) (exampleTop 3) (exampleBottom 3) 3 3 =
      {Matrix.of ![![1, 1, 0], ![2, 1, 0], ![3, 2, 0]],
       Matrix.of ![![1, 1, 0], ![3, 1, 0], ![3, 2, 0]]} := by decide

/-- Explicit `4 × 3` matrix slice of the quaternary worked example (`4` matrices). -/
theorem fixedDimMatricesFinset_example_four_three :
    fixedDimMatricesFinset (exampleWordFamily 3) (exampleTop 3) (exampleBottom 3) 4 3 =
      {Matrix.of ![![1, 1, 0], ![2, 1, 0], ![2, 1, 0], ![3, 2, 0]],
       Matrix.of ![![1, 1, 0], ![2, 1, 0], ![3, 1, 0], ![3, 2, 0]],
       Matrix.of ![![1, 1, 0], ![3, 1, 0], ![2, 1, 0], ![3, 2, 0]],
       Matrix.of ![![1, 1, 0], ![3, 1, 0], ![3, 1, 0], ![3, 2, 0]]} := by decide

/-- At width `s = 4`, the fixed-dimension matrix slice of `exampleWordFamily` is empty for every
height `h`. -/
theorem fixedDimMatricesFinset_example_width_four (h : ℕ) :
    fixedDimMatricesFinset (exampleWordFamily 4) (exampleTop 4) (exampleBottom 4) h 4 = ∅ :=
  fixedDimMatricesFinset_eq_empty_of_lt_two (by decide)

/-- Explicit `2 × 5` matrix slice of the quaternary worked example (`1` matrix). -/
theorem fixedDimMatricesFinset_example_two_five :
    fixedDimMatricesFinset (exampleWordFamily 5) (exampleTop 5) (exampleBottom 5) 2 5 =
      {Matrix.of ![![2, 2, 0, 0, 0], ![3, 3, 0, 0, 0]]} := by decide

/-- Explicit `3 × 5` matrix slice of the quaternary worked example (`1` matrix). -/
theorem fixedDimMatricesFinset_example_three_five :
    fixedDimMatricesFinset (exampleWordFamily 5) (exampleTop 5) (exampleBottom 5) 3 5 =
      {Matrix.of ![![2, 2, 0, 0, 0], ![2, 3, 0, 0, 0], ![3, 3, 0, 0, 0]]} := by decide

/-- Explicit `4 × 5` matrix slice of the quaternary worked example (`1` matrix). -/
theorem fixedDimMatricesFinset_example_four_five :
    fixedDimMatricesFinset (exampleWordFamily 5) (exampleTop 5) (exampleBottom 5) 4 5 =
      {Matrix.of ![![2, 2, 0, 0, 0], ![2, 3, 0, 0, 0], ![2, 3, 0, 0, 0], ![3, 3, 0, 0, 0]]} := by
  decide

/-- Among candidate dimension pairs `(h, s)` with `2 ≤ h ≤ 4` and `3 ≤ s ≤ 5`, the fixed-dimension
slice of `exampleWordFamily` is nonempty if and only if `(h, s)` is one of the six pairs `(2, 3)`,
`(3, 3)`, `(4, 3)`, `(2, 5)`, `(3, 5)`, or `(4, 5)`. -/
theorem fixedDimMatricesFinset_example_nonempty_iff {h s : ℕ}
    (hh : h ∈ Finset.Icc 2 4) (hs : s ∈ Finset.Icc 3 5) :
    (fixedDimMatricesFinset (exampleWordFamily s) (exampleTop s)
      (exampleBottom s) h s).Nonempty ↔
      (h, s) ∈ ({(2, 3), (3, 3), (4, 3), (2, 5), (3, 5), (4, 5)} : Finset (ℕ × ℕ)) := by
  rcases mem_Icc_two_four_cases hh with rfl | rfl | rfl <;>
    rcases mem_Icc_three_five_cases hs with rfl | rfl | rfl <;> decide

/-- Slice decomposition of the quaternary worked example: `varDimMatricesFinset` for `s₀ = 3`,
`m = 4`, `n = 5` equals the dependent disjoint union (`Finset.sigma`) of `fixedDimMatricesFinset`
over the six nonempty dimension pairs `(2, 3)`, `(3, 3)`, `(4, 3)`, `(2, 5)`, `(3, 5)`, and
`(4, 5)`. -/
theorem varDimMatricesFinset_example_eq_sigma :
    varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5 =
      ({(2, 3), (3, 3), (4, 3), (2, 5), (3, 5), (4, 5)} : Finset (ℕ × ℕ)).sigma fun d ↦
        fixedDimMatricesFinset (exampleWordFamily d.2) (exampleTop d.2)
          (exampleBottom d.2) d.1 d.2 := by
  ext ⟨⟨h, s⟩, M⟩
  rw [varDimMatricesFinset_def, Finset.mem_sigma, Finset.mem_sigma, Finset.mem_product]
  refine ⟨fun ⟨⟨hh, hs⟩, hM⟩ ↦ ⟨(fixedDimMatricesFinset_example_nonempty_iff hh hs).mp ⟨M, hM⟩,
    hM⟩, fun ⟨hd, hM⟩ ↦ ⟨?_, hM⟩⟩
  dsimp only at hd ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd
  rw [Finset.mem_Icc, Finset.mem_Icc]; omega

/-- Explicit disjoint-union decomposition of the quaternary worked example over the six nonempty
dimension pairs `(2, 3)`, `(3, 3)`, `(4, 3)`, `(2, 5)`, `(3, 5)`, and `(4, 5)`: each embedded
fixed-dimension slice is nonempty, the six slices are pairwise disjoint, and their union equals
`varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5`. -/
theorem varDimMatricesFinset_example_slice_decomposition :
    let S : Finset (ℕ × ℕ) := {(2, 3), (3, 3), (4, 3), (2, 5), (3, 5), (4, 5)}
    let slice : ℕ × ℕ → Finset (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) (Fin 4)) := fun d ↦
      (fixedDimMatricesFinset (exampleWordFamily d.2) (exampleTop d.2)
        (exampleBottom d.2) d.1 d.2).map ⟨Sigma.mk d, sigma_mk_injective⟩
    (∀ d ∈ S, (slice d).Nonempty) ∧
    (S : Set (ℕ × ℕ)).PairwiseDisjoint slice ∧
    varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5 = S.biUnion slice := by
  intro S slice
  refine ⟨fun ⟨h, s⟩ hd ↦ ?_, fun d₁ _ d₂ _ hne ↦ ?_, ?_⟩
  · have hb : h ∈ Finset.Icc 2 4 ∧ s ∈ Finset.Icc 3 5 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hd
      rw [Finset.mem_Icc, Finset.mem_Icc]; omega
    exact ((fixedDimMatricesFinset_example_nonempty_iff hb.1 hb.2).mpr hd).map
  · dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨_, _, heq⟩
    exact hne (congrArg Sigma.fst heq).symm
  · rw [varDimMatricesFinset_example_eq_sigma]; ext ⟨d, M⟩
    simp only [Finset.mem_sigma, Finset.mem_biUnion, slice, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hd, hM⟩ ↦ ⟨d, hd, M, hM, rfl⟩,
      fun ⟨_, hd', _, hM', heq⟩ ↦ by cases heq; exact ⟨hd', hM'⟩⟩

/-- The quaternary worked example has exact cardinality `10`. -/
theorem card_varDimMatricesFinset_example :
    (varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5).card = 10 := by
  rw [card_varDimMatricesFinset exampleWordFamily_length exampleWordFamily_top_bottom]; decide

/-- Discrepancy witness on `exampleWordFamily` (`s₀ = 3`, `m = 4`, `n = 5`, `|V 4| = 0`): all
standing strong non-overlapping and length hypotheses hold and the constructed matrix set has
cardinality `10`, whereas the unfiltered sum over `2 ≤ h ≤ 4` and `3 ≤ s ≤ 5` evaluates to `13`
over `ℤ` and `11` over `ℕ`. -/
theorem unfiltered_card_discrepancy_exampleWordFamily :
    List.IsStrongNonOverlappingSet (⋃ s ≤ 5, (exampleWordFamily s : Set (List (Fin 4)))) ∧
    (∀ s ∈ Finset.Icc 3 5, ∀ w ∈ exampleWordFamily s, w.length = s) ∧
    (varDimMatricesFinset exampleWordFamily exampleTop exampleBottom 3 4 5).card = 10 ∧
    (∑ h ∈ Finset.Icc 2 4, ∑ s ∈ Finset.Icc 3 5,
      (((exampleWordFamily s).card : ℤ) - 2) ^ (h - 2)) = 13 ∧
    (∑ h ∈ Finset.Icc 2 4, ∑ s ∈ Finset.Icc 3 5,
      ((exampleWordFamily s).card - 2) ^ (h - 2)) = 11 :=
  ⟨isStrongNonOverlappingSet_iUnion_exampleWordFamily, exampleWordFamily_length,
    card_varDimMatricesFinset_example, by decide, by decide⟩

/-- Discrepancy witness on `exampleNonemptyWordFamily` (`s₀ = 3`, `m = 4`, `n = 5`, `|V 4| = 1`):
every width `s ∈ [3, 5]` is nonempty, `⋃ s ≤ 5, V s` is a strong non-overlapping set of length-`s`
words, and the constructed matrix set has cardinality `10`, whereas the unfiltered sum over
`2 ≤ h ≤ 4` and `3 ≤ s ≤ 5` evaluates to `11` over `ℤ`. -/
theorem unfiltered_card_discrepancy_exampleNonemptyWordFamily :
    (∀ s ∈ Finset.Icc 3 5, (exampleNonemptyWordFamily s).Nonempty) ∧
    List.IsStrongNonOverlappingSet
      (⋃ s ≤ 5, (exampleNonemptyWordFamily s : Set (List (Fin 4)))) ∧
    (∀ s ∈ Finset.Icc 3 5, ∀ w ∈ exampleNonemptyWordFamily s, w.length = s) ∧
    (varDimMatricesFinset exampleNonemptyWordFamily exampleTop exampleBottom 3 4 5).card = 10 ∧
    (∑ h ∈ Finset.Icc 2 4, ∑ s ∈ Finset.Icc 3 5,
      (((exampleNonemptyWordFamily s).card : ℤ) - 2) ^ (h - 2)) = 11 := by
  refine ⟨fun s hs ↦ ?_, ?_, exampleNonemptyWordFamily_length, ?_, by decide⟩
  · rcases mem_Icc_three_five_cases hs with rfl | rfl | rfl <;> decide
  · have hstrong : List.IsStrongNonOverlappingSet
        (((exampleV3 ∪ {[1, 3, 0, 0]} ∪ exampleV5 : Finset (List (Fin 4))) :
          Set (List (Fin 4)))) := by decide
    refine hstrong.mono fun w hw ↦ ?_
    rcases Set.mem_iUnion₂.mp hw with ⟨s, _, hws⟩
    rw [exampleNonemptyWordFamily_def] at hws
    split_ifs at hws with h3 h4 h5
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_coe.mp hws)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_coe.mp hws)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hws))
    · simp at hws
  · rw [card_varDimMatricesFinset exampleNonemptyWordFamily_length]
    · decide
    · intro s hs hcard
      rcases mem_Icc_three_five_cases hs with rfl | rfl | rfl <;> revert hcard <;> decide

end WorkedExample

end Papers.arxiv_2204_09365
