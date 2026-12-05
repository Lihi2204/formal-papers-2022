module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.Fig9GadgetsBCanon

/-!
# Figure 9 Reduction Gadget `(b)`

Induced-subgraph DP-colorability reduction for Figure 9 configuration `(b)` of Zhou–Zhu under
arbitrary allowed chords (any matching between `{v₂, v₃}` and `{v₅, v₇}` together with an optional
chord `v₁–v₁₀`) and general `(a, b)` satisfying `7 * b ≤ 2 * a`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2201_12028.isMultiDpColorable_fig9b`: unified `(a, b)` reducibility of Figure 9
  `(b)` for every allowed chord set.

## Source correspondence

Supports Lemma 4.8 in `2021-10-16.tex`:
* Lines 789–820 and Figure `2.png` `(b)`.

## Formalization notes

See `Papers/arxiv_2201_12028/README.md` (`## Formalization Notes`) regarding allowed chords
omitted by line 808 of the paper.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### General `(a, b)` Reduction for Figure 9 `(b)` -/

private lemma isMultiDpColorable_fig9b_no09 {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hsub : fig9bBaseGraph ≤ H) (hn09 : ¬ H.Adj 0 9)
    (hchord : ∀ u v : Fin 10, H.Adj u v → fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨
      (u ∈ ({1, 2} : Finset (Fin 10)) ∧ v ∈ ({4, 6} : Finset (Fin 10))) ∨
      (v ∈ ({1, 2} : Finset (Fin 10)) ∧ u ∈ ({4, 6} : Finset (Fin 10))))
    (hdeg12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (Finset.univ.filter fun v : Fin 10 ↦ v ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1)
    {b : ℕ} (hb : 2 ≤ b) {f : Fin 10 → ℕ}
    (hf3 : (7 * b + 1) / 2 ≤ f 3) (hf5 : (7 * b + 1) / 2 ≤ f 5)
    (hf7 : (7 * b + 1) / 2 - b ≤ f 7) (hf8 : (7 * b + 1) / 2 - b ≤ f 8)
    (hflo : ∀ i, (7 * b + 1) / 2 - 2 * b ≤ f i)
    (hf12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → (7 * b + 1) / 2 - b ≤ f u) :
    H.IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  let a₀ := (7 * b + 1) / 2
  have hn5_46 : ∀ v ∈ ({4, 5, 6} : Set (Fin 10)), v ≠ 5 → ¬ H.Adj 0 v := fun v hv hne hadj ↦ by
    rcases hv with rfl | rfl | rfl
    · rcases hchord 0 4 hadj with h | h | h | h <;> revert h <;> decide
    · exact hne rfl
    · rcases hchord 0 6 hadj with h | h | h | h <;> revert h <;> decide
  have hn15 : ¬ H.Adj 1 5 := fun hadj ↦ by
    rcases hchord 1 5 hadj with h | h | h | h <;> revert h <;> decide
  have hn25 : ¬ H.Adj 2 5 := fun hadj ↦ by
    rcases hchord 2 5 hadj with h | h | h | h <;> revert h <;> decide
  have hn3_46 : ∀ v ∈ ({4, 5, 6} : Set (Fin 10)), ¬ H.Adj 3 v := fun v hv hadj ↦ by
    rcases hv with rfl | rfl | rfl
    · rcases hchord 3 4 hadj with h | h | h | h <;> revert h <;> decide
    · rcases hchord 3 5 hadj with h | h | h | h <;> revert h <;> decide
    · rcases hchord 3 6 hadj with h | h | h | h <;> revert h <;> decide
  have hn7_46 : ∀ v ∈ ({4, 5, 6} : Set (Fin 10)), v ≠ 5 → ¬ H.Adj 7 v := fun v hv hne hadj ↦ by
    rcases hv with rfl | rfl | rfl
    · rcases hchord 7 4 hadj with h | h | h | h <;> revert h <;> decide
    · exact hne rfl
    · rcases hchord 7 6 hadj with h | h | h | h <;> revert h <;> decide
  have hn8_46 : ∀ v ∈ ({4, 5, 6} : Set (Fin 10)), ¬ H.Adj 8 v := fun v hv hadj ↦ by
    rcases hv with rfl | rfl | rfl <;>
      (rcases hchord 8 _ hadj with h | h | h | h <;> revert h <;> decide)
  have hn9_46 : ∀ v ∈ ({4, 5, 6} : Set (Fin 10)), ¬ H.Adj 9 v := fun v hv hadj ↦ by
    rcases hv with rfl | rfl | rfl <;>
      (rcases hchord 9 _ hadj with h | h | h | h <;> revert h <;> decide)
  have hn46 : ¬ H.Adj 4 6 := fun hadj ↦ by
    rcases hchord 4 6 hadj with h | h | h | h <;> revert h <;> decide
  have hn79 : ¬ H.Adj 7 9 := fun hadj ↦ by
    rcases hchord 7 9 hadj with h | h | h | h <;> revert h <;> decide
  have hn078 : ∀ v ∈ ({7, 8, 9} : Set (Fin 10)), ¬ H.Adj 0 v := fun v hv hadj ↦ by
    rcases hv with rfl | rfl | rfl
    · rcases hchord 0 7 hadj with h | h | h | h <;> revert h <;> decide
    · rcases hchord 0 8 hadj with h | h | h | h <;> revert h <;> decide
    · exact hn09 hadj
  have hn178 : ∀ v ∈ ({7, 8, 9} : Set (Fin 10)), ¬ H.Adj 1 v := fun v hv hadj ↦ by
    rcases hv with rfl | rfl | rfl <;>
      (rcases hchord 1 _ hadj with h | h | h | h <;> revert h <;> decide)
  have hn278 : ∀ v ∈ ({7, 8, 9} : Set (Fin 10)), ¬ H.Adj 2 v := fun v hv hadj ↦ by
    rcases hv with rfl | rfl | rfl <;>
      (rcases hchord 2 _ hadj with h | h | h | h <;> revert h <;> decide)
  have hn3_89 : ∀ v ∈ ({7, 8, 9} : Set (Fin 10)), v ≠ 7 → ¬ H.Adj 3 v := fun v hv hne hadj ↦ by
    rcases hv with rfl | rfl | rfl
    · exact hne rfl
    · rcases hchord 3 8 hadj with h | h | h | h <;> revert h <;> decide
    · rcases hchord 3 9 hadj with h | h | h | h <;> revert h <;> decide
  have hn01 : ¬ H.Adj 0 1 := fun h ↦ by
    rcases hchord 0 1 h with x | x | x | x <;> revert x <;> decide
  have hn02 : ¬ H.Adj 0 2 := fun h ↦ by
    rcases hchord 0 2 h with x | x | x | x <;> revert x <;> decide
  have hn12 : ¬ H.Adj 1 2 := fun h ↦ by
    rcases hchord 1 2 h with x | x | x | x <;> revert x <;> decide
  let f₀ : Fin 10 → ℕ := fun v ↦
    if v = 3 ∨ v = 5 then a₀
    else if v = 7 ∨ v = 8 then a₀ - b
    else if (v = 1 ∨ v = 2) ∧ ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj v w then a₀ - b
    else a₀ - 2 * b
  have hf₀_le : ∀ v : Fin 10, f₀ v ≤ f v := fun v ↦ by
    rcases (by decide : ∀ v : Fin 10, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨
        v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9) v with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv : f₀ 0 = a₀ - 2 * b := by simp [f₀]
      rw [hv]; exact hflo 0
    · by_cases h1 : ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 1 w
      · have h1' : H.Adj 1 4 ∨ H.Adj 1 6 := by simpa using h1
        have hv : f₀ 1 = a₀ - b := by simp [f₀, h1']
        rw [hv]; exact hf12 1 (by decide) h1
      · have h1' : ¬ (H.Adj 1 4 ∨ H.Adj 1 6) := by simpa using h1
        have hv : f₀ 1 = a₀ - 2 * b := by simp [f₀, h1']
        rw [hv]; exact hflo 1
    · by_cases h2 : ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 2 w
      · have h2' : H.Adj 2 4 ∨ H.Adj 2 6 := by simpa using h2
        have hv : f₀ 2 = a₀ - b := by simp [f₀, h2']
        rw [hv]; exact hf12 2 (by decide) h2
      · have h2' : ¬ (H.Adj 2 4 ∨ H.Adj 2 6) := by simpa using h2
        have hv : f₀ 2 = a₀ - 2 * b := by simp [f₀, h2']
        rw [hv]; exact hflo 2
    · have hv : f₀ 3 = a₀ := by simp [f₀]
      rw [hv]; exact hf3
    · have hv : f₀ 4 = a₀ - 2 * b := by simp [f₀]
      rw [hv]; exact hflo 4
    · have hv : f₀ 5 = a₀ := by simp [f₀]
      rw [hv]; exact hf5
    · have hv : f₀ 6 = a₀ - 2 * b := by simp [f₀]
      rw [hv]; exact hflo 6
    · have hv : f₀ 7 = a₀ - b := by simp [f₀]
      rw [hv]; exact hf7
    · have hv : f₀ 8 = a₀ - b := by simp [f₀]
      rw [hv]; exact hf8
    · have hv : f₀ 9 = a₀ - 2 * b := by simp [f₀]
      rw [hv]; exact hflo 9
  let f₁ : Fin 10 → ℕ := fun v ↦ if v = 5 then 2 * b else f₀ v
  intro C ℋ hcov
  refine IsMultiDpColorable.mono_left hf₀_le
    (isMultiDpColorable_of_deleteEdge_avoid (G := H) (u := 5) (w := 0) (by decide)
      (f := f₀) (g := fun _ ↦ b) (f' := f₁) (fun v ↦ ?_) ?_) ℋ hcov
  · by_cases hv : v = 5
    · subst hv; simp only [f₁, f₀, ↓reduceIte]; dsimp [a₀]; omega
    · simp [f₁, hv]
  let H' := H.deleteEdges {s(5, 0)}
  let T₁ : Set (Fin 10) := {4, 5, 6}
  let T₂ : Set (Fin 10) := {7, 8, 9}
  let f₂ : Fin 10 → ℕ := fun v ↦
    if v = 3 then a₀ else if v = 8 then a₀ - b else a₀ - 2 * b
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_induce_univ (G := H') (f := f₁) (g := fun _ ↦ b) ?_) ℋ₁ hcov₁
  intro C₂ ℋ₂ hcov₂
  refine (isMultiDpColorable_induce_of_color_subset (G := H') T₁ Set.univ (fun _ _ ↦ trivial)
    (f := f₁) (g := fun _ ↦ b) (f' := f₂) (fun v hv ↦ ?_) ?_ ?_) ℋ₂ hcov₂
  · have hnb_sub : (H'.neighborFinset v).filter (· ∈ T₁) ⊆
        if v = 1 ∨ v = 2 then Finset.univ.filter (fun w : Fin 10 ↦
          w ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj v w)
        else if v = 7 then {5} else ∅ := fun w hw ↦ by
      obtain ⟨hadj, hwT⟩ := Finset.mem_filter.mp hw
      have hadj' := (H'.mem_neighborFinset v w).mp hadj
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj'
      rcases hadj' with ⟨hvw, hne50⟩
      rcases (by decide : ∀ v : Fin 10, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨
          v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9) v with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hwT with rfl | rfl | rfl
        · exact absurd hvw (hn5_46 4 (by simp) (by decide))
        · exact absurd (Sym2.eq_swap (a := 0) (b := 5)) hne50
        · exact absurd hvw (hn5_46 6 (by simp) (by decide))
      · rcases hwT with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hvw⟩
        · exact absurd hvw hn15
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hvw⟩
      · rcases hwT with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hvw⟩
        · exact absurd hvw hn25
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hvw⟩
      · exact absurd hvw (hn3_46 w hwT)
      · simp [T₁] at hv
      · simp [T₁] at hv
      · simp [T₁] at hv
      · rcases hwT with rfl | rfl | rfl
        · exact absurd hvw (hn7_46 4 (by simp) (by decide))
        · simp
        · exact absurd hvw (hn7_46 6 (by simp) (by decide))
      · exact absurd hvw (hn8_46 w hwT)
      · exact absurd hvw (hn9_46 w hwT)
    have hcard_le : ((H'.neighborFinset v).filter (· ∈ T₁)).card ≤
        if v = 1 ∨ v = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj v w then 1 else 0)
        else if v = 7 then 1 else 0 := by
      by_cases hv12 : v = 1 ∨ v = 2
      · simp only [hv12, ↓reduceIte] at hnb_sub ⊢
        split_ifs with hex
        · have hvmem : v ∈ ({1, 2} : Finset (Fin 10)) := by rcases hv12 with rfl | rfl <;> decide
          exact (Finset.card_le_card hnb_sub).trans (hdeg12 v hvmem)
        · have hEmp : (H'.neighborFinset v).filter (· ∈ T₁) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun w hw ↦ by
              have hw' := Finset.mem_filter.mp (hnb_sub hw)
              exact hex ⟨w, hw'.2.1, hw'.2.2⟩
          rw [hEmp, Finset.card_empty]
      · simp only [hv12, ↓reduceIte] at hnb_sub ⊢
        split_ifs with hv7
        · exact (Finset.card_le_card hnb_sub).trans (by simp [hv7])
        · exact (Finset.card_le_card hnb_sub).trans (by simp [hv7])
    have hsum : ∑ _u ∈ (H'.neighborFinset v).filter (· ∈ T₁), b ≤
        b * (if v = 1 ∨ v = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj v w then 1 else 0)
        else if v = 7 then 1 else 0) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left b hcard_le
    refine le_trans ?_ (Nat.sub_le_sub_left hsum (f₁ v))
    rcases (by decide : ∀ v : Fin 10, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨
        v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9) v with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hf2 : f₂ 0 = a₀ - 2 * b := by simp [f₂]
      have hf1 : f₁ 0 = a₀ - 2 * b := by simp [f₁, f₀]
      have hs : b * (if (0 : Fin 10) = 1 ∨ (0 : Fin 10) = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 0 w then 1 else 0)
          else if (0 : Fin 10) = 7 then 1 else 0) = 0 := by simp
      rw [hf2, hf1, hs]; omega
    · by_cases h1 : ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 1 w
      · have h1' : H.Adj 1 4 ∨ H.Adj 1 6 := by simpa using h1
        have hf2 : f₂ 1 = a₀ - 2 * b := by simp [f₂]
        have hf1 : f₁ 1 = a₀ - b := by simp [f₁, f₀, h1']
        have hs : b * (if (1 : Fin 10) = 1 ∨ (1 : Fin 10) = 2 then
            (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 1 w then 1 else 0)
            else if (1 : Fin 10) = 7 then 1 else 0) = b := by simp [h1']
        rw [hf2, hf1, hs]; omega
      · have h1' : ¬ (H.Adj 1 4 ∨ H.Adj 1 6) := by simpa using h1
        have hf2 : f₂ 1 = a₀ - 2 * b := by simp [f₂]
        have hf1 : f₁ 1 = a₀ - 2 * b := by simp [f₁, f₀, h1']
        have hs : b * (if (1 : Fin 10) = 1 ∨ (1 : Fin 10) = 2 then
            (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 1 w then 1 else 0)
            else if (1 : Fin 10) = 7 then 1 else 0) = 0 := by simp [h1']
        rw [hf2, hf1, hs]; omega
    · by_cases h2 : ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 2 w
      · have h2' : H.Adj 2 4 ∨ H.Adj 2 6 := by simpa using h2
        have hf2 : f₂ 2 = a₀ - 2 * b := by simp [f₂]
        have hf1 : f₁ 2 = a₀ - b := by simp [f₁, f₀, h2']
        have hs : b * (if (2 : Fin 10) = 1 ∨ (2 : Fin 10) = 2 then
            (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 2 w then 1 else 0)
            else if (2 : Fin 10) = 7 then 1 else 0) = b := by simp [h2']
        rw [hf2, hf1, hs]; omega
      · have h2' : ¬ (H.Adj 2 4 ∨ H.Adj 2 6) := by simpa using h2
        have hf2 : f₂ 2 = a₀ - 2 * b := by simp [f₂]
        have hf1 : f₁ 2 = a₀ - 2 * b := by simp [f₁, f₀, h2']
        have hs : b * (if (2 : Fin 10) = 1 ∨ (2 : Fin 10) = 2 then
            (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 2 w then 1 else 0)
            else if (2 : Fin 10) = 7 then 1 else 0) = 0 := by simp [h2']
        rw [hf2, hf1, hs]; omega
    · have hf2 : f₂ 3 = a₀ := by simp [f₂]
      have hf1 : f₁ 3 = a₀ := by simp [f₁, f₀]
      have hs : b * (if (3 : Fin 10) = 1 ∨ (3 : Fin 10) = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 3 w then 1 else 0)
          else if (3 : Fin 10) = 7 then 1 else 0) = 0 := by simp
      rw [hf2, hf1, hs]; omega
    · simp [T₁] at hv
    · simp [T₁] at hv
    · simp [T₁] at hv
    · have hf2 : f₂ 7 = a₀ - 2 * b := by simp [f₂]
      have hf1 : f₁ 7 = a₀ - b := by simp [f₁, f₀]
      have hs : b * (if (7 : Fin 10) = 1 ∨ (7 : Fin 10) = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 7 w then 1 else 0)
          else if (7 : Fin 10) = 7 then 1 else 0) = b := by simp
      rw [hf2, hf1, hs]; omega
    · have hf2 : f₂ 8 = a₀ - b := by simp [f₂]
      have hf1 : f₁ 8 = a₀ - b := by simp [f₁, f₀]
      have hs : b * (if (8 : Fin 10) = 1 ∨ (8 : Fin 10) = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 8 w then 1 else 0)
          else if (8 : Fin 10) = 7 then 1 else 0) = 0 := by simp
      rw [hf2, hf1, hs]; omega
    · have hf2 : f₂ 9 = a₀ - 2 * b := by simp [f₂]
      have hf1 : f₁ 9 = a₀ - 2 * b := by simp [f₁, f₀]
      have hs : b * (if (9 : Fin 10) = 1 ∨ (9 : Fin 10) = 2 then
          (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 9 w then 1 else 0)
          else if (9 : Fin 10) = 7 then 1 else 0) = 0 := by simp
      rw [hf2, hf1, hs]; omega
  · have h45 : H'.Adj 4 5 := ⟨hsub (by decide : fig9bBaseGraph.Adj 4 5), by decide⟩
    have h65 : H'.Adj 6 5 := ⟨hsub (by decide : fig9bBaseGraph.Adj 6 5), by decide⟩
    have hn46' : ¬ H'.Adj 4 6 := fun h ↦ hn46 h.1
    have hn64' : ¬ H'.Adj 6 4 := fun h ↦ hn46 h.1.symm
    let e₁ : pathGraph 3 ≃g H'.induce T₁ :=
      { toFun := fun i ↦ if i = 0 then ⟨4, by simp [T₁]⟩ else
          if i = 1 then ⟨5, by simp [T₁]⟩ else ⟨6, by simp [T₁]⟩
        invFun := fun u ↦ if u.1 = 4 then 0 else if u.1 = 5 then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun u ↦ by rcases u with ⟨u, rfl | rfl | rfl⟩ <;> rfl
        map_rel_iff' := fun {x y} ↦ by
          fin_cases x <;> fin_cases y <;>
            simp [pathGraph_adj, h45, h45.symm, h65, h65.symm, hn46', hn64'] }
    intro C₃ ℋ₃ hcov₃
    exact isMultiDpColorable_induce_p3_x_2b_x (x := a₀ - 2 * b) (b := b)
      (by dsimp [a₀]; omega) (by dsimp [a₀]; omega) e₁ (f := f₁) (g := fun _ ↦ b)
      (by simp [e₁, f₁, f₀]) (by simp [e₁, f₁]) (by simp [e₁, f₁, f₀])
      (fun _ ↦ rfl) ℋ₃ hcov₃
  · let f₃ : Fin 10 → ℕ := fun v ↦ if v = 3 then a₀ - b else a₀ - 2 * b
    intro C₃ ℋ₃ hcov₃
    refine (isMultiDpColorable_induce_of_color_subset (G := H') T₂ (Set.univ \ T₁)
      (fun u hu ↦ by rcases hu with rfl | rfl | rfl <;> simp [T₁])
      (f := f₂) (g := fun _ ↦ b) (f' := f₃) (fun v hv ↦ ?_) ?_ ?_) ℋ₃ hcov₃
    · have hv03 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
        fin_cases v <;> simp [T₁, T₂] at hv ⊢
      have hsub2 : (H'.neighborFinset v).filter (· ∈ T₂) ⊆ if v = 3 then {7} else ∅ :=
        fun w hw ↦ by
          obtain ⟨hadj, hwT⟩ := Finset.mem_filter.mp hw
          have hvw := ((H'.mem_neighborFinset v w).mp hadj).1
          rcases hv03 with rfl | rfl | rfl | rfl
          · exact absurd hvw (hn078 w hwT)
          · exact absurd hvw (hn178 w hwT)
          · exact absurd hvw (hn278 w hwT)
          · by_cases hw7 : w = 7
            · simp [hw7]
            · exact absurd hvw (hn3_89 w hwT hw7)
      have hsum2 : ∑ _u ∈ (H'.neighborFinset v).filter (· ∈ T₂), b ≤ if v = 3 then b else 0 := by
        refine (Finset.sum_le_sum_of_subset hsub2).trans ?_
        split_ifs <;> simp
      refine le_trans ?_ (Nat.sub_le_sub_left hsum2 (f₂ v))
      rcases hv03 with rfl | rfl | rfl | rfl <;> simp [f₂, f₃]
    · have h78 : H'.Adj 7 8 := ⟨hsub (by decide : fig9bBaseGraph.Adj 7 8), by decide⟩
      have h98 : H'.Adj 9 8 := ⟨hsub (by decide : fig9bBaseGraph.Adj 9 8), by decide⟩
      have hn79' : ¬ H'.Adj 7 9 := fun h ↦ hn79 h.1
      have hn97' : ¬ H'.Adj 9 7 := fun h ↦ hn79 h.1.symm
      let e₂ : pathGraph 3 ≃g H'.induce T₂ :=
        { toFun := fun i ↦ if i = 0 then ⟨7, by simp [T₂]⟩ else
            if i = 1 then ⟨8, by simp [T₂]⟩ else ⟨9, by simp [T₂]⟩
          invFun := fun u ↦ if u.1 = 7 then 0 else if u.1 = 8 then 1 else 2
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun u ↦ by rcases u with ⟨u, rfl | rfl | rfl⟩ <;> rfl
          map_rel_iff' := fun {x y} ↦ by
            fin_cases x <;> fin_cases y <;>
              simp [pathGraph_adj, h78, h78.symm, h98, h98.symm, hn79', hn97'] }
      intro C₄ ℋ₄ hcov₄
      exact isMultiDpColorable_induce_p3_x_2b_x (x := a₀ - 2 * b) (b := b)
        (by dsimp [a₀]; omega) (by dsimp [a₀]; omega) e₂ (f := f₂) (g := fun _ ↦ b)
        (by simp [e₂, f₂]) (by simp [e₂, f₂]; dsimp [a₀]; omega) (by simp [e₂, f₂])
        (fun _ ↦ rfl) ℋ₄ hcov₄
    · have h03 : H'.Adj 0 3 := ⟨hsub (by decide : fig9bBaseGraph.Adj 0 3), by decide⟩
      have h13 : H'.Adj 1 3 := ⟨hsub (by decide : fig9bBaseGraph.Adj 1 3), by decide⟩
      have h23 : H'.Adj 2 3 := ⟨hsub (by decide : fig9bBaseGraph.Adj 2 3), by decide⟩
      have hn01' : ¬ H'.Adj 0 1 := fun h ↦ hn01 h.1
      have hn10' : ¬ H'.Adj 1 0 := fun h ↦ hn01 h.1.symm
      have hn02' : ¬ H'.Adj 0 2 := fun h ↦ hn02 h.1
      have hn20' : ¬ H'.Adj 2 0 := fun h ↦ hn02 h.1.symm
      have hn12' : ¬ H'.Adj 1 2 := fun h ↦ hn12 h.1
      have hn21' : ¬ H'.Adj 2 1 := fun h ↦ hn12 h.1.symm
      have hS₂_eq : (Set.univ \ T₁) \ T₂ = ({0, 1, 2, 3} : Set (Fin 10)) := by
        ext x; fin_cases x <;> simp [T₁, T₂]
      let e₃ : starGraph (3 : Fin 4) ≃g H'.induce ((Set.univ \ T₁) \ T₂) :=
        { toFun := fun i ↦ ⟨i.castLE (by decide), by rw [hS₂_eq]; fin_cases i <;> simp⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨u.1, by
            have hu' : u ∈ ({0, 1, 2, 3} : Set (Fin 10)) := hS₂_eq ▸ hu
            rcases hu' with rfl | rfl | rfl | rfl <;> decide⟩
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
          map_rel_iff' := fun {x y} ↦ by
            fin_cases x <;> fin_cases y <;>
              simp [starGraph_adj, h03, h03.symm, h13, h13.symm, h23, h23.symm,
                hn01', hn10', hn02', hn20', hn12', hn21'] }
      have hstar : (starGraph (3 : Fin 4)).IsMultiDpColorable
          (fun i : Fin 4 ↦ f₃ (e₃ i).1) (fun _ ↦ b) := by
        have hf : (fun i : Fin 4 ↦ f₃ (e₃ i).1) =
            ![a₀ - 2 * b, a₀ - 2 * b, a₀ - 2 * b, a₀ - b] := by
          funext i; fin_cases i <;> rfl
        rw [hf]
        exact fun C₅ ℋ₅ hcov₅ ↦ isMultiDpColorable_starThree_fin (a := a₀) (b := b)
          (by dsimp [a₀]; omega) ℋ₅ hcov₅
      exact fun C₄ ℋ₄ hcov₄ ↦
        ((SimpleGraph.Iso.isMultiDpColorable_iff e₃
          (f := fun u ↦ f₃ u.1) (g := fun _ ↦ b)).mp hstar) ℋ₄ hcov₄

private lemma erase_to_b_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S S' : Set V}
    [DecidablePred (· ∈ S')]
    {v₀ : V} (hv₀ : v₀ ∈ S) (hEq : S \ {v₀} = S') {f : V → ℕ}
    (hsafe : ∑ _u ∈ (G.neighborFinset v₀).filter (· ∈ S'), (1 : ℕ) + 1 ≤ f v₀)
    (hInd : (G.induce S').IsMultiDpColorable (fun u ↦ f u.1) (fun _ ↦ 1)) :
    (G.induce S).IsMultiDpColorable (fun u ↦ f u.1) (fun _ ↦ 1) := by
  classical
  refine isMultiDpColorable_induce_of_erase_safe (S := S) (v₀ := v₀) (f := f) (g := fun _ ↦ 1)
    hv₀ ?_ ?_
  · have hfeq : (G.neighborFinset v₀).filter (· ∈ S \ {v₀}) =
        (G.neighborFinset v₀).filter (· ∈ S') := by ext x; simp [hEq]
    rwa [hfeq]
  · rw [hEq]; exact hInd

private lemma isMultiDpColorable_fig9b_b_one {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hchord : ∀ u v : Fin 10, H.Adj u v → fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨
      (u ∈ ({1, 2} : Finset (Fin 10)) ∧ v ∈ ({4, 6} : Finset (Fin 10))) ∨
      (v ∈ ({1, 2} : Finset (Fin 10)) ∧ u ∈ ({4, 6} : Finset (Fin 10))))
    (hdeg12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (Finset.univ.filter fun v : Fin 10 ↦ v ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1)
    {f : Fin 10 → ℕ} (hf3 : 4 ≤ f 3) (hf5 : 4 ≤ f 5) (hf7 : 3 ≤ f 7) (hf8 : 3 ≤ f 8)
    (hflo : ∀ i, 2 ≤ f i) (hf09 : H.Adj 0 9 → 3 ≤ f 0 ∧ 3 ≤ f 9)
    (hf12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → 3 ≤ f u) :
    H.IsMultiDpColorable f (fun _ ↦ 1) := by
  classical
  let S₀ : Set (Fin 10) := Set.univ
  let S₁ : Set (Fin 10) := (↑({0, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₂ : Set (Fin 10) := (↑({0, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₃ : Set (Fin 10) := (↑({0, 3, 5, 6, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₄ : Set (Fin 10) := (↑({0, 3, 5, 7, 8, 9} : Finset (Fin 10)) : Set (Fin 10))
  let S₅ : Set (Fin 10) := (↑({0, 3, 5, 7, 8} : Finset (Fin 10)) : Set (Fin 10))
  let S₆ : Set (Fin 10) := (↑({0, 3, 5, 7} : Finset (Fin 10)) : Set (Fin 10))
  let S₇ : Set (Fin 10) := (↑({0, 3, 5} : Finset (Fin 10)) : Set (Fin 10))
  let S₈ : Set (Fin 10) := (↑({0, 5} : Finset (Fin 10)) : Set (Fin 10))
  let S₉ : Set (Fin 10) := (↑({0} : Finset (Fin 10)) : Set (Fin 10))
  intro C ℋ hcov
  refine (isMultiDpColorable_of_induce_univ (G := H) (f := f) (g := fun _ ↦ 1) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (erase_to_b_one (S := S₀) (S' := S₁) (v₀ := 1) trivial
    (by ext x; fin_cases x <;> simp [S₀, S₁]) ?_ ?_) ℋ₁ hcov₁
  · have hsub1 : (H.neighborFinset 1).filter (· ∈ S₁) ⊆
        {3} ∪ Finset.univ.filter fun w : Fin 10 ↦ w ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj 1 w :=
      fun w hw ↦ by
        have h1w := (H.mem_neighborFinset 1 w).mp (Finset.mem_filter.mp hw).1
        rcases hchord 1 w h1w with hb | h09 | ⟨_, hw46⟩ | ⟨_, h46⟩
        · have hw3 : w = 3 := (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 1 w → w = 3) w hb
          simp [hw3]
        · exact False.elim ((by decide : ∀ w : Fin 10, s(1, w) = s(0, 9) → False) w h09)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw46, h1w⟩)
        · exact False.elim ((by decide : (1 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum1 : ∑ _w ∈ (H.neighborFinset 1).filter (· ∈ S₁), (1 : ℕ) ≤
        1 + (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 1 w then 1 else 0) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      refine (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _ |>.trans ?_)
      simp only [Finset.card_singleton]
      split_ifs with h
      · exact Nat.add_le_add_left (hdeg12 1 (by decide)) 1
      · have hEmp : (Finset.univ.filter fun w : Fin 10 ↦
            w ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj 1 w) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun w hw ↦ h ⟨w, (Finset.mem_filter.mp hw).2⟩
        rw [hEmp, Finset.card_empty]
    change ∑ _w ∈ (H.neighborFinset 1).filter (· ∈ S₁), (1 : ℕ) + 1 ≤ f 1
    by_cases h1 : ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 1 w
    · simp only [h1, ↓reduceIte] at hsum1; have := hf12 1 (by decide) h1; omega
    · simp only [h1, ↓reduceIte, add_zero] at hsum1; have := hflo 1; omega
  intro C₂ ℋ₂ hcov₂
  refine (erase_to_b_one (S := S₁) (S' := S₂) (v₀ := 2) (by simp [S₁])
    (by ext x; fin_cases x <;> simp [S₁, S₂]) ?_ ?_) ℋ₂ hcov₂
  · have hsub2 : (H.neighborFinset 2).filter (· ∈ S₂) ⊆
        {3} ∪ Finset.univ.filter fun w : Fin 10 ↦ w ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj 2 w :=
      fun w hw ↦ by
        have h2w := (H.mem_neighborFinset 2 w).mp (Finset.mem_filter.mp hw).1
        rcases hchord 2 w h2w with hb | h09 | ⟨_, hw46⟩ | ⟨_, h46⟩
        · have hw3 : w = 3 := (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 2 w → w = 3) w hb
          simp [hw3]
        · exact False.elim ((by decide : ∀ w : Fin 10, s(2, w) = s(0, 9) → False) w h09)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw46, h2w⟩)
        · exact False.elim ((by decide : (2 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum2 : ∑ _w ∈ (H.neighborFinset 2).filter (· ∈ S₂), (1 : ℕ) ≤
        1 + (if ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 2 w then 1 else 0) := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      refine (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _ |>.trans ?_)
      simp only [Finset.card_singleton]
      split_ifs with h
      · exact Nat.add_le_add_left (hdeg12 2 (by decide)) 1
      · have hEmp : (Finset.univ.filter fun w : Fin 10 ↦
            w ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj 2 w) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun w hw ↦ h ⟨w, (Finset.mem_filter.mp hw).2⟩
        rw [hEmp, Finset.card_empty]
    change ∑ _w ∈ (H.neighborFinset 2).filter (· ∈ S₂), (1 : ℕ) + 1 ≤ f 2
    by_cases h2 : ∃ w ∈ ({4, 6} : Finset (Fin 10)), H.Adj 2 w
    · simp only [h2, ↓reduceIte] at hsum2; have := hf12 2 (by decide) h2; omega
    · simp only [h2, ↓reduceIte, add_zero] at hsum2; have := hflo 2; omega
  intro C₄ ℋ₄ hcov₄
  refine (erase_to_b_one (S := S₂) (S' := S₃) (v₀ := 4) (by simp [S₂])
    (by ext x; fin_cases x <;> simp [S₂, S₃]) ?_ ?_) ℋ₄ hcov₄
  · have hsub4 : (H.neighborFinset 4).filter (· ∈ S₃) ⊆ {5} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have h4w := (H.mem_neighborFinset 4 w).mp hadj
      rcases hchord 4 w h4w with hb | h09 | ⟨h12, _⟩ | ⟨hw12, _⟩
      · have hw5 : w = 5 := (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 4 w → w = 5) w hb
        simp [hw5]
      · exact False.elim ((by decide : ∀ w : Fin 10, s(4, w) = s(0, 9) → False) w h09)
      · exact False.elim ((by decide : (4 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · rcases by simpa using hw12 with rfl | rfl <;> simp [S₃] at hmem
    have hsum4 : ∑ _w ∈ (H.neighborFinset 4).filter (· ∈ S₃), (1 : ℕ) ≤ 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hsub4).trans (by simp)
    change ∑ _w ∈ (H.neighborFinset 4).filter (· ∈ S₃), (1 : ℕ) + 1 ≤ f 4
    have := hflo 4; omega
  intro C₆ ℋ₆ hcov₆
  refine (erase_to_b_one (S := S₃) (S' := S₄) (v₀ := 6) (by simp [S₃])
    (by ext x; fin_cases x <;> simp [S₃, S₄]) ?_ ?_) ℋ₆ hcov₆
  · have hsub6 : (H.neighborFinset 6).filter (· ∈ S₄) ⊆ {5} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have h6w := (H.mem_neighborFinset 6 w).mp hadj
      rcases hchord 6 w h6w with hb | h09 | ⟨h12, _⟩ | ⟨hw12, _⟩
      · have hw5 : w = 5 := (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 6 w → w = 5) w hb
        simp [hw5]
      · exact False.elim ((by decide : ∀ w : Fin 10, s(6, w) = s(0, 9) → False) w h09)
      · exact False.elim ((by decide : (6 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · rcases by simpa using hw12 with rfl | rfl <;> simp [S₄] at hmem
    have hsum6 : ∑ _w ∈ (H.neighborFinset 6).filter (· ∈ S₄), (1 : ℕ) ≤ 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hsub6).trans (by simp)
    change ∑ _w ∈ (H.neighborFinset 6).filter (· ∈ S₄), (1 : ℕ) + 1 ≤ f 6
    have := hflo 6; omega
  intro C₉ ℋ₉ hcov₉
  refine (erase_to_b_one (S := S₄) (S' := S₅) (v₀ := 9) (by simp [S₄])
    (by ext x; fin_cases x <;> simp [S₄, S₅]) ?_ ?_) ℋ₉ hcov₉
  · have hsub9 : (H.neighborFinset 9).filter (· ∈ S₅) ⊆
        if H.Adj 0 9 then {0, 8} else {8} := fun w hw ↦ by
      obtain ⟨hadj, _⟩ := Finset.mem_filter.mp hw
      have h9w := (H.mem_neighborFinset 9 w).mp hadj
      rcases hchord 9 w h9w with hb | h09 | ⟨h12, _⟩ | ⟨_, h46⟩
      · have hw8 : w = 8 := (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 9 w → w = 8) w hb
        subst hw8; split_ifs <;> simp
      · have hw0 : w = 0 := (by decide : ∀ w : Fin 10, s(9, w) = s(0, 9) → w = 0) w h09
        subst hw0; simp [h9w.symm]
      · exact False.elim ((by decide : (9 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · exact False.elim ((by decide : (9 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum9 : ∑ _w ∈ (H.neighborFinset 9).filter (· ∈ S₅), (1 : ℕ) ≤
        if H.Adj 0 9 then 2 else 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      refine (Finset.card_le_card hsub9).trans ?_
      split_ifs <;> simp
    change ∑ _w ∈ (H.neighborFinset 9).filter (· ∈ S₅), (1 : ℕ) + 1 ≤ f 9
    by_cases h09 : H.Adj 0 9
    · simp only [h09, ↓reduceIte] at hsum9; have := (hf09 h09).2; omega
    · simp only [h09, ↓reduceIte] at hsum9; have := hflo 9; omega
  intro C₈ ℋ₈ hcov₈
  refine (erase_to_b_one (S := S₅) (S' := S₆) (v₀ := 8) (by simp [S₅])
    (by ext x; fin_cases x <;> simp [S₅, S₆]) ?_ ?_) ℋ₈ hcov₈
  · have hsub8 : (H.neighborFinset 8).filter (· ∈ S₆) ⊆ {7} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have h8w := (H.mem_neighborFinset 8 w).mp hadj
      rcases hchord 8 w h8w with hb | h09 | ⟨h12, _⟩ | ⟨_, h46⟩
      · rcases (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 8 w → w = 7 ∨ w = 9) w hb with
          rfl | rfl
        · simp
        · simp [S₆] at hmem
      · exact False.elim ((by decide : ∀ w : Fin 10, s(8, w) = s(0, 9) → False) w h09)
      · exact False.elim ((by decide : (8 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · exact False.elim ((by decide : (8 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum8 : ∑ _w ∈ (H.neighborFinset 8).filter (· ∈ S₆), (1 : ℕ) ≤ 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hsub8).trans (by simp)
    change ∑ _w ∈ (H.neighborFinset 8).filter (· ∈ S₆), (1 : ℕ) + 1 ≤ f 8
    omega
  intro C₇ ℋ₇ hcov₇
  refine (erase_to_b_one (S := S₆) (S' := S₇) (v₀ := 7) (by simp [S₆])
    (by ext x; fin_cases x <;> simp [S₆, S₇]) ?_ ?_) ℋ₇ hcov₇
  · have hsub7 : (H.neighborFinset 7).filter (· ∈ S₇) ⊆ {3, 5} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have h7w := (H.mem_neighborFinset 7 w).mp hadj
      rcases hchord 7 w h7w with hb | h09 | ⟨h12, _⟩ | ⟨_, h46⟩
      · rcases (by decide : ∀ w : Fin 10, fig9bBaseGraph.Adj 7 w → w = 3 ∨ w = 5 ∨ w = 8) w hb with
          rfl | rfl | rfl
        · simp
        · simp
        · simp [S₇] at hmem
      · exact False.elim ((by decide : ∀ w : Fin 10, s(7, w) = s(0, 9) → False) w h09)
      · exact False.elim ((by decide : (7 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · exact False.elim ((by decide : (7 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum7 : ∑ _w ∈ (H.neighborFinset 7).filter (· ∈ S₇), (1 : ℕ) ≤ 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hsub7).trans (by simp)
    change ∑ _w ∈ (H.neighborFinset 7).filter (· ∈ S₇), (1 : ℕ) + 1 ≤ f 7
    omega
  intro C₃ ℋ₃ hcov₃
  refine (erase_to_b_one (S := S₇) (S' := S₈) (v₀ := 3) (by simp [S₇])
    (by ext x; fin_cases x <;> simp [S₇, S₈]) ?_ ?_) ℋ₃ hcov₃
  · have hsub3 : (H.neighborFinset 3).filter (· ∈ S₈) ⊆ {0} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have h3w := (H.mem_neighborFinset 3 w).mp hadj
      rcases hchord 3 w h3w with hb | h09 | ⟨h12, _⟩ | ⟨_, h46⟩
      · rcases (by decide :
            ∀ w : Fin 10, fig9bBaseGraph.Adj 3 w → w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 7) w hb with
          rfl | rfl | rfl | rfl
        · simp
        · simp [S₈] at hmem
        · simp [S₈] at hmem
        · simp [S₈] at hmem
      · exact False.elim ((by decide : ∀ w : Fin 10, s(3, w) = s(0, 9) → False) w h09)
      · exact False.elim ((by decide : (3 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · exact False.elim ((by decide : (3 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum3 : ∑ _w ∈ (H.neighborFinset 3).filter (· ∈ S₈), (1 : ℕ) ≤ 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hsub3).trans (by simp)
    change ∑ _w ∈ (H.neighborFinset 3).filter (· ∈ S₈), (1 : ℕ) + 1 ≤ f 3
    omega
  intro C₅ ℋ₅ hcov₅
  refine (erase_to_b_one (S := S₈) (S' := S₉) (v₀ := 5) (by simp [S₈])
    (by ext x; fin_cases x <;> simp [S₈, S₉]) ?_ ?_) ℋ₅ hcov₅
  · have hsub5 : (H.neighborFinset 5).filter (· ∈ S₉) ⊆ {0} := fun w hw ↦ by
      obtain ⟨hadj, hmem⟩ := Finset.mem_filter.mp hw
      have h5w := (H.mem_neighborFinset 5 w).mp hadj
      rcases hchord 5 w h5w with hb | h09 | ⟨h12, _⟩ | ⟨_, h46⟩
      · rcases (by decide :
            ∀ w : Fin 10, fig9bBaseGraph.Adj 5 w → w = 0 ∨ w = 4 ∨ w = 6 ∨ w = 7) w hb with
          rfl | rfl | rfl | rfl
        · simp
        · simp [S₉] at hmem
        · simp [S₉] at hmem
        · simp [S₉] at hmem
      · exact False.elim ((by decide : ∀ w : Fin 10, s(5, w) = s(0, 9) → False) w h09)
      · exact False.elim ((by decide : (5 : Fin 10) ∉ ({1, 2} : Finset (Fin 10))) h12)
      · exact False.elim ((by decide : (5 : Fin 10) ∉ ({4, 6} : Finset (Fin 10))) h46)
    have hsum5 : ∑ _w ∈ (H.neighborFinset 5).filter (· ∈ S₉), (1 : ℕ) ≤ 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_le_card hsub5).trans (by simp)
    change ∑ _w ∈ (H.neighborFinset 5).filter (· ∈ S₉), (1 : ℕ) + 1 ≤ f 5
    omega
  intro C₀ ℋ₀ hcov₀
  exact (isMultiDpColorable_induce_of_edgeless (f := f) (g := fun _ ↦ 1)
    (fun u hu v hv hadj ↦ by
      rcases (by simpa [S₉] using hu : u = 0) with rfl
      rcases (by simpa [S₉] using hv : v = 0) with rfl
      exact H.loopless.irrefl 0 hadj)
    (fun u hu ↦ by
      rcases (by simpa [S₉] using hu : u = 0) with rfl
      have := hflo 0; omega)) ℋ₀ hcov₀

private lemma isMultiDpColorable_fig9b_adj09_canon {H : SimpleGraph (Fin 10)}
    (hsub : fig9bBaseGraph ≤ H) (h09 : H.Adj 0 9)
    (hchord : ∀ u v : Fin 10, H.Adj u v → fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨
      (u ∈ ({1, 2} : Finset (Fin 10)) ∧ v ∈ ({4, 6} : Finset (Fin 10))) ∨
      (v ∈ ({1, 2} : Finset (Fin 10)) ∧ u ∈ ({4, 6} : Finset (Fin 10))))
    (hcanon : (¬ H.Adj 1 4 ∧ ¬ H.Adj 1 6 ∧ ¬ H.Adj 2 4 ∧ ¬ H.Adj 2 6) ∨
      (H.Adj 1 4 ∧ ¬ H.Adj 1 6 ∧ ¬ H.Adj 2 4 ∧ ¬ H.Adj 2 6) ∨
      (H.Adj 1 4 ∧ ¬ H.Adj 1 6 ∧ ¬ H.Adj 2 4 ∧ H.Adj 2 6))
    {b : ℕ} (hb : 2 ≤ b) {f : Fin 10 → ℕ}
    (hf3 : (7 * b + 1) / 2 ≤ f 3) (hf5 : (7 * b + 1) / 2 ≤ f 5)
    (hf7 : (7 * b + 1) / 2 - b ≤ f 7) (hf8 : (7 * b + 1) / 2 - b ≤ f 8)
    (hflo : ∀ i, (7 * b + 1) / 2 - 2 * b ≤ f i)
    (hf09 : H.Adj 0 9 → (7 * b + 1) / 2 - b ≤ f 0 ∧ (7 * b + 1) / 2 - b ≤ f 9)
    (hf12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → (7 * b + 1) / 2 - b ≤ f u)
    (hf46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (∃ u ∈ ({1, 2} : Finset (Fin 10)), H.Adj u v) → (7 * b + 1) / 2 - b ≤ f v) :
    H.IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  obtain ⟨hf0, hf9⟩ := hf09 h09
  rcases hcanon with ⟨hn14, hn16, hn24, hn26⟩ | ⟨h14, hn16, hn24, hn26⟩ |
    ⟨h14, hn16, hn24, h26⟩
  · have hEq : H = fig9b09NoneGraph := by
      ext u v
      rw [fig9b09NoneGraph_adj]
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · rcases hchord u v hadj with h | h | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact Or.inl h
        · exact Or.inr h
        · rcases by simpa using hu with rfl | rfl <;> rcases by simpa using hv with rfl | rfl
          exacts [absurd hadj hn14, absurd hadj hn16, absurd hadj hn24, absurd hadj hn26]
        · rcases by simpa using hu with rfl | rfl <;> rcases by simpa using hv with rfl | rfl
          exacts [absurd hadj.symm hn14, absurd hadj.symm hn24,
            absurd hadj.symm hn16, absurd hadj.symm hn26]
      · rcases hadj with h | h
        · exact hsub h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h09, h09.symm]
    subst hEq
    exact fun {C} ℋ hcov ↦
      (IsMultiDpColorable.mono_left (fun i ↦ by
        fin_cases i <;> simp [hf0, hf3, hf5, hf7, hf8, hf9, hflo _])
        (isMultiDpColorable_fig9b09None hb)) ℋ hcov
  · have hEq : H = fig9b09OneGraph := by
      ext u v
      rw [fig9b09OneGraph_adj]
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · rcases hchord u v hadj with h | h | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases by simpa using hu with rfl | rfl <;> rcases by simpa using hv with rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact absurd hadj hn16
          · exact absurd hadj hn24
          · exact absurd hadj hn26
        · rcases by simpa using hu with rfl | rfl <;> rcases by simpa using hv with rfl | rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact absurd hadj.symm hn24
          · exact absurd hadj.symm hn16
          · exact absurd hadj.symm hn26
      · rcases hadj with h | h | h
        · exact hsub h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h09, h09.symm]
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h14, h14.symm]
    subst hEq
    have hf1 := hf12 1 (by decide) ⟨4, by decide, h14⟩
    have hf4 := hf46 4 (by decide) ⟨1, by decide, h14⟩
    exact fun {C} ℋ hcov ↦
      (IsMultiDpColorable.mono_left (fun i ↦ by
        fin_cases i <;> simp [hf0, hf1, hf3, hf4, hf5, hf7, hf8, hf9, hflo _])
        (isMultiDpColorable_fig9b09One hb)) ℋ hcov
  · have hEq : H = fig9b09TwoGraph := by
      ext u v
      rw [fig9b09TwoGraph_adj]
      refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
      · rcases hchord u v hadj with h | h | ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases by simpa using hu with rfl | rfl <;> rcases by simpa using hv with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hadj hn16
          · exact absurd hadj hn24
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases by simpa using hu with rfl | rfl <;> rcases by simpa using hv with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
          · exact absurd hadj.symm hn24
          · exact absurd hadj.symm hn16
          · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · rcases hadj with h | h | h | h
        · exact hsub h
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h09, h09.symm]
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h14, h14.symm]
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h26, h26.symm]
    subst hEq
    have hf1 := hf12 1 (by decide) ⟨4, by decide, h14⟩
    have hf2 := hf12 2 (by decide) ⟨6, by decide, h26⟩
    have hf4 := hf46 4 (by decide) ⟨1, by decide, h14⟩
    have hf6 := hf46 6 (by decide) ⟨2, by decide, h26⟩
    exact fun {C} ℋ hcov ↦
      (IsMultiDpColorable.mono_left (fun i ↦ by
        fin_cases i <;> simp [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9])
        (isMultiDpColorable_fig9b09Two hb)) ℋ hcov

private lemma not_both_chords_12 {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hdeg12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (Finset.univ.filter fun v : Fin 10 ↦ v ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1)
    {u : Fin 10} (hu : u ∈ ({1, 2} : Finset (Fin 10)))
    (h4 : H.Adj u 4) (h6 : H.Adj u 6) : False := by
  have hsub : ({4, 6} : Finset (Fin 10)) ⊆
      Finset.univ.filter fun v : Fin 10 ↦ v ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj u v := by
    intro v hv; rcases by simpa using hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h4⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h6⟩
  have hle := (Finset.card_le_card hsub).trans (hdeg12 u hu)
  rw [Finset.card_pair (by decide)] at hle; omega

private lemma not_both_chords_46 {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hdeg46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (Finset.univ.filter fun u : Fin 10 ↦ u ∈ ({1, 2} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1)
    {v : Fin 10} (hv : v ∈ ({4, 6} : Finset (Fin 10)))
    (h1 : H.Adj 1 v) (h2 : H.Adj 2 v) : False := by
  have hsub : ({1, 2} : Finset (Fin 10)) ⊆
      Finset.univ.filter fun u : Fin 10 ↦ u ∈ ({1, 2} : Finset (Fin 10)) ∧ H.Adj u v := by
    intro u hu; rcases by simpa using hu with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, h2⟩
  have hle := (Finset.card_le_card hsub).trans (hdeg46 v hv)
  rw [Finset.card_pair (by decide)] at hle; omega

private lemma fig9b_comap_perm_ok {H : SimpleGraph (Fin 10)}
    (hsub : fig9bBaseGraph ≤ H) (h09 : H.Adj 0 9)
    (hchord : ∀ u v : Fin 10, H.Adj u v → fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨
      (u ∈ ({1, 2} : Finset (Fin 10)) ∧ v ∈ ({4, 6} : Finset (Fin 10))) ∨
      (v ∈ ({1, 2} : Finset (Fin 10)) ∧ u ∈ ({4, 6} : Finset (Fin 10))))
    (σ : Equiv.Perm (Fin 10))
    (hσ_base : ∀ u v : Fin 10, fig9bBaseGraph.Adj (σ u) (σ v) ↔ fig9bBaseGraph.Adj u v)
    (hσ0 : σ 0 = 0) (hσ9 : σ 9 = 9)
    (hσ12 : ∀ u : Fin 10, σ u ∈ ({1, 2} : Finset (Fin 10)) ↔ u ∈ ({1, 2} : Finset (Fin 10)))
    (hσ46 : ∀ v : Fin 10, σ v ∈ ({4, 6} : Finset (Fin 10)) ↔ v ∈ ({4, 6} : Finset (Fin 10)))
    (hcanon : (¬ (H.comap σ).Adj 1 4 ∧ ¬ (H.comap σ).Adj 1 6 ∧
        ¬ (H.comap σ).Adj 2 4 ∧ ¬ (H.comap σ).Adj 2 6) ∨
      ((H.comap σ).Adj 1 4 ∧ ¬ (H.comap σ).Adj 1 6 ∧
        ¬ (H.comap σ).Adj 2 4 ∧ ¬ (H.comap σ).Adj 2 6) ∨
      ((H.comap σ).Adj 1 4 ∧ ¬ (H.comap σ).Adj 1 6 ∧
        ¬ (H.comap σ).Adj 2 4 ∧ (H.comap σ).Adj 2 6))
    {b : ℕ} (hb : 2 ≤ b) {f : Fin 10 → ℕ}
    (hσ3 : σ 3 = 3) (hσ5 : σ 5 = 5) (hσ7 : σ 7 = 7) (hσ8 : σ 8 = 8)
    (hf3 : (7 * b + 1) / 2 ≤ f 3) (hf5 : (7 * b + 1) / 2 ≤ f 5)
    (hf7 : (7 * b + 1) / 2 - b ≤ f 7) (hf8 : (7 * b + 1) / 2 - b ≤ f 8)
    (hflo : ∀ i, (7 * b + 1) / 2 - 2 * b ≤ f i)
    (hf09 : H.Adj 0 9 → (7 * b + 1) / 2 - b ≤ f 0 ∧ (7 * b + 1) / 2 - b ≤ f 9)
    (hf12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → (7 * b + 1) / 2 - b ≤ f u)
    (hf46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (∃ u ∈ ({1, 2} : Finset (Fin 10)), H.Adj u v) → (7 * b + 1) / 2 - b ≤ f v) :
    H.IsMultiDpColorable f (fun _ ↦ b) := by
  classical
  let H' : SimpleGraph (Fin 10) := H.comap σ
  let e : H' ≃g H := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  have hcol : H'.IsMultiDpColorable (f ∘ σ) (fun _ ↦ b) := by
    refine isMultiDpColorable_fig9b_adj09_canon (H := H')
      (fun u v h ↦ hsub ((hσ_base u v).mpr h))
      (by simpa [H', hσ0, hσ9] using h09) (fun u v h ↦ ?_) hcanon hb
      (by simpa [hσ3] using hf3) (by simpa [hσ5] using hf5)
      (by simpa [hσ7] using hf7) (by simpa [hσ8] using hf8)
      (fun i ↦ hflo (σ i))
      (fun h ↦ by simpa [hσ0, hσ9] using hf09 (by simpa [H', hσ0, hσ9] using h))
      (fun u hu ⟨v, hv, hadj⟩ ↦ hf12 (σ u) ((hσ12 u).mpr hu)
        ⟨σ v, (hσ46 v).mpr hv, hadj⟩)
      (fun v hv ⟨u, hu, hadj⟩ ↦ hf46 (σ v) ((hσ46 v).mpr hv)
        ⟨σ u, (hσ12 u).mpr hu, hadj⟩)
    rcases hchord (σ u) (σ v) h with hbase | h09' | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ((hσ_base u v).mp hbase)
    · refine Or.inr (Or.inl ?_)
      rcases Sym2.eq_iff.mp h09' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · have : u = 0 := σ.injective (hu'.trans hσ0.symm)
        have : v = 9 := σ.injective (hv'.trans hσ9.symm)
        subst u v; rfl
      · have : u = 9 := σ.injective (hu'.trans hσ9.symm)
        have : v = 0 := σ.injective (hv'.trans hσ0.symm)
        subst u v; exact Sym2.eq_swap
    · exact Or.inr (Or.inr (Or.inl ⟨(hσ12 u).mp hu, (hσ46 v).mp hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(hσ12 v).mp hv, (hσ46 u).mp hu⟩))
  intro C ℋ hcov
  exact ((SimpleGraph.Iso.isMultiDpColorable_iff e (f := f) (g := fun _ ↦ b)).mp hcol) ℋ hcov

/-- Unified `(a, b)` reducibility of Figure 9 `(b)` (`0..9 ↔ v₁..v₁₀`) when `7 * b ≤ 2 * a`,
allowing any matching of chords between `{1, 2}` (`{v₂, v₃}`) and `{4, 6}` (`{v₅, v₇}`)
plus an optional chord `0–9` (`v₁–v₁₀`). -/
theorem isMultiDpColorable_fig9b {H : SimpleGraph (Fin 10)} [DecidableRel H.Adj]
    (hsub : fig9bBaseGraph ≤ H)
    (hchord : ∀ u v : Fin 10, H.Adj u v → fig9bBaseGraph.Adj u v ∨ s(u, v) = s(0, 9) ∨
      (u ∈ ({1, 2} : Finset (Fin 10)) ∧ v ∈ ({4, 6} : Finset (Fin 10))) ∨
      (v ∈ ({1, 2} : Finset (Fin 10)) ∧ u ∈ ({4, 6} : Finset (Fin 10))))
    (hdeg12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (Finset.univ.filter fun v : Fin 10 ↦ v ∈ ({4, 6} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1)
    (hdeg46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (Finset.univ.filter fun u : Fin 10 ↦ u ∈ ({1, 2} : Finset (Fin 10)) ∧ H.Adj u v).card ≤ 1)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f : Fin 10 → ℕ}
    (hf3 : a ≤ f 3) (hf5 : a ≤ f 5) (hf7 : a - b ≤ f 7) (hf8 : a - b ≤ f 8)
    (hflo : ∀ i, a - 2 * b ≤ f i)
    (hf09 : H.Adj 0 9 → a - b ≤ f 0 ∧ a - b ≤ f 9)
    (hf12 : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → a - b ≤ f u)
    (hf46 : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (∃ u ∈ ({1, 2} : Finset (Fin 10)), H.Adj u v) → a - b ≤ f v) :
    H.IsMultiDpColorable f (fun _ ↦ b) := by
  by_cases hb0 : b = 0
  · subst hb0
    intro ℋ _
    classical
    exact ⟨∅, DpCover.isColoring_iff.mpr ⟨fun _ hx ↦ by simp at hx, fun _ ↦ by simp⟩⟩
  let a₀ := (7 * b + 1) / 2
  have ha₀ : a₀ ≤ a := by omega
  have hf3' : a₀ ≤ f 3 := ha₀.trans hf3
  have hf5' : a₀ ≤ f 5 := ha₀.trans hf5
  have hf7' : a₀ - b ≤ f 7 := (Nat.sub_le_sub_right ha₀ b).trans hf7
  have hf8' : a₀ - b ≤ f 8 := (Nat.sub_le_sub_right ha₀ b).trans hf8
  have hflo' : ∀ i, a₀ - 2 * b ≤ f i := fun i ↦ (Nat.sub_le_sub_right ha₀ (2 * b)).trans (hflo i)
  have hf09' : H.Adj 0 9 → a₀ - b ≤ f 0 ∧ a₀ - b ≤ f 9 := fun h ↦
    ⟨(Nat.sub_le_sub_right ha₀ b).trans (hf09 h).1, (Nat.sub_le_sub_right ha₀ b).trans (hf09 h).2⟩
  have hf12' : ∀ u ∈ ({1, 2} : Finset (Fin 10)),
      (∃ v ∈ ({4, 6} : Finset (Fin 10)), H.Adj u v) → a₀ - b ≤ f u := fun u hu h ↦
    (Nat.sub_le_sub_right ha₀ b).trans (hf12 u hu h)
  have hf46' : ∀ v ∈ ({4, 6} : Finset (Fin 10)),
      (∃ u ∈ ({1, 2} : Finset (Fin 10)), H.Adj u v) → a₀ - b ≤ f v := fun v hv h ↦
    (Nat.sub_le_sub_right ha₀ b).trans (hf46 v hv h)
  by_cases hb1 : b = 1
  · subst hb1
    exact isMultiDpColorable_fig9b_b_one hchord hdeg12 hf3' hf5' hf7' hf8' hflo' hf09' hf12'
  have hb2 : 2 ≤ b := by omega
  by_cases h09 : H.Adj 0 9
  · have hswap12 : ∀ u v : Fin 10,
        fig9bBaseGraph.Adj (Equiv.swap (1 : Fin 10) 2 u) (Equiv.swap (1 : Fin 10) 2 v) ↔
          fig9bBaseGraph.Adj u v := by decide
    have hswap46 : ∀ u v : Fin 10,
        fig9bBaseGraph.Adj (Equiv.swap (4 : Fin 10) 6 u) (Equiv.swap (4 : Fin 10) 6 v) ↔
          fig9bBaseGraph.Adj u v := by decide
    by_cases h14 : H.Adj 1 4
    · by_cases h16 : H.Adj 1 6
      · exact False.elim (not_both_chords_12 hdeg12 (by decide) h14 h16)
      · by_cases h24 : H.Adj 2 4
        · exact False.elim (not_both_chords_46 hdeg46 (by decide) h14 h24)
        · by_cases h26 : H.Adj 2 6
          · exact isMultiDpColorable_fig9b_adj09_canon hsub h09 hchord
              (Or.inr (Or.inr ⟨h14, h16, h24, h26⟩))
              hb2 hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
          · exact isMultiDpColorable_fig9b_adj09_canon hsub h09 hchord
              (Or.inr (Or.inl ⟨h14, h16, h24, h26⟩))
              hb2 hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
    · by_cases h16 : H.Adj 1 6
      · by_cases h26 : H.Adj 2 6
        · exact False.elim (not_both_chords_46 hdeg46 (by decide) h16 h26)
        · let σ := Equiv.swap (4 : Fin 10) 6
          have hs1 : σ 1 = 1 := by decide
          have hs2 : σ 2 = 2 := by decide
          have hs4 : σ 4 = 6 := by decide
          have hs6 : σ 6 = 4 := by decide
          by_cases h24 : H.Adj 2 4
          · exact fig9b_comap_perm_ok hsub h09 hchord σ hswap46 rfl rfl
              (fun u ↦ by fin_cases u <;> decide) (fun v ↦ by fin_cases v <;> decide)
              (Or.inr (Or.inr (by simp [SimpleGraph.comap_adj, hs1, hs2, hs4, hs6,
                h14, h16, h24, h26])))
              hb2 rfl rfl rfl rfl hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
          · exact fig9b_comap_perm_ok hsub h09 hchord σ hswap46 rfl rfl
              (fun u ↦ by fin_cases u <;> decide) (fun v ↦ by fin_cases v <;> decide)
              (Or.inr (Or.inl (by simp [SimpleGraph.comap_adj, hs1, hs2, hs4, hs6,
                h14, h16, h24, h26])))
              hb2 rfl rfl rfl rfl hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
      · by_cases h24 : H.Adj 2 4
        · by_cases h26 : H.Adj 2 6
          · exact False.elim (not_both_chords_12 hdeg12 (by decide) h24 h26)
          · let σ := Equiv.swap (1 : Fin 10) 2
            have hs1 : σ 1 = 2 := by decide
            have hs2 : σ 2 = 1 := by decide
            have hs4 : σ 4 = 4 := by decide
            have hs6 : σ 6 = 6 := by decide
            exact fig9b_comap_perm_ok hsub h09 hchord σ hswap12 rfl rfl
              (fun u ↦ by fin_cases u <;> decide) (fun v ↦ by fin_cases v <;> decide)
              (Or.inr (Or.inl (by simp [SimpleGraph.comap_adj, hs1, hs2, hs4, hs6,
                h14, h16, h24, h26])))
              hb2 rfl rfl rfl rfl hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
        · by_cases h26 : H.Adj 2 6
          · let σ := Equiv.swap (1 : Fin 10) 2 * Equiv.swap (4 : Fin 10) 6
            have hs1 : σ 1 = 2 := by decide
            have hs2 : σ 2 = 1 := by decide
            have hs4 : σ 4 = 6 := by decide
            have hs6 : σ 6 = 4 := by decide
            exact fig9b_comap_perm_ok hsub h09 hchord σ
              (fun u v ↦ (hswap12 _ _).trans (hswap46 u v)) rfl rfl
              (fun u ↦ by fin_cases u <;> decide) (fun v ↦ by fin_cases v <;> decide)
              (Or.inr (Or.inl (by simp [SimpleGraph.comap_adj, hs1, hs2, hs4, hs6,
                h14, h16, h24, h26])))
              hb2 rfl rfl rfl rfl hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
          · exact isMultiDpColorable_fig9b_adj09_canon hsub h09 hchord
              (Or.inl ⟨h14, h16, h24, h26⟩)
              hb2 hf3' hf5' hf7' hf8' hflo' hf09' hf12' hf46'
  · exact isMultiDpColorable_fig9b_no09 hsub h09 hchord hdeg12 hb2 hf3' hf5' hf7' hf8' hflo' hf12'

end Papers.arxiv_2201_12028
