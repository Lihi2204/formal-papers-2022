module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.InclusionExclusionPaths

/-!
# Explicit Path Matrices for Lengths `k = 1, 2, 3, 4`

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of
Sections 3.4–3.7 of Ivan Jokić and Piet Van Mieghem, *Number of paths in a graph*
(`arXiv:2209.08840v1`).

## Main declarations

- **Lengths `k = 1` and `k = 2`**:
  `Papers.arxiv_2209_08840.pathFinset_one`, `Papers.arxiv_2209_08840.pathMatrix_one`,
  `Papers.arxiv_2209_08840.repeatPairs_two`, `Papers.arxiv_2209_08840.pathMatrix_two`.
- **Length `k = 3`**:
  `Papers.arxiv_2209_08840.repeatPairs_three`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_three_02_03_eq_empty`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_three_03_13_eq_empty`,
  `Papers.arxiv_2209_08840.repeatInterWalkFinset_three_02_03_13_eq_empty`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_three_02_13_eq_adjMatrix`,
  `Papers.arxiv_2209_08840.adjMatrix_cube_eq_pathMatrix_three_add_inclusion_exclusion`,
  `Papers.arxiv_2209_08840.adjMatrix_cube_eq_pathMatrix_three_add`,
  `Papers.arxiv_2209_08840.pathMatrix_three`.
- **Length `k = 4`**:
  `Papers.arxiv_2209_08840.repeatPairs_four`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_pairs_eq_sq`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_pairs_eq_hadamard`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_pairs_eq_diag_sq`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_04_13_eq`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_02_13_24_eq`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_02_04_24_eq`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_three_way_eq_diag`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_02_04_13_24_eq`,
  `Papers.arxiv_2209_08840.repeatInterMatrix_four_empty_pairs`,
  `Papers.arxiv_2209_08840.adjMatrix_pow_four_eq_pathMatrix_four_add`,
  `Papers.arxiv_2209_08840.pathMatrix_four`,
  `Papers.arxiv_2209_08840.pathMatrix_four_simplified`.

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`), Sections 3.4–3.7:
-  (Section 3.4): `pathFinset_one`, `pathMatrix_one`.
-  (Section 3.5): `repeatPairs_two`, `pathMatrix_two`.
-  (Section 3.6): `repeatPairs_three`,
  `repeatInterWalkFinset_three_02_03_eq_empty`, `repeatInterWalkFinset_three_03_13_eq_empty`,
  `repeatInterWalkFinset_three_02_03_13_eq_empty`, `repeatInterMatrix_three_02_13_eq_adjMatrix`,
  `adjMatrix_cube_eq_pathMatrix_three_add_inclusion_exclusion`,
  `adjMatrix_cube_eq_pathMatrix_three_add`, `pathMatrix_three`.
-  (Section 3.7, repaired): `repeatPairs_four`,
  `repeatInterMatrix_four_pairs_eq_sq`, `repeatInterMatrix_four_pairs_eq_hadamard`,
  `repeatInterMatrix_four_pairs_eq_diag_sq`, `repeatInterMatrix_four_04_13_eq`,
  `repeatInterMatrix_four_02_13_24_eq`, `repeatInterMatrix_four_02_04_24_eq`,
  `repeatInterMatrix_four_three_way_eq_diag`, `repeatInterMatrix_four_02_04_13_24_eq`,
  `repeatInterMatrix_four_empty_pairs`, `adjMatrix_pow_four_eq_pathMatrix_four_add`,
  `pathMatrix_four`, `pathMatrix_four_simplified`.

## Formalization Notes

-  (Section 3.7): the unnumbered expansion of `A^4` writes `P_3` instead of
  `P_4` and omits `- M(W_{(0,2)}[4] ∩ W_{(0,4)}[4])` (repaired in
  `adjMatrix_pow_four_eq_pathMatrix_four_add`), while the subsequent display for `P_4` restores
  the missing `-(1 ⊙ A^2)^2` term (`pathMatrix_four`, simplifying to `pathMatrix_four_simplified`).
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### 1. Explicit Formulas for Lengths `k = 1` and `k = 2` -/

section LengthOneAndTwo

/-- Every walk of length `1` is a simple path. -/
@[simp]
theorem pathFinset_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    pathFinset G 1 u v = G.finsetWalkLength 1 u v := by
  ext w; simp only [mem_pathFinset_iff, mem_finsetWalkLength_iff, and_iff_right_iff_imp]
  intro hlen; cases w with
  | nil => simp at hlen
  | @cons _ b _ hadj w' =>
    cases w' with
    | nil => exact Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj])
    | cons _ _ => simp at hlen

/-- Explicit formula for the length-`1` path matrix: `P_1 = A`. -/
@[simp]
theorem pathMatrix_one {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Semiring R] :
    pathMatrix G R 1 = G.adjMatrix R := by
  rw [pathMatrix_def, show walkSetMatrix G R (pathFinset G 1) =
    walkSetMatrix G R (G.finsetWalkLength 1) from by congr 1; ext u v w; rw [pathFinset_one],
    walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow, pow_one]

/-- For `k = 2`, the repeating-pair finset is `{(0, 2)}`. -/
theorem repeatPairs_two : repeatPairs 2 = {(0, 2)} := by decide

/-- Explicit formula for the length-`2` path matrix: `P_2 = A^2 - 1 ⊙ A^2`. -/
theorem pathMatrix_two {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] :
    pathMatrix G R 2 = G.adjMatrix R ^ 2 - 1 ⊙ (G.adjMatrix R ^ 2) := by
  rw [pathMatrix_eq_adjMatrix_pow_sub_repeatUnion, repeatPairs_two,
    show walkSetMatrix G R (fun u v ↦ ({(0, 2)} : Finset (ℕ × ℕ)).biUnion
      fun p ↦ repeatWalkFinset G 2 p.1 p.2 u v) = repeatWalkMatrix G R 2 0 2 from by
        rw [repeatWalkMatrix_def]; congr 1; ext u v w; simp,
    closedWalkMatrix_eq_one_hadamard]

end LengthOneAndTwo

/-! ### 2. Explicit Formula for Length `k = 3` -/

section LengthThree

private lemma sum_toFinset_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {s : Finset α} {l : List α} (hl : l.Nodup) (hs : s = l.toFinset) (f : α → M) :
    ∑ x ∈ s, f x = (l.map f).sum := by rw [hs, List.sum_toFinset _ hl]

/-- For `k = 3`, the repeating-pair finset is `{(0, 2), (0, 3), (1, 3)}`. -/
theorem repeatPairs_three : repeatPairs 3 = {(0, 2), (0, 3), (1, 3)} := by decide

/-- For `k = 3`, `W_{(0,2)}[3] ∩ W_{(0,3)}[3] = ∅`. -/
theorem repeatInterWalkFinset_three_02_03_eq_empty {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    repeatInterWalkFinset G 3 {(0, 2), (0, 3)} u v = ∅ :=
  repeatInterWalkFinset_eq_empty_of_adj G (a := 2) (by decide) (fun w hw ↦
    ((mem_repeatInterWalkFinset_iff G).mp hw).2 (0, 2) (by simp) |>.symm.trans
      (((mem_repeatInterWalkFinset_iff G).mp hw).2 (0, 3) (by simp))) u v

/-- For `k = 3`, `W_{(0,3)}[3] ∩ W_{(1,3)}[3] = ∅`. -/
theorem repeatInterWalkFinset_three_03_13_eq_empty {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    repeatInterWalkFinset G 3 {(0, 3), (1, 3)} u v = ∅ :=
  repeatInterWalkFinset_eq_empty_of_adj G (a := 0) (by decide) (fun w hw ↦
    ((mem_repeatInterWalkFinset_iff G).mp hw).2 (0, 3) (by simp) |>.trans
      (((mem_repeatInterWalkFinset_iff G).mp hw).2 (1, 3) (by simp)).symm) u v

/-- For `k = 3`, `W_{(0,2)}[3] ∩ W_{(0,3)}[3] ∩ W_{(1,3)}[3] = ∅`. -/
theorem repeatInterWalkFinset_three_02_03_13_eq_empty {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    repeatInterWalkFinset G 3 {(0, 2), (0, 3), (1, 3)} u v = ∅ :=
  Finset.subset_empty.mp
    ((repeatInterWalkFinset_subset_of_subset G
      (by decide : ({(0, 2), (0, 3)} : Finset (ℕ × ℕ)) ⊆ {(0, 2), (0, 3), (1, 3)}) u v).trans
      (repeatInterWalkFinset_three_02_03_eq_empty G u v).le)

/-- For `k = 3`, `M(W_{(0,2)}[3] ∩ W_{(1,3)}[3]) = A`. -/
theorem repeatInterMatrix_three_02_13_eq_adjMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 3 {(0, 2), (1, 3)} = G.adjMatrix R := by
  rw [repeatInterMatrix_pair_triple_cross G R (k := 3) (i₁ := 0) (i₂ := 1) (j₁ := 2)
    (by decide) (by decide) (by decide), pow_zero, one_mul, pow_one]
  ext u v; by_cases hadj : G.Adj u v <;> simp [Matrix.hadamard_apply, adjMatrix_apply, hadj]

/-- Full inclusion-exclusion expansion of `A^3` into `P_3` and repeating-node intersections. -/
theorem adjMatrix_cube_eq_pathMatrix_three_add_inclusion_exclusion {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] :
    G.adjMatrix R ^ 3 =
      repeatWalkMatrix G R 3 0 2 + repeatWalkMatrix G R 3 0 3 + repeatWalkMatrix G R 3 1 3 +
        pathMatrix G R 3 - repeatInterMatrix G R 3 {(0, 2), (0, 3)} -
        repeatInterMatrix G R 3 {(0, 2), (1, 3)} - repeatInterMatrix G R 3 {(0, 3), (1, 3)} +
        repeatInterMatrix G R 3 {(0, 2), (0, 3), (1, 3)} := by
  have hinc := pathMatrix_eq_adjMatrix_pow_sub_inclusion_exclusion G R 3
  have hIcc : Finset.Icc 1 (3 * (3 - 1) / 2) = ([1, 2, 3] : List ℕ).toFinset := by decide
  have h1 : (repeatPairs 3).powersetCard 1 = ([{(0, 2)}, {(0, 3)}, {(1, 3)}]).toFinset := by
    rw [repeatPairs_three]; decide
  have h2 : (repeatPairs 3).powersetCard 2 =
      ([{(0, 2), (0, 3)}, {(0, 2), (1, 3)}, {(0, 3), (1, 3)}]).toFinset := by
    rw [repeatPairs_three]; decide
  have h3 : (repeatPairs 3).powersetCard 3 = ([{(0, 2), (0, 3), (1, 3)}]).toFinset := by
    rw [repeatPairs_three]; decide
  rw [sum_toFinset_of_nodup (by decide) hIcc] at hinc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hinc
  rw [sum_toFinset_of_nodup (by decide) h1, sum_toFinset_of_nodup (by decide) h2,
    sum_toFinset_of_nodup (by decide) h3] at hinc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    repeatInterMatrix_singleton] at hinc
  rw [hinc]; norm_num; abel

/-- Simplified inclusion-exclusion identity for `A^3` removing empty intersections. -/
theorem adjMatrix_cube_eq_pathMatrix_three_add {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] :
    G.adjMatrix R ^ 3 =
      repeatWalkMatrix G R 3 0 2 + repeatWalkMatrix G R 3 0 3 + repeatWalkMatrix G R 3 1 3 +
        pathMatrix G R 3 - repeatInterMatrix G R 3 {(0, 2), (1, 3)} := by
  have hfull := adjMatrix_cube_eq_pathMatrix_three_add_inclusion_exclusion G R
  have hz1 : repeatInterMatrix G R 3 {(0, 2), (0, 3)} = 0 := by
    ext u v; simp [repeatInterWalkFinset_three_02_03_eq_empty]
  have hz2 : repeatInterMatrix G R 3 {(0, 3), (1, 3)} = 0 := by
    ext u v; simp [repeatInterWalkFinset_three_03_13_eq_empty]
  have hz3 : repeatInterMatrix G R 3 {(0, 2), (0, 3), (1, 3)} = 0 := by
    ext u v; simp [repeatInterWalkFinset_three_02_03_13_eq_empty]
  rw [hz1, hz2, hz3] at hfull; simpa using hfull

/-- Explicit formula for the length-`3` path matrix:
`P_3 = A^3 - (1 ⊙ A^2) * A - 1 ⊙ A^3 - A * (1 ⊙ A^2) + A`. -/
theorem pathMatrix_three {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] :
    pathMatrix G R 3 =
      G.adjMatrix R ^ 3 - (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R - 1 ⊙ (G.adjMatrix R ^ 3) -
        G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) + G.adjMatrix R := by
  have hcube := adjMatrix_cube_eq_pathMatrix_three_add G R
  have h02 : repeatWalkMatrix G R 3 0 2 = (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  have h13 : repeatWalkMatrix G R 3 1 3 = G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  rw [h02, closedWalkMatrix_eq_one_hadamard, h13, repeatInterMatrix_three_02_13_eq_adjMatrix]
    at hcube
  nth_rw 1 [hcube]; abel

end LengthThree

/-! ### 3. Explicit Formula for Length `k = 4` -/

section LengthFour

/-- For `k = 4`, the repeating-pair finset is `{(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4)}`. -/
theorem repeatPairs_four :
    repeatPairs 4 = {(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4)} := by decide

private lemma adjMatrix_hadamard_sq_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [DecidableRel G.Adj] [Semiring R] : G.adjMatrix R ⊙ G.adjMatrix R = G.adjMatrix R := by
  ext u v; by_cases hadj : G.Adj u v <;> simp [Matrix.hadamard_apply, adjMatrix_apply, hadj]

private lemma adjMatrix_hadamard_comm {V : Type*} (G : SimpleGraph V) (R : Type*)
    [DecidableRel G.Adj] [Semiring R] (M : Matrix V V R) :
    G.adjMatrix R ⊙ M = M ⊙ G.adjMatrix R := by
  ext u v; by_cases hadj : G.Adj u v <;> simp [Matrix.hadamard_apply, adjMatrix_apply, hadj]

/-- For `k = 4`, the pairwise intersections `{(0,2),(1,3)}` and `{(1,3),(2,4)}` equal `A^2`. -/
theorem repeatInterMatrix_four_pairs_eq_sq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (1, 3)} = G.adjMatrix R ^ 2 ∧
      repeatInterMatrix G R 4 {(1, 3), (2, 4)} = G.adjMatrix R ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [repeatInterMatrix_mul_adjMatrix G R (by decide) (by decide),
      repeatInterMatrix_three_02_13_eq_adjMatrix, sq]
  · rw [repeatInterMatrix_pair_triple_cross G R (k := 4) (i₁ := 1) (i₂ := 2) (j₁ := 3)
      (by decide) (by decide) (by decide)]
    simp only [show (3 : ℕ) - 2 = 1 by decide, pow_one, adjMatrix_hadamard_sq_eq, sq]

/-- For `k = 4`, the pairwise intersections `{(0,2),(1,4)}`, `{(0,3),(1,4)}`, and `{(0,3),(2,4)}`
equal `A ⊙ A^2`. -/
theorem repeatInterMatrix_four_pairs_eq_hadamard {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (1, 4)} = G.adjMatrix R ⊙ (G.adjMatrix R ^ 2) ∧
      repeatInterMatrix G R 4 {(0, 3), (1, 4)} = G.adjMatrix R ⊙ (G.adjMatrix R ^ 2) ∧
      repeatInterMatrix G R 4 {(0, 3), (2, 4)} = G.adjMatrix R ⊙ (G.adjMatrix R ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [repeatInterMatrix_pair_triple_cross G R (k := 4) (i₁ := 0) (i₂ := 1) (j₁ := 2)
      (by decide) (by decide) (by decide)]
    simp only [pow_zero, one_mul, show (2 : ℕ) - 1 = 1 by decide,
      show (4 : ℕ) - 2 = 2 by decide, pow_one, adjMatrix_hadamard_sq_eq]
  · rw [repeatInterMatrix_pair_triple_cross G R (k := 4) (i₁ := 0) (i₂ := 1) (j₁ := 3)
      (by decide) (by decide) (by decide)]
    simp only [pow_zero, one_mul, show (3 : ℕ) - 1 = 2 by decide,
      show (4 : ℕ) - 3 = 1 by decide, pow_one]
    rw [Matrix.hadamard_assoc, ← adjMatrix_hadamard_comm G R (G.adjMatrix R ^ 2),
      ← Matrix.hadamard_assoc, adjMatrix_hadamard_sq_eq]
  · rw [repeatInterMatrix_pair_triple_cross G R (k := 4) (i₁ := 0) (i₂ := 2) (j₁ := 3)
      (by decide) (by decide) (by decide)]
    simp only [Nat.sub_zero, pow_zero, one_mul, show (3 : ℕ) - 2 = 1 by decide, pow_one]
    rw [Matrix.hadamard_assoc, adjMatrix_hadamard_sq_eq, adjMatrix_hadamard_comm]

/-- For `k = 4`, the pairwise intersections `{(0,2),(0,4)}`, `{(0,2),(2,4)}`, and `{(0,4),(2,4)}`
equal `(1 ⊙ A^2)^2`. -/
theorem repeatInterMatrix_four_pairs_eq_diag_sq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (0, 4)} = (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2 ∧
      repeatInterMatrix G R 4 {(0, 2), (2, 4)} = (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2 ∧
      repeatInterMatrix G R 4 {(0, 4), (2, 4)} = (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [repeatInterMatrix_pair_shared_mid G R (k := 4) (i₁ := 0) (m := 2) (by decide) (by decide)]
    · simp [sq]
    · intro u v w _
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h02, h04⟩ ↦ ⟨h02, h02.symm.trans h04⟩, fun ⟨h02, h24⟩ ↦ ⟨h02, h02.trans h24⟩⟩
  · rw [repeatInterMatrix_pair_shared_mid G R (k := 4) (i₁ := 0) (m := 2) (by decide) (by decide)]
    · simp [sq]
    · intro u v w _
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · rw [repeatInterMatrix_pair_shared_mid G R (k := 4) (i₁ := 0) (m := 2) (by decide) (by decide)]
    · simp [sq]
    · intro u v w _
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h04, h24⟩ ↦ ⟨h04.trans h24.symm, h24⟩, fun ⟨h02, h24⟩ ↦ ⟨h02.trans h24, h24⟩⟩

/-- For `k = 4`, `M(W_{(0,4)}[4] ∩ W_{(1,3)}[4]) = 1 ⊙ (A * (1 ⊙ A^2) * A)`. -/
theorem repeatInterMatrix_four_04_13_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 4), (1, 3)} =
      1 ⊙ (G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R) := by
  rw [repeatInterMatrix_pair_head_tail G R (k := 4) (i₁ := 0) (i₂ := 1) (j₂ := 3)
    (by decide) (by decide) (by decide)]; simp

private lemma repeatInterWalkFinset_four_three_way_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {S : Finset (ℕ × ℕ)}
    (hspec : ∀ {u v : V} (w : G.Walk u v),
      (∀ p ∈ S, w.getVert p.1 = w.getVert p.2) ↔
        (w.getVert 0 = w.getVert 2 ∧ w.getVert 2 = w.getVert 4 ∧ w.getVert 1 = w.getVert 3))
    (u v : V) :
    repeatInterWalkFinset G 4 S u v = repeatInterWalkFinset G 4 {(0, 2), (1, 3), (2, 4)} u v := by
  ext w; simp only [mem_repeatInterWalkFinset_iff]
  exact and_congr_right fun _ ↦ (hspec w).trans <| by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; tauto

/-- For `k = 4`, `M(W_{(0,2)}[4] ∩ W_{(1,3)}[4] ∩ W_{(2,4)}[4]) = 1 ⊙ A^2`. -/
theorem repeatInterMatrix_four_02_13_24_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (1, 3), (2, 4)} = 1 ⊙ (G.adjMatrix R ^ 2) := by
  ext u v; rw [repeatInterMatrix_apply, Matrix.one_hadamard, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    rw [card_repeatInterWalkFinset_four_split G (k := 4) (a := 1) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) _ u u (fun x y z ↦ u = y ∧ y = u ∧ x = z)
      (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          Walk.getVert_zero, show w.getVert 4 = u from hw ▸ Walk.getVert_length w]
        tauto)]
    simp only [ite_and, ↓reduceIte, Nat.cast_sum, Matrix.diag_apply, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single u (fun y _ hyu ↦ Finset.sum_eq_zero fun z _ ↦ by
        simp [hyu.symm]) (by simp),
      Finset.sum_eq_single x (fun z _ hzx ↦ by split_ifs <;> simp_all) (by simp)]
    simp only [↓reduceIte, Nat.cast_mul]
    by_cases hadj : G.Adj u x
    · have hs1 : (G.finsetWalkLength 1 u x).card = 1 := by
        have hs := congrFun (congrFun (walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow G ℕ 1) u) x
        simpa [walkSetMatrix_apply, adjMatrix_apply, hadj] using hs
      have hs2 : (G.finsetWalkLength 1 x u).card = 1 := by rwa [card_finsetWalkLength_symm]
      simp [hs1, hs2, adjMatrix_apply, hadj, hadj.symm]
    · have hs0 : (G.finsetWalkLength 1 u x).card = 0 := by
        have hs := congrFun (congrFun (walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow G ℕ 1) u) x
        simpa [walkSetMatrix_apply, adjMatrix_apply, hadj] using hs
      simp [hs0, adjMatrix_apply, hadj]
  · have hempty : repeatInterWalkFinset G 4 {(0, 2), (1, 3), (2, 4)} u v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; rw [mem_repeatInterWalkFinset_iff] at hw
      exact huv ((Walk.getVert_zero w).symm.trans ((hw.2 (0, 2) (by simp)).trans
        ((hw.2 (2, 4) (by simp)).trans (hw.1 ▸ Walk.getVert_length w))))
    simp [hempty, huv]

/-- For `k = 4`, `M(W_{(0,2)}[4] ∩ W_{(0,4)}[4] ∩ W_{(2,4)}[4]) = (1 ⊙ A^2)^2`. -/
theorem repeatInterMatrix_four_02_04_24_eq {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (0, 4), (2, 4)} = (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2 := by
  rw [← (repeatInterMatrix_four_pairs_eq_diag_sq G R).1, repeatInterMatrix_def,
    repeatInterMatrix_def]
  congr 1; ext u v w
  simp only [mem_repeatInterWalkFinset_iff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨h02, h04, _⟩ ↦ ⟨h02, h04⟩, fun ⟨h02, h04⟩ ↦ ⟨h02, h04, h02.symm.trans h04⟩⟩

/-- For `k = 4`, the three-way intersections `{(0,2),(1,3),(0,4)}` and `{(0,4),(1,3),(2,4)}`
both equal `1 ⊙ A^2`. -/
theorem repeatInterMatrix_four_three_way_eq_diag {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (1, 3), (0, 4)} = 1 ⊙ (G.adjMatrix R ^ 2) ∧
      repeatInterMatrix G R 4 {(0, 4), (1, 3), (2, 4)} = 1 ⊙ (G.adjMatrix R ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [← repeatInterMatrix_four_02_13_24_eq]; ext u v; simp only [repeatInterMatrix_apply]
    rw [repeatInterWalkFinset_four_three_way_eq G (S := {(0, 2), (1, 3), (0, 4)}) (fun w' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h02, h13, h04⟩ ↦ ⟨h02, h02.symm.trans h04, h13⟩,
        fun ⟨h02, h24, h13⟩ ↦ ⟨h02, h13, h02.trans h24⟩⟩) u v]
  · rw [← repeatInterMatrix_four_02_13_24_eq]; ext u v; simp only [repeatInterMatrix_apply]
    rw [repeatInterWalkFinset_four_three_way_eq G (S := {(0, 4), (1, 3), (2, 4)}) (fun w' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h04, h13, h24⟩ ↦ ⟨h04.trans h24.symm, h24, h13⟩,
        fun ⟨h02, h24, h13⟩ ↦ ⟨h02.trans h24, h13, h24⟩⟩) u v]

/-- For `k = 4`, `M(W_{(0,2)}[4] ∩ W_{(0,4)}[4] ∩ W_{(1,3)}[4] ∩ W_{(2,4)}[4]) = 1 ⊙ A^2`. -/
theorem repeatInterMatrix_four_02_04_13_24_eq {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Semiring R] :
    repeatInterMatrix G R 4 {(0, 2), (0, 4), (1, 3), (2, 4)} = 1 ⊙ (G.adjMatrix R ^ 2) := by
  rw [← repeatInterMatrix_four_02_13_24_eq]; ext u v; simp only [repeatInterMatrix_apply]
  rw [repeatInterWalkFinset_four_three_way_eq G (S := {(0, 2), (0, 4), (1, 3), (2, 4)})
    (fun w' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h02, _, h13, h24⟩ ↦ ⟨h02, h24, h13⟩,
        fun ⟨h02, h24, h13⟩ ↦ ⟨h02, h02.trans h24, h13, h24⟩⟩) u v]

private lemma repeatInterMatrix_four_eq_zero_of_contains_bad {V : Type*} (G : SimpleGraph V)
    (R : Type*) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R]
    {S : Finset (ℕ × ℕ)}
    (hbad : {(0, 2), (0, 3)} ⊆ S ∨ {(0, 3), (0, 4)} ⊆ S ∨ {(0, 3), (1, 3)} ⊆ S ∨
      {(0, 4), (1, 4)} ⊆ S ∨ {(1, 3), (1, 4)} ⊆ S ∨ {(1, 4), (2, 4)} ⊆ S) :
    repeatInterMatrix G R 4 S = 0 := by
  have hkill : ∀ (a : ℕ) (ha : a + 1 ≤ 4) (p q : ℕ × ℕ), {p, q} ⊆ S →
      (∀ {u v : V} (w : G.Walk u v), w.getVert p.1 = w.getVert p.2 →
        w.getVert q.1 = w.getVert q.2 → w.getVert a = w.getVert (a + 1)) →
      repeatInterMatrix G R 4 S = 0 := fun a ha p q hsub hfn ↦
    repeatInterMatrix_eq_zero_of_subset G R hsub fun u v ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have h := (mem_repeatInterWalkFinset_iff G).mp hw
        exact walk_getVert_ne_succ w h.1 ha (hfn w (h.2 p (by simp)) (h.2 q (by simp)))
  rcases hbad with h | h | h | h | h | h
  · exact hkill 2 (by decide) (0, 2) (0, 3) h fun _ h1 h2 ↦ h1.symm.trans h2
  · exact hkill 3 (by decide) (0, 3) (0, 4) h fun _ h1 h2 ↦ h1.symm.trans h2
  · exact hkill 0 (by decide) (0, 3) (1, 3) h fun _ h1 h2 ↦ h1.trans h2.symm
  · exact hkill 0 (by decide) (0, 4) (1, 4) h fun _ h1 h2 ↦ h1.trans h2.symm
  · exact hkill 3 (by decide) (1, 3) (1, 4) h fun _ h1 h2 ↦ h1.symm.trans h2
  · exact hkill 1 (by decide) (1, 4) (2, 4) h fun _ h1 h2 ↦ h1.trans h2.symm

/-- The 6 pairwise intersections of `repeatPairs 4` that vanish identically. -/
theorem repeatInterMatrix_four_empty_pairs {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] :
    repeatInterMatrix G R 4 {(0, 2), (0, 3)} = 0 ∧
      repeatInterMatrix G R 4 {(0, 3), (0, 4)} = 0 ∧
      repeatInterMatrix G R 4 {(0, 3), (1, 3)} = 0 ∧
      repeatInterMatrix G R 4 {(0, 4), (1, 4)} = 0 ∧
      repeatInterMatrix G R 4 {(1, 3), (1, 4)} = 0 ∧
      repeatInterMatrix G R 4 {(1, 4), (2, 4)} = 0 :=
  ⟨repeatInterMatrix_four_eq_zero_of_contains_bad G R (Or.inl Finset.Subset.rfl),
    repeatInterMatrix_four_eq_zero_of_contains_bad G R (Or.inr (Or.inl Finset.Subset.rfl)),
    repeatInterMatrix_four_eq_zero_of_contains_bad G R (Or.inr (Or.inr (Or.inl Finset.Subset.rfl))),
    repeatInterMatrix_four_eq_zero_of_contains_bad G R
      (Or.inr (Or.inr (Or.inr (Or.inl Finset.Subset.rfl)))),
    repeatInterMatrix_four_eq_zero_of_contains_bad G R
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl Finset.Subset.rfl))))),
    repeatInterMatrix_four_eq_zero_of_contains_bad G R
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr Finset.Subset.rfl)))))⟩

private lemma sum_powersetCard_four_good {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] {m : ℕ} {l : List (Finset (ℕ × ℕ))}
    (hl : l.Nodup) (hsub : l.toFinset ⊆ (repeatPairs 4).powersetCard m)
    (hbad : ∀ S ∈ (repeatPairs 4).powersetCard m, S ∉ l.toFinset →
      {(0, 2), (0, 3)} ⊆ S ∨ {(0, 3), (0, 4)} ⊆ S ∨ {(0, 3), (1, 3)} ⊆ S ∨
        {(0, 4), (1, 4)} ⊆ S ∨ {(1, 3), (1, 4)} ⊆ S ∨ {(1, 4), (2, 4)} ⊆ S) :
    ∑ S ∈ (repeatPairs 4).powersetCard m, repeatInterMatrix G R 4 S =
      (l.map (repeatInterMatrix G R 4)).sum := by
  rw [← sum_toFinset_of_nodup hl rfl]
  exact (Finset.sum_subset hsub fun S hS hnot ↦
    repeatInterMatrix_four_eq_zero_of_contains_bad G R (hbad S hS hnot)).symm

/-- Repaired inclusion-exclusion identity for `A^4` (repairing `P_3` to `P_4` and restoring
`- M(W_{(0,2)}[4] ∩ W_{(0,4)}[4])`). -/
theorem adjMatrix_pow_four_eq_pathMatrix_four_add {V : Type*} (G : SimpleGraph V) (R : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Ring R] :
    G.adjMatrix R ^ 4 =
      pathMatrix G R 4 +
        repeatWalkMatrix G R 4 0 2 + repeatWalkMatrix G R 4 0 3 + repeatWalkMatrix G R 4 0 4 +
        repeatWalkMatrix G R 4 1 3 + repeatWalkMatrix G R 4 1 4 + repeatWalkMatrix G R 4 2 4 -
        repeatInterMatrix G R 4 {(0, 2), (0, 4)} - repeatInterMatrix G R 4 {(0, 2), (1, 3)} -
        repeatInterMatrix G R 4 {(0, 2), (1, 4)} - repeatInterMatrix G R 4 {(0, 2), (2, 4)} -
        repeatInterMatrix G R 4 {(0, 3), (1, 4)} - repeatInterMatrix G R 4 {(0, 3), (2, 4)} -
        repeatInterMatrix G R 4 {(0, 4), (1, 3)} - repeatInterMatrix G R 4 {(0, 4), (2, 4)} -
        repeatInterMatrix G R 4 {(1, 3), (2, 4)} +
        repeatInterMatrix G R 4 {(0, 2), (1, 3), (2, 4)} +
        repeatInterMatrix G R 4 {(0, 2), (1, 3), (0, 4)} +
        repeatInterMatrix G R 4 {(0, 2), (0, 4), (2, 4)} +
        repeatInterMatrix G R 4 {(0, 4), (1, 3), (2, 4)} -
        repeatInterMatrix G R 4 {(0, 2), (0, 4), (1, 3), (2, 4)} := by
  have hinc := pathMatrix_eq_adjMatrix_pow_sub_inclusion_exclusion G R 4
  have hIcc : Finset.Icc 1 (4 * (4 - 1) / 2) = ([1, 2, 3, 4, 5, 6] : List ℕ).toFinset := by
    decide
  rw [sum_toFinset_of_nodup (by decide) hIcc] at hinc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hinc
  let l1 : List (Finset (ℕ × ℕ)) :=
    [{(0, 2)}, {(0, 3)}, {(0, 4)}, {(1, 3)}, {(1, 4)}, {(2, 4)}]
  let l2 : List (Finset (ℕ × ℕ)) :=
    [{(0, 2), (0, 4)}, {(0, 2), (1, 3)}, {(0, 2), (1, 4)}, {(0, 2), (2, 4)},
      {(0, 3), (1, 4)}, {(0, 3), (2, 4)}, {(0, 4), (1, 3)}, {(0, 4), (2, 4)}, {(1, 3), (2, 4)}]
  let l3 : List (Finset (ℕ × ℕ)) :=
    [{(0, 2), (1, 3), (2, 4)}, {(0, 2), (1, 3), (0, 4)}, {(0, 2), (0, 4), (2, 4)},
      {(0, 4), (1, 3), (2, 4)}]
  let l4 : List (Finset (ℕ × ℕ)) := [{(0, 2), (0, 4), (1, 3), (2, 4)}]
  have hs1 : (repeatPairs 4).powersetCard 1 = l1.toFinset := by rw [repeatPairs_four]; decide
  have hsum2 := sum_powersetCard_four_good G R (m := 2) (l := l2) (by decide)
    (by rw [repeatPairs_four]; decide) (by rw [repeatPairs_four]; decide)
  have hsum3 := sum_powersetCard_four_good G R (m := 3) (l := l3) (by decide)
    (by rw [repeatPairs_four]; decide) (by rw [repeatPairs_four]; decide)
  have hsum4 := sum_powersetCard_four_good G R (m := 4) (l := l4) (by decide)
    (by rw [repeatPairs_four]; decide) (by rw [repeatPairs_four]; decide)
  have hsum5 := sum_powersetCard_four_good G R (m := 5) (l := []) (by decide)
    (by simp) (by rw [repeatPairs_four]; decide)
  have hsum6 := sum_powersetCard_four_good G R (m := 6) (l := []) (by decide)
    (by simp) (by rw [repeatPairs_four]; decide)
  rw [sum_toFinset_of_nodup (by decide) hs1, hsum2, hsum3, hsum4, hsum5, hsum6] at hinc
  simp only [l1, l2, l3, l4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    repeatInterMatrix_singleton, smul_zero] at hinc
  rw [hinc]; norm_num; abel

/-- Explicit formula for the length-`4` path matrix in the exact grouping of the source paper. -/
theorem pathMatrix_four {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Ring R] :
    pathMatrix G R 4 =
      G.adjMatrix R ^ 4
        - (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R ^ 2
        - (1 ⊙ (G.adjMatrix R ^ 3)) * G.adjMatrix R
        - 1 ⊙ (G.adjMatrix R ^ 4)
        - G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R
        - G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 3))
        - G.adjMatrix R ^ 2 * (1 ⊙ (G.adjMatrix R ^ 2))
        + 3 • (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2
        + 3 • (G.adjMatrix R ⊙ (G.adjMatrix R ^ 2))
        + 1 ⊙ (G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R)
        + 2 • G.adjMatrix R ^ 2
        - 3 • (1 ⊙ (G.adjMatrix R ^ 2))
        - (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2
        + 1 ⊙ (G.adjMatrix R ^ 2) := by
  have h4 := adjMatrix_pow_four_eq_pathMatrix_four_add G R
  have h02 : repeatWalkMatrix G R 4 0 2 = (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R ^ 2 := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  have h03 : repeatWalkMatrix G R 4 0 3 = (1 ⊙ (G.adjMatrix R ^ 3)) * G.adjMatrix R := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  have h13 : repeatWalkMatrix G R 4 1 3 =
      G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  have h14 : repeatWalkMatrix G R 4 1 4 = G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 3)) := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  have h24 : repeatWalkMatrix G R 4 2 4 = G.adjMatrix R ^ 2 * (1 ⊙ (G.adjMatrix R ^ 2)) := by
    rw [repeatWalkMatrix_eq G R (by decide) (by decide)]; simp
  have hp1 := repeatInterMatrix_four_pairs_eq_sq G R
  have hp2 := repeatInterMatrix_four_pairs_eq_hadamard G R
  have hp3 := repeatInterMatrix_four_pairs_eq_diag_sq G R
  have hp4 := repeatInterMatrix_four_three_way_eq_diag G R
  rw [h02, h03, closedWalkMatrix_eq_one_hadamard, h13, h14, h24,
    hp3.1, hp1.1, hp2.1, hp3.2.1, hp2.2.1, hp2.2.2, repeatInterMatrix_four_04_13_eq,
    hp3.2.2, hp1.2, repeatInterMatrix_four_02_13_24_eq, hp4.1,
    repeatInterMatrix_four_02_04_24_eq, hp4.2, repeatInterMatrix_four_02_04_13_24_eq] at h4
  nth_rw 1 [h4]; abel

/-- Simplified explicit formula for the length-`4` path matrix combining like terms. -/
theorem pathMatrix_four_simplified {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [Ring R] :
    pathMatrix G R 4 =
      G.adjMatrix R ^ 4
        - (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R ^ 2
        - (1 ⊙ (G.adjMatrix R ^ 3)) * G.adjMatrix R
        - 1 ⊙ (G.adjMatrix R ^ 4)
        - G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R
        - G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 3))
        - G.adjMatrix R ^ 2 * (1 ⊙ (G.adjMatrix R ^ 2))
        + 2 • (1 ⊙ (G.adjMatrix R ^ 2)) ^ 2
        + 3 • (G.adjMatrix R ⊙ (G.adjMatrix R ^ 2))
        + 1 ⊙ (G.adjMatrix R * (1 ⊙ (G.adjMatrix R ^ 2)) * G.adjMatrix R)
        + 2 • G.adjMatrix R ^ 2
        - 2 • (1 ⊙ (G.adjMatrix R ^ 2)) := by
  rw [pathMatrix_four]; abel

end LengthFour

end Papers.arxiv_2209_08840
