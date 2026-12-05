module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167 (v3), https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.SpecialCommonNodeFamilies
public import Papers.arxiv_2210_08167.PathSchemes
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Concrete Examples from `Comb_R1.tex` (`arXiv:2210.08167v3`)

Formalizes all five concrete examples from the paper using the general combinatorial bijections,
recurrences, overlap-freeness criteria, and generating-function theorems, together with
non-vacuity witnesses for `IsTwoToothFamily` and `IsFiniteMetatileTwoRGeQ`:

1. **$\mathcal{Q} = \{1, 2, 4\}$ and $\{1, 4\}$** (`Comb_R1.tex:230-240`):
   `example_one_two_four_pair_one_four`.
2. **$\mathcal{Q} = \{2\}$** (`Comb_R1.tex:468-479`, with the printed $B_{n-2,k-1}$ / $S_{n-2,k-1}$
   corrected to $B_{n-3,k-1}$ / $S_{n-3,k-1}$): `isTwoToothFamily_singleton_two`,
   `isFiniteMetatileTwoRGeQ_singleton_two`, `example_two_tilingKCount_eq`,
   `example_two_tilingCount_eq`, `example_two_shifted_sepFreeKCount_eq`,
   `example_two_sepFreeKCount_eq`, and `example_two_no_overlap`.
3. **$\mathcal{Q} = \{1, 3, 5\}$** (`Comb_R1.tex:713-723`): `isWellBased_one_three_five`,
   `allowedDiffList_one_three_five`, `example_one_three_five_tilingKCount_eq`,
   `example_one_three_five_generatingFunction_mul`, and
   `example_one_three_five_generatingFunction_eq`.
4. **$\mathcal{Q} = \{2, 4\}$** (`Comb_R1.tex:822-834`, OEIS A224809):
   `allowedDiffList_two_four`, `example_two_four_tilingKCount_eq`,
   `example_two_four_tilingCount_eq`, `example_two_four_generatingFunction_mul`, and
   `example_two_four_generatingFunction_eq`.
5. **$\mathcal{Q} = \{3\}$** (`Comb_R1.tex:867-884`, OEIS A006500 & Konvalina--Liu):
   `allowedDiffList_singleton_three`, `example_three_tilingKCount_eq`,
   `example_three_tilingCount_eq`, `example_three_generatingFunction_mul`,
   `example_three_generatingFunction_eq`, and `example_three_konvalina_liu`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

private lemma allowedDiffList_eq_of_toFinset_of_sorted {Q : Finset ℕ} {l : List ℕ}
    (hs : l.Pairwise (· < ·)) (hset : l.toFinset = allowedDiffs Q) :
    allowedDiffList Q = l := by
  have hnodup_l : l.Nodup := hs.imp fun h ↦ ne_of_lt h
  have hnodup_a : (allowedDiffList Q).Nodup := (allowedDiffList_sorted Q).imp fun h ↦ ne_of_lt h
  have hperm := (List.perm_ext_iff_of_nodup hnodup_a hnodup_l).mpr fun d ↦ by
    rw [mem_allowedDiffList, ← hset, List.mem_toFinset]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (lt_irrefl _ (lt_trans h1 h2)).elim)
    (allowedDiffList_sorted Q) hs

private lemma sum_Icc_one_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 3, f m = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_one_seven {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 7, f m =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    sum_Icc_one_three]

private lemma sum_Icc_one_eight {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 8, f m =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_seven]

private lemma sum_Icc_one_nine {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 9, f m =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_eight]

/-! ### 1. Example `Q = {1, 2, 4}` / `{1, 4}` (`Comb_R1.tex:230-240`) -/

section ExampleOneTwoFour

/-- Concrete illustration (`Comb_R1.tex:230-240`): for `Q = {1, 2, 4}`, the corresponding
`(3, 1, 1)`-comb `C` has length `5`; `{1, 4}` is the minimal multi-element `Q`-separation-free
subset (`{1, 4} ∈ sepFreeSubsets Q n ↔ 4 ≤ n` while every `S ∈ sepFreeSubsets Q 3` has `#S ≤ 1`);
and for `4 ≤ n`, the corresponding restricted-overlap tiling `T` of `{1, …, n + 4}` places combs
at `{1, 4}` (requiring board length `n + 4 ≥ 8`) and fills cell `7` and all cells `z ≥ 9` up to
`n + 4` with unit squares. -/
theorem example_one_two_four_pair_one_four (n : ℕ) :
    let Q : Finset ℕ := {1, 2, 4}
    let C := combOfSet Q (by decide) (by decide)
    C.length = 5 ∧
      (({1, 4} : Finset ℕ) ∈ sepFreeSubsets Q n ↔ 4 ≤ n) ∧
      (∀ S ∈ sepFreeSubsets Q 3, #S ≤ 1) ∧
      (∀ (hn : 4 ≤ n) (hmem : ({1, 4} : Finset ℕ) ∈ sepFreeSubsets Q n),
        let T := sepFreeSubsetsEquivRestrictedOverlapTiling (Q := Q) (by decide) (by decide) n
          ⟨{1, 4}, hmem⟩
        T.combStarts = {1, 4} ∧ 8 ≤ n + 4 ∧ 7 ∈ T.squares ∧
          ∀ z, 9 ≤ z → z ≤ n + 4 → z ∈ T.squares) := by
  intro Q C
  have hmax : maxSep Q = 4 := by decide
  have hlen : C.length = 5 := by rw [length_combOfSet, hmax]
  have hmem_iff : ({1, 4} : Finset ℕ) ∈ sepFreeSubsets Q n ↔ 4 ≤ n := by
    rw [mem_sepFreeSubsets]
    refine ⟨fun ⟨hsub, _⟩ ↦ (Finset.mem_Icc.mp (hsub (by simp))).2, fun hn ↦ ⟨fun x hx ↦ ?_, by
      rw [isSepFree_iff_forall_lt]; intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | omega | decide⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3 : ∀ S ∈ sepFreeSubsets Q 3, #S ≤ 1 := by
    intro S hS
    rcases mem_sepFreeSubsets.mp hS with ⟨hsub, hsep⟩
    by_contra hlt
    rcases Finset.one_lt_card.mp (by omega : 1 < #S) with ⟨x, hx, y, hy, hne⟩
    have hxI := Finset.mem_Icc.mp (hsub hx)
    have hyI := Finset.mem_Icc.mp (hsub hy)
    have hnot := isSepFree_iff.mp hsep x hx y hy hne
    have hdiff : Int.natAbs ((x : ℤ) - y) = 1 ∨ Int.natAbs ((x : ℤ) - y) = 2 := by omega
    rcases hdiff with hd | hd <;> rw [hd] at hnot <;> exact hnot (by decide)
  refine ⟨hlen, hmem_iff, h3, fun hn hmem ↦ ?_⟩
  dsimp only
  have hcells : C.cells = ({0, 1, 2, 4} : Finset ℕ) := by
    rw [cells_combOfSet, combCells_def]
  have hbi : (sepFreeSubsetsEquivRestrictedOverlapTiling (Q := Q) (by decide) (by decide) n
      ⟨{1, 4}, hmem⟩).combStarts.biUnion (fun x ↦ C.cells.image (· + x)) =
      ({1, 2, 3, 4, 5, 6, 8} : Finset ℕ) := by
    rw [sepFreeSubsetsEquivRestrictedOverlapTiling_apply_combStarts, hcells]
    exact show (({1, 4} : Finset ℕ).biUnion fun x ↦ ({0, 1, 2, 4} : Finset ℕ).image (· + x)) =
      {1, 2, 3, 4, 5, 6, 8} by decide
  have hsq : (sepFreeSubsetsEquivRestrictedOverlapTiling (Q := Q) (by decide) (by decide) n
      ⟨{1, 4}, hmem⟩).squares =
      Finset.Icc 1 (n + 4) \ ({1, 2, 3, 4, 5, 6, 8} : Finset ℕ) := by
    rw [RestrictedOverlapTiling.squares_eq_sdiff, hbi, hmax]
  refine ⟨sepFreeSubsetsEquivRestrictedOverlapTiling_apply_combStarts _ _ _ _, by omega, ?_,
    fun z hz1 hz2 ↦ ?_⟩
  · rw [hsq, Finset.mem_sdiff, Finset.mem_Icc]; exact ⟨by omega, by decide⟩
  · rw [hsq, Finset.mem_sdiff, Finset.mem_Icc]
    refine ⟨⟨by omega, hz2⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

end ExampleOneTwoFour

/-! ### 2. Example `Q = {2}` (`Comb_R1.tex:468-479`, repaired `B_{n-3,k-1}` / `S_{n-3,k-1}`) -/

section ExampleTwo

private lemma qTwoTooth_1_1_2 : Q_twoTooth 1 1 2 = ({2} : Finset ℕ) := by
  rw [Q_twoTooth_def]; decide

/-- Non-vacuity witness: `{2}` belongs to `IsTwoToothFamily` (`l = 1`, `r = 1`, `q = 2`). -/
theorem isTwoToothFamily_singleton_two : IsTwoToothFamily ({2} : Finset ℕ) :=
  isTwoToothFamily_iff.mpr
    ⟨1, 1, 2, by decide, by decide, by decide, by decide, qTwoTooth_1_1_2.symm⟩

/-- Non-vacuity witness: `{2}` belongs to `IsFiniteMetatileTwoRGeQ` (`r = 1`, `q = 2`). -/
theorem isFiniteMetatileTwoRGeQ_singleton_two : IsFiniteMetatileTwoRGeQ ({2} : Finset ℕ) :=
  isFiniteMetatileTwoRGeQ_iff.mpr ⟨by decide, by decide, 1, ⟨1, by decide⟩, by decide, by decide⟩

/-- Recurrence for `tilingKCount` on `Q = {2}` (`Comb_R1.tex:468-471`, repairing the printed
`B_{n-2,k-1}` to `B_{n-3,k-1}`). -/
theorem example_two_tilingKCount_eq (n k : ℤ) :
    let C := combOfSet ({2} : Finset ℕ) (by decide) (by decide)
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        tilingKCount C (n - 1) k + tilingKCount C (n - 3) (k - 1) +
        tilingKCount C (n - 4) (k - 2) := by
  intro C
  have h := congrArg (Nat.cast (R := ℤ))
    (twoTooth_tilingKCount_eq (l := 1) (r := 1) (q := 2)
      (by decide) (by decide) (by decide) (by decide) n k)
  have hC : combOfSet (Q_twoTooth 1 1 2)
      (Q_twoTooth_nonempty 1 (by decide) (by decide)) (Q_twoTooth_pos 1 1 2) = C := by
    apply Comb.cells_injective
    rw [cells_combOfSet, cells_combOfSet, qTwoTooth_1_1_2]
  have hch : (0 - (1 - 1) * 0).choose 0 = 1 := rfl
  rw [hC] at h
  simp only [show (2 + 1 = 1 + 1) ↔ False by decide, ↓reduceIte] at h
  rw [show (2 - 1 - 1 : ℕ) = 0 by rfl, Finset.Icc_self,
    Finset.sum_singleton, show (0 / 1 : ℕ) = 0 by rfl, Finset.Icc_self, Finset.sum_singleton,
    hch, one_mul] at h
  push_cast at h
  rw [show n - 2 - 1 = n - 3 by ring, show n - 1 - 2 - 1 - 0 = n - 4 by ring,
    show k - 2 - 0 = k - 2 by ring] at h
  exact h

/-- Total tiling count recurrence for `Q = {2}` (`Comb_R1.tex:468-471`). -/
theorem example_two_tilingCount_eq (n : ℤ) :
    let C := combOfSet ({2} : Finset ℕ) (by decide) (by decide)
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) +
        tilingCount C (n - 1) + tilingCount C (n - 3) + tilingCount C (n - 4) := by
  intro C
  have h := congrArg (Nat.cast (R := ℤ))
    (twoTooth_tilingCount_eq (l := 1) (r := 1) (q := 2)
      (by decide) (by decide) (by decide) (by decide) n)
  have hC : combOfSet (Q_twoTooth 1 1 2)
      (Q_twoTooth_nonempty 1 (by decide) (by decide)) (Q_twoTooth_pos 1 1 2) = C := by
    apply Comb.cells_injective
    rw [cells_combOfSet, cells_combOfSet, qTwoTooth_1_1_2]
  rw [hC] at h
  simp only [show (2 + 1 = 1 + 1) ↔ False by decide, ↓reduceIte] at h
  rw [show (2 - 1 - 1 : ℕ) = 0 by rfl, Finset.Icc_self,
    Finset.sum_singleton, Nat.cast_zero, oneLBonacci_zero, one_mul] at h
  push_cast at h
  rw [show n - 2 - 1 = n - 3 by ring, show n - 1 - 2 - 1 - 0 = n - 4 by ring] at h
  exact h

/-- Shifted `S_{n,k} = B_{n+2,k}` form of the `Q = {2}` recurrence (`Comb_R1.tex:472-473`,
repaired to `B_{n-1,k-1} = S_{n-3,k-1}`). -/
theorem example_two_shifted_sepFreeKCount_eq (n k : ℤ) :
    let C := combOfSet ({2} : Finset ℕ) (by decide) (by decide)
    (tilingKCount C (n + 2) k : ℤ) =
      (if n = -2 ∧ k = 0 then (1 : ℤ) else 0) +
        tilingKCount C (n + 1) k + tilingKCount C (n - 1) (k - 1) +
        tilingKCount C (n - 2) (k - 2) := by
  intro C
  have h := example_two_tilingKCount_eq (n + 2) k
  have hC : combOfSet ({2} : Finset ℕ) (by decide) (by decide) = C :=
    Comb.cells_injective (by dsimp only [C])
  rw [hC] at h
  simp only [show (n + 2 = 0) ↔ (n = -2) by omega, show n + 2 - 1 = n + 1 by ring,
    show n + 2 - 3 = n - 1 by ring, show n + 2 - 4 = n - 2 by ring] at h
  exact h

/-- Direct `sepFreeKCount {2}` recurrence for `n ≥ 4` (`Comb_R1.tex:472-473`, repaired to
`S_{n-3,k-1}`). -/
theorem example_two_sepFreeKCount_eq {n : ℕ} (hn : 4 ≤ n) (k : ℤ) :
    sepFreeKCount ({2} : Finset ℕ) n k =
      sepFreeKCount ({2} : Finset ℕ) ((n : ℤ) - 1) k +
        sepFreeKCount ({2} : Finset ℕ) ((n : ℤ) - 3) (k - 1) +
        sepFreeKCount ({2} : Finset ℕ) ((n : ℤ) - 4) (k - 2) := by
  have hQ : ({2} : Finset ℕ).Nonempty := ⟨2, by simp⟩
  have hpos : ∀ x ∈ ({2} : Finset ℕ), 1 ≤ x := by simp
  have hmax : maxSep ({2} : Finset ℕ) = 2 := by decide
  have h0 := sepFreeKCount_eq_tilingKCount hQ hpos n k
  have h1 := sepFreeKCount_eq_tilingKCount hQ hpos (n - 1) k
  have h3 := sepFreeKCount_eq_tilingKCount hQ hpos (n - 3) (k - 1)
  have h4 := sepFreeKCount_eq_tilingKCount hQ hpos (n - 4) (k - 2)
  rw [hmax] at h0 h1 h3 h4
  push_cast at h0 h1 h3 h4
  have hz1 : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have hz3 : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
  have hz4 : ((n : ℤ) - 4) = ((n - 4 : ℕ) : ℤ) := by omega
  have hrec := example_two_shifted_sepFreeKCount_eq n k
  dsimp only at hrec
  rw [ite_eq_right_iff.mpr (by omega), zero_add] at hrec
  have hC : combOfSet ({2} : Finset ℕ) (by decide) (by decide) =
      combOfSet ({2} : Finset ℕ) hQ hpos :=
    Comb.cells_injective (by simp only [cells_combOfSet])
  rw [hC] at hrec
  rw [hz1, hz3, hz4, h0, h1, h3, h4,
    show ((n - 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 1 by omega,
    show ((n - 3 : ℕ) : ℤ) + 2 = (n : ℤ) - 1 by omega,
    show ((n - 4 : ℕ) : ℤ) + 2 = (n : ℤ) - 2 by omega]
  exact_mod_cast hrec

/-- No two distinct combs overlap in any restricted-overlap tiling for `Q = {2}`
(`Comb_R1.tex:477-478`). -/
theorem example_two_no_overlap (n : ℕ)
    (T : RestrictedOverlapTiling (combOfSet ({2} : Finset ℕ) (by decide) (by decide)) n)
    {x y : ℕ} (hx : x ∈ T.combStarts) (hy : y ∈ T.combStarts) (hxy : x ≠ y) :
    let C := combOfSet ({2} : Finset ℕ) (by decide) (by decide)
    Disjoint (C.cells.image (· + x)) (C.cells.image (· + y)) := by
  have harith : ({2} : Finset ℕ) = arithProgressSet 1 2 := by
    ext z; simp only [Finset.mem_singleton, mem_arithProgressSet, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨1, ⟨le_rfl, le_rfl⟩, by omega⟩, fun ⟨i, ⟨_, _⟩, hi⟩ ↦ by omega⟩
  have hC : combOfSet ({2} : Finset ℕ) (by decide) (by decide) =
      Comb.uniform 1 1 2 Nat.one_pos (by decide) (by decide) := by
    have h := combOfSet_arithProgressSet (j := 1) (m := 2) le_rfl (by decide)
    refine (Comb.cells_injective ?_).trans h
    rw [cells_combOfSet, cells_combOfSet, harith]
  dsimp only
  revert T hx hy
  rw [hC]
  intro T hx hy
  exact disjoint_comb_cells_of_uniform_one (by decide) (by decide) T hx hy hxy

end ExampleTwo

/-! ### 3. Example `Q = {1, 3, 5}` (`Comb_R1.tex:713-723`) -/

section ExampleOneThreeFive

/-- `{1, 3, 5}` is a well-based set (`Comb_R1.tex:713`). -/
theorem isWellBased_one_three_five : IsWellBased ({1, 3, 5} : Finset ℕ) := by decide

/-- Allowed difference list `[2, 4]` for `{1, 3, 5}` (`Comb_R1.tex:714-715`). -/
theorem allowedDiffList_one_three_five :
    allowedDiffList ({1, 3, 5} : Finset ℕ) = [2, 4] :=
  allowedDiffList_eq_of_toFinset_of_sorted (by decide) (by decide)

/-- Theorem 5 (`T:wb`) recurrence for `Q = {1, 3, 5}` (`Comb_R1.tex:715-721`). -/
theorem example_one_three_five_tilingKCount_eq (n k : ℤ) :
    let C := combOfSet ({1, 3, 5} : Finset ℕ) (by decide) (by decide)
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) -
        (if n = 2 ∧ k = 1 then 1 else 0) - (if n = 4 ∧ k = 1 then 1 else 0) +
        tilingKCount C (n - 1) k + tilingKCount C (n - 2) (k - 1) -
        tilingKCount C (n - 3) (k - 1) + tilingKCount C (n - 4) (k - 1) -
        tilingKCount C (n - 5) (k - 1) + tilingKCount C (n - 6) (k - 1) := by
  have h := wellBased_tilingKCount_eq isWellBased_one_three_five n k
  have hmax : maxSep ({1, 3, 5} : Finset ℕ) = 5 := by decide
  dsimp only at h ⊢
  rw [allowedDiffList_one_three_five, hmax] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    at h
  rw [h, show n - 2 - 1 = n - 3 by ring, show n - 4 - 1 = n - 5 by ring,
    show n - 5 - 1 = n - 6 by ring]
  ring

/-- Polynomial generating-function identity for `sepFreeCount {1, 3, 5}` over any commutative ring
(`Comb_R1.tex:721-723`). -/
theorem example_one_three_five_generatingFunction_mul {R : Type*} [CommRing R] :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount ({1, 3, 5} : Finset ℕ) n : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 +
          PowerSeries.X ^ 5 - PowerSeries.X ^ 6) =
      1 + PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by
  have h := wellBased_generatingFunction_mul (R := R) isWellBased_one_three_five
  have hc : (1 + ∑ d ∈ ({1, 3, 5} : Finset ℕ), PowerSeries.X ^ d : PowerSeries R) =
      1 + PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      pow_one]
    ring
  dsimp only at h
  rw [hc] at h
  have hden : (1 - PowerSeries.X) *
        (1 + PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 : PowerSeries R) -
        PowerSeries.X =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 +
        PowerSeries.X ^ 5 - PowerSeries.X ^ 6 := by ring
  rwa [hden] at h

/-- Rational generating function for `sepFreeCount {1, 3, 5}` over any field (`Comb_R1.tex:722-723`,
Kitaev's generating function). -/
theorem example_one_three_five_generatingFunction_eq {K : Type*} [Field K] :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount ({1, 3, 5} : Finset ℕ) n : K)) =
      (1 + PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 +
          PowerSeries.X ^ 5 - PowerSeries.X ^ 6)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr
    (example_one_three_five_generatingFunction_mul (R := K))
  simp

end ExampleOneThreeFive

/-! ### 4. Example `Q = {2, 4}` (`Comb_R1.tex:822-834`, OEIS A224809) -/

section ExampleTwoFour

/-- Allowed difference list `[1, 3]` for `{2, 4}` (`Comb_R1.tex:822-823`). -/
theorem allowedDiffList_two_four : allowedDiffList ({2, 4} : Finset ℕ) = [1, 3] :=
  allowedDiffList_eq_of_toFinset_of_sorted (by decide) (by decide)

private lemma isOneArcFamily_two_four : IsOneArcFamily ({2, 4} : Finset ℕ) :=
  (oneArc_classI_examples_le_seven ({2, 4} : Finset ℕ) (by decide)).2

private lemma lastTooth_two_four :
    (combOfSet ({2, 4} : Finset ℕ) (by decide) (by decide)).lastTooth = 1 := by
  rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList (by decide) (by decide)
    (by rw [allowedDiffList_two_four]; decide)]
  have hmax : maxSep ({2, 4} : Finset ℕ) = 4 := by decide
  have hlast : ([1, 3] : List ℕ).getLast (by decide) = 3 := rfl
  simp only [allowedDiffList_two_four, hlast, hmax]

/-- Theorem 6 (`T:min1arc`) recurrence for `Q = {2, 4}` (`Comb_R1.tex:822-827`). -/
theorem example_two_four_tilingKCount_eq (n k : ℤ) :
    let C := combOfSet ({2, 4} : Finset ℕ) (by decide) (by decide)
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) - (if n = 3 ∧ k = 1 then 1 else 0) +
        tilingKCount C (n - 1) k + tilingKCount C (n - 3) (k - 1) -
        tilingKCount C (n - 4) (k - 1) + tilingKCount C (n - 5) (k - 1) +
        tilingKCount C (n - 6) (k - 2) - tilingKCount C (n - 9) (k - 3) := by
  have h := isOneArcFamily_two_four.tilingKCount_eq n k
  have hmax : maxSep ({2, 4} : Finset ℕ) = 4 := by decide
  have hdrop : ([1, 3] : List ℕ).dropLast = [1] := rfl
  dsimp only at h ⊢
  rw [allowedDiffList_two_four, lastTooth_two_four, hmax, hdrop] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] at h
  rw [h, show (4 : ℤ) - 1 = 3 by ring, show n - 4 + 1 = n - 3 by ring,
    show n - 3 - 1 = n - 4 by ring, show n - 4 - 1 = n - 5 by ring,
    show n - 5 - 1 = n - 6 by ring, show n - 2 * 4 + 1 - 1 - 1 = n - 9 by ring]
  ring

/-- Total tiling count recurrence for `Q = {2, 4}` (`Comb_R1.tex:830-831`). -/
theorem example_two_four_tilingCount_eq (n : ℤ) :
    let C := combOfSet ({2, 4} : Finset ℕ) (by decide) (by decide)
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) - (if n = 3 then 1 else 0) +
        tilingCount C (n - 1) + tilingCount C (n - 3) - tilingCount C (n - 4) +
        tilingCount C (n - 5) + tilingCount C (n - 6) - tilingCount C (n - 9) := by
  have h := isOneArcFamily_two_four.tilingCount_eq n
  have hmax : maxSep ({2, 4} : Finset ℕ) = 4 := by decide
  have hdrop : ([1, 3] : List ℕ).dropLast = [1] := rfl
  dsimp only at h ⊢
  rw [allowedDiffList_two_four, lastTooth_two_four, hmax, hdrop] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
    Nat.cast_one] at h
  rw [h, show (4 : ℤ) - 1 = 3 by ring, show n - 4 + 1 = n - 3 by ring,
    show n - 3 - 1 = n - 4 by ring, show n - 4 - 1 = n - 5 by ring,
    show n - 5 - 1 = n - 6 by ring, show n - 2 * 4 + 1 - 1 - 1 = n - 9 by ring]
  ring

private def alpha24 (R : Type*) [Ring R] : ℕ → R
  | 3 => -1
  | _ => 0

private def beta24 (R : Type*) [Ring R] : ℕ → R
  | 1 | 3 | 5 | 6 => 1
  | 4 | 9 => -1
  | _ => 0

private lemma alpha24_gt_three {R : Type*} [Ring R] {m : ℕ} (hm : 3 < m) :
    alpha24 R m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rfl

private lemma beta24_gt_nine {R : Type*} [Ring R] {m : ℕ} (hm : 9 < m) :
    beta24 R m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 10 := ⟨m - 10, by omega⟩
  rfl

private lemma twoFour_int_rec {R : Type*} [CommRing R]
    (hQ : ({2, 4} : Finset ℕ).Nonempty) (hpos : ∀ x ∈ ({2, 4} : Finset ℕ), 1 ≤ x) (n : ℤ) :
    let C := combOfSet ({2, 4} : Finset ℕ) hQ hpos
    (tilingCount C n : R) = (if n = 0 then (1 : R) else 0) +
      ∑ m ∈ Finset.Icc 1 n.toNat, (alpha24 R m * (if n = (m : ℤ) then (1 : R) else 0) +
        beta24 R m * (tilingCount C (n - m) : R)) := by
  intro C
  have hrec := congrArg (Int.cast (R := R)) (example_two_four_tilingCount_eq n)
  have hC : combOfSet ({2, 4} : Finset ℕ) (by decide) (by decide) = C :=
    Comb.cells_injective (by simp only [C, cells_combOfSet])
  rw [hC] at hrec
  push_cast at hrec
  have hsum : (∑ m ∈ Finset.Icc 1 n.toNat,
      (alpha24 R m * (if n = (m : ℤ) then (1 : R) else 0) +
        beta24 R m * (tilingCount C (n - m) : R))) =
      ∑ m ∈ Finset.Icc 1 9,
        (alpha24 R m * (if n = (m : ℤ) then (1 : R) else 0) +
          beta24 R m * (tilingCount C (n - m) : R)) := by
    refine Eq.trans
      (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right 9 n.toNat)) ?_)
      (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left 9 n.toNat)) ?_).symm
    · intro m hm hnot
      have hmn : n.toNat < m := by
        have := (Finset.mem_Icc.mp hm).1
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
      rw [ite_eq_right_iff.mpr (by omega), mul_zero, zero_add,
        tilingCount_of_neg (by omega : n - (m : ℤ) < 0), Nat.cast_zero, mul_zero]
    · intro m hm hnot
      have hm9 : 9 < m := by
        have := (Finset.mem_Icc.mp hm).1
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
      rw [alpha24_gt_three (by omega), beta24_gt_nine hm9, zero_mul, zero_mul, add_zero]
  rw [hsum, sum_Icc_one_nine]
  dsimp only [alpha24, beta24]
  rw [hrec]
  simp only [Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, neg_one_mul, add_zero, zero_add]
  ring

private lemma twoFour_den_eq (R : Type*) [CommRing R] :
    (1 : PowerSeries R) - PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else beta24 R m) =
      1 - PowerSeries.X - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 - PowerSeries.X ^ 5 -
        PowerSeries.X ^ 6 + PowerSeries.X ^ 9 := by
  have hβ : PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else beta24 R m) =
      ∑ m ∈ Finset.Icc 1 9, PowerSeries.C (beta24 R m) * PowerSeries.X ^ m :=
    powerSeries_mk_ite_eq_sum_Icc 9 (beta24 R) fun _ hm ↦ beta24_gt_nine hm
  rw [hβ, sum_Icc_one_nine]
  dsimp only [beta24]
  simp only [map_zero, map_one, map_neg, zero_mul, one_mul, neg_one_mul, add_zero, pow_one]
  ring

private lemma twoFour_num_eq (R : Type*) [CommRing R] :
    (1 : PowerSeries R) + PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else alpha24 R m) =
      1 - PowerSeries.X ^ 3 := by
  have hα : PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else alpha24 R m) =
      ∑ m ∈ Finset.Icc 1 3, PowerSeries.C (alpha24 R m) * PowerSeries.X ^ m :=
    powerSeries_mk_ite_eq_sum_Icc 3 (alpha24 R) fun _ hm ↦ alpha24_gt_three hm
  rw [hα, sum_Icc_one_three]
  dsimp only [alpha24]
  simp only [map_zero, map_neg, map_one, zero_mul, neg_one_mul, zero_add]
  ring

/-- Polynomial generating-function identity for `tilingCount` on `Q = {2, 4}` over any
commutative ring (`Comb_R1.tex:830-833`, OEIS A224809). -/
theorem example_two_four_generatingFunction_mul {R : Type*} [CommRing R] :
    let C := combOfSet ({2, 4} : Finset ℕ) (by decide) (by decide)
    PowerSeries.mk (fun n : ℕ ↦ (tilingCount C n : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 - PowerSeries.X ^ 5 -
          PowerSeries.X ^ 6 + PowerSeries.X ^ 9) =
      1 - PowerSeries.X ^ 3 := by
  intro C
  have hgf := generatingFunction_mul_of_int_recurrence 0 (fun n : ℤ ↦ (tilingCount C n : R))
    (alpha24 R) (beta24 R)
    (fun n hn ↦ by rw [show (n : ℤ) = 0 by omega, tilingCount_zero, Nat.cast_one])
    fun n ↦ twoFour_int_rec (by decide) (by decide) n
  have hmk_eq : (1 : PowerSeries R) + PowerSeries.mk (fun m ↦ if m = 0 then (0 : R) else
      alpha24 R (m + 0) + ∑ j ∈ Finset.Icc 1 0, beta24 R (m + j)) =
      1 - PowerSeries.X ^ 3 := by
    rw [← twoFour_num_eq R]
    congr 2; funext m
    simp only [add_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
  have hmk0 : PowerSeries.mk (fun n : ℕ ↦ (tilingCount C ((n + 0 : ℕ) : ℤ) : R)) =
      PowerSeries.mk (fun n : ℕ ↦ (tilingCount C n : R)) := rfl
  rw [hmk0, twoFour_den_eq R, hmk_eq] at hgf
  exact hgf

/-- Rational generating function for `tilingCount` on `Q = {2, 4}` over any field
(`Comb_R1.tex:831-833`, OEIS A224809). -/
theorem example_two_four_generatingFunction_eq {K : Type*} [Field K] :
    let C := combOfSet ({2, 4} : Finset ℕ) (by decide) (by decide)
    PowerSeries.mk (fun n : ℕ ↦ (tilingCount C n : K)) =
      (1 - PowerSeries.X ^ 3) *
        (1 - PowerSeries.X - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 - PowerSeries.X ^ 5 -
          PowerSeries.X ^ 6 + PowerSeries.X ^ 9)⁻¹ := by
  intro C
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr
    (example_two_four_generatingFunction_mul (R := K))
  simp

end ExampleTwoFour

/-! ### 5. Example `Q = {3}` (`Comb_R1.tex:867-884`, OEIS A006500 & Konvalina–Liu) -/
section ExampleThree

/-- Allowed difference list `[1, 2]` for `{3}` (`Comb_R1.tex:867-868`). -/
theorem allowedDiffList_singleton_three : allowedDiffList ({3} : Finset ℕ) = [1, 2] :=
  allowedDiffList_eq_of_toFinset_of_sorted (by decide) (by decide)

private lemma isFourLSubOneFamily_three : IsFourLSubOneFamily ({3} : Finset ℕ) :=
  theorem_4l_sub_one_examples_le_nine ({3} : Finset ℕ) (by decide)

/-- Theorem 7 (`T:4l-1`) recurrence for `Q = {3}` (`Comb_R1.tex:867-871`). -/
theorem example_three_tilingKCount_eq (n k : ℤ) :
    let C := combOfSet ({3} : Finset ℕ) (by decide) (by decide)
    (tilingKCount C n k : ℤ) =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) - (if n = 2 ∧ k = 1 then 1 else 0) +
        tilingKCount C (n - 1) k + tilingKCount C (n - 2) (k - 1) -
        tilingKCount C (n - 3) (k - 1) + tilingKCount C (n - 4) (k - 1) +
        tilingKCount C (n - 5) (k - 2) + tilingKCount C (n - 6) (k - 3) -
        tilingKCount C (n - 7) (k - 3) - tilingKCount C (n - 8) (k - 4) := by
  have h := isFourLSubOneFamily_three.tilingKCount_eq n k
  have hmax : maxSep ({3} : Finset ℕ) = 3 := by decide
  have hfirst : (combOfSet ({3} : Finset ℕ) (by decide) (by decide)).firstTooth = 1 := by
    have h1 := firstTooth_combOfSet_eq_head_allowedDiffList (Q := ({3} : Finset ℕ))
      (by decide) (by decide) (by rw [allowedDiffList_singleton_three]; decide)
    simp only [allowedDiffList_singleton_three, List.head_cons] at h1
    exact h1
  have hdrop : (([1, 2] : List ℕ).drop 1).dropLast = [] := rfl
  dsimp only at h ⊢
  rw [allowedDiffList_singleton_three, hfirst, hmax, hdrop] at h
  simp only [List.map_nil, List.sum_nil, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  rw [h, show (2 : ℤ) * 1 = 2 by ring,
    show n - 2 - 1 = n - 3 by ring, show n - 3 - 1 = n - 4 by ring,
    show n - 4 - 1 = n - 5 by ring, show n - 3 - 2 - 1 = n - 6 by ring,
    show n - 3 - 3 * 1 - 1 = n - 7 by ring, show n - 3 - 4 * 1 - 1 = n - 8 by ring]

/-- Total tiling count recurrence for `Q = {3}` (`Comb_R1.tex:877-879`). -/
theorem example_three_tilingCount_eq (n : ℤ) :
    let C := combOfSet ({3} : Finset ℕ) (by decide) (by decide)
    (tilingCount C n : ℤ) =
      (if n = 0 then (1 : ℤ) else 0) - (if n = 2 then 1 else 0) +
        tilingCount C (n - 1) + tilingCount C (n - 2) - tilingCount C (n - 3) +
        tilingCount C (n - 4) + tilingCount C (n - 5) + tilingCount C (n - 6) -
        tilingCount C (n - 7) - tilingCount C (n - 8) := by
  have h := isFourLSubOneFamily_three.tilingCount_eq n
  have hmax : maxSep ({3} : Finset ℕ) = 3 := by decide
  have hfirst : (combOfSet ({3} : Finset ℕ) (by decide) (by decide)).firstTooth = 1 := by
    have h1 := firstTooth_combOfSet_eq_head_allowedDiffList (Q := ({3} : Finset ℕ))
      (by decide) (by decide) (by rw [allowedDiffList_singleton_three]; decide)
    simp only [allowedDiffList_singleton_three, List.head_cons] at h1
    exact h1
  have hdrop : (([1, 2] : List ℕ).drop 1).dropLast = [] := rfl
  dsimp only at h ⊢
  rw [allowedDiffList_singleton_three, hfirst, hmax, hdrop] at h
  simp only [List.map_nil, List.sum_nil, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  rw [h, show (2 : ℤ) * 1 = 2 by ring,
    show n - 2 - 1 = n - 3 by ring, show n - 3 - 1 = n - 4 by ring,
    show n - 4 - 1 = n - 5 by ring, show n - 3 - 2 - 1 = n - 6 by ring,
    show n - 3 - 3 * 1 - 1 = n - 7 by ring, show n - 3 - 4 * 1 - 1 = n - 8 by ring]

private def alpha3 (R : Type*) [Ring R] : ℕ → R
  | 2 => -1
  | _ => 0

private def beta3 (R : Type*) [Ring R] : ℕ → R
  | 1 | 2 | 4 | 5 | 6 => 1
  | 3 | 7 | 8 => -1
  | _ => 0

private lemma alpha3_gt_eight {R : Type*} [Ring R] {m : ℕ} (hm : 8 < m) : alpha3 R m = 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m' <;> first | omega | rfl

private lemma beta3_gt_eight {R : Type*} [Ring R] {m : ℕ} (hm : 8 < m) : beta3 R m = 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m' <;> first | omega | rfl

/-- Polynomial generating-function identity for `sepFreeCount {3}` over any commutative ring
(`Comb_R1.tex:877-884`, OEIS A006500). -/
theorem example_three_generatingFunction_mul {R : Type*} [CommRing R] :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount ({3} : Finset ℕ) n : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
          PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
  have hQ : ({3} : Finset ℕ).Nonempty := ⟨3, by simp⟩
  have hpos : ∀ x ∈ ({3} : Finset ℕ), 1 ≤ x := by simp
  have hgf := sepFreeCount_generatingFunction_mul_of_finite_support (R := R)
    (Q := ({3} : Finset ℕ)) hQ hpos 8 7 le_rfl (alpha3 R) (beta3 R)
    (fun _ hm ↦ ⟨alpha3_gt_eight hm, beta3_gt_eight hm⟩)
    fun n ↦ by
      have hrec := congrArg (Int.cast (R := R)) (example_three_tilingCount_eq n)
      have hC : combOfSet ({3} : Finset ℕ) (by decide) (by decide) =
          combOfSet ({3} : Finset ℕ) hQ hpos :=
        Comb.cells_injective (by simp only [cells_combOfSet])
      rw [hC] at hrec
      push_cast at hrec
      rw [sum_Icc_one_eight]
      dsimp only [alpha3, beta3]
      rw [hrec]
      simp only [Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, neg_one_mul, zero_add]
      ring
  have hmax : maxSep ({3} : Finset ℕ) = 3 := by decide
  rw [hmax] at hgf
  have hden : (1 : PowerSeries R) -
        ∑ m ∈ Finset.Icc 1 8, PowerSeries.C (beta3 R m) * PowerSeries.X ^ m =
      1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8 := by
    rw [sum_Icc_one_eight]
    dsimp only [beta3]
    simp only [map_one, map_neg, one_mul, neg_one_mul, pow_one]
    ring
  have hnum : (1 : PowerSeries R) + ∑ m ∈ Finset.Icc 1 7,
        PowerSeries.C (alpha3 R (m + 3) + ∑ j ∈ Finset.Icc 1 3, beta3 R (m + j)) *
          PowerSeries.X ^ m =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by
    rw [sum_Icc_one_seven]
    simp_rw [sum_Icc_one_three]
    dsimp only [alpha3, beta3]
    simp only [map_add, map_one, map_neg, zero_add, add_zero, pow_one]
    ring
  rwa [hden, hnum] at hgf

/-- Rational generating function for `sepFreeCount {3}` over any field
(`Comb_R1.tex:879-884`, OEIS A006500). -/
theorem example_three_generatingFunction_eq {K : Type*} [Field K] :
    PowerSeries.mk (fun n : ℕ ↦ (sepFreeCount ({3} : Finset ℕ) n : K)) =
      (1 + PowerSeries.X + PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 -
          PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 6 - PowerSeries.X ^ 7) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
          PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7 + PowerSeries.X ^ 8)⁻¹ := by
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr
    (example_three_generatingFunction_mul (R := K))
  simp

private def resLen3 (m j : ℕ) (r : Fin 3) : ℕ := if r.1 < j then m + 1 else m

private def projRes3 (m j : ℕ) (hj : j < 3) (S : sepFreeSubsets {3} (3 * m + j))
    (r : Fin 3) : sepFreeSubsets {1} (resLen3 m j r) := by
  refine ⟨(S.1.filter fun x ↦ (x - 1) % 3 = r.1).image (fun x ↦ (x - 1) / 3 + 1),
    mem_sepFreeSubsets.mpr ⟨fun u hu ↦ ?_, ?_⟩⟩
  · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxS, hmod⟩
    rcases Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp S.2).1 hxS) with ⟨hx1, hxn⟩
    have hdiv : 3 * ((x - 1) / 3) + r.1 = x - 1 := by omega
    rw [Finset.mem_Icc]; refine ⟨by omega, ?_⟩
    dsimp only [resLen3]; split_ifs <;> omega
  · rw [isSepFree_iff_forall_lt]; intro u hu v hv huv hdiff
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxS, hmx⟩
    rcases Finset.mem_filter.mp hy with ⟨hyS, hmy⟩
    rcases Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp S.2).1 hxS) with ⟨hx1, _⟩
    rcases Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp S.2).1 hyS) with ⟨hy1, _⟩
    have h1 : (x - 1) / 3 + 1 < (y - 1) / 3 + 1 := huv
    have h2 : (y - 1) / 3 + 1 - ((x - 1) / 3 + 1) = 1 := Finset.mem_singleton.mp hdiff
    have hxy : x < y := by omega
    have hdiff3 : y - x = 3 := by omega
    exact isSepFree_iff_forall_lt.mp (mem_sepFreeSubsets.mp S.2).2 x hxS y hyS hxy
      (Finset.mem_singleton.mpr hdiff3)

private def reconRes3 (m j : ℕ)
    (f : ∀ r : Fin 3, sepFreeSubsets {1} (resLen3 m j r)) :
    sepFreeSubsets {3} (3 * m + j) := by
  refine ⟨Finset.univ.biUnion fun r : Fin 3 ↦ (f r).1.image (fun u ↦ 3 * (u - 1) + r.1 + 1),
    mem_sepFreeSubsets.mpr ⟨fun x hx ↦ ?_, ?_⟩⟩
  · rcases Finset.mem_biUnion.mp hx with ⟨r, -, hu⟩
    rcases Finset.mem_image.mp hu with ⟨u, huS, rfl⟩
    rcases Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp (f r).2).1 huS) with ⟨hu1, hul⟩
    have hr3 : r.1 < 3 := r.2
    dsimp only [resLen3] at hul
    rw [Finset.mem_Icc]; split_ifs at hul <;> omega
  · rw [isSepFree_iff_forall_lt]; intro x hx y hy hxy hdiff
    rcases Finset.mem_biUnion.mp hx with ⟨rx, -, hux⟩
    rcases Finset.mem_image.mp hux with ⟨ux, huxS, rfl⟩
    rcases Finset.mem_biUnion.mp hy with ⟨ry, -, huy⟩
    rcases Finset.mem_image.mp huy with ⟨uy, huyS, rfl⟩
    rcases Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp (f rx).2).1 huxS) with ⟨hux1, _⟩
    rcases Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp (f ry).2).1 huyS) with ⟨huy1, _⟩
    have hrx3 : rx.1 < 3 := rx.2
    have hry3 : ry.1 < 3 := ry.2
    have hdiff3 : (3 * (uy - 1) + ry.1 + 1) - (3 * (ux - 1) + rx.1 + 1) = 3 :=
      Finset.mem_singleton.mp hdiff
    have hlt : 3 * (ux - 1) + rx.1 + 1 < 3 * (uy - 1) + ry.1 + 1 := hxy
    have hreq : rx = ry := Fin.ext (by omega)
    subst hreq
    have hu_lt : ux < uy := by omega
    have hu_diff : uy - ux = 1 := by omega
    exact isSepFree_iff_forall_lt.mp (mem_sepFreeSubsets.mp (f rx).2).2 ux huxS uy huyS hu_lt
      (Finset.mem_singleton.mpr hu_diff)

private def sepFreeThreeEquivPi (m j : ℕ) (hj : j < 3) :
    sepFreeSubsets {3} (3 * m + j) ≃ ∀ r : Fin 3, sepFreeSubsets {1} (resLen3 m j r) where
  toFun := projRes3 m j hj
  invFun := reconRes3 m j
  left_inv S := by
    apply Subtype.ext; ext x
    simp only [reconRes3, projRes3, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨r, u, ⟨y, ⟨hyS, hmod⟩, huy⟩, hEq⟩ ↦ ?_, fun hxS ↦ ?_⟩
    · have hy1 := (Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp S.2).1 hyS)).1
      have hr3 : r.1 < 3 := r.2
      have : x = y := by omega
      exact this ▸ hyS
    · have hx1 := (Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp S.2).1 hxS)).1
      refine ⟨⟨(x - 1) % 3, Nat.mod_lt _ (by decide)⟩, (x - 1) / 3 + 1,
        ⟨x, ⟨hxS, rfl⟩, rfl⟩, by dsimp only; omega⟩
  right_inv f := by
    funext r; apply Subtype.ext; ext u
    simp only [projRes3, reconRes3, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    have hr3 : r.1 < 3 := r.2
    refine ⟨fun ⟨x, ⟨⟨r', v, hvS, hvx⟩, hmod⟩, hxu⟩ ↦ ?_, fun huS ↦ ?_⟩
    · have hv1 := (Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp (f r').2).1 hvS)).1
      have hr'3 : r'.1 < 3 := r'.2
      have hrr' : r' = r := Fin.ext (by omega)
      subst hrr'
      have huv : u = v := by omega
      exact huv ▸ hvS
    · have hu1 := (Finset.mem_Icc.mp ((mem_sepFreeSubsets.mp (f r).2).1 huS)).1
      exact ⟨3 * (u - 1) + r.1 + 1, ⟨⟨r, u, huS, rfl⟩, by omega⟩, by omega⟩

/-- Konvalina--Liu formula (`Comb_R1.tex:875-884`) for `Q = {3}`:
`S_{3m+j} = F_{m+2}^{3-j} F_{m+3}^j` for all `m : ℕ` and `j < 3`. -/
theorem example_three_konvalina_liu (m j : ℕ) (hj : j < 3) :
    sepFreeCount ({3} : Finset ℕ) (3 * m + j) =
      Nat.fib (m + 2) ^ (3 - j) * Nat.fib (m + 3) ^ j := by
  have hcast : ((3 * m + j : ℕ) : ℤ) = 3 * (m : ℤ) + j := by norm_cast
  rw [← hcast, sepFreeCount_ofNat]
  have hcard := Fintype.card_congr (sepFreeThreeEquivPi m j hj)
  simp only [Fintype.card_coe, Fintype.card_pi, card_sepFreeSubsets_singleton_one] at hcard
  rw [hcard, Fin.prod_univ_three]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp only [resLen3, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.not_lt_zero, ↓reduceIte,
      Nat.reduceSub, pow_zero, mul_one]
    ring
  · simp only [resLen3, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_one, ↓reduceIte,
      Nat.lt_irrefl, show ¬ (2 < 1) by decide, Nat.reduceSub, pow_one]
    ring
  · simp only [resLen3, Fin.val_zero, Fin.val_one, Fin.val_two, show (0 < 2) by decide,
      show (1 < 2) by decide, Nat.lt_irrefl, ↓reduceIte, Nat.reduceSub, pow_one]
    ring

end ExampleThree
end Papers.arxiv_2210_08167
