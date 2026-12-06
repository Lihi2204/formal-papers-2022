module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2202_12103.Defs
public import Papers.arxiv_2202_12103.MeetSemilattice
public import Papers.arxiv_2202_12103.PartitionLattice
public import Papers.arxiv_2202_12103.Product
public import Papers.arxiv_2202_12103.SubspaceLattice

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Papers.arxiv_2202_12103.ExamplesBasic
import Papers.arxiv_2202_12103.MainTheorem
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Partition.Finpartition

/-!
# Non-Uniqueness of Upho Lattice Extensions and Whitney Matrix Inversion on Uniform Posets

This module formalizes the remaining mathematical remarks in Sam Hopkins, *A note on Möbius
functions of upho posets* (`arXiv:2202.12103`), isolated inside
`namespace Papers.arxiv_2202_12103` and proved under standard Lean axioms:

- **Non-uniqueness of upho lattice extensions**: constructs the inclusion-ordered poset
  `BoundedMaxSubsetPoset n` of finite subsets `A ⊆ {1, 2, ...}` satisfying `max(A) < #A + n`,
  establishes its computable lattice structure, `ℕ`-grading by cardinality, finite-type property,
  and upper homogeneity (`IsUpho`), proves that both `Fin n → ℕ` and `BoundedMaxSubsetPoset n`
  have atom-join subposet order-isomorphic to the rank-`n` Boolean lattice `Finset (Fin n)` (hence
  share the same characteristic and rank generating functions), and proves that
  `BoundedMaxSubsetPoset n` is not order-isomorphic to `Fin n → ℕ` whenever `2 ≤ n` (while being
  order-isomorphic for `n = 0` and `n = 1`).
- **Uniform finite graded posets and Whitney matrix inversion**: defines uniform finite graded
  posets (`IsUniformGradedPoset`) and principal-filter families (`IsUniformFilterFamily`), proves
  their equivalence, defines the first- and second-kind Whitney numbers (`whitneyFirst`,
  `whitneySecond`) and lower-triangular Whitney matrices (`whitneyFirstMatrix`,
  `whitneySecondMatrix`), proves Dowling's inverse theorem (`whitneyFirstMatrix *
  whitneySecondMatrix = 1` and `whitneySecondMatrix * whitneyFirstMatrix = 1`), establishes
  uniformity of the rank-`n` Boolean lattice `Finset (Fin n)`, the finite-field subspace lattice
  `Submodule (ZMod p) (Fin n → ZMod p)`, and the set partition lattice `Finpartition univ` on
  `Fin (n + 1)`, and deduces that the matrices of signed first-kind and second-kind Stirling
  numbers (`stirlingFirstMatrix`, `stirlingSecondMatrix`) are mutual inverses.

## Main declarations

- `Papers.arxiv_2202_12103.IsBoundedMaxSubset`,
  `Papers.arxiv_2202_12103.BoundedMaxSubsetPoset`,
  `Papers.arxiv_2202_12103.instLatticeBoundedMaxSubsetPoset`,
  `Papers.arxiv_2202_12103.instGradeMinOrderBoundedMaxSubsetPoset`,
  `Papers.arxiv_2202_12103.instIsFiniteTypeGradedBoundedMaxSubsetPoset`,
  `Papers.arxiv_2202_12103.instIsUphoBoundedMaxSubsetPoset`.
- `Papers.arxiv_2202_12103.atomJoinSubposetBoundedMaxOrderIso`,
  `Papers.arxiv_2202_12103.boundedMaxSubsetPosetZeroOrderIso`,
  `Papers.arxiv_2202_12103.boundedMaxSubsetPosetOneOrderIso`,
  `Papers.arxiv_2202_12103.not_nonempty_orderIso_boundedMaxSubsetPoset_grid`,
  `Papers.arxiv_2202_12103.exists_nonisomorphic_upho_lattices_same_atomJoinSubposet`.
- `Papers.arxiv_2202_12103.whitneyFirst`, `Papers.arxiv_2202_12103.whitneySecond`,
  `Papers.arxiv_2202_12103.whitneyFirstMatrix`, `Papers.arxiv_2202_12103.whitneySecondMatrix`,
  `Papers.arxiv_2202_12103.IsUniformFilterFamily`,
  `Papers.arxiv_2202_12103.IsUniformGradedPoset`,
  `Papers.arxiv_2202_12103.isUniformGradedPoset_iff_exists_filterFamily`,
  `Papers.arxiv_2202_12103.whitneyFirstMatrix_mul_whitneySecondMatrix`,
  `Papers.arxiv_2202_12103.whitneySecondMatrix_mul_whitneyFirstMatrix`.
- `Papers.arxiv_2202_12103.isUniformFilterFamily_booleanLattice`,
  `Papers.arxiv_2202_12103.isUniformGradedPoset_booleanLattice`,
  `Papers.arxiv_2202_12103.isUniformFilterFamily_submodule_zmod`,
  `Papers.arxiv_2202_12103.isUniformGradedPoset_submodule_zmod`,
  `Papers.arxiv_2202_12103.isUniformFilterFamily_finpartition`,
  `Papers.arxiv_2202_12103.isUniformGradedPoset_finpartition`,
  `Papers.arxiv_2202_12103.stirlingFirstMatrix`,
  `Papers.arxiv_2202_12103.stirlingSecondMatrix`,
  `Papers.arxiv_2202_12103.whitneyFirstMatrix_finpartition_eq_stirlingFirstMatrix`,
  `Papers.arxiv_2202_12103.whitneySecondMatrix_finpartition_eq_stirlingSecondMatrix`,
  `Papers.arxiv_2202_12103.stirlingFirstMatrix_mul_stirlingSecondMatrix`,
  `Papers.arxiv_2202_12103.stirlingSecondMatrix_mul_stirlingFirstMatrix`.

## Source correspondence

- `upho_moebius.tex`:
  - Remark 3 (, ll. 136–138): `IsBoundedMaxSubset`,
    `BoundedMaxSubsetPoset`, `instLatticeBoundedMaxSubsetPoset`,
    `instGradeMinOrderBoundedMaxSubsetPoset`, `instIsUphoBoundedMaxSubsetPoset`,
    `atomJoinSubposetBoundedMaxOrderIso`,
    `not_nonempty_orderIso_boundedMaxSubsetPoset_grid`,
    `exists_nonisomorphic_upho_lattices_same_atomJoinSubposet`.
  - Remark 5 (ll. 148–150): `IsUniformFilterFamily`, `IsUniformGradedPoset`,
    `whitneyFirstMatrix`, `whitneySecondMatrix`,
    `whitneyFirstMatrix_mul_whitneySecondMatrix`,
    `whitneySecondMatrix_mul_whitneyFirstMatrix`,
    `isUniformGradedPoset_booleanLattice`, `isUniformGradedPoset_submodule_zmod`,
    `isUniformGradedPoset_finpartition`, `stirlingFirstMatrix`, `stirlingSecondMatrix`,
    `stirlingFirstMatrix_mul_stirlingSecondMatrix`,
    `stirlingSecondMatrix_mul_stirlingFirstMatrix`.

## Formalization Notes

None.
-/

public section

open Finset PowerSeries

namespace Papers.arxiv_2202_12103

/-! ### 1. Bounded-maximum finite subsets of positive integers -/

section BoundedMaxSubsetPoset

/-- Predicate characterizing finite subsets `A ⊆ {1, 2, ...}` satisfying `max(A) < #A + n`
(with `∅` included). -/
def IsBoundedMaxSubset (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ x ∈ A, 1 ≤ x) ∧ ∀ x ∈ A, x < #A + n

theorem isBoundedMaxSubset_def (n : ℕ) (A : Finset ℕ) :
    IsBoundedMaxSubset n A = ((∀ x ∈ A, 1 ≤ x) ∧ ∀ x ∈ A, x < #A + n) := by rfl

@[simp, grind =]
theorem isBoundedMaxSubset_iff {n : ℕ} {A : Finset ℕ} :
    IsBoundedMaxSubset n A ↔ (∀ x ∈ A, 1 ≤ x) ∧ ∀ x ∈ A, x < #A + n := by rfl

/-- Equivalence of `IsBoundedMaxSubset n A` with `Finset.max' A hA < #A + n` on nonempty sets. -/
theorem isBoundedMaxSubset_iff_max' {n : ℕ} {A : Finset ℕ} :
    IsBoundedMaxSubset n A ↔
      (∀ x ∈ A, 1 ≤ x) ∧ ∀ hA : A.Nonempty, A.max' hA < #A + n := by
  rw [isBoundedMaxSubset_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h hA ↦ h _ (A.max'_mem hA), fun h x hx ↦ (A.le_max' x hx).trans_lt (h ⟨x, hx⟩)⟩

/-- For `1 ≤ n`, `IsBoundedMaxSubset n A` is equivalent to `A.sup id < #A + n` on subsets of
`{1, 2, ...}` (with `(∅ : Finset ℕ).sup id = 0`). -/
theorem isBoundedMaxSubset_iff_sup {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} :
    IsBoundedMaxSubset n A ↔ (∀ x ∈ A, 1 ≤ x) ∧ A.sup id < #A + n := by
  rw [isBoundedMaxSubset_iff]
  have hpos : (⊥ : ℕ) < #A + n := by rw [Nat.bot_eq_zero]; omega
  exact and_congr_right fun _ ↦ (Finset.sup_lt_iff hpos).symm

/-- Decidability of the predicate `IsBoundedMaxSubset n`. -/
instance instDecidablePredIsBoundedMaxSubset (n : ℕ) :
    DecidablePred (IsBoundedMaxSubset n) := fun A ↦
  decidable_of_iff ((∀ x ∈ A, 1 ≤ x) ∧ ∀ x ∈ A, x < #A + n) isBoundedMaxSubset_iff.symm

/-- The empty set satisfies `IsBoundedMaxSubset n`. -/
theorem isBoundedMaxSubset_empty (n : ℕ) : IsBoundedMaxSubset n ∅ := by
  simp [isBoundedMaxSubset_iff]

/-- Closure of `IsBoundedMaxSubset n` under binary union of finite subsets. -/
theorem IsBoundedMaxSubset.union {n : ℕ} {A B : Finset ℕ}
    (hA : IsBoundedMaxSubset n A) (hB : IsBoundedMaxSubset n B) :
    IsBoundedMaxSubset n (A ∪ B) := by
  rw [isBoundedMaxSubset_iff] at hA hB ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (Finset.mem_union.mp hx).elim (hA.1 x) (hB.1 x)
  · rcases Finset.mem_union.mp hx with hxA | hxB
    · exact (hA.2 x hxA).trans_le
        (Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) n)
    · exact (hB.2 x hxB).trans_le
        (Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_right) n)

/-- Closure of `IsBoundedMaxSubset n` under finite unions `S.sup id`. -/
theorem IsBoundedMaxSubset.sup_id {n : ℕ} {S : Finset (Finset ℕ)}
    (hS : ∀ E ∈ S, IsBoundedMaxSubset n E) : IsBoundedMaxSubset n (S.sup id) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons E T _ ih =>
    rw [Finset.sup_cons]
    exact (hS E (Finset.mem_cons_self E T)).union
      (ih fun F hF ↦ hS F (Finset.mem_cons_of_mem hF))

/-- Inclusion-ordered poset of finite subsets `A ⊆ {1, 2, ...}` satisfying `max(A) < #A + n`. -/
@[ext]
structure BoundedMaxSubsetPoset (n : ℕ) where
  /-- Underlying finite subset of positive integers. -/
  elems : Finset ℕ
  /-- Proof that `elems ⊆ {1, 2, ...}` and every element is `< #elems + n`. -/
  isBoundedMax : IsBoundedMaxSubset n elems

/-- Decidable equality on `BoundedMaxSubsetPoset n`. -/
instance instDecidableEqBoundedMaxSubsetPoset (n : ℕ) :
    DecidableEq (BoundedMaxSubsetPoset n) := fun A B ↦
  decidable_of_iff (A.elems = B.elems) BoundedMaxSubsetPoset.ext_iff.symm

/-- Computable `Lattice` structure on `BoundedMaxSubsetPoset n`, ordered by inclusion, with join
given by set union and meet given by the union of all `BoundedMaxSubsetPoset n` subsets contained
in `A.elems ∩ B.elems`. -/
instance instLatticeBoundedMaxSubsetPoset (n : ℕ) :
    Lattice (BoundedMaxSubsetPoset n) where
  le A B := A.elems ⊆ B.elems
  lt A B := A.elems ⊂ B.elems
  le_refl A := Finset.Subset.refl A.elems
  le_trans _ _ _ := Finset.Subset.trans
  lt_iff_le_not_ge A B := lt_iff_le_not_ge (a := A.elems) (b := B.elems)
  le_antisymm _ _ h₁ h₂ := BoundedMaxSubsetPoset.ext (Finset.Subset.antisymm h₁ h₂)
  sup A B := ⟨A.elems ∪ B.elems, A.isBoundedMax.union B.isBoundedMax⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset
  inf A B :=
    ⟨((A.elems ∩ B.elems).powerset.filter (IsBoundedMaxSubset n)).sup id,
      IsBoundedMaxSubset.sup_id fun _ hE ↦ (Finset.mem_filter.mp hE).2⟩
  inf_le_left _ _ := Finset.sup_le fun _ hE ↦
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1).trans Finset.inter_subset_left
  inf_le_right _ _ := Finset.sup_le fun _ hE ↦
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1).trans Finset.inter_subset_right
  le_inf C _ _ hCA hCB := Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_inter hCA hCB), C.isBoundedMax⟩)

@[simp, grind =]
theorem boundedMaxSubsetPoset_le_iff {n : ℕ} {A B : BoundedMaxSubsetPoset n} :
    A ≤ B ↔ A.elems ⊆ B.elems := by rfl

@[simp, grind =]
theorem boundedMaxSubsetPoset_lt_iff {n : ℕ} {A B : BoundedMaxSubsetPoset n} :
    A < B ↔ A.elems ⊂ B.elems := by rfl

@[simp, grind =]
theorem elems_sup_boundedMaxSubsetPoset {n : ℕ} (A B : BoundedMaxSubsetPoset n) :
    (A ⊔ B).elems = A.elems ∪ B.elems := by rfl

/-- Decidable inclusion order on `BoundedMaxSubsetPoset n`. -/
instance instDecidableLEBoundedMaxSubsetPoset (n : ℕ) :
    DecidableLE (BoundedMaxSubsetPoset n) := fun A B ↦
  inferInstanceAs (Decidable (A.elems ⊆ B.elems))

/-- Minimum element `⊥ = ∅` on `BoundedMaxSubsetPoset n`. -/
instance instOrderBotBoundedMaxSubsetPoset (n : ℕ) :
    OrderBot (BoundedMaxSubsetPoset n) where
  bot := ⟨∅, isBoundedMaxSubset_empty n⟩
  bot_le A := Finset.empty_subset A.elems

@[simp, grind =]
theorem elems_bot_boundedMaxSubsetPoset (n : ℕ) :
    (⊥ : BoundedMaxSubsetPoset n).elems = ∅ := by rfl

/-- Cardinality `GradeMinOrder ℕ` grading on `BoundedMaxSubsetPoset n`. -/
instance instGradeMinOrderBoundedMaxSubsetPoset (n : ℕ) :
    GradeMinOrder ℕ (BoundedMaxSubsetPoset n) where
  grade A := #A.elems
  grade_strictMono _ _ h := Finset.card_lt_card h
  covBy_grade A B h := by
    change #A.elems ⋖ #B.elems
    rw [Nat.covBy_iff_add_one_eq]
    have hlt_s : A.elems ⊂ B.elems := h.lt
    have hlt : #A.elems < #B.elems := Finset.card_lt_card hlt_s
    by_contra hne
    let D : Finset ℕ := B.elems \ A.elems
    have hDcard : #D = #B.elems - #A.elems := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hlt_s.subset]
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := D.min' hDne
    have hmD : m ∈ D := D.min'_mem hDne
    have hmB : m ∈ B.elems := (Finset.mem_sdiff.mp hmD).1
    have hmA : m ∉ A.elems := (Finset.mem_sdiff.mp hmD).2
    have hDerase_sub : D.erase m ⊆ Finset.Ioc m (#B.elems + n - 1) := fun z hz ↦ by
      obtain ⟨hzm, hzD⟩ := Finset.mem_erase.mp hz
      have hmz : m < z := lt_of_le_of_ne (D.min'_le z hzD) hzm.symm
      have hzb : z < #B.elems + n := B.isBoundedMax.2 z (Finset.mem_sdiff.mp hzD).1
      exact Finset.mem_Ioc.mpr ⟨hmz, by omega⟩
    have hDerase_card : #(D.erase m) ≤ (#B.elems + n - 1) - m := by
      simpa [Nat.card_Ioc] using Finset.card_le_card hDerase_sub
    have hDerase_eq : #(D.erase m) = #D - 1 := Finset.card_erase_of_mem hmD
    have hm_lt_B : m < #B.elems + n := B.isBoundedMax.2 m hmB
    have hm_bound : m < (#A.elems + 1) + n := by omega
    let C : BoundedMaxSubsetPoset n := ⟨insert m A.elems, by
      rw [isBoundedMaxSubset_iff, Finset.card_insert_of_notMem hmA]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · exact (Finset.mem_insert.mp hx).elim (fun hEq ↦ hEq ▸ B.isBoundedMax.1 m hmB)
          (A.isBoundedMax.1 x)
      · rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact hm_bound
        · have hxlt := A.isBoundedMax.2 x hxA; omega⟩
    have hAC : A < C := by
      rw [boundedMaxSubsetPoset_lt_iff, Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.subset_insert m A.elems,
        fun hEq ↦ hmA (hEq ▸ Finset.mem_insert_self m A.elems)⟩
    have hCB : C < B := by
      rw [boundedMaxSubsetPoset_lt_iff, Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset hmB hlt_s.subset, fun hEq ↦ ?_⟩
      have hcards := congrArg Finset.card hEq
      rw [Finset.card_insert_of_notMem hmA] at hcards; omega
    exact h.2 hAC hCB
  isMin_grade A hA := by
    change IsMin #A.elems
    rw [hA.eq_bot, elems_bot_boundedMaxSubsetPoset, Finset.card_empty]
    exact isMin_bot

@[simp, grind =]
theorem grade_boundedMaxSubsetPoset {n : ℕ} (A : BoundedMaxSubsetPoset n) :
    grade ℕ A = #A.elems := by rfl

/-- Every rank level of `BoundedMaxSubsetPoset n` is finite. -/
instance instIsFiniteTypeGradedBoundedMaxSubsetPoset (n : ℕ) :
    IsFiniteTypeGraded (BoundedMaxSubsetPoset n) := by
  refine ⟨fun k ↦ Set.Finite.of_finite_image
    ((Finset.range (k + n)).powerset.finite_toSet.subset ?_)
    fun _ _ _ _ hEq ↦ BoundedMaxSubsetPoset.ext hEq⟩
  rintro _ ⟨A, hA, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  have hk : #A.elems = k := mem_rankLevel.mp hA
  simpa [hk] using A.isBoundedMax.2 x hx

/-- Scoped `LocallyFiniteOrder` instance on `BoundedMaxSubsetPoset n`. -/
noncomputable scoped instance instLocallyFiniteOrderBoundedMaxSubsetPoset (n : ℕ) :
    LocallyFiniteOrder (BoundedMaxSubsetPoset n) :=
  locallyFiniteOrderOfFiniteTypeGraded

/-! ### 2. Upper homogeneity of `BoundedMaxSubsetPoset n` -/

private theorem card_sdiff_Ico_elems {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n) :
    #(Finset.Ico 1 (#A.elems + n) \ A.elems) = n - 1 := by
  have hsub : A.elems ⊆ Finset.Ico 1 (#A.elems + n) := fun x hx ↦
    Finset.mem_Ico.mpr ⟨A.isBoundedMax.1 x hx, A.isBoundedMax.2 x hx⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Ico]; omega

private def boundedMaxShift {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n) (j : ℕ) : ℕ :=
  if hj : j - 1 < n - 1 then
    (((Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin
      (card_sdiff_Ico_elems hn A)) ⟨j - 1, hj⟩).1
  else #A.elems + j

private lemma boundedMaxShift_pos {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {j : ℕ} (hjn : j - 1 < n - 1) :
    boundedMaxShift hn A j =
      (((Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin
        (card_sdiff_Ico_elems hn A)) ⟨j - 1, hjn⟩).1 := by
  unfold boundedMaxShift
  exact dite_eq_left_of_eq_true (eq_true hjn)

private lemma boundedMaxShift_neg {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {j : ℕ} (hjn : ¬ (j - 1 < n - 1)) :
    boundedMaxShift hn A j = #A.elems + j := by
  unfold boundedMaxShift
  exact dite_eq_right_of_eq_false (eq_false hjn)

private lemma boundedMaxShift_mem_sdiff {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {j : ℕ} (hjn : j - 1 < n - 1) :
    boundedMaxShift hn A j ∈ Finset.Ico 1 (#A.elems + n) \ A.elems := by
  rw [boundedMaxShift_pos hn A hjn]
  exact (((Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin
    (card_sdiff_Ico_elems hn A)) ⟨j - 1, hjn⟩).2

private lemma boundedMaxShift_one_le {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {j : ℕ} (hj1 : 1 ≤ j) : 1 ≤ boundedMaxShift hn A j := by
  by_cases hjn : j - 1 < n - 1
  · exact (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (boundedMaxShift_mem_sdiff hn A hjn)).1).1
  · rw [boundedMaxShift_neg hn A hjn]; omega

private lemma boundedMaxShift_notMem {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {j : ℕ} (_ : 1 ≤ j) : boundedMaxShift hn A j ∉ A.elems := by
  by_cases hjn : j - 1 < n - 1
  · exact (Finset.mem_sdiff.mp (boundedMaxShift_mem_sdiff hn A hjn)).2
  · rw [boundedMaxShift_neg hn A hjn]
    intro hmem; have := A.isBoundedMax.2 _ hmem; omega

private lemma boundedMaxShift_strictMonoOn {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n) :
    StrictMonoOn (boundedMaxShift hn A) {j : ℕ | 1 ≤ j} := by
  intro i hi j hj hij
  change 1 ≤ i at hi; change 1 ≤ j at hj
  by_cases hjn : j - 1 < n - 1
  · have hin : i - 1 < n - 1 := by omega
    rw [boundedMaxShift_pos hn A hin, boundedMaxShift_pos hn A hjn]
    let e := (Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin (card_sdiff_Ico_elems hn A)
    exact Subtype.coe_lt_coe.mpr (e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  · by_cases hin : i - 1 < n - 1
    · have hlt := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (boundedMaxShift_mem_sdiff hn A hin)).1).2
      rw [boundedMaxShift_neg hn A hjn]; omega
    · rw [boundedMaxShift_neg hn A hin, boundedMaxShift_neg hn A hjn]; omega

private def boundedMaxUnshift {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n) (y : ℕ) : ℕ :=
  if hy : y ∈ Finset.Ico 1 (#A.elems + n) \ A.elems then
    (((Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin
      (card_sdiff_Ico_elems hn A)).symm ⟨y, hy⟩).1 + 1
  else y - #A.elems

private lemma boundedMaxUnshift_pos {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {y : ℕ} (hy : y ∈ Finset.Ico 1 (#A.elems + n) \ A.elems) :
    boundedMaxUnshift hn A y =
      (((Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin
        (card_sdiff_Ico_elems hn A)).symm ⟨y, hy⟩).1 + 1 := by
  unfold boundedMaxUnshift
  exact dite_eq_left_of_eq_true (eq_true hy)

private lemma boundedMaxUnshift_neg {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {y : ℕ} (hy : y ∉ Finset.Ico 1 (#A.elems + n) \ A.elems) :
    boundedMaxUnshift hn A y = y - #A.elems := by
  unfold boundedMaxUnshift
  exact dite_eq_right_of_eq_false (eq_false hy)

private lemma boundedMaxUnshift_shift {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {j : ℕ} (hj1 : 1 ≤ j) :
    boundedMaxUnshift hn A (boundedMaxShift hn A j) = j := by
  by_cases hjn : j - 1 < n - 1
  · have hmem := boundedMaxShift_mem_sdiff hn A hjn
    let e := (Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin (card_sdiff_Ico_elems hn A)
    have hval : (⟨boundedMaxShift hn A j, hmem⟩ : ↥(Finset.Ico 1 (#A.elems + n) \ A.elems)) =
        e ⟨j - 1, hjn⟩ := Subtype.ext (boundedMaxShift_pos hn A hjn)
    rw [boundedMaxUnshift_pos hn A hmem]
    change (e.symm ⟨boundedMaxShift hn A j, hmem⟩).1 + 1 = j
    rw [hval, e.symm_apply_apply]; dsimp only; omega
  · have hsh := boundedMaxShift_neg hn A hjn
    have hnot : #A.elems + j ∉ Finset.Ico 1 (#A.elems + n) \ A.elems := fun hmem ↦ by
      have := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hmem).1).2; omega
    rw [hsh, boundedMaxUnshift_neg hn A hnot]; omega

private lemma boundedMaxShift_unshift {n : ℕ} (hn : 1 ≤ n) (A : BoundedMaxSubsetPoset n)
    {y : ℕ} (hy1 : 1 ≤ y) (hyA : y ∉ A.elems) :
    1 ≤ boundedMaxUnshift hn A y ∧
      boundedMaxShift hn A (boundedMaxUnshift hn A y) = y := by
  by_cases hylt : y < #A.elems + n
  · have hmem : y ∈ Finset.Ico 1 (#A.elems + n) \ A.elems :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hy1, hylt⟩, hyA⟩
    let e := (Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin (card_sdiff_Ico_elems hn A)
    have hun := boundedMaxUnshift_pos hn A hmem
    have hidx : (e.symm ⟨y, hmem⟩).1 < n - 1 := (e.symm ⟨y, hmem⟩).2
    have hlt : (e.symm ⟨y, hmem⟩).1 + 1 - 1 < n - 1 := by omega
    rw [hun]
    refine ⟨by omega, ?_⟩
    rw [boundedMaxShift_pos hn A hlt]
    have hfin : (⟨(e.symm ⟨y, hmem⟩).1 + 1 - 1, hlt⟩ : Fin (n - 1)) = e.symm ⟨y, hmem⟩ :=
      Fin.ext (Nat.add_sub_cancel _ 1)
    change (e ⟨(e.symm ⟨y, hmem⟩).1 + 1 - 1, hlt⟩).1 = y
    rw [hfin, e.apply_symm_apply]
  · have hnot : y ∉ Finset.Ico 1 (#A.elems + n) \ A.elems := fun hmem ↦
      hylt (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hmem).1).2
    have hun := boundedMaxUnshift_neg hn A hnot
    have hge : ¬ (y - #A.elems - 1 < n - 1) := by omega
    rw [hun]
    refine ⟨by omega, ?_⟩
    rw [boundedMaxShift_neg hn A hge]; omega

private lemma subsingleton_boundedMaxSubsetPoset_zero :
    Subsingleton (BoundedMaxSubsetPoset 0) := by
  refine ⟨fun A B ↦ ?_⟩
  have hempty : ∀ C : BoundedMaxSubsetPoset 0, C.elems = ∅ := fun C ↦ by
    refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hsub : C.elems ⊆ Finset.Ico 1 #C.elems := fun z hz ↦
      Finset.mem_Ico.mpr ⟨C.isBoundedMax.1 z hz, by simpa using C.isBoundedMax.2 z hz⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hle
    have := C.isBoundedMax.1 x hx; have := C.isBoundedMax.2 x hx; omega
  exact BoundedMaxSubsetPoset.ext ((hempty A).trans (hempty B).symm)

/-- `BoundedMaxSubsetPoset n` is upper homogeneous (`IsUpho`) for every `n : ℕ`. -/
instance instIsUphoBoundedMaxSubsetPoset (n : ℕ) :
    IsUpho (BoundedMaxSubsetPoset n) where
  nonempty_orderIso_Ici A := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have : Subsingleton (BoundedMaxSubsetPoset 0) := subsingleton_boundedMaxSubsetPoset_zero
      exact ⟨{
        toFun := fun _ ↦ ⊥
        invFun := fun _ ↦ ⟨A, Set.mem_Ici.mpr le_rfl⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_rel_iff' := fun {q₁ q₂} ↦ by rw [Subsingleton.elim q₁ q₂]; simp }⟩
    · let u := boundedMaxShift hn1 A
      let v := boundedMaxUnshift hn1 A
      have hinj_on : ∀ C : BoundedMaxSubsetPoset n, Set.InjOn u C.elems := fun C x hx y hy ↦
        (boundedMaxShift_strictMonoOn hn1 A).injOn (C.isBoundedMax.1 x hx) (C.isBoundedMax.1 y hy)
      have hcard_union : ∀ C : BoundedMaxSubsetPoset n,
          #(A.elems ∪ C.elems.image u) = #A.elems + #C.elems := fun C ↦ by
        have hdisj : Disjoint A.elems (C.elems.image u) :=
          Finset.disjoint_right.mpr fun z hz hzA ↦ by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
            exact boundedMaxShift_notMem hn1 A (C.isBoundedMax.1 j hj) hzA
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn (hinj_on C)]
      have hto_valid : ∀ C : BoundedMaxSubsetPoset n,
          IsBoundedMaxSubset n (A.elems ∪ C.elems.image u) := fun C ↦ by
        rw [isBoundedMaxSubset_iff, hcard_union C]
        refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · rcases Finset.mem_union.mp hx with hxA | hxu
          · exact A.isBoundedMax.1 x hxA
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxu
            exact boundedMaxShift_one_le hn1 A (C.isBoundedMax.1 j hj)
        · rcases Finset.mem_union.mp hx with hxA | hxu
          · have := A.isBoundedMax.2 x hxA; omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxu
            have hj1 := C.isBoundedMax.1 j hj; have hjlt := C.isBoundedMax.2 j hj
            dsimp only [u]
            by_cases hjn : j - 1 < n - 1
            · have := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp
                (boundedMaxShift_mem_sdiff hn1 A hjn)).1).2; omega
            · rw [boundedMaxShift_neg hn1 A hjn]; omega
      have hinv_valid : ∀ B : Set.Ici A,
          IsBoundedMaxSubset n ((B.1.elems \ A.elems).image v) := fun B ↦ by
        have hinj_v : Set.InjOn v ((B.1.elems \ A.elems : Finset ℕ) : Set ℕ) := by
          intro y₁ hy₁ y₂ hy₂ hEq
          obtain ⟨hy₁B, hy₁A⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hy₁)
          obtain ⟨hy₂B, hy₂A⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hy₂)
          have h1 := (boundedMaxShift_unshift hn1 A (B.1.isBoundedMax.1 y₁ hy₁B) hy₁A).2
          have h2 := (boundedMaxShift_unshift hn1 A (B.1.isBoundedMax.1 y₂ hy₂B) hy₂A).2
          exact h1.symm.trans ((congrArg u hEq).trans h2)
        have hcard_img : #((B.1.elems \ A.elems).image v) = #B.1.elems - #A.elems := by
          rw [Finset.card_image_of_injOn hinj_v, Finset.card_sdiff, Finset.inter_eq_left.mpr B.2]
        have hle_card : #A.elems ≤ #B.1.elems := Finset.card_le_card B.2
        rw [isBoundedMaxSubset_iff, hcard_img]
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
          exact (boundedMaxShift_unshift hn1 A (B.1.isBoundedMax.1 y hyB) hyA).1
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hyB, _⟩ := Finset.mem_sdiff.mp hy
          have hylt := B.1.isBoundedMax.2 y hyB
          dsimp only [v]
          by_cases hy_mem : y ∈ Finset.Ico 1 (#A.elems + n) \ A.elems
          · rw [boundedMaxUnshift_pos hn1 A hy_mem]
            let e := (Finset.Ico 1 (#A.elems + n) \ A.elems).orderIsoOfFin
              (card_sdiff_Ico_elems hn1 A)
            have hidx : (e.symm ⟨y, hy_mem⟩).1 < n - 1 := (e.symm ⟨y, hy_mem⟩).2
            change (e.symm ⟨y, hy_mem⟩).1 + 1 < #B.1.elems - #A.elems + n; omega
          · rw [boundedMaxUnshift_neg hn1 A hy_mem]; omega
      refine ⟨OrderIso.symm {
        toFun := fun C ↦ ⟨⟨A.elems ∪ C.elems.image u, hto_valid C⟩, Finset.subset_union_left⟩
        invFun := fun B ↦ ⟨(B.1.elems \ A.elems).image v, hinv_valid B⟩
        left_inv := fun C ↦ by
          ext j; simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨hy_un, hyA⟩ := Finset.mem_sdiff.mp hy
            rcases Finset.mem_union.mp hy_un with hyA' | hyu
            · exact (hyA hyA').elim
            · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hyu
              dsimp only [u, v]
              rw [boundedMaxUnshift_shift hn1 A (C.isBoundedMax.1 j' hj')]; exact hj'
          · intro hj
            exact ⟨u j, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (Finset.mem_image_of_mem u hj),
              boundedMaxShift_notMem hn1 A (C.isBoundedMax.1 j hj)⟩,
              boundedMaxUnshift_shift hn1 A (C.isBoundedMax.1 j hj)⟩
        right_inv := fun B ↦ by
          apply Subtype.ext; apply BoundedMaxSubsetPoset.ext; ext y
          simp only [Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (hyA | ⟨j, ⟨z, hz, rfl⟩, rfl⟩)
            · exact B.2 hyA
            · obtain ⟨hzB, hzA⟩ := Finset.mem_sdiff.mp hz
              dsimp only [u, v]
              rw [(boundedMaxShift_unshift hn1 A (B.1.isBoundedMax.1 z hzB) hzA).2]; exact hzB
          · intro hyB
            by_cases hyA : y ∈ A.elems
            · exact Or.inl hyA
            · exact Or.inr ⟨v y, ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩, rfl⟩,
                (boundedMaxShift_unshift hn1 A (B.1.isBoundedMax.1 y hyB) hyA).2⟩
        map_rel_iff' := fun {C₁ C₂} ↦ by
          change A.elems ∪ C₁.elems.image u ⊆ A.elems ∪ C₂.elems.image u ↔ C₁.elems ⊆ C₂.elems
          refine ⟨fun hsub j hj ↦ ?_, fun hsub ↦
            Finset.union_subset_union_right (Finset.image_subset_image hsub)⟩
          rcases Finset.mem_union.mp
              (hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem u hj))) with huA | huC₂
          · exact (boundedMaxShift_notMem hn1 A (C₁.isBoundedMax.1 j hj) huA).elim
          · obtain ⟨j', hj', hEq⟩ := Finset.mem_image.mp huC₂
            have hjEq : j = j' := (boundedMaxShift_strictMonoOn hn1 A).injOn
              (C₁.isBoundedMax.1 j hj) (C₂.isBoundedMax.1 j' hj') hEq.symm
            exact hjEq ▸ hj' }⟩

end BoundedMaxSubsetPoset

/-! ### 3. Atom-join subposets and non-isomorphism with `Fin n → ℕ` -/

section NonUniqueness

private lemma isAtom_boundedMaxSubsetPoset_iff {n : ℕ} {A : BoundedMaxSubsetPoset n} :
    IsAtom A ↔ ∃ x ∈ Finset.Icc 1 n, A.elems = {x} := by
  constructor
  · intro hA
    have hcov : grade ℕ (⊥ : BoundedMaxSubsetPoset n) ⋖ grade ℕ A := hA.bot_covBy.grade ℕ
    rw [grade_bot, Nat.bot_eq_zero, Nat.covBy_iff_add_one_eq, zero_add,
      grade_boundedMaxSubsetPoset] at hcov
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcov.symm
    have hmem : x ∈ A.elems := hx ▸ Finset.mem_singleton_self x
    have h1 := A.isBoundedMax.1 x hmem
    have h2 : x < 1 + n := by simpa [hx] using A.isBoundedMax.2 x hmem
    exact ⟨x, Finset.mem_Icc.mpr ⟨h1, by omega⟩, hx⟩
  · rintro ⟨x, _, hEq⟩
    refine ⟨fun hbot ↦ Finset.singleton_ne_empty x
      (hEq.symm.trans (congrArg BoundedMaxSubsetPoset.elems hbot)), fun B hBA ↦ ?_⟩
    apply BoundedMaxSubsetPoset.ext
    have hlt : #B.elems < #A.elems := Finset.card_lt_card hBA
    rw [hEq, Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at hlt; exact hlt

private lemma isBoundedMaxSubset_of_subset_Icc {n : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 n) : IsBoundedMaxSubset n E := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact isBoundedMaxSubset_empty n
  · rw [isBoundedMaxSubset_iff]
    have hpos : 1 ≤ #E := hne.card_pos
    refine ⟨fun x hx ↦ (Finset.mem_Icc.mp (hE hx)).1, fun x hx ↦ ?_⟩
    have := (Finset.mem_Icc.mp (hE hx)).2; omega

private lemma mem_atomJoinSubposet_boundedMaxSubsetPoset_iff {n : ℕ}
    {A : BoundedMaxSubsetPoset n} :
    A ∈ atomJoinSubposet (BoundedMaxSubsetPoset n) ↔ A.elems ⊆ Finset.Icc 1 n := by
  rw [mem_atomJoinSubposet]
  constructor
  · rintro ⟨S, hS, u, hu, hAu⟩
    let topB : BoundedMaxSubsetPoset n :=
      ⟨Finset.Icc 1 n, isBoundedMaxSubset_of_subset_Icc Finset.Subset.rfl⟩
    have hub : topB ∈ upperBounds (S : Set (BoundedMaxSubsetPoset n)) := fun a ha ↦ by
      obtain ⟨x, hx, hEq⟩ := isAtom_boundedMaxSubsetPoset_iff.mp (hS a ha)
      change a.elems ⊆ Finset.Icc 1 n; rw [hEq, Finset.singleton_subset_iff]; exact hx
    exact hAu.trans (hu.2 hub)
  · intro hsub
    let S : Finset (BoundedMaxSubsetPoset n) := A.elems.attach.image fun x ↦
      ⟨{x.1}, isBoundedMaxSubset_of_subset_Icc (Finset.singleton_subset_iff.mpr (hsub x.2))⟩
    refine ⟨S, fun a ha ↦ ?_, A, ⟨?_, fun q hq x hx ↦ ?_⟩, le_rfl⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact isAtom_boundedMaxSubsetPoset_iff.mpr ⟨x.1, hsub x.2, rfl⟩
    · intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.singleton_subset_iff.mpr x.2
    · let ax : BoundedMaxSubsetPoset n :=
        ⟨{x}, isBoundedMaxSubset_of_subset_Icc (Finset.singleton_subset_iff.mpr (hsub hx))⟩
      exact Finset.singleton_subset_iff.mp
        (hq (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)))

/-- Order isomorphism between `atomJoinSubposet (BoundedMaxSubsetPoset n)` and `Finset (Fin n)`. -/
def atomJoinSubposetBoundedMaxOrderIso (n : ℕ) :
    ↥(atomJoinSubposet (BoundedMaxSubsetPoset n)) ≃o Finset (Fin n) where
  toFun A := Finset.univ.filter fun i : Fin n ↦ i.1 + 1 ∈ A.1.elems
  invFun T :=
    have hsub : T.image (fun i : Fin n ↦ i.1 + 1) ⊆ Finset.Icc 1 n := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    ⟨⟨T.image fun i : Fin n ↦ i.1 + 1, isBoundedMaxSubset_of_subset_Icc hsub⟩,
      mem_atomJoinSubposet_boundedMaxSubsetPoset_iff.mpr hsub⟩
  left_inv A := by
    apply Subtype.ext; apply BoundedMaxSubsetPoset.ext
    have hsub := mem_atomJoinSubposet_boundedMaxSubsetPoset_iff.mp A.2
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hi, hEq⟩ ↦ hEq ▸ hi, fun hx ↦ ?_⟩
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hsub hx)
    exact ⟨⟨x - 1, by omega⟩, by simpa [Nat.sub_add_cancel hx1] using hx, Nat.sub_add_cancel hx1⟩
  right_inv T := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨j, hj, hEq⟩ ↦ Fin.ext (by omega : j.1 = i.1) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  map_rel_iff' := fun {A₁ A₂} ↦ by
    have hsub₁ := mem_atomJoinSubposet_boundedMaxSubsetPoset_iff.mp A₁.2
    change Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 ∈ A₁.1.elems) ⊆
        Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 ∈ A₂.1.elems) ↔ A₁.1.elems ⊆ A₂.1.elems
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h x hx ↦ ?_, fun h _ hi ↦ h hi⟩
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hsub₁ hx)
    let idx : Fin n := ⟨x - 1, by omega⟩
    have hidx : idx.1 + 1 = x := Nat.sub_add_cancel hx1
    exact hidx ▸ h (hidx.symm ▸ hx)

/-- At `n = 0`, `BoundedMaxSubsetPoset 0` is order-isomorphic to `Fin 0 → ℕ`. -/
def boundedMaxSubsetPosetZeroOrderIso :
    BoundedMaxSubsetPoset 0 ≃o (Fin 0 → ℕ) where
  toFun _ := Fin.elim0
  invFun _ := ⊥
  left_inv _ :=
    let _ : Subsingleton (BoundedMaxSubsetPoset 0) := subsingleton_boundedMaxSubsetPoset_zero
    Subsingleton.elim _ _
  right_inv f := funext fun i ↦ i.elim0
  map_rel_iff' := fun {A₁ A₂} ↦ by
    let _ : Subsingleton (BoundedMaxSubsetPoset 0) := subsingleton_boundedMaxSubsetPoset_zero
    rw [Subsingleton.elim A₁ A₂]; exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- At `n = 1`, `BoundedMaxSubsetPoset 1` consists of the initial intervals `{1, ..., k}` and is
order-isomorphic to `Fin 1 → ℕ`. -/
def boundedMaxSubsetPosetOneOrderIso :
    BoundedMaxSubsetPoset 1 ≃o (Fin 1 → ℕ) where
  toFun A := fun _ ↦ #A.elems
  invFun f := ⟨Finset.Icc 1 (f 0), by
    rw [isBoundedMaxSubset_iff, Nat.card_Icc]
    refine ⟨fun x hx ↦ (Finset.mem_Icc.mp hx).1, fun x hx ↦ ?_⟩
    have := (Finset.mem_Icc.mp hx).2; omega⟩
  left_inv A := BoundedMaxSubsetPoset.ext (by
    have hsub : A.elems ⊆ Finset.Icc 1 #A.elems := fun x hx ↦
      Finset.mem_Icc.mpr ⟨A.isBoundedMax.1 x hx, by have := A.isBoundedMax.2 x hx; omega⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [Nat.card_Icc])).symm)
  right_inv f := by ext i; fin_cases i; simp [Nat.card_Icc]
  map_rel_iff' := fun {A₁ A₂} ↦ by
    have hEq_Icc : ∀ B : BoundedMaxSubsetPoset 1, B.elems = Finset.Icc 1 #B.elems := fun B ↦
      Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_Icc.mpr
        ⟨B.isBoundedMax.1 x hx, by have := B.isBoundedMax.2 x hx; omega⟩) (by simp [Nat.card_Icc])
    simp only [Pi.le_def, Fin.forall_fin_one, boundedMaxSubsetPoset_le_iff]
    exact ⟨fun hle ↦ (hEq_Icc A₁) ▸ (hEq_Icc A₂) ▸ Finset.Icc_subset_Icc_right hle,
      Finset.card_le_card⟩

/-- For every `n ≥ 2`, `BoundedMaxSubsetPoset n` is not order-isomorphic to `Fin n → ℕ`. -/
theorem not_nonempty_orderIso_boundedMaxSubsetPoset_grid {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (BoundedMaxSubsetPoset n ≃o (Fin n → ℕ)) := by
  rintro ⟨e⟩
  have hcard3 : #({1, 2, n + 2} : Finset ℕ) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  let A₃ : BoundedMaxSubsetPoset n := ⟨{1, 2, n + 2}, by
    rw [isBoundedMaxSubset_iff, hcard3]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)⟩
  let Ssets : Finset (Finset ℕ) := ({1, 2, n + 2} : Finset ℕ).powerset.filter (IsBoundedMaxSubset n)
  let Bad : Finset (Finset ℕ) :=
    ({1, 2, n + 2} : Finset ℕ).powerset.filter (fun E ↦ ¬ IsBoundedMaxSubset n E)
  let P12 : Finset (Finset ℕ) := (({1, 2} : Finset ℕ).powerset).erase {1, 2}
  have hBad_img : Bad = P12.image (insert (n + 2)) := by
    ext E
    simp only [Bad, P12, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hsub, hnot⟩
      have hn2_mem : n + 2 ∈ E := by
        by_contra hn2
        refine hnot (isBoundedMaxSubset_of_subset_Icc fun x hx ↦ ?_)
        have hxA := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
        rcases hxA with rfl | rfl | rfl
        · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
        · exact (hn2 hx).elim
      have hF_sub : E.erase (n + 2) ⊆ {1, 2} := fun x hx ↦ by
        obtain ⟨hne, hxE⟩ := Finset.mem_erase.mp hx
        have hxA := hsub hxE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxA ⊢
        rcases hxA with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact (hne rfl).elim
      have hins : insert (n + 2) (E.erase (n + 2)) = E := Finset.insert_erase hn2_mem
      have hne12 : E.erase (n + 2) ≠ {1, 2} := fun hEq ↦ by
        have hE_eq : E = A₃.elems := by
          rw [← hins, hEq]; ext z; simp [A₃]; tauto
        exact hnot (hE_eq ▸ A₃.isBoundedMax)
      exact ⟨E.erase (n + 2), ⟨hne12, hF_sub⟩, hins⟩
    · rintro ⟨F, ⟨hne12, hFsub⟩, rfl⟩
      have hn2F : n + 2 ∉ F := fun hm ↦ by
        have := hFsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      have hcardF : #F < 2 := lt_of_le_of_ne
        (by simpa [Finset.card_pair (by decide : (1 : ℕ) ≠ 2)] using Finset.card_le_card hFsub)
        fun hc ↦ hne12 (Finset.eq_of_subset_of_card_le hFsub
          (by rw [hc, Finset.card_pair (by decide)]))
      refine ⟨fun x hx ↦ ?_, fun hvalid ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxF
        · simp
        · have hx12 := hFsub hxF
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 ⊢
          rcases hx12 with rfl | rfl <;> tauto
      · have hlt := hvalid.2 (n + 2) (Finset.mem_insert_self _ _)
        rw [Finset.card_insert_of_notMem hn2F] at hlt; omega
  have hBad_card : #Bad = 3 := by
    have hinj : Set.InjOn (insert (n + 2)) (P12 : Set (Finset ℕ)) := fun F₁ h₁ F₂ h₂ hEq ↦ by
      have hn₁ : n + 2 ∉ F₁ := fun hm ↦ by
        have := (Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_coe.mp h₁)).2) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      have hn₂ : n + 2 ∉ F₂ := fun hm ↦ by
        have := (Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_coe.mp h₂)).2) hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
      have hEr := congrArg (fun S : Finset ℕ ↦ S.erase (n + 2)) hEq
      simpa [Finset.erase_insert hn₁, Finset.erase_insert hn₂] using hEr
    rw [hBad_img, Finset.card_image_of_injOn hinj]
    dsimp only [P12]
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr Finset.Subset.rfl),
      Finset.card_powerset, Finset.card_pair (by decide)]
    rfl
  have hSsets_card : #Ssets = 5 := by
    have hsum := Finset.card_filter_add_card_filter_not (p := IsBoundedMaxSubset n)
      (s := ({1, 2, n + 2} : Finset ℕ).powerset)
    change #Ssets + #Bad = #(({1, 2, n + 2} : Finset ℕ).powerset) at hsum
    rw [hBad_card, Finset.card_powerset, hcard3] at hsum; omega
  let f : Fin n → ℕ := e A₃
  have hgrade_f : ∑ i : Fin n, f i = 3 := by
    simpa [f, grade_pi, grade_boundedMaxSubsetPoset, A₃, hcard3] using grade_map_eq e A₃
  let T : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n ↦ Finset.Iic (f i)
  have hT_card : #T = ∏ i : Fin n, (f i + 1) := by simp [T, Fintype.card_piFinset, Nat.card_Iic]
  let eBij : Ssets ≃ T :=
    { toFun := fun E ↦
        ⟨e ⟨E.1, (Finset.mem_filter.mp E.2).2⟩, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr
          ((e.monotone (Finset.mem_powerset.mp (Finset.mem_filter.mp E.2).1)) i)⟩
      invFun := fun g ↦
        ⟨(e.symm g.1).elems, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by
          have hgf : g.1 ≤ f := fun i ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp g.2 i)
          simpa [f] using e.symm.monotone hgf), (e.symm g.1).isBoundedMax⟩⟩
      left_inv := fun E ↦ Subtype.ext (congrArg BoundedMaxSubsetPoset.elems
        (e.symm_apply_apply ⟨E.1, (Finset.mem_filter.mp E.2).2⟩))
      right_inv := fun g ↦ Subtype.ext (e.apply_symm_apply g.1) }
  have hEq5 : ∏ i : Fin n, (f i + 1) = 5 := by
    have hc := Fintype.card_congr eBij
    simp only [Fintype.card_coe] at hc; rw [hSsets_card, hT_card] at hc; exact hc.symm
  have hdvd_mem : ∀ s : Finset (Fin n), 5 ∣ ∏ i ∈ s, (f i + 1) → ∃ i ∈ s, 5 ∣ f i + 1 := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      rw [Finset.prod_cons, Nat.prime_five.dvd_mul]
      exact fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_cons_self a t, ha⟩)
        fun ht ↦ let ⟨b, hb, hbd⟩ := ih ht; ⟨b, Finset.mem_cons_of_mem hb, hbd⟩
  obtain ⟨i, _, hi5⟩ := hdvd_mem Finset.univ (hEq5 ▸ dvd_rfl)
  have hfi_le : f i ≤ 3 :=
    hgrade_f ▸ Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- For every `n ≥ 2`, `BoundedMaxSubsetPoset n` and `Fin n → ℕ` are non-isomorphic finite-type
`ℕ`-graded upho lattices whose atom-join subposets are both order-isomorphic to the rank-`n`
Boolean lattice `Finset (Fin n)` and whose rank and characteristic generating functions coincide. -/
theorem exists_nonisomorphic_upho_lattices_same_atomJoinSubposet (R : Type*) [Ring R]
    {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (↥(atomJoinSubposet (BoundedMaxSubsetPoset n)) ≃o Finset (Fin n)) ∧
      Nonempty (↥(atomJoinSubposet (Fin n → ℕ)) ≃o Finset (Fin n)) ∧
      charGenFun R (BoundedMaxSubsetPoset n) = charGenFun R (Fin n → ℕ) ∧
      rankGenFun R (BoundedMaxSubsetPoset n) = rankGenFun R (Fin n → ℕ) ∧
      ¬ Nonempty (BoundedMaxSubsetPoset n ≃o (Fin n → ℕ)) := by
  have hpoly : charPoly R ↥(atomJoinSubposet (BoundedMaxSubsetPoset n)) =
      charPoly R ↥(atomJoinSubposet (Fin n → ℕ)) :=
    charPoly_eq_of_orderIso
      ((atomJoinSubposetBoundedMaxOrderIso n).trans (finsetFinOrderIsoAtomJoinGrid n))
  refine ⟨⟨atomJoinSubposetBoundedMaxOrderIso n⟩, ⟨(finsetFinOrderIsoAtomJoinGrid n).symm⟩, ?_, ?_,
    not_nonempty_orderIso_boundedMaxSubsetPoset_grid hn⟩
  · rw [charGenFun_eq_charPoly_atomJoinSubposet R (P := BoundedMaxSubsetPoset n),
      charGenFun_eq_charPoly_atomJoinSubposet R (P := Fin n → ℕ), hpoly]
  · rw [rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet R (P := BoundedMaxSubsetPoset n),
      rankGenFun_eq_invOfUnit_charPoly_atomJoinSubposet R (P := Fin n → ℕ), hpoly]

end NonUniqueness

/-! ### 4. Uniform finite graded posets and Whitney matrix inversion -/

section UniformPosets

/-- First-kind Whitney number $w_k(Q) = \sum_{\rho(q) = k} \mu_Q(\hat{0}, q)$ of a finite
`ℕ`-graded poset `Q` with minimum element `⊥`. -/
noncomputable def whitneyFirst (R : Type*) [Ring R] (Q : Type*) [PartialOrder Q] [OrderBot Q]
    [LocallyFiniteOrder Q] [Fintype Q] [GradeOrder ℕ Q] (k : ℕ) : R :=
  (charPoly R Q).coeff k

theorem whitneyFirst_def (R : Type*) [Ring R] (Q : Type*) [PartialOrder Q] [OrderBot Q]
    [LocallyFiniteOrder Q] [Fintype Q] [GradeOrder ℕ Q] (k : ℕ) :
    whitneyFirst R Q k = (charPoly R Q).coeff k := by rfl

@[simp, grind =]
theorem whitneyFirst_eq_sum_mu (R : Type*) [Ring R] (Q : Type*) [PartialOrder Q] [OrderBot Q]
    [LocallyFiniteOrder Q] [Fintype Q] [DecidableEq Q] [GradeOrder ℕ Q] (k : ℕ) :
    whitneyFirst R Q k = ∑ q ∈ rankLevelFinset Q k, IncidenceAlgebra.mu R (⊥ : Q) q := by
  exact coeff_charPoly k

/-- Second-kind Whitney number $W_k(Q) = \#\{q \in Q : \rho(q) = k\}$ of a finite-type `ℕ`-graded
preorder `Q`. -/
noncomputable def whitneySecond (R : Type*) [Semiring R] (Q : Type*) [Preorder Q]
    [GradeOrder ℕ Q] [IsFiniteTypeGraded Q] (k : ℕ) : R :=
  ((rankLevelFinset Q k).card : R)

theorem whitneySecond_def (R : Type*) [Semiring R] (Q : Type*) [Preorder Q]
    [GradeOrder ℕ Q] [IsFiniteTypeGraded Q] (k : ℕ) :
    whitneySecond R Q k = ((rankLevelFinset Q k).card : R) := by rfl

@[simp, grind =]
theorem whitneySecond_eq_coeff_rankGenFun (R : Type*) [Semiring R] (Q : Type*) [Preorder Q]
    [GradeOrder ℕ Q] [IsFiniteTypeGraded Q] (k : ℕ) :
    whitneySecond R Q k = PowerSeries.coeff k (rankGenFun R Q) := by
  exact (coeff_rankGenFun k).symm

/-- Lower-triangular `(n + 1) × (n + 1)` matrix of first-kind Whitney numbers associated with a
family `Q : Fin (n + 1) → Type*` of finite `ℕ`-graded posets, with `(i, j)`-entry
`whitneyFirst R (Q i) (i - j)` for `j ≤ i` and `0` for `i < j`. -/
noncomputable def whitneyFirstMatrix (R : Type*) [Ring R] {n : ℕ} (Q : Fin (n + 1) → Type*)
    [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)] [∀ i, LocallyFiniteOrder (Q i)]
    [∀ i, Fintype (Q i)] [∀ i, GradeOrder ℕ (Q i)] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ if j.1 ≤ i.1 then whitneyFirst R (Q i) (i.1 - j.1) else 0

theorem whitneyFirstMatrix_def (R : Type*) [Ring R] {n : ℕ} (Q : Fin (n + 1) → Type*)
    [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)] [∀ i, LocallyFiniteOrder (Q i)]
    [∀ i, Fintype (Q i)] [∀ i, GradeOrder ℕ (Q i)] :
    whitneyFirstMatrix R Q =
      fun i j ↦ if j.1 ≤ i.1 then whitneyFirst R (Q i) (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem whitneyFirstMatrix_apply (R : Type*) [Ring R] {n : ℕ} (Q : Fin (n + 1) → Type*)
    [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)] [∀ i, LocallyFiniteOrder (Q i)]
    [∀ i, Fintype (Q i)] [∀ i, GradeOrder ℕ (Q i)] (i j : Fin (n + 1)) :
    whitneyFirstMatrix R Q i j =
      if j.1 ≤ i.1 then whitneyFirst R (Q i) (i.1 - j.1) else 0 := by rfl

/-- Lower-triangular `(n + 1) × (n + 1)` matrix of second-kind Whitney numbers associated with a
family `Q : Fin (n + 1) → Type*` of finite-type `ℕ`-graded preorders, with `(i, j)`-entry
`whitneySecond R (Q i) (i - j)` for `j ≤ i` and `0` for `i < j`. -/
noncomputable def whitneySecondMatrix (R : Type*) [Semiring R] {n : ℕ} (Q : Fin (n + 1) → Type*)
    [∀ i, Preorder (Q i)] [∀ i, GradeOrder ℕ (Q i)] [∀ i, IsFiniteTypeGraded (Q i)] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ if j.1 ≤ i.1 then whitneySecond R (Q i) (i.1 - j.1) else 0

theorem whitneySecondMatrix_def (R : Type*) [Semiring R] {n : ℕ} (Q : Fin (n + 1) → Type*)
    [∀ i, Preorder (Q i)] [∀ i, GradeOrder ℕ (Q i)] [∀ i, IsFiniteTypeGraded (Q i)] :
    whitneySecondMatrix R Q =
      fun i j ↦ if j.1 ≤ i.1 then whitneySecond R (Q i) (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem whitneySecondMatrix_apply (R : Type*) [Semiring R] {n : ℕ} (Q : Fin (n + 1) → Type*)
    [∀ i, Preorder (Q i)] [∀ i, GradeOrder ℕ (Q i)] [∀ i, IsFiniteTypeGraded (Q i)]
    (i j : Fin (n + 1)) :
    whitneySecondMatrix R Q i j =
      if j.1 ≤ i.1 then whitneySecond R (Q i) (i.1 - j.1) else 0 := by rfl

/-- Predicate stating that `P` is a bounded `ℕ`-graded poset of rank `n` whose principal order
filters `Set.Ici p` at grade `n - i` are all order-isomorphic to `Q i` for each
`i : Fin (n + 1)`. -/
def IsUniformFilterFamily (P : Type*) [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {n : ℕ} (Q : Fin (n + 1) → Type*) [∀ i, Preorder (Q i)] : Prop :=
  grade ℕ (⊤ : P) = n ∧
    ∀ (i : Fin (n + 1)) (p : P), grade ℕ p = n - i.1 → Nonempty (Set.Ici p ≃o Q i)

theorem isUniformFilterFamily_def (P : Type*) [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {n : ℕ} (Q : Fin (n + 1) → Type*) [∀ i, Preorder (Q i)] :
    IsUniformFilterFamily P Q =
      (grade ℕ (⊤ : P) = n ∧
        ∀ (i : Fin (n + 1)) (p : P), grade ℕ p = n - i.1 → Nonempty (Set.Ici p ≃o Q i)) := by rfl

@[simp, grind =]
theorem isUniformFilterFamily_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {n : ℕ} {Q : Fin (n + 1) → Type*} [∀ i, Preorder (Q i)] :
    IsUniformFilterFamily P Q ↔
      grade ℕ (⊤ : P) = n ∧
        ∀ (i : Fin (n + 1)) (p : P), grade ℕ p = n - i.1 → Nonempty (Set.Ici p ≃o Q i) := by rfl

/-- A finite bounded `ℕ`-graded poset `P` of rank `n` is *uniform* if all principal order filters
`Set.Ici p` of elements `p` at rank `n - i` (`0 ≤ i ≤ n`) are pairwise order-isomorphic. -/
def IsUniformGradedPoset (P : Type*) [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] (n : ℕ) : Prop :=
  Finite P ∧ grade ℕ (⊤ : P) = n ∧
    ∀ i ≤ n, ∀ p q : P, grade ℕ p = n - i → grade ℕ q = n - i →
      Nonempty (Set.Ici p ≃o Set.Ici q)

theorem isUniformGradedPoset_def (P : Type*) [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] (n : ℕ) :
    IsUniformGradedPoset P n =
      (Finite P ∧ grade ℕ (⊤ : P) = n ∧
        ∀ i ≤ n, ∀ p q : P, grade ℕ p = n - i → grade ℕ q = n - i →
          Nonempty (Set.Ici p ≃o Set.Ici q)) := by rfl

@[simp, grind =]
theorem isUniformGradedPoset_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {n : ℕ} :
    IsUniformGradedPoset P n ↔
      Finite P ∧ grade ℕ (⊤ : P) = n ∧
        ∀ i ≤ n, ∀ p q : P, grade ℕ p = n - i → grade ℕ q = n - i →
          Nonempty (Set.Ici p ≃o Set.Ici q) := by rfl

/-- Every `IsUniformFilterFamily P Q` with finite filter posets `Q i` forces `P` to be finite
via `Set.Ici (⊥ : P) ≃o Q ⟨n, _⟩`. -/
theorem IsUniformFilterFamily.finite {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {n : ℕ} {Q : Fin (n + 1) → Type*} [∀ i, Preorder (Q i)]
    [∀ i, Finite (Q i)] (h : IsUniformFilterFamily P Q) : Finite P := by
  obtain ⟨e⟩ := h.2 ⟨n, Nat.lt_succ_self n⟩ (⊥ : P) (by simp)
  exact Finite.of_injective (fun x : P ↦ e ⟨x, bot_le⟩) fun _ _ hxy ↦
    congrArg Subtype.val (e.injective hxy)

private lemma exists_mem_Icc_grade_eq_aux {P : Type*} [PartialOrder P] [Finite P] [GradeOrder ℕ P]
    {y : P} {k : ℕ} (hky : k ≤ grade ℕ y) :
    ∀ d : ℕ, ∀ {x : P}, x ≤ y → grade ℕ x ≤ k → k - grade ℕ x = d →
      ∃ z : P, x ≤ z ∧ z ≤ y ∧ grade ℕ z = k := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  intro d
  induction d with
  | zero =>
    intro x hxy hxk hd
    exact ⟨x, le_rfl, hxy, by omega⟩
  | succ m ih =>
    intro x hxy hxk hd
    have hlt : x < y := lt_of_le_of_ne hxy fun hEq ↦ by subst hEq; omega
    let S : Finset P := Finset.univ.filter fun w : P ↦ x < w ∧ w ≤ y
    obtain ⟨w, hwS, hwmin⟩ := S.exists_minimal ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, hlt, le_rfl⟩⟩
    obtain ⟨hxw, hwy⟩ := (Finset.mem_filter.mp hwS).2
    have hcov : x ⋖ w := ⟨hxw, fun c hxc hcw ↦
      not_le_of_gt hcw (hwmin (Finset.mem_filter.mpr
        ⟨Finset.mem_univ c, hxc, hcw.le.trans hwy⟩) hcw.le)⟩
    have hgw : grade ℕ x + 1 = grade ℕ w := Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)
    obtain ⟨z, hwz, hzy, hgz⟩ := ih hwy (by omega) (by omega)
    exact ⟨z, hxw.le.trans hwz, hzy, hgz⟩

private lemma exists_grade_eq_of_le {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeMinOrder ℕ P] {n : ℕ} (htop : grade ℕ (⊤ : P) = n) {k : ℕ} (hk : k ≤ n) :
    ∃ p : P, grade ℕ p = k := by
  obtain ⟨z, -, -, hz⟩ := exists_mem_Icc_grade_eq_aux (y := (⊤ : P)) (htop ▸ hk)
    (k - grade ℕ (⊥ : P)) bot_le (by simp) rfl
  exact ⟨z, hz⟩

@[instance_reducible]
private def shiftedIciGradeMinOrder {P : Type*} [PartialOrder P] [GradeOrder ℕ P] (p : P) :
    GradeMinOrder ℕ (Set.Ici p) where
  grade q := grade ℕ (q : P) - grade ℕ p
  grade_strictMono q₁ q₂ h := by
    change grade ℕ (q₁ : P) - grade ℕ p < grade ℕ (q₂ : P) - grade ℕ p
    have := grade_mono (𝕆 := ℕ) q₁.2
    have := grade_strictMono (𝕆 := ℕ) (Subtype.coe_lt_coe.mpr h)
    omega
  covBy_grade q₁ q₂ h := by
    change (grade ℕ (q₁ : P) - grade ℕ p) ⋖ (grade ℕ (q₂ : P) - grade ℕ p)
    rw [Nat.covBy_iff_add_one_eq]
    have hcov : (q₁ : P) ⋖ (q₂ : P) :=
      ⟨h.lt, fun c h₁c hc₂ ↦ h.2 (c := ⟨c, q₁.2.trans h₁c.le⟩) h₁c hc₂⟩
    have := Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ); have := grade_mono (𝕆 := ℕ) q₁.2; omega
  isMin_grade q hq := by
    have hle : (⟨p, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici p) ≤ q := q.2
    have hqp : (q : P) = p := le_antisymm (Subtype.coe_le_coe.mpr (hq hle)) q.2
    change IsMin (grade ℕ (q : P) - grade ℕ p)
    rw [hqp, Nat.sub_self]; exact isMin_bot

/-- Any `IsUniformFilterFamily P Q` with finite filter posets implies `IsUniformGradedPoset P n`. -/
theorem IsUniformFilterFamily.isUniformGradedPoset {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeMinOrder ℕ P] {n : ℕ} {Q : Fin (n + 1) → Type*} [∀ i, Preorder (Q i)]
    [∀ i, Finite (Q i)] (h : IsUniformFilterFamily P Q) :
    IsUniformGradedPoset P n := by
  refine ⟨h.finite, h.1, fun i hi p q hp hq ↦ ?_⟩
  obtain ⟨ep⟩ := h.2 ⟨i, by omega⟩ p hp
  obtain ⟨eq⟩ := h.2 ⟨i, by omega⟩ q hq
  exact ⟨ep.trans eq.symm⟩

/-- Equivalence between `IsUniformGradedPoset P n` and the existence of a family `Q` of finite
bounded `ℕ`-graded posets realizing all principal order filters `Set.Ici p` at grade `n - i`. -/
theorem isUniformGradedPoset_iff_exists_filterFamily.{u} {P : Type u} [PartialOrder P]
    [BoundedOrder P] [GradeMinOrder ℕ P] {n : ℕ} :
    IsUniformGradedPoset P n ↔
      ∃ (Q : Fin (n + 1) → Type u) (_ : ∀ i, PartialOrder (Q i)) (_ : ∀ i, BoundedOrder (Q i))
        (_ : ∀ i, LocallyFiniteOrder (Q i)) (_ : ∀ i, Fintype (Q i))
        (_ : ∀ i, GradeMinOrder ℕ (Q i)),
        IsUniformFilterFamily P Q := by
  constructor
  · rintro ⟨hfin, htop, hunif⟩
    classical
    let _ : Finite P := hfin
    let _ : Fintype P := Fintype.ofFinite P
    choose rep hrep using fun i : Fin (n + 1) ↦ exists_grade_eq_of_le htop (Nat.sub_le n i.1)
    let _ : LocallyFiniteOrder P := locallyFiniteOrderOfFiniteTypeGraded
    let Q : Fin (n + 1) → Type u := fun i ↦ Set.Ici (rep i)
    let instBO : ∀ i, BoundedOrder (Q i) := fun i ↦
      { bot := ⟨rep i, le_rfl⟩, bot_le := fun q ↦ q.2,
        top := ⟨⊤, le_top⟩, le_top := fun _ ↦ le_top }
    exact ⟨Q, fun _ ↦ inferInstance, instBO, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun i ↦ shiftedIciGradeMinOrder (rep i), htop,
      fun i p hp ↦ hunif i.1 (Nat.lt_succ_iff.mp i.2) p (rep i) hp (hrep i)⟩
  · rintro ⟨_, _, _, _, _, _, hQ⟩
    exact hQ.isUniformGradedPoset

private lemma grade_coe_eq_add_of_orderIso_Ici {P Q : Type*} [PartialOrder P] [GradeOrder ℕ P]
    [PartialOrder Q] [OrderBot Q] [GradeMinOrder ℕ Q] {p : P} (e : Set.Ici p ≃o Q)
    (q : Set.Ici p) : grade ℕ (q : P) = grade ℕ p + grade ℕ (e q) := by
  let _ : GradeOrder ℕ (Set.Ici p) := iciGradeOrder p
  have hle : (⟨p, le_rfl⟩ : Set.Ici p) ≤ e.symm ⊥ := (e.symm ⊥).2
  have hbot : e ⟨p, le_rfl⟩ = ⊥ := eq_bot_iff.mpr (by simpa using e.monotone hle)
  have hshift := grade_map_add_eq e (x := (⟨p, le_rfl⟩ : Set.Ici p)) (y := q) q.2
  rw [iciGradeOrder_grade, iciGradeOrder_grade, hbot, grade_bot, Nat.bot_eq_zero,
    zero_add] at hshift
  dsimp only at hshift; omega

private lemma whitneyFirstMatrix_int_mul_whitneySecondMatrix_int {P : Type*} [PartialOrder P]
    [BoundedOrder P] [GradeMinOrder ℕ P] {n : ℕ} {Q : Fin (n + 1) → Type*}
    [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)] [∀ i, LocallyFiniteOrder (Q i)]
    [∀ i, Fintype (Q i)] [∀ i, GradeMinOrder ℕ (Q i)]
    (h : IsUniformFilterFamily P Q) :
    whitneyFirstMatrix ℤ Q * whitneySecondMatrix ℤ Q = 1 := by
  classical
  have : Finite P := h.finite
  let _ : Fintype P := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := locallyFiniteOrderOfFiniteTypeGraded
  let _ : LocallyFiniteOrderTop P :=
    @LocallyFiniteOrderTop.ofIci' P _ _ (fun a ↦ Finset.univ.filter (a ≤ ·)) (fun _ _ ↦ by simp)
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hik : k.1 ≤ i.1
  · obtain ⟨p, hp⟩ := exists_grade_eq_of_le h.1 (Nat.sub_le n i.1)
    let f : P → ℤ := fun r ↦ if grade ℕ r = n - k.1 then 1 else 0
    let g : P → ℤ := Order.zetaUpperTransform f
    have hg_val : ∀ (j : Fin (n + 1)) (q : P),
        grade ℕ q = n - j.1 → g q = whitneySecondMatrix ℤ Q j k := by
      intro j q hq
      dsimp only [g]; rw [Order.zetaUpperTransform_apply, whitneySecondMatrix_apply]
      split_ifs with hkj
      · rw [whitneySecond_def]
        obtain ⟨eq⟩ := h.2 j q hq
        have hfilt : ∑ r ∈ Finset.Ici q, f r =
            ∑ r ∈ (Finset.Ici q).filter (fun r ↦ grade ℕ r = n - k.1), (1 : ℤ) := by
          dsimp only [f]; rw [Finset.sum_filter]
        rw [hfilt, Finset.sum_const, nsmul_one]; congr 1
        refine Finset.card_bij (fun r hr ↦ eq ⟨r, Finset.mem_Ici.mp (Finset.mem_filter.mp hr).1⟩)
          ?_ ?_ ?_
        · intro r hr
          obtain ⟨hrq, hr_gr⟩ := Finset.mem_filter.mp hr
          rw [mem_rankLevelFinset]
          have hsh := grade_coe_eq_add_of_orderIso_Ici eq ⟨r, Finset.mem_Ici.mp hrq⟩
          dsimp only at hsh; have := Nat.lt_succ_iff.mp j.2; omega
        · intro _ _ _ _ hEq; exact congrArg Subtype.val (eq.injective hEq)
        · intro y hy
          let rsub := eq.symm y
          refine ⟨rsub.1, Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr rsub.2, ?_⟩,
            eq.apply_symm_apply y⟩
          have hsh := grade_coe_eq_add_of_orderIso_Ici eq rsub
          rw [eq.apply_symm_apply, hq, mem_rankLevelFinset.mp hy] at hsh
          have := Nat.lt_succ_iff.mp j.2; omega
      · refine Finset.sum_eq_zero fun r hr ↦ ?_
        dsimp only [f]; rw [ite_eq_right_iff]; intro hr_gr
        have := grade_mono (𝕆 := ℕ) (Finset.mem_Ici.mp hr); have := Nat.lt_succ_iff.mp k.2; omega
    have hinv := congrFun (Order.moebiusUpperTransform_zetaUpperTransform f) p
    rw [Order.moebiusUpperTransform_apply] at hinv
    have hfp : f p = if i = k then 1 else 0 := by
      dsimp only [f]; rw [hp]
      have := Nat.lt_succ_iff.mp i.2; have := Nat.lt_succ_iff.mp k.2
      by_cases heq : i = k
      · subst heq; simp
      · have hne_val : i.1 ≠ k.1 := fun hv ↦ heq (Fin.ext hv)
        have hne_sub : n - i.1 ≠ n - k.1 := by omega
        simp [heq, hne_sub]
    rw [← hfp, ← hinv]
    let jOf : P → Fin (n + 1) := fun q ↦
      ⟨n - grade ℕ q, by have : grade ℕ q ≤ n := h.1 ▸ grade_mono (le_top : q ≤ ⊤); omega⟩
    have hjOf_grade : ∀ q : P, grade ℕ q = n - (jOf q).1 := fun q ↦ by
      have : grade ℕ q ≤ n := h.1 ▸ grade_mono (le_top : q ≤ ⊤); dsimp only [jOf]; omega
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ici p)
      (t := (Finset.univ : Finset (Fin (n + 1)))) (g := jOf)
      (fun q _ ↦ Finset.mem_univ (jOf q)) (fun q ↦ IncidenceAlgebra.mu ℤ p q • g q)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [whitneyFirstMatrix_apply]
    split_ifs with hji
    · obtain ⟨ep⟩ := h.2 i p hp
      have hsum_j :
          ∑ q ∈ (Finset.Ici p).filter (fun q ↦ jOf q = j), IncidenceAlgebra.mu ℤ p q • g q =
            (∑ q ∈ (Finset.Ici p).filter (fun q ↦ jOf q = j), IncidenceAlgebra.mu ℤ p q) *
              whitneySecondMatrix ℤ Q j k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hgr_q : grade ℕ q = n - j.1 := (Finset.mem_filter.mp hq).2 ▸ hjOf_grade q
        simp only [zsmul_eq_mul, Int.cast_id, hg_val j q hgr_q]
      rw [hsum_j, whitneyFirst_eq_sum_mu]; congr 1
      refine Finset.sum_bij (fun y _ ↦ (ep.symm y).1) ?_ ?_ ?_ ?_
      · intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr (ep.symm y).2, Fin.ext ?_⟩
        dsimp only [jOf]
        have hsh := grade_coe_eq_add_of_orderIso_Ici ep (ep.symm y)
        rw [ep.apply_symm_apply, hp, mem_rankLevelFinset.mp hy] at hsh
        have := Nat.lt_succ_iff.mp i.2; omega
      · intro _ _ _ _ hEq; exact ep.symm.injective (Subtype.ext hEq)
      · intro q hq
        obtain ⟨hqp, hqj⟩ := Finset.mem_filter.mp hq
        have hqp' : p ≤ q := Finset.mem_Ici.mp hqp
        refine ⟨ep ⟨q, hqp'⟩, ?_, congrArg Subtype.val (ep.symm_apply_apply ⟨q, hqp'⟩)⟩
        rw [mem_rankLevelFinset]
        have hsh := grade_coe_eq_add_of_orderIso_Ici ep ⟨q, hqp'⟩
        have hgr_q : grade ℕ q = n - j.1 := hqj ▸ hjOf_grade q
        dsimp only at hsh; have := Nat.lt_succ_iff.mp i.2; omega
      · intro y _
        let qsub := ep.symm y
        have hle_ep : (⟨p, le_rfl⟩ : Set.Ici p) ≤ ep.symm ⊥ := (ep.symm ⊥).2
        have hbot_ep : ep ⟨p, le_rfl⟩ = ⊥ := eq_bot_iff.mpr (by simpa using ep.monotone hle_ep)
        rw [← IncidenceAlgebra.mu_subtype_Ici ⟨p, le_rfl⟩ qsub, ← ep.mu_map, hbot_ep,
          ep.apply_symm_apply]
    · rw [zero_mul]
      refine (Finset.sum_eq_zero fun q hq ↦ ?_).symm
      obtain ⟨hqp, hqj⟩ := Finset.mem_filter.mp hq
      have := grade_mono (𝕆 := ℕ) (Finset.mem_Ici.mp hqp)
      have hgr_q : grade ℕ q = n - j.1 := hqj ▸ hjOf_grade q
      have := Nat.lt_succ_iff.mp j.2; omega
  · have hne : i ≠ k := fun hEq ↦ hik (hEq ▸ le_rfl)
    rw [ite_eq_right_iff.mpr fun hEq ↦ (hne hEq).elim]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [whitneyFirstMatrix_apply, whitneySecondMatrix_apply]
    split_ifs <;> [omega; exact mul_zero _; exact zero_mul _; exact zero_mul _]

private lemma map_intCast_whitneyFirstMatrix (R : Type*) [Ring R] {n : ℕ}
    (Q : Fin (n + 1) → Type*) [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)]
    [∀ i, LocallyFiniteOrder (Q i)] [∀ i, Fintype (Q i)] [∀ i, GradeOrder ℕ (Q i)] :
    (whitneyFirstMatrix ℤ Q).map (Int.castRingHom R) = whitneyFirstMatrix R Q := by
  classical
  ext i j; simp only [Matrix.map_apply, whitneyFirstMatrix_apply]
  split_ifs
  · rw [whitneyFirst_eq_sum_mu, whitneyFirst_eq_sum_mu, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ IncidenceAlgebra.map_mu (Int.castRingHom R) (⊥ : Q i) q
  · simp

private lemma map_intCast_whitneySecondMatrix (R : Type*) [Ring R] {n : ℕ}
    (Q : Fin (n + 1) → Type*) [∀ i, Preorder (Q i)] [∀ i, GradeOrder ℕ (Q i)]
    [∀ i, IsFiniteTypeGraded (Q i)] :
    (whitneySecondMatrix ℤ Q).map (Int.castRingHom R) = whitneySecondMatrix R Q := by
  ext i j; simp only [Matrix.map_apply, whitneySecondMatrix_apply, whitneySecond_def]
  split_ifs <;> simp

/-- For any uniform finite bounded `ℕ`-graded poset `P` with principal-filter family `Q`, the
first-kind Whitney matrix `whitneyFirstMatrix R Q` is a left inverse of the second-kind Whitney
matrix `whitneySecondMatrix R Q`. -/
theorem whitneyFirstMatrix_mul_whitneySecondMatrix (R : Type*) [Ring R] {P : Type*}
    [PartialOrder P] [BoundedOrder P] [GradeMinOrder ℕ P] {n : ℕ}
    {Q : Fin (n + 1) → Type*} [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)]
    [∀ i, LocallyFiniteOrder (Q i)] [∀ i, Fintype (Q i)] [∀ i, GradeMinOrder ℕ (Q i)]
    (h : IsUniformFilterFamily P Q) :
    whitneyFirstMatrix R Q * whitneySecondMatrix R Q = 1 := by
  rw [← map_intCast_whitneyFirstMatrix R Q, ← map_intCast_whitneySecondMatrix R Q,
    ← Matrix.map_mul, whitneyFirstMatrix_int_mul_whitneySecondMatrix_int h,
    Matrix.map_one (Int.castRingHom R) (map_zero _) (map_one _)]

/-- For any uniform finite bounded `ℕ`-graded poset `P` with principal-filter family `Q`, the
second-kind Whitney matrix `whitneySecondMatrix R Q` is a left inverse (hence two-sided inverse)
of `whitneyFirstMatrix R Q`. -/
theorem whitneySecondMatrix_mul_whitneyFirstMatrix (R : Type*) [Ring R] {P : Type*}
    [PartialOrder P] [BoundedOrder P] [GradeMinOrder ℕ P] {n : ℕ}
    {Q : Fin (n + 1) → Type*} [∀ i, PartialOrder (Q i)] [∀ i, OrderBot (Q i)]
    [∀ i, LocallyFiniteOrder (Q i)] [∀ i, Fintype (Q i)] [∀ i, GradeMinOrder ℕ (Q i)]
    (h : IsUniformFilterFamily P Q) :
    whitneySecondMatrix R Q * whitneyFirstMatrix R Q = 1 := by
  have hint := mul_eq_one_comm.mp (whitneyFirstMatrix_int_mul_whitneySecondMatrix_int h)
  rw [← map_intCast_whitneySecondMatrix R Q, ← map_intCast_whitneyFirstMatrix R Q,
    ← Matrix.map_mul, hint, Matrix.map_one (Int.castRingHom R) (map_zero _) (map_one _)]

end UniformPosets

/-! ### 5. Uniformity of Boolean, subspace, and partition lattices, and Stirling matrix inversion -/

section ExamplesAndStirling

/-- Principal-filter uniformity of the rank-`n` Boolean lattice `Finset (Fin n)`, with filter
family `i ↦ Finset (Fin i.1)`. -/
theorem isUniformFilterFamily_booleanLattice (n : ℕ) :
    IsUniformFilterFamily (Finset (Fin n)) (fun i : Fin (n + 1) ↦ Finset (Fin i.1)) := by
  refine ⟨by simp [Finset.grade_eq], fun i S hS ↦ ?_⟩
  rw [Finset.grade_eq] at hS
  have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  have hcompl_card : Fintype.card ↥(Sᶜ : Finset (Fin n)) = i.1 := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hS]; omega
  let e : Fin i.1 ≃ ↥(Sᶜ : Finset (Fin n)) := (Fintype.equivFinOfCardEq hcompl_card).symm
  refine ⟨{
    toFun := fun T ↦ Finset.univ.filter fun k : Fin i.1 ↦ (e k).1 ∈ T.1
    invFun := fun U ↦ ⟨S ∪ U.image (fun k : Fin i.1 ↦ (e k).1), Finset.subset_union_left⟩
    left_inv := fun T ↦ by
      apply Subtype.ext; ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (fun hxS ↦ T.2 hxS) fun ⟨_, hkT, hEq⟩ ↦ hEq ▸ hkT, fun hxT ↦ ?_⟩
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
        exact Or.inr ⟨e.symm ⟨x, hxC⟩, by simpa using hxT,
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hxC⟩)⟩
    right_inv := fun U ↦ by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hkU ↦ Or.inr ⟨k, hkU, rfl⟩⟩
      rintro (hkS | ⟨k', hk'U, hEq⟩)
      · exact (Finset.mem_compl.mp (e k).2 hkS).elim
      · exact e.injective (Subtype.ext hEq) ▸ hk'U
    map_rel_iff' := fun {T₁ T₂} ↦ by
      change Finset.univ.filter (fun k : Fin i.1 ↦ (e k).1 ∈ T₁.1) ⊆
          Finset.univ.filter (fun k : Fin i.1 ↦ (e k).1 ∈ T₂.1) ↔ T₁.1 ⊆ T₂.1
      simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h x hx₁ ↦ ?_, fun h _ hk₁ ↦ h hk₁⟩
      by_cases hxS : x ∈ S
      · exact T₂.2 hxS
      · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hxS
        let k₀ : Fin i.1 := e.symm ⟨x, hxC⟩
        have hk₀ : (e k₀).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxC⟩)
        exact hk₀ ▸ h (hk₀.symm ▸ hx₁) }⟩

/-- The rank-`n` Boolean lattice `Finset (Fin n)` is a uniform finite graded poset. -/
theorem isUniformGradedPoset_booleanLattice (n : ℕ) :
    IsUniformGradedPoset (Finset (Fin n)) n :=
  (isUniformFilterFamily_booleanLattice n).isUniformGradedPoset

/-- Principal-filter uniformity of the subspace lattice `Submodule F (Fin n → F)` over any
division ring `F`, with filter family `i ↦ Submodule F (Fin i.1 → F)`. -/
theorem isUniformFilterFamily_submodule (F : Type*) [DivisionRing F] (n : ℕ) :
    IsUniformFilterFamily (Submodule F (Fin n → F))
      (fun i : Fin (n + 1) ↦ Submodule F (Fin i.1 → F)) := by
  refine ⟨by rw [grade_submodule, finrank_top, Module.finrank_fin_fun], fun i W hW ↦ ?_⟩
  rw [grade_submodule] at hW
  have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  have hquot : Module.finrank F ((Fin n → F) ⧸ W) = Module.finrank F (Fin i.1 → F) := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hW] at hadd; rw [Module.finrank_fin_fun]; omega
  let L : ((Fin n → F) ⧸ W) ≃ₗ[F] (Fin i.1 → F) := LinearEquiv.ofFinrankEq _ _ hquot
  exact ⟨(Submodule.comapMkQRelIso W).symm.trans (Submodule.orderIsoMapComap L)⟩

/-- Principal-filter uniformity of `Submodule (ZMod p) (Fin n → ZMod p)` for a prime `p`. -/
theorem isUniformFilterFamily_submodule_zmod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUniformFilterFamily (Submodule (ZMod p) (Fin n → ZMod p))
      (fun i : Fin (n + 1) ↦ Submodule (ZMod p) (Fin i.1 → ZMod p)) :=
  isUniformFilterFamily_submodule (ZMod p) n

/-- `Submodule (ZMod p) (Fin n → ZMod p)` is a uniform finite graded poset of rank `n`. -/
theorem isUniformGradedPoset_submodule_zmod (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUniformGradedPoset (Submodule (ZMod p) (Fin n → ZMod p)) n :=
  (isUniformFilterFamily_submodule_zmod p n).isUniformGradedPoset

/-- Principal-filter uniformity of the set partition lattice
`Finpartition (Finset.univ : Finset (Fin (n + 1)))` of rank `n`, with filter family
`i ↦ Finpartition (Finset.univ : Finset (Fin (i.1 + 1)))`. -/
theorem isUniformFilterFamily_finpartition (n : ℕ) :
    IsUniformFilterFamily (Finpartition (Finset.univ : Finset (Fin (n + 1))))
      (fun i : Fin (n + 1) ↦ Finpartition (Finset.univ : Finset (Fin (i.1 + 1)))) := by
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  refine ⟨by simpa [Finset.card_univ, Fintype.card_fin] using grade_top_finpartition hne,
    fun i π hπ ↦ ?_⟩
  rw [grade_finpartition, Finset.card_univ, Fintype.card_fin] at hπ
  have hle : #π.parts ≤ n + 1 := by
    simpa [Finset.card_univ, Fintype.card_fin] using π.card_parts_le_card
  have hpos : 0 < #π.parts := (π.parts_nonempty hne.ne_empty).card_pos
  have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
  let eFin : Fin #π.parts ≃ Fin (i.1 + 1) := finCongr (by omega)
  let eSet : ↥(Finset.univ : Finset (Fin #π.parts)) ≃ ↥(Finset.univ : Finset (Fin (i.1 + 1))) :=
    { toFun := fun x ↦ ⟨eFin x.1, Finset.mem_univ _⟩
      invFun := fun y ↦ ⟨eFin.symm y.1, Finset.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext (eFin.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eFin.apply_symm_apply y.1) }
  exact ⟨π.coarseningOrderIso.symm.trans (Finpartition.orderIsoOfSetEquiv eSet)⟩

/-- `Finpartition (Finset.univ : Finset (Fin (n + 1)))` is a uniform finite graded poset of
rank `n`. -/
theorem isUniformGradedPoset_finpartition (n : ℕ) :
    IsUniformGradedPoset (Finpartition (Finset.univ : Finset (Fin (n + 1)))) n :=
  (isUniformFilterFamily_finpartition n).isUniformGradedPoset

/-- The `n × n` matrix $(s(i, j))_{i, j = 1, \ldots, n}$ of signed Stirling numbers of the first
kind over `R`. -/
def stirlingFirstMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ (Nat.signedStirlingFirst (i.1 + 1) (j.1 + 1) : R)

theorem stirlingFirstMatrix_def (R : Type*) [Ring R] (n : ℕ) :
    stirlingFirstMatrix R n =
      fun i j ↦ (Nat.signedStirlingFirst (i.1 + 1) (j.1 + 1) : R) := by rfl

@[simp, grind =]
theorem stirlingFirstMatrix_apply (R : Type*) [Ring R] {n : ℕ} (i j : Fin n) :
    stirlingFirstMatrix R n i j = (Nat.signedStirlingFirst (i.1 + 1) (j.1 + 1) : R) := by rfl

/-- The `n × n` matrix $(S(i, j))_{i, j = 1, \ldots, n}$ of Stirling numbers of the second kind
over `R`. -/
def stirlingSecondMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ (Nat.stirlingSecond (i.1 + 1) (j.1 + 1) : R)

theorem stirlingSecondMatrix_def (R : Type*) [Semiring R] (n : ℕ) :
    stirlingSecondMatrix R n =
      fun i j ↦ (Nat.stirlingSecond (i.1 + 1) (j.1 + 1) : R) := by rfl

@[simp, grind =]
theorem stirlingSecondMatrix_apply (R : Type*) [Semiring R] {n : ℕ} (i j : Fin n) :
    stirlingSecondMatrix R n i j = (Nat.stirlingSecond (i.1 + 1) (j.1 + 1) : R) := by rfl

/-- The first-kind Whitney matrix of `i ↦ Finpartition (Finset.univ : Finset (Fin (i.1 + 1)))`
equals `stirlingFirstMatrix R (n + 1)`. -/
theorem whitneyFirstMatrix_finpartition_eq_stirlingFirstMatrix (R : Type*) [Ring R] (n : ℕ) :
    whitneyFirstMatrix R
        (fun i : Fin (n + 1) ↦ Finpartition (Finset.univ : Finset (Fin (i.1 + 1)))) =
      stirlingFirstMatrix R (n + 1) := by
  ext i j; rw [whitneyFirstMatrix_apply, stirlingFirstMatrix_apply]
  split_ifs with hji
  · rw [whitneyFirst_def,
      coeff_charPoly_finpartition_eq_signedStirlingFirst (by omega : 1 ≤ i.1 + 1)]
    have hsub : i.1 + 1 - (i.1 - j.1) = j.1 + 1 := by omega
    rw [hsub]
  · rw [Nat.signedStirlingFirst_eq_zero_of_lt (by omega), Int.cast_zero]

/-- The second-kind Whitney matrix of `i ↦ Finpartition (Finset.univ : Finset (Fin (i.1 + 1)))`
equals `stirlingSecondMatrix R (n + 1)`. -/
theorem whitneySecondMatrix_finpartition_eq_stirlingSecondMatrix (R : Type*) [Semiring R] (n : ℕ) :
    whitneySecondMatrix R
        (fun i : Fin (n + 1) ↦ Finpartition (Finset.univ : Finset (Fin (i.1 + 1)))) =
      stirlingSecondMatrix R (n + 1) := by
  ext i j; rw [whitneySecondMatrix_apply, stirlingSecondMatrix_apply]
  split_ifs with hji
  · rw [whitneySecond_def, card_rankLevelFinset_finpartition_fin (by omega : 1 ≤ i.1 + 1)]
    have hsub : i.1 + 1 - (i.1 - j.1) = j.1 + 1 := by omega
    rw [hsub]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The `n × n` matrix of signed Stirling numbers of the first kind is a left inverse of the
`n × n` matrix of Stirling numbers of the second kind, obtained by specializing Whitney matrix
inversion to the uniform partition lattice. -/
theorem stirlingFirstMatrix_mul_stirlingSecondMatrix (R : Type*) [Ring R] (n : ℕ) :
    stirlingFirstMatrix R n * stirlingSecondMatrix R n = 1 := by
  cases n with
  | zero => ext i _; exact i.elim0
  | succ m =>
    rw [← whitneyFirstMatrix_finpartition_eq_stirlingFirstMatrix R m,
      ← whitneySecondMatrix_finpartition_eq_stirlingSecondMatrix R m]
    exact whitneyFirstMatrix_mul_whitneySecondMatrix R (isUniformFilterFamily_finpartition m)

/-- The `n × n` matrix of Stirling numbers of the second kind is a left inverse (hence two-sided
inverse) of the `n × n` matrix of signed Stirling numbers of the first kind. -/
theorem stirlingSecondMatrix_mul_stirlingFirstMatrix (R : Type*) [Ring R] (n : ℕ) :
    stirlingSecondMatrix R n * stirlingFirstMatrix R n = 1 := by
  cases n with
  | zero => ext i _; exact i.elim0
  | succ m =>
    rw [← whitneySecondMatrix_finpartition_eq_stirlingSecondMatrix R m,
      ← whitneyFirstMatrix_finpartition_eq_stirlingFirstMatrix R m]
    exact whitneySecondMatrix_mul_whitneyFirstMatrix R (isUniformFilterFamily_finpartition m)

end ExamplesAndStirling

end Papers.arxiv_2202_12103
