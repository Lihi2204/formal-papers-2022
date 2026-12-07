module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v2), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.SkewDyck.Basic
public import PaperLib.Combinatorics.LatticePath.SkewDyck.Bijection
public import Papers.arxiv_2202_05455.GeneratingFunctions

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Combinatorial Bridge: Marked Ordered Trees, Skew Dyck Paths, and Generating Series

This module connects the formal power series of
`Papers.arxiv_2202_05455.GeneratingFunctions` to the concrete combinatorial structures
`Combinatorics.MarkedOrderedTree`, `Combinatorics.treesOfSize`, and `Combinatorics.SkewDyckPath`
from `PaperLib.Combinatorics.LatticePath.SkewDyck.Basic` and
`PaperLib.Combinatorics.LatticePath.SkewDyck.Bijection` (`arXiv:2202.05455v2`, Sections 1–3).

## Main declarations

- **Height-bounded combinatorial generating series**:
  - `Papers.arxiv_2202_05455.forestsOfSize`, `Papers.arxiv_2202_05455.treesOfSizeHeightLe`,
    `Papers.arxiv_2202_05455.nonLeafOfSizeHeightLe`,
    `Papers.arxiv_2202_05455.forestsOfSizeHeightLe`.
  - `Papers.arxiv_2202_05455.combLevelSeries`,
    `Papers.arxiv_2202_05455.combLevelSeries_eq_bivariateLevelSeries`:
    the level generating series $p_h(z, t)$ counts marked ordered trees of height $\le h$
    weighted by $z^{\mathrm{size}(T)} t^{\mathrm{levelCount}(T, h)}$.
- **Exact enumeration theorems**:
  - `Papers.arxiv_2202_05455.coeff_heightBoundedSeries_eq_card`:
    $[z^n] A_h(z) = |\{T \in \mathcal{T}_n : \mathrm{height}(T) \le h\}|$.
  - `Papers.arxiv_2202_05455.coeff_univariateTreeSeries_eq_card`,
    `Papers.arxiv_2202_05455.coeff_succ_univariateTreeSeries_eq_card_skewDyckPath`:
    $[z^n] A(z) = |\mathcal{T}_n|$ ($n \ge 1$) and $[z^{n+1}] A(z) = |\mathcal{S}_n|$.
  - `Papers.arxiv_2202_05455.coeff_bivariateDeepestSeries_eq_sum`,
    `Papers.arxiv_2202_05455.coeff_t_coeff_z_bivariateDeepestSeries_eq_card`:
    $[z^n t^i] G(z, t) = |\{T \in \mathcal{T}_n : \mathrm{deepestNodes}(T) = i\}|$ ($n, i \ge 1$).
  - `Papers.arxiv_2202_05455.coeff_evalTRingHom_one_partialDerivT_eq_sum_deepestNodes`,
    `Papers.arxiv_2202_05455.avgDeepestNodes`:
    $[z^n] \left.\frac{\partial}{\partial t} G(z, t)\right|_{t=1}
    = \sum_{T \in \mathcal{T}_n} \mathrm{deepestNodes}(T)$.
- **Low-order benchmarks and size-4 classification**:
  - `Papers.arxiv_2202_05455.coeff_bivariateDeepestSeries_rat_small`,
    `Papers.arxiv_2202_05455.coeff_evalTRingHom_one_partialDerivT_rat_small`,
    `Papers.arxiv_2202_05455.size_four_height_deepest_classification`.

## Source correspondence

- Section 1 (`Introduction`) & Section 2 (`Enumeration`): `combLevelSeries_eq_bivariateLevelSeries`,
  `coeff_heightBoundedSeries_eq_card`, `coeff_univariateTreeSeries_eq_card`,
  `coeff_bivariateDeepestSeries_eq_sum`, `size_four_height_deepest_classification`.
- Section 3 (`Continuing with exact analysis`):
  `coeff_evalTRingHom_one_partialDerivT_eq_sum_deepestNodes`, `avgDeepestNodes`.

## Formalization Notes

None.
-/

@[expose] public section

open Combinatorics
open scoped Finset Polynomial PowerSeries

namespace Papers.arxiv_2202_05455

section Helpers

private lemma foldr_max_le_iff (l : List ℕ) (h : ℕ) :
    l.foldr max 0 ≤ h ↔ ∀ x ∈ l, x ≤ h := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma height_unmarked_le_iff (head : MarkedOrderedTree)
    (tail : List MarkedOrderedTree) (h : ℕ) :
    (NonLeafMarkedTree.unmarked head tail).height ≤ h + 1 ↔
      head.height ≤ h ∧ ∀ c ∈ tail, c.height ≤ h := by
  rw [NonLeafMarkedTree.height_unmarked]
  have hle : 1 + max head.height
        (List.foldr max 0 (List.map MarkedOrderedTree.height tail)) ≤ h + 1 ↔
      max head.height
        (List.foldr max 0 (List.map MarkedOrderedTree.height tail)) ≤ h := by omega
  rw [hle, max_le_iff, foldr_max_le_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma height_marked_le_iff (left : List MarkedOrderedTree)
    (right : NonLeafMarkedTree) (h : ℕ) :
    (NonLeafMarkedTree.marked left right).height ≤ h + 1 ↔
      (∀ c ∈ left, c.height ≤ h) ∧ right.height ≤ h := by
  rw [NonLeafMarkedTree.height_marked]
  have hle : 1 + max (List.foldr max 0
        (List.map MarkedOrderedTree.height left)) right.height ≤ h + 1 ↔
      max (List.foldr max 0 (List.map MarkedOrderedTree.height left)) right.height ≤ h := by omega
  rw [hle, max_le_iff, foldr_max_le_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma inverse_eq_of_mul_eq_one_trees {A : Type*} [CommRing A] {u v : A}
    (h : u * v = 1) : Ring.inverse u = v := by
  have hu : IsUnit u := IsUnit.of_mul_eq_one (a := u) (b := v) h
  rw [← one_mul v, ← Ring.inverse_mul_cancel u hu, mul_assoc, h, mul_one]

private lemma coeff_succ_mul_of_constantCoeff_zero {A : Type*} [CommRing A]
    {F G : A⟦X⟧} (hF : PowerSeries.constantCoeff F = 0) (s : ℕ) :
    PowerSeries.coeff (s + 1) (F * G) =
      ∑ k ∈ Finset.Icc 1 (s + 1), PowerSeries.coeff k F * PowerSeries.coeff (s + 1 - k) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (s + 1)),
    Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hF, zero_mul, zero_add]
  rfl

private lemma coeff_succ_mul_of_coeff_zero_one {A : Type*} [CommRing A]
    {F G : A⟦X⟧} (hF0 : PowerSeries.constantCoeff F = 0)
    (hF1 : PowerSeries.coeff 1 F = 0) (s : ℕ) :
    PowerSeries.coeff (s + 1) (F * G) =
      ∑ k ∈ Finset.Icc 2 (s + 1), PowerSeries.coeff k F * PowerSeries.coeff (s + 1 - k) G := by
  rw [coeff_succ_mul_of_constantCoeff_zero hF0]
  change ∑ k ∈ Finset.Ico 1 (s + 2), PowerSeries.coeff k F * PowerSeries.coeff (s + 1 - k) G =
    ∑ k ∈ Finset.Ico 2 (s + 2), PowerSeries.coeff k F * PowerSeries.coeff (s + 1 - k) G
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < s + 2), hF1, zero_mul, zero_add]

end Helpers

/-! ### Height-Bounded Combinatorial Slices -/

section CombinatorialSlices

/-- Computable finite set of all lists (forests) of marked ordered trees with total vertex
count `s`. -/
def forestsOfSize : ℕ → Finset (List MarkedOrderedTree)
  | 0 => {[]}
  | s + 1 =>
    (Finset.Icc 1 (s + 1)).attach.biUnion fun ⟨k, hk⟩ ↦
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      (treesOfSize k).biUnion fun c ↦
        (forestsOfSize (s + 1 - k)).image (c :: ·)

/-- Membership in `forestsOfSize s` characterizes lists of marked ordered trees with total
vertex count `s`. -/
@[simp, grind =]
theorem mem_forestsOfSize_iff {s : ℕ} {l : List MarkedOrderedTree} :
    l ∈ forestsOfSize s ↔ (l.map MarkedOrderedTree.size).sum = s := by
  induction s using Nat.strong_induction_on generalizing l with
  | ind s ih =>
    rcases s with _ | s
    · rw [forestsOfSize]
      cases l with
      | nil => simp
      | cons c cs =>
        have hc := c.size_pos
        simp only [Finset.mem_singleton, reduceCtorEq, List.map_cons, List.sum_cons, false_iff]
        omega
    · rw [forestsOfSize]
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc,
        mem_treesOfSize_iff, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, c, rfl, cs, hcs, rfl⟩
        rw [ih (s + 1 - c.size) (by omega)] at hcs
        simp only [List.map_cons, List.sum_cons]
        omega
      · cases l with
        | nil => simp
        | cons c cs =>
          intro hsum
          have hc := c.size_pos
          simp only [List.map_cons, List.sum_cons] at hsum
          exact ⟨c.size, ⟨by omega, by omega⟩, c, rfl, cs,
            (ih (s + 1 - c.size) (by omega)).mpr (by omega), rfl⟩

/-- Finite set of marked ordered trees with `n` vertices and height at most `h`. -/
def treesOfSizeHeightLe (n h : ℕ) : Finset MarkedOrderedTree :=
  (treesOfSize n).filter (fun T ↦ T.height ≤ h)

/-- Membership in `treesOfSizeHeightLe n h`. -/
@[simp, grind =]
theorem mem_treesOfSizeHeightLe_iff {n h : ℕ} {T : MarkedOrderedTree} :
    T ∈ treesOfSizeHeightLe n h ↔ T.size = n ∧ T.height ≤ h := by
  simp [treesOfSizeHeightLe]

/-- Finite set of non-leaf marked ordered trees with `n` vertices and height at most `h`. -/
def nonLeafOfSizeHeightLe (n h : ℕ) : Finset NonLeafMarkedTree :=
  (nonLeafTreesOfSize n).filter (fun t ↦ t.height ≤ h)

/-- Membership in `nonLeafOfSizeHeightLe n h`. -/
@[simp, grind =]
theorem mem_nonLeafOfSizeHeightLe_iff {n h : ℕ} {t : NonLeafMarkedTree} :
    t ∈ nonLeafOfSizeHeightLe n h ↔ t.size = n ∧ t.height ≤ h := by
  simp [nonLeafOfSizeHeightLe]

/-- Finite set of forests of marked ordered trees with total vertex count `s` and all components
of height at most `h`. -/
def forestsOfSizeHeightLe (s h : ℕ) : Finset (List MarkedOrderedTree) :=
  (forestsOfSize s).filter (fun l ↦ ∀ c ∈ l, c.height ≤ h)

/-- Membership in `forestsOfSizeHeightLe s h`. -/
@[simp, grind =]
theorem mem_forestsOfSizeHeightLe_iff {s h : ℕ} {l : List MarkedOrderedTree} :
    l ∈ forestsOfSizeHeightLe s h ↔
      (l.map MarkedOrderedTree.size).sum = s ∧ ∀ c ∈ l, c.height ≤ h := by
  simp [forestsOfSizeHeightLe]

private lemma forestsOfSizeHeightLe_succ_eq (s h : ℕ) :
    forestsOfSizeHeightLe (s + 1) h =
      (Finset.Icc 1 (s + 1)).biUnion fun k ↦
        (treesOfSizeHeightLe k h).biUnion fun c ↦
          (forestsOfSizeHeightLe (s + 1 - k) h).image (c :: ·) := by
  ext l
  simp only [mem_forestsOfSizeHeightLe_iff, Finset.mem_biUnion, Finset.mem_Icc,
    mem_treesOfSizeHeightLe_iff, Finset.mem_image]
  constructor
  · cases l with
    | nil => simp
    | cons c cs =>
      rintro ⟨hsum, hle⟩
      have hc := c.size_pos
      simp only [List.map_cons, List.sum_cons] at hsum
      exact ⟨c.size, ⟨by omega, by omega⟩, c, ⟨rfl, hle c List.mem_cons_self⟩,
        cs, ⟨by omega, fun x hx ↦ hle x (List.mem_cons_of_mem c hx)⟩, rfl⟩
  · rintro ⟨k, hk, c, ⟨rfl, hc⟩, cs, ⟨hcs, hle⟩, rfl⟩
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact hc
      · exact hle x hxs

private lemma sum_forestsOfSizeHeightLe_succ {M : Type*} [AddCommMonoid M]
    (s h : ℕ) (f : List MarkedOrderedTree → M) :
    ∑ l ∈ forestsOfSizeHeightLe (s + 1) h, f l =
      ∑ k ∈ Finset.Icc 1 (s + 1),
        ∑ c ∈ treesOfSizeHeightLe k h,
          ∑ cs ∈ forestsOfSizeHeightLe (s + 1 - k) h, f (c :: cs) := by
  rw [forestsOfSizeHeightLe_succ_eq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact Finset.sum_image fun cs₁ _ cs₂ _ heq ↦ by cases heq; rfl
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      simp only [Finset.mem_image] at hl₁ hl₂
      obtain ⟨cs₁, _, rfl⟩ := hl₁
      obtain ⟨cs₂, _, heq⟩ := hl₂
      cases heq
      exact hne rfl
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_treesOfSizeHeightLe_iff] at hl₁ hl₂
    obtain ⟨c₁, ⟨rfl, _⟩, cs₁, _, rfl⟩ := hl₁
    obtain ⟨c₂, ⟨rfl, _⟩, cs₂, _, heq⟩ := hl₂
    cases heq
    exact hne rfl

private lemma treesOfSizeHeightLe_add_two_eq (m h : ℕ) :
    treesOfSizeHeightLe (m + 2) h =
      (nonLeafOfSizeHeightLe (m + 2) h).image MarkedOrderedTree.node := by
  ext T
  simp only [mem_treesOfSizeHeightLe_iff, Finset.mem_image, mem_nonLeafOfSizeHeightLe_iff]
  constructor
  · rintro ⟨hsz, hht⟩
    cases T with
    | leaf => simp at hsz
    | node t => exact ⟨t, ⟨hsz, hht⟩, rfl⟩
  · rintro ⟨t, ⟨hsz, hht⟩, rfl⟩
    exact ⟨hsz, hht⟩

private lemma nonLeafOfSizeHeightLe_add_two_succ_eq (m h : ℕ) :
    nonLeafOfSizeHeightLe (m + 2) (h + 1) =
      ((Finset.Icc 1 (m + 1)).biUnion fun k ↦
        (treesOfSizeHeightLe k h).biUnion fun head ↦
          (forestsOfSizeHeightLe (m + 1 - k) h).image (NonLeafMarkedTree.unmarked head)) ∪
      ((Finset.Icc 2 (m + 1)).biUnion fun k ↦
        (nonLeafOfSizeHeightLe k h).biUnion fun right ↦
          (forestsOfSizeHeightLe (m + 1 - k) h).image
            (fun left ↦ NonLeafMarkedTree.marked left right)) := by
  ext t
  simp only [mem_nonLeafOfSizeHeightLe_iff, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_Icc, mem_treesOfSizeHeightLe_iff, mem_forestsOfSizeHeightLe_iff, Finset.mem_image]
  cases t with
  | unmarked head tail =>
    rw [NonLeafMarkedTree.size_unmarked, height_unmarked_le_iff]
    constructor
    · rintro ⟨hsz, hhd, htl⟩
      have hh := head.size_pos
      exact Or.inl ⟨head.size, ⟨by omega, by omega⟩, head, ⟨rfl, hhd⟩,
        tail, ⟨by omega, htl⟩, rfl⟩
    · rintro (⟨k, hk, head', ⟨rfl, hhd⟩, tail', ⟨htl_sz, htl_ht⟩, heq⟩ |
        ⟨_, _, _, _, _, _, heq⟩) <;> cases heq
      exact ⟨by omega, hhd, htl_ht⟩
  | marked left right =>
    rw [NonLeafMarkedTree.size_marked, height_marked_le_iff]
    constructor
    · rintro ⟨hsz, hlf, hrt⟩
      have hr := right.two_le_size
      exact Or.inr ⟨right.size, ⟨by omega, by omega⟩, right, ⟨rfl, hrt⟩,
        left, ⟨by omega, hlf⟩, rfl⟩
    · rintro (⟨_, _, _, _, _, _, heq⟩ |
        ⟨k, hk, right', ⟨rfl, hrt⟩, left', ⟨hlf_sz, hlf_ht⟩, heq⟩) <;> cases heq
      exact ⟨by omega, hlf_ht, hrt⟩

private lemma sum_nonLeafOfSizeHeightLe_add_two_succ {M : Type*} [AddCommMonoid M]
    (m h : ℕ) (φ : NonLeafMarkedTree → M) :
    ∑ t ∈ nonLeafOfSizeHeightLe (m + 2) (h + 1), φ t =
      (∑ k ∈ Finset.Icc 1 (m + 1),
        ∑ head ∈ treesOfSizeHeightLe k h,
          ∑ tail ∈ forestsOfSizeHeightLe (m + 1 - k) h,
            φ (NonLeafMarkedTree.unmarked head tail)) +
      (∑ k ∈ Finset.Icc 2 (m + 1),
        ∑ right ∈ nonLeafOfSizeHeightLe k h,
          ∑ left ∈ forestsOfSizeHeightLe (m + 1 - k) h,
            φ (NonLeafMarkedTree.marked left right)) := by
  rw [nonLeafOfSizeHeightLe_add_two_succ_eq, Finset.sum_union]
  · congr 1
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun head _ ↦ ?_
          exact Finset.sum_image fun tl₁ _ tl₂ _ heq ↦ by cases heq; rfl
        · intro hd₁ _ hd₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          simp only [Finset.mem_image] at ht₁ ht₂
          obtain ⟨tl₁, _, rfl⟩ := ht₁
          obtain ⟨tl₂, _, heq⟩ := ht₂
          cases heq
          exact hne rfl
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_biUnion, Finset.mem_image, mem_treesOfSizeHeightLe_iff] at ht₁ ht₂
        obtain ⟨hd₁, ⟨rfl, _⟩, tl₁, _, rfl⟩ := ht₁
        obtain ⟨hd₂, ⟨rfl, _⟩, tl₂, _, heq⟩ := ht₂
        cases heq
        exact hne rfl
    · rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun right _ ↦ ?_
          exact Finset.sum_image fun lf₁ _ lf₂ _ heq ↦ by cases heq; rfl
        · intro rt₁ _ rt₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          simp only [Finset.mem_image] at ht₁ ht₂
          obtain ⟨lf₁, _, rfl⟩ := ht₁
          obtain ⟨lf₂, _, heq⟩ := ht₂
          cases heq
          exact hne rfl
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_biUnion, Finset.mem_image, mem_nonLeafOfSizeHeightLe_iff] at ht₁ ht₂
        obtain ⟨rt₁, ⟨rfl, _⟩, lf₁, _, rfl⟩ := ht₁
        obtain ⟨rt₂, ⟨rfl, _⟩, lf₂, _, heq⟩ := ht₂
        cases heq
        exact hne rfl
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_biUnion, Finset.mem_image]
    rintro t ⟨_, _, _, _, _, _, rfl⟩ ⟨_, _, _, _, _, _, heq⟩
    cases heq

end CombinatorialSlices

/-! ### Equivalence of Combinatorial and Formal Level Generating Series -/

section LevelSeriesBridge

/-- Combinatorial level generating series
$\sum_{n \ge 0} \bigl(\sum_{T \in \mathcal{T}_n, \, \mathrm{height}(T) \le h}
t^{\mathrm{levelCount}(T, h)}\bigr) z^n \in (R[t])\llbracket z \rrbracket$. -/
noncomputable def combLevelSeries (R : Type*) [CommRing R] (h : ℕ) : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ T ∈ treesOfSizeHeightLe n h, (Polynomial.X : R[X]) ^ T.levelCount h

private noncomputable def combNonLeafLevelSeries (R : Type*) [CommRing R] (h : ℕ) : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ t ∈ nonLeafOfSizeHeightLe n h, (Polynomial.X : R[X]) ^ t.levelCount h

private noncomputable def combForestSeries (R : Type*) [CommRing R] (h : ℕ) : R[X]⟦X⟧ :=
  PowerSeries.mk fun s ↦
    ∑ l ∈ forestsOfSizeHeightLe s h,
      (Polynomial.X : R[X]) ^ (l.map (fun c ↦ c.levelCount h)).sum

private lemma constantCoeff_combLevelSeries (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.constantCoeff (combLevelSeries R h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, combLevelSeries, PowerSeries.coeff_mk]
  have h0 : treesOfSizeHeightLe 0 h = ∅ := by simp [treesOfSizeHeightLe]
  rw [h0, Finset.sum_empty]

private lemma constantCoeff_combNonLeafLevelSeries (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.constantCoeff (combNonLeafLevelSeries R h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, combNonLeafLevelSeries, PowerSeries.coeff_mk]
  have h0 : nonLeafOfSizeHeightLe 0 h = ∅ := by simp [nonLeafOfSizeHeightLe]
  rw [h0, Finset.sum_empty]

private lemma coeff_one_combNonLeafLevelSeries (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.coeff 1 (combNonLeafLevelSeries R h) = 0 := by
  rw [combNonLeafLevelSeries, PowerSeries.coeff_mk]
  have h1 : nonLeafOfSizeHeightLe 1 h = ∅ := by simp [nonLeafOfSizeHeightLe]
  rw [h1, Finset.sum_empty]

private lemma combForestSeries_eq (R : Type*) [CommRing R] (h : ℕ) :
    combForestSeries R h = 1 + combLevelSeries R h * combForestSeries R h := by
  refine PowerSeries.ext fun s ↦ ?_
  rcases s with _ | s
  · have h0 : forestsOfSizeHeightLe 0 h = {[]} := by
      ext l
      simp only [mem_forestsOfSizeHeightLe_iff, Finset.mem_singleton]
      cases l with
      | nil => simp
      | cons c cs =>
        have := c.size_pos
        simp only [List.map_cons, List.sum_cons, reduceCtorEq, iff_false, not_and]
        omega
    rw [combForestSeries, PowerSeries.coeff_mk, h0, Finset.sum_singleton]
    simp [constantCoeff_combLevelSeries R h]
  · rw [map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero s)),
      zero_add, coeff_succ_mul_of_constantCoeff_zero (constantCoeff_combLevelSeries R h),
      combForestSeries, PowerSeries.coeff_mk, sum_forestsOfSizeHeightLe_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc1 : PowerSeries.coeff k (combLevelSeries R h) =
        ∑ T ∈ treesOfSizeHeightLe k h, (Polynomial.X : R[X]) ^ T.levelCount h := by
      rw [combLevelSeries, PowerSeries.coeff_mk]
    rw [hc1, PowerSeries.coeff_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cs _ ↦ ?_
    simp only [List.map_cons, List.sum_cons, pow_add]

private lemma one_sub_combLevelSeries_mul_combForestSeries (R : Type*) [CommRing R] (h : ℕ) :
    (1 - combLevelSeries R h) * combForestSeries R h = 1 := by
  have hF := combForestSeries_eq R h
  linear_combination hF

private lemma combLevelSeries_one_eq (R : Type*) [CommRing R] :
    combLevelSeries R 1 = bivariateLevelSeries R 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [combLevelSeries, PowerSeries.coeff_mk, bivariateLevelSeries_one]
  rcases n with _ | _ | n
  · have h0 : treesOfSizeHeightLe 0 1 = ∅ := by simp [treesOfSizeHeightLe]
    rw [h0, Finset.sum_empty]
    simp
  · have h1 : treesOfSizeHeightLe 1 1 = {.leaf} := by
      ext T
      simp only [mem_treesOfSizeHeightLe_iff, Finset.mem_singleton]
      cases T with
      | leaf => simp
      | node t =>
        have := t.two_le_height
        simp only [MarkedOrderedTree.height_node, reduceCtorEq, iff_false, not_and]
        omega
    rw [h1, Finset.sum_singleton, MarkedOrderedTree.levelCount_one, pow_one]
    simp
  · have h2 : treesOfSizeHeightLe (n + 2) 1 = ∅ := by
      ext T
      simp only [mem_treesOfSizeHeightLe_iff, Finset.notMem_empty, iff_false, not_and]
      intro hsz hht
      cases T with
      | leaf => simp at hsz
      | node t =>
        have := t.two_le_height
        rw [MarkedOrderedTree.height_node] at hht
        omega
    rw [h2, Finset.sum_empty]
    simp

private lemma combNonLeafLevelSeries_one_eq (R : Type*) [CommRing R] :
    combNonLeafLevelSeries R 1 = 0 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [combNonLeafLevelSeries, PowerSeries.coeff_mk, map_zero]
  have hn : nonLeafOfSizeHeightLe n 1 = ∅ := by
    ext t
    have := t.two_le_height
    simp only [mem_nonLeafOfSizeHeightLe_iff, Finset.notMem_empty, iff_false, not_and]
    omega
  rw [hn, Finset.sum_empty]

private lemma combNonLeafLevelSeries_eq_sub_X (R : Type*) [CommRing R] {h : ℕ} (hh : 2 ≤ h) :
    combNonLeafLevelSeries R h = combLevelSeries R h - PowerSeries.X := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | m
  · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_combNonLeafLevelSeries,
      constantCoeff_combLevelSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_X, sub_zero]
  · have h1 : treesOfSizeHeightLe 1 h = {.leaf} := by
      ext T
      simp only [mem_treesOfSizeHeightLe_iff, Finset.mem_singleton]
      cases T with
      | leaf => simp; omega
      | node t =>
        have := t.two_le_size
        simp only [MarkedOrderedTree.size_node, reduceCtorEq, iff_false, not_and]
        omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
    rw [map_sub, coeff_one_combNonLeafLevelSeries, combLevelSeries, PowerSeries.coeff_mk, h1,
      Finset.sum_singleton, MarkedOrderedTree.levelCount_leaf_add_two, pow_zero,
      PowerSeries.coeff_X, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), sub_self]
  · rw [map_sub, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), sub_zero,
      combNonLeafLevelSeries, PowerSeries.coeff_mk, combLevelSeries, PowerSeries.coeff_mk,
      treesOfSizeHeightLe_add_two_eq, Finset.sum_image (fun a _ b _ heq ↦ by cases heq; rfl)]
    rfl

private lemma combLevelSeries_succ_eq (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    combLevelSeries R (h + 1) =
      PowerSeries.X +
        PowerSeries.X * (combLevelSeries R h + combNonLeafLevelSeries R h) *
          combForestSeries R h := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hh
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | m
  · simp [constantCoeff_combLevelSeries]
  · have h1 : treesOfSizeHeightLe 1 (j + 1 + 1) = {.leaf} := by
      ext T
      simp only [mem_treesOfSizeHeightLe_iff, Finset.mem_singleton]
      cases T with
      | leaf => simp
      | node t =>
        have := t.two_le_size
        simp only [MarkedOrderedTree.size_node, reduceCtorEq, iff_false, not_and]
        omega
    rw [map_add, PowerSeries.coeff_X, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_add,
      constantCoeff_combLevelSeries, constantCoeff_combNonLeafLevelSeries, add_zero, zero_mul,
      add_zero, combLevelSeries, PowerSeries.coeff_mk, h1, Finset.sum_singleton,
      MarkedOrderedTree.levelCount_leaf_add_two, pow_zero]
  · rw [map_add, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), zero_add, mul_assoc,
      PowerSeries.coeff_succ_X_mul, add_mul, map_add,
      coeff_succ_mul_of_constantCoeff_zero (constantCoeff_combLevelSeries R (j + 1)),
      coeff_succ_mul_of_coeff_zero_one (constantCoeff_combNonLeafLevelSeries R (j + 1))
        (coeff_one_combNonLeafLevelSeries R (j + 1)),
      combLevelSeries, PowerSeries.coeff_mk, treesOfSizeHeightLe_add_two_eq,
      Finset.sum_image (fun a _ b _ heq ↦ by cases heq; rfl)]
    simp only [MarkedOrderedTree.levelCount_node]
    rw [sum_nonLeafOfSizeHeightLe_add_two_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [combLevelSeries, PowerSeries.coeff_mk, combForestSeries, PowerSeries.coeff_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun head _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ ↦ ?_
      rw [NonLeafMarkedTree.levelCount_unmarked_add_two, pow_add]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [combNonLeafLevelSeries, PowerSeries.coeff_mk, combForestSeries, PowerSeries.coeff_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun right _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun left _ ↦ ?_
      rw [NonLeafMarkedTree.levelCount_marked_add_two, pow_add, mul_comm]

/-- Combinatorial identity for $p_h(z, t)$: for every $h \ge 1$, `bivariateLevelSeries R h`
equals `combLevelSeries R h`. -/
theorem combLevelSeries_eq_bivariateLevelSeries (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    combLevelSeries R h = bivariateLevelSeries R h := by
  refine eq_bivariateLevelSeries_of_rec (P := combLevelSeries R) ?_ ?_ ?_ hh
  · rw [combLevelSeries_one_eq, bivariateLevelSeries_one]
  · have h2 := combLevelSeries_succ_eq R (h := 1) le_rfl
    have hinv := inverse_eq_of_mul_eq_one_trees (one_sub_combLevelSeries_mul_combForestSeries R 1)
    rw [combLevelSeries_one_eq, combNonLeafLevelSeries_one_eq, add_zero, bivariateLevelSeries_one]
      at h2
    rw [combLevelSeries_one_eq, bivariateLevelSeries_one] at hinv
    rw [h2, ← hinv]
    have hu : (1 - PowerSeries.C Polynomial.X * PowerSeries.X : R[X]⟦X⟧) *
        Ring.inverse (1 - PowerSeries.C Polynomial.X * PowerSeries.X) = 1 := by
      have h1 : (1 - PowerSeries.C Polynomial.X * PowerSeries.X : R[X]⟦X⟧) *
          combForestSeries R 1 = 1 := by
        simpa [combLevelSeries_one_eq, bivariateLevelSeries_one] using
          one_sub_combLevelSeries_mul_combForestSeries R 1
      rwa [hinv]
    calc
      PowerSeries.X + PowerSeries.X * (PowerSeries.C Polynomial.X * PowerSeries.X) *
          Ring.inverse (1 - PowerSeries.C Polynomial.X * PowerSeries.X)
          = PowerSeries.X * (((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) *
              Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X)) +
              PowerSeries.X * (PowerSeries.C Polynomial.X * PowerSeries.X) *
                Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) := by
            rw [hu, mul_one]
      _ = PowerSeries.X *
            Ring.inverse ((1 : R[X]⟦X⟧) - PowerSeries.C Polynomial.X * PowerSeries.X) := by
            ring
  · intro k hk
    have hk1 : 1 ≤ k := by omega
    have hs := combLevelSeries_succ_eq R hk1
    have hinv := inverse_eq_of_mul_eq_one_trees (one_sub_combLevelSeries_mul_combForestSeries R k)
    have hu : (1 - combLevelSeries R k) * Ring.inverse (1 - combLevelSeries R k) = 1 := by
      have h1 := one_sub_combLevelSeries_mul_combForestSeries R k
      rwa [hinv]
    rw [combNonLeafLevelSeries_eq_sub_X R hk, ← hinv] at hs
    rw [hs]
    calc
      PowerSeries.X +
          PowerSeries.X * (combLevelSeries R k + (combLevelSeries R k - PowerSeries.X)) *
            Ring.inverse (1 - combLevelSeries R k)
          = PowerSeries.X * ((1 - combLevelSeries R k) *
              Ring.inverse (1 - combLevelSeries R k)) +
              PowerSeries.X * (combLevelSeries R k + (combLevelSeries R k - PowerSeries.X)) *
                Ring.inverse (1 - combLevelSeries R k) := by
            rw [hu, mul_one]
      _ = -PowerSeries.X * ((1 - combLevelSeries R k) *
              Ring.inverse (1 - combLevelSeries R k)) +
              PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - combLevelSeries R k) := by
            ring
      _ = -PowerSeries.X +
            PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - combLevelSeries R k) := by
            rw [hu, mul_one]

end LevelSeriesBridge

/-! ### Exact Combinatorial Enumeration for $A_h(z)$, $A(z)$, $G(z, t)$, and $G_t(z, 1)$ -/

section EnumerationBridge

/-- For every $h \ge 1$ and $n \in \mathbb{N}$, $[z^n] A_h(z)$ is the number of marked ordered
trees with $n$ nodes and height at most $h$. -/
theorem coeff_heightBoundedSeries_eq_card (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    PowerSeries.coeff n (heightBoundedSeries R h) = ((treesOfSizeHeightLe n h).card : R) := by
  rw [← evalTRingHom_one_bivariateLevelSeries R hh, ← combLevelSeries_eq_bivariateLevelSeries R hh,
    evalTRingHom_def, PowerSeries.coeff_map, combLevelSeries, PowerSeries.coeff_mk, map_sum]
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- For every $n \ge 1$, $[z^n] A(z)$ is the number of marked ordered trees with $n$ nodes. -/
theorem coeff_univariateTreeSeries_eq_card (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (univariateTreeSeries R) = ((treesOfSize n).card : R) := by
  have hdvd := X_pow_succ_dvd_univariateTreeSeries_sub_heightBoundedSeries R hn
  have hcoeff : PowerSeries.coeff n (univariateTreeSeries R) =
      PowerSeries.coeff n (heightBoundedSeries R n) :=
    sub_eq_zero.mp ((PowerSeries.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n))
  rw [hcoeff, coeff_heightBoundedSeries_eq_card R hn n]
  have hfilt : treesOfSizeHeightLe n n = treesOfSize n := by
    rw [treesOfSizeHeightLe, Finset.filter_eq_self]
    intro T hT
    rw [mem_treesOfSize_iff] at hT
    exact hT ▸ T.height_le_size
  rw [hfilt]

/-- For every $n \in \mathbb{N}$, $[z^{n+1}] A(z)$ equals the number of skew Dyck paths of
semilength $n$ (`Combinatorics.SkewDyckPath`). -/
theorem coeff_succ_univariateTreeSeries_eq_card_skewDyckPath (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (univariateTreeSeries R) =
      (Fintype.card {p : SkewDyckPath // p.semilength = n} : R) := by
  rw [coeff_univariateTreeSeries_eq_card R (Nat.succ_pos n), card_subtype_skewSemilength_eq]

private lemma coeff_deepestLevelIncrement_eq_sum (R : Type*) [CommRing R]
    {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    PowerSeries.coeff n (deepestLevelIncrement R h) =
      ∑ T ∈ (treesOfSize n).filter (fun T ↦ T.height = h + 1),
        (Polynomial.X : R[X]) ^ T.deepestNodes := by
  have h1 : 1 ≤ h + 1 := by omega
  rw [deepestLevelIncrement_def, map_sub, liftSeriesRingHom_def, PowerSeries.coeff_map,
    evalTRingHom_def, PowerSeries.coeff_map, ← combLevelSeries_eq_bivariateLevelSeries R h1,
    combLevelSeries, PowerSeries.coeff_mk, map_sum, Polynomial.coe_evalRingHom]
  have hsub :
      (∑ x ∈ treesOfSizeHeightLe n (h + 1), (Polynomial.X : R[X]) ^ x.levelCount (h + 1)) -
        Polynomial.C
          (∑ x ∈ treesOfSizeHeightLe n (h + 1),
            Polynomial.eval 0 ((Polynomial.X : R[X]) ^ x.levelCount (h + 1))) =
      ∑ T ∈ treesOfSizeHeightLe n (h + 1),
        ((Polynomial.X : R[X]) ^ T.levelCount (h + 1) -
          Polynomial.C (Polynomial.eval 0 ((Polynomial.X : R[X]) ^ T.levelCount (h + 1)))) := by
    rw [map_sum, Finset.sum_sub_distrib]
  change (∑ x ∈ treesOfSizeHeightLe n (h + 1), (Polynomial.X : R[X]) ^ x.levelCount (h + 1)) -
      Polynomial.C
        (∑ x ∈ treesOfSizeHeightLe n (h + 1),
          Polynomial.eval 0 ((Polynomial.X : R[X]) ^ x.levelCount (h + 1))) = _
  rw [hsub]
  have hsub_eq : ∀ T ∈ treesOfSizeHeightLe n (h + 1),
      (Polynomial.X : R[X]) ^ T.levelCount (h + 1) -
        Polynomial.C (Polynomial.eval 0 ((Polynomial.X : R[X]) ^ T.levelCount (h + 1))) =
      if T.height = h + 1 then (Polynomial.X : R[X]) ^ T.deepestNodes else 0 := by
    intro T hT
    rw [mem_treesOfSizeHeightLe_iff] at hT
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rcases Nat.eq_or_lt_of_le hT.2 with hht | hht
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hht hne), MarkedOrderedTree.deepestNodes_def, hht]
      have hpos : 0 < T.levelCount (h + 1) :=
        T.levelCount_pos_of_pos_of_le_height (by omega) (by omega)
      rw [zero_pow hpos.ne', map_zero, sub_zero]
    · have hne : T.height ≠ h + 1 := by omega
      have hzero : T.levelCount (h + 1) = 0 := T.levelCount_eq_zero_of_height_lt hht
      rw [ite_eq_right_iff.mpr (fun h_eq ↦ absurd h_eq hne), hzero, pow_zero, pow_zero, map_one,
        sub_self]
  rw [Finset.sum_congr rfl hsub_eq, ← Finset.sum_filter]
  congr 1
  ext T
  simp only [Finset.mem_filter, mem_treesOfSizeHeightLe_iff, mem_treesOfSize_iff]
  exact ⟨fun ⟨⟨hs, _⟩, hh⟩ ↦ ⟨hs, hh⟩, fun ⟨hs, hh⟩ ↦ ⟨⟨hs, hh.le⟩, hh⟩⟩

/-- Combinatorial coefficient formula for $G(z, t)$: for every $n \in \mathbb{N}$,
$[z^n] G(z, t) = \sum_{T \in \mathcal{T}_n} t^{\mathrm{deepestNodes}(T)}$
(with empty sum `0` when $n = 0$). -/
theorem coeff_bivariateDeepestSeries_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (bivariateDeepestSeries R) =
      ∑ T ∈ treesOfSize n, (Polynomial.X : R[X]) ^ T.deepestNodes := by
  rw [bivariateDeepestSeries_def, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp
  · have hsum :
        ∑ h ∈ Finset.Ico 1 (n + 1 + 1), PowerSeries.coeff (n + 1) (deepestLevelIncrement R h) =
          ∑ h ∈ Finset.Ico 2 (n + 1 + 1),
            ∑ T ∈ (treesOfSize (n + 1)).filter (fun T ↦ T.height = h),
              (Polynomial.X : R[X]) ^ T.deepestNodes := by
      have hbij : Finset.Ico 2 (n + 1 + 1) = (Finset.Ico 1 (n + 1)).image (· + 1) := by
        ext h
        simp only [Finset.mem_Ico, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h - 1, ⟨by omega, by omega⟩, by omega⟩,
          fun ⟨a, ⟨h1, h2⟩, h_eq⟩ ↦ ⟨by omega, by omega⟩⟩
      have hsplit : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext h
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have htop : PowerSeries.coeff (n + 1) (deepestLevelIncrement R (n + 1)) = 0 := by
        rw [coeff_deepestLevelIncrement_eq_sum R (Nat.succ_pos n)]
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        rw [Finset.mem_filter, mem_treesOfSize_iff] at hT
        have hle := T.height_le_size
        omega
      rw [hsplit, Finset.sum_insert (by simp), htop, zero_add, hbij,
        Finset.sum_image (fun a _ b _ heq ↦ by omega)]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      exact coeff_deepestLevelIncrement_eq_sum R (Finset.mem_Ico.mp hh).1 (n + 1)
    have h1 : (if n + 1 = 1 then (Polynomial.X : R[X]) else 0) =
        ∑ T ∈ (treesOfSize (n + 1)).filter (fun T ↦ T.height = 1),
          (Polynomial.X : R[X]) ^ T.deepestNodes := by
      rcases n with _ | m
      · have hfilt : (treesOfSize 1).filter (fun T ↦ T.height = 1) = {.leaf} := by
          ext T
          simp only [Finset.mem_filter, mem_treesOfSize_iff, Finset.mem_singleton]
          cases T with
          | leaf => simp
          | node t =>
            have := t.two_le_size
            simp only [MarkedOrderedTree.size_node, reduceCtorEq, iff_false, not_and]
            omega
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), hfilt, Finset.sum_singleton,
          MarkedOrderedTree.deepestNodes_leaf, pow_one]
      · have hfilt : (treesOfSize (m + 2)).filter (fun T ↦ T.height = 1) = ∅ := by
          ext T
          simp only [Finset.mem_filter, mem_treesOfSize_iff, Finset.notMem_empty, iff_false,
            not_and]
          intro hsz hht
          cases T with
          | leaf => simp at hsz
          | node t =>
            have := t.two_le_height
            rw [MarkedOrderedTree.height_node] at hht
            omega
        rw [ite_eq_right_iff.mpr (fun h_eq ↦ by omega), hfilt, Finset.sum_empty]
    have hbot :
        ∑ h ∈ Finset.Ico 1 (n + 1 + 1),
          ∑ T ∈ (treesOfSize (n + 1)).filter (fun T ↦ T.height = h),
            (Polynomial.X : R[X]) ^ T.deepestNodes =
        (∑ T ∈ (treesOfSize (n + 1)).filter (fun T ↦ T.height = 1),
            (Polynomial.X : R[X]) ^ T.deepestNodes) +
          ∑ h ∈ Finset.Ico 2 (n + 1 + 1),
            ∑ T ∈ (treesOfSize (n + 1)).filter (fun T ↦ T.height = h),
              (Polynomial.X : R[X]) ^ T.deepestNodes :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1 + 1) _
    rw [hsum, h1, ← hbot]
    have hfib := Finset.sum_fiberwise_of_maps_to (g := MarkedOrderedTree.height)
      (s := treesOfSize (n + 1)) (t := Finset.Ico 1 (n + 1 + 1))
      (fun T hT ↦ by
        rw [mem_treesOfSize_iff] at hT
        rw [Finset.mem_Ico]
        have hle := T.height_le_size
        rw [hT] at hle
        exact ⟨T.height_pos, Nat.lt_succ_of_le hle⟩)
      (fun T : MarkedOrderedTree ↦ (Polynomial.X : R[X]) ^ T.deepestNodes)
    simpa only [Finset.filter_eq'] using hfib

/-- For all $n, i \in \mathbb{N}$, the coefficient $[t^i] [z^n] G(z, t)$ equals the number of
marked ordered trees with $n$ nodes and $i$ deepest nodes. -/
theorem coeff_t_coeff_z_bivariateDeepestSeries_eq_card (R : Type*) [CommRing R] (n i : ℕ) :
    (PowerSeries.coeff n (bivariateDeepestSeries R)).coeff i =
      (((treesOfSize n).filter (fun T ↦ T.deepestNodes = i)).card : R) := by
  rw [coeff_bivariateDeepestSeries_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Total deepest-node count formula: for every $n \in \mathbb{N}$,
$[z^n] \left.\frac{\partial}{\partial t} G(z, t)\right|_{t=1}
= \sum_{T \in \mathcal{T}_n} \mathrm{deepestNodes}(T)$. -/
theorem coeff_evalTRingHom_one_partialDerivT_eq_sum_deepestNodes (R : Type*) [CommRing R]
    (n : ℕ) :
    PowerSeries.coeff n (evalTRingHom 1 (partialDerivT R (bivariateDeepestSeries R))) =
      ∑ T ∈ treesOfSize n, (T.deepestNodes : R) := by
  rw [evalTRingHom_def, PowerSeries.coeff_map, coeff_partialDerivT,
    coeff_bivariateDeepestSeries_eq_sum, Polynomial.derivative_sum, map_sum,
    Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    MarkedOrderedTree.deepestNodes_def]

/-- Average number of deepest nodes across all marked ordered trees of vertex count `n`. -/
noncomputable def avgDeepestNodes (n : ℕ) : ℝ :=
  (∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) / ((treesOfSize n).card : ℝ)

/-- Unfolding formula for `avgDeepestNodes`. -/
theorem avgDeepestNodes_def (n : ℕ) :
    avgDeepestNodes n =
      (∑ T ∈ treesOfSize n, (T.deepestNodes : ℝ)) / ((treesOfSize n).card : ℝ) :=
  rfl

end EnumerationBridge

/-! ### Low-Order Series Checks and Size-4 Classification -/

section LowOrderChecks

private lemma sum_X_pow_eq_of_le_four {S : Finset MarkedOrderedTree} {f : MarkedOrderedTree → ℕ}
    {p : ℚ[X]}
    (hbd : ∀ T ∈ S, f T ≤ 4)
    (hc0 : ((S.filter (fun T ↦ f T = 0)).card : ℚ) = p.coeff 0)
    (hc1 : ((S.filter (fun T ↦ f T = 1)).card : ℚ) = p.coeff 1)
    (hc2 : ((S.filter (fun T ↦ f T = 2)).card : ℚ) = p.coeff 2)
    (hc3 : ((S.filter (fun T ↦ f T = 3)).card : ℚ) = p.coeff 3)
    (hc4 : ((S.filter (fun T ↦ f T = 4)).card : ℚ) = p.coeff 4)
    (hhi : ∀ i : ℕ, 4 < i → p.coeff i = 0) :
    (∑ T ∈ S, (Polynomial.X : ℚ[X]) ^ f T) = p := by
  ext i
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  have hrew : (∑ T ∈ S, if i = f T then (1 : ℚ) else 0) =
      (((S.filter (fun T ↦ f T = i)).card : ℕ) : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [hrew]
  rcases Nat.lt_or_ge i 5 with hi | hi
  · match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | 2 => exact hc2
    | 3 => exact hc3
    | 4 => exact hc4
  · have hzero : S.filter (fun T ↦ f T = i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hEq
      have := hbd T hT
      omega
    rw [hzero, Finset.card_empty, Nat.cast_zero, (hhi i (by omega)).symm]

/-- Exact low-order polynomials $[z^n] G(z, t)$ for $n = 0, \dots, 4$:
$0, \, t, \, t, \, 2t + t^2, \, 7t + 2t^2 + t^3$. -/
theorem coeff_bivariateDeepestSeries_rat_small :
    PowerSeries.coeff 0 (bivariateDeepestSeries ℚ) = 0 ∧
    PowerSeries.coeff 1 (bivariateDeepestSeries ℚ) = Polynomial.X ∧
    PowerSeries.coeff 2 (bivariateDeepestSeries ℚ) = Polynomial.X ∧
    PowerSeries.coeff 3 (bivariateDeepestSeries ℚ) = 2 * Polynomial.X + Polynomial.X ^ 2 ∧
    PowerSeries.coeff 4 (bivariateDeepestSeries ℚ) =
      7 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  simp only [coeff_bivariateDeepestSeries_eq_sum]
  have hbd0 : ∀ T ∈ treesOfSize 0, T.deepestNodes ≤ 4 := by decide
  have hbd1 : ∀ T ∈ treesOfSize 1, T.deepestNodes ≤ 4 := by decide
  have hbd2 : ∀ T ∈ treesOfSize 2, T.deepestNodes ≤ 4 := by decide
  have hbd3 : ∀ T ∈ treesOfSize 3, T.deepestNodes ≤ 4 := by decide
  have hbd4 : ∀ T ∈ treesOfSize 4, T.deepestNodes ≤ 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine sum_X_pow_eq_of_le_four hbd0
      (by
        rw [show ((treesOfSize 0).filter (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]
        simp)
      (by
        rw [show ((treesOfSize 0).filter (fun T ↦ T.deepestNodes = 1)).card = 0 by decide]
        simp)
      (by
        rw [show ((treesOfSize 0).filter (fun T ↦ T.deepestNodes = 2)).card = 0 by decide]
        simp)
      (by
        rw [show ((treesOfSize 0).filter (fun T ↦ T.deepestNodes = 3)).card = 0 by decide]
        simp)
      (by
        rw [show ((treesOfSize 0).filter (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        simp)
      (fun i _ ↦ by simp)
  · refine sum_X_pow_eq_of_le_four hbd1
      (by rw [show ((treesOfSize 1).filter (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]; simp)
      (by rw [show ((treesOfSize 1).filter (fun T ↦ T.deepestNodes = 1)).card = 1 by decide]; simp)
      (by
        rw [show ((treesOfSize 1).filter (fun T ↦ T.deepestNodes = 2)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show ((treesOfSize 1).filter (fun T ↦ T.deepestNodes = 3)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show ((treesOfSize 1).filter (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (fun i hi ↦ by simp [Polynomial.coeff_X]; omega)
  · refine sum_X_pow_eq_of_le_four hbd2
      (by rw [show ((treesOfSize 2).filter (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]; simp)
      (by rw [show ((treesOfSize 2).filter (fun T ↦ T.deepestNodes = 1)).card = 1 by decide]; simp)
      (by
        rw [show ((treesOfSize 2).filter (fun T ↦ T.deepestNodes = 2)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show ((treesOfSize 2).filter (fun T ↦ T.deepestNodes = 3)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show ((treesOfSize 2).filter (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (fun i hi ↦ by simp [Polynomial.coeff_X]; omega)
  · refine sum_X_pow_eq_of_le_four hbd3
      (by rw [show ((treesOfSize 3).filter (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]; simp)
      (by
        rw [show ((treesOfSize 3).filter (fun T ↦ T.deepestNodes = 1)).card = 2 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSize 3).filter (fun T ↦ T.deepestNodes = 2)).card = 1 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSize 3).filter (fun T ↦ T.deepestNodes = 3)).card = 0 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSize 3).filter (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (fun i hi ↦ by
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        split_ifs <;> simp <;> omega)
  · refine sum_X_pow_eq_of_le_four hbd4
      (by rw [show ((treesOfSize 4).filter (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]; simp)
      (by
        rw [show ((treesOfSize 4).filter (fun T ↦ T.deepestNodes = 1)).card = 7 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSize 4).filter (fun T ↦ T.deepestNodes = 2)).card = 2 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSize 4).filter (fun T ↦ T.deepestNodes = 3)).card = 1 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSize 4).filter (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (fun i hi ↦ by
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        split_ifs <;> simp <;> omega)

/-- Exact low-order coefficients $[z^n] \left.\frac{\partial}{\partial t} G(z, t)\right|_{t=1}$
for $n = 0, \dots, 4$: $0, 1, 1, 4, 14$. -/
theorem coeff_evalTRingHom_one_partialDerivT_rat_small :
    PowerSeries.coeff 0 (evalTRingHom 1 (partialDerivT ℚ (bivariateDeepestSeries ℚ))) = 0 ∧
    PowerSeries.coeff 1 (evalTRingHom 1 (partialDerivT ℚ (bivariateDeepestSeries ℚ))) = 1 ∧
    PowerSeries.coeff 2 (evalTRingHom 1 (partialDerivT ℚ (bivariateDeepestSeries ℚ))) = 1 ∧
    PowerSeries.coeff 3 (evalTRingHom 1 (partialDerivT ℚ (bivariateDeepestSeries ℚ))) = 4 ∧
    PowerSeries.coeff 4 (evalTRingHom 1 (partialDerivT ℚ (bivariateDeepestSeries ℚ))) = 14 := by
  simp only [coeff_evalTRingHom_one_partialDerivT_eq_sum_deepestNodes, ← Nat.cast_sum]
  have h0 : (∑ T ∈ treesOfSize 0, T.deepestNodes) = 0 := by decide
  have h1 : (∑ T ∈ treesOfSize 1, T.deepestNodes) = 1 := by decide
  have h2 : (∑ T ∈ treesOfSize 2, T.deepestNodes) = 1 := by decide
  have h3 : (∑ T ∈ treesOfSize 3, T.deepestNodes) = 4 := by decide
  have h4 : (∑ T ∈ treesOfSize 4, T.deepestNodes) = 14 := by decide
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Classification of all 10 marked ordered trees of size 4 by height and deepest nodes:
1 tree of height `≤ 2` (with 3 deepest nodes), 5 trees of height `3` (3 with 1 deepest node and
2 with 2 deepest nodes), and 4 trees of height `4` (all 4 with 1 deepest node), giving average
deepest-node count `14 / 10 = 7 / 5`. -/
theorem size_four_height_deepest_classification :
    (treesOfSizeHeightLe 4 2).card = 1 ∧
    (∑ T ∈ treesOfSizeHeightLe 4 2, (Polynomial.X : ℚ[X]) ^ T.levelCount 2) = Polynomial.X ^ 3 ∧
    ((treesOfSize 4).filter (fun T ↦ T.height = 3)).card = 5 ∧
    (∑ T ∈ (treesOfSize 4).filter (fun T ↦ T.height = 3),
      (Polynomial.X : ℚ[X]) ^ T.deepestNodes) = 3 * Polynomial.X + 2 * Polynomial.X ^ 2 ∧
    ((treesOfSize 4).filter (fun T ↦ T.height = 4)).card = 4 ∧
    (∑ T ∈ (treesOfSize 4).filter (fun T ↦ T.height = 4),
      (Polynomial.X : ℚ[X]) ^ T.deepestNodes) = 4 * Polynomial.X ∧
    avgDeepestNodes 4 = 7 / 5 := by
  have hbd2 : ∀ T ∈ treesOfSizeHeightLe 4 2, T.levelCount 2 ≤ 4 := by decide
  have hbd3 : ∀ T ∈ (treesOfSize 4).filter (fun T ↦ T.height = 3), T.deepestNodes ≤ 4 := by decide
  have hbd4 : ∀ T ∈ (treesOfSize 4).filter (fun T ↦ T.height = 4), T.deepestNodes ≤ 4 := by decide
  refine ⟨by decide, ?_, by decide, ?_, by decide, ?_, ?_⟩
  · refine sum_X_pow_eq_of_le_four hbd2
      (by
        rw [show ((treesOfSizeHeightLe 4 2).filter (fun T ↦ T.levelCount 2 = 0)).card = 0 by
          decide]
        norm_num [Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSizeHeightLe 4 2).filter (fun T ↦ T.levelCount 2 = 1)).card = 0 by
          decide]
        norm_num [Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSizeHeightLe 4 2).filter (fun T ↦ T.levelCount 2 = 2)).card = 0 by
          decide]
        norm_num [Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSizeHeightLe 4 2).filter (fun T ↦ T.levelCount 2 = 3)).card = 1 by
          decide]
        norm_num [Polynomial.coeff_X_pow])
      (by
        rw [show ((treesOfSizeHeightLe 4 2).filter (fun T ↦ T.levelCount 2 = 4)).card = 0 by
          decide]
        norm_num [Polynomial.coeff_X_pow])
      (fun i hi ↦ by simp [Polynomial.coeff_X_pow]; omega)
  · refine sum_X_pow_eq_of_le_four hbd3
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 3)).filter
          (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]
        simp)
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 3)).filter
          (fun T ↦ T.deepestNodes = 1)).card = 3 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 3)).filter
          (fun T ↦ T.deepestNodes = 2)).card = 2 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 3)).filter
          (fun T ↦ T.deepestNodes = 3)).card = 0 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 3)).filter
          (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow])
      (fun i hi ↦ by
        simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        split_ifs <;> simp <;> omega)
  · refine sum_X_pow_eq_of_le_four hbd4
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 4)).filter
          (fun T ↦ T.deepestNodes = 0)).card = 0 by decide]
        simp)
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 4)).filter
          (fun T ↦ T.deepestNodes = 1)).card = 4 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 4)).filter
          (fun T ↦ T.deepestNodes = 2)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 4)).filter
          (fun T ↦ T.deepestNodes = 3)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (by
        rw [show (((treesOfSize 4).filter (fun T ↦ T.height = 4)).filter
          (fun T ↦ T.deepestNodes = 4)).card = 0 by decide]
        norm_num [Polynomial.coeff_X])
      (fun i hi ↦ by
        simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
        split_ifs with h
        · exfalso; omega
        · simp)
  · rw [avgDeepestNodes_def]
    have hsum : (∑ T ∈ treesOfSize 4, (T.deepestNodes : ℝ)) = 14 := by
      exact_mod_cast sum_deepestNodes_treesOfSize_four
    have hcard : ((treesOfSize 4).card : ℝ) = 10 := by
      exact_mod_cast card_treesOfSize_four
    rw [hsum, hcard]
    norm_num

end LowOrderChecks

end Papers.arxiv_2202_05455
