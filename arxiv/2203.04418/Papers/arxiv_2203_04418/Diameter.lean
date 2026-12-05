module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04418.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diameter of Preference Spaces

Exact top-difference diameter formulas for linear orders (`(\ref{di1})`) and total preorders
(`Theorem 4.1`, `(\ref{di2})`), lower bounds for the spaces of preorders and acyclic orders,
ordered Bell / Stirling enumeration of total preorders, and verification of Table 1 for
`2 ≤ n ≤ 10` from Section 4 of Nishimura and Ok (`arXiv:2203.04418`), under standard Lean
axioms.

## Main declarations

- `topDiffDiam_linearOrdersSet`: diameter of `linearOrdersSet X` (equation `(\ref{di1})`)
- `theorem_4_1`: diameter of `totalPreordersSet X` (Theorem 4.1, equation `(\ref{di2})`)
- `topDiffDiam_totalPreordersSet_le_preordersSet`, `topDiffDiam_preordersSet_le_univ`
- `lowerBound_diam_preordersSet`, `lowerBound_diam_acyclicOrders`
- `card_totalPreordersSet`, `card_linearOrdersSet`, `table_1_values`

## Source correspondence

- Section 4 (`main.tex:2012-2278`): equation `(\ref{di1})`, Theorem 4.1,
  Table 1 (`p(n) = \sum_{k=0}^n k! S(n, k)`), and diameter lower bounds for
  $\mathbb{P}(X)$ and $\mathbb{A}(X)$.

## Formalization Notes

- `None.` in the statements and proofs of Section 4.
-/

namespace Papers.arxiv_2203_04418

open MeasureTheory

public section

/-! ### Boundedness and Diameter Helpers on Finite Preference Spaces -/

private theorem acyclicOrder_finite (X : Type*) [Finite X] : Finite (AcyclicOrder X) :=
  Finite.of_injective AcyclicOrder.rel fun _ _ h => AcyclicOrder.ext h

private theorem topDiffDiam_le_of_forall_dist_le {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] {S : Set (AcyclicOrder X)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ R₁ ∈ S, ∀ R₂ ∈ S, topDiffDist R₁ R₂ ≤ C) : topDiffDiam S ≤ C := by
  rw [topDiffDiam_def]
  let _ : PseudoMetricSpace (AcyclicOrder X) := topDiffPseudoMetricSpace Measure.count
  refine Metric.diam_le_of_forall_dist_le hC fun R₁ h₁ R₂ h₂ => ?_
  rw [topDiffPseudoMetricSpace_dist, ← topDiffDist_def]
  exact h R₁ h₁ R₂ h₂

private theorem topDiffDist_le_topDiffDiam {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] {S : Set (AcyclicOrder X)} {R₁ R₂ : AcyclicOrder X}
    (h₁ : R₁ ∈ S) (h₂ : R₂ ∈ S) : topDiffDist R₁ R₂ ≤ topDiffDiam S := by
  rw [topDiffDiam_def, topDiffDist_def]
  let _ : PseudoMetricSpace (AcyclicOrder X) := topDiffPseudoMetricSpace Measure.count
  have : Finite (AcyclicOrder X) := acyclicOrder_finite X
  rw [← topDiffPseudoMetricSpace_dist (μ := Measure.count)]
  exact Metric.dist_le_diam_of_mem S.toFinite.isBounded h₁ h₂

private theorem topDiffDiam_mono {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    {S T : Set (AcyclicOrder X)} (hST : S ⊆ T) : topDiffDiam S ≤ topDiffDiam T := by
  rw [topDiffDiam_def, topDiffDiam_def]
  let _ : PseudoMetricSpace (AcyclicOrder X) := topDiffPseudoMetricSpace Measure.count
  have : Finite (AcyclicOrder X) := acyclicOrder_finite X
  exact Metric.diam_mono hST T.toFinite.isBounded

/-! ### Order-Theoretic and Combinatorial Preliminaries -/

private theorem maximalsFinset_nonempty {X : Type*} {S : Finset X} (hS : S.Nonempty)
    (R : AcyclicOrder X) : (maximalsFinset S R.rel).Nonempty := by
  let r : S → S → Prop := fun a b => Relation.TransGen (asymPart R.rel) a.1 b.1
  have htr : IsTrans S r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have hirr : Std.Irrefl r := ⟨fun x hx => isAcyclic_def.mp R.acyclic x.1 hx⟩
  obtain ⟨m, -, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨hS.choose, hS.choose_spec⟩, trivial⟩
  exact ⟨m.1, mem_maximalsFinset.mpr ⟨m.2, fun y hy hyr => hmin ⟨y, hy⟩ trivial (.single hyr)⟩⟩

private theorem mem_maximalsFinset_iff_forall_rel_of_total {X : Type*} {S : Finset X}
    {R : AcyclicOrder X} (htot : R.IsTotal) {x : X} :
    x ∈ maximalsFinset S R.rel ↔ x ∈ S ∧ ∀ y ∈ S, R.rel x y := by
  have hmem : x ∈ maximalsFinset S R.rel ↔ x ∈ (maximalsFinset S R.rel : Set X) := Iff.rfl
  rw [hmem, coe_maximalsFinset,
    ← maxima_eq_maximals_of_total _ (AcyclicOrder.isTotal_def.mp htot), mem_maxima]
  rfl

private theorem maximalsFinset_eq_inter_of_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset X} {R : AcyclicOrder X} (htp : R.IsTotalPreorder)
    (hne : (S ∩ maximalsFinset Finset.univ R.rel).Nonempty) :
    maximalsFinset S R.rel = S ∩ maximalsFinset Finset.univ R.rel := by
  have htr := AcyclicOrder.isPreorder_def.mp (AcyclicOrder.isTotalPreorder_def.mp htp).1
  have htot := (AcyclicOrder.isTotalPreorder_def.mp htp).2
  ext x
  rw [mem_maximalsFinset_iff_forall_rel_of_total htot, Finset.mem_inter,
    mem_maximalsFinset_iff_forall_rel_of_total htot]
  constructor
  · rintro ⟨hxS, hxmax⟩
    refine ⟨hxS, Finset.mem_univ x, fun y _ => ?_⟩
    obtain ⟨z, hz⟩ := hne
    rw [Finset.mem_inter, mem_maximalsFinset_iff_forall_rel_of_total htot] at hz
    exact (isTransRel_def.mp htr) (hxmax z hz.1) (hz.2.2 y (Finset.mem_univ y))
  · rintro ⟨hxS, -, hxtop⟩
    exact ⟨hxS, fun y _ => hxtop y (Finset.mem_univ y)⟩

private theorem card_maximalsFinset_of_isLinearOrder {X : Type*} {S : Finset X}
    (hS : S.Nonempty) {R : AcyclicOrder X} (hlin : R.IsLinearOrder) :
    (maximalsFinset S R.rel).card = 1 := by
  have hpart := (AcyclicOrder.isLinearOrder_def.mp hlin).1
  have htot := (AcyclicOrder.isLinearOrder_def.mp hlin).2
  have hanti := AcyclicOrder.isAntisymm_def.mp (AcyclicOrder.isPartialOrder_def.mp hpart).2
  obtain ⟨m, hm⟩ := maximalsFinset_nonempty hS R
  refine Finset.card_eq_one.mpr ⟨m, Finset.eq_singleton_iff_unique_mem.mpr ⟨hm, fun y hy => ?_⟩⟩
  rw [mem_maximalsFinset_iff_forall_rel_of_total htot] at hm hy
  exact (isAntisymmRel_def.mp hanti) y m (hy.2 m hm.1) (hm.2 y hy.1)

private theorem card_symmDiff_maximalsFinset_le_of_card_le_one {X : Type*} [DecidableEq X]
    {S : Finset X} (hS : S.card ≤ 1) (R₁ R₂ : AcyclicOrder X) :
    (symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    subst hS0
    have h1 := Finset.subset_empty.mp (maximalsFinset_subset ∅ R₁.rel)
    have h2 := Finset.subset_empty.mp (maximalsFinset_subset ∅ R₂.rel)
    simp [h1, h2]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hsing : ∀ R : AcyclicOrder X, maximalsFinset {x} R.rel = {x} := fun R => by
      ext y
      rw [mem_maximalsFinset, Finset.mem_singleton]
      exact ⟨fun h => h.1, by rintro rfl; exact ⟨rfl, fun z hz hzx => R.asym_irrefl y
        (by rw [AcyclicOrder.asym_eq_asymPart]; exact Finset.mem_singleton.mp hz ▸ hzx)⟩⟩
    rw [hsing R₁, hsing R₂, symmDiff_self]
    simp

private theorem sum_powerset_card {X : Type*} (C : Finset X) :
    ∑ S ∈ C.powerset, S.card = C.card * 2 ^ (C.card - 1) := by
  rw [Finset.sum_powerset_apply_card (fun k => k) (x := C)]
  simp_rw [smul_eq_mul, mul_comm (C.card.choose _)]
  exact Nat.sum_range_mul_choose C.card

private theorem sum_card_subsets {X : Type*} [Fintype X] :
    (∑ S : Finset X, (S.card : ℝ)) = (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) := by
  have hnat : ∑ S : Finset X, S.card = Fintype.card X * 2 ^ (Fintype.card X - 1) := by
    rw [← Finset.powerset_univ]
    simpa using sum_powerset_card (Finset.univ : Finset X)
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hcast
  exact hcast

private def totalPreorderOfRank {X : Type*} (f : X → ℕ) : AcyclicOrder X where
  rel x y := f x ≤ f y
  refl := isReflRel_def.mpr fun _ => le_rfl
  acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun _ _ _ => le_trans)

private theorem totalPreorderOfRank_isTotalPreorder {X : Type*} (f : X → ℕ) :
    (totalPreorderOfRank f).IsTotalPreorder := by
  rw [AcyclicOrder.isTotalPreorder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isTotal_def,
    isTransRel_def, isTotalRel_def]
  exact ⟨fun _ _ _ => le_trans, fun x y => le_total (f x) (f y)⟩

private theorem totalPreorderOfRank_asym_iff {X : Type*} {f : X → ℕ} {x y : X} :
    (totalPreorderOfRank f).asym x y ↔ f x < f y := by
  rw [AcyclicOrder.asym_iff]
  change f x ≤ f y ∧ ¬ f y ≤ f x ↔ f x < f y
  omega

private theorem totalPreorderOfRank_sym_iff {X : Type*} {f : X → ℕ} {x y : X} :
    (totalPreorderOfRank f).sym x y ↔ f x = f y := by
  rw [AcyclicOrder.sym_iff]
  change f x ≤ f y ∧ f y ≤ f x ↔ f x = f y
  omega

private theorem totalPreorderOfRank_isLinearOrder_of_inj {X : Type*} {f : X → ℕ}
    (hf : Function.Injective f) : (totalPreorderOfRank f).IsLinearOrder := by
  rw [AcyclicOrder.isLinearOrder_def, AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def,
    AcyclicOrder.isAntisymm_def, AcyclicOrder.isTotal_def, isTransRel_def, isAntisymmRel_def,
    isTotalRel_def]
  exact ⟨⟨fun _ _ _ => le_trans, fun _ _ hxy hyx => hf (le_antisymm hxy hyx)⟩,
    fun x y => le_total (f x) (f y)⟩

private theorem mem_maximalsFinset_totalPreorderOfRank {X : Type*} {S : Finset X}
    {f : X → ℕ} {x : X} :
    x ∈ maximalsFinset S (totalPreorderOfRank f).rel ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y :=
  mem_maximalsFinset_iff_forall_rel_of_total
    (AcyclicOrder.isTotalPreorder_def.mp (totalPreorderOfRank_isTotalPreorder f)).2

/-! ### Diameter of Linear Orders -/

private theorem card_subsets_two_le (X : Type*) [Fintype X] :
    ((Finset.univ.filter fun S : Finset X => 2 ≤ S.card).card : ℝ) =
      (2 : ℝ) ^ Fintype.card X - Fintype.card X - 1 := by
  classical
  have hsub : {∅} ∪ Finset.univ.powersetCard 1 ⊆ (Finset.univ : Finset (Finset X)) :=
    Finset.subset_univ _
  have hdisj : Disjoint ({∅} : Finset (Finset X)) (Finset.univ.powersetCard 1) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_powersetCard]
    simp
  have hfilter : (Finset.univ.filter fun S : Finset X => 2 ≤ S.card) =
      Finset.univ \ ({∅} ∪ Finset.univ.powersetCard 1) := by
    ext S; by_cases h0 : S = ∅ <;> simp [h0]
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
  have hcard : (Finset.univ.filter fun S : Finset X => 2 ≤ S.card).card =
      2 ^ Fintype.card X - (1 + Fintype.card X) := by
    rw [hfilter, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
      Finset.card_singleton, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
      Nat.choose_one_right, Fintype.card_finset]
  have hle : 1 + Fintype.card X ≤ 2 ^ Fintype.card X := by
    have := Finset.card_le_univ ({∅} ∪ Finset.univ.powersetCard 1 : Finset (Finset X))
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_powersetCard,
      Finset.card_univ, Nat.choose_one_right, Fintype.card_finset] at this
  have hcast := congrArg (Nat.cast (R := ℝ)) hcard
  rw [Nat.cast_sub hle] at hcast
  push_cast at hcast
  linarith

private theorem sum_ite_two_le (X : Type*) [Fintype X] :
    (∑ S : Finset X, (if 2 ≤ S.card then (2 : ℝ) else 0)) =
      2 * ((2 : ℝ) ^ Fintype.card X - Fintype.card X - 1) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_subsets_two_le]

/-- The $D$-diameter of the space $\mathbb{L}(X)$ of linear orders on a finite set $X$ of size
$n \ge 2$ equals $2(2^n - n - 1)$. -/
theorem topDiffDiam_linearOrdersSet {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hn : 2 ≤ Fintype.card X) :
    topDiffDiam (linearOrdersSet X) = 2 * ((2 : ℝ) ^ Fintype.card X - Fintype.card X - 1) := by
  have _ := hn
  have hcard_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card X - Fintype.card X - 1 := by
    rw [← card_subsets_two_le X]; positivity
  apply le_antisymm
  · refine topDiffDiam_le_of_forall_dist_le (by positivity) fun R₁ h₁ R₂ h₂ => ?_
    rw [mem_linearOrdersSet] at h₁ h₂
    rw [topDiffDist_eq_sum_card, ← sum_ite_two_le X]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs with hS
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hle : (symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card ≤ 2 :=
        (Finset.card_le_card Finset.symmDiff_subset_union).trans <|
          (Finset.card_union_le _ _).trans_eq <| by
            rw [card_maximalsFinset_of_isLinearOrder hne h₁,
              card_maximalsFinset_of_isLinearOrder hne h₂]
      exact_mod_cast hle
    · rw [card_symmDiff_maximalsFinset_le_of_card_le_one (by omega)]
      norm_num
  · let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let L₁ := totalPreorderOfRank fun x => (e x : ℕ)
    let L₂ := totalPreorderOfRank fun x => Fintype.card X - 1 - (e x : ℕ)
    have hL₁ : L₁ ∈ linearOrdersSet X := mem_linearOrdersSet.mpr <|
      totalPreorderOfRank_isLinearOrder_of_inj fun _ _ h => e.injective (Fin.ext h)
    have hL₂ : L₂ ∈ linearOrdersSet X := mem_linearOrdersSet.mpr <|
      totalPreorderOfRank_isLinearOrder_of_inj fun x y h => e.injective (Fin.ext <| by
        have hx := (e x).isLt; have hy := (e y).isLt; omega)
    have hdist : topDiffDist L₁ L₂ = 2 * ((2 : ℝ) ^ Fintype.card X - Fintype.card X - 1) := by
      rw [topDiffDist_eq_sum_card, ← sum_ite_two_le X]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs with hS
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hdisj : Disjoint (maximalsFinset S L₁.rel) (maximalsFinset S L₂.rel) :=
          Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
            rw [mem_maximalsFinset_totalPreorderOfRank] at hx₁ hx₂
            have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
              have hax : a = x := e.injective (Fin.ext (by
                have := hx₁.2 a ha; have := hx₂.2 a ha; have := (e a).isLt; have := (e x).isLt
                omega))
              have hbx : b = x := e.injective (Fin.ext (by
                have := hx₁.2 b hb; have := hx₂.2 b hb; have := (e b).isLt; have := (e x).isLt
                omega))
              rw [hax, hbx]
            omega
        rw [Finset.symmDiff_eq_union hdisj, Finset.card_union_of_disjoint hdisj,
          card_maximalsFinset_of_isLinearOrder hne (mem_linearOrdersSet.mp hL₁),
          card_maximalsFinset_of_isLinearOrder hne (mem_linearOrdersSet.mp hL₂)]
        norm_num
      · rw [card_symmDiff_maximalsFinset_le_of_card_le_one (by omega)]
        norm_num
    exact hdist ▸ topDiffDist_le_topDiffDiam hL₁ hL₂

/-! ### Diameter of Total Preorders -/

private theorem two_pow_add_le {a c d b : ℕ} (hac : a ≤ c) (hcd : c ≤ d)
    (hsum : a + b = c + d) : 2 ^ c + 2 ^ d ≤ 2 ^ a + 2 ^ b := by
  let δ := c - a
  have hc : c = a + δ := by omega
  have hb : b = d + δ := by omega
  rw [hc, hb, pow_add, pow_add]
  have hp1 : (2 : ℤ) ^ a ≤ 2 ^ d := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : (1 : ℤ) ≤ 2 ^ δ := by exact_mod_cast Nat.one_le_pow δ 2 (by norm_num)
  have hmul : (0 : ℤ) ≤ (2 ^ d - 2 ^ a) * (2 ^ δ - 1) :=
    mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp2)
  zify; linarith

private theorem two_pow_sum_min (n m : ℕ) (hm : m ≤ n) :
    2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ m + 2 ^ (n - m) := by
  by_cases h : m ≤ n / 2
  · exact two_pow_add_le h (by omega) (by omega)
  · rw [add_comm (2 ^ m)]; exact two_pow_add_le (by omega) (by omega) (by omega)

private theorem card_symmDiff_maximalsFinset_le_self {X : Type*} [DecidableEq X]
    (S : Finset X) (R₁ R₂ : AcyclicOrder X) :
    (symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card ≤ S.card :=
  Finset.card_le_card <| Finset.symmDiff_subset_union.trans <|
    Finset.union_subset (maximalsFinset_subset S R₁.rel) (maximalsFinset_subset S R₂.rel)

private theorem card_symmDiff_maximalsFinset_le_pred {X : Type*} [DecidableEq X]
    {S : Finset X} {R₁ R₂ : AcyclicOrder X} {x : X}
    (hx₁ : x ∈ maximalsFinset S R₁.rel) (hx₂ : x ∈ maximalsFinset S R₂.rel) :
    (symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card ≤ S.card - 1 := by
  have hnot : x ∉ symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) := by
    rw [Finset.mem_symmDiff]; tauto
  have hsub : symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) ⊆ S.erase x :=
    fun y hy => Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hy),
      (Finset.union_subset (maximalsFinset_subset S R₁.rel)
        (maximalsFinset_subset S R₂.rel)) (Finset.symmDiff_subset_union hy)⟩
  exact (Finset.card_le_card hsub).trans_eq
    (Finset.card_erase_of_mem (maximalsFinset_subset S R₁.rel hx₁))

private theorem card_powerset_erase_empty {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) :
    ((Finset.univ.filter fun S : Finset X => S.Nonempty ∧ S ⊆ A).card : ℝ) =
      (2 : ℝ) ^ A.card - 1 := by
  have heq : (Finset.univ.filter fun S : Finset X => S.Nonempty ∧ S ⊆ A) =
      A.powerset.erase ∅ := by ext S; simp [Finset.nonempty_iff_ne_empty]
  rw [heq, Finset.card_erase_of_mem (Finset.empty_mem_powerset A), Finset.card_powerset,
    Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  norm_num

private theorem card_symmDiff_le_pred_of_subset_top {X : Type*} [Fintype X] [DecidableEq X]
    {S : Finset X} {R₁ R₂ : AcyclicOrder X} (h₁ : R₁.IsTotalPreorder) (hS : S.Nonempty)
    (hsub : S ⊆ maximalsFinset Finset.univ R₁.rel) :
    ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ) ≤
      (S.card : ℝ) - 1 := by
  have hM₁ : maximalsFinset S R₁.rel = S := by
    have hne : (S ∩ maximalsFinset Finset.univ R₁.rel).Nonempty := by
      simpa [Finset.inter_eq_left.mpr hsub] using hS
    rw [maximalsFinset_eq_inter_of_nonempty h₁ hne, Finset.inter_eq_left.mpr hsub]
  obtain ⟨x₀, hx₀₂⟩ := maximalsFinset_nonempty hS R₂
  have hle := card_symmDiff_maximalsFinset_le_pred
    (hM₁ ▸ maximalsFinset_subset S R₂.rel hx₀₂) hx₀₂
  have hcast : ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ) ≤
      ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hle
  rwa [Nat.cast_sub hS.card_pos, Nat.cast_one] at hcast

private def twoTierOrder {X : Type*} [DecidableEq X] {n : ℕ} (e : X ≃ Fin n)
    (T : Finset X) : AcyclicOrder X :=
  totalPreorderOfRank fun x => if x ∈ T then 0 else (e x : ℕ) + 1

private theorem maximalsFinset_twoTierOrder_of_inter {X : Type*} [DecidableEq X] {n : ℕ}
    (e : X ≃ Fin n) {S T : Finset X} (hne : (S ∩ T).Nonempty) :
    maximalsFinset S (twoTierOrder e T).rel = S ∩ T := by
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_inter] at ha
  ext x
  rw [twoTierOrder, mem_maximalsFinset_totalPreorderOfRank, Finset.mem_inter]
  refine ⟨fun ⟨hxS, hxle⟩ => ⟨hxS, ?_⟩, fun ⟨hxS, hxT⟩ => ⟨hxS, fun y _ => ?_⟩⟩
  · have h0 := hxle a ha.1
    simp only [ha.2, ↓reduceIte] at h0
    split_ifs at h0 with hxT
    · exact hxT
    · omega
  · simp only [hxT, ↓reduceIte, Nat.zero_le]

private theorem card_maximalsFinset_twoTierOrder_of_disjoint {X : Type*} [DecidableEq X]
    {n : ℕ} (e : X ≃ Fin n) {S T : Finset X} (hSne : S.Nonempty) (hST : Disjoint S T) :
    (maximalsFinset S (twoTierOrder e T).rel).card = 1 := by
  obtain ⟨x₀, hx₀⟩ := maximalsFinset_nonempty hSne (twoTierOrder e T)
  refine Finset.card_eq_one.mpr ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y hy => ?_⟩⟩
  rw [twoTierOrder, mem_maximalsFinset_totalPreorderOfRank] at hx₀ hy
  have h1 := hx₀.2 y hy.1
  have h2 := hy.2 x₀ hx₀.1
  simp only [Finset.disjoint_left.mp hST hx₀.1, Finset.disjoint_left.mp hST hy.1,
    ↓reduceIte] at h1 h2
  exact e.injective (Fin.ext (by omega))

private theorem theorem_4_1_lower {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hn : 2 ≤ Fintype.card X) :
    (0 : ℝ) ≤ (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
        (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ∧
      (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
        (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ≤
      topDiffDiam (totalPreordersSet X) := by
  have _ := hn
  let n := Fintype.card X
  let m := n / 2
  let e : X ≃ Fin n := Fintype.equivFin X
  let A : Finset X := Finset.univ.filter fun x => (e x : ℕ) < m
  let B : Finset X := Finset.univ.filter fun x => m ≤ (e x : ℕ)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      A, B]; omega
  have hA_card : A.card = m := by
    have heqv : { x : X // x ∈ A } ≃ Fin m :=
      { toFun := fun x => ⟨(e x.1 : ℕ), (Finset.mem_filter.mp x.2).2⟩
        invFun := fun i => ⟨e.symm ⟨i.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩⟩
        left_inv := fun _ => Subtype.ext (by simp)
        right_inv := fun _ => Fin.ext (by simp) }
    rw [← Fintype.card_coe A, Fintype.card_congr heqv, Fintype.card_fin]
  have hB_card : B.card = n - m := by
    have hsum := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_union, Finset.card_univ, hA_card] at hsum; omega
  let R₁ := twoTierOrder e A
  let R₂ := twoTierOrder e B
  have hR₁ : R₁ ∈ totalPreordersSet X :=
    mem_totalPreordersSet.mpr (totalPreorderOfRank_isTotalPreorder _)
  have hR₂ : R₂ ∈ totalPreordersSet X :=
    mem_totalPreordersSet.mpr (totalPreorderOfRank_isTotalPreorder _)
  have hterm : ∀ S : Finset X,
      ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ) =
        (S.card : ℝ) - (if S.Nonempty ∧ S ⊆ A then 1 else 0) -
          (if S.Nonempty ∧ S ⊆ B then 1 else 0) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [card_symmDiff_maximalsFinset_le_of_card_le_one (show (∅ : Finset X).card ≤ 1 by simp)]
    · have hsub_side : ∀ {U V : Finset X}, Disjoint U V → U ∪ V = Finset.univ →
          S ⊆ U → (maximalsFinset S (twoTierOrder e U).rel = S ∧
            (maximalsFinset S (twoTierOrder e V).rel).card = 1) := by
        intro U V hUV hUVu hSU
        have hneU : (S ∩ U).Nonempty := by simpa [Finset.inter_eq_left.mpr hSU] using hSne
        exact ⟨(maximalsFinset_twoTierOrder_of_inter e hneU).trans (Finset.inter_eq_left.mpr hSU),
          card_maximalsFinset_twoTierOrder_of_disjoint e hSne (Disjoint.mono_left hSU hUV)⟩
      by_cases hSA : S ⊆ A
      · have hnotB : ¬ S ⊆ B := fun hSB => by
          obtain ⟨x, hx⟩ := hSne; exact Finset.disjoint_left.mp hAB_disj (hSA hx) (hSB hx)
        simp only [hSne, hSA, hnotB, and_self, and_false, ↓reduceIte, sub_zero]
        obtain ⟨hM₁, hc₂⟩ := hsub_side hAB_disj hAB_union hSA
        have hsub₂ := maximalsFinset_subset S R₂.rel
        have hsdiff : symmDiff S (maximalsFinset S R₂.rel) = S \ maximalsFinset S R₂.rel := by
          rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub₂, Finset.union_empty]
        rw [hM₁, hsdiff, Finset.card_sdiff_of_subset hsub₂, hc₂, Nat.cast_sub hSne.card_pos,
          Nat.cast_one]
      · by_cases hSB : S ⊆ B
        · simp only [hSne, hSA, hSB, and_self, and_false, ↓reduceIte, sub_zero]
          obtain ⟨hM₂, hc₁⟩ := hsub_side hAB_disj.symm (Finset.union_comm A B ▸ hAB_union) hSB
          have hsub₁ := maximalsFinset_subset S R₁.rel
          have hsdiff : symmDiff (maximalsFinset S R₁.rel) S = S \ maximalsFinset S R₁.rel := by
            rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub₁, Finset.empty_union]
          rw [hM₂, hsdiff, Finset.card_sdiff_of_subset hsub₁, hc₁, Nat.cast_sub hSne.card_pos,
            Nat.cast_one]
        · simp only [hSne, hSA, hSB, and_false, ↓reduceIte, sub_zero]
          have hneA : (S ∩ A).Nonempty := by
            obtain ⟨x, hxS, hxB⟩ := Finset.not_subset.mp hSB
            have hxA : x ∈ A := by
              rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_univ x) with h | h
              · exact h
              · exact False.elim (hxB h)
            exact ⟨x, Finset.mem_inter.mpr ⟨hxS, hxA⟩⟩
          have hneB : (S ∩ B).Nonempty := by
            obtain ⟨x, hxS, hxA⟩ := Finset.not_subset.mp hSA
            have hxB : x ∈ B := by
              rcases Finset.mem_union.mp (hAB_union ▸ Finset.mem_univ x) with h | h
              · exact False.elim (hxA h)
              · exact h
            exact ⟨x, Finset.mem_inter.mpr ⟨hxS, hxB⟩⟩
          have hdisj : Disjoint (S ∩ A) (S ∩ B) :=
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB_disj
          have hunion : (S ∩ A) ∪ (S ∩ B) = S := by
            rw [← Finset.inter_union_distrib_left, hAB_union, Finset.inter_univ]
          rw [maximalsFinset_twoTierOrder_of_inter e hneA,
            maximalsFinset_twoTierOrder_of_inter e hneB, Finset.symmDiff_eq_union hdisj, hunion]
  have hdist : topDiffDist R₁ R₂ =
      (n : ℝ) * (2 : ℝ) ^ (n - 1) + 2 - (2 : ℝ) ^ (n / 2) - (2 : ℝ) ^ ((n + 1) / 2) := by
    rw [topDiffDist_eq_sum_card]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Finset X))) rfl fun S _ => hterm S
    simp_rw [Finset.sum_sub_distrib, sum_card_subsets, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_powerset_erase_empty, hA_card, hB_card] at hsum
    rw [hsum, show n - m = (n + 1) / 2 by omega]
    ring
  have hnonneg : (0 : ℝ) ≤ topDiffDist R₁ R₂ := by
    rw [topDiffDist_eq_sum_card]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact ⟨hdist ▸ hnonneg, hdist ▸ topDiffDist_le_topDiffDiam hR₁ hR₂⟩

private theorem theorem_4_1_upper_case_a {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R₁ R₂ : AcyclicOrder X}
    (h₁ : R₁.IsTotalPreorder) (h₂ : R₂.IsTotalPreorder)
    (hne : (maximalsFinset Finset.univ R₁.rel ∩ maximalsFinset Finset.univ R₂.rel).Nonempty) :
    topDiffDist R₁ R₂ ≤ (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
      (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Finset.mem_inter] at hx₀
  let 𝒜 := Finset.univ.filter fun S : Finset X => x₀ ∈ S
  have h𝒜_card : 𝒜.card = 2 ^ (Fintype.card X - 1) := by
    have hbij : 𝒜.card = (Finset.univ.erase x₀).powerset.card := by
      refine Finset.card_bij (fun S _ => S.erase x₀) ?_ ?_ ?_
      · intro S _
        exact Finset.mem_powerset.mpr fun y hy =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩
      · intro S₁ h₁ S₂ h₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq]
      · intro T hT
        refine ⟨insert x₀ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert fun h => Finset.notMem_erase x₀ _ (Finset.mem_powerset.mp hT h)⟩
    rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  have hbound : topDiffDist R₁ R₂ ≤
      (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) - (2 : ℝ) ^ (Fintype.card X - 1) := by
    rw [topDiffDist_eq_sum_card]
    calc
      ∑ S : Finset X, ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ)
          ≤ ∑ S : Finset X, ((S.card : ℝ) - (if x₀ ∈ S then 1 else 0)) := by
            refine Finset.sum_le_sum fun S _ => ?_
            split_ifs with hxS
            · have hx₁ : x₀ ∈ maximalsFinset S R₁.rel :=
                (maximalsFinset_eq_inter_of_nonempty h₁
                  ⟨x₀, Finset.mem_inter.mpr ⟨hxS, hx₀.1⟩⟩) ▸ Finset.mem_inter.mpr ⟨hxS, hx₀.1⟩
              have hx₂ : x₀ ∈ maximalsFinset S R₂.rel :=
                (maximalsFinset_eq_inter_of_nonempty h₂
                  ⟨x₀, Finset.mem_inter.mpr ⟨hxS, hx₀.2⟩⟩) ▸ Finset.mem_inter.mpr ⟨hxS, hx₀.2⟩
              have hle : ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ) ≤
                  ((S.card - 1 : ℕ) : ℝ) := by
                exact_mod_cast card_symmDiff_maximalsFinset_le_pred hx₁ hx₂
              rwa [Nat.cast_sub (Finset.card_pos.mpr ⟨x₀, hxS⟩), Nat.cast_one] at hle
            · rw [sub_zero]; exact_mod_cast card_symmDiff_maximalsFinset_le_self S R₁ R₂
      _ = (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) -
            (2 : ℝ) ^ (Fintype.card X - 1) := by
            rw [Finset.sum_sub_distrib, sum_card_subsets, ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul, mul_one, h𝒜_card]
            push_cast; rfl
  have hmin : (2 : ℝ) ^ (Fintype.card X / 2) + (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ≤
      2 + (2 : ℝ) ^ (Fintype.card X - 1) := by
    have hnat := two_pow_sum_min (Fintype.card X) 1 (Fintype.card_pos_iff.mpr ⟨x₀⟩)
    have hcast : ((2 ^ (Fintype.card X / 2) + 2 ^ ((Fintype.card X + 1) / 2) : ℕ) : ℝ) ≤
        ((2 ^ 1 + 2 ^ (Fintype.card X - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  linarith

private theorem theorem_4_1_upper_case_b {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R₁ R₂ : AcyclicOrder X}
    (h₁ : R₁.IsTotalPreorder) (h₂ : R₂.IsTotalPreorder)
    (hdisj : Disjoint (maximalsFinset Finset.univ R₁.rel) (maximalsFinset Finset.univ R₂.rel))
    (huniv : maximalsFinset Finset.univ R₁.rel ∪ maximalsFinset Finset.univ R₂.rel = Finset.univ) :
    topDiffDist R₁ R₂ ≤ (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
      (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) := by
  let A := maximalsFinset Finset.univ R₁.rel
  let B := maximalsFinset Finset.univ R₂.rel
  have hB_card : B.card = Fintype.card X - A.card := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [show A ∪ B = Finset.univ from huniv, Finset.card_univ] at hsum
    change Fintype.card X = A.card + B.card at hsum; omega
  have hbound : topDiffDist R₁ R₂ ≤ (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
      (2 : ℝ) ^ A.card - (2 : ℝ) ^ (Fintype.card X - A.card) := by
    rw [topDiffDist_eq_sum_card]
    calc
      ∑ S : Finset X, ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ)
          ≤ ∑ S : Finset X, ((S.card : ℝ) - (if S.Nonempty ∧ S ⊆ A then 1 else 0) -
              (if S.Nonempty ∧ S ⊆ B then 1 else 0)) := by
            refine Finset.sum_le_sum fun S _ => ?_
            split_ifs with hSA hSB hSB2
            · exfalso; obtain ⟨x, hx⟩ := hSA.1
              exact Finset.disjoint_left.mp hdisj (hSA.2 hx) (hSB.2 hx)
            · rw [sub_zero]; exact card_symmDiff_le_pred_of_subset_top h₁ hSA.1 hSA.2
            · rw [sub_zero, symmDiff_comm]
              exact card_symmDiff_le_pred_of_subset_top h₂ hSB2.1 hSB2.2
            · rw [sub_zero, sub_zero]; exact_mod_cast card_symmDiff_maximalsFinset_le_self S R₁ R₂
      _ = (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 - (2 : ℝ) ^ A.card -
            (2 : ℝ) ^ (Fintype.card X - A.card) := by
            simp_rw [Finset.sum_sub_distrib, sum_card_subsets, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul, mul_one, card_powerset_erase_empty]
            rw [hB_card]; ring
  have hmin : (2 : ℝ) ^ (Fintype.card X / 2) + (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ≤
      (2 : ℝ) ^ A.card + (2 : ℝ) ^ (Fintype.card X - A.card) := by
    exact_mod_cast two_pow_sum_min (Fintype.card X) A.card (by simpa using Finset.card_le_univ A)
  linarith

private theorem sum_inter_card_triple {X : Type*} [Fintype X] [DecidableEq X]
    {A B C : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset X =>
        (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ (S ∩ C).Nonempty), (S ∩ C).card =
      C.card * (2 ^ A.card - 1) * (2 ^ B.card - 1) * 2 ^ (C.card - 1) := by
  let ℬ := Finset.univ.filter fun S : Finset X =>
    (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ (S ∩ C).Nonempty
  have hinter : ∀ {U V : Finset X}, Disjoint U V → ∀ {T : Finset X}, T ⊆ U → T ∩ V = ∅ :=
    fun {_ _} hUV {_} hT => Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hT hUV)
  have hbij : ∑ S ∈ ℬ, (S ∩ C).card =
      ∑ p ∈ (A.powerset.erase ∅) ×ˢ ((B.powerset.erase ∅) ×ˢ (C.powerset.erase ∅)),
        p.2.2.card := by
    refine Finset.sum_bij (fun S _ => (S ∩ A, (S ∩ B, S ∩ C))) ?_ ?_ ?_ fun _ _ => rfl
    · intro S hS
      rw [Finset.mem_filter] at hS
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨⟨hS.2.1.ne_empty, Finset.inter_subset_right⟩,
        ⟨hS.2.2.1.ne_empty, Finset.inter_subset_right⟩,
        ⟨hS.2.2.2.ne_empty, Finset.inter_subset_right⟩⟩
    · intro S₁ _ S₂ _ heq
      have hA : S₁ ∩ A = S₂ ∩ A := congrArg Prod.fst heq
      have hB : S₁ ∩ B = S₂ ∩ B := congrArg (fun p => p.2.1) heq
      have hC : S₁ ∩ C = S₂ ∩ C := congrArg (fun p => p.2.2) heq
      calc
        S₁ = (S₁ ∩ A) ∪ (S₁ ∩ B) ∪ (S₁ ∩ C) := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, huniv,
            Finset.inter_univ]
        _ = (S₂ ∩ A) ∪ (S₂ ∩ B) ∪ (S₂ ∩ C) := by rw [hA, hB, hC]
        _ = S₂ := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, huniv,
            Finset.inter_univ]
    · rintro ⟨SA, SB, SC⟩ hp
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
      obtain ⟨hSA, hSB, hSC⟩ := hp
      have h1 : (SA ∪ SB ∪ SC) ∩ A = SA := by
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hSA.2,
          hinter hAB.symm hSB.2, hinter hAC.symm hSC.2, Finset.union_empty]
      have h2 : (SA ∪ SB ∪ SC) ∩ B = SB := by
        simp only [Finset.union_inter_distrib_right, hinter hAB hSA.2,
          Finset.inter_eq_left.mpr hSB.2, hinter hBC.symm hSC.2, Finset.empty_union,
          Finset.union_empty]
      have h3 : (SA ∪ SB ∪ SC) ∩ C = SC := by
        simp only [Finset.union_inter_distrib_right, hinter hAC hSA.2, hinter hBC hSB.2,
          Finset.inter_eq_left.mpr hSC.2, Finset.empty_union]
      refine ⟨SA ∪ SB ∪ SC, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        h1.symm ▸ Finset.nonempty_iff_ne_empty.mpr hSA.1,
        h2.symm ▸ Finset.nonempty_iff_ne_empty.mpr hSB.1,
        h3.symm ▸ Finset.nonempty_iff_ne_empty.mpr hSC.1⟩, by rw [h1, h2, h3]⟩
  have hCsum : ∑ SC ∈ C.powerset.erase ∅, SC.card = C.card * 2 ^ (C.card - 1) := by
    have hadd := Finset.add_sum_erase C.powerset Finset.card (Finset.empty_mem_powerset C)
    simp only [Finset.card_empty, zero_add] at hadd
    exact hadd.trans (sum_powerset_card C)
  rw [hbij, Finset.sum_product]
  simp only [Finset.sum_product, Finset.sum_const, smul_eq_mul, hCsum,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  ring

private theorem case_c_arith {n m₁ m₂ c : ℕ} (hn : 4 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hc : 1 ≤ c) (hsum : m₁ + m₂ + c = n) :
    2 ^ (n - 2) + 2 ≤
      (2 ^ m₁ - 1) + (2 ^ m₂ - 1) + c * (2 ^ m₁ - 1) * (2 ^ m₂ - 1) * 2 ^ (c - 1) := by
  have hp₁ := Nat.one_le_pow m₁ 2 (by norm_num)
  have hp₂ := Nat.one_le_pow m₂ 2 (by norm_num)
  by_cases hc1 : c = 1
  · subst hc1
    have hprod : (2 ^ m₁ - 1) + (2 ^ m₂ - 1) + 1 * (2 ^ m₁ - 1) * (2 ^ m₂ - 1) * 2 ^ (1 - 1) =
        2 ^ (n - 1) - 1 := by
      have hpow : 2 ^ m₁ * 2 ^ m₂ = 2 ^ (n - 1) := by
        rw [← pow_add, show m₁ + m₂ = n - 1 by omega]
      rw [Nat.sub_self, pow_zero, mul_one, one_mul]
      zify [hp₁, hp₂, Nat.one_le_pow (n - 1) 2 (by norm_num)]
      have hpowz : (2 : ℤ) ^ m₁ * 2 ^ m₂ = 2 ^ (n - 1) := by exact_mod_cast hpow
      linarith [show ((2 : ℤ) ^ m₁ - 1) * (2 ^ m₂ - 1) =
        2 ^ m₁ * 2 ^ m₂ - 2 ^ m₁ - 2 ^ m₂ + 1 by ring]
    have hpow4 : 4 ≤ 2 ^ (n - 2) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    rw [hprod]; omega
  · have hc2 : 2 ≤ c := by omega
    have h1 : 2 ^ (m₁ - 1) ≤ 2 ^ m₁ - 1 := by
      have h : 2 ^ m₁ = 2 * 2 ^ (m₁ - 1) := by rw [← pow_succ', show m₁ - 1 + 1 = m₁ by omega]
      have := Nat.one_le_pow (m₁ - 1) 2 (by norm_num); omega
    have h2 : 2 ^ (m₂ - 1) ≤ 2 ^ m₂ - 1 := by
      have h : 2 ^ m₂ = 2 * 2 ^ (m₂ - 1) := by rw [← pow_succ', show m₂ - 1 + 1 = m₂ by omega]
      have := Nat.one_le_pow (m₂ - 1) 2 (by norm_num); omega
    have hmul : 2 ^ (n - 2) ≤ c * (2 ^ m₁ - 1) * (2 ^ m₂ - 1) * 2 ^ (c - 1) := by
      calc 2 ^ (n - 2) = 2 * 2 ^ (m₁ - 1) * 2 ^ (m₂ - 1) * 2 ^ (c - 1) := by
            rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add,
              show m₁ - 1 + (m₂ - 1 + (c - 1)) = n - 3 by omega, mul_comm 2 _, ← pow_succ,
              show n - 3 + 1 = n - 2 by omega]
        _ ≤ c * (2 ^ m₁ - 1) * (2 ^ m₂ - 1) * 2 ^ (c - 1) := by gcongr
    have ha : 2 ≤ 2 ^ m₁ :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) hm₁
    have hb : 2 ≤ 2 ^ m₂ :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hm₂
    omega

private theorem theorem_4_1_upper_case_c {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {R₁ R₂ : AcyclicOrder X}
    (h₁ : R₁.IsTotalPreorder) (h₂ : R₂.IsTotalPreorder)
    (hdisj : Disjoint (maximalsFinset Finset.univ R₁.rel) (maximalsFinset Finset.univ R₂.rel))
    (hcne : (Finset.univ \
      (maximalsFinset Finset.univ R₁.rel ∪ maximalsFinset Finset.univ R₂.rel)).Nonempty) :
    topDiffDist R₁ R₂ ≤ (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
      (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) := by
  let A := maximalsFinset Finset.univ R₁.rel
  let B := maximalsFinset Finset.univ R₂.rel
  let C := Finset.univ \ (A ∪ B)
  have hAne : A.Nonempty := maximalsFinset_nonempty ⟨hcne.choose, Finset.mem_univ _⟩ R₁
  have hBne : B.Nonempty := maximalsFinset_nonempty ⟨hcne.choose, Finset.mem_univ _⟩ R₂
  have hAC : Disjoint A C := Finset.disjoint_right.mpr fun _ hx hA =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left B hA)
  have hBC : Disjoint B C := Finset.disjoint_right.mpr fun _ hx hB =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right A hB)
  have huniv : A ∪ B ∪ C = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsum_card : A.card + B.card + C.card = Fintype.card X := by
    rw [← Finset.card_union_of_disjoint hdisj,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), huniv,
      Finset.card_univ]
  by_cases hn4 : 4 ≤ Fintype.card X
  · let 𝒜₁ := Finset.univ.filter fun S : Finset X => S.Nonempty ∧ S ⊆ A
    let 𝒜₂ := Finset.univ.filter fun S : Finset X => S.Nonempty ∧ S ⊆ B
    let ℬ := Finset.univ.filter fun S : Finset X =>
      (S ∩ A).Nonempty ∧ (S ∩ B).Nonempty ∧ (S ∩ C).Nonempty
    have h𝒜₁₂ : Disjoint 𝒜₁ 𝒜₂ := Finset.disjoint_filter.mpr fun _ _ hS1 hS2 => by
      obtain ⟨x, hx⟩ := hS1.1; exact Finset.disjoint_left.mp hdisj (hS1.2 hx) (hS2.2 hx)
    have h𝒜₁ℬ : Disjoint 𝒜₁ ℬ := Finset.disjoint_filter.mpr fun _ _ hS1 hS2 => by
      obtain ⟨x, hx⟩ := hS2.2.1; rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp hdisj (hS1.2 hx.1) hx.2
    have h𝒜₂ℬ : Disjoint 𝒜₂ ℬ := Finset.disjoint_filter.mpr fun _ _ hS1 hS2 => by
      obtain ⟨x, hx⟩ := hS2.1; rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp hdisj hx.2 (hS1.2 hx.1)
    have hsum_bound :
        ∑ S : Finset X, ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ) ≤
          ∑ S : Finset X, ((S.card : ℝ) - (if S ∈ 𝒜₁ then 1 else 0) -
            (if S ∈ 𝒜₂ then 1 else 0) - (if S ∈ ℬ then ((S ∩ C).card : ℝ) else 0)) := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases h1 : S ∈ 𝒜₁
      · have h2 : S ∉ 𝒜₂ := Finset.disjoint_left.mp h𝒜₁₂ h1
        have h3 : S ∉ ℬ := Finset.disjoint_left.mp h𝒜₁ℬ h1
        simp only [h1, h2, h3, ↓reduceIte, sub_zero]
        have hSA := (Finset.mem_filter.mp h1).2
        exact card_symmDiff_le_pred_of_subset_top h₁ hSA.1 hSA.2
      · by_cases h2 : S ∈ 𝒜₂
        · have h3 : S ∉ ℬ := Finset.disjoint_left.mp h𝒜₂ℬ h2
          simp only [h1, h2, h3, ↓reduceIte, sub_zero]
          rw [symmDiff_comm]
          have hSB := (Finset.mem_filter.mp h2).2
          exact card_symmDiff_le_pred_of_subset_top h₂ hSB.1 hSB.2
        · by_cases h3 : S ∈ ℬ
          · simp only [h1, h2, h3, ↓reduceIte, sub_zero]
            have hSℬ := (Finset.mem_filter.mp h3).2
            rw [maximalsFinset_eq_inter_of_nonempty h₁ hSℬ.1,
              maximalsFinset_eq_inter_of_nonempty h₂ hSℬ.2.1]
            have hAB_S : Disjoint (S ∩ A) (S ∩ B) :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
            have hABC_S : Disjoint ((S ∩ A) ∪ (S ∩ B)) (S ∩ C) :=
              Finset.disjoint_union_left.mpr
                ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAC,
                  Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hBC⟩
            have hcard_S : ((S ∩ A) ∪ (S ∩ B)).card + (S ∩ C).card = S.card := by
              rw [← Finset.card_union_of_disjoint hABC_S, ← Finset.inter_union_distrib_left,
                ← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
            have hle : ((S ∩ A) ∪ (S ∩ B)).card ≤ S.card - (S ∩ C).card := by omega
            have hcast : (((S ∩ A) ∪ (S ∩ B)).card : ℝ) ≤ ((S.card - (S ∩ C).card : ℕ) : ℝ) := by
              exact_mod_cast hle
            rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)] at hcast
            rwa [Finset.symmDiff_eq_union hAB_S]
          · simp only [h1, h2, h3, ↓reduceIte, sub_zero]
            exact_mod_cast card_symmDiff_maximalsFinset_le_self S R₁ R₂
    have harith : (2 : ℝ) ^ (Fintype.card X - 2) + 2 ≤ ((2 : ℝ) ^ A.card - 1) +
        ((2 : ℝ) ^ B.card - 1) + (C.card : ℝ) * ((2 : ℝ) ^ A.card - 1) *
          ((2 : ℝ) ^ B.card - 1) * (2 : ℝ) ^ (C.card - 1) := by
      have hcast := Nat.cast_le (α := ℝ) |>.mpr
        (case_c_arith hn4 hAne.card_pos hBne.card_pos hcne.card_pos hsum_card)
      have hpA := Nat.one_le_pow A.card 2 (by norm_num)
      have hpB := Nat.one_le_pow B.card 2 (by norm_num)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hpA, Nat.cast_sub hpB] at hcast
      push_cast at hcast; exact hcast
    have hmin2 : (2 : ℝ) ^ (Fintype.card X / 2) + (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ≤
        2 + (2 : ℝ) ^ (Fintype.card X - 2) + 2 := by
      have hcast : ((2 ^ (Fintype.card X / 2) + 2 ^ ((Fintype.card X + 1) / 2) : ℕ) : ℝ) ≤
          ((2 ^ 2 + 2 ^ (Fintype.card X - 2) : ℕ) : ℝ) := by
        exact_mod_cast two_pow_sum_min (Fintype.card X) 2 (by omega)
      push_cast at hcast; linarith
    have hsumℬ := congrArg (Nat.cast (R := ℝ)) (sum_inter_card_triple hdisj hAC hBC huniv)
    have hpA := Nat.one_le_pow A.card 2 (by norm_num)
    have hpB := Nat.one_le_pow B.card 2 (by norm_num)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpA, Nat.cast_sub hpB] at hsumℬ
    push_cast at hsumℬ
    have hf1 : (Finset.univ.filter fun S : Finset X => S ∈ 𝒜₁) = 𝒜₁ := by ext S; simp
    have hf2 : (Finset.univ.filter fun S : Finset X => S ∈ 𝒜₂) = 𝒜₂ := by ext S; simp
    have hfℬ : (Finset.univ.filter fun S : Finset X => S ∈ ℬ) = ℬ := by ext S; simp
    rw [topDiffDist_eq_sum_card]
    have hrhs : ∑ S : Finset X, ((S.card : ℝ) - (if S ∈ 𝒜₁ then 1 else 0) -
          (if S ∈ 𝒜₂ then 1 else 0) - (if S ∈ ℬ then ((S ∩ C).card : ℝ) else 0)) =
        (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) -
          (((2 : ℝ) ^ A.card - 1) + ((2 : ℝ) ^ B.card - 1) +
            (C.card : ℝ) * ((2 : ℝ) ^ A.card - 1) * ((2 : ℝ) ^ B.card - 1) *
              (2 : ℝ) ^ (C.card - 1)) := by
      simp_rw [Finset.sum_sub_distrib, sum_card_subsets, ← Finset.sum_filter]
      rw [hf1, hf2, hfℬ, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_one, card_powerset_erase_empty A, card_powerset_erase_empty B, hsumℬ]
      ring
    linarith
  · have hA_pos : 1 ≤ A.card := hAne.card_pos
    have hB_pos : 1 ≤ B.card := hBne.card_pos
    have hC_pos : 1 ≤ C.card := hcne.card_pos
    have h3 : Fintype.card X = 3 := by omega
    have hAB_card : (symmDiff A B).card ≤ 2 := by
      calc (symmDiff A B).card ≤ (A ∪ B).card := Finset.card_le_card Finset.symmDiff_subset_union
        _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
        _ ≤ 2 := by omega
    rw [topDiffDist_eq_sum_card]
    calc
      ∑ S : Finset X, ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel)).card : ℝ)
          ≤ ∑ S : Finset X, (if 2 ≤ S.card then (2 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun S _ => ?_
            split_ifs with hS
            · have hSle : S.card ≤ 3 := by simpa [h3] using Finset.card_le_univ S
              rcases Nat.lt_or_eq_of_le hSle with h2 | h3'
              · exact_mod_cast (card_symmDiff_maximalsFinset_le_self S R₁ R₂).trans (by omega)
              · rw [Finset.eq_univ_of_card S (by omega)]; exact_mod_cast hAB_card
            · rw [card_symmDiff_maximalsFinset_le_of_card_le_one (by omega)]; norm_num
      _ = 2 * ((2 : ℝ) ^ Fintype.card X - Fintype.card X - 1) := sum_ite_two_le X
      _ = (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
            (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) := by
            rw [h3]; norm_num

/-- The $D$-diameter of the space $\mathbb{P}_{\mathrm{total}}(X)$ of total preorders on a
finite set $X$ with $n = |X| \ge 2$ equals
$n 2^{n-1} + 2 - 2^{\lfloor n/2 \rfloor} - 2^{\lceil n/2 \rceil}$. -/
theorem theorem_4_1 {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hn : 2 ≤ Fintype.card X) :
    topDiffDiam (totalPreordersSet X) = (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) +
      2 - (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) := by
  obtain ⟨hnonneg, hlow⟩ := theorem_4_1_lower (X := X) hn
  apply le_antisymm _ hlow
  refine topDiffDiam_le_of_forall_dist_le hnonneg fun R₁ h₁ R₂ h₂ => ?_
  rw [mem_totalPreordersSet] at h₁ h₂
  by_cases hne : (maximalsFinset Finset.univ R₁.rel ∩ maximalsFinset Finset.univ R₂.rel).Nonempty
  · exact theorem_4_1_upper_case_a h₁ h₂ hne
  · have hdisj : Disjoint (maximalsFinset Finset.univ R₁.rel) (maximalsFinset Finset.univ R₂.rel) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    by_cases huniv :
        maximalsFinset Finset.univ R₁.rel ∪ maximalsFinset Finset.univ R₂.rel = Finset.univ
    · exact theorem_4_1_upper_case_b h₁ h₂ hdisj huniv
    · have hcne : (Finset.univ \
          (maximalsFinset Finset.univ R₁.rel ∪ maximalsFinset Finset.univ R₂.rel)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
        exact fun hsub => huniv (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
      exact theorem_4_1_upper_case_c h₁ h₂ hdisj hcne

/-! ### Lower Bounds for Preorders and Acyclic Orders -/

/-- Monotonicity of $D$-diameter from total preorders to all preorders. -/
theorem topDiffDiam_totalPreordersSet_le_preordersSet {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] :
    topDiffDiam (totalPreordersSet X) ≤ topDiffDiam (preordersSet X) :=
  topDiffDiam_mono (totalPreordersSet_subset_preordersSet X)

/-- Monotonicity of $D$-diameter from preorders to all acyclic orders. -/
theorem topDiffDiam_preordersSet_le_univ {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] :
    topDiffDiam (preordersSet X) ≤ topDiffDiam (Set.univ : Set (AcyclicOrder X)) :=
  topDiffDiam_mono (Set.subset_univ _)

/-- Lower bound for $\mathrm{diam}_D(\mathbb{P}(X))$ on finite sets with $|X| \ge 2$. -/
theorem lowerBound_diam_preordersSet {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hn : 2 ≤ Fintype.card X) :
    (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
        (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ≤
      topDiffDiam (preordersSet X) :=
  (theorem_4_1 hn).symm.trans_le topDiffDiam_totalPreordersSet_le_preordersSet

/-- Lower bound for $\mathrm{diam}_D(\mathbb{A}(X))$ on finite sets with $|X| \ge 2$. -/
theorem lowerBound_diam_acyclicOrders {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (hn : 2 ≤ Fintype.card X) :
    (Fintype.card X : ℝ) * (2 : ℝ) ^ (Fintype.card X - 1) + 2 -
        (2 : ℝ) ^ (Fintype.card X / 2) - (2 : ℝ) ^ ((Fintype.card X + 1) / 2) ≤
      topDiffDiam (Set.univ : Set (AcyclicOrder X)) :=
  (lowerBound_diam_preordersSet hn).trans topDiffDiam_preordersSet_le_univ

/-! ### Ordered Bell Numbers, Factorial Count, and Cardinality Tables -/

private noncomputable def surjSuccEquiv (n k : ℕ) :
    { f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f } ≃
      ({ f : Fin n → Fin (k + 1) // Function.Surjective f } × Fin (k + 1)) ⊕
        (Fin (k + 1) × { g : Fin n → Fin k // Function.Surjective g }) := by
  classical
  let snoc : (Fin n → Fin (k + 1)) → Fin (k + 1) → Fin (n + 1) → Fin (k + 1) :=
    Fin.snoc (α := fun _ => Fin (k + 1))
  let toFun : { f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f } →
      ({ f : Fin n → Fin (k + 1) // Function.Surjective f } × Fin (k + 1)) ⊕
        (Fin (k + 1) × { g : Fin n → Fin k // Function.Surjective g }) := fun f =>
    let f' : Fin n → Fin (k + 1) := Fin.init f.1
    let p : Fin (k + 1) := f.1 (Fin.last n)
    if hf' : Function.Surjective f' then Sum.inl (⟨f', hf'⟩, p)
    else
      have hne : ∀ i : Fin n, f' i ≠ p := fun i hi => hf' fun y => by
        obtain ⟨j, hj⟩ := f.2 y
        exact Fin.lastCases (fun h => ⟨i, hi.trans h⟩) (fun i' hi' => ⟨i', hi'⟩) j hj
      let g : Fin n → Fin k := fun i => (finSuccAboveEquiv p).symm ⟨f' i, hne i⟩
      have hg : Function.Surjective g := fun b => by
        obtain ⟨j, hj⟩ := f.2 (finSuccAboveEquiv p b).1
        refine Fin.lastCases (fun h => False.elim ((finSuccAboveEquiv p b).2 h.symm))
          (fun i hi => ⟨i, (finSuccAboveEquiv p).injective ?_⟩) j hj
        dsimp only [g]; rw [(finSuccAboveEquiv p).apply_symm_apply]; exact Subtype.ext hi
      Sum.inr (p, ⟨g, hg⟩)
  let invFun : ({ f : Fin n → Fin (k + 1) // Function.Surjective f } × Fin (k + 1)) ⊕
      (Fin (k + 1) × { g : Fin n → Fin k // Function.Surjective g }) →
      { f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f } :=
    Sum.elim
      (fun ⟨f', p⟩ => ⟨snoc f'.1 p, fun y => by
        obtain ⟨i, hi⟩ := f'.2 y; exact ⟨i.castSucc, by simpa [snoc] using hi⟩⟩)
      (fun ⟨p, g⟩ => ⟨snoc (fun i => (finSuccAboveEquiv p (g.1 i)).1) p, fun y => by
        by_cases hyp : y = p
        · subst hyp; exact ⟨Fin.last n, Fin.snoc_last _ _⟩
        · obtain ⟨i, hi⟩ := g.2 ((finSuccAboveEquiv p).symm ⟨y, hyp⟩)
          exact ⟨i.castSucc, by simp [snoc, hi]⟩⟩)
  refine ⟨toFun, invFun, fun ⟨f, hf⟩ => ?_, fun s => ?_⟩
  · dsimp only [toFun]
    split_ifs with hf'
    · exact Subtype.ext (Fin.snoc_init_self f)
    · apply Subtype.ext; ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [invFun, snoc]
      · change (Fin.snoc (α := fun _ => Fin (k + 1)) _ _ i.castSucc).1 = (f i.castSucc).1
        rw [Fin.snoc_castSucc]; simp [Fin.init]
  · rcases s with ⟨⟨f', hf'⟩, p⟩ | ⟨p, ⟨g, hg⟩⟩
    · dsimp only [invFun, Sum.elim_inl, toFun, snoc]
      split_ifs with h
      · simp [Fin.init_snoc, Fin.snoc_last]
      · exact False.elim (h (by simpa [Fin.init_snoc] using hf'))
    · dsimp only [invFun, Sum.elim_inr, toFun, snoc]
      split_ifs with h
      · exfalso
        have hinit : Fin.init (Fin.snoc (α := fun _ => Fin (k + 1))
            (fun i => (finSuccAboveEquiv p (g i)).1) p) =
            fun i => (finSuccAboveEquiv p (g i)).1 := Fin.init_snoc _ _
        rw [hinit] at h
        obtain ⟨i, hi⟩ := h p
        exact (finSuccAboveEquiv p (g i)).2 hi
      · refine congrArg Sum.inr (Prod.ext (by simp) (Subtype.ext (funext fun i => ?_)))
        dsimp only
        simp only [Fin.init_snoc]
        have hq : Fin.snoc (α := fun _ => Fin (k + 1))
            (fun j => (finSuccAboveEquiv p (g j)).1) p (Fin.last n) = p := Fin.snoc_last _ _
        have hlem : ∀ {q : Fin (k + 1)} (_ : q = p) (hne : _),
            (finSuccAboveEquiv q).symm ⟨(finSuccAboveEquiv p (g i)).1, hne⟩ = g i := by
          rintro q rfl hne; exact (finSuccAboveEquiv q).symm_apply_apply (g i)
        exact hlem hq _

private theorem card_surjection_eq_factorial_mul_stirlingSecond (n k : ℕ) :
    Fintype.card { f : Fin n → Fin k // Function.Surjective f } =
      k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.factorial_zero, Nat.stirlingSecond_zero, mul_one, Fintype.card_eq_one_iff]
      exact ⟨⟨Fin.elim0, fun y => Fin.elim0 y⟩,
        fun ⟨_, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ, mul_zero, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_, hf⟩ => let ⟨x, _⟩ := hf 0; Fin.elim0 x⟩
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, mul_zero, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
    | succ k =>
      rw [Fintype.card_congr (surjSuccEquiv n k), Fintype.card_sum, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, ih (k + 1), ih k, Nat.stirlingSecond_succ_succ,
        Nat.factorial_succ]
      ring

private theorem sigma_surj_ext {n : ℕ} {k₁ k₂ : Fin (n + 1)}
    {f₁ : { f : Fin n → Fin k₁ // Function.Surjective f }}
    {f₂ : { f : Fin n → Fin k₂ // Function.Surjective f }}
    (hk : (k₁ : ℕ) = (k₂ : ℕ)) (hf : ∀ x, (f₁.1 x : ℕ) = (f₂.1 x : ℕ)) :
    (⟨k₁, f₁⟩ : (k : Fin (n + 1)) × { f : Fin n → Fin k // Function.Surjective f }) =
      ⟨k₂, f₂⟩ := by
  have hk' : k₁ = k₂ := Fin.ext hk
  subst hk'
  exact congrArg (Sigma.mk k₁) (Subtype.ext (funext fun x => Fin.ext (hf x)))

private noncomputable def totalPreorderEquivSurj (n : ℕ) :
    totalPreordersSet (Fin n) ≃
      (k : Fin (n + 1)) × { f : Fin n → Fin k // Function.Surjective f } := by
  classical
  let reps : totalPreordersSet (Fin n) → Finset (Fin n) := fun R =>
    Finset.univ.filter fun x => ∀ y : Fin n, R.1.sym y x → x ≤ y
  have hrep_ex : ∀ (R : totalPreordersSet (Fin n)) (x : Fin n),
      ∃ r ∈ reps R, R.1.sym r x := fun R x => by
    have htr := AcyclicOrder.isPreorder_def.mp
      (AcyclicOrder.isTotalPreorder_def.mp (mem_totalPreordersSet.mp R.2)).1
    let C := Finset.univ.filter fun y : Fin n => R.1.sym y x
    have hCne : C.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, R.1.sym_refl x⟩⟩
    let r := C.min' hCne
    have hrC := Finset.mem_filter.mp (C.min'_mem hCne)
    have hr_sym : R.1.sym r x := hrC.2
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun y hyr => C.min'_le y ?_⟩, hr_sym⟩
    have hyr' := AcyclicOrder.sym_iff.mp hyr
    have hr_sym' := AcyclicOrder.sym_iff.mp hr_sym
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, AcyclicOrder.sym_iff.mpr
      ⟨(isTransRel_def.mp htr) hyr'.1 hr_sym'.1, (isTransRel_def.mp htr) hr_sym'.2 hyr'.2⟩⟩
  have hrep_uniq : ∀ (R : totalPreordersSet (Fin n)) {r₁ r₂ : Fin n},
      r₁ ∈ reps R → r₂ ∈ reps R → R.1.sym r₁ r₂ → r₁ = r₂ := fun R r₁ r₂ h1 h2 hsym => by
    have h1' := (Finset.mem_filter.mp h1).2 r₂ (AcyclicOrder.sym_iff.mpr
      ⟨(AcyclicOrder.sym_iff.mp hsym).2, (AcyclicOrder.sym_iff.mp hsym).1⟩)
    have h2' := (Finset.mem_filter.mp h2).2 r₁ hsym
    exact le_antisymm h1' h2'
  let rank : ∀ (R : totalPreordersSet (Fin n)), Fin n → Fin (reps R).card := fun R x =>
    ⟨((reps R).filter fun y => R.1.asym y x).card, by
      obtain ⟨r, hr, hrsym⟩ := hrep_ex R x
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have hr' := (Finset.mem_filter.mp (hsub hr)).2
      exact (AcyclicOrder.asym_iff.mp hr').2 (AcyclicOrder.sym_iff.mp hrsym).2⟩
  have hrank_rel : ∀ (R : totalPreordersSet (Fin n)) (x y : Fin n),
      rank R x ≤ rank R y ↔ R.1.rel x y := by
    intro R x y
    have htp := mem_totalPreordersSet.mp R.2
    have htr := AcyclicOrder.isPreorder_def.mp (AcyclicOrder.isTotalPreorder_def.mp htp).1
    have htot := (AcyclicOrder.isTotalPreorder_def.mp htp).2
    have hqt : ∀ ⦃a b c : Fin n⦄, R.1.asym a b → R.1.asym b c → R.1.asym a c := by
      have hqt0 := isTransRel_def.mp (isQuasitransitive_def.mp (isQuasitransitive_of_trans htr))
      simpa [AcyclicOrder.asym_eq_asymPart] using hqt0
    have hlt_card : ∀ {a b : Fin n}, R.1.asym a b → (rank R a : ℕ) < (rank R b : ℕ) := by
      intro a b hab
      obtain ⟨r, hr, hrsym⟩ := hrep_ex R a
      have hrsym' := AcyclicOrder.sym_iff.mp hrsym
      have hab' := AcyclicOrder.asym_iff.mp hab
      dsimp only [rank]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hqt hz.2 hab⟩
      · have hrb : R.1.asym r b := AcyclicOrder.asym_iff.mpr
          ⟨(isTransRel_def.mp htr) hrsym'.1 hab'.1, fun hbr =>
            hab'.2 ((isTransRel_def.mp htr) hbr hrsym'.1)⟩
        have hr_in := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hr, hrb⟩))
        exact (AcyclicOrder.asym_iff.mp hr_in.2).2 hrsym'.2
    have heq_card : ∀ {a b : Fin n}, R.1.sym a b → rank R a = rank R b := by
      intro a b hab
      have hab' := AcyclicOrder.sym_iff.mp hab
      apply Fin.ext; dsimp only [rank]; congr 1; ext z
      simp only [Finset.mem_filter, AcyclicOrder.asym_iff]
      exact ⟨fun ⟨hz, hza, haz⟩ => ⟨hz, (isTransRel_def.mp htr) hza hab'.1,
          fun hbz => haz ((isTransRel_def.mp htr) hab'.1 hbz)⟩,
        fun ⟨hz, hzb, hbz⟩ => ⟨hz, (isTransRel_def.mp htr) hzb hab'.2,
          fun haz => hbz ((isTransRel_def.mp htr) hab'.2 haz)⟩⟩
    constructor
    · intro hle
      by_contra hnot
      have hyx : R.1.asym y x := by
        rcases (isTotalRel_def.mp (AcyclicOrder.isTotal_def.mp htot)) x y with h | h
        · exact False.elim (hnot h)
        · exact AcyclicOrder.asym_iff.mpr ⟨h, hnot⟩
      have hlt := hlt_card hyx; have hle' : (rank R x : ℕ) ≤ (rank R y : ℕ) := hle; omega
    · intro hxy
      by_cases hyx : R.1.rel y x
      · rw [heq_card (AcyclicOrder.sym_iff.mpr ⟨hxy, hyx⟩)]
      · exact (hlt_card (AcyclicOrder.asym_iff.mpr ⟨hxy, hyx⟩)).le
  have hrank_surj : ∀ R : totalPreordersSet (Fin n), Function.Surjective (rank R) := fun R i => by
    let g : { x : Fin n // x ∈ reps R } → Fin (reps R).card := fun x => rank R x.1
    have hginj : Function.Injective g := fun a b hab => Subtype.ext <| by
      apply hrep_uniq R a.2 b.2
      rw [AcyclicOrder.sym_iff, ← hrank_rel, ← hrank_rel]
      exact ⟨hab.le, hab.ge⟩
    have hgsurj : Function.Surjective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by rw [Fintype.card_coe, Fintype.card_fin]⟩ |>.2
    obtain ⟨x, hx⟩ := hgsurj i
    exact ⟨x.1, hx⟩
  refine
    { toFun := fun R =>
        ⟨⟨(reps R).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ (reps R)).trans_eq (Fintype.card_fin n))⟩,
          ⟨rank R, hrank_surj R⟩⟩
      invFun := fun p => ⟨totalPreorderOfRank (fun x => (p.2.1 x : ℕ)),
        mem_totalPreordersSet.mpr (totalPreorderOfRank_isTotalPreorder _)⟩
      left_inv := fun R => Subtype.ext <| AcyclicOrder.ext <| funext fun x => funext fun y =>
        propext (hrank_rel R x y)
      right_inv := fun ⟨k, ⟨f, hf⟩⟩ => by
        let R : totalPreordersSet (Fin n) := ⟨totalPreorderOfRank (fun x => (f x : ℕ)),
          mem_totalPreordersSet.mpr (totalPreorderOfRank_isTotalPreorder _)⟩
        let hbij_reps : { r : Fin n // r ∈ reps R } ≃ Fin k :=
          Equiv.ofBijective (fun r => f r.1)
            ⟨fun r₁ r₂ heq => Subtype.ext <| hrep_uniq R r₁.2 r₂.2
              (totalPreorderOfRank_sym_iff.mpr (congrArg Fin.val heq)),
             fun j => by
              obtain ⟨x, hx⟩ := hf j
              obtain ⟨r, hr, hrsym⟩ := hrep_ex R x
              exact ⟨⟨r, hr⟩, Fin.ext ((totalPreorderOfRank_sym_iff.mp hrsym).trans
                (congrArg Fin.val hx))⟩⟩
        have hcard : (reps R).card = (k : ℕ) := by
          simpa using Fintype.card_congr hbij_reps
        refine sigma_surj_ext hcard fun x => ?_
        dsimp only [rank]
        simp_rw [totalPreorderOfRank_asym_iff]
        have hbij : ((reps R).filter fun y => (f y : ℕ) < (f x : ℕ)).card =
            (Finset.Iio (f x)).card := by
          refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
          · intro y hy; exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hy).2
          · intro y₁ hy₁ y₂ hy₂ heq
            exact hrep_uniq R (Finset.mem_filter.mp hy₁).1 (Finset.mem_filter.mp hy₂).1
              (totalPreorderOfRank_sym_iff.mpr (congrArg Fin.val heq))
          · intro i hi
            obtain ⟨r, hr⟩ := hbij_reps.surjective i
            have hr' : f r.1 = i := hr
            refine ⟨r.1, Finset.mem_filter.mpr ⟨r.2, ?_⟩, hr'⟩
            rw [hr']; exact Fin.lt_def.mp (Finset.mem_Iio.mp hi)
        rw [hbij, Fin.card_Iio] }

/-- Ordered Bell (Fubini) number formula: the number of total preorders on `Fin n` equals
$\sum_{k=0}^n k! \, S(n, k)$. -/
theorem card_totalPreordersSet (n : ℕ) :
    Nat.card (totalPreordersSet (Fin n)) =
      ∑ k ∈ Finset.range (n + 1), k.factorial * Nat.stirlingSecond n k := by
  rw [Nat.card_congr (totalPreorderEquivSurj n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [card_surjection_eq_factorial_mul_stirlingSecond]
  exact Fin.sum_univ_eq_sum_range (fun k => k.factorial * Nat.stirlingSecond n k) (n + 1)

private noncomputable def linearOrderEquivPerm (n : ℕ) :
    linearOrdersSet (Fin n) ≃ Equiv.Perm (Fin n) := by
  classical
  let rank : linearOrdersSet (Fin n) → Fin n → Fin n := fun L x =>
    ⟨(Finset.univ.filter fun y => L.1.asym y x).card,
      (Finset.card_lt_card ⟨Finset.filter_subset (fun y => L.1.asym y x) Finset.univ, fun hsub =>
        L.1.asym_irrefl x (Finset.mem_filter.mp (hsub (Finset.mem_univ x))).2⟩).trans_eq
        (Fintype.card_fin n)⟩
  have hrank_mono : ∀ (L : linearOrdersSet (Fin n)) {x y : Fin n},
      L.1.asym x y → (rank L x : ℕ) < (rank L y : ℕ) := by
    intro L x y hxy
    have htr := AcyclicOrder.isPreorder_def.mp (AcyclicOrder.isPartialOrder_def.mp
      (AcyclicOrder.isLinearOrder_def.mp (mem_linearOrdersSet.mp L.2)).1).1
    have hqt : ∀ ⦃a b c : Fin n⦄, L.1.asym a b → L.1.asym b c → L.1.asym a c := by
      simpa [AcyclicOrder.asym_eq_asymPart] using
        isTransRel_def.mp (isQuasitransitive_def.mp (isQuasitransitive_of_trans htr))
    dsimp only [rank]
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hqt hz hxy
    · exact L.1.asym_irrefl x
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩))).2
  have hrank_inj : ∀ (L : linearOrdersSet (Fin n)), Function.Injective (rank L) := by
    intro L x y hxy
    by_contra hne
    have hlin := mem_linearOrdersSet.mp L.2
    have hanti := AcyclicOrder.isAntisymm_def.mp
      (AcyclicOrder.isPartialOrder_def.mp (AcyclicOrder.isLinearOrder_def.mp hlin).1).2
    have heq : (rank L x : ℕ) = (rank L y : ℕ) := congrArg Fin.val hxy
    rcases (isTotalRel_def.mp (AcyclicOrder.isTotal_def.mp
      (AcyclicOrder.isLinearOrder_def.mp hlin).2)) x y with h1 | h2
    · have := hrank_mono L (AcyclicOrder.asym_iff.mpr
        ⟨h1, fun hyx => hne ((isAntisymmRel_def.mp hanti) x y h1 hyx)⟩); omega
    · have := hrank_mono L (AcyclicOrder.asym_iff.mpr
        ⟨h2, fun hxy' => hne ((isAntisymmRel_def.mp hanti) y x h2 hxy').symm⟩); omega
  refine
    { toFun := fun L => Equiv.ofBijective (rank L)
        ((Fintype.bijective_iff_injective_and_card (rank L)).mpr ⟨hrank_inj L, rfl⟩)
      invFun := fun σ => ⟨totalPreorderOfRank (fun x => (σ x : ℕ)),
        mem_linearOrdersSet.mpr (totalPreorderOfRank_isLinearOrder_of_inj
          fun _ _ h => σ.injective (Fin.ext h))⟩
      left_inv := fun L => Subtype.ext <| AcyclicOrder.ext <| funext fun x => funext fun y =>
        propext ?_
      right_inv := fun σ => Equiv.ext fun x => Fin.ext ?_ }
  · have hlin := mem_linearOrdersSet.mp L.2
    constructor
    · intro hle; by_contra hnot
      have hyx : L.1.asym y x := by
        rcases (isTotalRel_def.mp (AcyclicOrder.isTotal_def.mp
          (AcyclicOrder.isLinearOrder_def.mp hlin).2)) x y with h | h
        · exact False.elim (hnot h)
        · exact AcyclicOrder.asym_iff.mpr ⟨h, hnot⟩
      have := hrank_mono L hyx; have hle' : (rank L x : ℕ) ≤ (rank L y : ℕ) := hle; omega
    · intro hxy
      by_cases heq : x = y
      · subst heq; exact le_rfl
      · exact (hrank_mono L ((AcyclicOrder.asym_eq_of_antisymm_iff
          (AcyclicOrder.isPartialOrder_def.mp (AcyclicOrder.isLinearOrder_def.mp hlin).1).2).mpr
          ⟨hxy, heq⟩)).le
  · change (Finset.univ.filter fun y : Fin n =>
      (totalPreorderOfRank fun z => (σ z : ℕ)).asym y x).card = (σ x : ℕ)
    simp_rw [totalPreorderOfRank_asym_iff]
    have hbij : (Finset.univ.filter fun y : Fin n => (σ y : ℕ) < (σ x : ℕ)).card =
        (Finset.Iio (σ x)).card := by
      refine Finset.card_bij (fun y _ => σ y)
        (fun y hy => Finset.mem_Iio.mpr (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h => σ.injective h) ?_
      intro i hi
      refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
      rw [σ.apply_symm_apply]
      exact Fin.lt_def.mp (Finset.mem_Iio.mp hi)
    rw [hbij, Fin.card_Iio]

/-- Cardinality of the space $\mathbb{L}(\mathrm{Fin}\ n)$ of linear orders on `Fin n`. -/
theorem card_linearOrdersSet (n : ℕ) :
    Nat.card (linearOrdersSet (Fin n)) = n.factorial := by
  rw [Nat.card_congr (linearOrderEquivPerm n), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

private theorem table1_row {n dP p dL f : ℕ} (hn : 2 ≤ n)
    (hgeP : 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ n * 2 ^ (n - 1) + 2)
    (hdP : n * 2 ^ (n - 1) + 2 - (2 ^ (n / 2) + 2 ^ ((n + 1) / 2)) = dP)
    (hp : ∑ k ∈ Finset.range (n + 1), k.factorial * Nat.stirlingSecond n k = p)
    (hgeL : n + 1 ≤ 2 ^ n) (hdL : 2 * (2 ^ n - (n + 1)) = dL) (hf : n.factorial = f) :
    topDiffDiam (totalPreordersSet (Fin n)) = dP ∧ Nat.card (totalPreordersSet (Fin n)) = p ∧
      topDiffDiam (linearOrdersSet (Fin n)) = dL ∧ Nat.card (linearOrdersSet (Fin n)) = f := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h41 := theorem_4_1 (X := Fin n) (by simpa using hn)
    simp only [Fintype.card_fin] at h41; rw [h41]
    have hcast : ((n * 2 ^ (n - 1) + 2 - (2 ^ (n / 2) + 2 ^ ((n + 1) / 2)) : ℕ) : ℝ) =
        (dP : ℝ) := by exact_mod_cast hdP
    rw [Nat.cast_sub hgeP] at hcast; push_cast at hcast; linarith
  · rw [card_totalPreordersSet, hp]
  · have hdi1 := topDiffDiam_linearOrdersSet (X := Fin n) (by simpa using hn)
    simp only [Fintype.card_fin] at hdi1; rw [hdi1]
    have hcast : ((2 * (2 ^ n - (n + 1)) : ℕ) : ℝ) = (dL : ℝ) := by exact_mod_cast hdL
    rw [Nat.cast_mul, Nat.cast_sub hgeL] at hcast; push_cast at hcast; linarith
  · rw [card_linearOrdersSet, hf]

/-- Exact values of `diam_D(ℙ_total(Fin n))`, `|ℙ_total(Fin n)|`, `diam_D(𝕃(Fin n))`, and
`n!` for `2 ≤ n ≤ 10`. -/
theorem table_1_values :
    (topDiffDiam (totalPreordersSet (Fin 2)) = 2 ∧ Nat.card (totalPreordersSet (Fin 2)) = 3 ∧
      topDiffDiam (linearOrdersSet (Fin 2)) = 2 ∧ Nat.card (linearOrdersSet (Fin 2)) = 2) ∧
    (topDiffDiam (totalPreordersSet (Fin 3)) = 8 ∧ Nat.card (totalPreordersSet (Fin 3)) = 13 ∧
      topDiffDiam (linearOrdersSet (Fin 3)) = 8 ∧ Nat.card (linearOrdersSet (Fin 3)) = 6) ∧
    (topDiffDiam (totalPreordersSet (Fin 4)) = 26 ∧ Nat.card (totalPreordersSet (Fin 4)) = 75 ∧
      topDiffDiam (linearOrdersSet (Fin 4)) = 22 ∧ Nat.card (linearOrdersSet (Fin 4)) = 24) ∧
    (topDiffDiam (totalPreordersSet (Fin 5)) = 70 ∧ Nat.card (totalPreordersSet (Fin 5)) = 541 ∧
      topDiffDiam (linearOrdersSet (Fin 5)) = 52 ∧ Nat.card (linearOrdersSet (Fin 5)) = 120) ∧
    (topDiffDiam (totalPreordersSet (Fin 6)) = 178 ∧
      Nat.card (totalPreordersSet (Fin 6)) = 4683 ∧
      topDiffDiam (linearOrdersSet (Fin 6)) = 114 ∧ Nat.card (linearOrdersSet (Fin 6)) = 720) ∧
    (topDiffDiam (totalPreordersSet (Fin 7)) = 426 ∧
      Nat.card (totalPreordersSet (Fin 7)) = 47293 ∧
      topDiffDiam (linearOrdersSet (Fin 7)) = 240 ∧ Nat.card (linearOrdersSet (Fin 7)) = 5040) ∧
    (topDiffDiam (totalPreordersSet (Fin 8)) = 994 ∧
      Nat.card (totalPreordersSet (Fin 8)) = 545835 ∧
      topDiffDiam (linearOrdersSet (Fin 8)) = 494 ∧ Nat.card (linearOrdersSet (Fin 8)) = 40320) ∧
    (topDiffDiam (totalPreordersSet (Fin 9)) = 2258 ∧
      Nat.card (totalPreordersSet (Fin 9)) = 7087261 ∧
      topDiffDiam (linearOrdersSet (Fin 9)) = 1004 ∧ Nat.card (linearOrdersSet (Fin 9)) = 362880) ∧
    (topDiffDiam (totalPreordersSet (Fin 10)) = 5058 ∧
      Nat.card (totalPreordersSet (Fin 10)) = 102247563 ∧
      topDiffDiam (linearOrdersSet (Fin 10)) = 2026 ∧
      Nat.card (linearOrdersSet (Fin 10)) = 3628800) :=
  ⟨table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide),
   table1_row (by norm_num) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num) (by decide)⟩

end

end Papers.arxiv_2203_04418
