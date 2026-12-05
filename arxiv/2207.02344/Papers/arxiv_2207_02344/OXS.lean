module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Kupfer, Noam Nisan, "Finding a Hidden
   Edge", arXiv:2207.02344, https://arxiv.org/abs/2207.02344. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.GrossSubstitutes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2207_02344.Defs
public import Papers.arxiv_2207_02344.SpecialFamiliesDet

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finding a Hidden Edge: OXS Maximization under Cardinality Constraint (Appendix A)

Formalization of Appendix A (`main.tex:734-761`) of Ron Kupfer and Noam Nisan,
*"Finding a Hidden Edge"* (`arXiv:2207.02344`).

We define assignment (OXS) valuations as the convolution of `r` unit-demand valuations built
directly on `Cslib.GameTheory.CombinatorialAuction.unitDemandValuation`, prove the `k = 2`
capping property for 2-unit-demand OXS valuations, prove that the graph of maximum-value pairs is
an Overlapping-Product graph (Proposition, `main.tex:749-759`), and deduce the `n ⌈log₂ n⌉ + 1`
non-adaptive value-query upper bound (Corollary, `main.tex:760`).

## Main definitions

* `oxsValuation`: convolution of `r` unit-demand valuations (`main.tex:742-746`).
* `oxsMaxPairGraph`: graph of item pairs achieving the maximum bundle value for a 2-unit-demand
  OXS valuation (`main.tex:749-750`).
* `DetNonAdaptiveValueAlg`: deterministic non-adaptive value-query algorithm model.
* `oxsMaxPairValueAlg`: non-adaptive value-query algorithm finding an optimal pair in
  `≤ n ⌈log₂ n⌉ + 1` value queries.

## Main results

* `oxsValuation_two_capped`: 2-unit-demand OXS valuations are capped at cardinality `k = 2`.
* `prop_oxs_overlapping_product`: Appendix A Proposition (`main.tex:749-759`).
* `cor_oxs_value_queries`: Appendix A Corollary (`main.tex:760`).
-/

public section

namespace Papers.arxiv_2207_02344

section OXSValuations

open Cslib.GameTheory.CombinatorialAuction

/-- An assignment (OXS) valuation on item set `M`: the convolution of `r` unit-demand valuations
`u_i = unitDemandValuation (w i)` (`main.tex:742-746`):
`f(S) = max_{S_1 ⊔ ... ⊔ S_r = S} ∑_i u_i(S_i)`. -/
noncomputable def oxsValuation {M : Type*} [Fintype M] [DecidableEq M] {r : ℕ} [NeZero r]
    (w : Fin r → M → ℝ) (S : Finset M) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := M → Fin r)) fun assign =>
    ∑ i : Fin r, unitDemandValuation (w i) (S.filter fun m => assign m = i)

/-- Monotonicity of OXS valuations. -/
lemma oxsValuation_monotone {M : Type*} [Fintype M] [DecidableEq M] {r : ℕ} [NeZero r]
    (w : Fin r → M → ℝ) : Monotone (oxsValuation w) := by
  intro S T hST
  unfold oxsValuation
  refine Finset.sup'_le _ _ fun assign _ => ?_
  refine le_trans ?_ (Finset.le_sup' (f := fun a : M → Fin r =>
    ∑ i : Fin r, unitDemandValuation (w i) (T.filter fun m => a m = i)) (Finset.mem_univ assign))
  exact Finset.sum_le_sum fun i _ =>
    unitDemandValuation_monotone (w i) (Finset.filter_subset_filter _ hST)

/-- Nonnegative-clamped weight `max (w m) 0` induces the exact same `unitDemandValuation`. -/
private lemma unitDemandValuation_eq_max_zero {M : Type*} (w : M → ℝ) (S : Finset M) :
    unitDemandValuation w S = unitDemandValuation (fun m => max (w m) 0) S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [unitDemandValuation_empty, unitDemandValuation_empty]
  | insert a s _ ih =>
    rw [unitDemandValuation_insert, unitDemandValuation_insert, ih]
    have hnn : 0 ≤ unitDemandValuation (fun m => max (w m) 0) s :=
      unitDemandValuation_nonneg _ s
    exact (max_assoc (w a) 0 _).trans (by rw [max_eq_right hnn]) |>.symm

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Closed-form pair value of a 2-unit-demand OXS valuation on distinct items `x ≠ y`. -/
lemma oxsValuation_pair_eq {M : Type*} [Fintype M] [DecidableEq M]
    (w₁ w₂ : M → ℝ) {x y : M} (hxy : x ≠ y) :
    oxsValuation ![w₁, w₂] ({x, y} : Finset M) =
      max (max (w₁ x) 0 + max (w₂ y) 0) (max (w₁ y) 0 + max (w₂ x) 0) := by
  unfold oxsValuation
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun assign _ => ?_
    rw [Fin.sum_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set S₁ := ({x, y} : Finset M).filter fun m => assign m = 0
    set S₂ := ({x, y} : Finset M).filter fun m => assign m = 1
    have hcases : (assign x = 0 ∨ assign x = 1) ∧ (assign y = 0 ∨ assign y = 1) :=
      ⟨fin_two_cases (assign x), fin_two_cases (assign y)⟩
    rcases hcases with ⟨hx0 | hx1, hy0 | hy1⟩
    · have hS₁ : S₁ = {x, y} := by
        ext m; simp only [S₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      have hS₂ : S₂ = ∅ := by
        ext m; simp only [S₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> simp [hx0, hy0]
      rw [hS₁, hS₂, unitDemandValuation_empty, add_zero, unitDemandValuation_insert,
        unitDemandValuation_singleton]
      have h1 : w₁ x ≤ max (w₁ x) 0 + max (w₂ y) 0 := by
        linarith [le_max_left (w₁ x) 0, le_max_right (w₂ y) 0]
      have h2 : max (w₁ y) 0 ≤ max (w₁ y) 0 + max (w₂ x) 0 := by
        linarith [le_max_right (w₂ x) 0]
      exact max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _))
    · have hS₁ : S₁ = {x} := by
        ext m; simp only [S₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · rfl
          · simp [hy1] at hm
        · rintro rfl; exact ⟨Or.inl rfl, hx0⟩
      have hS₂ : S₂ = {y} := by
        ext m; simp only [S₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · simp [hx0] at hm
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hy1⟩
      rw [hS₁, hS₂, unitDemandValuation_singleton, unitDemandValuation_singleton]
      exact le_max_left _ _
    · have hS₁ : S₁ = {y} := by
        ext m; simp only [S₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · simp [hx1] at hm
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hy0⟩
      have hS₂ : S₂ = {x} := by
        ext m; simp only [S₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · rfl
          · simp [hy0] at hm
        · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
      rw [hS₁, hS₂, unitDemandValuation_singleton, unitDemandValuation_singleton]
      exact le_max_right _ _
    · have hS₁ : S₁ = ∅ := by
        ext m; simp only [S₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> simp [hx1, hy1]
      have hS₂ : S₂ = {x, y} := by
        ext m; simp only [S₂, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      rw [hS₁, hS₂, unitDemandValuation_empty, zero_add, unitDemandValuation_insert,
        unitDemandValuation_singleton]
      have h1 : w₂ x ≤ max (w₁ y) 0 + max (w₂ x) 0 := by
        linarith [le_max_right (w₁ y) 0, le_max_left (w₂ x) 0]
      have h2 : max (w₂ y) 0 ≤ max (w₁ x) 0 + max (w₂ y) 0 := by
        linarith [le_max_right (w₁ x) 0]
      exact max_le (le_trans h1 (le_max_right _ _)) (le_trans h2 (le_max_left _ _))
  · refine max_le ?_ ?_
    · let assign : M → Fin 2 := fun m => if m = x then 0 else 1
      have hle := Finset.le_sup' (f := fun a : M → Fin 2 =>
        ∑ i : Fin 2, unitDemandValuation (![w₁, w₂] i)
          (({x, y} : Finset M).filter fun m => a m = i)) (Finset.mem_univ assign)
      refine le_trans ?_ hle
      rw [Fin.sum_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hS₁ : ({x, y} : Finset M).filter (fun m => assign m = 0) = {x} := by
        ext m; simp only [assign, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hm⟩; by_contra hne; simp [hne] at hm
        · rintro rfl; simp
      have hS₂ : ({x, y} : Finset M).filter (fun m => assign m = 1) = {y} := by
        ext m; simp only [assign, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · simp at hm
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [hxy.symm]⟩
      rw [hS₁, hS₂, unitDemandValuation_singleton, unitDemandValuation_singleton]
    · let assign : M → Fin 2 := fun m => if m = y then 0 else 1
      have hle := Finset.le_sup' (f := fun a : M → Fin 2 =>
        ∑ i : Fin 2, unitDemandValuation (![w₁, w₂] i)
          (({x, y} : Finset M).filter fun m => a m = i)) (Finset.mem_univ assign)
      refine le_trans ?_ hle
      rw [Fin.sum_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hS₁ : ({x, y} : Finset M).filter (fun m => assign m = 0) = {y} := by
        ext m; simp only [assign, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hm⟩; by_contra hne; simp [hne] at hm
        · rintro rfl; simp
      have hS₂ : ({x, y} : Finset M).filter (fun m => assign m = 1) = {x} := by
        ext m; simp only [assign, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · rfl
          · simp at hm
        · rintro rfl; exact ⟨Or.inl rfl, by simp [hxy]⟩
      rw [hS₁, hS₂, unitDemandValuation_singleton, unitDemandValuation_singleton]

/-- Capping at `k = 2` for any 2-unit-demand OXS valuation (`main.tex:736, 748`):
for every bundle `S` with `|S| ≥ 2`, there exists a pair `{x, y} ⊆ S` (`x ≠ y`) whose value
equals `f(S)`, and every pair `{a, b} ⊆ S` has `f({a, b}) ≤ f(S)`. -/
theorem oxsValuation_two_capped {M : Type*} [Fintype M] [DecidableEq M]
    (w₁ w₂ : M → ℝ) {S : Finset M} (hS : 2 ≤ S.card) :
    (∀ x ∈ S, ∀ y ∈ S, oxsValuation ![w₁, w₂] {x, y} ≤ oxsValuation ![w₁, w₂] S) ∧
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ oxsValuation ![w₁, w₂] {x, y} = oxsValuation ![w₁, w₂] S := by
  refine ⟨fun x hx y hy => oxsValuation_monotone ![w₁, w₂] (by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hx
    · rw [Finset.mem_singleton.mp hm']; exact hy), ?_⟩
  obtain ⟨assign, _, hmax⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := M → Fin 2))
    (fun a : M → Fin 2 => ∑ i : Fin 2,
      unitDemandValuation (![w₁, w₂] i) (S.filter fun m => a m = i))
  have hf_eq : oxsValuation ![w₁, w₂] S =
      unitDemandValuation w₁ (S.filter fun m => assign m = 0) +
      unitDemandValuation w₂ (S.filter fun m => assign m = 1) := by
    unfold oxsValuation
    rw [hmax, Fin.sum_univ_two]
    rfl
  set S₁ := S.filter fun m => assign m = 0
  set S₂ := S.filter fun m => assign m = 1
  have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
  have hS₂_sub : S₂ ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h0 := (Finset.mem_filter.mp hm1).2
    have h1 := (Finset.mem_filter.mp hm2).2
    rw [h0] at h1; cases h1
  have hpair_ge : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      oxsValuation ![w₁, w₂] S ≤ oxsValuation ![w₁, w₂] {x, y} := by
    by_cases h1 : S₁.Nonempty
    · rw [unitDemandValuation_eq_max_zero w₁ S₁] at hf_eq
      obtain ⟨x, hx1, hx_eq⟩ := exists_mem_unitDemandValuation_eq
        (w := fun m => max (w₁ m) 0) (fun m => le_max_right _ _) h1
      by_cases h2 : S₂.Nonempty
      · rw [unitDemandValuation_eq_max_zero w₂ S₂] at hf_eq
        obtain ⟨y, hy2, hy_eq⟩ := exists_mem_unitDemandValuation_eq
          (w := fun m => max (w₂ m) 0) (fun m => le_max_right _ _) h2
        have hxy : x ≠ y := fun hEq => Finset.disjoint_left.mp hdisj hx1 (hEq ▸ hy2)
        refine ⟨x, hS₁_sub hx1, y, hS₂_sub hy2, hxy, ?_⟩
        rw [oxsValuation_pair_eq w₁ w₂ hxy, hf_eq, hx_eq, hy_eq]
        exact le_max_left _ _
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        rw [h2, unitDemandValuation_empty, add_zero, hx_eq] at hf_eq
        obtain ⟨y, hyS, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
        refine ⟨x, hS₁_sub hx1, y, hyS, hyx.symm, ?_⟩
        rw [oxsValuation_pair_eq w₁ w₂ hyx.symm, hf_eq]
        refine le_trans ?_ (le_max_left _ _)
        linarith [le_max_right (w₂ y) 0]
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have h2 : S₂.Nonempty := by
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        refine ⟨a, Finset.mem_filter.mpr ⟨haS, ?_⟩⟩
        rcases fin_two_cases (assign a) with h0 | h1'
        · exfalso
          have : a ∈ S₁ := Finset.mem_filter.mpr ⟨haS, h0⟩
          rw [h1] at this; exact Finset.notMem_empty a this
        · exact h1'
      rw [h1, unitDemandValuation_empty, zero_add, unitDemandValuation_eq_max_zero w₂ S₂] at hf_eq
      obtain ⟨y, hy2, hy_eq⟩ := exists_mem_unitDemandValuation_eq
        (w := fun m => max (w₂ m) 0) (fun m => le_max_right _ _) h2
      obtain ⟨x, hxS, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) y
      refine ⟨x, hxS, y, hS₂_sub hy2, hxy, ?_⟩
      rw [oxsValuation_pair_eq w₁ w₂ hxy, hf_eq, hy_eq]
      refine le_trans ?_ (le_max_left _ _)
      linarith [le_max_right (w₁ x) 0]
  rcases hpair_ge with ⟨x, hx, y, hy, hxy, hge⟩
  have hle : oxsValuation ![w₁, w₂] {x, y} ≤ oxsValuation ![w₁, w₂] S :=
    oxsValuation_monotone ![w₁, w₂] (by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hx
      · rw [Finset.mem_singleton.mp hm']; exact hy)
  exact ⟨x, hx, y, hy, hxy, le_antisymm hle hge⟩

/-- Graph induced by maximum-value pairs of a 2-unit-demand OXS valuation (`main.tex:749-750`). -/
@[expose] noncomputable def oxsMaxPairGraph {M : Type*} [Fintype M] [DecidableEq M]
    (w₁ w₂ : M → ℝ) : SimpleGraph M where
  Adj x y := x ≠ y ∧ oxsValuation ![w₁, w₂] ({x, y} : Finset M) =
    oxsValuation ![w₁, w₂] (Finset.univ : Finset M)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Appendix A, Proposition** (`main.tex:749-759`):
Given an OXS valuation described by two unit-demand valuations, the graph induced by pairs of
items of maximal value as a bundle is an Overlapping-Product graph. -/
theorem prop_oxs_overlapping_product {M : Type*} [Fintype M] [DecidableEq M]
    (hM : 2 ≤ Fintype.card M) (w₁ w₂ : M → ℝ) :
    IsOverlappingProductGraph (oxsMaxPairGraph w₁ w₂) := by
  let u₁ : M → ℝ := fun m => max (w₁ m) 0
  let u₂ : M → ℝ := fun m => max (w₂ m) 0
  have huniv_ne : (Finset.univ : Finset M).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  let a₁ : ℝ := Finset.univ.sup' huniv_ne u₁
  let a₂ : ℝ := Finset.univ.sup' huniv_ne u₂
  have hu₁_le : ∀ m : M, u₁ m ≤ a₁ := fun m => Finset.le_sup' u₁ (Finset.mem_univ m)
  have hu₂_le : ∀ m : M, u₂ m ≤ a₂ := fun m => Finset.le_sup' u₂ (Finset.mem_univ m)
  let A₁ : Finset M := Finset.univ.filter fun m => u₁ m = a₁
  let A₂ : Finset M := Finset.univ.filter fun m => u₂ m = a₂
  have hA₁_ne : A₁.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' huniv_ne u₁
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.symm⟩⟩
  have hA₂_ne : A₂.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' huniv_ne u₂
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.symm⟩⟩
  have hcap := oxsValuation_two_capped w₁ w₂ (S := Finset.univ) (by rw [Finset.card_univ]; exact hM)
  by_cases hcase : ∃ x ∈ A₁, ∃ y ∈ A₂, x ≠ y
  · -- Case 1: there exists a distinct pair `(x, y) ∈ A₁ × A₂`, so `vMax = a₁ + a₂`
    rcases hcase with ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩
    have hvMax : oxsValuation ![w₁, w₂] Finset.univ = a₁ + a₂ := by
      apply le_antisymm
      · rcases hcap.2 with ⟨x, _, y, _, hxy, hEq⟩
        rw [← hEq, oxsValuation_pair_eq w₁ w₂ hxy]
        exact max_le (add_le_add (hu₁_le x) (hu₂_le y)) (add_le_add (hu₁_le y) (hu₂_le x))
      · have hle := hcap.1 x₀ (Finset.mem_univ _) y₀ (Finset.mem_univ _)
        rw [oxsValuation_pair_eq w₁ w₂ hxy₀] at hle
        have hx0_eq : u₁ x₀ = a₁ := (Finset.mem_filter.mp hx₀).2
        have hy0_eq : u₂ y₀ = a₂ := (Finset.mem_filter.mp hy₀).2
        exact le_trans (by linarith [le_max_left (u₁ x₀ + u₂ y₀) (u₁ y₀ + u₂ x₀)]) hle
    refine ⟨A₁, A₂, fun x y => ?_⟩
    change (x ≠ y ∧ oxsValuation ![w₁, w₂] {x, y} = oxsValuation ![w₁, w₂] Finset.univ) ↔ _
    constructor
    · rintro ⟨hxy, hEq⟩
      refine ⟨hxy, ?_⟩
      rw [oxsValuation_pair_eq w₁ w₂ hxy, hvMax] at hEq
      have h1 : u₁ x + u₂ y ≤ a₁ + a₂ := add_le_add (hu₁_le x) (hu₂_le y)
      have h2 : u₁ y + u₂ x ≤ a₁ + a₂ := add_le_add (hu₁_le y) (hu₂_le x)
      rcases max_choice (u₁ x + u₂ y) (u₁ y + u₂ x) with hm | hm
      · left
        have hsum : u₁ x + u₂ y = a₁ + a₂ := hm.symm.trans hEq
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hu₁_le x, hu₂_le y]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hu₁_le x, hu₂_le y]⟩⟩
      · right
        have hsum : u₁ y + u₂ x = a₁ + a₂ := hm.symm.trans hEq
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hu₁_le y, hu₂_le x]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hu₁_le y, hu₂_le x]⟩⟩
    · rintro ⟨hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · refine ⟨hxy, ?_⟩
        rw [oxsValuation_pair_eq w₁ w₂ hxy, hvMax]
        have hx' : u₁ x = a₁ := (Finset.mem_filter.mp hx).2
        have hy' : u₂ y = a₂ := (Finset.mem_filter.mp hy).2
        apply le_antisymm
        · exact max_le (add_le_add (hu₁_le x) (hu₂_le y)) (add_le_add (hu₁_le y) (hu₂_le x))
        · exact le_trans (by linarith) (le_max_left (u₁ x + u₂ y) (u₁ y + u₂ x))
      · refine ⟨hxy, ?_⟩
        rw [oxsValuation_pair_eq w₁ w₂ hxy, hvMax]
        have hx' : u₂ x = a₂ := (Finset.mem_filter.mp hx).2
        have hy' : u₁ y = a₁ := (Finset.mem_filter.mp hy).2
        apply le_antisymm
        · exact max_le (add_le_add (hu₁_le x) (hu₂_le y)) (add_le_add (hu₁_le y) (hu₂_le x))
        · exact le_trans (by linarith) (le_max_right (u₁ x + u₂ y) (u₁ y + u₂ x))
  · -- Case 2: `A₁ = A₂ = {x₀}`, so every optimal pair contains `x₀` (star graph)
    push Not at hcase
    obtain ⟨x₀, hx₀⟩ := hA₁_ne
    obtain ⟨y₀, hy₀⟩ := hA₂_ne
    have hxy0 : x₀ = y₀ := hcase x₀ hx₀ y₀ hy₀
    subst hxy0
    have hA₁_uniq : ∀ z, z ∈ A₁ → z = x₀ := fun z hz => hcase z hz x₀ hy₀
    have hA₂_uniq : ∀ z, z ∈ A₂ → z = x₀ := fun z hz => (hcase x₀ hx₀ z hz).symm
    have hx0_u1 : u₁ x₀ = a₁ := (Finset.mem_filter.mp hx₀).2
    have hx0_u2 : u₂ x₀ = a₂ := (Finset.mem_filter.mp hy₀).2
    have hlt1 : ∀ z, z ≠ x₀ → u₁ z < a₁ := by
      intro z hz
      exact lt_of_le_of_ne (hu₁_le z) fun hEq =>
        hz (hA₁_uniq z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩))
    have hlt2 : ∀ z, z ≠ x₀ → u₂ z < a₂ := by
      intro z hz
      exact lt_of_le_of_ne (hu₂_le z) fun hEq =>
        hz (hA₂_uniq z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩))
    let M' : Finset M := Finset.univ.erase x₀
    have hM'_ne : M'.Nonempty := by
      obtain ⟨z, _, hzx⟩ := Finset.exists_mem_ne (by rw [Finset.card_univ]; omega :
        1 < (Finset.univ : Finset M).card) x₀
      exact ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ _⟩⟩
    let B : Finset M := M'.filter fun z =>
      oxsValuation ![w₁, w₂] {x₀, z} = oxsValuation ![w₁, w₂] Finset.univ
    refine ⟨{x₀}, B, fun x y => ?_⟩
    change (x ≠ y ∧ oxsValuation ![w₁, w₂] {x, y} = oxsValuation ![w₁, w₂] Finset.univ) ↔ _
    constructor
    · rintro ⟨hxy, hEq⟩
      refine ⟨hxy, ?_⟩
      by_cases hx : x = x₀
      · subst hx
        left
        refine ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨?_, hEq⟩⟩
        exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩
      · by_cases hy : y = x₀
        · subst hy
          right
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩, ?_⟩,
            Finset.mem_singleton_self _⟩
          rw [Finset.pair_comm]; exact hEq
        · exfalso
          have hpair_lt : oxsValuation ![w₁, w₂] {x, y} < oxsValuation ![w₁, w₂] {x₀, y} := by
            rw [oxsValuation_pair_eq w₁ w₂ hxy, oxsValuation_pair_eq w₁ w₂ (Ne.symm hy)]
            have h1 : u₁ x + u₂ y < u₁ x₀ + u₂ y := by linarith [hlt1 x hx, hx0_u1]
            have h2 : u₁ y + u₂ x < u₁ y + u₂ x₀ := by linarith [hlt2 x hx, hx0_u2]
            exact max_lt (lt_of_lt_of_le h1 (le_max_left _ _))
              (lt_of_lt_of_le h2 (le_max_right _ _))
          have hle := hcap.1 x₀ (Finset.mem_univ _) y (Finset.mem_univ _)
          linarith
    · rintro ⟨hxy, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨Finset.mem_singleton.mp hx ▸ hxy, (Finset.mem_filter.mp hy).2⟩
      · rw [Finset.mem_singleton.mp hy, Finset.pair_comm]
        exact ⟨Finset.mem_singleton.mp hy ▸ hxy, (Finset.mem_filter.mp hx).2⟩

/-- A deterministic non-adaptive value-query algorithm over bundles `S ⊆ M` (Appendix A). -/
@[ext]
structure DetNonAdaptiveValueAlg (M α : Type*) where
  /-- Number of bundle value queries asked in parallel. -/
  numQueries : ℕ
  /-- Bundles queried in parallel. -/
  queries : Fin numQueries → Finset M
  /-- Decoder mapping the real-valued query answers to an output. -/
  decode : (Fin numQueries → ℝ) → α

/-- Evaluate a deterministic non-adaptive value-query algorithm on valuation `f`. -/
@[expose] def DetNonAdaptiveValueAlg.eval {M α : Type*} (alg : DetNonAdaptiveValueAlg M α)
    (f : Finset M → ℝ) : α :=
  alg.decode (fun i => f (alg.queries i))

/-- Non-adaptive value-query algorithm for maximizing a 2-unit-demand OXS valuation under
cardinality constraint `k = 2` (Appendix A Corollary, `main.tex:760`): asks `f(M)` plus the
`≤ n ⌈log₂ n⌉` queries of `detOverlappingProductAlg M`. -/
noncomputable def oxsMaxPairValueAlg (M : Type*) [Fintype M] :
    DetNonAdaptiveValueAlg M (Option (Sym2 M)) :=
  let base := detOverlappingProductAlg M
  { numQueries := base.numQueries + 1
    queries := Fin.cons Finset.univ base.queries
    decode := fun vals =>
      base.decode fun i =>
        if (base.queries i).card ≤ 1 then false
        else decide (vals i.succ = vals 0) }

/-- **Appendix A, Corollary** (`main.tex:760`):
For `|M| ≥ 2`, `oxsMaxPairValueAlg M` makes at most `n ⌈log₂ n⌉ + 1` non-adaptive value queries
and, for every 2-unit-demand OXS valuation `f = oxsValuation ![w₁, w₂]`, outputs a pair of
distinct items `s(x, y)` maximizing `f` over all pairs (achieving `f(Finset.univ)`). -/
theorem cor_oxs_value_queries (M : Type*) [Fintype M] [DecidableEq M]
    (hM : 2 ≤ Fintype.card M) :
    (oxsMaxPairValueAlg M).numQueries ≤
      Fintype.card M * Nat.ceil (Real.logb 2 (Fintype.card M : ℝ)) + 1 ∧
    ∀ w₁ w₂ : M → ℝ,
      ∃ x y : M, x ≠ y ∧
        (oxsMaxPairValueAlg M).eval (oxsValuation ![w₁, w₂]) = some s(x, y) ∧
        oxsValuation ![w₁, w₂] {x, y} = oxsValuation ![w₁, w₂] Finset.univ ∧
        ∀ a b : M, oxsValuation ![w₁, w₂] {a, b} ≤ oxsValuation ![w₁, w₂] {x, y} := by
  have hbase := lemma_det_overlapping_product_upper M (by omega)
  refine ⟨by
    change (detOverlappingProductAlg M).numQueries + 1 ≤ _
    exact Nat.add_le_add_right hbase.1 1, fun w₁ w₂ => ?_⟩
  let f := oxsValuation ![w₁, w₂]
  let G := oxsMaxPairGraph w₁ w₂
  have hcap := oxsValuation_two_capped w₁ w₂ (S := Finset.univ) (by rw [Finset.card_univ]; exact hM)
  have hbits : ∀ i : Fin (detOverlappingProductAlg M).numQueries,
      (if ((detOverlappingProductAlg M).queries i).card ≤ 1 then false
        else decide (f ((detOverlappingProductAlg M).queries i) = f Finset.univ)) =
      isQuery G ((detOverlappingProductAlg M).queries i) := by
    intro i
    set S := (detOverlappingProductAlg M).queries i
    split_ifs with hle1
    · symm
      rw [isQuery_eq_false_iff]
      intro x hx y hy hxy
      exact hxy.1 (Finset.card_le_one.mp hle1 x hx y hy)
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, isQuery_eq_true_iff]
      have hS2 : 2 ≤ S.card := by omega
      have hcapS := oxsValuation_two_capped w₁ w₂ hS2
      constructor
      · intro hEq
        rcases hcapS.2 with ⟨x, hx, y, hy, hxy, hpair⟩
        exact ⟨x, hx, y, hy, hxy, hpair.trans hEq⟩
      · rintro ⟨x, hx, y, hy, _, hpair⟩
        exact le_antisymm
          (oxsValuation_monotone ![w₁, w₂] (Finset.subset_univ S))
          (by dsimp only [f]; rw [← hpair]; exact hcapS.1 x hx y hy)
  have heval : (oxsMaxPairValueAlg M).eval f = (detOverlappingProductAlg M).eval G := by
    unfold oxsMaxPairValueAlg DetNonAdaptiveValueAlg.eval
    dsimp only
    rw [DetNonAdaptiveAlg.eval_eq_decode]
    congr 1
    funext i
    rw [DetNonAdaptiveAlg.answers_apply]
    simpa [Fin.cons_zero, Fin.cons_succ] using hbits i
  have hG_ne : G.edgeSet.Nonempty := by
    rcases hcap.2 with ⟨x, _, y, _, hxy, hEq⟩
    exact ⟨s(x, y), hxy, hEq⟩
  have hfe := hbase.2 G (prop_oxs_overlapping_product hM w₁ w₂)
  rcases (findsEdge_iff_of_nonempty hG_ne _).mp hfe with ⟨e, heG, hdec⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases heG with ⟨hxy, hEq⟩
    refine ⟨x, y, hxy, heval.trans hdec, hEq, fun a b => ?_⟩
    rw [hEq]
    exact hcap.1 a (Finset.mem_univ _) b (Finset.mem_univ _)

end OXSValuations

end Papers.arxiv_2207_02344
