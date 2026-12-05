module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00782.Algorithm
public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Computable Hungarian-Algorithm Implementation (Section 4)

Instantiates the Bag matching step of Section 4 (`main.tex:476`) with the verified Hungarian
algorithm `Cslib.Algorithms.Lean.MaxFlow.hungarian` from `CslibFrontier`, giving a computable
tree edit distance evaluator `hungarianEditDist` for integer-valued cost functions and proving
exact equality with `editDist γ.toReal`.

## Main definitions

- `rawOptSize`: optional raw tree size termination measure.
- `hungarianRawEditDist`, `hungarianEditDist`: computable recursive tree edit distance using
  `Cslib.Algorithms.Lean.MaxFlow.hungarian` on Bag nodes.

## Main results

- `hungarianEditDist_eq_editDist`: `(hungarianEditDist γ T₁ T₂ : ℝ) = editDist γ.toReal T₁ T₂`.
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section HungarianAlgorithm

variable {Num : Type u}

/-- Optional tree size used as termination measure for `hungarianRawEditDist`. -/
@[expose] def rawOptSize : Option (RawRLT Num) → ℕ
  | none => 0
  | some r => r.size

/-- Computable recursive tree edit distance algorithm for integer-valued cost functions, using the
Hungarian algorithm (`Cslib.Algorithms.Lean.MaxFlow.hungarian`, `main.tex:476`) for Bag nodes. -/
def hungarianRawEditDist (γ : IntCostFunction Num) :
    Option (RawRLT Num) → Option (RawRLT Num) → ℤ
  | none, none => 0
  | some (.value v), none => γ.cost (some (.value v)) none
  | some (.object cs), none =>
    (∑ i : Fin cs.length,
      have : (cs[i.val]).2.size < (RawRLT.object cs).size :=
        RawRLT.size_lt_object (List.getElem_mem i.isLt)
      hungarianRawEditDist γ (some (cs[i.val]).2) none) +
      γ.cost (some .object) none
  | some (.bag cs), none =>
    (∑ i : Fin cs.length,
      have : cs[i.val].size < (RawRLT.bag cs).size :=
        RawRLT.size_lt_bag (List.getElem_mem i.isLt)
      hungarianRawEditDist γ (some cs[i.val]) none) +
      γ.cost (some .bag) none
  | none, some (.value v) => γ.cost none (some (.value v))
  | none, some (.object cs) =>
    γ.cost none (some .object) +
      ∑ j : Fin cs.length,
        have : (cs[j.val]).2.size < (RawRLT.object cs).size :=
          RawRLT.size_lt_object (List.getElem_mem j.isLt)
        hungarianRawEditDist γ none (some (cs[j.val]).2)
  | none, some (.bag cs) =>
    γ.cost none (some .bag) +
      ∑ j : Fin cs.length,
        have : cs[j.val].size < (RawRLT.bag cs).size :=
          RawRLT.size_lt_bag (List.getElem_mem j.isLt)
        hungarianRawEditDist γ none (some cs[j.val])
  | some (.value v₁), some (.value v₂) =>
    if v₁.dataType = v₂.dataType then
      γ.cost (some (.value v₁)) (some (.value v₂))
    else
      γ.cost (some (.value v₁)) none + γ.cost none (some (.value v₂))
  | some (.object cs₁), some (.object cs₂) =>
    let κ₁ : Finset String := (cs₁.map Prod.fst).toFinset
    let κ₂ : Finset String := (cs₂.map Prod.fst).toFinset
    (∑ i : Fin cs₁.length, ∑ j : Fin cs₂.length,
      if (cs₁[i.val]).1 = (cs₂[j.val]).1 then
        have : (cs₁[i.val]).2.size < (RawRLT.object cs₁).size :=
          RawRLT.size_lt_object (List.getElem_mem i.isLt)
        have : (cs₂[j.val]).2.size < (RawRLT.object cs₂).size :=
          RawRLT.size_lt_object (List.getElem_mem j.isLt)
        hungarianRawEditDist γ (some (cs₁[i.val]).2) (some (cs₂[j.val]).2)
      else 0) +
    (∑ k ∈ κ₁ \ κ₂, ∑ i : Fin cs₁.length,
      if (cs₁[i.val]).1 = k then
        have : (cs₁[i.val]).2.size < (RawRLT.object cs₁).size :=
          RawRLT.size_lt_object (List.getElem_mem i.isLt)
        hungarianRawEditDist γ (some (cs₁[i.val]).2) none
      else 0) +
    (∑ k ∈ κ₂ \ κ₁, ∑ j : Fin cs₂.length,
      if (cs₂[j.val]).1 = k then
        have : (cs₂[j.val]).2.size < (RawRLT.object cs₂).size :=
          RawRLT.size_lt_object (List.getElem_mem j.isLt)
        hungarianRawEditDist γ none (some (cs₂[j.val]).2)
      else 0)
  | some (.bag cs₁), some (.bag cs₂) =>
    let Δ : Fin (max cs₁.length cs₂.length) × Fin (max cs₁.length cs₂.length) → ℤ :=
      fun p ↦
        if hi : p.1.val < cs₁.length then
          if hj : p.2.val < cs₂.length then
            have : cs₁[p.1.val].size < (RawRLT.bag cs₁).size :=
              RawRLT.size_lt_bag (List.getElem_mem hi)
            have : cs₂[p.2.val].size < (RawRLT.bag cs₂).size :=
              RawRLT.size_lt_bag (List.getElem_mem hj)
            hungarianRawEditDist γ (some cs₁[p.1.val]) (some cs₂[p.2.val])
          else
            have : cs₁[p.1.val].size < (RawRLT.bag cs₁).size :=
              RawRLT.size_lt_bag (List.getElem_mem hi)
            hungarianRawEditDist γ (some cs₁[p.1.val]) none
        else
          if hj : p.2.val < cs₂.length then
            have : cs₂[p.2.val].size < (RawRLT.bag cs₂).size :=
              RawRLT.size_lt_bag (List.getElem_mem hj)
            hungarianRawEditDist γ none (some cs₂[p.2.val])
          else 0
    Cslib.Algorithms.Lean.MaxFlow.matchingCost Δ
      (Cslib.Algorithms.Lean.MaxFlow.hungarian Δ).matching
  | some A, some B =>
    have : 0 < A.size := A.size_pos
    have : 0 < B.size := B.size_pos
    hungarianRawEditDist γ (some A) none + hungarianRawEditDist γ none (some B)
termination_by T₁ T₂ => rawOptSize T₁ + rawOptSize T₂
decreasing_by
  all_goals simp only [rawOptSize]; omega

/-- Computable tree edit distance on valid optional RLTs using the Hungarian algorithm on Bag
nodes (Section 4, `main.tex:476`). -/
def hungarianEditDist (γ : IntCostFunction Num) (T₁ T₂ : Option (RLT Num)) : ℤ :=
  hungarianRawEditDist γ (T₁.map RLT.raw) (T₂.map RLT.raw)

/-- Casting a minimum-cost perfect matching over `ℤ` to `ℝ` preserves optimality. -/
private theorem isMinCostPerfectMatching_intCast {k : ℕ} (c : Fin k × Fin k → ℤ)
    {M : Finset (Fin k × Fin k)}
    (hM : Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching (fun _ ↦ true) c M) :
    Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching (fun _ ↦ true)
      (fun p ↦ (c p : ℝ)) M := by
  refine ⟨hM.1, fun M' hM' ↦ ?_⟩
  have hle : Cslib.Algorithms.Lean.MaxFlow.matchingCost c M ≤
      Cslib.Algorithms.Lean.MaxFlow.matchingCost c M' := hM.2 M' hM'
  have h1 : Cslib.Algorithms.Lean.MaxFlow.matchingCost (fun p ↦ (c p : ℝ)) M =
      ((Cslib.Algorithms.Lean.MaxFlow.matchingCost c M : ℤ) : ℝ) := by
    simp [Cslib.Algorithms.Lean.MaxFlow.matchingCost]
  have h2 : Cslib.Algorithms.Lean.MaxFlow.matchingCost (fun p ↦ (c p : ℝ)) M' =
      ((Cslib.Algorithms.Lean.MaxFlow.matchingCost c M' : ℤ) : ℝ) := by
    simp [Cslib.Algorithms.Lean.MaxFlow.matchingCost]
  rw [h1, h2]
  exact_mod_cast hle

/-- Helper for mismatched root types in `hungarianEditDist_eq_editDist`. -/
private theorem hungarianRawEditDist_of_rootType_ne (γ : IntCostFunction Num)
    {r₁ r₂ : RawRLT Num} (hne : r₁.rootType ≠ r₂.rootType) :
    hungarianRawEditDist γ (some r₁) (some r₂) =
      hungarianRawEditDist γ (some r₁) none + hungarianRawEditDist γ none (some r₂) := by
  cases r₁ <;> cases r₂
  · exact absurd rfl hne
  · conv_lhs => rw [hungarianRawEditDist.eq_def]
  · conv_lhs => rw [hungarianRawEditDist.eq_def]
  · conv_lhs => rw [hungarianRawEditDist.eq_def]
  · exact absurd rfl hne
  · conv_lhs => rw [hungarianRawEditDist.eq_def]
  · conv_lhs => rw [hungarianRawEditDist.eq_def]
  · conv_lhs => rw [hungarianRawEditDist.eq_def]
  · exact absurd rfl hne

/-- Exactness of `hungarianEditDist`: for any integer cost function `γ` and any valid optional
RLTs `T₁, T₂`, the computable Hungarian-based algorithm returns the exact edit distance
`editDist γ.toReal T₁ T₂`. -/
theorem hungarianEditDist_eq_editDist (γ : IntCostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    (hungarianEditDist γ T₁ T₂ : ℝ) = editDist γ.toReal T₁ T₂ := by
  unfold hungarianEditDist
  induction hsz : rawOptSize (T₁.map RLT.raw) + rawOptSize (T₂.map RLT.raw)
      using Nat.strong_induction_on generalizing T₁ T₂ with
  | _ n ih =>
    cases T₁ with
    | none =>
      cases T₂ with
      | none => simp [hungarianRawEditDist, editDist_none_none]
      | some B =>
        rcases B with ⟨r₂, hr₂⟩
        cases r₂ with
        | value v =>
          cases hr₂
          rw [show (⟨.value v, .value v⟩ : RLT Num) = RLT.value v from rfl,
            editDist_insertion_value]
          simp [hungarianRawEditDist, CostFunction.insCost_eq_cost]
        | object cs =>
          rw [editDist_insertion_object]
          simp only [Option.map_none, Option.map_some, hungarianRawEditDist, Int.cast_add,
            Int.cast_sum, CostFunction.insCost_eq_cost, IntCostFunction.toReal_cost]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt : rawOptSize (none : Option (RawRLT Num)) +
              rawOptSize (some (cs[j.val]).2) < n := by
            have := RawRLT.size_lt_object (List.getElem_mem j.isLt)
            simp only [rawOptSize, Option.map_none, Option.map_some] at hsz ⊢; omega
          exact ih _ hlt none (some ⟨(cs[j.val]).2,
            by cases hr₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) rfl
        | bag cs =>
          rw [editDist_insertion_bag]
          simp only [Option.map_none, Option.map_some, hungarianRawEditDist, Int.cast_add,
            Int.cast_sum, CostFunction.insCost_eq_cost, IntCostFunction.toReal_cost]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlt : rawOptSize (none : Option (RawRLT Num)) +
              rawOptSize (some cs[j.val]) < n := by
            have := RawRLT.size_lt_bag (List.getElem_mem j.isLt)
            simp only [rawOptSize, Option.map_none, Option.map_some] at hsz ⊢; omega
          exact ih _ hlt none (some ⟨cs[j.val],
            by cases hr₂ with | bag _ h => exact h _ (List.getElem_mem j.isLt)⟩) rfl
    | some A =>
      cases T₂ with
      | none =>
        rcases A with ⟨r₁, hr₁⟩
        cases r₁ with
        | value v =>
          cases hr₁
          rw [show (⟨.value v, .value v⟩ : RLT Num) = RLT.value v from rfl,
            editDist_removal_value]
          simp [hungarianRawEditDist, CostFunction.delCost_eq_cost]
        | object cs =>
          rw [editDist_removal_object]
          simp only [Option.map_none, Option.map_some, hungarianRawEditDist, Int.cast_add,
            Int.cast_sum, CostFunction.delCost_eq_cost, IntCostFunction.toReal_cost]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : rawOptSize (some (cs[i.val]).2) +
              rawOptSize (none : Option (RawRLT Num)) < n := by
            have := RawRLT.size_lt_object (List.getElem_mem i.isLt)
            simp only [rawOptSize, Option.map_none, Option.map_some] at hsz ⊢; omega
          exact ih _ hlt (some ⟨(cs[i.val]).2,
            by cases hr₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩) none rfl
        | bag cs =>
          rw [editDist_removal_bag]
          simp only [Option.map_none, Option.map_some, hungarianRawEditDist, Int.cast_add,
            Int.cast_sum, CostFunction.delCost_eq_cost, IntCostFunction.toReal_cost]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt : rawOptSize (some cs[i.val]) +
              rawOptSize (none : Option (RawRLT Num)) < n := by
            have := RawRLT.size_lt_bag (List.getElem_mem i.isLt)
            simp only [rawOptSize, Option.map_none, Option.map_some] at hsz ⊢; omega
          exact ih _ hlt (some ⟨cs[i.val],
            by cases hr₁ with | bag _ h => exact h _ (List.getElem_mem i.isLt)⟩) none rfl
      | some B =>
        by_cases hrt : A.rootType ≠ B.rootType
        · rw [editDist_nodes_neq _ hrt]
          simp only [Option.map_some]
          rw [hungarianRawEditDist_of_rootType_ne γ hrt, Int.cast_add]
          have hlt1 : rawOptSize (some A.raw) + rawOptSize (none : Option (RawRLT Num)) < n := by
            have := B.raw.size_pos
            simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
          have hlt2 : rawOptSize (none : Option (RawRLT Num)) + rawOptSize (some B.raw) < n := by
            have := A.raw.size_pos
            simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
          have h1 := ih _ hlt1 (some A) none rfl
          have h2 := ih _ hlt2 none (some B) rfl
          simp only [Option.map_some, Option.map_none] at h1 h2
          rw [h1, h2]
        · push Not at hrt
          rcases A with ⟨r₁, hr₁⟩
          rcases B with ⟨r₂, hr₂⟩
          cases r₁ with
          | value v₁ =>
            cases r₂ with
            | value v₂ =>
              cases hr₁; cases hr₂
              rw [show (⟨.value v₁, .value v₁⟩ : RLT Num) = RLT.value v₁ from rfl,
                show (⟨.value v₂, .value v₂⟩ : RLT Num) = RLT.value v₂ from rfl,
                editDist_nodes_value]
              simp only [Option.map_some, RLT.raw_value, hungarianRawEditDist]
              by_cases hτ : v₁.dataType = v₂.dataType <;>
                simp [hτ, CostFunction.delCost_eq_cost, CostFunction.insCost_eq_cost]
            | object _ => simp at hrt
            | bag _ => simp at hrt
          | object cs₁ =>
            cases r₂ with
            | value _ => simp at hrt
            | bag _ => simp at hrt
            | object cs₂ =>
              rw [editDist_nodes_object]
              simp only [Option.map_some, hungarianRawEditDist, Int.cast_add, Int.cast_sum]
              congr 1
              · congr 1
                · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hk : (cs₁[i.val]).1 = (cs₂[j.val]).1
                  · simp only [hk, ite_true, kroneckerDelta_self, mul_one]
                    have hlt : rawOptSize (some (cs₁[i.val]).2) +
                        rawOptSize (some (cs₂[j.val]).2) < n := by
                      have h1' := RawRLT.size_lt_object (List.getElem_mem i.isLt)
                      have h2' := RawRLT.size_lt_object (List.getElem_mem j.isLt)
                      simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
                    exact ih _ hlt
                      (some ⟨(cs₁[i.val]).2,
                        by cases hr₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩)
                      (some ⟨(cs₂[j.val]).2,
                        by cases hr₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩)
                      rfl
                  · simp [hk, kroneckerDelta_of_ne hk]
                · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                  by_cases hk : (cs₁[i.val]).1 = k
                  · simp only [hk, ite_true, kroneckerDelta_self, mul_one]
                    have hlt : rawOptSize (some (cs₁[i.val]).2) +
                        rawOptSize (none : Option (RawRLT Num)) < n := by
                      have h1' := RawRLT.size_lt_object (List.getElem_mem i.isLt)
                      simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
                    exact ih _ hlt
                      (some ⟨(cs₁[i.val]).2,
                        by cases hr₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩)
                      none rfl
                  · simp [hk, kroneckerDelta_of_ne hk]
              · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hk : (cs₂[j.val]).1 = k
                · simp only [hk, ite_true, kroneckerDelta_self, mul_one]
                  have hlt : rawOptSize (none : Option (RawRLT Num)) +
                      rawOptSize (some (cs₂[j.val]).2) < n := by
                    have h2' := RawRLT.size_lt_object (List.getElem_mem j.isLt)
                    simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
                  exact ih _ hlt none
                    (some ⟨(cs₂[j.val]).2,
                      by cases hr₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) rfl
                · simp [hk, kroneckerDelta_of_ne hk]
          | bag cs₁ =>
            cases r₂ with
            | value _ => simp at hrt
            | object _ => simp at hrt
            | bag cs₂ =>
              simp only [Option.map_some]
              rw [hungarianRawEditDist]
              let ΔZ : Fin (max cs₁.length cs₂.length) × Fin (max cs₁.length cs₂.length) → ℤ :=
                fun p ↦
                  if hi : p.1.val < cs₁.length then
                    if hj : p.2.val < cs₂.length then
                      hungarianRawEditDist γ (some cs₁[p.1.val]) (some cs₂[p.2.val])
                    else
                      hungarianRawEditDist γ (some cs₁[p.1.val]) none
                  else
                    if hj : p.2.val < cs₂.length then
                      hungarianRawEditDist γ none (some cs₂[p.2.val])
                    else 0
              have hΔ_eq : (fun p ↦ (ΔZ p : ℝ)) = bagCostMatrix γ.toReal hr₁ hr₂ := by
                funext ⟨i, j⟩
                by_cases hi : i.val < cs₁.length
                · by_cases hj : j.val < cs₂.length
                  · rw [bagCostMatrix_lt_lt γ.toReal hr₁ hr₂ hi hj]
                    simp only [ΔZ, hi, hj, dite_true]
                    have hlt : rawOptSize (some cs₁[i.val]) +
                        rawOptSize (some cs₂[j.val]) < n := by
                      have h1' := RawRLT.size_lt_bag (List.getElem_mem hi)
                      have h2' := RawRLT.size_lt_bag (List.getElem_mem hj)
                      simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
                    exact ih _ hlt
                      (some ⟨cs₁[i.val],
                        by cases hr₁ with | bag _ h => exact h _ (List.getElem_mem hi)⟩)
                      (some ⟨cs₂[j.val],
                        by cases hr₂ with | bag _ h => exact h _ (List.getElem_mem hj)⟩) rfl
                  · rw [bagCostMatrix_lt_ge γ.toReal hr₁ hr₂ hi hj]
                    simp only [ΔZ, hi, hj, dite_true, dite_false]
                    have hlt : rawOptSize (some cs₁[i.val]) +
                        rawOptSize (none : Option (RawRLT Num)) < n := by
                      have h1' := RawRLT.size_lt_bag (List.getElem_mem hi)
                      simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
                    exact ih _ hlt
                      (some ⟨cs₁[i.val],
                        by cases hr₁ with | bag _ h => exact h _ (List.getElem_mem hi)⟩) none rfl
                · by_cases hj : j.val < cs₂.length
                  · rw [bagCostMatrix_ge_lt γ.toReal hr₁ hr₂ hi hj]
                    simp only [ΔZ, hi, hj, dite_false, dite_true]
                    have hlt : rawOptSize (none : Option (RawRLT Num)) +
                        rawOptSize (some cs₂[j.val]) < n := by
                      have h2' := RawRLT.size_lt_bag (List.getElem_mem hj)
                      simp only [rawOptSize, Option.map_some] at hsz ⊢; omega
                    exact ih _ hlt none
                      (some ⟨cs₂[j.val],
                        by cases hr₂ with | bag _ h => exact h _ (List.getElem_mem hj)⟩) rfl
                  · have h1' : i.val < max cs₁.length cs₂.length := i.isLt
                    have h2' : j.val < max cs₁.length cs₂.length := j.isLt
                    omega
              have hminZ := (Cslib.Algorithms.Lean.MaxFlow.hungarian_correct ΔZ).1
              have hminR := hΔ_eq ▸ isMinCostPerfectMatching_intCast ΔZ hminZ
              rw [editDist_nodes_bag_matchingCost γ.toReal hr₁ hr₂ hminR, ← hΔ_eq]
              simp only [Cslib.Algorithms.Lean.MaxFlow.matchingCost, Int.cast_sum]
              rfl

end HungarianAlgorithm

end Papers.arxiv_2208_00782
