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

public import Papers.arxiv_2208_00782.HungarianBridge
public import Papers.arxiv_2208_00782.Metric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix A Worked Example and Non-Vacuity Witnesses

Formalizes the worked example of **Appendix A** (`app:example`, Figure `fig:edit_op`,
`main.tex:499–564`) of Šopík and Strenáčik (`arXiv:2208.00782`), proving `d(T₁, T₂) = 9` via both
the Section 4 recursive decomposition (`1 + 6 + 2 = 9`) and `hungarianEditDist`, together with
non-degenerate witnesses exercising:

- heterogeneous Bag-to-Bag minimum-cost matching under a strict continuous real-valued
  `CostFunction ℝ` (`m = 3 ≠ n = 2`),
- HMIL equivalence invariance (`d = 0`) and strict separation (`d = 1`) on JSON samples under
  `jsonEditDist` and `hmilCompatJsonMetricSpace`.

## Main definitions

- `exampleT1`, `exampleT2`: the exact RLTs `T₁` and `T₂` from Appendix A, Figure `fig:edit_op`.
- `realMetricCost`: a strict continuous real-valued `CostFunction ℝ` using `|x - y|` on numbers.
- `bagWitnessT1`, `bagWitnessT2`: heterogeneous Bag trees of sizes `3` and `2`.
- `jsonWitnessA`, `jsonWitnessB`, `jsonWitnessC`: concrete JSON samples witnessing HMIL
  invariance and metric separation.

## Main results

- `example_edit_distance_eq_nine`: `editDist (unitCost ℤ) (some exampleT1) (some exampleT2) = 9`
  (Appendix A, `main.tex:507`).
- `example_hungarian_eq_nine`:
  `hungarianEditDist (intUnitCost ℤ) (some exampleT1) (some exampleT2) = 9`.
- `realMetricCost_isStrict`: strictness of `realMetricCost`.
- `bagWitness_editDist`: `editDist realMetricCost (some bagWitnessT1) (some bagWitnessT2) = 3`.
- `jsonWitness_equiv_dist_zero`, `jsonWitness_distinct_dist_one`, `jsonWitness_quot_ne`:
  non-vacuity and non-triviality of `jsonEditDist` and `hmilCompatJsonMetricSpace`.
-/

public section

namespace Papers.arxiv_2208_00782

section AppendixAExample

/-- Shared subtree under edge `k₂` in Appendix A (`T₁` has `"A"`, `T₂` has `"B"`). -/
private def exampleK2 (s : String) : RawRLT ℤ :=
  .object
    [ ("k5", .value (.string s)),
      ("k6", .value (.number 0)),
      ("k7", .object []) ]

private theorem exampleK2_isValid (s : String) : (exampleK2 s).IsValid := by
  refine .object _ (by simp) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .value _
  · exact .value _
  · exact .object [] List.nodup_nil (by simp)

/-- Subtree under edge `k₃` in Appendix A (`T₁`): a Bag node with four Number Value children. -/
private def exampleK3 : RawRLT ℤ :=
  .bag [.value (.number 0), .value (.number 1), .value (.number 2), .value (.number 3)]

private theorem exampleK3_isValid : exampleK3.IsValid := by
  refine .bag _ ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact .value _

/-- Subtree under edge `k₈` in Appendix A (`T₂`): an Object with one Number child `k₉`. -/
private def exampleK8 : RawRLT ℤ :=
  .object [("k9", .value (.number 0))]

private theorem exampleK8_isValid : exampleK8.IsValid := by
  refine .object _ (by decide) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  exact .value _

/-- First RLT `T₁` from Appendix A, Figure `fig:edit_op` (`main.tex:516–535`). -/
def exampleT1 : RLT ℤ :=
  ⟨.object
    [ ("k1", .value (.boolean true)),
      ("k2", exampleK2 "A"),
      ("k3", exampleK3),
      ("k4", .bag []) ],
    by
      refine .object _ (by decide) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact .value _
      · exact exampleK2_isValid "A"
      · exact exampleK3_isValid
      · exact .bag [] (by simp)⟩

/-- Second RLT `T₂` from Appendix A, Figure `fig:edit_op` (`main.tex:542–557`). -/
def exampleT2 : RLT ℤ :=
  ⟨.object
    [ ("k1", .value (.boolean true)),
      ("k2", exampleK2 "B"),
      ("k8", exampleK8) ],
    by
      refine .object _ (by decide) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact .value _
      · exact exampleK2_isValid "B"
      · exact exampleK8_isValid⟩

/-- Sub-computation `S₁` (Appendix A, `main.tex:503`): relabeling `"A"` to `"B"` under `k₂` has
edit distance `1`. -/
private theorem example_k2_dist :
    editDist (unitCost ℤ)
      (some ⟨exampleK2 "A", exampleK2_isValid "A"⟩)
      (some ⟨exampleK2 "B", exampleK2_isValid "B"⟩) = 1 := by
  let cs₁ : List (String × RawRLT ℤ) :=
    [("k5", .value (.string "A")), ("k6", .value (.number 0)), ("k7", .object [])]
  let cs₂ : List (String × RawRLT ℤ) :=
    [("k5", .value (.string "B")), ("k6", .value (.number 0)), ("k7", .object [])]
  have h₁ : (RawRLT.object cs₁).IsValid := exampleK2_isValid "A"
  have h₂ : (RawRLT.object cs₂).IsValid := exampleK2_isValid "B"
  change editDist (unitCost ℤ) (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩) = 1
  rw [editDist_nodes_object (unitCost ℤ) h₁ h₂]
  have hκ : (cs₁.map Prod.fst).toFinset = (cs₂.map Prod.fst).toFinset := rfl
  rw [hκ, Finset.sdiff_self, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  change (∑ i : Fin 3, ∑ j : Fin 3, _) = 1
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, cs₁, cs₂,
    List.getElem_cons_zero, List.getElem_cons_succ, kroneckerDelta_eq_ite]
  have hne56 : ("k5" : String) ≠ "k6" := by decide
  have hne57 : ("k5" : String) ≠ "k7" := by decide
  have hne65 : ("k6" : String) ≠ "k5" := by decide
  have hne67 : ("k6" : String) ≠ "k7" := by decide
  have hne75 : ("k7" : String) ≠ "k5" := by decide
  have hne76 : ("k7" : String) ≠ "k6" := by decide
  simp only [hne56, hne57, hne65, hne67, hne75, hne76, ite_false, ite_true, mul_zero, mul_one,
    add_zero, editDist_self]
  change editDist (unitCost ℤ) (some (RLT.value (.string "A"))) (some (RLT.value (.string "B"))) = 1
  rw [editDist_nodes_value]
  simp only [JsonValue.dataType_string, ite_true]
  exact unitCost_ne (by simp)

/-- Sub-computation `S₂` part 1 (Appendix A, `main.tex:504`): deleting the 4-child Bag `k₃` costs
`5`. -/
private theorem example_k3_del :
    editDist (unitCost ℤ) (some ⟨exampleK3, exampleK3_isValid⟩) none = 5 := by
  let cs : List (RawRLT ℤ) :=
    [.value (.number 0), .value (.number 1), .value (.number 2), .value (.number 3)]
  have h : (RawRLT.bag cs).IsValid := exampleK3_isValid
  change editDist (unitCost ℤ) (some ⟨.bag cs, h⟩) none = 5
  rw [editDist_removal_bag (unitCost ℤ) h]
  change (∑ i : Fin 4, _) + (unitCost ℤ).delCost .bag = 5
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, cs, List.getElem_cons_zero, List.getElem_cons_succ]
  have hdel : ∀ x : ℤ, editDist (unitCost ℤ) (some ⟨.value (.number x), .value _⟩) none = 1 := by
    intro x
    change editDist (unitCost ℤ) (some (RLT.value (.number x))) none = 1
    rw [editDist_removal_value, CostFunction.delCost_eq_cost]
    exact unitCost_ne (by simp)
  have hbag : (unitCost ℤ).delCost .bag = 1 := unitCost_ne (by decide)
  rw [hdel 0, hdel 1, hdel 2, hdel 3, hbag]
  norm_num

/-- Sub-computation `S₂` part 2 (Appendix A, `main.tex:504`): deleting the empty Bag `k₄` costs
`1`. -/
private theorem example_k4_del :
    editDist (unitCost ℤ) (some ⟨.bag [], .bag [] (by simp)⟩) none = 1 := by
  rw [editDist_removal_bag]
  simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    CostFunction.delCost_eq_cost]
  exact unitCost_ne (by decide)

/-- Sub-computation `S₃` (Appendix A, `main.tex:505`): inserting the 1-child Object `k₈` costs
`2`. -/
private theorem example_k8_ins :
    editDist (unitCost ℤ) none (some ⟨exampleK8, exampleK8_isValid⟩) = 2 := by
  let cs : List (String × RawRLT ℤ) := [("k9", .value (.number 0))]
  have h : (RawRLT.object cs).IsValid := exampleK8_isValid
  change editDist (unitCost ℤ) none (some ⟨.object cs, h⟩) = 2
  rw [editDist_insertion_object (unitCost ℤ) h]
  change (unitCost ℤ).insCost .object + (∑ i : Fin 1, _) = 2
  simp only [Fin.sum_univ_one, Fin.val_zero, cs, List.getElem_cons_zero]
  have hins0 : editDist (unitCost ℤ) none (some ⟨.value (.number 0), .value _⟩) = 1 := by
    change editDist (unitCost ℤ) none (some (RLT.value (.number 0))) = 1
    rw [editDist_insertion_value, CostFunction.insCost_eq_cost]
    exact unitCost_ne (by decide)
  have hobj : (unitCost ℤ).insCost .object = 1 := unitCost_ne (by decide)
  rw [hins0, hobj]
  norm_num

/-- **Appendix A worked example** (`app:example`, Figure `fig:edit_op`, `main.tex:499–564`):
under the unit cost function, the edit distance between `T₁` and `T₂` is exactly `9`
(`1 + 6 + 2 = 9`). -/
theorem example_edit_distance_eq_nine :
    editDist (unitCost ℤ) (some exampleT1) (some exampleT2) = 9 := by
  let cs₁ : List (String × RawRLT ℤ) :=
    [ ("k1", .value (.boolean true)),
      ("k2", exampleK2 "A"),
      ("k3", exampleK3),
      ("k4", .bag []) ]
  let cs₂ : List (String × RawRLT ℤ) :=
    [ ("k1", .value (.boolean true)),
      ("k2", exampleK2 "B"),
      ("k8", exampleK8) ]
  have h₁ : (RawRLT.object cs₁).IsValid := exampleT1.valid
  have h₂ : (RawRLT.object cs₂).IsValid := exampleT2.valid
  change editDist (unitCost ℤ) (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩) = 9
  rw [editDist_nodes_object (unitCost ℤ) h₁ h₂]
  have hdiff1 : (cs₁.map Prod.fst).toFinset \ (cs₂.map Prod.fst).toFinset = {"k3", "k4"} := by
    decide
  have hdiff2 : (cs₂.map Prod.fst).toFinset \ (cs₁.map Prod.fst).toFinset = {"k8"} := by
    decide
  rw [hdiff1, hdiff2]
  have h34 : ("k3" : String) ≠ "k4" := by decide
  rw [Finset.sum_pair h34, Finset.sum_singleton]
  change (∑ i : Fin 4, ∑ j : Fin 3, _) + ((∑ i : Fin 4, _) + (∑ i : Fin 4, _)) +
    (∑ j : Fin 3, _) = 9
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, cs₁, cs₂, List.getElem_cons_zero, List.getElem_cons_succ,
    kroneckerDelta_eq_ite]
  have hne12 : ("k1" : String) ≠ "k2" := by decide
  have hne13 : ("k1" : String) ≠ "k3" := by decide
  have hne14 : ("k1" : String) ≠ "k4" := by decide
  have hne18 : ("k1" : String) ≠ "k8" := by decide
  have hne21 : ("k2" : String) ≠ "k1" := by decide
  have hne23 : ("k2" : String) ≠ "k3" := by decide
  have hne24 : ("k2" : String) ≠ "k4" := by decide
  have hne28 : ("k2" : String) ≠ "k8" := by decide
  have hne31 : ("k3" : String) ≠ "k1" := by decide
  have hne32 : ("k3" : String) ≠ "k2" := by decide
  have hne38 : ("k3" : String) ≠ "k8" := by decide
  have hne41 : ("k4" : String) ≠ "k1" := by decide
  have hne42 : ("k4" : String) ≠ "k2" := by decide
  have hne43 : ("k4" : String) ≠ "k3" := by decide
  have hne48 : ("k4" : String) ≠ "k8" := by decide
  simp only [hne12, hne13, hne14, hne18, hne21, hne23, hne24, hne28, hne31, hne32, hne38,
    hne41, hne42, hne43, hne48, h34, ite_false, ite_true, mul_zero, mul_one, add_zero, zero_add,
    editDist_self]
  rw [example_k2_dist, example_k3_del, example_k4_del, example_k8_ins]
  norm_num

/-- The computable Hungarian-based evaluator also yields `9` on the Appendix A example. -/
theorem example_hungarian_eq_nine :
    hungarianEditDist (intUnitCost ℤ) (some exampleT1) (some exampleT2) = 9 := by
  have h := hungarianEditDist_eq_editDist (intUnitCost ℤ) (some exampleT1) (some exampleT2)
  rw [intUnitCost_toReal, example_edit_distance_eq_nine] at h
  exact_mod_cast h

end AppendixAExample

section RealBagWitness

/-- Extract the numeric payload if an extended node label is a Number Value node. -/
private def asNumber? : Option (NodeLabel ℝ) → Option ℝ
  | some (.value (.number x)) => some x
  | _ => none

/-- Raw cost function for `realMetricCost`: `|x - y|` on numbers, `1 + |x|` for number
insertion/deletion, and discrete `0/1` cost on all other pairs. -/
private noncomputable def realMetricRawCost (x y : Option (NodeLabel ℝ)) : ℝ :=
  if x = y then 0
  else match asNumber? x, asNumber? y with
    | some a, some b => |a - b|
    | some a, none => 1 + |a|
    | none, some b => 1 + |b|
    | none, none => 1

/-- A strict, genuinely continuous real-valued `CostFunction ℝ` witnessing non-vacuity beyond
discrete unit costs. -/
noncomputable def realMetricCost : CostFunction ℝ where
  cost := realMetricRawCost
  cost_self x := by simp [realMetricRawCost]
  cost_symm x y _ := by
    by_cases h : x = y
    · subst h; simp [realMetricRawCost]
    · have h' : y ≠ x := Ne.symm h
      simp only [realMetricRawCost, h, h', ite_false]
      cases asNumber? x <;> cases asNumber? y <;> simp [abs_sub_comm]
  cost_triangle x y z _ _ _ := by
    by_cases hxy : x = y
    · subst hxy
      simp only [realMetricRawCost, ite_true]
      by_cases hxz : x = z
      · subst hxz; simp
      · have hzx : z ≠ x := Ne.symm hxz
        simp only [hxz, hzx, ite_false]
        cases asNumber? x with
        | none =>
          cases asNumber? z with
          | none => norm_num
          | some b => linarith [abs_nonneg b]
        | some a =>
          cases asNumber? z with
          | none => linarith [abs_nonneg a]
          | some b => linarith [abs_nonneg (a - b), abs_nonneg (b - a)]
    · by_cases hxz : x = z
      · subst hxz; simp [realMetricRawCost]
      · by_cases hzy : z = y
        · subst hzy; simp [realMetricRawCost]
        · simp only [realMetricRawCost, hxy, hxz, hzy, ite_false]
          cases hx : asNumber? x with
          | none =>
            cases hy : asNumber? y with
            | none =>
              cases hz : asNumber? z with
              | none => norm_num
              | some c => linarith [abs_nonneg c]
            | some b =>
              cases hz : asNumber? z with
              | none => linarith [abs_nonneg b]
              | some c =>
                have h1 := abs_sub_le b c 0
                simp only [sub_zero] at h1
                linarith [abs_sub_comm c b]
          | some a =>
            cases hy : asNumber? y with
            | none =>
              cases hz : asNumber? z with
              | none => linarith [abs_nonneg a]
              | some c =>
                have h1 := abs_sub_le a c 0
                simp only [sub_zero] at h1
                linarith
            | some b =>
              cases hz : asNumber? z with
              | none =>
                have h1 := abs_sub_le a 0 b
                simp only [sub_zero, zero_sub, abs_neg] at h1
                linarith
              | some c => exact abs_sub_le a c b

/-- `realMetricCost` satisfies strictness (`CostFunction.IsStrict`, eq. (1)). -/
theorem realMetricCost_isStrict : realMetricCost.IsStrict := by
  intro x y _ h0
  by_contra hne
  simp only [realMetricCost, realMetricRawCost, hne, ite_false] at h0
  cases hx : asNumber? x with
  | none =>
    cases hy : asNumber? y with
    | none => simp only [hx, hy] at h0; norm_num at h0
    | some b => simp only [hx, hy] at h0; linarith [abs_nonneg b]
  | some a =>
    cases hy : asNumber? y with
    | none => simp only [hx, hy] at h0; linarith [abs_nonneg a]
    | some b =>
      simp only [hx, hy] at h0
      have hab : a = b := sub_eq_zero.mp (abs_eq_zero.mp h0)
      rcases x with _ | (_ | _ | (_ | _ | _ | a')) <;>
        simp only [asNumber?, reduceCtorEq, Option.some.injEq] at hx
      rcases y with _ | (_ | _ | (_ | _ | _ | b')) <;>
        simp only [asNumber?, reduceCtorEq, Option.some.injEq] at hy
      subst hx; subst hy; subst hab
      exact hne rfl

/-- Heterogeneous Bag tree `bagWitnessT1` of size `3`: `[Number 1, String "x", Number 5]`. -/
def bagWitnessT1 : RLT ℝ :=
  ⟨.bag [.value (.number 1), .value (.string "x"), .value (.number 5)],
    by
      refine .bag _ fun c hc ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact .value _⟩

/-- Heterogeneous Bag tree `bagWitnessT2` of size `2`: `[Number 6, Number 2]`. -/
def bagWitnessT2 : RLT ℝ :=
  ⟨.bag [.value (.number 6), .value (.number 2)],
    by
      refine .bag _ fun c hc ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact .value _⟩

/-- Non-degenerate Bag-to-Bag edit distance witness (`m = 3 ≠ n = 2`, heterogeneous child types,
continuous real cost): optimal matching pairs `1 ↔ 2` (`1`), deletes `"x"` (`1`), and pairs
`5 ↔ 6` (`1`), for exact distance `3`. -/
theorem bagWitness_editDist :
    editDist realMetricCost (some bagWitnessT1) (some bagWitnessT2) = 3 := by
  let cs₁ : List (RawRLT ℝ) := [.value (.number 1), .value (.string "x"), .value (.number 5)]
  let cs₂ : List (RawRLT ℝ) := [.value (.number 6), .value (.number 2)]
  have h₁ : (RawRLT.bag cs₁).IsValid := bagWitnessT1.valid
  have h₂ : (RawRLT.bag cs₂).IsValid := bagWitnessT2.valid
  change editDist realMetricCost (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩) = 3
  have h00 : bagCostMatrix realMetricCost h₁ h₂ (⟨0, by decide⟩, ⟨0, by decide⟩) = 5 := by
    rw [bagCostMatrix_lt_lt realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.number 1))) (some (RLT.value (.number 6))) = 5
    rw [editDist_nodes_value]
    simp [realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h01 : bagCostMatrix realMetricCost h₁ h₂ (⟨0, by decide⟩, ⟨1, by decide⟩) = 1 := by
    rw [bagCostMatrix_lt_lt realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.number 1))) (some (RLT.value (.number 2))) = 1
    rw [editDist_nodes_value]
    simp [realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h02 : bagCostMatrix realMetricCost h₁ h₂ (⟨0, by decide⟩, ⟨2, by decide⟩) = 2 := by
    rw [bagCostMatrix_lt_ge realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.number 1))) none = 2
    rw [editDist_removal_value, CostFunction.delCost_eq_cost]
    simp [realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h10 : bagCostMatrix realMetricCost h₁ h₂ (⟨1, by decide⟩, ⟨0, by decide⟩) = 8 := by
    rw [bagCostMatrix_lt_lt realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.string "x"))) (some (RLT.value (.number 6))) =
      8
    rw [editDist_nodes_value]
    simp [CostFunction.delCost_eq_cost, CostFunction.insCost_eq_cost,
      realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h11 : bagCostMatrix realMetricCost h₁ h₂ (⟨1, by decide⟩, ⟨1, by decide⟩) = 4 := by
    rw [bagCostMatrix_lt_lt realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.string "x"))) (some (RLT.value (.number 2))) =
      4
    rw [editDist_nodes_value]
    simp [CostFunction.delCost_eq_cost, CostFunction.insCost_eq_cost,
      realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h12 : bagCostMatrix realMetricCost h₁ h₂ (⟨1, by decide⟩, ⟨2, by decide⟩) = 1 := by
    rw [bagCostMatrix_lt_ge realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.string "x"))) none = 1
    rw [editDist_removal_value, CostFunction.delCost_eq_cost]
    simp [realMetricCost, realMetricRawCost, asNumber?]
  have h20 : bagCostMatrix realMetricCost h₁ h₂ (⟨2, by decide⟩, ⟨0, by decide⟩) = 1 := by
    rw [bagCostMatrix_lt_lt realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.number 5))) (some (RLT.value (.number 6))) = 1
    rw [editDist_nodes_value]
    simp [realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h21 : bagCostMatrix realMetricCost h₁ h₂ (⟨2, by decide⟩, ⟨1, by decide⟩) = 3 := by
    rw [bagCostMatrix_lt_lt realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.number 5))) (some (RLT.value (.number 2))) = 3
    rw [editDist_nodes_value]
    simp [realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  have h22 : bagCostMatrix realMetricCost h₁ h₂ (⟨2, by decide⟩, ⟨2, by decide⟩) = 6 := by
    rw [bagCostMatrix_lt_ge realMetricCost h₁ h₂ (by decide) (by decide)]
    change editDist realMetricCost (some (RLT.value (.number 5))) none = 6
    rw [editDist_removal_value, CostFunction.delCost_eq_cost]
    simp [realMetricCost, realMetricRawCost, asNumber?]
    norm_num
  -- Dual potentials `y = [1, 1, 1]`, `z = [0, 0, 0]` certify optimality via Egerváry duality.
  let Δ := bagCostMatrix realMetricCost h₁ h₂
  let σ : Equiv.Perm (Fin (max cs₁.length cs₂.length)) :=
    { toFun := fun i ↦
        match i.val with
        | 0 => ⟨1, by decide⟩
        | 1 => ⟨2, by decide⟩
        | _ => ⟨0, by decide⟩
      invFun := fun j ↦
        match j.val with
        | 0 => ⟨2, by decide⟩
        | 1 => ⟨0, by decide⟩
        | _ => ⟨1, by decide⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  let y : Fin (max cs₁.length cs₂.length) → ℝ := fun _ ↦ 1
  let z : Fin (max cs₁.length cs₂.length) → ℝ := fun _ ↦ 0
  have hperf : Cslib.Algorithms.Lean.MaxFlow.IsPerfectMatching (fun _ ↦ true)
      (Cslib.Algorithms.Lean.MaxFlow.permMatching σ) :=
    Cslib.Algorithms.Lean.MaxFlow.isPerfectMatching_permMatching σ
  have hfeas : Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential (fun _ ↦ true) Δ y z := by
    intro u v _
    fin_cases u <;> fin_cases v <;> simp only [y, z, Δ, add_zero]
    · rw [h00]; norm_num
    · rw [h01]
    · rw [h02]; norm_num
    · rw [h10]; norm_num
    · rw [h11]; norm_num
    · rw [h12]
    · rw [h20]
    · rw [h21]; norm_num
    · rw [h22]; norm_num
  have htight : ∀ e ∈ Cslib.Algorithms.Lean.MaxFlow.permMatching σ, y e.1 + z e.2 = Δ e := by
    intro ⟨u, v⟩ he
    rw [Cslib.Algorithms.Lean.MaxFlow.mem_permMatching] at he
    dsimp only at he
    subst he
    fin_cases u
    · change 1 + 0 = bagCostMatrix realMetricCost h₁ h₂ (⟨0, by decide⟩, ⟨1, by decide⟩)
      rw [h01]; norm_num
    · change 1 + 0 = bagCostMatrix realMetricCost h₁ h₂ (⟨1, by decide⟩, ⟨2, by decide⟩)
      rw [h12]; norm_num
    · change 1 + 0 = bagCostMatrix realMetricCost h₁ h₂ (⟨2, by decide⟩, ⟨0, by decide⟩)
      rw [h20]; norm_num
  have hmin : Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching (fun _ ↦ true) Δ
      (Cslib.Algorithms.Lean.MaxFlow.permMatching σ) :=
    hperf.isMinCostPerfectMatching_of_tight hfeas htight
  rw [editDist_nodes_bag_matchingCost realMetricCost h₁ h₂ hmin,
    Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching]
  have hsum3 : (∑ u : Fin (max cs₁.length cs₂.length), Δ (u, σ u)) =
      Δ (⟨0, by decide⟩, ⟨1, by decide⟩) + Δ (⟨1, by decide⟩, ⟨2, by decide⟩) +
      Δ (⟨2, by decide⟩, ⟨0, by decide⟩) := by
    change ∑ u : Fin 3, Δ (u, σ u) = _
    rw [Fin.sum_univ_three]
    rfl
  rw [hsum3]
  change bagCostMatrix realMetricCost h₁ h₂ (⟨0, by decide⟩, ⟨1, by decide⟩) +
    bagCostMatrix realMetricCost h₁ h₂ (⟨1, by decide⟩, ⟨2, by decide⟩) +
    bagCostMatrix realMetricCost h₁ h₂ (⟨2, by decide⟩, ⟨0, by decide⟩) = 3
  rw [h01, h12, h20]
  norm_num

end RealBagWitness

section JsonWitness

/-- Concrete JSON sample `{"items": [10, 20], "tag": "ok"}`. -/
def jsonWitnessA : JsonSample ℤ :=
  ⟨.object
    [ ("items", .array [.value (.number 10), .value (.number 20)]),
      ("tag", .value (.string "ok")) ],
    by
      refine .object _ (by decide) fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine .array _ fun e he ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact .value _
      · exact .value _⟩

/-- Reordered JSON sample `{"tag": "ok", "items": [20, 10]}` (both keys and array elements
permuted). -/
def jsonWitnessB : JsonSample ℤ :=
  ⟨.object
    [ ("tag", .value (.string "ok")),
      ("items", .array [.value (.number 20), .value (.number 10)]) ],
    by
      refine .object _ (by decide) fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .value _
      · refine .array _ fun e he ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact .value _⟩

/-- Modified JSON sample `{"items": [10, 30], "tag": "ok"}`. -/
def jsonWitnessC : JsonSample ℤ :=
  ⟨.object
    [ ("items", .array [.value (.number 10), .value (.number 30)]),
      ("tag", .value (.string "ok")) ],
    by
      refine .object _ (by decide) fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine .array _ fun e he ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact .value _
      · exact .value _⟩

/-- `jsonWitnessA` and `jsonWitnessB` are HMIL-equivalent and have JSON edit distance `0`. -/
theorem jsonWitness_equiv_dist_zero :
    jsonEditDist (unitCost ℤ) jsonWitnessA jsonWitnessB = 0 := by
  rw [jsonEditDist_eq_zero_iff_jsonHmilEquiv (unitCost ℤ) (unitCost_isStrict ℤ)]
  change RawRLT.Equiv (psi (phi jsonWitnessA)).raw (psi (phi jsonWitnessB)).raw
  rw [psi_phi_raw, psi_phi_raw]
  let swap2 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  change RawRLT.Equiv
    (.object [("items", .bag [.value (.number 10), .value (.number 20)]),
              ("tag", .value (.string "ok"))])
    (.object [("tag", .value (.string "ok")),
              ("items", .bag [.value (.number 20), .value (.number 10)])])
  refine RawRLT.Equiv.object swap2 (fun i ↦ by fin_cases i <;> rfl) fun i ↦ ?_
  fin_cases i
  · exact RawRLT.Equiv.bag swap2 (fun j ↦ by fin_cases j <;> exact RawRLT.Equiv.value _)
  · exact RawRLT.Equiv.value _

/-- `jsonWitnessA` and `jsonWitnessB` represent the same element in `HMILCompatJson ℤ`. -/
theorem jsonWitness_quot_eq :
    (Quotient.mk (jsonHmilSetoid ℤ) jsonWitnessA : HMILCompatJson ℤ) =
      Quotient.mk (jsonHmilSetoid ℤ) jsonWitnessB :=
  Quotient.sound
    ((jsonEditDist_eq_zero_iff_jsonHmilEquiv (unitCost ℤ) (unitCost_isStrict ℤ) _ _).mp
      jsonWitness_equiv_dist_zero)

/-- `jsonWitnessA` and `jsonWitnessC` have exact JSON edit distance `1`. -/
theorem jsonWitness_distinct_dist_one :
    jsonEditDist (unitCost ℤ) jsonWitnessA jsonWitnessC = 1 := by
  rw [jsonEditDist_eq_editDist]
  let bA : List (RawRLT ℤ) := [.value (.number 10), .value (.number 20)]
  let bC : List (RawRLT ℤ) := [.value (.number 10), .value (.number 30)]
  let csA : List (String × RawRLT ℤ) := [("items", .bag bA), ("tag", .value (.string "ok"))]
  let csC : List (String × RawRLT ℤ) := [("items", .bag bC), ("tag", .value (.string "ok"))]
  have hA_raw : (psi (phi jsonWitnessA)).raw = .object csA := psi_phi_raw jsonWitnessA
  have hC_raw : (psi (phi jsonWitnessC)).raw = .object csC := psi_phi_raw jsonWitnessC
  have hA_val : (RawRLT.object csA).IsValid := hA_raw ▸ (psi (phi jsonWitnessA)).valid
  have hC_val : (RawRLT.object csC).IsValid := hC_raw ▸ (psi (phi jsonWitnessC)).valid
  have hA_eq : psi (phi jsonWitnessA) = ⟨.object csA, hA_val⟩ := RLT.ext hA_raw
  have hC_eq : psi (phi jsonWitnessC) = ⟨.object csC, hC_val⟩ := RLT.ext hC_raw
  rw [hA_eq, hC_eq, editDist_nodes_object (unitCost ℤ) hA_val hC_val]
  have hκ : (csA.map Prod.fst).toFinset = (csC.map Prod.fst).toFinset := rfl
  rw [hκ, Finset.sdiff_self, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
  change (∑ i : Fin 2, ∑ j : Fin 2, _) = 1
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, csA, csC,
    List.getElem_cons_zero, List.getElem_cons_succ, kroneckerDelta_eq_ite]
  have hne1 : ("items" : String) ≠ "tag" := by decide
  have hne2 : ("tag" : String) ≠ "items" := by decide
  simp only [hne1, hne2, ite_false, ite_true, mul_zero, mul_one, add_zero, editDist_self]
  have hbA : (RawRLT.bag bA).IsValid := by
    cases hA_val with | object _ _ h => exact h ("items", .bag bA) (by simp [csA])
  have hbC : (RawRLT.bag bC).IsValid := by
    cases hC_val with | object _ _ h => exact h ("items", .bag bC) (by simp [csC])
  let Δ := bagCostMatrix (unitCost ℤ) hbA hbC
  have h00 : Δ (⟨0, by decide⟩, ⟨0, by decide⟩) = 0 := by
    dsimp only [Δ]
    rw [bagCostMatrix_lt_lt (unitCost ℤ) hbA hbC (by decide) (by decide)]
    exact editDist_self _ _
  have h01 : Δ (⟨0, by decide⟩, ⟨1, by decide⟩) = 1 := by
    dsimp only [Δ]
    rw [bagCostMatrix_lt_lt (unitCost ℤ) hbA hbC (by decide) (by decide)]
    change editDist (unitCost ℤ) (some (RLT.value (.number 10))) (some (RLT.value (.number 30))) = 1
    rw [editDist_nodes_value]; simp only [JsonValue.dataType_number, ite_true]
    exact unitCost_ne (by simp)
  have h10 : Δ (⟨1, by decide⟩, ⟨0, by decide⟩) = 1 := by
    dsimp only [Δ]
    rw [bagCostMatrix_lt_lt (unitCost ℤ) hbA hbC (by decide) (by decide)]
    change editDist (unitCost ℤ) (some (RLT.value (.number 20))) (some (RLT.value (.number 10))) = 1
    rw [editDist_nodes_value]; simp only [JsonValue.dataType_number, ite_true]
    exact unitCost_ne (by simp)
  have h11 : Δ (⟨1, by decide⟩, ⟨1, by decide⟩) = 1 := by
    dsimp only [Δ]
    rw [bagCostMatrix_lt_lt (unitCost ℤ) hbA hbC (by decide) (by decide)]
    change editDist (unitCost ℤ) (some (RLT.value (.number 20))) (some (RLT.value (.number 30))) = 1
    rw [editDist_nodes_value]; simp only [JsonValue.dataType_number, ite_true]
    exact unitCost_ne (by simp)
  let y : Fin (max bA.length bC.length) → ℝ := fun i ↦ if i.val = 0 then 0 else 1
  let z : Fin (max bA.length bC.length) → ℝ := fun _ ↦ 0
  have hperf := Cslib.Algorithms.Lean.MaxFlow.isPerfectMatching_permMatching
    (Equiv.refl (Fin (max bA.length bC.length)))
  have hfeas : Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential (fun _ ↦ true) Δ y z := by
    intro u v _
    fin_cases u <;> fin_cases v <;> simp only [y, z, add_zero, ite_true]
    · rw [h00]
    · rw [h01]; norm_num
    · rw [h10]; norm_num
    · rw [h11]; norm_num
  have htight : ∀ e ∈ Cslib.Algorithms.Lean.MaxFlow.permMatching
      (Equiv.refl (Fin (max bA.length bC.length))), y e.1 + z e.2 = Δ e := by
    intro ⟨u, v⟩ he
    rw [Cslib.Algorithms.Lean.MaxFlow.mem_permMatching] at he
    dsimp only [Equiv.refl_apply] at he
    subst he
    fin_cases u
    · change 0 + 0 = Δ (⟨0, by decide⟩, ⟨0, by decide⟩)
      rw [h00]; norm_num
    · change 1 + 0 = Δ (⟨1, by decide⟩, ⟨1, by decide⟩)
      rw [h11]; norm_num
  have hmin := hperf.isMinCostPerfectMatching_of_tight hfeas htight
  rw [editDist_nodes_bag_matchingCost (unitCost ℤ) hbA hbC hmin,
    Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching]
  change ∑ u : Fin 2, Δ (u, u) = 1
  rw [Fin.sum_univ_two]
  change Δ (⟨0, by decide⟩, ⟨0, by decide⟩) + Δ (⟨1, by decide⟩, ⟨1, by decide⟩) = 1
  rw [h00, h11]
  norm_num

/-- `jsonWitnessA` and `jsonWitnessC` are distinct points of the metric space
`HMILCompatJson ℤ`. -/
theorem jsonWitness_quot_ne :
    (Quotient.mk (jsonHmilSetoid ℤ) jsonWitnessA : HMILCompatJson ℤ) ≠
      Quotient.mk (jsonHmilSetoid ℤ) jsonWitnessC := by
  intro heq
  have h0 : hmilCompatJsonDist (unitCost ℤ)
      (Quotient.mk (jsonHmilSetoid ℤ) jsonWitnessA)
      (Quotient.mk (jsonHmilSetoid ℤ) jsonWitnessC) = 0 := by
    rw [heq, hmilCompatJsonDist_mk, jsonEditDist_self]
  rw [hmilCompatJsonDist_mk, jsonWitness_distinct_dist_one] at h0
  norm_num at h0

end JsonWitness

end Papers.arxiv_2208_00782
