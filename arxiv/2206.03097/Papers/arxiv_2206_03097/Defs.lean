module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Mingfu Shao, "Locality-sensitive
   bucketing functions for the edit distance", arXiv:2206.03097,
   https://arxiv.org/abs/2206.03097, DOI: https://doi.org/10.4230/LIPIcs.WABI.2022.22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Edit-Distance Metric Properties and Locality-Sensitive Bucketing Definitions

Core definitions and metric foundations for formalizing Ke Chen and Mingfu Shao,
*Locality-sensitive bucketing functions for the edit distance* (`arXiv:2206.03097`, Section 2,
and the Section 4 setup for `f^r_B` and `(d₁, r)`-guaranteed subsets).

Length-`n` sequences over a finite alphabet `α` are represented by `Fin n → α`, equipped with the
canonical Levenshtein edit distance `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`
applied via `List.ofFn`.

## Main definitions

* `Papers.arxiv_2206_03097.seqEditDist`: Levenshtein edit distance between length-`n` sequences.
* `Papers.arxiv_2206_03097.neighborhood`: the `r`-neighborhood `N_n^r(s)` of a sequence `s`.
* `Papers.arxiv_2206_03097.IsLSB`: `(d₁, d₂)`-sensitive bucketing function predicate.
* `Papers.arxiv_2206_03097.neighborhoodBucketing`: the neighborhood bucketing function `f^r_B`.
* `Papers.arxiv_2206_03097.IsGuaranteed`: `(d₁, r)`-guaranteed subset predicate.

## Main results

* Metric laws (`editDist_unit_self`, `editDist_unit_eq_zero_iff`, `editDist_unit_comm`,
  `editDist_unit_triangle`) and script-splitting (`exists_split_of_script`) for unit edit distance.
* `Papers.arxiv_2206_03097.seqEditDist_le_one_iff_hammingDist_le_one`: for equal-length
  sequences, edit distance `≤ 1` coincides with Hamming distance `≤ 1`.
* `Papers.arxiv_2206_03097.card_neighborhood_one`: `|N_n^1(s)| = n (|α| - 1) + 1`.
* `Papers.arxiv_2206_03097.IsLSB.nonempty`: every `(d₁, d₂)`-sensitive bucketing function
  assigns every sequence to at least one bucket (Section 2).
* `Papers.arxiv_2206_03097.IsLSB.card_ge_of_pairwise_dist`: Lemma 1 (`lem:ind-set2`).
* `Papers.arxiv_2206_03097.isLSB_neighborhoodBucketing_iff`: `f^r_B` is `(d₁, 2r + 1)`-sensitive
  iff `B` is `(d₁, r)`-guaranteed (Section 4).
-/

public section

namespace Papers.arxiv_2206_03097

open Cslib.Algorithms.Lean.EditDistance

/-! ### Metric properties of unit Levenshtein edit distance on `List α` -/

section EditDistMetric

variable {α : Type*}

/-- Identity edit script keeping every character of `x` at zero cost. -/
private def idScript : List α → EditScript α
  | [] => []
  | a :: x => .sub a a :: idScript x

private theorem idScript_src (x : List α) : EditScript.src (idScript x) = x := by
  induction x with
  | nil => exact EditScript.src_nil
  | cons a x ih =>
    simp only [idScript, EditScript.src_cons, EditOp.src, List.singleton_append, ih]

private theorem idScript_tgt (x : List α) : EditScript.tgt (idScript x) = x := by
  induction x with
  | nil => exact EditScript.tgt_nil
  | cons a x ih =>
    simp only [idScript, EditScript.tgt_cons, EditOp.tgt, List.singleton_append, ih]

private theorem idScript_cost [DecidableEq α] (x : List α) :
    EditScript.cost Costs.unit (idScript x) = 0 := by
  induction x with
  | nil => exact EditScript.cost_nil Costs.unit
  | cons a x ih =>
    simp only [idScript, EditScript.cost_cons, EditOp.cost, Costs.unit_sub_self,
      Nat.zero_add, ih]

/-- Reflexivity of unit Levenshtein edit distance. -/
@[simp]
theorem editDist_unit_self [DecidableEq α] (x : List α) : editDist Costs.unit x x = 0 := by
  have hle := editDist_le_cost Costs.unit (idScript x)
  rw [idScript_src, idScript_tgt, idScript_cost] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem src_eq_tgt_of_cost_unit_eq_zero [DecidableEq α] {σ : EditScript α}
    (h : EditScript.cost Costs.unit σ = 0) : EditScript.src σ = EditScript.tgt σ := by
  induction σ with
  | nil => rw [EditScript.src_nil, EditScript.tgt_nil]
  | cons op σ ih =>
    rw [EditScript.cost_cons] at h
    have hop : op.cost Costs.unit = 0 := Nat.eq_zero_of_add_eq_zero_right h
    have hσ : EditScript.cost Costs.unit σ = 0 := Nat.eq_zero_of_add_eq_zero_left h
    cases op with
    | del a => simp [EditOp.cost] at hop
    | ins b => simp [EditOp.cost] at hop
    | sub a b =>
      simp only [EditOp.cost, Costs.unit_sub] at hop
      have hab : a = b := by
        by_contra hne
        simp [hne] at hop
      subst hab
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt, ih hσ]

/-- Unit edit distance vanishes if and only if the two words are equal. -/
theorem editDist_unit_eq_zero_iff [DecidableEq α] {x y : List α} :
    editDist Costs.unit x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hspec := optScript_spec Costs.unit x y
    have heq := src_eq_tgt_of_cost_unit_eq_zero (hspec.2.2.trans h)
    rw [hspec.1, hspec.2.1] at heq
    exact heq
  · rintro rfl
    exact editDist_unit_self x

/-- Reverse an edit operation by swapping deletions with insertions and reversing substitutions. -/
private def flipOp : EditOp α → EditOp α
  | .del a => .ins a
  | .ins b => .del b
  | .sub a b => .sub b a

/-- Reverse an edit script so its source and target are exchanged. -/
private def flipScript : EditScript α → EditScript α
  | [] => []
  | op :: σ => flipOp op :: flipScript σ

private theorem flipScript_src (σ : EditScript α) :
    EditScript.src (flipScript σ) = EditScript.tgt σ := by
  induction σ with
  | nil => rw [flipScript, EditScript.src_nil, EditScript.tgt_nil]
  | cons op σ ih =>
    cases op <;> simp only [flipScript, flipOp, EditScript.src_cons, EditScript.tgt_cons,
      EditOp.src, EditOp.tgt, ih]

private theorem flipScript_tgt (σ : EditScript α) :
    EditScript.tgt (flipScript σ) = EditScript.src σ := by
  induction σ with
  | nil => rw [flipScript, EditScript.tgt_nil, EditScript.src_nil]
  | cons op σ ih =>
    cases op <;> simp only [flipScript, flipOp, EditScript.src_cons, EditScript.tgt_cons,
      EditOp.src, EditOp.tgt, ih]

private theorem flipScript_cost_unit [DecidableEq α] (σ : EditScript α) :
    EditScript.cost Costs.unit (flipScript σ) = EditScript.cost Costs.unit σ := by
  induction σ with
  | nil => rfl
  | cons op σ ih =>
    cases op with
    | del a =>
      simp only [flipScript, flipOp, EditScript.cost_cons, EditOp.cost,
        Costs.unit_ins, Costs.unit_del, ih]
    | ins b =>
      simp only [flipScript, flipOp, EditScript.cost_cons, EditOp.cost,
        Costs.unit_del, Costs.unit_ins, ih]
    | sub a b =>
      simp only [flipScript, flipOp, EditScript.cost_cons, EditOp.cost, Costs.unit_sub, ih]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]

/-- Symmetry of unit Levenshtein edit distance. -/
theorem editDist_unit_comm [DecidableEq α] (x y : List α) :
    editDist Costs.unit x y = editDist Costs.unit y x := by
  apply le_antisymm
  · have h := editDist_le_cost Costs.unit (flipScript (optScript Costs.unit y x))
    rw [flipScript_src, flipScript_tgt, flipScript_cost_unit, tgt_optScript, src_optScript,
      cost_optScript] at h
    exact h
  · have h := editDist_le_cost Costs.unit (flipScript (optScript Costs.unit x y))
    rw [flipScript_src, flipScript_tgt, flipScript_cost_unit, tgt_optScript, src_optScript,
      cost_optScript] at h
    exact h

/-- Compose two compatible edit scripts `σ₁` (from `x` to `y`) and `σ₂` (from `y` to `z`). -/
def compScript : EditScript α → EditScript α → EditScript α
  | .del a :: σ₁, σ₂ => .del a :: compScript σ₁ σ₂
  | [], .ins c :: σ₂ => .ins c :: compScript [] σ₂
  | .ins b :: σ₁, .ins c :: σ₂ => .ins c :: compScript (.ins b :: σ₁) σ₂
  | .sub a b :: σ₁, .ins c :: σ₂ => .ins c :: compScript (.sub a b :: σ₁) σ₂
  | .ins _ :: σ₁, .del _ :: σ₂ => compScript σ₁ σ₂
  | .ins _ :: σ₁, .sub _ c :: σ₂ => .ins c :: compScript σ₁ σ₂
  | .sub a _ :: σ₁, .del _ :: σ₂ => .del a :: compScript σ₁ σ₂
  | .sub a _ :: σ₁, .sub _ c :: σ₂ => .sub a c :: compScript σ₁ σ₂
  | [], [] => []
  | [], .del _ :: _ => []
  | [], .sub _ _ :: _ => []
  | .ins _ :: _, [] => []
  | .sub _ _ :: _, [] => []
termination_by σ₁ σ₂ => σ₁.length + σ₂.length

/-- Composition of compatible edit scripts preserves source and target and is subadditive in unit
cost. -/
theorem compScript_spec [DecidableEq α] :
    ∀ (σ₁ σ₂ : EditScript α), EditScript.tgt σ₁ = EditScript.src σ₂ →
      EditScript.src (compScript σ₁ σ₂) = EditScript.src σ₁ ∧
      EditScript.tgt (compScript σ₁ σ₂) = EditScript.tgt σ₂ ∧
      EditScript.cost Costs.unit (compScript σ₁ σ₂) ≤
        EditScript.cost Costs.unit σ₁ + EditScript.cost Costs.unit σ₂
  | .del a :: σ₁, σ₂, h => by
    have h' : EditScript.tgt σ₁ = EditScript.src σ₂ := by
      simpa [EditScript.tgt_cons, EditOp.tgt] using h
    obtain ⟨hs, ht, hc⟩ := compScript_spec σ₁ σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_del, List.nil_append, hs, ht, true_and]
    omega
  | [], .ins c :: σ₂, h => by
    have h' : EditScript.tgt ([] : EditScript α) = EditScript.src σ₂ := by
      simpa [EditScript.src_cons, EditOp.src] using h
    obtain ⟨hs, ht, hc⟩ := compScript_spec [] σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_ins, List.nil_append, hs, ht, true_and]
    omega
  | .ins b :: σ₁, .ins c :: σ₂, h => by
    have h' : EditScript.tgt (.ins b :: σ₁) = EditScript.src σ₂ := by
      simpa [EditScript.src_cons, EditOp.src] using h
    obtain ⟨hs, ht, hc⟩ := compScript_spec (.ins b :: σ₁) σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_ins, List.nil_append, hs, ht, true_and] at hc ⊢
    omega
  | .sub a b :: σ₁, .ins c :: σ₂, h => by
    have h' : EditScript.tgt (.sub a b :: σ₁) = EditScript.src σ₂ := by
      simpa [EditScript.src_cons, EditOp.src] using h
    obtain ⟨hs, ht, hc⟩ := compScript_spec (.sub a b :: σ₁) σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_ins, List.nil_append, hs, ht, true_and] at hc ⊢
    omega
  | .ins b :: σ₁, .del b' :: σ₂, h => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨_, h'⟩ := h
    obtain ⟨hs, ht, hc⟩ := compScript_spec σ₁ σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_ins, Costs.unit_del, List.nil_append, hs, ht, true_and]
    omega
  | .ins b :: σ₁, .sub b' c :: σ₂, h => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨_, h'⟩ := h
    obtain ⟨hs, ht, hc⟩ := compScript_spec σ₁ σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_ins, Costs.unit_sub, List.nil_append, hs, ht, true_and]
    omega
  | .sub a b :: σ₁, .del b' :: σ₂, h => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨_, h'⟩ := h
    obtain ⟨hs, ht, hc⟩ := compScript_spec σ₁ σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_del, Costs.unit_sub, List.nil_append, hs, ht, true_and]
    omega
  | .sub a b :: σ₁, .sub b' c :: σ₂, h => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨hs, ht, hc⟩ := compScript_spec σ₁ σ₂ h'
    rw [compScript]
    simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
      EditOp.tgt, EditOp.cost, Costs.unit_sub, hs, ht, true_and]
    split_ifs <;> first | omega | simp_all
  | [], [], _ => by simp [compScript]
  | [], .del b :: _, h => by simp [EditScript.src_cons, EditOp.src] at h
  | [], .sub b c :: _, h => by simp [EditScript.src_cons, EditOp.src] at h
  | .ins b :: _, [], h => by simp [EditScript.tgt_cons, EditOp.tgt] at h
  | .sub a b :: _, [], h => by simp [EditScript.tgt_cons, EditOp.tgt] at h
termination_by σ₁ σ₂ => σ₁.length + σ₂.length

/-- Triangle inequality for unit Levenshtein edit distance. -/
theorem editDist_unit_triangle [DecidableEq α] (x y z : List α) :
    editDist Costs.unit x z ≤ editDist Costs.unit x y + editDist Costs.unit y z := by
  let σ₁ := optScript Costs.unit x y
  let σ₂ := optScript Costs.unit y z
  have hcompat : EditScript.tgt σ₁ = EditScript.src σ₂ := by
    rw [tgt_optScript, src_optScript]
  obtain ⟨hs, ht, hc⟩ := compScript_spec σ₁ σ₂ hcompat
  have hle := editDist_le_cost Costs.unit (compScript σ₁ σ₂)
  rw [hs, ht, src_optScript, tgt_optScript] at hle
  rw [cost_optScript, cost_optScript] at hc
  exact hle.trans hc

/-- Prepending the same character to both words preserves unit edit distance. -/
theorem editDist_unit_cons_cons_same [DecidableEq α] (c : α) (x y : List α) :
    editDist Costs.unit (c :: x) (c :: y) = editDist Costs.unit x y := by
  rw [editDist_cons_cons, Costs.unit_sub_self, Costs.unit_del, Costs.unit_ins, Nat.zero_add]
  have h1 : editDist Costs.unit x y ≤ 1 + editDist Costs.unit x (c :: y) := by
    have htri := editDist_unit_triangle x (c :: y) y
    have hdel : editDist Costs.unit (c :: y) y ≤ 1 := by
      have h := editDist_cons_left_le Costs.unit c y y
      simp only [Costs.unit_del, editDist_unit_self, Nat.add_zero] at h
      exact h
    omega
  have h2 : editDist Costs.unit x y ≤ 1 + editDist Costs.unit (c :: x) y := by
    have htri := editDist_unit_triangle x (c :: x) y
    have hins : editDist Costs.unit x (c :: x) ≤ 1 := by
      have h := editDist_cons_right_le Costs.unit c x x
      simp only [Costs.unit_ins, editDist_unit_self, Nat.add_zero] at h
      exact h
    omega
  omega

/-! ### Operation counts and script splitting -/

/-- Number of deletion operations in an edit script. -/
def numDel : EditScript α → ℕ
  | [] => 0
  | .del _ :: σ => numDel σ + 1
  | _ :: σ => numDel σ

/-- Number of insertion operations in an edit script. -/
def numIns : EditScript α → ℕ
  | [] => 0
  | .ins _ :: σ => numIns σ + 1
  | _ :: σ => numIns σ

/-- Number of non-identity substitution operations (`a ≠ b`) in an edit script. -/
def numSubNe [DecidableEq α] : EditScript α → ℕ
  | [] => 0
  | .sub a b :: σ => (if a = b then 0 else 1) + numSubNe σ
  | _ :: σ => numSubNe σ

@[simp] theorem numDel_nil : numDel ([] : EditScript α) = 0 := by rfl
@[simp] theorem numDel_cons_del (a : α) (σ : EditScript α) :
    numDel (.del a :: σ) = numDel σ + 1 := by rfl
@[simp] theorem numDel_cons_ins (b : α) (σ : EditScript α) :
    numDel (.ins b :: σ) = numDel σ := by rfl
@[simp] theorem numDel_cons_sub (a b : α) (σ : EditScript α) :
    numDel (.sub a b :: σ) = numDel σ := by rfl

@[simp] theorem numIns_nil : numIns ([] : EditScript α) = 0 := by rfl
@[simp] theorem numIns_cons_del (a : α) (σ : EditScript α) :
    numIns (.del a :: σ) = numIns σ := by rfl
@[simp] theorem numIns_cons_ins (b : α) (σ : EditScript α) :
    numIns (.ins b :: σ) = numIns σ + 1 := by rfl
@[simp] theorem numIns_cons_sub (a b : α) (σ : EditScript α) :
    numIns (.sub a b :: σ) = numIns σ := by rfl

@[simp] theorem numSubNe_nil [DecidableEq α] : numSubNe ([] : EditScript α) = 0 := by rfl
@[simp] theorem numSubNe_cons_del [DecidableEq α] (a : α) (σ : EditScript α) :
    numSubNe (.del a :: σ) = numSubNe σ := by rfl
@[simp] theorem numSubNe_cons_ins [DecidableEq α] (b : α) (σ : EditScript α) :
    numSubNe (.ins b :: σ) = numSubNe σ := by rfl
@[simp] theorem numSubNe_cons_sub [DecidableEq α] (a b : α) (σ : EditScript α) :
    numSubNe (.sub a b :: σ) = (if a = b then 0 else 1) + numSubNe σ := by rfl

/-- When composing two compatible edit scripts incurs zero cancellation (the composed unit cost
equals the sum of their costs), the number of non-identity substitutions is additive. -/
theorem numSubNe_compScript_of_cost_eq [DecidableEq α] :
    ∀ (σ₁ σ₂ : EditScript α),
      EditScript.tgt σ₁ = EditScript.src σ₂ →
      EditScript.cost Costs.unit (compScript σ₁ σ₂) =
        EditScript.cost Costs.unit σ₁ + EditScript.cost Costs.unit σ₂ →
      numSubNe (compScript σ₁ σ₂) = numSubNe σ₁ + numSubNe σ₂
  | .del a :: σ₁, σ₂, h, hcost => by
    have h' : EditScript.tgt σ₁ = EditScript.src σ₂ := by
      simpa [EditScript.tgt_cons, EditOp.tgt] using h
    rw [compScript] at hcost ⊢
    simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del] at hcost
    simp only [numSubNe_cons_del]
    exact numSubNe_compScript_of_cost_eq σ₁ σ₂ h' (by omega)
  | [], .ins c :: σ₂, h, hcost => by
    have h' : EditScript.tgt ([] : EditScript α) = EditScript.src σ₂ := by
      simpa [EditScript.src_cons, EditOp.src] using h
    rw [compScript] at hcost ⊢
    simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins] at hcost
    simp only [numSubNe_cons_ins]
    exact numSubNe_compScript_of_cost_eq [] σ₂ h' (by omega)
  | .ins b :: σ₁, .ins c :: σ₂, h, hcost => by
    have h' : EditScript.tgt (.ins b :: σ₁) = EditScript.src σ₂ := by
      simpa [EditScript.src_cons, EditOp.src] using h
    rw [compScript] at hcost ⊢
    have hcost' : EditScript.cost Costs.unit (compScript (.ins b :: σ₁) σ₂) =
        EditScript.cost Costs.unit (.ins b :: σ₁) + EditScript.cost Costs.unit σ₂ := by
      have hsub := EditScript.cost_cons Costs.unit (.ins c) (compScript (.ins b :: σ₁) σ₂)
      have hsub2 := EditScript.cost_cons Costs.unit (.ins c) σ₂
      simp only [EditOp.cost, Costs.unit_ins] at hsub hsub2
      omega
    simp only [numSubNe_cons_ins]
    exact numSubNe_compScript_of_cost_eq (.ins b :: σ₁) σ₂ h' hcost'
  | .sub a b :: σ₁, .ins c :: σ₂, h, hcost => by
    have h' : EditScript.tgt (.sub a b :: σ₁) = EditScript.src σ₂ := by
      simpa [EditScript.src_cons, EditOp.src] using h
    rw [compScript] at hcost ⊢
    have hcost' : EditScript.cost Costs.unit (compScript (.sub a b :: σ₁) σ₂) =
        EditScript.cost Costs.unit (.sub a b :: σ₁) + EditScript.cost Costs.unit σ₂ := by
      have hsub := EditScript.cost_cons Costs.unit (.ins c) (compScript (.sub a b :: σ₁) σ₂)
      have hsub2 := EditScript.cost_cons Costs.unit (.ins c) σ₂
      simp only [EditOp.cost, Costs.unit_ins] at hsub hsub2
      omega
    simp only [numSubNe_cons_ins]
    exact numSubNe_compScript_of_cost_eq (.sub a b :: σ₁) σ₂ h' hcost'
  | .ins b :: σ₁, .del b' :: σ₂, h, hcost => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨_, h'⟩ := h
    have hle := (compScript_spec σ₁ σ₂ h').2.2
    rw [compScript] at hcost
    simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins, Costs.unit_del] at hcost
    omega
  | .ins b :: σ₁, .sub b' c :: σ₂, h, hcost => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨rfl, h'⟩ := h
    have hle := (compScript_spec σ₁ σ₂ h').2.2
    rw [compScript] at hcost ⊢
    simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins, Costs.unit_sub] at hcost
    have hbc : b = c := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hcost
      omega
    subst hbc
    simp only [↓reduceIte, Nat.zero_add] at hcost
    simp only [numSubNe_cons_ins, numSubNe_cons_sub, ↓reduceIte, Nat.zero_add]
    exact numSubNe_compScript_of_cost_eq σ₁ σ₂ h' (by omega)
  | .sub a b :: σ₁, .del b' :: σ₂, h, hcost => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨rfl, h'⟩ := h
    have hle := (compScript_spec σ₁ σ₂ h').2.2
    rw [compScript] at hcost ⊢
    simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del, Costs.unit_sub] at hcost
    have hab : a = b := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hcost
      omega
    subst hab
    simp only [↓reduceIte, Nat.zero_add] at hcost
    simp only [numSubNe_cons_del, numSubNe_cons_sub, ↓reduceIte, Nat.zero_add]
    exact numSubNe_compScript_of_cost_eq σ₁ σ₂ h' (by omega)
  | .sub a b :: σ₁, .sub b' c :: σ₂, h, hcost => by
    simp only [EditScript.tgt_cons, EditScript.src_cons, EditOp.tgt, EditOp.src,
      List.singleton_append, List.cons.injEq] at h
    obtain ⟨rfl, h'⟩ := h
    have hle := (compScript_spec σ₁ σ₂ h').2.2
    rw [compScript] at hcost ⊢
    simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub] at hcost
    simp only [numSubNe_cons_sub]
    by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab; subst hbc
      simp only [↓reduceIte, Nat.zero_add] at hcost ⊢
      exact numSubNe_compScript_of_cost_eq σ₁ σ₂ h' (by omega)
    · subst hab
      simp only [↓reduceIte, hbc, Nat.zero_add] at hcost ⊢
      have ih := numSubNe_compScript_of_cost_eq σ₁ σ₂ h' (by omega)
      omega
    · subst hbc
      simp only [hab, ↓reduceIte, Nat.zero_add] at hcost ⊢
      have ih := numSubNe_compScript_of_cost_eq σ₁ σ₂ h' (by omega)
      omega
    · simp only [hab, hbc, ↓reduceIte] at hcost
      split_ifs at hcost <;> omega
  | [], [], _, _ => by simp [compScript]
  | [], .del b :: _, h, _ => by simp [EditScript.src_cons, EditOp.src] at h
  | [], .sub b c :: _, h, _ => by simp [EditScript.src_cons, EditOp.src] at h
  | .ins b :: _, [], h, _ => by simp [EditScript.tgt_cons, EditOp.tgt] at h
  | .sub a b :: _, [], h, _ => by simp [EditScript.tgt_cons, EditOp.tgt] at h
termination_by σ₁ σ₂ => σ₁.length + σ₂.length

/-- If an edit script `σ` contains at least one deletion, there is a source index `k` such that
replacing the `k`-th source character by any `c` yields a script to the same target with identical
unit cost. -/
theorem exists_del_idx_set [DecidableEq α] :
    ∀ (σ : EditScript α), 0 < numDel σ →
      ∃ k < (EditScript.src σ).length,
        ∀ c : α, ∃ σ' : EditScript α,
          EditScript.src σ' = (EditScript.src σ).set k c ∧
          EditScript.tgt σ' = EditScript.tgt σ ∧
          EditScript.cost Costs.unit σ' = EditScript.cost Costs.unit σ
  | [], h => by simp at h
  | .del a :: σ, _ => by
    refine ⟨0, by simp [EditScript.src_cons, EditOp.src], fun c ↦ ?_⟩
    refine ⟨.del c :: σ, ?_, ?_, ?_⟩
    · simp [EditScript.src_cons, EditOp.src]
    · simp [EditScript.tgt_cons, EditOp.tgt]
    · simp [EditScript.cost_cons, EditOp.cost, Costs.unit_del]
  | .ins b :: σ, h => by
    simp only [numDel_cons_ins] at h
    obtain ⟨k, hk, hrec⟩ := exists_del_idx_set σ h
    refine ⟨k, by simpa [EditScript.src_cons, EditOp.src] using hk, fun c ↦ ?_⟩
    obtain ⟨σ', hs', ht', hc'⟩ := hrec c
    refine ⟨.ins b :: σ', ?_, ?_, ?_⟩
    · simp [EditScript.src_cons, EditOp.src, hs']
    · simp [EditScript.tgt_cons, EditOp.tgt, ht']
    · simp [EditScript.cost_cons, EditOp.cost, Costs.unit_ins, hc']
  | .sub a b :: σ, h => by
    simp only [numDel_cons_sub] at h
    obtain ⟨k, hk, hrec⟩ := exists_del_idx_set σ h
    refine ⟨k + 1, by simp [EditScript.src_cons, EditOp.src]; omega, fun c ↦ ?_⟩
    obtain ⟨σ', hs', ht', hc'⟩ := hrec c
    refine ⟨.sub a b :: σ', ?_, ?_, ?_⟩
    · simp [EditScript.src_cons, EditOp.src, hs']
    · simp [EditScript.tgt_cons, EditOp.tgt, ht']
    · simp [EditScript.cost_cons, EditOp.cost, hc']

/-- Under unit costs, the cost of an edit script equals its deletions plus insertions plus
non-identity substitutions. -/
theorem cost_unit_eq_numDel_add_numIns_add_numSubNe [DecidableEq α] (σ : EditScript α) :
    EditScript.cost Costs.unit σ = numDel σ + numIns σ + numSubNe σ := by
  induction σ with
  | nil => simp only [EditScript.cost_nil, numDel, numIns, numSubNe]
  | cons op σ ih =>
    cases op with
    | del a =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_del, numDel, numIns, numSubNe]
      omega
    | ins b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_ins, numDel, numIns, numSubNe]
      omega
    | sub a b =>
      simp only [EditScript.cost_cons, EditOp.cost, Costs.unit_sub, numDel, numIns, numSubNe]
      omega

/-- Source length plus insertions equals target length plus deletions. -/
theorem length_src_add_numIns (σ : EditScript α) :
    (EditScript.src σ).length + numIns σ = (EditScript.tgt σ).length + numDel σ := by
  induction σ with
  | nil => simp only [EditScript.src_nil, EditScript.tgt_nil, List.length_nil, numDel, numIns]
  | cons op σ ih =>
    cases op with
    | del a =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
        List.length_append, List.length_singleton, List.length_nil, numDel, numIns]
      omega
    | ins b =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
        List.length_append, List.length_singleton, List.length_nil, numDel, numIns]
      omega
    | sub a b =>
      simp only [EditScript.src_cons, EditScript.tgt_cons, EditOp.src, EditOp.tgt,
        List.length_append, List.length_singleton, numDel, numIns]
      omega

/-- Split an edit script `σ` into two sequential scripts applying the first `d` deletions, `i`
insertions, and `k` non-identity substitutions in the first half, and the rest in the second. -/
def splitScript [DecidableEq α] : ℕ → ℕ → ℕ → EditScript α → EditScript α × EditScript α
  | _, _, _, [] => ([], [])
  | d, i, k, .del a :: σ =>
    if 0 < d then
      let p := splitScript (d - 1) i k σ
      (.del a :: p.1, p.2)
    else
      let p := splitScript 0 i k σ
      (.sub a a :: p.1, .del a :: p.2)
  | d, i, k, .ins b :: σ =>
    if 0 < i then
      let p := splitScript d (i - 1) k σ
      (.ins b :: p.1, .sub b b :: p.2)
    else
      let p := splitScript d 0 k σ
      (p.1, .ins b :: p.2)
  | d, i, k, .sub a b :: σ =>
    if a = b then
      let p := splitScript d i k σ
      (.sub a a :: p.1, .sub a a :: p.2)
    else if 0 < k then
      let p := splitScript d i (k - 1) σ
      (.sub a b :: p.1, .sub b b :: p.2)
    else
      let p := splitScript d i 0 σ
      (.sub a a :: p.1, .sub a b :: p.2)

/-- Specification of `splitScript`: source, intermediate word, target, costs, and intermediate
length. -/
theorem splitScript_spec [DecidableEq α] (σ : EditScript α) :
    ∀ d i k, d ≤ numDel σ → i ≤ numIns σ → k ≤ numSubNe σ →
      let p := splitScript d i k σ
      EditScript.src p.1 = EditScript.src σ ∧
      EditScript.tgt p.1 = EditScript.src p.2 ∧
      EditScript.tgt p.2 = EditScript.tgt σ ∧
      EditScript.cost Costs.unit p.1 = d + i + k ∧
      EditScript.cost Costs.unit p.2 =
        (numDel σ - d) + (numIns σ - i) + (numSubNe σ - k) ∧
      (EditScript.tgt p.1).length + d = (EditScript.src σ).length + i := by
  induction σ with
  | nil =>
    intro d i k hd hi hk
    simp only [numDel, numIns, numSubNe, Nat.le_zero] at hd hi hk
    subst hd hi hk
    simp [splitScript, numDel, numIns, numSubNe]
  | cons op σ ih =>
    intro d i k hd hi hk
    cases op with
    | del a =>
      simp only [numDel, numIns, numSubNe] at hd hi hk ⊢
      simp only [splitScript]
      split_ifs with hpos
      · have ih' := ih (d - 1) i k (by omega) hi hk
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_del, List.nil_append, List.singleton_append,
          List.length_cons]
        exact ⟨by rw [ih'.1], ih'.2.1, ih'.2.2.1, by omega, by omega, by omega⟩
      · have hd0 : d = 0 := by omega
        subst hd0
        have ih' := ih 0 i k (Nat.zero_le _) hi hk
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_del, Costs.unit_sub_self, List.singleton_append,
          List.length_cons]
        exact ⟨by rw [ih'.1], by rw [ih'.2.1], ih'.2.2.1, by omega, by omega, by omega⟩
    | ins b =>
      simp only [numDel, numIns, numSubNe] at hd hi hk ⊢
      simp only [splitScript]
      split_ifs with hpos
      · have ih' := ih d (i - 1) k hd (by omega) hk
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_ins, Costs.unit_sub_self, List.nil_append,
          List.singleton_append, List.length_cons]
        exact ⟨ih'.1, by rw [ih'.2.1], by rw [ih'.2.2.1], by omega, by omega, by omega⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        have ih' := ih d 0 k hd (Nat.zero_le _) hk
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_ins, List.nil_append, List.singleton_append]
        exact ⟨ih'.1, ih'.2.1, by rw [ih'.2.2.1], by omega, by omega, by omega⟩
    | sub a b =>
      simp only [numDel, numIns, numSubNe] at hd hi hk ⊢
      simp only [splitScript]
      split_ifs with hab hpos
      · subst hab
        simp only [↓reduceIte, Nat.zero_add] at hk ⊢
        have ih' := ih d i k hd hi hk
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_sub_self, List.singleton_append, List.length_cons]
        exact ⟨by rw [ih'.1], by rw [ih'.2.1], by rw [ih'.2.2.1], by omega, by omega, by omega⟩
      · simp only [hab, ↓reduceIte] at hk ⊢
        have ih' := ih d i (k - 1) hd hi (by omega)
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_sub, hab, ↓reduceIte,
          List.singleton_append, List.length_cons]
        exact ⟨by rw [ih'.1], by rw [ih'.2.1], by rw [ih'.2.2.1], by omega, by omega, by omega⟩
      · simp only [hab, ↓reduceIte] at hk ⊢
        have hk0 : k = 0 := by omega
        subst hk0
        have ih' := ih d i 0 hd hi (Nat.zero_le _)
        simp only [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons, EditOp.src,
          EditOp.tgt, EditOp.cost, Costs.unit_sub, hab, ↓reduceIte,
          List.singleton_append, List.length_cons]
        exact ⟨by rw [ih'.1], by rw [ih'.2.1], by rw [ih'.2.2.1], by omega, by omega, by omega⟩

/-- Given a script between two equal-length words with `D` deletions (= `D` insertions) and `S`
non-identity substitutions, choosing any `d ≤ D` and `k ≤ S` yields an intermediate word of the
same length at edit distance `≤ 2 d + k` from the source and `≤ 2 (D - d) + (S - k)` from the
target. -/
theorem exists_split_of_script [DecidableEq α] {σ : EditScript α}
    (hlen : (EditScript.src σ).length = (EditScript.tgt σ).length)
    {d k : ℕ} (hd : d ≤ numDel σ) (hk : k ≤ numSubNe σ) :
    ∃ w : List α, w.length = (EditScript.src σ).length ∧
      editDist Costs.unit (EditScript.src σ) w ≤ 2 * d + k ∧
      editDist Costs.unit w (EditScript.tgt σ) ≤ 2 * (numDel σ - d) + (numSubNe σ - k) := by
  have hdi : numDel σ = numIns σ := by
    have := length_src_add_numIns σ
    omega
  have hspec := splitScript_spec σ d d k hd (hdi ▸ hd) hk
  refine ⟨EditScript.tgt (splitScript d d k σ).1, by omega, ?_, ?_⟩
  · have h1 := editDist_le_cost Costs.unit (splitScript d d k σ).1
    rw [hspec.1, hspec.2.2.2.1] at h1
    omega
  · have h2 := editDist_le_cost Costs.unit (splitScript d d k σ).2
    rw [← hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.1] at h2
    omega

end EditDistMetric

/-! ### Length-`n` sequences, edit distance, and Hamming bridge -/

section Sequences

variable {α : Type*} [DecidableEq α]

/-- Levenshtein edit distance between two length-`n` sequences `s, t : Fin n → α`, defined via
`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`. -/
def seqEditDist {n : ℕ} (s t : Fin n → α) : ℕ :=
  editDist Costs.unit (List.ofFn s) (List.ofFn t)

/-- Bridge relating `seqEditDist` to `Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`. -/
theorem seqEditDist_eq_editDist {n : ℕ} (s t : Fin n → α) :
    seqEditDist s t = editDist Costs.unit (List.ofFn s) (List.ofFn t) := by rfl

@[simp]
theorem seqEditDist_self {n : ℕ} (s : Fin n → α) : seqEditDist s s = 0 :=
  editDist_unit_self (List.ofFn s)

/-- Zero edit distance characterizes sequence equality. -/
theorem seqEditDist_eq_zero_iff {n : ℕ} {s t : Fin n → α} :
    seqEditDist s t = 0 ↔ s = t := by
  rw [seqEditDist, editDist_unit_eq_zero_iff]
  exact ⟨fun h ↦ List.ofFn_injective h, congrArg List.ofFn⟩

/-- Symmetry of edit distance on length-`n` sequences. -/
theorem seqEditDist_comm {n : ℕ} (s t : Fin n → α) :
    seqEditDist s t = seqEditDist t s :=
  editDist_unit_comm (List.ofFn s) (List.ofFn t)

/-- Triangle inequality for edit distance on length-`n` sequences. -/
theorem seqEditDist_triangle {n : ℕ} (s u t : Fin n → α) :
    seqEditDist s t ≤ seqEditDist s u + seqEditDist u t :=
  editDist_unit_triangle (List.ofFn s) (List.ofFn u) (List.ofFn t)

/-- Prepending the same character preserves `seqEditDist`. -/
theorem seqEditDist_cons_cons_same {n : ℕ} (c : α) (s t : Fin n → α) :
    seqEditDist (Fin.cons c s) (Fin.cons c t) = seqEditDist s t := by
  simp only [seqEditDist, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  exact editDist_unit_cons_cons_same c (List.ofFn s) (List.ofFn t)

/-- Substitution script aligning two length-`n` sequences position-by-position. -/
private def pointwiseScript {n : ℕ} (s t : Fin n → α) : EditScript α :=
  List.ofFn fun i : Fin n ↦ EditOp.sub (s i) (t i)

omit [DecidableEq α] in
private theorem pointwiseScript_src {n : ℕ} (s t : Fin n → α) :
    EditScript.src (pointwiseScript s t) = List.ofFn s := by
  induction n with
  | zero => simp [pointwiseScript]
  | succ n ih =>
    simp only [pointwiseScript, List.ofFn_succ, EditScript.src_cons, EditOp.src,
      List.singleton_append]
    exact congrArg (s 0 :: ·) (ih (Fin.tail s) (Fin.tail t))

omit [DecidableEq α] in
private theorem pointwiseScript_tgt {n : ℕ} (s t : Fin n → α) :
    EditScript.tgt (pointwiseScript s t) = List.ofFn t := by
  induction n with
  | zero => simp [pointwiseScript]
  | succ n ih =>
    simp only [pointwiseScript, List.ofFn_succ, EditScript.tgt_cons, EditOp.tgt,
      List.singleton_append]
    exact congrArg (t 0 :: ·) (ih (Fin.tail s) (Fin.tail t))

private theorem hammingDist_succ {n : ℕ} (s t : Fin (n + 1) → α) :
    hammingDist s t = (if s 0 = t 0 then 0 else 1) + hammingDist (Fin.tail s) (Fin.tail t) := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  congr 1
  by_cases h : s 0 = t 0 <;> simp [h]

private theorem pointwiseScript_cost {n : ℕ} (s t : Fin n → α) :
    EditScript.cost Costs.unit (pointwiseScript s t) = hammingDist s t := by
  induction n with
  | zero => simp [pointwiseScript, hammingDist]
  | succ n ih =>
    rw [pointwiseScript, List.ofFn_succ, EditScript.cost_cons, EditOp.cost, Costs.unit_sub]
    have htail : EditScript.cost Costs.unit (pointwiseScript (Fin.tail s) (Fin.tail t)) =
        hammingDist (Fin.tail s) (Fin.tail t) := ih (Fin.tail s) (Fin.tail t)
    change (if s 0 = t 0 then 0 else 1) +
        EditScript.cost Costs.unit (pointwiseScript (Fin.tail s) (Fin.tail t)) = hammingDist s t
    rw [htail, hammingDist_succ]

/-- Edit distance on length-`n` sequences is at most Hamming distance. -/
theorem seqEditDist_le_hammingDist {n : ℕ} (s t : Fin n → α) :
    seqEditDist s t ≤ hammingDist s t := by
  have h := editDist_le_cost Costs.unit (pointwiseScript s t)
  rw [pointwiseScript_src, pointwiseScript_tgt, pointwiseScript_cost] at h
  exact h

/-- A script with zero deletions and zero insertions produces equal-length words whose Hamming
distance is bounded by the script's unit cost. -/
theorem hammingDist_le_cost_of_no_indel (σ : EditScript α)
    (hdel : numDel σ = 0) (hins : numIns σ = 0) :
    ∀ {n : ℕ} (s t : Fin n → α),
      EditScript.src σ = List.ofFn s → EditScript.tgt σ = List.ofFn t →
        hammingDist s t ≤ EditScript.cost Costs.unit σ := by
  induction σ with
  | nil =>
    intro n s t hs _
    have hlen : n = 0 := by
      have := congrArg List.length hs
      simpa using this.symm
    subst hlen
    simp [hammingDist]
  | cons op σ ih =>
    intro n s t hs ht
    cases op with
    | del a => simp [numDel] at hdel
    | ins b => simp [numIns] at hins
    | sub a b =>
      simp only [numDel, numIns] at hdel hins
      cases n with
      | zero =>
        simp [EditScript.src_cons, EditOp.src] at hs
      | succ n =>
        simp only [EditScript.src_cons, EditOp.src, List.singleton_append, List.ofFn_succ,
          List.cons.injEq] at hs
        simp only [EditScript.tgt_cons, EditOp.tgt, List.singleton_append, List.ofFn_succ,
          List.cons.injEq] at ht
        obtain ⟨rfl, hs'⟩ := hs
        obtain ⟨rfl, ht'⟩ := ht
        have htail := ih hdel hins (Fin.tail s) (Fin.tail t) hs' ht'
        rw [EditScript.cost_cons, EditOp.cost, Costs.unit_sub, hammingDist_succ]
        omega

/-- For equal-length sequences, edit distance at most `1` is equivalent to Hamming distance at
most `1` (every single edit between equal-length sequences is a single substitution). -/
theorem seqEditDist_le_one_iff_hammingDist_le_one {n : ℕ} {s t : Fin n → α} :
    seqEditDist s t ≤ 1 ↔ hammingDist s t ≤ 1 := by
  constructor
  · intro h
    let σ := optScript Costs.unit (List.ofFn s) (List.ofFn t)
    have hsrc : EditScript.src σ = List.ofFn s := src_optScript _ _ _
    have htgt : EditScript.tgt σ = List.ofFn t := tgt_optScript _ _ _
    have hcost : EditScript.cost Costs.unit σ = seqEditDist s t := cost_optScript _ _ _
    have hlen : (EditScript.src σ).length = (EditScript.tgt σ).length := by
      rw [hsrc, htgt]; simp
    have hdi : numDel σ = numIns σ := by
      have := length_src_add_numIns σ
      omega
    have hsum := cost_unit_eq_numDel_add_numIns_add_numSubNe σ
    have hdel0 : numDel σ = 0 := by omega
    have hins0 : numIns σ = 0 := by omega
    have hle := hammingDist_le_cost_of_no_indel σ hdel0 hins0 s t hsrc htgt
    omega
  · intro h
    exact (seqEditDist_le_hammingDist s t).trans h

/-- For equal-length sequences, edit distance equals `1` if and only if Hamming distance equals
`1`. -/
theorem seqEditDist_eq_one_iff_hammingDist_eq_one {n : ℕ} {s t : Fin n → α} :
    seqEditDist s t = 1 ↔ hammingDist s t = 1 := by
  constructor
  · intro h
    have hle : hammingDist s t ≤ 1 :=
      seqEditDist_le_one_iff_hammingDist_le_one.mp (le_of_eq h)
    have hne : hammingDist s t ≠ 0 := by
      intro h0
      have heq : s = t := hammingDist_eq_zero.mp h0
      rw [heq, seqEditDist_self] at h
      omega
    omega
  · intro h
    have hle : seqEditDist s t ≤ 1 :=
      seqEditDist_le_one_iff_hammingDist_le_one.mpr (le_of_eq h)
    have hne : seqEditDist s t ≠ 0 := by
      intro h0
      have heq : s = t := seqEditDist_eq_zero_iff.mp h0
      rw [heq, hammingDist_self] at h
      omega
    omega

private theorem hammingDist_update_self {n : ℕ} (s : Fin n → α) (i : Fin n) (c : α) :
    hammingDist s (Function.update s i c) = if c = s i then 0 else 1 := by
  by_cases hc : c = s i
  · subst hc; simp [Function.update_eq_self]
  · simp only [hc, ↓reduceIte, hammingDist]
    have hfilt : (Finset.univ.filter fun k ↦ s k ≠ Function.update s i c k) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hki : k = i
      · subst hki; simp [Ne.symm hc]
      · simp [hki]
    rw [hfilt, Finset.card_singleton]

/-- Substituting a single position yields edit distance at most `1`. -/
theorem seqEditDist_update_self_le_one {n : ℕ} (s : Fin n → α) (i : Fin n) (c : α) :
    seqEditDist s (Function.update s i c) ≤ 1 := by
  rw [seqEditDist_le_one_iff_hammingDist_le_one, hammingDist_update_self]
  split_ifs <;> omega

/-- Substituting a single position with a different character yields edit distance exactly `1`. -/
theorem seqEditDist_update_self_eq_one {n : ℕ} (s : Fin n → α) (i : Fin n) {c : α}
    (hc : c ≠ s i) : seqEditDist s (Function.update s i c) = 1 := by
  rw [seqEditDist_eq_one_iff_hammingDist_eq_one, hammingDist_update_self]
  simp [hc]

/-- If two sequences differ from `s` by single substitutions at distinct positions, their edit
distance is at least `2`. -/
theorem two_le_seqEditDist_update_update {n : ℕ} (s : Fin n → α) {i j : Fin n} (hij : i ≠ j)
    {c d : α} (hc : c ≠ s i) (hd : d ≠ s j) :
    2 ≤ seqEditDist (Function.update s i c) (Function.update s j d) := by
  by_contra hlt
  have hle : hammingDist (Function.update s i c) (Function.update s j d) ≤ 1 :=
    seqEditDist_le_one_iff_hammingDist_le_one.mp (by omega)
  have hsub : ({i, j} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun k ↦ Function.update s i c k ≠ Function.update s j d k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hk with rfl | rfl
    · simp [Function.update_self, Function.update_of_ne hij, hc]
    · simp [Function.update_self, Function.update_of_ne hij.symm, hd.symm]
  have hcard : 2 ≤ hammingDist (Function.update s i c) (Function.update s j d) := by
    calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
      _ ≤ (Finset.univ.filter
            (fun k ↦ Function.update s i c k ≠ Function.update s j d k)).card :=
          Finset.card_le_card hsub
  omega

/-- Any length-`n` sequence within edit distance `1` of both `s` and a single-position substitution
`Function.update s i c` (`c ≠ s i`) agrees with `s` at every position other than `i`. -/
theorem eq_update_of_seqEditDist_le_one_update {n : ℕ} {s v : Fin n → α} {i : Fin n} {c : α}
    (hc : c ≠ s i) (hvs : seqEditDist s v ≤ 1)
    (hvm : seqEditDist (Function.update s i c) v ≤ 1) :
    v = Function.update s i (v i) := by
  have hs1 : hammingDist s v ≤ 1 := seqEditDist_le_one_iff_hammingDist_le_one.mp hvs
  have hm1 : hammingDist (Function.update s i c) v ≤ 1 :=
    seqEditDist_le_one_iff_hammingDist_le_one.mp hvm
  funext j
  by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne hji]
    by_contra hne
    have hsi : s i = v i := by
      by_contra hnei
      have hsub : ({i, j} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun k ↦ s k ≠ v k) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl
        · exact hnei
        · exact Ne.symm hne
      have h2 : 2 ≤ hammingDist s v := by
        calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hji)).symm
          _ ≤ (Finset.univ.filter (fun k ↦ s k ≠ v k)).card := Finset.card_le_card hsub
      omega
    have hsub : ({i, j} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun k ↦ Function.update s i c k ≠ v k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hk with rfl | rfl
      · simp [hsi.symm, hc]
      · simp [Function.update_of_ne hji, Ne.symm hne]
    have h2 : 2 ≤ hammingDist (Function.update s i c) v := by
      calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hji)).symm
        _ ≤ (Finset.univ.filter (fun k ↦ Function.update s i c k ≠ v k)).card :=
            Finset.card_le_card hsub
    omega

/-- Splitting an optimal edit script between length-`n` sequences `s` and `t` yields a length-`n`
intermediate sequence `v` realizing any `(d, k)` partition of the `D` indel pairs and `S`
substitutions. -/
theorem exists_seq_split {n : ℕ} (s t : Fin n → α) :
    ∃ D S : ℕ, 2 * D + S = seqEditDist s t ∧
      ∀ d k, d ≤ D → k ≤ S →
        ∃ v : Fin n → α,
          seqEditDist s v ≤ 2 * d + k ∧
          seqEditDist v t ≤ 2 * (D - d) + (S - k) := by
  let σ := optScript Costs.unit (List.ofFn s) (List.ofFn t)
  have hsrc : EditScript.src σ = List.ofFn s := src_optScript _ _ _
  have htgt : EditScript.tgt σ = List.ofFn t := tgt_optScript _ _ _
  have hcost : EditScript.cost Costs.unit σ = seqEditDist s t := cost_optScript _ _ _
  have hlen : (EditScript.src σ).length = (EditScript.tgt σ).length := by
    rw [hsrc, htgt]; simp
  have hdi : numDel σ = numIns σ := by
    have := length_src_add_numIns σ
    omega
  refine ⟨numDel σ, numSubNe σ, ?_, ?_⟩
  · have := cost_unit_eq_numDel_add_numIns_add_numSubNe σ
    omega
  · intro d k hd hk
    obtain ⟨w, hwlen, h1, h2⟩ := exists_split_of_script hlen hd hk
    have hwn : w.length = n := by rw [hwlen, hsrc, List.length_ofFn]
    let v : Fin n → α := fun i ↦ w[i.1]'(by omega)
    have hv : List.ofFn v = w := by
      apply List.ext_getElem (by simp [hwn])
      intro i hi1 hi2
      simp [v]
    refine ⟨v, ?_, ?_⟩
    · rw [seqEditDist, hv, ← hsrc]; exact h1
    · rw [seqEditDist, hv, ← htgt]; exact h2

/-! ### Neighborhoods, LSB functions, and `(d₁, r)`-guaranteed subsets -/

/-- The `r`-neighborhood `N_n^r(s) = {t ∈ α^n | edit(s, t) ≤ r}` of a length-`n` sequence `s`. -/
def neighborhood [Fintype α] (n r : ℕ) (s : Fin n → α) : Finset (Fin n → α) :=
  Finset.univ.filter fun t ↦ seqEditDist s t ≤ r

/-- Membership in `neighborhood n r s`. -/
theorem mem_neighborhood_iff [Fintype α] {n r : ℕ} {s t : Fin n → α} :
    t ∈ neighborhood n r s ↔ seqEditDist s t ≤ r := by
  simp only [neighborhood, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every sequence belongs to its own `r`-neighborhood. -/
theorem self_mem_neighborhood [Fintype α] {n r : ℕ} (s : Fin n → α) :
    s ∈ neighborhood n r s := by
  rw [mem_neighborhood_iff, seqEditDist_self]
  exact Nat.zero_le r

/-- Neighborhoods are monotone in the radius `r`. -/
theorem neighborhood_mono [Fintype α] {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (s : Fin n → α) :
    neighborhood n r₁ s ⊆ neighborhood n r₂ s := by
  intro t ht
  rw [mem_neighborhood_iff] at ht ⊢
  exact ht.trans hr

/-- The exact size of the `1`-neighborhood of any length-`n` sequence is `n * (|α| - 1) + 1`. -/
theorem card_neighborhood_one [Fintype α] (n : ℕ) (s : Fin n → α) :
    (neighborhood n 1 s).card = n * (Fintype.card α - 1) + 1 := by
  let S : Finset (Fin n → α) :=
    Finset.univ.biUnion fun i : Fin n ↦
      (Finset.univ.filter fun c : α ↦ c ≠ s i).image (Function.update s i)
  have hS_not_mem : s ∉ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
      true_and, not_exists, not_and]
    intro i c hc heq
    have := congrFun heq i
    simp only [Function.update_self] at this
    exact hc this
  have hEq : neighborhood n 1 s = insert s S := by
    ext t
    simp only [mem_neighborhood_iff, seqEditDist_le_one_iff_hammingDist_le_one, Finset.mem_insert,
      S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter, true_and]
    constructor
    · intro h
      by_cases hst : t = s
      · exact Or.inl hst
      · right
        have hpos : 0 < hammingDist s t := hammingDist_pos.mpr (Ne.symm hst)
        have h1 : (Finset.univ.filter fun i ↦ s i ≠ t i).card = 1 := by
          have : hammingDist s t = 1 := by omega
          exact this
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        refine ⟨i, t i, ?_, ?_⟩
        · have himem : i ∈ Finset.univ.filter (fun k ↦ s k ≠ t k) := by rw [hi]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at himem
          exact Ne.symm himem
        · funext k
          by_cases hki : k = i
          · subst hki; simp
          · rw [Function.update_of_ne hki]
            by_contra hne
            have hkmem : k ∈ Finset.univ.filter (fun m ↦ s m ≠ t m) := by
              simp [hne]
            rw [hi, Finset.mem_singleton] at hkmem
            exact hki hkmem
    · rintro (rfl | ⟨i, c, _, rfl⟩)
      · simp
      · rw [hammingDist_update_self]; split_ifs <;> omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ (Finset.univ.filter fun c : α ↦ c ≠ s i).image (Function.update s i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hti htj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hti htj
    obtain ⟨c, hc, rfl⟩ := hti
    obtain ⟨d, _, heq⟩ := htj
    have := congrFun heq i
    simp only [Function.update_self, Function.update_of_ne hij] at this
    exact hc this.symm
  rw [hEq, Finset.card_insert_of_notMem hS_not_mem, Finset.card_biUnion hdisj]
  have hterm : ∀ i : Fin n,
      ((Finset.univ.filter fun c : α ↦ c ≠ s i).image (Function.update s i)).card =
        Fintype.card α - 1 := by
    intro i
    rw [Finset.card_image_of_injective _ (Function.update_injective s i)]
    have hfilt : (Finset.univ.filter fun c : α ↦ c ≠ s i) = Finset.univ.erase (s i) := by
      ext c; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [hterm]

/-- A bucketing function `f : (Fin n → α) → Finset B` is `(d₁, d₂)`-sensitive if any two sequences
at edit distance `≤ d₁` share a bucket, and any two sequences at edit distance `≥ d₂` have disjoint
bucket sets (Section 2, equations (1)–(2)). -/
structure IsLSB {B : Type*} {n : ℕ} (f : (Fin n → α) → Finset B) (d₁ d₂ : ℕ) : Prop where
  /-- LSB-property (1): sequences within distance `d₁` share at least one bucket. -/
  near : ∀ s t : Fin n → α, seqEditDist s t ≤ d₁ → ∃ b, b ∈ f s ∧ b ∈ f t
  /-- LSB-property (2): sequences at distance at least `d₂` share no bucket. -/
  far : ∀ s t : Fin n → α, d₂ ≤ seqEditDist s t → Disjoint (f s) (f t)

/-- Characterization of `IsLSB` in terms of `Finset` intersection. -/
theorem isLSB_iff {B : Type*} [DecidableEq B] {n : ℕ} {f : (Fin n → α) → Finset B} {d₁ d₂ : ℕ} :
    IsLSB f d₁ d₂ ↔
      (∀ s t : Fin n → α, seqEditDist s t ≤ d₁ → (f s ∩ f t).Nonempty) ∧
      (∀ s t : Fin n → α, d₂ ≤ seqEditDist s t → f s ∩ f t = ∅) := by
  constructor
  · intro h
    refine ⟨fun s t hd ↦ ?_, fun s t hd ↦ Finset.disjoint_iff_inter_eq_empty.mp (h.far s t hd)⟩
    obtain ⟨b, hbs, hbt⟩ := h.near s t hd
    exact ⟨b, Finset.mem_inter.mpr ⟨hbs, hbt⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s t hd ↦ ?_, fun s t hd ↦ Finset.disjoint_iff_inter_eq_empty.mpr (h2 s t hd)⟩
    obtain ⟨b, hb⟩ := h1 s t hd
    exact ⟨b, (Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp hb).2⟩

/-- Section 2 inline observation: every `(d₁, d₂)`-sensitive bucketing function assigns every
sequence to at least one bucket. -/
theorem IsLSB.nonempty {B : Type*} {n d₁ d₂ : ℕ} {f : (Fin n → α) → Finset B}
    (hf : IsLSB f d₁ d₂) (s : Fin n → α) : (f s).Nonempty := by
  obtain ⟨b, hb, _⟩ := hf.near s s (by simp)
  exact ⟨b, hb⟩

/-- **Lemma 1 (`lem:ind-set2`)**: If `N_n^{d₁}(s)` contains a subset `X` of sequences whose
pairwise edit distances are all at least `d₂`, then any `(d₁, d₂)`-sensitive bucketing function
`f` satisfies `|f(s)| ≥ |X|`. -/
theorem IsLSB.card_ge_of_pairwise_dist [Fintype α] {B : Type*} {n d₁ d₂ : ℕ}
    {f : (Fin n → α) → Finset B} (hf : IsLSB f d₁ d₂) (s : Fin n → α)
    {X : Finset (Fin n → α)} (hX_sub : X ⊆ neighborhood n d₁ s)
    (hX_sep : ∀ t₁ ∈ X, ∀ t₂ ∈ X, t₁ ≠ t₂ → d₂ ≤ seqEditDist t₁ t₂) :
    X.card ≤ (f s).card := by
  classical
  have hex : ∀ t : X, ∃ b ∈ f s, b ∈ f t.1 := by
    intro t
    have hmem : t.1 ∈ neighborhood n d₁ s := hX_sub t.2
    rw [mem_neighborhood_iff] at hmem
    exact hf.near s t.1 hmem
  choose g hgs hgt using hex
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ hEq
    by_contra hne
    have hne' : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
    have hdisj := hf.far t₁.1 t₂.1 (hX_sep t₁.1 t₁.2 t₂.1 t₂.2 hne')
    exact Finset.disjoint_left.mp hdisj (hgt t₁) (hEq ▸ hgt t₂)
  calc X.card = Fintype.card X := (Fintype.card_coe X).symm
    _ ≤ Fintype.card (f s) :=
        Fintype.card_le_of_injective (fun t : X ↦ ⟨g t, hgs t⟩)
          (fun t₁ t₂ h ↦ hg_inj (congrArg Subtype.val h))
    _ = (f s).card := Fintype.card_coe (f s)

/-- The neighborhood bucketing function `f^r_B : α^n → P(B)` mapping each length-`n` sequence `s`
to `{v ∈ B | edit(s, v) ≤ r}` (Section 4). -/
def neighborhoodBucketing {n : ℕ} (B : Finset (Fin n → α)) (r : ℕ) (s : Fin n → α) :
    Finset B :=
  B.attach.filter fun v ↦ seqEditDist s v.1 ≤ r

/-- Membership in `neighborhoodBucketing B r s`. -/
theorem mem_neighborhoodBucketing_iff {n : ℕ} {B : Finset (Fin n → α)} {r : ℕ}
    {s : Fin n → α} {v : B} :
    v ∈ neighborhoodBucketing B r s ↔ seqEditDist s v.1 ≤ r := by
  simp only [neighborhoodBucketing, Finset.mem_filter, Finset.mem_attach, true_and]

/-- The cardinality of `f^r_B(s)` equals `|N_n^r(s) ∩ B|`. -/
theorem card_neighborhoodBucketing [Fintype α] {n : ℕ} (B : Finset (Fin n → α)) (r : ℕ)
    (s : Fin n → α) :
    (neighborhoodBucketing B r s).card = (neighborhood n r s ∩ B).card := by
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    rw [mem_neighborhoodBucketing_iff] at hv
    exact Finset.mem_inter.mpr ⟨mem_neighborhood_iff.mpr hv, v.2⟩
  · intro v₁ _ v₂ _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hw
    exact ⟨⟨w, hwB⟩, mem_neighborhoodBucketing_iff.mpr (mem_neighborhood_iff.mp hwN), rfl⟩

/-- A subset `B ⊆ α^n` is `(d₁, r)`-guaranteed if every pair of sequences within edit distance
`d₁` has a common `r`-neighbor in `B` (Section 4). -/
def IsGuaranteed [Fintype α] {n : ℕ} (B : Finset (Fin n → α)) (d₁ r : ℕ) : Prop :=
  ∀ s t : Fin n → α, seqEditDist s t ≤ d₁ → (neighborhood n r s ∩ neighborhood n r t ∩ B).Nonempty

/-- Elementwise characterization of `IsGuaranteed`. -/
theorem isGuaranteed_iff [Fintype α] {n : ℕ} {B : Finset (Fin n → α)} {d₁ r : ℕ} :
    IsGuaranteed B d₁ r ↔
      ∀ s t : Fin n → α, seqEditDist s t ≤ d₁ →
        ∃ v ∈ B, seqEditDist s v ≤ r ∧ seqEditDist t v ≤ r := by
  constructor
  · intro h s t hst
    obtain ⟨v, hv⟩ := h s t hst
    simp only [Finset.mem_inter, mem_neighborhood_iff] at hv
    exact ⟨v, hv.2, hv.1.1, hv.1.2⟩
  · intro h s t hst
    obtain ⟨v, hvB, hsv, htv⟩ := h s t hst
    exact ⟨v, by simp [mem_neighborhood_iff, hvB, hsv, htv]⟩

/-- Section 4 equivalence: for any subset `B ⊆ α^n` and radius `r`, the neighborhood bucketing
function `f^r_B` is `(d₁, 2r + 1)`-sensitive if and only if `B` is `(d₁, r)`-guaranteed. -/
theorem isLSB_neighborhoodBucketing_iff [Fintype α] {n : ℕ} {B : Finset (Fin n → α)}
    {d₁ r : ℕ} :
    IsLSB (neighborhoodBucketing B r) d₁ (2 * r + 1) ↔ IsGuaranteed B d₁ r := by
  rw [isGuaranteed_iff]
  constructor
  · intro h s t hst
    obtain ⟨v, hvs, hvt⟩ := h.near s t hst
    rw [mem_neighborhoodBucketing_iff] at hvs hvt
    exact ⟨v.1, v.2, hvs, hvt⟩
  · intro h
    refine ⟨fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩
    · obtain ⟨v, hvB, hsv, htv⟩ := h s t hst
      exact ⟨⟨v, hvB⟩, mem_neighborhoodBucketing_iff.mpr hsv, mem_neighborhoodBucketing_iff.mpr htv⟩
    · rw [Finset.disjoint_left]
      intro v hvs hvt
      rw [mem_neighborhoodBucketing_iff] at hvs hvt
      have htri := seqEditDist_triangle s v.1 t
      rw [seqEditDist_comm v.1 t] at htri
      omega

end Sequences

end Papers.arxiv_2206_03097
