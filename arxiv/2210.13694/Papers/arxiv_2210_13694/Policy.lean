module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yuan, Shaojie Tang, "Worst-Case
   Adaptive Submodular Cover", arXiv:2210.13694, https://arxiv.org/abs/2210.13694. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13694.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Adaptive Policies and Worst-Case Objectives

This module formalizes deterministic adaptive policies (`Policy`), their execution traces
(`Policy.selectedList`, `Policy.selectedSet`), prefix observations and costs
(`Policy.prefixPartial`, `Policy.prefixCost`), worst-case utility (`worstCaseUtility`),
worst-case cost (`worstCaseCost`), and the optimal cover and budgeted-maximization objective
values (`optimalCoverCost`, `optimalBudgetUtility`) from Sections 2–4 of Jing Yuan and
Shaojie Tang, *Worst-Case Adaptive Submodular Cover* (`arXiv:2210.13694`,
`main.tex:130-154, 181-183, 401-403`).
-/

public section

namespace Papers.arxiv_2210_13694

/-! ## Deterministic Adaptive Policies -/

/-- A deterministic adaptive policy maps the current observed partial realization `ψ` to the next
item `some e` to select, or `none` to terminate (`main.tex:130-132`). -/
@[ext]
structure Policy (E O : Type*) where
  /-- Next item selected given partial observation `ψ`, or `none` to stop. -/
  next : PartialRealization E O → Option E

namespace Policy

variable {E O : Type*}

/-- The empty policy that immediately terminates without selecting any items. -/
def empty : Policy E O := ⟨fun _ ↦ none⟩

/-- The singleton policy that selects a single item `e` and then terminates. -/
def singleton [Fintype E] (e : E) : Policy E O :=
  ⟨fun ψ ↦ if ψ.dom.Nonempty then none else some e⟩

/-- A deterministic policy that selects all items in `E` (in an arbitrary order) and stops. -/
noncomputable def full [Fintype E] [DecidableEq E] : Policy E O :=
  ⟨fun ψ ↦ if h : (Finset.univ \ ψ.dom).Nonempty then some h.choose else none⟩

section Execution

variable [Fintype E] [DecidableEq E]

/-- Auxiliary fuel-bounded execution of policy `π` under realization `ϕ` starting from partial
realization `ψ`. Stops if `π.next ψ = none` or if `π.next ψ` is already in `ψ.dom`. -/
def runListAux (π : Policy E O) (ϕ : E → O) : ℕ → PartialRealization E O → List E
  | 0, _ => []
  | fuel + 1, ψ =>
    match π.next ψ with
    | none => []
    | some e =>
      if e ∈ ψ.dom then []
      else e :: runListAux π ϕ fuel (ψ.insert e (ϕ e))

/-- The ordered list of distinct items selected by policy `π` under realization `ϕ`. -/
def selectedList (π : Policy E O) (ϕ : E → O) : List E :=
  runListAux π ϕ (Fintype.card E) ⊥

/-- The subset `E(π, ϕ) ⊆ E` of items selected by policy `π` under realization `ϕ`. -/
def selectedSet (π : Policy E O) (ϕ : E → O) : Finset E :=
  (selectedList π ϕ).toFinset

/-- Equation lemma for `runListAux` at fuel `0`. -/
@[simp]
theorem runListAux_zero (π : Policy E O) (ϕ : E → O) (ψ : PartialRealization E O) :
    runListAux π ϕ 0 ψ = [] := by
  simp only [runListAux]

/-- Equation lemma for `runListAux` when `π.next ψ = none`. -/
theorem runListAux_succ_none (π : Policy E O) (ϕ : E → O) (fuel : ℕ)
    {ψ : PartialRealization E O} (hnext : π.next ψ = none) :
    runListAux π ϕ (fuel + 1) ψ = [] := by
  simp only [runListAux, hnext]

/-- Equation lemma for `runListAux` when `π.next ψ = some e` and `e ∈ ψ.dom`. -/
theorem runListAux_succ_some_mem (π : Policy E O) (ϕ : E → O) (fuel : ℕ)
    {ψ : PartialRealization E O} {e : E} (hnext : π.next ψ = some e) (he : e ∈ ψ.dom) :
    runListAux π ϕ (fuel + 1) ψ = [] := by
  simp only [runListAux, hnext, he, ↓reduceIte]

/-- Equation lemma for `runListAux` when `π.next ψ = some e` and `e ∉ ψ.dom`. -/
theorem runListAux_succ_some_notMem (π : Policy E O) (ϕ : E → O) (fuel : ℕ)
    {ψ : PartialRealization E O} {e : E} (hnext : π.next ψ = some e) (he : e ∉ ψ.dom) :
    runListAux π ϕ (fuel + 1) ψ = e :: runListAux π ϕ fuel (ψ.insert e (ϕ e)) := by
  simp only [runListAux, hnext, he, ↓reduceIte]

/-- Unfolding lemma relating `selectedList` to `runListAux`. -/
theorem selectedList_eq_runListAux (π : Policy E O) (ϕ : E → O) :
    selectedList π ϕ = runListAux π ϕ (Fintype.card E) ⊥ := by
  simp only [selectedList]

/-- Unfolding lemma relating `selectedSet` to `(selectedList π ϕ).toFinset`. -/
theorem selectedSet_eq_toFinset (π : Policy E O) (ϕ : E → O) :
    selectedSet π ϕ = (selectedList π ϕ).toFinset := by
  simp only [selectedSet]

/-- Every item produced by `runListAux` from `ψ` lies outside `ψ.dom`. -/
theorem runListAux_disjoint_dom (π : Policy E O) (ϕ : E → O) :
    ∀ (fuel : ℕ) (ψ : PartialRealization E O) (x : E),
      x ∈ runListAux π ϕ fuel ψ → x ∉ ψ.dom
  | 0, _, _, hx => by cases hx
  | fuel + 1, ψ, x, hx => by
    unfold runListAux at hx
    cases hnext : π.next ψ with
    | none => simp only [hnext] at hx; cases hx
    | some e =>
      simp only [hnext] at hx
      split_ifs at hx with he
      · cases hx
      · rcases List.mem_cons.mp hx with rfl | htail
        · exact he
        · have hnot := runListAux_disjoint_dom π ϕ fuel (ψ.insert e (ϕ e)) x htail
          rw [PartialRealization.dom_insert] at hnot
          exact fun hmem ↦ hnot (Finset.mem_insert_of_mem hmem)

/-- `runListAux` never repeats an item. -/
theorem runListAux_nodup (π : Policy E O) (ϕ : E → O) :
    ∀ (fuel : ℕ) (ψ : PartialRealization E O), (runListAux π ϕ fuel ψ).Nodup
  | 0, _ => List.nodup_nil
  | fuel + 1, ψ => by
    unfold runListAux
    cases hnext : π.next ψ with
    | none => exact List.nodup_nil
    | some e =>
      dsimp only
      split_ifs with he
      · exact List.nodup_nil
      · refine List.nodup_cons.mpr ⟨?_, runListAux_nodup π ϕ fuel (ψ.insert e (ϕ e))⟩
        intro hmem
        have hnot := runListAux_disjoint_dom π ϕ fuel (ψ.insert e (ϕ e)) e hmem
        rw [PartialRealization.dom_insert] at hnot
        exact hnot (Finset.mem_insert_self e ψ.dom)

/-- The list of items selected by a policy has no duplicates. -/
theorem selectedList_nodup (π : Policy E O) (ϕ : E → O) : (selectedList π ϕ).Nodup :=
  runListAux_nodup π ϕ (Fintype.card E) ⊥

/-- Once fuel is at least `|E| - |dom(ψ)|`, `runListAux` is independent of the fuel budget. -/
theorem runListAux_eq_of_sufficient_fuel (π : Policy E O) (ϕ : E → O) :
    ∀ (fuel₁ fuel₂ : ℕ) (ψ : PartialRealization E O),
      Fintype.card E - ψ.dom.card ≤ fuel₁ →
      Fintype.card E - ψ.dom.card ≤ fuel₂ →
      runListAux π ϕ fuel₁ ψ = runListAux π ϕ fuel₂ ψ
  | 0, fuel₂, ψ, h₁, _ => by
    have hcard : ψ.dom.card = Fintype.card E := by
      have hle := Finset.card_le_univ ψ.dom
      omega
    have huniv : ψ.dom = Finset.univ := Finset.eq_univ_of_card ψ.dom hcard
    cases fuel₂ with
    | zero => rfl
    | succ f₂ =>
      unfold runListAux
      cases π.next ψ with
      | none => rfl
      | some e =>
        have he : e ∈ ψ.dom := huniv ▸ Finset.mem_univ e
        simp only [he, ↓reduceIte]
  | fuel₁ + 1, 0, ψ, _, h₂ => by
    have hcard : ψ.dom.card = Fintype.card E := by
      have hle := Finset.card_le_univ ψ.dom
      omega
    have huniv : ψ.dom = Finset.univ := Finset.eq_univ_of_card ψ.dom hcard
    unfold runListAux
    cases π.next ψ with
    | none => rfl
    | some e =>
      have he : e ∈ ψ.dom := huniv ▸ Finset.mem_univ e
      simp only [he, ↓reduceIte]
  | fuel₁ + 1, fuel₂ + 1, ψ, h₁, h₂ => by
    unfold runListAux
    cases hnext : π.next ψ with
    | none => rfl
    | some e =>
      dsimp only
      split_ifs with he
      · rfl
      · congr 1
        refine runListAux_eq_of_sufficient_fuel π ϕ fuel₁ fuel₂ (ψ.insert e (ϕ e)) ?_ ?_
        · rw [PartialRealization.dom_insert, Finset.card_insert_of_notMem he]
          omega
        · rw [PartialRealization.dom_insert, Finset.card_insert_of_notMem he]
          omega

/-- Partial realization observed after executing the first `k` items of `π` under `ϕ`. -/
def prefixPartial (π : Policy E O) (ϕ : E → O) (k : ℕ) : PartialRealization E O :=
  PartialRealization.restrict ϕ ((selectedList π ϕ).take k).toFinset

@[simp]
theorem prefixPartial_zero (π : Policy E O) (ϕ : E → O) : prefixPartial π ϕ 0 = ⊥ := by
  simp only [prefixPartial, List.take_zero, List.toFinset_nil, PartialRealization.restrict_empty]

/-- At the full execution length, `prefixPartial` restricts `ϕ` to `selectedSet π ϕ`. -/
theorem prefixPartial_length (π : Policy E O) (ϕ : E → O) :
    prefixPartial π ϕ (selectedList π ϕ).length =
      PartialRealization.restrict ϕ (selectedSet π ϕ) := by
  simp only [prefixPartial, List.take_length, selectedSet]

/-- Every prefix partial realization along an execution under `ϕ` is consistent with `ϕ`. -/
theorem prefixPartial_consistent (π : Policy E O) (ϕ : E → O) (k : ℕ) :
    (prefixPartial π ϕ k).Consistent ϕ :=
  PartialRealization.consistent_restrict ϕ _

/-- Prefix partial realizations grow monotonically with step index `k`. -/
theorem prefixPartial_mono (π : Policy E O) (ϕ : E → O) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixPartial π ϕ k₁ ≤ prefixPartial π ϕ k₂ := by
  refine PartialRealization.restrict_mono ϕ fun x hx ↦ ?_
  rw [List.mem_toFinset] at hx ⊢
  rw [List.mem_iff_getElem] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  have hi_len : i < (selectedList π ϕ).length := lt_of_lt_of_le hi (List.length_take_le' _ _)
  have hi_k₁ : i < k₁ := lt_of_lt_of_le hi (List.length_take_le _ _)
  refine ⟨i, ?_, ?_⟩
  · rw [List.length_take]
    exact lt_min (lt_of_lt_of_le hi_k₁ hk) hi_len
  · simp only [List.getElem_take]

/-- The domain of `prefixPartial π ϕ k` is the set of the first `k` selected items. -/
theorem dom_prefixPartial (π : Policy E O) (ϕ : E → O) (k : ℕ) :
    (prefixPartial π ϕ k).dom = ((selectedList π ϕ).take k).toFinset :=
  PartialRealization.dom_restrict ϕ _

/-- Step recursion for `prefixPartial`: adding the `k`-th selected item updates the observation. -/
theorem prefixPartial_succ (π : Policy E O) (ϕ : E → O) {k : ℕ}
    (hk : k < (selectedList π ϕ).length) :
    prefixPartial π ϕ (k + 1) =
      (prefixPartial π ϕ k).insert ((selectedList π ϕ)[k]) (ϕ ((selectedList π ϕ)[k])) := by
  unfold prefixPartial
  have hset :
      ((selectedList π ϕ).take (k + 1)).toFinset =
        Insert.insert (selectedList π ϕ)[k] ((selectedList π ϕ).take k).toFinset := by
    rw [List.take_succ_eq_append_getElem hk, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty]
    tauto
  rw [hset]
  exact PartialRealization.restrict_insert ϕ _ _

/-- The `k`-th selected item is not yet in the domain of `prefixPartial π ϕ k`. -/
theorem getElem_notMem_dom_prefixPartial (π : Policy E O) (ϕ : E → O) {k : ℕ}
    (hk : k < (selectedList π ϕ).length) :
    (selectedList π ϕ)[k] ∉ (prefixPartial π ϕ k).dom := by
  rw [dom_prefixPartial, List.mem_toFinset]
  intro hmem
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hEq⟩ := hmem
  have hj_lt : j < k := lt_of_lt_of_le hj (List.length_take_le k _)
  have hj_len : j < (selectedList π ϕ).length := lt_trans hj_lt hk
  rw [List.getElem_take] at hEq
  have hidx := (List.nodup_iff_injective_getElem.mp (selectedList_nodup π ϕ))
    (a₁ := ⟨j, hj_len⟩) (a₂ := ⟨k, hk⟩) hEq
  exact Nat.ne_of_lt hj_lt (Fin.mk.inj hidx)

/-- Auxiliary characterization of every step of `runListAux`. -/
theorem runListAux_step (π : Policy E O) (ϕ : E → O) :
    ∀ (fuel : ℕ) (ψ : PartialRealization E O),
      ψ.Consistent ϕ →
      ∀ (k : ℕ) (hk : k < (runListAux π ϕ fuel ψ).length),
        let ψk := PartialRealization.restrict ϕ (ψ.dom ∪ ((runListAux π ϕ fuel ψ).take k).toFinset)
        π.next ψk = some ((runListAux π ϕ fuel ψ)[k]) ∧
          (runListAux π ϕ fuel ψ)[k] ∉ ψk.dom
  | 0, _, _, _, hk => by simp [runListAux] at hk
  | fuel + 1, ψ, hcons, k, hk => by
    cases hnext : π.next ψ with
    | none =>
      have hnil : runListAux π ϕ (fuel + 1) ψ = [] := by simp [runListAux, hnext]
      simp [hnil] at hk
    | some e =>
      by_cases he : e ∈ ψ.dom
      · have hnil : runListAux π ϕ (fuel + 1) ψ = [] := by simp [runListAux, hnext, he]
        simp [hnil] at hk
      · have hstep_eq : runListAux π ϕ (fuel + 1) ψ =
            e :: runListAux π ϕ fuel (ψ.insert e (ϕ e)) := by
          simp [runListAux, hnext, he]
        cases k with
        | zero =>
          have hget : (runListAux π ϕ (fuel + 1) ψ)[0]'hk = e := by simp [hstep_eq]
          have htake : (runListAux π ϕ (fuel + 1) ψ).take 0 = [] := List.take_zero
          simp only [htake, List.toFinset_nil, Finset.union_empty,
            PartialRealization.restrict_dom_eq_self hcons, hget, hnext]
          exact ⟨trivial, he⟩
        | succ k' =>
          have hcons' : (ψ.insert e (ϕ e)).Consistent ϕ :=
            (PartialRealization.consistent_insert_of_notMem_dom he).mpr ⟨hcons, rfl⟩
          have hk' : k' < (runListAux π ϕ fuel (ψ.insert e (ϕ e))).length := by
            rw [hstep_eq, List.length_cons] at hk
            exact Nat.lt_of_succ_lt_succ hk
          have ih := runListAux_step π ϕ fuel (ψ.insert e (ϕ e)) hcons' k' hk'
          have hget : (runListAux π ϕ (fuel + 1) ψ)[k' + 1]'hk =
              (runListAux π ϕ fuel (ψ.insert e (ϕ e)))[k']'hk' := by
            simp [hstep_eq]
          have hset :
              ψ.dom ∪ ((runListAux π ϕ (fuel + 1) ψ).take (k' + 1)).toFinset =
              (ψ.insert e (ϕ e)).dom ∪
                ((runListAux π ϕ fuel (ψ.insert e (ϕ e))).take k').toFinset := by
            rw [hstep_eq, List.take_succ_cons, List.toFinset_cons, PartialRealization.dom_insert]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert]
            tauto
          simpa only [hset, hget] using ih

/-- Auxiliary characterization of the termination state of `runListAux`. -/
theorem runListAux_end (π : Policy E O) (ϕ : E → O) :
    ∀ (fuel : ℕ) (ψ : PartialRealization E O),
      Fintype.card E - ψ.dom.card ≤ fuel →
      ψ.Consistent ϕ →
      let ψend := PartialRealization.restrict ϕ (ψ.dom ∪ (runListAux π ϕ fuel ψ).toFinset)
      match π.next ψend with
      | none => True
      | some e => e ∈ ψend.dom
  | 0, ψ, hfuel, _ => by
    have hcard : ψ.dom.card = Fintype.card E := by
      have hle := Finset.card_le_univ ψ.dom
      omega
    have huniv : ψ.dom = Finset.univ := Finset.eq_univ_of_card ψ.dom hcard
    simp only [runListAux, List.toFinset_nil, Finset.union_empty]
    cases π.next (PartialRealization.restrict ϕ ψ.dom) with
    | none => trivial
    | some e =>
      rw [PartialRealization.dom_restrict, huniv]
      exact Finset.mem_univ e
  | fuel + 1, ψ, hfuel, hcons => by
    cases hnext : π.next ψ with
    | none =>
      have hnil : runListAux π ϕ (fuel + 1) ψ = [] := by simp [runListAux, hnext]
      simp only [hnil, List.toFinset_nil, Finset.union_empty,
        PartialRealization.restrict_dom_eq_self hcons, hnext]
    | some e =>
      by_cases he : e ∈ ψ.dom
      · have hnil : runListAux π ϕ (fuel + 1) ψ = [] := by simp [runListAux, hnext, he]
        simp only [hnil, List.toFinset_nil, Finset.union_empty,
          PartialRealization.restrict_dom_eq_self hcons, hnext, he]
      · have hstep_eq : runListAux π ϕ (fuel + 1) ψ =
            e :: runListAux π ϕ fuel (ψ.insert e (ϕ e)) := by
          simp [runListAux, hnext, he]
        have hfuel' : Fintype.card E - (ψ.insert e (ϕ e)).dom.card ≤ fuel := by
          rw [PartialRealization.dom_insert, Finset.card_insert_of_notMem he]
          omega
        have hcons' : (ψ.insert e (ϕ e)).Consistent ϕ :=
          (PartialRealization.consistent_insert_of_notMem_dom he).mpr ⟨hcons, rfl⟩
        have ih := runListAux_end π ϕ fuel (ψ.insert e (ϕ e)) hfuel' hcons'
        have hset :
            ψ.dom ∪ (runListAux π ϕ (fuel + 1) ψ).toFinset =
            (ψ.insert e (ϕ e)).dom ∪ (runListAux π ϕ fuel (ψ.insert e (ϕ e))).toFinset := by
          rw [hstep_eq, List.toFinset_cons, PartialRealization.dom_insert]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        simpa only [hset] using ih

/-- At step `k < (selectedList π ϕ).length`, `π` selects `(selectedList π ϕ)[k]` given
`prefixPartial π ϕ k`. -/
theorem next_prefixPartial (π : Policy E O) (ϕ : E → O) {k : ℕ}
    (hk : k < (selectedList π ϕ).length) :
    π.next (prefixPartial π ϕ k) = some ((selectedList π ϕ)[k]) := by
  have h := (runListAux_step π ϕ (Fintype.card E) ⊥
    (PartialRealization.consistent_bot ϕ) k hk).1
  have hset : (⊥ : PartialRealization E O).dom ∪ ((selectedList π ϕ).take k).toFinset =
      ((selectedList π ϕ).take k).toFinset := by
    rw [PartialRealization.dom_bot, Finset.empty_union]
  change π.next (PartialRealization.restrict ϕ ((selectedList π ϕ).take k).toFinset) =
    some ((selectedList π ϕ)[k])
  rw [← hset]
  exact h

/-- At termination, `π.next` on the final observed partial realization either returns `none`
or an item already in `selectedSet π ϕ`. -/
theorem next_final_eq_none_or_mem (π : Policy E O) (ϕ : E → O) :
    match π.next (PartialRealization.restrict ϕ (selectedSet π ϕ)) with
    | none => True
    | some e => e ∈ selectedSet π ϕ := by
  have h := runListAux_end π ϕ (Fintype.card E) ⊥ (by simp) (PartialRealization.consistent_bot ϕ)
  simpa only [PartialRealization.dom_bot, Finset.empty_union, selectedList, selectedSet,
    PartialRealization.dom_restrict] using h

/-- If two realizations `ϕ₁` and `ϕ₂` agree on `selectedSet π ϕ₁`, then `π` produces the exact
same execution trace under `ϕ₂`. -/
theorem selectedList_eq_of_agree (π : Policy E O) {ϕ₁ ϕ₂ : E → O}
    (hagree : ∀ e ∈ selectedSet π ϕ₁, ϕ₁ e = ϕ₂ e) :
    selectedList π ϕ₂ = selectedList π ϕ₁ := by
  suffices ∀ (fuel : ℕ) (ψ : PartialRealization E O),
      (∀ e ∈ runListAux π ϕ₁ fuel ψ, ϕ₁ e = ϕ₂ e) →
      runListAux π ϕ₂ fuel ψ = runListAux π ϕ₁ fuel ψ by
    exact this (Fintype.card E) ⊥ fun e he ↦ hagree e (List.mem_toFinset.mpr he)
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro ψ hag
    unfold runListAux
    cases hnext : π.next ψ with
    | none => rfl
    | some e =>
      dsimp only
      split_ifs with he
      · rfl
      · have he_eq : ϕ₁ e = ϕ₂ e := by
          apply hag
          simp [runListAux, hnext, he]
        rw [← he_eq]
        congr 1
        refine ih (ψ.insert e (ϕ₁ e)) fun x hx ↦ hag x ?_
        simp [runListAux, hnext, he, hx]

/-- If `ϕ₁` and `ϕ₂` agree on `selectedSet π ϕ₁`, then `selectedSet π ϕ₂ = selectedSet π ϕ₁`. -/
theorem selectedSet_eq_of_agree (π : Policy E O) {ϕ₁ ϕ₂ : E → O}
    (hagree : ∀ e ∈ selectedSet π ϕ₁, ϕ₁ e = ϕ₂ e) :
    selectedSet π ϕ₂ = selectedSet π ϕ₁ := by
  unfold selectedSet
  rw [selectedList_eq_of_agree π hagree]

/-- Execution of `Policy.empty` selects nothing. -/
@[simp]
theorem selectedList_empty (ϕ : E → O) : selectedList (empty : Policy E O) ϕ = [] := by
  cases h : Fintype.card E with
  | zero => simp [selectedList, h]
  | succ n => simp [selectedList, h, runListAux, empty]

@[simp]
theorem selectedSet_empty (ϕ : E → O) : selectedSet (empty : Policy E O) ϕ = ∅ := by
  simp only [selectedSet, selectedList_empty, List.toFinset_nil]

/-- Execution of `Policy.singleton e` selects `[e]`. -/
@[simp]
theorem selectedList_singleton (e : E) (ϕ : E → O) :
    selectedList (singleton e) ϕ = [e] := by
  have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold selectedList
  rw [hm]
  unfold runListAux
  have hbot_not : ¬ (⊥ : PartialRealization E O).dom.Nonempty := by
    rw [PartialRealization.dom_bot]
    exact Finset.not_nonempty_empty
  have hnext0 : (singleton e : Policy E O).next ⊥ = some e := by
    simp only [singleton, hbot_not, ↓reduceIte]
  rw [hnext0]
  simp only [PartialRealization.dom_bot, Finset.notMem_empty, ↓reduceIte]
  cases m with
  | zero => rfl
  | succ m' =>
    unfold runListAux
    have hne : ((⊥ : PartialRealization E O).insert e (ϕ e)).dom.Nonempty := by
      rw [PartialRealization.dom_insert, PartialRealization.dom_bot]
      exact ⟨e, Finset.mem_insert_self e ∅⟩
    have hnext1 : (singleton e : Policy E O).next ((⊥ : PartialRealization E O).insert e (ϕ e)) =
        none := by
      simp only [singleton, hne, ↓reduceIte]
    rw [hnext1]

@[simp]
theorem selectedSet_singleton (e : E) (ϕ : E → O) :
    selectedSet (singleton e) ϕ = {e} := by
  simp only [selectedSet, selectedList_singleton, List.toFinset_cons, List.toFinset_nil]
  rfl

/-- `Policy.full` returns an unobserved item whenever one exists. -/
theorem full_next_of_nonempty {ψ : PartialRealization E O}
    (h : (Finset.univ \ ψ.dom).Nonempty) :
    (full : Policy E O).next ψ = some h.choose := by
  unfold full
  simp only [h, ↓reduceDIte]

/-- `Policy.full` selects all items in `E`. -/
theorem selectedSet_full (ϕ : E → O) : selectedSet (full : Policy E O) ϕ = Finset.univ := by
  by_contra hne
  have hdiff : (Finset.univ \ selectedSet (full : Policy E O) ϕ).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ hne (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
  have hend := next_final_eq_none_or_mem (full : Policy E O) ϕ
  have hdiff' : (Finset.univ \
      (PartialRealization.restrict ϕ (selectedSet (full : Policy E O) ϕ)).dom).Nonempty := by
    rwa [PartialRealization.dom_restrict]
  have hnext := full_next_of_nonempty (O := O) hdiff'
  rw [hnext] at hend
  have hmem : ∀ x : E, x ∈ selectedSet (full : Policy E O) ϕ →
      x ∈ (PartialRealization.restrict ϕ (selectedSet (full : Policy E O) ϕ)).dom := by
    intro x hx
    rwa [PartialRealization.dom_restrict]
  exact (Finset.mem_sdiff.mp hdiff'.choose_spec).2 (hmem _ hend)

/-- Cumulative cost `c(dom(ψ_k))` of the first `k` items selected by `π` under `ϕ`. -/
def prefixCost (c : E → ℕ) (π : Policy E O) (ϕ : E → O) (k : ℕ) : ℕ :=
  (((selectedList π ϕ).take k).map c).sum

@[simp]
theorem prefixCost_zero (c : E → ℕ) (π : Policy E O) (ϕ : E → O) :
    prefixCost c π ϕ 0 = 0 := by
  simp only [prefixCost, List.take_zero, List.map_nil, List.sum_nil]

/-- Step recursion for `prefixCost`. -/
theorem prefixCost_succ (c : E → ℕ) (π : Policy E O) (ϕ : E → O) {k : ℕ}
    (hk : k < (selectedList π ϕ).length) :
    prefixCost c π ϕ (k + 1) = prefixCost c π ϕ k + c ((selectedList π ϕ)[k]) := by
  simp only [prefixCost, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- `prefixCost` equals the sum of item costs over the prefix domain. -/
theorem prefixCost_eq_sum_dom (c : E → ℕ) (π : Policy E O) (ϕ : E → O) (k : ℕ) :
    prefixCost c π ϕ k = ∑ e ∈ (prefixPartial π ϕ k).dom, c e := by
  rw [prefixCost, dom_prefixPartial]
  have hnodup : ((selectedList π ϕ).take k).Nodup :=
    (selectedList_nodup π ϕ).take
  rw [List.sum_toFinset _ hnodup]

/-- At full execution length, `prefixCost` equals the total cost of `selectedSet π ϕ`. -/
theorem prefixCost_length (c : E → ℕ) (π : Policy E O) (ϕ : E → O) :
    prefixCost c π ϕ (selectedList π ϕ).length = ∑ e ∈ selectedSet π ϕ, c e := by
  rw [prefixCost_eq_sum_dom, prefixPartial_length, PartialRealization.dom_restrict]

/-- Under positive item costs, `prefixCost` is strictly increasing along an execution trace. -/
theorem prefixCost_strictMono {c : E → ℕ} (hc : ∀ e, 0 < c e) (π : Policy E O) (ϕ : E → O)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hk₂ : k₂ ≤ (selectedList π ϕ).length) :
    prefixCost c π ϕ k₁ < prefixCost c π ϕ k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    have hm : m < (selectedList π ϕ).length := by omega
    rw [prefixCost_succ c π ϕ hm]
    have hpos : 0 < c ((selectedList π ϕ)[m]) := hc _
    by_cases hEq : k₁ = m
    · subst hEq
      omega
    · have hlt := ih (by omega) (by omega)
      omega

/-- Sum of item costs indexed over `Fin (selectedList π ϕ).length` equals the total set cost. -/
theorem sum_cost_selectedList (c : E → ℕ) (π : Policy E O) (ϕ : E → O) :
    ∑ i : Fin (selectedList π ϕ).length, c ((selectedList π ϕ)[i.1]'i.2) =
      ∑ e ∈ selectedSet π ϕ, c e := by
  rw [← prefixCost_length]
  unfold prefixCost
  rw [List.take_length]
  suffices ∀ L : List E, ∑ i : Fin L.length, c (L[i.1]'i.2) = (L.map c).sum from this _
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), c ((a :: t)[i.1]'i.2)) = (List.map c (a :: t)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simpa only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ] using
      congrArg (c a + ·) ih

/-- `prefixCost` is monotone in step index `k`. -/
theorem prefixCost_mono (c : E → ℕ) (π : Policy E O) (ϕ : E → O) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixCost c π ϕ k₁ ≤ prefixCost c π ϕ k₂ := by
  rw [prefixCost_eq_sum_dom, prefixCost_eq_sum_dom]
  refine Finset.sum_le_sum_of_subset ?_
  exact PartialRealization.dom_mono (prefixPartial_mono π ϕ hk)

end Execution

end Policy

/-! ## Worst-Case Utility, Worst-Case Cost, and Optimal Values -/

section Objectives

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- The worst-case utility `f_{wc}(π) = min_{ϕ ∈ U⁺} f(E(π, ϕ), ϕ)` (`main.tex:153`). -/
noncomputable def worstCaseUtility (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (π : Policy E O) : ℝ := by
  classical
  exact ((positiveRealizations p).image fun ϕ ↦ f (π.selectedSet ϕ) ϕ).min'
    ((positiveRealizations_nonempty p).image _)

/-- The worst-case utility bounds the realized utility on every `ϕ ∈ U⁺`. -/
theorem worstCaseUtility_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {π : Policy E O} {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    worstCaseUtility p f π ≤ f (π.selectedSet ϕ) ϕ := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_positiveRealizations_iff.mpr hϕ))

/-- There exists a positive-probability realization attaining `worstCaseUtility p f π`. -/
theorem exists_worstCaseRealization (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (π : Policy E O) :
    ∃ ϕ ∈ p.support, worstCaseUtility p f π = f (π.selectedSet ϕ) ϕ := by
  classical
  have hmem := Finset.min'_mem
    ((positiveRealizations p).image fun ϕ ↦ f (π.selectedSet ϕ) ϕ)
    ((positiveRealizations_nonempty p).image _)
  obtain ⟨ϕ, hϕ, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨ϕ, mem_positiveRealizations_iff.mp hϕ, hEq.symm⟩

/-- Lower-bound characterization of `worstCaseUtility`. -/
theorem le_worstCaseUtility_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {π : Policy E O} {x : ℝ} :
    x ≤ worstCaseUtility p f π ↔ ∀ ϕ ∈ p.support, x ≤ f (π.selectedSet ϕ) ϕ := by
  constructor
  · intro hx ϕ hϕ
    exact hx.trans (worstCaseUtility_le hϕ)
  · intro hall
    obtain ⟨ϕ, hϕ, hEq⟩ := exists_worstCaseRealization p f π
    rw [hEq]
    exact hall ϕ hϕ

/-- Nonnegativity of `worstCaseUtility` for nonnegative utility functions. -/
theorem worstCaseUtility_nonneg {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hf : ∀ S, ∀ ϕ ∈ p.support, 0 ≤ f S ϕ) (π : Policy E O) :
    0 ≤ worstCaseUtility p f π :=
  le_worstCaseUtility_iff.mpr fun ϕ hϕ ↦ hf _ ϕ hϕ

/-- The worst-case cost `c_{wc}(π) = max_{ϕ ∈ U⁺} c(E(π, ϕ))` (`main.tex:182`). -/
noncomputable def worstCaseCost (p : PMF (E → O)) (c : E → ℕ) (π : Policy E O) : ℕ :=
  ((positiveRealizations p).image fun ϕ ↦ ∑ e ∈ π.selectedSet ϕ, c e).max'
    ((positiveRealizations_nonempty p).image _)

/-- The realized cost on every `ϕ ∈ U⁺` is at most `worstCaseCost p c π`. -/
theorem sum_cost_le_worstCaseCost {p : PMF (E → O)} {c : E → ℕ} {π : Policy E O}
    {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    ∑ e ∈ π.selectedSet ϕ, c e ≤ worstCaseCost p c π :=
  Finset.le_max' ((positiveRealizations p).image fun ϕ' ↦ ∑ e ∈ π.selectedSet ϕ', c e)
    (∑ e ∈ π.selectedSet ϕ, c e)
    (Finset.mem_image_of_mem _ (mem_positiveRealizations_iff.mpr hϕ))

/-- There exists a positive-probability realization attaining `worstCaseCost p c π`. -/
theorem exists_worstCaseCost_realization (p : PMF (E → O)) (c : E → ℕ) (π : Policy E O) :
    ∃ ϕ ∈ p.support, worstCaseCost p c π = ∑ e ∈ π.selectedSet ϕ, c e := by
  have hmem := Finset.max'_mem
    ((positiveRealizations p).image fun ϕ ↦ ∑ e ∈ π.selectedSet ϕ, c e)
    ((positiveRealizations_nonempty p).image _)
  obtain ⟨ϕ, hϕ, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨ϕ, mem_positiveRealizations_iff.mp hϕ, hEq.symm⟩

/-- Upper-bound characterization of `worstCaseCost`. -/
theorem worstCaseCost_le_iff {p : PMF (E → O)} {c : E → ℕ} {π : Policy E O} {B : ℕ} :
    worstCaseCost p c π ≤ B ↔ ∀ ϕ ∈ p.support, ∑ e ∈ π.selectedSet ϕ, c e ≤ B := by
  constructor
  · intro hB ϕ hϕ
    exact (sum_cost_le_worstCaseCost hϕ).trans hB
  · intro hall
    obtain ⟨ϕ, hϕ, hEq⟩ := exists_worstCaseCost_realization p c π
    rw [hEq]
    exact hall ϕ hϕ

@[simp]
theorem worstCaseCost_empty (p : PMF (E → O)) (c : E → ℕ) :
    worstCaseCost p c Policy.empty = 0 := by
  apply Nat.le_zero.mp
  rw [worstCaseCost_le_iff]
  intro ϕ _
  simp only [Policy.selectedSet_empty, Finset.sum_empty, le_refl]

@[simp]
theorem worstCaseCost_singleton (p : PMF (E → O)) (c : E → ℕ) (e : E) :
    worstCaseCost p c (Policy.singleton e) = c e := by
  obtain ⟨ϕ, _, hEq⟩ := exists_worstCaseCost_realization p c (Policy.singleton e)
  rw [hEq, Policy.selectedSet_singleton, Finset.sum_singleton]

/-- Under minimal dependency, the worst-case utility of selecting a single item `e` equals
`f(∅) + Δ_{wc}(e | ∅)`. -/
theorem worstCaseUtility_singleton_eq {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmd : MinimalDependent p f) (e : E) :
    worstCaseUtility p f (Policy.singleton e) =
      condExpectedUtility p f ⊥ + worstCaseMarginal p f e ⊥ := by
  have hbot : Realizable p (⊥ : PartialRealization E O) := realizable_bot p
  apply le_antisymm
  · obtain ⟨o, ho, hmarg⟩ := exists_eq_worstCaseMarginal (f := f) (e := e) hbot
    obtain ⟨ϕ, hsupp, _, hϕe⟩ := mem_possibleStates_iff.mp ho
    rw [hmarg, add_sub_cancel]
    have hins : (⊥ : PartialRealization E O).insert e o = PartialRealization.restrict ϕ {e} := by
      apply PartialRealization.ext
      funext x
      by_cases hx : x = e
      · subst hx
        simp only [PartialRealization.insert_toFun_self, PartialRealization.restrict_toFun,
          Finset.mem_singleton, ↓reduceIte, hϕe]
      · simp only [PartialRealization.insert_toFun_ne _ hx, PartialRealization.bot_toFun,
          PartialRealization.restrict_toFun, Finset.mem_singleton, hx, ↓reduceIte]
    have hreal : Realizable p (PartialRealization.restrict ϕ {e}) := realizable_restrict hsupp {e}
    rw [hins, hmd.apply hreal hsupp (PartialRealization.consistent_restrict ϕ {e}),
      PartialRealization.dom_restrict]
    simpa only [Policy.selectedSet_singleton] using worstCaseUtility_le (f := f)
      (π := Policy.singleton e) hsupp
  · rw [le_worstCaseUtility_iff]
    intro ϕ hsupp
    rw [Policy.selectedSet_singleton]
    have ho : ϕ e ∈ possibleStates p e ⊥ :=
      mem_possibleStates_iff.mpr ⟨ϕ, hsupp, PartialRealization.consistent_bot ϕ, rfl⟩
    have hle := worstCaseMarginal_le (f := f) ho
    have hins : (⊥ : PartialRealization E O).insert e (ϕ e) =
        PartialRealization.restrict ϕ {e} := by
      apply PartialRealization.ext
      funext x
      by_cases hx : x = e
      · subst hx
        simp only [PartialRealization.insert_toFun_self, PartialRealization.restrict_toFun,
          Finset.mem_singleton, ↓reduceIte]
      · simp only [PartialRealization.insert_toFun_ne _ hx, PartialRealization.bot_toFun,
          PartialRealization.restrict_toFun, Finset.mem_singleton, hx, ↓reduceIte]
    have hreal : Realizable p (PartialRealization.restrict ϕ {e}) := realizable_restrict hsupp {e}
    rw [hins, hmd.apply hreal hsupp (PartialRealization.consistent_restrict ϕ {e}),
      PartialRealization.dom_restrict] at hle
    linarith

/-- Optimal worst-case cover cost `c* = min_{π : f_{wc}(π) ≥ Q} c_{wc}(π)` (`main.tex:183`).
Defined via `Nat.find` whenever a valid covering policy exists (e.g. `Policy.full` when
`∀ ϕ ∈ U⁺, f(E, ϕ) = Q`), and `0` otherwise. -/
noncomputable def optimalCoverCost (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (Q : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ π : Policy E O, Q ≤ worstCaseUtility p f π ∧ worstCaseCost p c π = k
  then Nat.find h
  else 0

/-- Whenever `f(E, ϕ) ≥ Q` for all `ϕ ∈ U⁺`, an optimal covering policy achieving
`optimalCoverCost` exists. -/
theorem exists_optimalCoverPolicy {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} (hgoal : ∀ ϕ ∈ p.support, Q ≤ f Finset.univ ϕ) :
    ∃ π : Policy E O, Q ≤ worstCaseUtility p f π ∧
      worstCaseCost p c π = optimalCoverCost p f c Q := by
  classical
  have hex : ∃ k : ℕ, ∃ π : Policy E O, Q ≤ worstCaseUtility p f π ∧ worstCaseCost p c π = k := by
    refine ⟨worstCaseCost p c Policy.full, Policy.full, ?_, rfl⟩
    rw [le_worstCaseUtility_iff]
    intro ϕ hϕ
    rw [Policy.selectedSet_full]
    exact hgoal ϕ hϕ
  simp only [optimalCoverCost, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- `optimalCoverCost` lower-bounds the worst-case cost of every valid covering policy. -/
theorem optimalCoverCost_le {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {Q : ℝ} {π : Policy E O} (hfeas : Q ≤ worstCaseUtility p f π) :
    optimalCoverCost p f c Q ≤ worstCaseCost p c π := by
  classical
  have hex : ∃ k : ℕ, ∃ π' : Policy E O,
      Q ≤ worstCaseUtility p f π' ∧ worstCaseCost p c π' = k :=
    ⟨worstCaseCost p c π, π, hfeas, rfl⟩
  simp only [optimalCoverCost, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨π, hfeas, rfl⟩

/-- The finite nonempty set of attainable worst-case utilities of budget-feasible policies. -/
noncomputable def attainableBudgetUtilities (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) : Finset ℝ := by
  classical
  let allVals : Finset ℝ :=
    (Finset.univ : Finset (Finset E × (E → O))).image fun pair ↦ f pair.1 pair.2
  exact allVals.filter fun v ↦
    ∃ π : Policy E O, worstCaseCost p c π ≤ B ∧ worstCaseUtility p f π = v

/-- Membership characterization of `attainableBudgetUtilities`. -/
theorem mem_attainableBudgetUtilities_iff {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {v : ℝ} :
    v ∈ attainableBudgetUtilities p f c B ↔
      ∃ π : Policy E O, worstCaseCost p c π ≤ B ∧ worstCaseUtility p f π = v := by
  classical
  simp only [attainableBudgetUtilities, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  rintro ⟨π, _, rfl⟩
  obtain ⟨ϕ, _, hEq⟩ := exists_worstCaseRealization p f π
  exact ⟨(π.selectedSet ϕ, ϕ), hEq.symm⟩

/-- `attainableBudgetUtilities` is always nonempty (witnessed by `Policy.empty`). -/
theorem attainableBudgetUtilities_nonempty (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) : (attainableBudgetUtilities p f c B).Nonempty := by
  refine ⟨worstCaseUtility p f Policy.empty, mem_attainableBudgetUtilities_iff.mpr ?_⟩
  exact ⟨Policy.empty, by simp, rfl⟩

/-- Optimal worst-case utility `max_{π : c_{wc}(π) ≤ B} f_{wc}(π)` under budget `B`
(`main.tex:403`). -/
noncomputable def optimalBudgetUtility (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) : ℝ :=
  (attainableBudgetUtilities p f c B).max' (attainableBudgetUtilities_nonempty p f c B)

/-- There exists a budget-feasible policy attaining `optimalBudgetUtility`. -/
theorem exists_optimalBudgetPolicy (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (B : ℕ) :
    ∃ π : Policy E O, worstCaseCost p c π ≤ B ∧
      worstCaseUtility p f π = optimalBudgetUtility p f c B := by
  have hmem := Finset.max'_mem (attainableBudgetUtilities p f c B)
    (attainableBudgetUtilities_nonempty p f c B)
  exact mem_attainableBudgetUtilities_iff.mp hmem

/-- `optimalBudgetUtility` upper-bounds the worst-case utility of every budget-feasible policy. -/
theorem le_optimalBudgetUtility {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} {B : ℕ} {π : Policy E O} (hfeas : worstCaseCost p c π ≤ B) :
    worstCaseUtility p f π ≤ optimalBudgetUtility p f c B :=
  Finset.le_max' _ _ (mem_attainableBudgetUtilities_iff.mpr ⟨π, hfeas, rfl⟩)

end Objectives

end Papers.arxiv_2210_13694
