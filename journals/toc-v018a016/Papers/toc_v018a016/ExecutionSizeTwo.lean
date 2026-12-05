module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.ExecutionCore

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option

/-!
# Size-2 Minimum-Cost Executions (Lemma 4.1 / Lemma A.2)

This module proves Lemma 4.1 / Lemma A.2 of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Looplessness preservation** (`HyperTensorNetwork.IsLoopless.contract`).
* **Loopless size-2 minimum-cost execution** (`exists_execution_card_eq_two_le_of_loopless`,
  `exists_minCost_execution_card_eq_two_of_loopless`).
* **General size-`≤ 2` minimum-cost execution** (`exists_minCost_execution_card_le_two`), together
  with singleton loop-contraction cost bounds (`exists_execution_contract_singleton_le`).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped HyperTensorNetwork SocketedMap

private theorem none_ne_some_opt {α : Type u} {a : α} : (none : Option α) ≠ some a :=
  fun h => nomatch h

private theorem some_ne_none_opt {α : Type u} {a : α} : (some a : Option α) ≠ none :=
  fun h => nomatch h

/-- Contracting any nonempty subset `W` in a loopless network produces a loopless network. -/
theorem HyperTensorNetwork.IsLoopless.contract {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless) (W : Finset D.V) (hW : W.Nonempty) :
    (D.contract W hW).IsLoopless := by
  intro e ⟨hnb, hcard1⟩
  have hnbD : ¬ D.boundary e.1 := hnb
  have hex : ∃ v : D.V, v ∉ W ∧ D.inc v e.1 := by
    rcases e.2 with hb | h
    · exact False.elim (hnbD hb)
    · exact h
  rcases hex with ⟨v, hv, hvinc⟩
  by_cases hincW : ∃ u ∈ W, D.inc u e.1
  · let a : (D.contract W hW).V := none
    let b : (D.contract W hW).V := some ⟨v, hv⟩
    have hle : ({a, b} : Finset (D.contract W hW).V).card ≤ 1 := by
      rw [← hcard1]
      refine Finset.card_le_card fun y hy => ?_
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hincW
      · rcases Finset.mem_singleton.mp hy' with rfl
        exact hvinc
    have hab : a ≠ b :=
      fun h => none_ne_some_opt (show (none : Option _) = some _ from h)
    rw [Finset.card_pair hab] at hle
    omega
  · have hcard_eq : (Finset.univ.filter fun x : D.V => D.inc x e.1).card = 1 := by
      rw [← hcard1]
      refine Finset.card_bij (fun x hx =>
        some ⟨x, fun hxW => hincW ⟨x, hxW, (Finset.mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro _ _ _ _ h
        exact congrArg Subtype.val (Option.some.inj h)
      · intro y hy
        cases y with
        | none => exact False.elim (hincW (Finset.mem_filter.mp hy).2)
        | some u =>
          exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
    exact hloop e.1 ⟨hnbD, hcard_eq⟩

/-- Splitting a contraction of `W = W' ∪ {w}` into contracting `W'` then `{none, some w}` yields a
network with the exact same topology as `D / W`. -/
private def contractSplitTopology {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) {W W' : Finset D.V} {w : D.V}
    (hw : w ∈ W) (hW' : W' = W.erase w) (hW'_ne : W'.Nonempty) (hW_ne : W.Nonempty) :
    SameTopology
      ((D.contract W' hW'_ne).contract
        {none, some ⟨w, by rw [hW']; exact Finset.notMem_erase w W⟩}
        (Finset.insert_nonempty _ _))
      (D.contract W hW_ne) := by
  let w' : {v : D.V // v ∉ W'} := ⟨w, by rw [hW']; exact Finset.notMem_erase w W⟩
  let pair : Finset (D.contract W' hW'_ne).V := {none, some w'}
  have hnone_mem : (none : (D.contract W' hW'_ne).V) ∈ pair := Finset.mem_insert_self _ _
  have hsome_mem : (some w' : (D.contract W' hW'_ne).V) ∈ pair :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpair_cases : ∀ x : (D.contract W' hW'_ne).V, x ∈ pair → x = none ∨ x = some w' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.mp h)
  have hmem_W_iff : ∀ v : D.V, v ∈ W ↔ v ∈ W' ∨ v = w := by
    intro v; rw [hW', Finset.mem_erase]; by_cases hvw : v = w <;> simp [hvw, hw]
  refine
    { eV := Equiv.optionCongr
        { toFun := fun v =>
            match v with
            | ⟨none, hp⟩ => False.elim (hp hnone_mem)
            | ⟨some u, hp⟩ => ⟨u.1, fun huW => by
                rcases (hmem_W_iff u.1).mp huW with huW' | rfl
                · exact u.2 huW'
                · exact hp hsome_mem⟩
          invFun := fun u =>
            ⟨some ⟨u.1, fun huW' => u.2 ((hmem_W_iff u.1).mpr (Or.inl huW'))⟩,
              fun hp => by
                rcases hpair_cases _ hp with h | h
                · exact some_ne_none_opt (show (some _ : Option _) = none from h)
                · have heq : u.1 = w := congrArg Subtype.val (Option.some.inj h)
                  exact u.2 (heq ▸ hw)⟩
          left_inv := fun v => by
            rcases v with ⟨_ | u, hp⟩
            · exact False.elim (hp hnone_mem)
            · rfl
          right_inv := fun u => rfl }
      eE :=
        { toFun := fun e => ⟨e.1.1, by
            rcases e.2 with hb | ⟨v, hv, hinc⟩
            · exact Or.inl hb
            · cases v with
              | none => exact False.elim (hv hnone_mem)
              | some u =>
                refine Or.inr ⟨u.1, fun huW => ?_, hinc⟩
                rcases (hmem_W_iff u.1).mp huW with huW' | rfl
                · exact u.2 huW'
                · exact hv hsome_mem⟩
          invFun := fun e =>
            have h1 : D.boundary e.1 ∨ ∃ v : D.V, v ∉ W' ∧ D.inc v e.1 :=
              e.2.imp id fun ⟨v, hv, hi⟩ =>
                ⟨v, fun hv' => hv ((hmem_W_iff v).mpr (Or.inl hv')), hi⟩
            ⟨⟨e.1, h1⟩, e.2.imp id fun ⟨v, hv, hi⟩ =>
              ⟨some ⟨v, fun hv' => hv ((hmem_W_iff v).mpr (Or.inl hv'))⟩,
                fun hp => by
                  rcases hpair_cases _ hp with h | h
                  · exact some_ne_none_opt (show (some _ : Option _) = none from h)
                  · have heq : v = w := congrArg Subtype.val (Option.some.inj h)
                    exact hv (heq ▸ hw),
                hi⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      eIdx _ := Equiv.refl _
      inc_iff := fun v e => by
        cases v with
        | none =>
          change (∃ u ∈ W, D.inc u e.1.1) ↔
            ∃ x ∈ pair, (D.contract W' hW'_ne).inc x e.1
          constructor
          · rintro ⟨u, hu, hinc⟩
            rcases (hmem_W_iff u).mp hu with hu' | rfl
            · exact ⟨none, hnone_mem, u, hu', hinc⟩
            · exact ⟨some w', hsome_mem, hinc⟩
          · rintro ⟨x, hx, hinc⟩
            rcases hpair_cases x hx with rfl | rfl
            · rcases hinc with ⟨u, hu', hi⟩
              exact ⟨u, (hmem_W_iff u).mpr (Or.inl hu'), hi⟩
            · exact ⟨w, hw, hinc⟩
        | some v =>
          rcases v with ⟨_ | u, hp⟩
          · exact False.elim (hp hnone_mem)
          · exact Iff.rfl
      boundary_iff := fun _ => Iff.rfl }

/-- Helper for Lemma A.2: replacing a single contraction of size `≥ 2` in a loopless network by a
sequence of size-2 contractions without increasing cost. -/
private theorem exists_sizeTwo_prefix_of_loopless {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) (_hloop : D.IsLoopless)
    (W : Finset D.V) (hW : W.Nonempty) (hW2 : 2 ≤ W.card)
    (rest : HyperTensorNetwork.Execution (D.contract W hW)) (hrest : rest.AllCardEqTwo) :
    ∃ E : HyperTensorNetwork.Execution D,
      E.AllCardEqTwo ∧ E.cost ≤ max (D.contractCost W) rest.cost := by
  classical
  suffices h : ∀ k (W : Finset D.V) (hW : W.Nonempty), W.card = k + 2 →
      ∀ (rest : HyperTensorNetwork.Execution (D.contract W hW)), rest.AllCardEqTwo →
      ∃ E : HyperTensorNetwork.Execution D,
        E.AllCardEqTwo ∧ E.cost ≤ max (D.contractCost W) rest.cost from
    h (W.card - 2) W hW (by omega) rest hrest
  intro k
  induction k with
  | zero =>
    intro W hW hcard rest hrest
    have hvalid : D.ValidStep W := Or.inl (by omega)
    refine ⟨.step W hW hvalid rest, ?_, ?_⟩
    · exact ⟨hcard, hrest⟩
    · rw [HyperTensorNetwork.Execution.cost_step]
  | succ k ih =>
    intro W hW hcard rest hrest
    have ⟨w, hw⟩ := hW
    let W' := W.erase w
    have hW'_card : W'.card = k + 2 := by rw [Finset.card_erase_of_mem hw]; omega
    have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by omega)
    let w' : {v : D.V // v ∉ W'} := ⟨w, Finset.notMem_erase w W⟩
    let pair : Finset (D.contract W' hW'_ne).V := {none, some w'}
    have hpair_ne : pair.Nonempty := Finset.insert_nonempty _ _
    have hpair_card : pair.card = 2 :=
      Finset.card_pair (fun h => none_ne_some_opt (show (none : Option _) = some _ from h))
    let φ := contractSplitTopology D hw rfl hW'_ne hW
    let rest' := φ.symm.mapExecution rest
    have hrest'_eq2 : rest'.AllCardEqTwo := φ.symm.mapExecution_allCardEqTwo hrest
    have hrest'_cost : rest'.cost = rest.cost := φ.symm.mapExecution_cost rest
    have hpair_valid : (D.contract W' hW'_ne).ValidStep pair := Or.inl (by omega)
    let E₁ : HyperTensorNetwork.Execution (D.contract W' hW'_ne) :=
      .step pair hpair_ne hpair_valid rest'
    have hE₁_eq2 : E₁.AllCardEqTwo := ⟨hpair_card, hrest'_eq2⟩
    have hcost_pair : (D.contract W' hW'_ne).contractCost pair ≤ D.contractCost W := by
      rw [HyperTensorNetwork.contractCost_eq_prod, HyperTensorNetwork.contractCost_eq_prod]
      let emb : (D.contract W' hW'_ne).E ↪ D.E := ⟨Subtype.val, Subtype.val_injective⟩
      have hpair_cases : ∀ x : (D.contract W' hW'_ne).V, x ∈ pair → x = none ∨ x = some w' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_singleton.mp h)
      have hsub : ((D.contract W' hW'_ne).incidentModes pair).map emb ⊆ D.incidentModes W := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
        rw [HyperTensorNetwork.mem_incidentModes_iff] at he' ⊢
        rcases he' with ⟨x, hx, hinc⟩
        rcases hpair_cases x hx with rfl | rfl
        · rcases hinc with ⟨u, hu', hi⟩
          exact ⟨u, Finset.mem_of_mem_erase hu', hi⟩
        · exact ⟨w, hw, hinc⟩
      calc ∏ e ∈ (D.contract W' hW'_ne).incidentModes pair, Fintype.card (D.idx e.1)
          = ∏ e ∈ ((D.contract W' hW'_ne).incidentModes pair).map emb,
              Fintype.card (D.idx e) := by
              rw [Finset.prod_map]; rfl
        _ ≤ ∏ e ∈ D.incidentModes W, Fintype.card (D.idx e) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
              Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
    have hcost_W' : D.contractCost W' ≤ D.contractCost W :=
      D.contractCost_mono (Finset.erase_subset w W)
    obtain ⟨E, hE2, hEcost⟩ := ih W' hW'_ne hW'_card E₁ hE₁_eq2
    refine ⟨E, hE2, hEcost.trans ?_⟩
    dsimp only [E₁]
    rw [HyperTensorNetwork.Execution.cost_step, hrest'_cost]
    exact max_le (hcost_W'.trans (le_max_left _ _))
      (max_le (hcost_pair.trans (le_max_left _ _)) (le_max_right _ _))

/-- For any loopless network `D` and execution `E`, there is a size-2 execution with cost
`≤ E.cost`. -/
theorem exists_execution_card_eq_two_le_of_loopless {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless)
    (E : HyperTensorNetwork.Execution D) :
    ∃ E' : HyperTensorNetwork.Execution D, E'.AllCardEqTwo ∧ E'.cost ≤ E.cost := by
  induction E with
  | done hcard hl => exact ⟨.done hcard hl, trivial, le_rfl⟩
  | @step D₀ W hW hvalid rest ih =>
    have hW2 : 2 ≤ W.card := by
      rcases hvalid with h2 | ⟨_, e, he, _⟩
      · exact h2
      · exact False.elim (hloop e he)
    obtain ⟨rest', hrest'2, hrest'_cost⟩ := ih (hloop.contract W hW)
    obtain ⟨E', hE'2, hE'_cost⟩ :=
      exists_sizeTwo_prefix_of_loopless D₀ hloop W hW hW2 rest' hrest'2
    refine ⟨E', hE'2, hE'_cost.trans ?_⟩
    rw [HyperTensorNetwork.Execution.cost_step]
    exact max_le_max_left _ hrest'_cost

/-- **Lemma 4.1 / Lemma A.2 (loopless part)**: Every loopless tensor network admits a minimum-cost
execution whose contracted sets all have size exactly `2`. -/
theorem exists_minCost_execution_card_eq_two_of_loopless {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) [Nonempty D.V] (hloop : D.IsLoopless) :
    ∃ E : HyperTensorNetwork.Execution D, E.cost = D.netCost ∧ E.AllCardEqTwo := by
  obtain ⟨E₀, hE₀⟩ := D.exists_minCost_execution
  obtain ⟨E', hE'2, hle⟩ := exists_execution_card_eq_two_le_of_loopless hloop E₀
  exact ⟨E', le_antisymm (hle.trans_eq hE₀) (D.netCost_le_of_execution E'), hE'2⟩

/-- Any execution of a network `D` containing a loop at vertex `v` has cost at least
`D.contractCost {v}`. -/
private theorem contractCost_singleton_le_of_loop {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} {v : D.V} {e : D.E}
    (he : D.IsLoop e) (hv : D.inc v e) (E : HyperTensorNetwork.Execution D) :
    D.contractCost {v} ≤ E.cost := by
  induction E with
  | done _ hl => exact False.elim (hl e he)
  | @step D₀ W hW hvalid rest ih =>
    by_cases hvW : v ∈ W
    · rw [HyperTensorNetwork.Execution.cost_step]
      exact (D₀.contractCost_mono (Finset.singleton_subset_iff.mpr hvW)).trans (le_max_left _ _)
    · let v' : (D₀.contract W hW).V := some ⟨v, hvW⟩
      let e' : (D₀.contract W hW).E := ⟨e, Or.inr ⟨v, hvW, hv⟩⟩
      have huniq : ∀ u : D₀.V, D₀.inc u e → u = v := by
        intro u hu
        have hsub : ({u, v} : Finset D₀.V) ⊆ Finset.univ.filter fun x => D₀.inc x e :=
          Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
        by_contra huv
        have h2 : 2 ≤ (Finset.univ.filter fun x : D₀.V => D₀.inc x e).card :=
          (Finset.card_pair huv).symm.le.trans (Finset.card_le_card hsub)
        have := he.2
        omega
      have he'_loop : (D₀.contract W hW).IsLoop e' := by
        refine ⟨he.1, ?_⟩
        have hEq : (Finset.univ.filter fun x : (D₀.contract W hW).V =>
            (D₀.contract W hW).inc x e') = {v'} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases x with
          | none =>
            refine iff_of_false ?_ (fun h =>
              none_ne_some_opt (show (none : Option _) = some _ from h))
            rintro ⟨u, huW, hue⟩
            exact hvW (huniq u hue ▸ huW)
          | some u =>
            exact ⟨fun hue => congrArg some (Subtype.ext (huniq u.1 hue)),
              fun h => by
                have heq : u.1 = v := congrArg Subtype.val (Option.some.inj h)
                change D₀.inc u.1 e
                exact heq ▸ hv⟩
        rw [hEq, Finset.card_singleton]
      have hcost_eq : (D₀.contract W hW).contractCost {v'} = D₀.contractCost {v} := by
        rw [HyperTensorNetwork.contractCost_eq_prod, HyperTensorNetwork.contractCost_eq_prod]
        refine Finset.prod_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x hx
          rw [HyperTensorNetwork.mem_incidentModes_iff] at hx ⊢
          rcases hx with ⟨y, hy, hinc⟩
          rw [Finset.mem_singleton] at hy
          rw [hy] at hinc
          exact ⟨v, Finset.mem_singleton_self v, hinc⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro x hx
          rw [HyperTensorNetwork.mem_incidentModes_iff] at hx
          rcases hx with ⟨y, hy, hinc⟩
          rw [Finset.mem_singleton] at hy
          rw [hy] at hinc
          let ex : (D₀.contract W hW).E := ⟨x, Or.inr ⟨v, hvW, hinc⟩⟩
          refine ⟨ex, ?_, rfl⟩
          rw [HyperTensorNetwork.mem_incidentModes_iff]
          exact ⟨v', Finset.mem_singleton_self v', hinc⟩
        · intro _ _; rfl
      have hih := ih he'_loop (show (D₀.contract W hW).inc v' e' from hv)
      rw [hcost_eq] at hih
      rw [HyperTensorNetwork.Execution.cost_step]
      exact hih.trans (le_max_right _ _)

/-- Prepending a singleton loop contraction `{v}` never increases the optimal execution cost. -/
theorem exists_execution_contract_singleton_le {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} {v : D.V} (hv_loop : ∃ e : D.E, D.IsLoop e ∧ D.inc v e)
    (E : HyperTensorNetwork.Execution D) :
    ∃ E' : HyperTensorNetwork.Execution (D.contract {v} (Finset.singleton_nonempty v)),
      E'.cost ≤ E.cost := by
  classical
  induction E with
  | done _ hl =>
    rcases hv_loop with ⟨e, he, _⟩
    exact False.elim (hl e he)
  | @step D₀ W hW hvalid rest ih =>
    let D₁ := D₀.contract {v} (Finset.singleton_nonempty v)
    by_cases hvW : v ∈ W
    · by_cases hWv : W = {v}
      · subst hWv
        refine ⟨rest, ?_⟩
        rw [HyperTensorNetwork.Execution.cost_step]
        exact le_max_right _ _
      · let eV : D₀.V ≃ D₁.V :=
          { toFun := fun u => if h : u = v then none else some ⟨u, by simpa using h⟩
            invFun := fun x => match x with | none => v | some u => u.1
            left_inv := fun u => by by_cases h : u = v <;> simp [h]
            right_inv := fun x => by
              cases x with
              | none =>
                change (if h : v = v then (none : D₁.V) else _) = none
                simp
              | some u =>
                have hne : u.1 ≠ v := by simpa using u.2
                change (if h : u.1 = v then (none : D₁.V) else some ⟨u.1, _⟩) = some u
                simp [hne] }
        let W₁ := W.map eV.toEmbedding
        have hW₁_ne : W₁.Nonempty := hW.map (f := eV.toEmbedding)
        have hW_ge2 : 2 ≤ W.card := by
          have : W.card ≠ 1 := fun h1 => by
            obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
            rw [Finset.mem_singleton] at hvW
            exact hWv (by rw [hvW])
          have hpos := Finset.card_pos.mpr hW
          omega
        have hW₁_valid : D₁.ValidStep W₁ := Or.inl (by simpa [W₁] using hW_ge2)
        have hcost_le : D₁.contractCost W₁ ≤ D₀.contractCost W := by
          rw [HyperTensorNetwork.contractCost_eq_prod, HyperTensorNetwork.contractCost_eq_prod]
          let emb : D₁.E ↪ D₀.E := ⟨Subtype.val, Subtype.val_injective⟩
          have hsub : (D₁.incidentModes W₁).map emb ⊆ D₀.incidentModes W := by
            intro e he
            rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
            rw [HyperTensorNetwork.mem_incidentModes_iff] at he' ⊢
            rcases he' with ⟨x, hx, hinc⟩
            rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
            by_cases huv : u = v
            · rw [huv] at hinc
              simp only [eV, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, ↓reduceDIte] at hinc
              rcases hinc with ⟨w, hw, hi⟩
              rw [Finset.mem_singleton] at hw
              rw [hw] at hi
              exact ⟨v, hvW, hi⟩
            · simp only [eV, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, huv, ↓reduceDIte] at hinc
              exact ⟨u, hu, hinc⟩
          calc ∏ e ∈ D₁.incidentModes W₁, Fintype.card (D₀.idx e.1)
              = ∏ e ∈ (D₁.incidentModes W₁).map emb, Fintype.card (D₀.idx e) := by
                  rw [Finset.prod_map]; rfl
            _ ≤ ∏ e ∈ D₀.incidentModes W, Fintype.card (D₀.idx e) :=
                Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
                  Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D₀.nonemptyIdx e))
        have φ : SameTopology (D₀.contract W hW) (D₁.contract W₁ hW₁_ne) :=
          { eV := Equiv.optionCongr
              { toFun := fun u => ⟨eV u.1, fun hm => by
                  rcases Finset.mem_map.mp hm with ⟨w, hw, heq⟩
                  exact u.2 (eV.injective heq ▸ hw)⟩
                invFun := fun x => ⟨eV.symm x.1, fun hm =>
                  x.2 (Finset.mem_map.mpr ⟨_, hm, by simp⟩)⟩
                left_inv := fun u => Subtype.ext (eV.symm_apply_apply u.1)
                right_inv := fun x => Subtype.ext (eV.apply_symm_apply x.1) }
            eE :=
              { toFun := fun e =>
                  have h1 : D₀.boundary e.1 ∨
                      ∃ u : D₀.V, u ∉ ({v} : Finset D₀.V) ∧ D₀.inc u e.1 :=
                    e.2.imp id fun ⟨u, hu, hi⟩ =>
                      ⟨u, fun h => hu (Finset.mem_singleton.mp h ▸ hvW), hi⟩
                  ⟨⟨e.1, h1⟩, e.2.imp id fun ⟨u, hu, hi⟩ =>
                    ⟨eV u, fun hm => by
                        rcases Finset.mem_map.mp hm with ⟨w, hw, heq⟩
                        exact hu (eV.injective heq ▸ hw),
                      by
                        have huv : u ≠ v := fun h => hu (h ▸ hvW)
                        simp only [eV, Equiv.coe_fn_mk, huv, ↓reduceDIte]
                        exact hi⟩⟩
                invFun := fun e =>
                  ⟨e.1.1, e.2.imp id fun ⟨x, hx, hi⟩ =>
                    ⟨eV.symm x, fun hm => hx (Finset.mem_map.mpr ⟨_, hm, by simp⟩), by
                      cases x with
                      | none =>
                        exact False.elim (hx (Finset.mem_map.mpr ⟨v, hvW, by
                          change (if h : v = v then (none : D₁.V) else _) = none; simp⟩))
                      | some u => exact hi⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            eIdx _ := Equiv.refl _
            inc_iff := fun x e => by
              cases x with
              | none =>
                change (∃ y ∈ W₁, D₁.inc y _) ↔ ∃ u ∈ W, D₀.inc u e.1
                constructor
                · rintro ⟨y, hy, hi⟩
                  rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩
                  by_cases huv : u = v
                  · rw [huv] at hi
                    simp only [eV, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, ↓reduceDIte] at hi
                    rcases hi with ⟨w, hw, hwi⟩
                    rw [Finset.mem_singleton] at hw
                    rw [hw] at hwi
                    exact ⟨v, hvW, hwi⟩
                  · simp only [eV, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, huv, ↓reduceDIte] at hi
                    exact ⟨u, hu, hi⟩
                · rintro ⟨u, hu, hi⟩
                  refine ⟨eV u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
                  by_cases huv : u = v
                  · rw [huv] at hi ⊢
                    simp only [eV, Equiv.coe_fn_mk, ↓reduceDIte]
                    exact ⟨v, Finset.mem_singleton_self v, hi⟩
                  · simp only [eV, Equiv.coe_fn_mk, huv, ↓reduceDIte]
                    exact hi
              | some u =>
                have huv : u.1 ≠ v := fun h => u.2 (h ▸ hvW)
                change D₁.inc (eV u.1) _ ↔ D₀.inc u.1 e.1
                simp only [eV, Equiv.coe_fn_mk, huv, ↓reduceDIte]
                exact Iff.rfl
            boundary_iff := fun _ => Iff.rfl }
        refine ⟨.step W₁ hW₁_ne hW₁_valid (φ.mapExecution rest), ?_⟩
        rw [HyperTensorNetwork.Execution.cost_step, HyperTensorNetwork.Execution.cost_step,
          φ.mapExecution_cost]
        exact max_le_max_right _ hcost_le
    · let W₁ : Finset D₁.V := W.attach.map
        ⟨fun u => some ⟨u.1, fun h => hvW (Finset.mem_singleton.mp h ▸ u.2)⟩,
          fun x₁ x₂ h => by
            dsimp only at h
            have h' : (some ⟨x₁.1, fun h0 => hvW (Finset.mem_singleton.mp h0 ▸ x₁.2)⟩ :
                Option {x : D₀.V // x ∉ ({v} : Finset D₀.V)}) =
                some ⟨x₂.1, fun h0 => hvW (Finset.mem_singleton.mp h0 ▸ x₂.2)⟩ := h
            injection h' with h1
            injection h1 with h2
            exact Subtype.ext h2⟩
      have hW₁_ne : W₁.Nonempty := by
        obtain ⟨u, hu⟩ := hW
        exact ⟨some ⟨u, fun h => hvW (Finset.mem_singleton.mp h ▸ hu)⟩,
          Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hW₁_card : W₁.card = W.card := by simp [W₁]
      have hW₁_valid : D₁.ValidStep W₁ := by
        rcases hvalid with h2 | ⟨h1, e', he'_loop, he'_inc⟩
        · exact Or.inl (by omega)
        · obtain ⟨u, hu⟩ := hW
          have huv : u ≠ v := fun h => hvW (h ▸ hu)
          have he'_mem : D₀.boundary e' ∨ ∃ x : D₀.V, x ∉ ({v} : Finset D₀.V) ∧ D₀.inc x e' :=
            Or.inr ⟨u, by simpa using huv, he'_inc u hu⟩
          let e'₁ : D₁.E := ⟨e', he'_mem⟩
          refine Or.inr ⟨by omega, e'₁, ⟨he'_loop.1, ?_⟩, fun x hx => ?_⟩
          · have huniq_u : ∀ x : D₀.V, D₀.inc x e' → x = u := by
              intro x hx
              have hsub : ({x, u} : Finset D₀.V) ⊆ Finset.univ.filter fun y => D₀.inc y e' :=
                Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
                  (Finset.singleton_subset_iff.mpr
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_inc u hu⟩))
              by_contra hxu
              have h2 : 2 ≤ (Finset.univ.filter fun y : D₀.V => D₀.inc y e').card :=
                (Finset.card_pair hxu).symm.le.trans (Finset.card_le_card hsub)
              have := he'_loop.2
              omega
            let u₁ : D₁.V := some ⟨u, by simpa using huv⟩
            refine Finset.card_eq_one.mpr ⟨u₁, ?_⟩
            ext x
            rw [Finset.mem_filter, Finset.mem_singleton]
            simp only [Finset.mem_univ, true_and]
            cases x with
            | none =>
              refine iff_of_false ?_ (fun h =>
                none_ne_some_opt (show (none : Option _) = some _ from h))
              rintro ⟨w, hw, hwi⟩
              rw [Finset.mem_singleton] at hw
              rw [hw] at hwi
              exact huv (huniq_u v hwi).symm
            | some y =>
              exact ⟨fun hi => congrArg some (Subtype.ext (huniq_u y.1 hi)),
                fun h => by
                  have h' : (some y : Option {x : D₀.V // x ∉ ({v} : Finset D₀.V)}) =
                      some ⟨u, by simpa using huv⟩ := h
                  injection h' with h1
                  have heq : y.1 = u := congrArg Subtype.val h1
                  change D₀.inc y.1 e'
                  exact heq ▸ he'_inc u hu⟩
          · rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
            exact he'_inc y hy
      have hcost_le : D₁.contractCost W₁ ≤ D₀.contractCost W := by
        rw [HyperTensorNetwork.contractCost_eq_prod, HyperTensorNetwork.contractCost_eq_prod]
        let emb : D₁.E ↪ D₀.E := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : (D₁.incidentModes W₁).map emb ⊆ D₀.incidentModes W := by
          intro e he
          rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
          rw [HyperTensorNetwork.mem_incidentModes_iff] at he' ⊢
          rcases he' with ⟨x, hx, hinc⟩
          rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
          exact ⟨y, hy, hinc⟩
        calc ∏ e ∈ D₁.incidentModes W₁, Fintype.card (D₀.idx e.1)
            = ∏ e ∈ (D₁.incidentModes W₁).map emb, Fintype.card (D₀.idx e) := by
                rw [Finset.prod_map]; rfl
          _ ≤ ∏ e ∈ D₀.incidentModes W, Fintype.card (D₀.idx e) :=
              Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
                Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D₀.nonemptyIdx e))
      rcases hv_loop with ⟨e₀, he₀_loop, he₀_inc⟩
      let v_in_DW : (D₀.contract W hW).V := some ⟨v, hvW⟩
      have hv_loop_DW : ∃ e' : (D₀.contract W hW).E,
          (D₀.contract W hW).IsLoop e' ∧ (D₀.contract W hW).inc v_in_DW e' := by
        have huniq_v : ∀ x : D₀.V, D₀.inc x e₀ → x = v := by
          intro x hx
          have hsub : ({x, v} : Finset D₀.V) ⊆ Finset.univ.filter fun y => D₀.inc y e₀ :=
            Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
              (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_inc⟩))
          by_contra hxv
          have h2 : 2 ≤ (Finset.univ.filter fun y : D₀.V => D₀.inc y e₀).card :=
            (Finset.card_pair hxv).symm.le.trans (Finset.card_le_card hsub)
          have := he₀_loop.2
          omega
        let e₀_DW : (D₀.contract W hW).E := ⟨e₀, Or.inr ⟨v, hvW, he₀_inc⟩⟩
        refine ⟨e₀_DW, ⟨he₀_loop.1, ?_⟩, he₀_inc⟩
        refine Finset.card_eq_one.mpr ⟨v_in_DW, ?_⟩
        ext x
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and]
        cases x with
        | none =>
          refine iff_of_false ?_ (fun h =>
            none_ne_some_opt (show (none : Option _) = some _ from h))
          rintro ⟨u, huW, hui⟩
          exact hvW (huniq_v u hui ▸ huW)
        | some u =>
          exact ⟨fun hi => congrArg some (Subtype.ext (huniq_v u.1 hi)),
            fun h => by
              have h' : (some u : Option {x : D₀.V // x ∉ W}) = some ⟨v, hvW⟩ := h
              injection h' with h1
              have heq : u.1 = v := congrArg Subtype.val h1
              change D₀.inc u.1 e₀
              exact heq ▸ he₀_inc⟩
      obtain ⟨E_rest, hE_rest_cost⟩ := ih hv_loop_DW
      have φ : SameTopology
          ((D₀.contract W hW).contract {v_in_DW} (Finset.singleton_nonempty v_in_DW))
          (D₁.contract W₁ hW₁_ne) :=
        { eV :=
            { toFun := fun x =>
                match x with
                | none => some ⟨none, fun hm => by
                    rcases Finset.mem_map.mp hm with ⟨_, _, h⟩; cases h⟩
                | some ⟨none, _⟩ => none
                | some ⟨some u, hu⟩ =>
                  have huv : u.1 ≠ v := fun h =>
                    hu (Finset.mem_singleton.mpr (congrArg some (Subtype.ext h)))
                  some ⟨some ⟨u.1, by simpa using huv⟩, fun hm => by
                    rcases Finset.mem_map.mp hm with ⟨⟨y, hy⟩, _, heq⟩
                    have : y = u.1 := congrArg Subtype.val (Option.some.inj heq)
                    exact u.2 (this ▸ hy)⟩
              invFun := fun y =>
                match y with
                | none => some ⟨none, fun hm =>
                    none_ne_some_opt (show (none : Option _) = some _ from
                      Finset.mem_singleton.mp hm)⟩
                | some ⟨none, _⟩ => none
                | some ⟨some u, hu⟩ =>
                  have huW : u.1 ∉ W := fun hm =>
                    hu (Finset.mem_map.mpr ⟨⟨u.1, hm⟩, Finset.mem_attach _ _, rfl⟩)
                  some ⟨some ⟨u.1, huW⟩, fun hm =>
                    u.2 (Finset.mem_singleton.mpr
                      (congrArg Subtype.val (Option.some.inj (Finset.mem_singleton.mp hm))))⟩
              left_inv := fun x => by
                rcases x with _ | ⟨_ | u, hu⟩ <;> rfl
              right_inv := fun y => by
                rcases y with _ | ⟨_ | u, hu⟩ <;> rfl }
          eE :=
            { toFun := fun e =>
                have h1 : D₀.boundary e.1.1 ∨
                    ∃ u : D₀.V, u ∉ ({v} : Finset D₀.V) ∧ D₀.inc u e.1.1 := by
                  rcases e.2 with hb | ⟨x, hx, hi⟩
                  · exact Or.inl hb
                  · cases x with
                    | none =>
                      rcases hi with ⟨u, huW, hui⟩
                      exact Or.inr ⟨u, fun h => hvW (Finset.mem_singleton.mp h ▸ huW), hui⟩
                    | some u =>
                      have huv : u.1 ≠ v := fun h =>
                        hx (Finset.mem_singleton.mpr (congrArg some (Subtype.ext h)))
                      exact Or.inr ⟨u.1, by simpa using huv, hi⟩
                have h2 : D₁.boundary ⟨e.1.1, h1⟩ ∨
                    ∃ x : D₁.V, x ∉ W₁ ∧ D₁.inc x ⟨e.1.1, h1⟩ := by
                  rcases e.1.2 with hb | ⟨u, huW, hui⟩
                  · exact Or.inl hb
                  · by_cases huv : u = v
                    · rw [huv] at hui
                      refine Or.inr ⟨none, fun hm => ?_, v, Finset.mem_singleton_self v, hui⟩
                      rcases Finset.mem_map.mp hm with ⟨_, _, h⟩
                      exact some_ne_none_opt (show (some _ : Option _) = none from h)
                    · refine Or.inr ⟨some ⟨u, by simpa using huv⟩, fun hm => ?_, hui⟩
                      rcases Finset.mem_map.mp hm with ⟨⟨y, hy⟩, _, heq⟩
                      have : y = u := congrArg Subtype.val (Option.some.inj heq)
                      exact huW (this ▸ hy)
                ⟨⟨e.1.1, h1⟩, h2⟩
              invFun := fun e =>
                have h1 : D₀.boundary e.1.1 ∨ ∃ u : D₀.V, u ∉ W ∧ D₀.inc u e.1.1 := by
                  rcases e.2 with hb | ⟨x, hx, hi⟩
                  · exact Or.inl hb
                  · cases x with
                    | none =>
                      rcases hi with ⟨w, hw, hwi⟩
                      rw [Finset.mem_singleton] at hw
                      rw [hw] at hwi
                      exact Or.inr ⟨v, hvW, hwi⟩
                    | some u =>
                      have huW : u.1 ∉ W := fun hm =>
                        hx (Finset.mem_map.mpr ⟨⟨u.1, hm⟩, Finset.mem_attach _ _, rfl⟩)
                      exact Or.inr ⟨u.1, huW, hi⟩
                have h2 : (D₀.contract W hW).boundary ⟨e.1.1, h1⟩ ∨
                    ∃ x : (D₀.contract W hW).V, x ∉ ({v_in_DW} : Finset _) ∧
                      (D₀.contract W hW).inc x ⟨e.1.1, h1⟩ := by
                  rcases e.1.2 with hb | ⟨u, huv, hui⟩
                  · exact Or.inl hb
                  · by_cases huW : u ∈ W
                    · exact Or.inr ⟨none,
                        fun hm => none_ne_some_opt (show (none : Option _) = some _ from
                          Finset.mem_singleton.mp hm), u, huW, hui⟩
                    · refine Or.inr ⟨some ⟨u, huW⟩, fun hm => ?_, hui⟩
                      exact huv (Finset.mem_singleton.mpr
                        (congrArg Subtype.val (Option.some.inj (Finset.mem_singleton.mp hm))))
                ⟨⟨e.1.1, h1⟩, h2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          eIdx _ := Equiv.refl _
          inc_iff := fun x e => by
            rcases x with _ | ⟨_ | u, hu⟩
            · change (∃ w ∈ ({v} : Finset D₀.V), D₀.inc w e.1.1) ↔
                ∃ y ∈ ({v_in_DW} : Finset _), (D₀.contract W hW).inc y e.1
              simp only [Finset.mem_singleton, exists_eq_left]
              exact Iff.rfl
            · change (∃ y ∈ W₁, D₁.inc y _) ↔ ∃ u ∈ W, D₀.inc u e.1.1
              constructor
              · rintro ⟨y, hy, hi⟩
                rcases Finset.mem_map.mp hy with ⟨⟨u, hu⟩, _, rfl⟩
                exact ⟨u, hu, hi⟩
              · rintro ⟨u, hu, hi⟩
                exact ⟨some ⟨u, fun h => hvW (Finset.mem_singleton.mp h ▸ hu)⟩,
                  Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩, hi⟩
            · exact Iff.rfl
          boundary_iff := fun _ => Iff.rfl }
      refine ⟨.step W₁ hW₁_ne hW₁_valid (φ.mapExecution E_rest), ?_⟩
      rw [HyperTensorNetwork.Execution.cost_step, HyperTensorNetwork.Execution.cost_step,
        φ.mapExecution_cost]
      exact max_le_max hcost_le hE_rest_cost

/-- **Lemma 4.1 / Lemma A.2 (general part)**: Every nonempty tensor network admits a minimum-cost
execution whose contracted sets all have size at most `2`. -/
theorem exists_minCost_execution_card_le_two {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) [Nonempty D.V] :
    ∃ E : HyperTensorNetwork.Execution D, E.cost = D.netCost ∧ E.AllCardLeTwo := by
  classical
  suffices h : ∀ k (D : HyperTensorNetwork.{u} F) [Nonempty D.V],
      (Finset.univ.filter fun e : D.E => D.IsLoop e).card ≤ k →
      ∀ E₀ : HyperTensorNetwork.Execution D,
        ∃ E : HyperTensorNetwork.Execution D, E.cost ≤ E₀.cost ∧ E.AllCardLeTwo by
    obtain ⟨E₀, hE₀⟩ := D.exists_minCost_execution
    obtain ⟨E, hle, h2⟩ := h _ D le_rfl E₀
    exact ⟨E, le_antisymm (hle.trans_eq hE₀) (D.netCost_le_of_execution E), h2⟩
  intro k
  induction k with
  | zero =>
    intro D _ hk E₀
    have hloop : D.IsLoopless := by
      intro e he
      have hpos : 0 < (Finset.univ.filter fun e' : D.E => D.IsLoop e').card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      omega
    obtain ⟨E, h2, hle⟩ := exists_execution_card_eq_two_le_of_loopless hloop E₀
    have hle2 : ∀ {D' : HyperTensorNetwork.{u} F} {E' : HyperTensorNetwork.Execution D'},
        E'.AllCardEqTwo → E'.AllCardLeTwo := by
      intro D' E'
      induction E' with
      | done _ _ => intro _; trivial
      | step _ _ _ _ ih => rintro ⟨hc, hr⟩; exact ⟨by omega, ih hr⟩
    exact ⟨E, hle, hle2 h2⟩
  | succ k ih =>
    intro D _ hk E₀
    by_cases hll : D.IsLoopless
    · obtain ⟨E, h2, hle⟩ := exists_execution_card_eq_two_le_of_loopless hll E₀
      have hle2 : ∀ {D' : HyperTensorNetwork.{u} F} {E' : HyperTensorNetwork.Execution D'},
          E'.AllCardEqTwo → E'.AllCardLeTwo := by
        intro D' E'
        induction E' with
        | done _ _ => intro _; trivial
        | step _ _ _ _ ih' => rintro ⟨hc, hr⟩; exact ⟨by omega, ih' hr⟩
      exact ⟨E, hle, hle2 h2⟩
    · rw [HyperTensorNetwork.isLoopless_iff] at hll
      push Not at hll
      rcases hll with ⟨e, he⟩
      rcases D.nondeg e with ⟨v, hv⟩
      have hW : ({v} : Finset D.V).Nonempty := Finset.singleton_nonempty v
      have hvalid : D.ValidStep {v} := Or.inr ⟨Finset.card_singleton v, e, he, by simpa using hv⟩
      have hcost_v : D.contractCost {v} ≤ E₀.cost := contractCost_singleton_le_of_loop he hv E₀
      obtain ⟨E₁, hE₁_cost⟩ := exists_execution_contract_singleton_le ⟨e, he, hv⟩ E₀
      have hloops_lt :
          (Finset.univ.filter fun e' : (D.contract {v} hW).E =>
            (D.contract {v} hW).IsLoop e').card <
          (Finset.univ.filter fun e' : D.E => D.IsLoop e').card := by
        let emb : (D.contract {v} hW).E ↪ D.E := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : (Finset.univ.filter fun e' : (D.contract {v} hW).E =>
            (D.contract {v} hW).IsLoop e').map emb ⊂
            Finset.univ.filter fun e' : D.E => D.IsLoop e' := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, fun hm => ?_⟩
            rcases Finset.mem_map.mp hm with ⟨e', _, rfl⟩
            rcases e'.2 with hb | ⟨u, hu, hui⟩
            · exact he.1 hb
            · have hsub2 : ({u, v} : Finset D.V) ⊆ Finset.univ.filter fun x => D.inc x e'.1 :=
                Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩)
                  (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
              have huv : u ≠ v := by simpa using hu
              have h2 : 2 ≤ (Finset.univ.filter fun x : D.V => D.inc x e'.1).card :=
                (Finset.card_pair huv).symm.le.trans (Finset.card_le_card hsub2)
              have hcard1 : (Finset.univ.filter fun x : D.V => D.inc x e'.1).card = 1 := by
                convert he.2
              omega
          · intro x hx
            rcases Finset.mem_map.mp hx with ⟨e', he', rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
            refine ⟨he'.1, ?_⟩
            have hnot_v : ¬ D.inc v e'.1 := by
              intro hvi
              rcases e'.2 with hb | ⟨u, hu, hui⟩
              · exact he'.1 hb
              · have hsub2 : ({none, some ⟨u, hu⟩} : Finset (D.contract {v} hW).V) ⊆
                    Finset.univ.filter fun y => (D.contract {v} hW).inc y e' := by
                  intro y hy
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact ⟨v, Finset.mem_singleton_self v, hvi⟩
                  · rcases Finset.mem_singleton.mp hy' with rfl
                    exact hui
                have h2 : 2 ≤ (Finset.univ.filter fun y : (D.contract {v} hW).V =>
                    (D.contract {v} hW).inc y e').card :=
                  (Finset.card_pair (fun h =>
                    none_ne_some_opt (show (none : Option _) = some _ from h))).symm.le.trans
                    (Finset.card_le_card hsub2)
                have hcard1 : (Finset.univ.filter fun y : (D.contract {v} hW).V =>
                    (D.contract {v} hW).inc y e').card = 1 := by
                  convert he'.2
                omega
            rw [← he'.2]
            refine Finset.card_bij (fun u hu =>
              some ⟨u, fun h => hnot_v (Finset.mem_singleton.mp h ▸ (Finset.mem_filter.mp hu).2)⟩)
              ?_ ?_ ?_
            · intro u hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
            · intro _ _ _ _ h; exact congrArg Subtype.val (Option.some.inj h)
            · intro y hy
              cases y with
              | none =>
                rcases (Finset.mem_filter.mp hy).2 with ⟨w, hw, hwi⟩
                rw [Finset.mem_singleton] at hw
                rw [hw] at hwi
                exact False.elim (hnot_v hwi)
              | some u =>
                exact ⟨u.1,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
        have hlt := Finset.card_lt_card hsub
        rwa [Finset.card_map] at hlt
      let _ : Nonempty (D.contract {v} hW).V := ⟨(none : (D.contract {v} hW).V)⟩
      obtain ⟨E₁', hE₁'_cost, hE₁'_le2⟩ := ih (D.contract {v} hW) (by omega) E₁
      refine ⟨.step {v} hW hvalid E₁', ?_, ⟨by simp, hE₁'_le2⟩⟩
      rw [HyperTensorNetwork.Execution.cost_step]
      exact max_le hcost_v (hE₁'_cost.trans hE₁_cost)

end Papers.toc_v018a016
