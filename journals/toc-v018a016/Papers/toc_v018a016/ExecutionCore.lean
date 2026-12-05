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

public import Papers.toc_v018a016.Realization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Topological Equivalence, Contraction Invariance (Lemma A.1), and Realization Correctness

This module formalizes the foundational execution and realization invariance results of Per
Austrin, Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory
of Computing, 2022, doi:10.4086/toc.2022.v018a016):

* **Topological equivalence** (`SameTopology`): invariance of `netCost`, execution costs, and
  step-size properties under vertex/mode/index relabellings and tensor entry changes, yielding
  independence of `(R.attach X).netCost` from the input tensors `X` (§4.5).
* **Lemma A.1 (Contraction invariance, `value_contract`)**: `T(D / W) = T(D)` for every nonempty
  `W ⊆ V(D)`.
* **Realization correctness (`Realization.value_attach`)**: `(R.attach X).value` evaluates
  `A.map X` (§4.5).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Topological equivalence of hypergraph tensor networks -/

/-- Two hypergraph tensor networks share the same underlying indexed hypergraph topology (ignoring
the tensor entries `tensor`) when their vertex sets, mode sets, and mode index sets are in
bijection preserving incidence and boundary membership. -/
structure SameTopology {F₁ F₂ : Type*} (D₁ : HyperTensorNetwork.{u} F₁)
    (D₂ : HyperTensorNetwork.{u} F₂) where
  /-- Bijection on vertices. -/
  eV : D₁.V ≃ D₂.V
  /-- Bijection on modes. -/
  eE : D₁.E ≃ D₂.E
  /-- Bijections on mode index sets. -/
  eIdx : ∀ e : D₁.E, D₁.idx e ≃ D₂.idx (eE e)
  /-- Preservation of vertex-mode incidence. -/
  inc_iff : ∀ v e, D₂.inc (eV v) (eE e) ↔ D₁.inc v e
  /-- Preservation of boundary modes. -/
  boundary_iff : ∀ e, D₂.boundary (eE e) ↔ D₁.boundary e

namespace SameTopology

variable {F₁ F₂ F₃ : Type*} {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂}
  {D₃ : HyperTensorNetwork.{u} F₃}

/-- Reflexivity of `SameTopology`. -/
def refl (D : HyperTensorNetwork.{u} F₁) : SameTopology D D where
  eV := Equiv.refl _
  eE := Equiv.refl _
  eIdx _ := Equiv.refl _
  inc_iff _ _ := Iff.rfl
  boundary_iff _ := Iff.rfl

/-- Symmetry of `SameTopology`. -/
def symm (φ : SameTopology D₁ D₂) : SameTopology D₂ D₁ where
  eV := φ.eV.symm
  eE := φ.eE.symm
  eIdx e :=
    (Equiv.cast (congrArg D₂.idx (φ.eE.apply_symm_apply e).symm)).trans (φ.eIdx (φ.eE.symm e)).symm
  inc_iff v e := by
    have h := φ.inc_iff (φ.eV.symm v) (φ.eE.symm e)
    simpa using h.symm
  boundary_iff e := by
    have h := φ.boundary_iff (φ.eE.symm e)
    simpa using h.symm

/-- Transitivity of `SameTopology`. -/
def trans (φ : SameTopology D₁ D₂) (ψ : SameTopology D₂ D₃) : SameTopology D₁ D₃ where
  eV := φ.eV.trans ψ.eV
  eE := φ.eE.trans ψ.eE
  eIdx e := (φ.eIdx e).trans (ψ.eIdx (φ.eE e))
  inc_iff v e := (ψ.inc_iff (φ.eV v) (φ.eE e)).trans (φ.inc_iff v e)
  boundary_iff e := (ψ.boundary_iff (φ.eE e)).trans (φ.boundary_iff e)

/-- `SameTopology` preserves contraction cost. -/
theorem contractCost_map (φ : SameTopology D₁ D₂) (W : Finset D₁.V) :
    D₂.contractCost (W.map φ.eV.toEmbedding) = D₁.contractCost W := by
  rw [HyperTensorNetwork.contractCost_eq_prod, HyperTensorNetwork.contractCost_eq_prod]
  refine Finset.prod_bij (fun e _ => φ.eE.symm e) ?_ ?_ ?_ ?_
  · intro e he
    rw [HyperTensorNetwork.mem_incidentModes_iff] at he ⊢
    rcases he with ⟨v, hv, hinc⟩
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    refine ⟨u, hu, (φ.inc_iff u (φ.eE.symm e)).mp ?_⟩
    simpa using hinc
  · intro e₁ _ e₂ _ h; exact φ.eE.symm.injective h
  · intro e he
    rw [HyperTensorNetwork.mem_incidentModes_iff] at he
    rcases he with ⟨u, hu, hinc⟩
    refine ⟨φ.eE e, ?_, by simp⟩
    rw [HyperTensorNetwork.mem_incidentModes_iff]
    exact ⟨φ.eV u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, (φ.inc_iff u e).mpr hinc⟩
  · intro e _
    have hcard := Fintype.card_congr (φ.eIdx (φ.eE.symm e))
    simpa using hcard.symm

/-- `SameTopology` preserves loops. -/
theorem isLoop_iff (φ : SameTopology D₁ D₂) (e : D₁.E) :
    D₂.IsLoop (φ.eE e) ↔ D₁.IsLoop e := by
  have hcard : (Finset.univ.filter fun v : D₂.V => D₂.inc v (φ.eE e)).card =
      (Finset.univ.filter fun v : D₁.V => D₁.inc v e).card := by
    refine Finset.card_bij (fun v _ => φ.eV.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (φ.inc_iff (φ.eV.symm v) e).mp (by simpa using hv)
    · intro _ _ _ _ h; exact φ.eV.symm.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨φ.eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.inc_iff v e).mpr hv⟩, by simp⟩
  constructor
  · rintro ⟨hnb, hc⟩
    exact ⟨fun hb => hnb ((φ.boundary_iff e).mpr hb), hcard ▸ hc⟩
  · rintro ⟨hnb, hc⟩
    exact ⟨fun hb => hnb ((φ.boundary_iff e).mp hb), hcard.symm ▸ hc⟩

/-- `SameTopology` preserves looplessness. -/
theorem isLoopless_iff (φ : SameTopology D₁ D₂) : D₂.IsLoopless ↔ D₁.IsLoopless := by
  constructor
  · intro h e; exact (φ.isLoop_iff e).not.mp (h (φ.eE e))
  · intro h e
    have := h (φ.eE.symm e)
    rw [← φ.isLoop_iff (φ.eE.symm e), Equiv.apply_symm_apply] at this
    exact this

/-- `SameTopology` preserves vertex adjacency. -/
theorem adjacent_iff (φ : SameTopology D₁ D₂) (u v : D₁.V) :
    D₂.Adjacent (φ.eV u) (φ.eV v) ↔ D₁.Adjacent u v := by
  constructor
  · rintro ⟨hne, e, hu, hv⟩
    refine ⟨fun h => hne (congrArg φ.eV h), φ.eE.symm e, ?_, ?_⟩
    · exact (φ.inc_iff u (φ.eE.symm e)).mp (by simpa using hu)
    · exact (φ.inc_iff v (φ.eE.symm e)).mp (by simpa using hv)
  · rintro ⟨hne, e, hu, hv⟩
    exact ⟨fun h => hne (φ.eV.injective h), φ.eE e, (φ.inc_iff u e).mpr hu, (φ.inc_iff v e).mpr hv⟩

/-- `SameTopology` preserves `ValidStep`. -/
theorem validStep_map (φ : SameTopology D₁ D₂) {W : Finset D₁.V} (h : D₁.ValidStep W) :
    D₂.ValidStep (W.map φ.eV.toEmbedding) := by
  rcases h with h2 | ⟨h1, e, hloop, hinc⟩
  · exact Or.inl (by simpa using h2)
  · refine Or.inr ⟨by simpa using h1, φ.eE e, (φ.isLoop_iff e).mpr hloop, fun v hv => ?_⟩
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (φ.inc_iff u e).mpr (hinc u hu)

/-- `SameTopology` descends across contractions `D₁ / W` and `D₂ / (W.map φ.eV)`. -/
def contract [CommSemiring F₁] [CommSemiring F₂] (φ : SameTopology D₁ D₂)
    (W : Finset D₁.V) (hW : W.Nonempty) :
    SameTopology (D₁.contract W hW)
      (D₂.contract (W.map φ.eV.toEmbedding) (hW.map (f := φ.eV.toEmbedding))) where
  eV := Equiv.optionCongr
    { toFun := fun v => ⟨φ.eV v.1, fun hm => by
        rcases Finset.mem_map.mp hm with ⟨u, hu, heq⟩
        exact v.2 (φ.eV.injective heq ▸ hu)⟩
      invFun := fun v => ⟨φ.eV.symm v.1, fun hm =>
        v.2 (Finset.mem_map.mpr ⟨φ.eV.symm v.1, hm, by simp⟩)⟩
      left_inv := fun v => Subtype.ext (φ.eV.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (φ.eV.apply_symm_apply v.1) }
  eE :=
    { toFun := fun e => ⟨φ.eE e.1, by
        rcases e.2 with hb | ⟨v, hv, hinc⟩
        · exact Or.inl ((φ.boundary_iff e.1).mpr hb)
        · refine Or.inr ⟨φ.eV v, fun hm => ?_, (φ.inc_iff v e.1).mpr hinc⟩
          rcases Finset.mem_map.mp hm with ⟨u, hu, heq⟩
          exact hv (φ.eV.injective heq ▸ hu)⟩
      invFun := fun e => ⟨φ.eE.symm e.1, by
        rcases e.2 with hb | ⟨v, hv, hinc⟩
        · exact Or.inl ((φ.boundary_iff (φ.eE.symm e.1)).mp (by simpa using hb))
        · refine Or.inr ⟨φ.eV.symm v, fun hm => hv (Finset.mem_map.mpr ⟨_, hm, by simp⟩), ?_⟩
          exact (φ.inc_iff (φ.eV.symm v) (φ.eE.symm e.1)).mp (by simpa using hinc)⟩
      left_inv := fun e => Subtype.ext (φ.eE.symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext (φ.eE.apply_symm_apply e.1) }
  eIdx e := φ.eIdx e.1
  inc_iff v e := by
    cases v with
    | none =>
      change (∃ u ∈ W.map φ.eV.toEmbedding, D₂.inc u (φ.eE e.1)) ↔ ∃ u ∈ W, D₁.inc u e.1
      constructor
      · rintro ⟨u, hu, hinc⟩
        rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
        exact ⟨w, hw, (φ.inc_iff w e.1).mp hinc⟩
      · rintro ⟨w, hw, hinc⟩
        exact ⟨φ.eV w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, (φ.inc_iff w e.1).mpr hinc⟩
    | some u =>
      exact φ.inc_iff u.1 e.1
  boundary_iff e := φ.boundary_iff e.1

/-- Transport an execution along `SameTopology`, preserving length, cost, opCount, and step
predicates. -/
def mapExecution [CommSemiring F₁] [CommSemiring F₂] :
    ∀ {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂},
      SameTopology D₁ D₂ → HyperTensorNetwork.Execution D₁ → HyperTensorNetwork.Execution D₂
  | _, _, φ, .done hcard hloop =>
    .done (by rw [← Fintype.card_congr φ.eV]; exact hcard) (φ.isLoopless_iff.mpr hloop)
  | _, _, φ, .step W hW hvalid rest =>
    .step (W.map φ.eV.toEmbedding) (hW.map (f := φ.eV.toEmbedding)) (φ.validStep_map hvalid)
      ((φ.contract W hW).mapExecution rest)

/-- `mapExecution` preserves execution cost. -/
theorem mapExecution_cost [CommSemiring F₁] [CommSemiring F₂] :
    ∀ {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂}
      (φ : SameTopology D₁ D₂) (E : HyperTensorNetwork.Execution D₁),
      (φ.mapExecution E).cost = E.cost
  | _, _, _, .done _ _ => by simp [mapExecution]
  | _, _, φ, .step W hW _ rest => by
    simp only [mapExecution, HyperTensorNetwork.Execution.cost_step, φ.contractCost_map W,
      (φ.contract W hW).mapExecution_cost rest]

/-- `mapExecution` preserves `opCount`. -/
theorem mapExecution_opCount [CommSemiring F₁] [CommSemiring F₂] :
    ∀ {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂}
      (φ : SameTopology D₁ D₂) (E : HyperTensorNetwork.Execution D₁),
      (φ.mapExecution E).opCount = E.opCount
  | _, _, _, .done _ _ => by simp [mapExecution]
  | _, _, φ, .step W hW _ rest => by
    simp only [mapExecution, HyperTensorNetwork.Execution.opCount_step, φ.contractCost_map W,
      (φ.contract W hW).mapExecution_opCount rest]

/-- `mapExecution` preserves `AllCardLeTwo`. -/
theorem mapExecution_allCardLeTwo [CommSemiring F₁] [CommSemiring F₂] :
    ∀ {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂}
      (φ : SameTopology D₁ D₂) {E : HyperTensorNetwork.Execution D₁},
      E.AllCardLeTwo → (φ.mapExecution E).AllCardLeTwo
  | _, _, _, .done _ _, _ => trivial
  | _, _, φ, .step W hW _ rest, h => by
    dsimp only [HyperTensorNetwork.Execution.AllCardLeTwo] at h ⊢
    exact ⟨by simpa using h.1, (φ.contract W hW).mapExecution_allCardLeTwo h.2⟩

/-- `mapExecution` preserves `AllCardEqTwo`. -/
theorem mapExecution_allCardEqTwo [CommSemiring F₁] [CommSemiring F₂] :
    ∀ {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂}
      (φ : SameTopology D₁ D₂) {E : HyperTensorNetwork.Execution D₁},
      E.AllCardEqTwo → (φ.mapExecution E).AllCardEqTwo
  | _, _, _, .done _ _, _ => trivial
  | _, _, φ, .step W hW _ rest, h => by
    dsimp only [HyperTensorNetwork.Execution.AllCardEqTwo] at h ⊢
    exact ⟨by simpa using h.1, (φ.contract W hW).mapExecution_allCardEqTwo h.2⟩

/-- `mapExecution` preserves `AllAdjacent`. -/
theorem mapExecution_allAdjacent [CommSemiring F₁] [CommSemiring F₂] :
    ∀ {D₁ : HyperTensorNetwork.{u} F₁} {D₂ : HyperTensorNetwork.{u} F₂}
      (φ : SameTopology D₁ D₂) {E : HyperTensorNetwork.Execution D₁},
      E.AllAdjacent → (φ.mapExecution E).AllAdjacent
  | _, _, _, .done _ _, _ => trivial
  | _, _, φ, .step W hW _ rest, h => by
    dsimp only [HyperTensorNetwork.Execution.AllAdjacent] at h ⊢
    rcases h.1 with ⟨u, v, hWuv, hadj⟩
    refine ⟨⟨φ.eV u, φ.eV v, ?_, (φ.adjacent_iff u v).mpr hadj⟩,
      (φ.contract W hW).mapExecution_allAdjacent h.2⟩
    rw [hWuv]
    ext x
    simp

/-- Topologically equivalent networks have the same `netCost`. -/
theorem netCost_eq [CommSemiring F₁] [CommSemiring F₂] (φ : SameTopology D₁ D₂) :
    D₁.netCost = D₂.netCost := by
  have hset : {c : ℕ | ∃ E : HyperTensorNetwork.Execution D₁, E.cost = c} =
      {c : ℕ | ∃ E : HyperTensorNetwork.Execution D₂, E.cost = c} := by
    ext c
    constructor
    · rintro ⟨E, rfl⟩; exact ⟨φ.mapExecution E, φ.mapExecution_cost E⟩
    · rintro ⟨E, rfl⟩; exact ⟨φ.symm.mapExecution E, φ.symm.mapExecution_cost E⟩
  rw [D₁.netCost_eq_sInf, D₂.netCost_eq_sInf, hset]

end SameTopology

/-- The network cost `c(R.attach X)` of a realization is independent of the input tensors `X`
(§4.5). -/
theorem Realization.netCost_attach_eq {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A)
    (X : ∀ k : Fin A.arity, ModeTensor F (A.inModes k) (A.inIdx k)) :
    (R.attach X).netCost = R.cost := by
  have φ : SameTopology (R.attach X) (R.attach 0) :=
    { eV := Equiv.refl _
      eE := Equiv.refl _
      eIdx _ := Equiv.refl _
      inc_iff _ _ := Iff.rfl
      boundary_iff _ := Iff.rfl }
  exact φ.netCost_eq

/-! ### Appendix A.1: Contraction invariance (`Lemma A.1`) and `Realization.value_attach` -/

/-- **Lemma A.1 (Invariance, §4.3 / Appendix A.1)**: Contracting any nonempty vertex subset `W`
preserves the value tensor `T(D / W) = T(D)`. -/
theorem value_contract {F : Type*} [CommSemiring F] (D : HyperTensorNetwork.{u} F)
    (W : Finset D.V) (hW : W.Nonempty)
    (i : Position D.BoundaryMode (fun e => D.idx e.1)) :
    (D.contract W hW).value (fun e => i (D.contractBoundaryEquiv W hW e)) = D.value i := by
  classical
  set DW := D.contract W hW
  set Di := D.induced W hW
  let modeEquiv : DW.InternalMode ⊕ Di.InternalMode ≃ D.InternalMode :=
    { toFun := fun s =>
        match s with
        | .inl e => ⟨e.1.1, e.2⟩
        | .inr e => ⟨e.1.1, fun hb => e.2 (Or.inl hb)⟩
      invFun := fun e =>
        if h : ∃ v : D.V, v ∉ W ∧ D.inc v e.1 then
          .inl ⟨⟨e.1, Or.inr h⟩, e.2⟩
        else
          have hvW : ∃ v ∈ W, D.inc v e.1 := by
            rcases D.nondeg e.1 with ⟨v, hv⟩
            by_cases hv' : v ∈ W
            · exact ⟨v, hv', hv⟩
            · exact False.elim (h ⟨v, hv', hv⟩)
          .inr ⟨⟨e.1, hvW⟩, fun hbd => by
            rcases hbd with hb | h'
            · exact e.2 hb
            · exact h h'⟩
      left_inv := fun s => by
        cases s with
        | inl e =>
          have hex : ∃ v : D.V, v ∉ W ∧ D.inc v e.1.1 := by
            rcases e.1.2 with hb | h
            · exact False.elim (e.2 hb)
            · exact h
          dsimp only
          simp only [hex, ↓reduceDIte]
          rfl
        | inr e =>
          have hnex : ¬ ∃ v : D.V, v ∉ W ∧ D.inc v e.1.1 := fun h => e.2 (Or.inr h)
          dsimp only
          simp only [hnex, ↓reduceDIte]
          rfl
      right_inv := fun e => by
        dsimp only
        split_ifs <;> rfl }
  let posEquiv :
      (Position DW.InternalMode (fun e => DW.idx e.1) ×
        Position Di.InternalMode (fun e => Di.idx e.1)) ≃
      Position D.InternalMode (fun e => D.idx e.1) :=
    { toFun := fun p e =>
        match h : modeEquiv.symm e with
        | .inl e₁ =>
          cast (congrArg D.idx (by
            have := congrArg modeEquiv h
            simp only [Equiv.apply_symm_apply] at this
            exact congrArg (Subtype.val (p := fun x => ¬ D.boundary x)) this.symm)) (p.1 e₁)
        | .inr e₂ =>
          cast (congrArg D.idx (by
            have := congrArg modeEquiv h
            simp only [Equiv.apply_symm_apply] at this
            exact congrArg (Subtype.val (p := fun x => ¬ D.boundary x)) this.symm)) (p.2 e₂)
      invFun := fun j =>
        (fun e₁ => j ⟨e₁.1.1, e₁.2⟩, fun e₂ => j ⟨e₂.1.1, fun hb => e₂.2 (Or.inl hb)⟩)
      left_inv := fun ⟨j₁, j₂⟩ => by
        apply Prod.ext
        · funext e₁
          have hsym : modeEquiv.symm ⟨e₁.1.1, e₁.2⟩ = .inl e₁ :=
            modeEquiv.symm_apply_eq.mpr rfl
          dsimp only
          split
          next e₁' heq =>
            have : e₁' = e₁ := Sum.inl.inj (heq.symm.trans hsym)
            subst this
            rfl
          next e₂' heq =>
            exact False.elim (by simp [hsym] at heq)
        · funext e₂
          have hsym : modeEquiv.symm ⟨e₂.1.1, fun hb => e₂.2 (Or.inl hb)⟩ = .inr e₂ :=
            modeEquiv.symm_apply_eq.mpr rfl
          dsimp only
          split
          next e₁' heq =>
            exact False.elim (by simp [hsym] at heq)
          next e₂' heq =>
            have : e₂' = e₂ := Sum.inr.inj (heq.symm.trans hsym)
            subst this
            rfl
      right_inv := fun j => by
        funext e
        dsimp only
        split
        next e₁ heq =>
          have he : (⟨e₁.1.1, e₁.2⟩ : D.InternalMode) = e := by
            have := congrArg modeEquiv heq
            rw [Equiv.apply_symm_apply] at this
            exact this.symm
          cases he
          rfl
        next e₂ heq =>
          have he : (⟨e₂.1.1, fun hb => e₂.2 (Or.inl hb)⟩ : D.InternalMode) = e := by
            have := congrArg modeEquiv heq
            rw [Equiv.apply_symm_apply] at this
            exact this.symm
          cases he
          rfl }
  let iW : Position DW.BoundaryMode (fun e => DW.idx e.1) :=
    fun b => i (D.contractBoundaryEquiv W hW b)
  have hcomb_DW : ∀ (j₁ : Position DW.InternalMode (fun e => DW.idx e.1))
      (j₂ : Position Di.InternalMode (fun e => Di.idx e.1)) (e : DW.E),
      DW.combinePos iW j₁ e =
        D.combinePos i (posEquiv (j₁, j₂)) e.1 := by
    intro j₁ j₂ e
    by_cases hb : D.boundary e.1
    · have hb' : DW.boundary e := hb
      have hL : DW.combinePos iW j₁ e = iW ⟨e, hb'⟩ := DW.combinePos_of_boundary iW j₁ hb'
      rw [hL, D.combinePos_of_boundary i (posEquiv (j₁, j₂)) hb]
      rfl
    · have hb' : ¬ DW.boundary e := hb
      have hL : DW.combinePos iW j₁ e = j₁ ⟨e, hb'⟩ := DW.combinePos_of_not_boundary iW j₁ hb'
      rw [hL, D.combinePos_of_not_boundary i (posEquiv (j₁, j₂)) hb]
      have hsym : modeEquiv.symm ⟨e.1, hb⟩ = .inl ⟨e, hb'⟩ :=
        modeEquiv.symm_apply_eq.mpr rfl
      change j₁ ⟨e, hb'⟩ = _
      dsimp only [posEquiv, Equiv.coe_fn_mk]
      split
      next e₁ heq =>
        have : e₁ = ⟨e, hb'⟩ := Sum.inl.inj (heq.symm.trans hsym)
        subst this
        rfl
      next e₂ heq =>
        exact False.elim (by simp [hsym] at heq)
  have hcomb_Di : ∀ (j₁ : Position DW.InternalMode (fun e => DW.idx e.1))
      (j₂ : Position Di.InternalMode (fun e => Di.idx e.1)) (e : Di.E),
      Di.combinePos (fun b => DW.combinePos iW j₁ ⟨b.1.1, b.2⟩) j₂ e =
        D.combinePos i (posEquiv (j₁, j₂)) e.1 := by
    intro j₁ j₂ e
    let iI : Position Di.BoundaryMode (fun e => Di.idx e.1) :=
      fun b => DW.combinePos iW j₁ ⟨b.1.1, b.2⟩
    by_cases hb : Di.boundary e
    · have hL : Di.combinePos iI j₂ e = iI ⟨e, hb⟩ := Di.combinePos_of_boundary iI j₂ hb
      exact hL.trans (hcomb_DW j₁ j₂ ⟨e.1, hb⟩)
    · have hL : Di.combinePos iI j₂ e = j₂ ⟨e, hb⟩ := Di.combinePos_of_not_boundary iI j₂ hb
      have hnb : ¬ D.boundary e.1 := fun h => hb (Or.inl h)
      rw [hL, D.combinePos_of_not_boundary i (posEquiv (j₁, j₂)) hnb]
      have hsym : modeEquiv.symm ⟨e.1, hnb⟩ = .inr ⟨e, hb⟩ :=
        modeEquiv.symm_apply_eq.mpr rfl
      change j₂ ⟨e, hb⟩ = _
      dsimp only [posEquiv, Equiv.coe_fn_mk]
      split
      next e₁ heq =>
        exact False.elim (by simp [hsym] at heq)
      next e₂ heq =>
        have : e₂ = ⟨e, hb⟩ := Sum.inr.inj (heq.symm.trans hsym)
        subst this
        rfl
  let vEquiv : {v : D.V // v ∈ W} ⊕ {v : D.V // v ∉ W} ≃ D.V :=
    Equiv.sumCompl (fun v : D.V => v ∈ W)
  change DW.value iW = D.value i
  rw [DW.value_eq_sum_prod, D.value_eq_sum_prod]
  rw [← Fintype.sum_equiv posEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  change ∏ v : Option {v : D.V // v ∉ W}, _ = _
  rw [Fintype.prod_option]
  let iI : Position Di.BoundaryMode (fun e => Di.idx e.1) :=
    fun b => DW.combinePos iW j₁ ⟨b.1.1, b.2⟩
  change Di.value iI * ∏ u : {v : D.V // v ∉ W}, _ = _
  rw [Di.value_eq_sum_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [← Fintype.prod_equiv vEquiv _ _ fun _ => rfl, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun u _ => ?_
    change D.tensor u.1 _ = D.tensor u.1 _
    congr 1
    funext e
    exact hcomb_Di j₁ j₂ ⟨e.1, u.1, u.2, e.2⟩
  · refine Finset.prod_congr rfl fun u _ => ?_
    change D.tensor u.1 _ = D.tensor u.1 _
    congr 1
    funext e
    exact hcomb_DW j₁ j₂ ⟨e.1, Or.inr ⟨u.1, u.2, e.2⟩⟩

/-- **Realization correctness (§4.5)**: The value of `R.attach X` equals `A.map X` (under the
output-mode and index bijections). -/
theorem Realization.value_attach {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A)
    (X : ∀ k : Fin A.arity, ModeTensor F (A.inModes k) (A.inIdx k))
    (j' : Position A.outModes A.outIdx) :
    (R.attach X).value (fun e =>
      let b : R.core.BoundaryMode := ⟨e.1, e.2.1⟩
      let m : A.outModes := R.outModeEquiv e
      (R.idxEquiv b).symm (cast (by
        rw [R.boundaryEquiv_outModeEquiv e, SocketedMap.allIdx_inr]) (j' m))) =
      A.map X j' := by
  classical
  set D := R.attach X
  let inPosType := ∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k)
  let splitEquiv :
      (Position R.core.InternalMode (fun e => R.core.idx e.1) × inPosType) ≃
        Position D.InternalMode (fun e => D.idx e.1) :=
    { toFun := fun ⟨j_int, j_in⟩ e =>
        if hbd : R.core.boundary e.1 then
          match hbe : R.boundaryEquiv ⟨e.1, hbd⟩ with
          | .inl ⟨k, m⟩ =>
            (R.idxEquiv ⟨e.1, hbd⟩).symm (cast (by rw [hbe, SocketedMap.allIdx_inl]) (j_in k m))
          | .inr m => False.elim (e.2 ⟨hbd, m, hbe⟩)
        else
          j_int ⟨e.1, hbd⟩
      invFun := fun j =>
        (fun e => j ⟨e.1, fun ⟨hbd, _⟩ => e.2 hbd⟩,
         fun k m =>
           let b := R.boundaryEquiv.symm (.inl ⟨k, m⟩)
           have hnb : ¬ D.boundary b.1 := fun ⟨hb', m', hm'⟩ => by
             have h1 : R.boundaryEquiv b = .inl ⟨k, m⟩ := Equiv.apply_symm_apply _ _
             have h2 : R.boundaryEquiv b = .inr m' := hm'
             rw [h1] at h2; cases h2
           cast (by
             have h1 : R.boundaryEquiv b = .inl ⟨k, m⟩ := Equiv.apply_symm_apply _ _
             rw [h1, SocketedMap.allIdx_inl]) (R.idxEquiv b (j ⟨b.1, hnb⟩)))
      left_inv := fun ⟨j_int, j_in⟩ => by
        apply Prod.ext
        · funext e
          simp [e.2]
        · funext k m
          let b := R.boundaryEquiv.symm (.inl ⟨k, m⟩)
          have h1 : R.boundaryEquiv b = .inl ⟨k, m⟩ := Equiv.apply_symm_apply _ _
          dsimp only
          simp only [show R.core.boundary (R.boundaryEquiv.symm (.inl ⟨k, m⟩)).1 from b.2,
            ↓reduceDIte]
          split
          next k' m' heq =>
            have hpair : (⟨k', m'⟩ : Σ k, A.inModes k) = ⟨k, m⟩ := Sum.inl.inj (heq.symm.trans h1)
            cases hpair
            simp
          next m' heq =>
            rw [h1] at heq; cases heq
      right_inv := fun j => by
        funext e
        dsimp only
        split_ifs with hbd
        · split
          next k m heq =>
            have hb : R.boundaryEquiv.symm (.inl ⟨k, m⟩) = ⟨e.1, hbd⟩ := by
              rw [← heq, Equiv.symm_apply_apply]
            generalize_proofs hp1 hp2 hp3
            have hcast :
                cast hp1 (cast hp2 (R.idxEquiv (R.boundaryEquiv.symm (.inl ⟨k, m⟩))
                  (j ⟨(R.boundaryEquiv.symm (.inl ⟨k, m⟩)).1, hp3⟩))) =
                R.idxEquiv ⟨e.1, hbd⟩ (j e) := by
              revert hp1 hp2 hp3
              rw [hb]
              intro hp1 hp2 hp3
              rw [cast_cast]
              rfl
            rw [hcast]
            exact (R.idxEquiv ⟨e.1, hbd⟩).symm_apply_apply (j e)
          next m heq => exact False.elim (e.2 ⟨hbd, m, heq⟩)
        · rfl }
  let i_out : Position D.BoundaryMode (fun e => D.idx e.1) := fun e =>
    let b : R.core.BoundaryMode := ⟨e.1, e.2.1⟩
    let m : A.outModes := R.outModeEquiv e
    (R.idxEquiv b).symm (cast (by
      rw [R.boundaryEquiv_outModeEquiv e, SocketedMap.allIdx_inr]) (j' m))
  change D.value i_out = A.map X j'
  rw [D.value_eq_sum_prod, A.map_apply_eq_sum_hatTensor]
  rw [← Fintype.sum_equiv splitEquiv _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j_in _ => ?_
  have hprod_split : ∀ j_int : Position R.core.InternalMode (fun e => R.core.idx e.1),
      (∏ v : D.V, D.tensor v (fun e => D.combinePos i_out (splitEquiv (j_int, j_in)) e.1)) =
      (∏ u : R.core.V, R.core.tensor u (fun e => R.core.combinePos
        (fun b => (R.idxEquiv b).symm (A.combinePos j_in j' (R.boundaryEquiv b))) j_int e.1)) *
      ∏ k : Fin A.arity, X k (j_in k) := by
    intro j_int
    change ∏ v : R.core.V ⊕ Fin A.arity, _ = _
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun u _ => ?_
      change R.core.tensor u _ = R.core.tensor u _
      congr 1
      funext e
      by_cases hbd : R.core.boundary e.1
      · rw [R.core.combinePos_of_boundary _ _ hbd]
        by_cases hout : D.boundary e.1
        · rw [D.combinePos_of_boundary _ _ hout]
          dsimp only [i_out]
          have hEq : R.boundaryEquiv ⟨e.1, hbd⟩ = .inr (R.outModeEquiv ⟨e.1, hout⟩) :=
            R.boundaryEquiv_outModeEquiv ⟨e.1, hout⟩
          congr 1
          generalize_proofs hp1
          revert hp1
          rw [hEq]
          intro hp1
          rfl
        · rw [D.combinePos_of_not_boundary _ _ hout]
          dsimp only [splitEquiv, Equiv.coe_fn_mk]
          simp only [hbd, ↓reduceDIte]
          split
          next k m heq =>
            congr 1
            generalize_proofs hp1
            revert hp1
            rw [heq]
            intro hp1
            rfl
          next m heq => exact False.elim (hout ⟨hbd, m, heq⟩)
      · have hout : ¬ D.boundary e.1 := fun ⟨hb', _⟩ => hbd hb'
        rw [D.combinePos_of_not_boundary _ _ hout, R.core.combinePos_of_not_boundary _ _ hbd]
        dsimp only [splitEquiv, Equiv.coe_fn_mk]
        simp only [hbd, ↓reduceDIte]
        rfl
    · refine Finset.prod_congr rfl fun k _ => ?_
      change X k _ = X k _
      congr 1
      funext m
      let b := R.boundaryEquiv.symm (.inl ⟨k, m⟩)
      have h1 : R.boundaryEquiv b = .inl ⟨k, m⟩ := Equiv.apply_symm_apply _ _
      have hnb : ¬ D.boundary b.1 := fun ⟨hb', m', hm'⟩ => by
        have h2 : R.boundaryEquiv b = .inr m' := hm'
        rw [h1] at h2; cases h2
      have hcomb_b : D.combinePos i_out (splitEquiv (j_int, j_in)) b.1 =
          splitEquiv (j_int, j_in) ⟨b.1, hnb⟩ :=
        D.combinePos_of_not_boundary i_out (splitEquiv (j_int, j_in)) hnb
      dsimp only
      rw [hcomb_b]
      have hval : splitEquiv (j_int, j_in) ⟨b.1, hnb⟩ =
          (R.idxEquiv b).symm (cast (by rw [h1, SocketedMap.allIdx_inl]) (j_in k m)) := by
        dsimp only [splitEquiv, Equiv.coe_fn_mk]
        simp only [b.2, ↓reduceDIte]
        split
        next k' m' heq =>
          have hpair : (⟨k', m'⟩ : Σ k, A.inModes k) = ⟨k, m⟩ := Sum.inl.inj (heq.symm.trans h1)
          cases hpair
          rfl
        next m' heq =>
          rw [h1] at heq; cases heq
      change cast _ (R.idxEquiv b (splitEquiv (j_int, j_in) ⟨b.1, hnb⟩)) = j_in k m
      rw [hval, (R.idxEquiv b).apply_symm_apply, cast_cast]
      rfl
  simp_rw [hprod_split, ← Finset.sum_mul, ← R.core.value_eq_sum_prod, R.value_eq]

end Papers.toc_v018a016
