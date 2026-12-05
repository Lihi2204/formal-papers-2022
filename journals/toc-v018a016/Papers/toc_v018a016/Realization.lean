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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.toc_v018a016.NetworkDefs
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Realizations, Socket-Trees, Socket-Width, and Hypergraph Branchwidth

This module builds on `Papers.toc_v018a016.Defs` to formalize:

* **Realizations `Realization A` and map cost `c(A)`** (§4.5), together with zero-padded /
  reshaped realizations `PaddedRealization A` (§5.2–§5.7).
* **Socket-trees `SocketTree`, flattening cut matrices `socketCutMatrix`, and socket-width `w(A)`**
  (§6).
* **Hypergraph branch decompositions and branchwidth `hypergraphBranchwidth`** (§2.3).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open Cslib.Circuits.Frontier.Carving
open scoped HyperTensorNetwork SocketedMap

/-! ### Section 4.5: Realizations and cost of a multilinear map -/

/-- A tensor network realization `D ∈ 𝒟(A)` of a socketed multilinear map `A` (§4.5):
a core nondegenerate tensor network `D^*` with `B(D^*) ≃ A.AllModes` and `T(D^*) = \hat{T}(A)`.
Attaching input tensors `X^{(1)}, ..., X^{(ℓ)}` to the `ℓ` input sockets produces the network `D`
evaluating `A(X^{(1)}, ..., X^{(ℓ)})`. -/
structure Realization {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) where
  /-- The underlying tensor network `D^*` representing `\hat{T}(A)`. -/
  core : HyperTensorNetwork.{u} F
  /-- Bijection between boundary modes of `D^*` and all fine-grained modes of `A`. -/
  boundaryEquiv : core.BoundaryMode ≃ A.AllModes
  /-- Bijection between index sets on boundary modes. -/
  idxEquiv : ∀ e : core.BoundaryMode, core.idx e.1 ≃ A.allIdx (boundaryEquiv e)
  /-- `T(D^*) = \hat{T}(A)` under the boundary and index bijections. -/
  value_eq : ∀ x : Position A.AllModes A.allIdx,
    core.value (fun e => (idxEquiv e).symm (x (boundaryEquiv e))) = A.hatTensor x

namespace Realization

variable {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}

/-- Whether a mode `e : R.core.E` belongs to the `k`-th input socket of `A`. -/
@[expose] def isInputMode (R : Realization A) (k : Fin A.arity) (e : R.core.E) : Prop :=
  ∃ h : R.core.boundary e, ∃ m : A.inModes k, R.boundaryEquiv ⟨e, h⟩ = .inl ⟨k, m⟩

/-- Characterization of `isInputMode`. -/
theorem isInputMode_iff (R : Realization A) (k : Fin A.arity) (e : R.core.E) :
    R.isInputMode k e ↔
      ∃ h : R.core.boundary e, ∃ m : A.inModes k, R.boundaryEquiv ⟨e, h⟩ = .inl ⟨k, m⟩ := Iff.rfl

/-- Decidability of `isInputMode`. -/
noncomputable scoped instance instDecIsInputMode (R : Realization A) (k : Fin A.arity) :
    DecidablePred (R.isInputMode k) :=
  fun _ => Classical.propDecidable _

/-- Whether a mode `e : R.core.E` belongs to the output socket `E'` of `A`. -/
@[expose] def isOutputMode (R : Realization A) (e : R.core.E) : Prop :=
  ∃ h : R.core.boundary e, ∃ m : A.outModes, R.boundaryEquiv ⟨e, h⟩ = .inr m

/-- Characterization of `isOutputMode`. -/
theorem isOutputMode_iff (R : Realization A) (e : R.core.E) :
    R.isOutputMode e ↔
      ∃ h : R.core.boundary e, ∃ m : A.outModes, R.boundaryEquiv ⟨e, h⟩ = .inr m := Iff.rfl

/-- Decidability of `isOutputMode`. -/
noncomputable scoped instance instDecIsOutputMode (R : Realization A) :
    DecidablePred R.isOutputMode :=
  fun _ => Classical.propDecidable _

/-- Forward injection from `A.inModes k` to `{e : R.core.E // R.isInputMode k e}`. -/
private noncomputable def inModeEquivSymm (R : Realization A) (k : Fin A.arity) :
    A.inModes k → {e : R.core.E // R.isInputMode k e} :=
  fun m =>
    let b := R.boundaryEquiv.symm (.inl ⟨k, m⟩)
    ⟨b.1, b.2, m, by rw [Subtype.coe_eta, Equiv.apply_symm_apply]⟩

private theorem inModeEquivSymm_bijective (R : Realization A) (k : Fin A.arity) :
    Function.Bijective (R.inModeEquivSymm k) := by
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ h
    have hval : (R.boundaryEquiv.symm (.inl ⟨k, m₁⟩)).1 =
        (R.boundaryEquiv.symm (.inl ⟨k, m₂⟩)).1 :=
      congrArg (Subtype.val (p := R.isInputMode k)) h
    have hb : R.boundaryEquiv.symm (.inl ⟨k, m₁⟩) = R.boundaryEquiv.symm (.inl ⟨k, m₂⟩) :=
      Subtype.ext hval
    have hsig : (⟨k, m₁⟩ : Σ j, A.inModes j) = ⟨k, m₂⟩ :=
      Sum.inl.inj (R.boundaryEquiv.symm.injective hb)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  · rintro ⟨e, h, m, hm⟩
    refine ⟨m, Subtype.ext ?_⟩
    have hb : R.boundaryEquiv.symm (.inl ⟨k, m⟩) = ⟨e, h⟩ := by
      rw [← hm, Equiv.symm_apply_apply]
    exact congrArg (Subtype.val (p := R.core.boundary)) hb

/-- Equivalence between modes of `R.core` in input socket `k` and `A.inModes k`. -/
noncomputable def inModeEquiv (R : Realization A) (k : Fin A.arity) :
    {e : R.core.E // R.isInputMode k e} ≃ A.inModes k :=
  (Equiv.ofBijective (R.inModeEquivSymm k) (R.inModeEquivSymm_bijective k)).symm

/-- Forward injection from `A.outModes` to `{e : R.core.E // R.isOutputMode e}`. -/
private noncomputable def outModeEquivSymm (R : Realization A) :
    A.outModes → {e : R.core.E // R.isOutputMode e} :=
  fun m =>
    let b := R.boundaryEquiv.symm (.inr m)
    ⟨b.1, b.2, m, by rw [Subtype.coe_eta, Equiv.apply_symm_apply]⟩

private theorem outModeEquivSymm_bijective (R : Realization A) :
    Function.Bijective R.outModeEquivSymm := by
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ h
    have hval : (R.boundaryEquiv.symm (.inr m₁)).1 = (R.boundaryEquiv.symm (.inr m₂)).1 :=
      congrArg (Subtype.val (p := R.isOutputMode)) h
    have hb : R.boundaryEquiv.symm (.inr m₁) = R.boundaryEquiv.symm (.inr m₂) :=
      Subtype.ext hval
    exact Sum.inr.inj (R.boundaryEquiv.symm.injective hb)
  · rintro ⟨e, h, m, hm⟩
    refine ⟨m, Subtype.ext ?_⟩
    have hb : R.boundaryEquiv.symm (.inr m) = ⟨e, h⟩ := by
      rw [← hm, Equiv.symm_apply_apply]
    exact congrArg (Subtype.val (p := R.core.boundary)) hb

/-- Equivalence between output modes of `R.core` and `A.outModes`. -/
noncomputable def outModeEquiv (R : Realization A) :
    {e : R.core.E // R.isOutputMode e} ≃ A.outModes :=
  (Equiv.ofBijective R.outModeEquivSymm R.outModeEquivSymm_bijective).symm

/-- `R.boundaryEquiv` maps every output mode `e` to `.inr (R.outModeEquiv e)`. -/
theorem boundaryEquiv_outModeEquiv (R : Realization A)
    (e : {e : R.core.E // R.isOutputMode e}) :
    R.boundaryEquiv ⟨e.1, e.2.1⟩ = .inr (R.outModeEquiv e) := by
  have heq : R.outModeEquivSymm (R.outModeEquiv e) = e :=
    (Equiv.ofBijective R.outModeEquivSymm R.outModeEquivSymm_bijective).apply_symm_apply e
  have hb : (⟨e.1, e.2.1⟩ : R.core.BoundaryMode) =
      R.boundaryEquiv.symm (.inr (R.outModeEquiv e)) :=
    Subtype.ext (congrArg Subtype.val heq).symm
  rw [hb, Equiv.apply_symm_apply]

/-- `R.boundaryEquiv` maps every input mode `e` of socket `k` to `.inl ⟨k, R.inModeEquiv k e⟩`. -/
theorem boundaryEquiv_inModeEquiv (R : Realization A) (k : Fin A.arity)
    (e : {e : R.core.E // R.isInputMode k e}) :
    R.boundaryEquiv ⟨e.1, e.2.1⟩ = .inl ⟨k, R.inModeEquiv k e⟩ := by
  have heq : R.inModeEquivSymm k (R.inModeEquiv k e) = e :=
    (Equiv.ofBijective (R.inModeEquivSymm k) (R.inModeEquivSymm_bijective k)).apply_symm_apply e
  have hb : (⟨e.1, e.2.1⟩ : R.core.BoundaryMode) =
      R.boundaryEquiv.symm (.inl ⟨k, R.inModeEquiv k e⟩) :=
    Subtype.ext (congrArg Subtype.val heq).symm
  rw [hb, Equiv.apply_symm_apply]

/-- The network `D` obtained by attaching input tensors `X` at the `ℓ` socket vertices
`Sum.inr k` to `R.core` and keeping only `A.outModes` as boundary (§4.5). -/
@[expose] noncomputable def attach (R : Realization A)
    (X : ∀ k : Fin A.arity, ModeTensor F (A.inModes k) (A.inIdx k)) :
    HyperTensorNetwork.{u} F := by
  classical
  exact
    { V := R.core.V ⊕ Fin A.arity
      E := R.core.E
      fintypeV := inferInstance
      decEqV := inferInstance
      fintypeE := R.core.fintypeE
      decEqE := R.core.decEqE
      inc := fun v e =>
        match v with
        | .inl u => R.core.inc u e
        | .inr k => R.isInputMode k e
      decInc := fun _ _ => Classical.propDecidable _
      boundary := R.isOutputMode
      decBoundary := fun _ => Classical.propDecidable _
      nondeg := fun e => let ⟨v, hv⟩ := R.core.nondeg e; ⟨.inl v, hv⟩
      idx := R.core.idx
      fintypeIdx := R.core.fintypeIdx
      decEqIdx := R.core.decEqIdx
      nonemptyIdx := R.core.nonemptyIdx
      tensor := fun v x =>
        match v with
        | .inl u => R.core.tensor u x
        | .inr k =>
          X k fun m =>
            let b := R.boundaryEquiv.symm (.inl ⟨k, m⟩)
            cast (by
              have : R.boundaryEquiv b = .inl ⟨k, m⟩ := Equiv.apply_symm_apply _ _
              rw [this, SocketedMap.allIdx_inl])
              (R.idxEquiv b (x ⟨b.1, b.2, m, by simp [b]⟩)) }

/-- The cost of a realization `R` is `c(R.attach 0)` (independent of the input tensors `X`). -/
@[expose] noncomputable def cost (R : Realization A) : ℕ :=
  (R.attach 0).netCost

/-- Every socketed multilinear map admits the trivial 1-vertex core realization. -/
@[expose] def trivial (A : SocketedMap.{u} F) : Realization A where
  core :=
    { V := PUnit
      E := A.AllModes
      fintypeV := inferInstance
      decEqV := inferInstance
      fintypeE := inferInstance
      decEqE := inferInstance
      inc := fun _ _ => True
      decInc := fun _ _ => inferInstance
      boundary := fun _ => True
      decBoundary := fun _ => inferInstance
      nondeg := fun _ => ⟨PUnit.unit, True.intro⟩
      idx := A.allIdx
      fintypeIdx := fun e => A.instFintypeAllIdx e
      decEqIdx := fun e => A.instDecEqAllIdx e
      nonemptyIdx := fun e => A.instNonemptyAllIdx e
      tensor := fun _ x => A.hatTensor (fun e => x ⟨e, True.intro⟩) }
  boundaryEquiv := Equiv.subtypeUnivEquiv fun _ => True.intro
  idxEquiv := fun _ => Equiv.refl _
  value_eq := fun x => by
    rw [HyperTensorNetwork.value_eq_sum_prod]
    have huniq : Unique (Position {e : A.AllModes // ¬ True} (fun e => A.allIdx e.1)) :=
      { default := fun e => (e.2 True.intro).elim
        uniq := fun f => funext fun e => (e.2 True.intro).elim }
    rw [Fintype.sum_unique]
    simp only [Fintype.prod_unique, HyperTensorNetwork.combinePos_of_boundary]
    rfl

end Realization

/-- The tensor-network cost `c(A) = min_{D ∈ 𝒟(A)} c(D)` of a multilinear map `A` (§4.5). -/
noncomputable def mapCost {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) : ℕ :=
  sInf {c : ℕ | ∃ R : Realization A, R.cost = c}

/-- `mapCost A` is attained by some realization `R : Realization A`. -/
theorem exists_minCost_realization {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) :
    ∃ R : Realization A, R.cost = mapCost A :=
  Nat.sInf_mem (s := {c : ℕ | ∃ R : Realization A, R.cost = c})
    ⟨(Realization.trivial A).cost, Realization.trivial A, rfl⟩

/-- Upper bound on `mapCost A` from any realization. -/
theorem mapCost_le_of_realization {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) : mapCost A ≤ R.cost :=
  Nat.sInf_le ⟨R, rfl⟩

/-- A zero-padded / reshaped tensor network realization of `A` (as used in §5.2–§5.7):
a realization `R` of a socketed map `Ã` of the same arity, together with injections from each input
and output position space of `A` into that of `Ã`, such that `T(A)` is the coordinate restriction
of `T(Ã)` along these injections (equivalently, feeding zero-padded inputs into `R` computes `A`).
-/
structure PaddedRealization {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) where
  /-- The padded/reshaped target socketed map `Ã`. -/
  padded : SocketedMap.{u} F
  /-- Same arity `ℓ`. -/
  arity_eq : padded.arity = A.arity
  /-- Realization of `Ã`. -/
  real : Realization padded
  /-- Injection of each input socket's position space into the padded input socket. -/
  inEmbed : ∀ k : Fin A.arity,
    Position (A.inModes k) (A.inIdx k) ↪
      Position (padded.inModes (k.cast arity_eq.symm)) (padded.inIdx (k.cast arity_eq.symm))
  /-- Injection of the output socket's position space into the padded output socket. -/
  outEmbed : Position A.outModes A.outIdx ↪ Position padded.outModes padded.outIdx
  /-- Exact coordinate restriction: `\hat{T}(Ã)` restricts to `\hat{T}(A)` on embedded positions. -/
  hatTensor_eq :
    ∀ (j : ∀ k : Fin A.arity, Position (A.inModes k) (A.inIdx k))
      (j' : Position A.outModes A.outIdx),
      padded.hatTensor (padded.combinePos
        (fun k => inEmbed (k.cast arity_eq) (j (k.cast arity_eq)) |> fun p =>
          cast (by simp) p)
        (outEmbed j')) =
      A.hatTensor (A.combinePos j j')

/-- Every exact realization is a padded realization (with identity embeddings). -/
def Realization.toPadded {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) : PaddedRealization A where
  padded := A
  arity_eq := rfl
  real := R
  inEmbed _ := Function.Embedding.refl _
  outEmbed := Function.Embedding.refl _
  hatTensor_eq _ _ := rfl

/-! ### Section 6: Socket-trees and socket-width -/

/-- A socket-tree `𝒯_S` over a finite set of sockets `α` (§6): an unrooted tree whose leaves
(vertices of degree `≤ 1`) are in bijection with `α` and whose every internal vertex has degree
exactly `3` (when `|α| ≥ 2`). -/
structure SocketTree (α : Type*) (ι : Type*) extends SubcubicLeafTree α ι where
  /-- Every non-leaf vertex has degree exactly `3`. -/
  internal_deg_three : ∀ t : ι, 1 < (tree.neighborSet t).ncard →
    (tree.neighborSet t).ncard = 3

namespace SocketTree

variable {α ι κ : Type*}

private theorem ncard_neighborSet_comap_symm {α ι κ : Type*} (T : SocketTree α ι)
    (e : ι ≃ κ) (k : κ) :
    ((T.tree.comap e.symm).neighborSet k).ncard = (T.tree.neighborSet (e.symm k)).ncard := by
  have h : (T.tree.comap e.symm).neighborSet k = e '' T.tree.neighborSet (e.symm k) := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
    exact ⟨fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  rw [h, Set.ncard_image_of_injective _ e.injective]

/-- Transport a `SocketTree` along an equivalence of vertex types. -/
def reindex (T : SocketTree α ι) (e : ι ≃ κ) : SocketTree α κ where
  tree := T.tree.comap e.symm
  isTree := (SimpleGraph.Iso.comap e.symm T.tree).symm.isTree_iff.1 T.isTree
  degree_le_three k := (T.ncard_neighborSet_comap_symm e k).trans_le (T.degree_le_three _)
  leaf := T.leaf.trans
    { toFun := fun t => ⟨e t.1, by
        rw [T.ncard_neighborSet_comap_symm, e.symm_apply_apply]; exact t.2⟩
      invFun := fun k => ⟨e.symm k.1, by
        rw [← T.ncard_neighborSet_comap_symm]; exact k.2⟩
      left_inv := fun t => Subtype.ext (e.symm_apply_apply t.1)
      right_inv := fun k => Subtype.ext (e.apply_symm_apply k.1) }
  internal_deg_three k hk := by
    rw [T.ncard_neighborSet_comap_symm] at hk ⊢
    exact T.internal_deg_three (e.symm k) hk

/-- Adjacency in a reindexed `SocketTree`. -/
theorem reindex_adj (T : SocketTree α ι) (e : ι ≃ κ) (u v : κ) :
    (T.reindex e).tree.Adj u v ↔ T.tree.Adj (e.symm u) (e.symm v) := by
  rw [reindex]; exact Iff.rfl

/-- The subset of `α` on the `u`-side of `(u, v)` in a `SocketTree` (locally exposed). -/
@[expose] def cutSet (T : SocketTree α ι) (u v : ι) : Set α :=
  {a : α | (T.leaf a).1 ∈ T.isTree.treeSide u v}

/-- Membership characterization for `SocketTree.cutSet`. -/
theorem mem_cutSet_iff (T : SocketTree α ι) (u v : ι) (a : α) :
    a ∈ T.cutSet u v ↔ (T.leaf a).1 ∈ T.isTree.treeSide u v := Iff.rfl

/-- Reversing an edge of `T.tree` complements the induced cut set. -/
theorem cutSet_compl_of_adj (T : SocketTree α ι) {u v : ι} (huv : T.tree.Adj u v) :
    T.cutSet v u = (T.cutSet u v)ᶜ := by
  ext a
  simp [cutSet, T.isTree.treeSide_compl_of_adj huv]

/-- Width of a `SocketTree` with respect to any cut cost `cost : Set α → ℕ`. -/
noncomputable def costWidth (T : SocketTree α ι) [Fintype ι] (cost : Set α → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : ι × ι => T.tree.Adj p.1 p.2).sup fun p =>
    cost (T.cutSet p.1 p.2)

/-- Upper-bound characterization of `SocketTree.costWidth`. -/
theorem costWidth_le_iff (T : SocketTree α ι) [Fintype ι] {cost : Set α → ℕ} {k : ℕ} :
    T.costWidth cost ≤ k ↔ ∀ u v, T.tree.Adj u v → cost (T.cutSet u v) ≤ k := by
  classical
  rw [costWidth, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

/-- Every edge cut cost is bounded above by `SocketTree.costWidth`. -/
theorem cost_cutSet_le (T : SocketTree α ι) [Fintype ι] (cost : Set α → ℕ)
    {u v : ι} (huv : T.tree.Adj u v) :
    cost (T.cutSet u v) ≤ T.costWidth cost :=
  (T.costWidth_le_iff.mp le_rfl) u v huv

/-- Cut sets of a reindexed `SocketTree` match those of the original tree. -/
theorem cutSet_reindex (T : SocketTree α ι) (e : ι ≃ κ) (u v : κ) :
    (T.reindex e).cutSet u v = T.cutSet (e.symm u) (e.symm v) := by
  have hlen : ∀ w x : ι,
      ((T.reindex e).isTree.pathTo (e w) (e x)).length = (T.isTree.pathTo w x).length := by
    intro w x
    let iso : T.tree ≃g (T.reindex e).tree := (SimpleGraph.Iso.comap e.symm T.tree).symm
    let q : (T.reindex e).tree.Walk (iso.toHom x) (iso.toHom w) :=
      (T.isTree.pathTo w x).map iso.toHom
    have hnd : q.support.Nodup := by
      change ((T.isTree.pathTo w x).map iso.toHom).support.Nodup
      rw [SimpleGraph.Walk.support_map]
      exact (T.isTree.isPath_pathTo w x).support_nodup.map iso.injective
    have heq : q = (T.reindex e).isTree.pathTo (iso.toHom w) (iso.toHom x) :=
      (T.reindex e).isTree.eq_pathTo (iso.toHom w) (SimpleGraph.Walk.IsPath.mk' hnd)
    change ((T.reindex e).isTree.pathTo (iso.toHom w) (iso.toHom x)).length = _
    rw [← heq, SimpleGraph.Walk.length_map]
  ext a
  have hleaf : ((T.reindex e).leaf a).1 = e (T.leaf a).1 := rfl
  simp only [cutSet, SimpleGraph.IsTree.treeSide, Set.mem_ofPred_eq]
  rw [hleaf]
  conv_lhs => rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]
  rw [hlen (T.leaf a).1 (e.symm u), hlen (T.leaf a).1 (e.symm v)]

end SocketTree

/-- Flattening matrix `M(A, S)` of `T(A)` with rows indexed by sockets in `S` and columns indexed by
sockets in `Sᶜ`. -/
noncomputable def socketCutMatrix {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F)
    (S : Set A.Socket) :
    Matrix (∀ s : {s : A.Socket // s ∈ S}, A.socketPos s.1)
      (∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1) F := by
  classical
  exact Matrix.of fun r c =>
    A.coarseTensor fun s =>
      if h : s ∈ S then r ⟨s, h⟩ else c ⟨s, h⟩

/-- Evaluation of `socketCutMatrix` on a row-column pair. -/
theorem socketCutMatrix_apply {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F)
    (S : Set A.Socket)
    (r : ∀ s : {s : A.Socket // s ∈ S}, A.socketPos s.1)
    (c : ∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1) :
    socketCutMatrix A S r c =
      A.coarseTensor (fun s => by classical exact if h : s ∈ S then r ⟨s, h⟩ else c ⟨s, h⟩) := by
  rw [socketCutMatrix]; rfl

/-- Rank of the flattening matrix `M(A, S)` across a bipartition `(S, Sᶜ)` of sockets. -/
@[expose] noncomputable def socketCutRank {F : Type*} [Field F] (A : SocketedMap.{u} F)
    (S : Set A.Socket) : ℕ := by
  classical
  exact (socketCutMatrix A S).rank

/-- Characterization of `socketCutRank` as the matrix rank of `socketCutMatrix`. -/
theorem socketCutRank_eq_rank {F : Type*} [Field F] (A : SocketedMap.{u} F)
    (S : Set A.Socket) [Fintype (∀ s : {s : A.Socket // s ∉ S}, A.socketPos s.1)] :
    socketCutRank A S = (socketCutMatrix A S).rank := by
  unfold socketCutRank
  congr!

/-- Width `w(𝒯_S)` of a socket-tree `𝒯_S` for a multilinear map `A` (§6). -/
@[expose] noncomputable def socketTreeWidth {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (A : SocketedMap.{u} F) (T : SocketTree A.Socket ι) : ℕ :=
  T.costWidth (socketCutRank A)

/-- Socket-width `w(A) = min_{𝒯_S ∈ 𝒮(A)} w(𝒯_S)` of a multilinear map `A` (§6). -/
noncomputable def socketWidth {F : Type*} [Field F] (A : SocketedMap.{u} F) : ℕ :=
  sInf {w : ℕ | ∃ (n : ℕ) (T : SocketTree A.Socket (Fin n)), socketTreeWidth A T = w}

/-- Infimum characterization of `socketWidth`. -/
theorem socketWidth_eq_sInf {F : Type*} [Field F] (A : SocketedMap.{u} F) :
    socketWidth A =
      sInf {w : ℕ | ∃ (n : ℕ) (T : SocketTree A.Socket (Fin n)), socketTreeWidth A T = w} := by
  rw [socketWidth]

/-! ### Section 2.3: Hypergraph branch decompositions and branchwidth -/

/-- The set of vertices of a `k`-uniform hypergraph `P` covered by a subset `S` of its edges. -/
@[expose] def edgeSideVertices {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (S : Set {e : Finset V // e ∈ P.edges}) : Set V :=
  {v : V | ∃ e ∈ S, v ∈ e.1}

/-- Membership characterization for `edgeSideVertices`. -/
theorem mem_edgeSideVertices_iff {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (S : Set {e : Finset V // e ∈ P.edges}) (v : V) :
    v ∈ edgeSideVertices P S ↔ ∃ e ∈ S, v ∈ e.1 := Iff.rfl

/-- Vertices covered by a singleton hyperedge `{e}` equal `(e.1 : Set V)`. -/
@[simp]
theorem edgeSideVertices_singleton {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (e : {e : Finset V // e ∈ P.edges}) :
    edgeSideVertices P {e} = (e.1 : Set V) := by
  ext v
  simp [edgeSideVertices]

/-- The middle set (boundary) of an edge cut `(S, Sᶜ)` in a uniform hypergraph `P`:
vertices incident to at least one edge in `S` and at least one edge in `Sᶜ`. -/
@[expose] def hyperMiddleSet {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (S : Set {e : Finset V // e ∈ P.edges}) : Set V :=
  edgeSideVertices P S ∩ edgeSideVertices P Sᶜ

/-- Intersection characterization of `hyperMiddleSet`. -/
theorem hyperMiddleSet_eq_inter {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (S : Set {e : Finset V // e ∈ P.edges}) :
    hyperMiddleSet P S = edgeSideVertices P S ∩ edgeSideVertices P Sᶜ := rfl

/-- The middle set of the full edge set `Set.univ` is empty. -/
@[simp]
theorem hyperMiddleSet_univ {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V) :
    hyperMiddleSet P Set.univ = ∅ := by
  ext v
  simp [hyperMiddleSet, edgeSideVertices]

/-- Middle set is symmetric under complementation. -/
@[simp]
theorem hyperMiddleSet_compl {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (S : Set {e : Finset V // e ∈ P.edges}) :
    hyperMiddleSet P Sᶜ = hyperMiddleSet P S := by
  ext v
  simp [hyperMiddleSet, and_comm]

/-- A branch decomposition of a `k`-uniform hypergraph `P` is a socket-tree whose leaves are in
bijection with the hyperedges of `P` (§2.3). -/
abbrev HypergraphBranchDecomp {k : ℕ} {V : Type*} (P : TauCeti.UniformHypergraph k V)
    (ι : Type*) :=
  SocketTree {e : Finset V // e ∈ P.edges} ι

/-- Width of a hypergraph branch decomposition. -/
@[expose] noncomputable def hyperBranchDecompWidth {k : ℕ} {V : Type*} {ι : Type*} [Fintype ι]
    (P : TauCeti.UniformHypergraph k V) (D : HypergraphBranchDecomp P ι) : ℕ :=
  D.costWidth fun S => (hyperMiddleSet P S).ncard

/-- Branchwidth `bw(P)` of a `k`-uniform hypergraph `P` (§2.3; `0` when `|E(P)| ≤ 1`). -/
noncomputable def hypergraphBranchwidth {k : ℕ} {V : Type*}
    (P : TauCeti.UniformHypergraph k V) : ℕ :=
  sInf {w : ℕ | ∃ (n : ℕ) (D : HypergraphBranchDecomp P (Fin n)),
    hyperBranchDecompWidth P D = w}

/-- Infimum characterization of `hypergraphBranchwidth`. -/
theorem hypergraphBranchwidth_eq_sInf {k : ℕ} {V : Type*}
    (P : TauCeti.UniformHypergraph k V) :
    hypergraphBranchwidth P =
      sInf {w : ℕ | ∃ (n : ℕ) (D : HypergraphBranchDecomp P (Fin n)),
        hyperBranchDecompWidth P D = w} := by
  rw [hypergraphBranchwidth]

end Papers.toc_v018a016
