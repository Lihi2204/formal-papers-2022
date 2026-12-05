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

public import Papers.toc_v018a016.Submultiplicativity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat

/-!
# Low-Rank Kronecker-Power Submultiplicativity (Corollary 5.2)

This module proves Corollary 5.2 of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Tensor rank (`SocketedMap.HasTensorRankLe`, `SocketedMap.tensorRank`)** and maximum socket
  volume `SocketedMap.maxSocketVolume`.
* **Corollary 5.2 (`mapCost_kronPow_le_of_hasTensorRankLe`, `mapCost_kronPow_le_rank`)**: for any
  multilinear map `A` with `1 ≤ r = rk T(A)` and maximum socket volume `m`,
  `c(A^{\otimes k}) ≤ max(r, m)^k * min(r, m)` for all `k ≥ 1`.
* **Positivity & boundary witness (`one_le_mapCost`, `corollary_5_2_counterexample_zero`)**:
  every multilinear map has `1 ≤ c(A)`, and the zero map (`r = 0`) strictly violates the unguarded
  bound `max(r, m)^k * min(r, m) = 0`.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-- A rank-`r` CP decomposition of the coarse tensor `T(A)` as a sum of `r` outer products across
the sockets of `A` (§2.2 / §5.1). -/
def SocketedMap.HasTensorRankLe {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) (r : ℕ) :
    Prop :=
  ∃ f : Fin r → ∀ s : A.Socket, A.socketPos s → F,
    ∀ y : ∀ s : A.Socket, A.socketPos s,
      A.coarseTensor y = ∑ i : Fin r, ∏ s : A.Socket, f i s (y s)

/-- The tensor rank `rk T(A)` of a socketed multilinear map `A` (§2.2 / §5.1). -/
noncomputable def SocketedMap.tensorRank {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) : ℕ :=
  sInf {r : ℕ | A.HasTensorRankLe r}

/-- Maximum socket volume `m = max_s |J(E_s)|` of `A` (Corollary 5.2). -/
noncomputable def SocketedMap.maxSocketVolume {F : Type*} [CommSemiring F]
    (A : SocketedMap.{u} F) : ℕ := by
  classical
  exact Finset.univ.sup fun s : A.Socket => Fintype.card (A.socketPos s)

/-- Every socketed multilinear map has a finite tensor rank (at most `∏_s |J(E_s)|`). -/
theorem SocketedMap.exists_hasTensorRankLe {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) :
    ∃ r : ℕ, A.HasTensorRankLe r := by
  classical
  let P := ∀ s : A.Socket, A.socketPos s
  let eP := Fintype.equivFin P
  let s₀ : A.Socket := A.socketIn ⟨0, A.arity_pos⟩
  refine ⟨Fintype.card P, fun i s x =>
    let y₀ := eP.symm i
    if s = s₀ then
      if x = y₀ s then A.coarseTensor y₀ else 0
    else
      if x = y₀ s then 1 else 0, fun y => ?_⟩
  rw [Finset.sum_eq_single (eP y)]
  · have hprod : (∏ s : A.Socket,
        (if s = s₀ then if y s = eP.symm (eP y) s then A.coarseTensor (eP.symm (eP y)) else 0
         else if y s = eP.symm (eP y) s then 1 else 0)) = A.coarseTensor y := by
      rw [Equiv.symm_apply_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hrest : (∏ s ∈ Finset.univ.erase s₀,
          (if s = s₀ then if y s = y s then A.coarseTensor y else 0
           else if y s = y s then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun s hs => by simp [(Finset.mem_erase.mp hs).1]
      simp
    exact hprod.symm
  · intro i _ hi
    have hne : y ≠ eP.symm i := fun h => hi (eP.symm.injective (by simpa using h.symm))
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    dsimp only; split_ifs <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `A.tensorRank` is attained by some CP decomposition. -/
theorem SocketedMap.hasTensorRankLe_tensorRank {F : Type*} [CommSemiring F]
    (A : SocketedMap.{u} F) : A.HasTensorRankLe A.tensorRank :=
  Nat.sInf_mem (s := {r : ℕ | A.HasTensorRankLe r}) A.exists_hasTensorRankLe

/-- Star-network realization and execution tree for any rank-`r` decomposition with `1 ≤ r`
(the construction of Corollary 5.2). -/
theorem mapCost_kronPow_le_of_hasTensorRankLe {F : Type*} [CommSemiring F]
    {A : SocketedMap.{u} F} {r : ℕ} (hr : 1 ≤ r) (hdecomp : A.HasTensorRankLe r)
    (k : ℕ) (hk : 0 < k) :
    mapCost (A.kronPow k hk) ≤
      (max r A.maxSocketVolume) ^ k * min r A.maxSocketVolume := by
  classical
  set m := A.maxSocketVolume
  have hm_ge : ∀ s : A.Socket, Fintype.card (A.socketPos s) ≤ m := fun s =>
    Finset.le_sup (f := fun s : A.Socket => Fintype.card (A.socketPos s)) (Finset.mem_univ s)
  have hm_pos : 1 ≤ m := by
    let s₀ : A.Socket := A.socketIn ⟨0, A.arity_pos⟩
    exact le_trans (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (A.instNonemptySocketPos s₀)))
      (hm_ge s₀)
  have hmax_mul_min : max r m * min r m = r * m := by
    by_cases h : r ≤ m
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · push Not at h
      rw [max_eq_left h.le, min_eq_right h.le]
  by_cases h1sock : Fintype.card A.Socket = 1
  · have hform : IsEmpty A.outModes := by
      by_contra hne_out
      have hcardS : Fintype.card A.Socket = A.arity + 1 := by
        rw [Fintype.card_congr (A.socketEquivOfNotIsForm hne_out), Fintype.card_option,
          Fintype.card_fin]
      have := A.arity_pos
      omega
    have ha1 : A.arity = 1 := by
      have hcardS : Fintype.card A.Socket = A.arity := by
        rw [Fintype.card_congr (A.socketEquivOfIsForm hform), Fintype.card_fin]
      omega
    let R := Realization.trivial A
    let v0 : (R.attach 0).V := .inl PUnit.unit
    let s0 : (R.attach 0).V := .inr ⟨0, A.arity_pos⟩
    have hv0_ne_s0 : v0 ≠ s0 := fun h =>
      nomatch (show (Sum.inl PUnit.unit : PUnit ⊕ Fin A.arity) = Sum.inr ⟨0, A.arity_pos⟩ from h)
    have hR_ll : (R.attach 0).IsLoopless := by
      intro e ⟨hnb, hcard1⟩
      have hsub : ({v0, s0} : Finset (R.attach 0).V) ⊆
          Finset.univ.filter fun v => (R.attach 0).inc v e := by
        refine Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        cases e with
        | inr mo => exact hform.elim mo
        | inl p =>
          rcases p with ⟨j, mj⟩
          have hj0 : j = ⟨0, A.arity_pos⟩ := Fin.ext (by omega)
          subst hj0
          exact ⟨trivial, mj, rfl⟩
      have hcard1' : (Finset.univ.filter fun v => (R.attach 0).inc v e).card = 1 := by
        convert hcard1
      have h2 := (Finset.card_pair hv0_ne_s0).symm.le.trans (Finset.card_le_card hsub)
      omega
    let t : BinTree (R.attach 0).V := .node (.leaf s0) (.leaf v0)
    have ht : (R.attach 0).IsExecTree t := by
      refine ⟨by simp [t, hv0_ne_s0.symm], ?_⟩
      ext v
      simp only [t, BinTree.leafSet_node, BinTree.leafSet_leaf, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_univ, iff_true]
      cases v with
      | inl u => right; cases u; rfl
      | inr j => left; exact congrArg Sum.inr (Fin.ext (by omega))
    have hvol_all : ∏ e : A.AllModes, Fintype.card (A.allIdx e) ≤ m := by
      rw [← Fintype.card_pi, Fintype.card_congr A.allPosEquivSocketPos]
      obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp h1sock
      have huniq : Unique A.Socket := ⟨⟨s₀⟩, hs₀⟩
      rw [Fintype.card_pi, Fintype.prod_unique]
      exact hm_ge default
    have hcost_t : (R.attach 0).execTreeCost t ≤ m := by
      rw [HyperTensorNetwork.execTreeCost_node, HyperTensorNetwork.execTreeCost_leaf,
        HyperTensorNetwork.execTreeCost_leaf, hR_ll.nodeCost_leaf_leaf,
        HyperTensorNetwork.contractCost_eq_prod]
      have hle_all : ∏ e ∈ (R.attach 0).incidentModes {s0, v0}, Fintype.card ((R.attach 0).idx e) ≤
          ∏ e : (R.attach 0).E, Fintype.card ((R.attach 0).idx e) :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun e _ _ =>
          Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ((R.attach 0).nonemptyIdx e))
      have heq_all : (∏ e : (R.attach 0).E, Fintype.card ((R.attach 0).idx e)) =
          ∏ e : A.AllModes, Fintype.card (A.allIdx e) := rfl
      exact max_le ((hle_all.trans_eq heq_all).trans hvol_all) (by simp)
    have ha_t : (R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t ≤ m :=
      ((R.attach 0).execTreeAmortizedCost_le_execTreeCost
        (fun v => Sum.isRight v = true) t).trans hcost_t
    have hle := mapCost_kronPow_le_amortized R hR_ll t ht k hk
    have hk_eq : k = (k - 1) + 1 := by omega
    calc mapCost (A.kronPow k hk)
        ≤ ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
            (R.attach 0).execTreeCost t := hle
      _ ≤ m ^ (k - 1) * m := Nat.mul_le_mul (Nat.pow_le_pow_left ha_t _) hcost_t
      _ ≤ (max r m) ^ (k - 1) * (r * m) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right r m) _) (Nat.le_mul_of_pos_left m hr)
      _ = (max r m) ^ (k - 1) * (max r m * min r m) := by rw [hmax_mul_min]
      _ = (max r m) ^ k * min r m := by rw [← mul_assoc, ← pow_succ, ← hk_eq]
  · have hge2 : 2 ≤ Fintype.card A.Socket := by
      have hpos : 0 < Fintype.card A.Socket :=
        Fintype.card_pos_iff.mpr ⟨A.socketIn ⟨0, A.arity_pos⟩⟩
      omega
    rcases hdecomp with ⟨f, hf⟩
    let modeSocket : A.AllModes → A.Socket := fun e =>
      match e with
      | .inl ⟨j, _⟩ => A.socketIn j
      | .inr mo =>
        have hnot : ¬ IsEmpty A.outModes := fun h => h.elim mo
        A.socketOut hnot
    let extractSocketPos : ∀ (s : A.Socket),
        ((e : {e : Option A.AllModes // e = none ∨ ∃ e₀, e = some e₀ ∧ modeSocket e₀ = s}) →
          match e.1 with | none => ULift.{u} (Fin r) | some e₀ => A.allIdx e₀) →
        A.socketPos s := fun s x =>
      if h : IsEmpty A.outModes then
        let j : Fin A.arity := A.socketEquivOfIsForm h s
        have hs : s = A.socketIn j := (A.socketIn_socketEquivOfIsForm h s).symm
        cast (congrArg A.socketPos hs.symm) ((A.socketPosInEquiv j).symm fun e₀ =>
          cast rfl
            (x ⟨some (.inl ⟨j, e₀⟩), Or.inr ⟨_, rfl, hs.symm⟩⟩))
      else
        match hopt : A.socketEquivOfNotIsForm h s with
        | some j =>
          have hs : s = A.socketIn j := (A.socketIn_of_socketEquivOfNotIsForm h hopt).symm
          cast (congrArg A.socketPos hs.symm) ((A.socketPosInEquiv j).symm fun e₀ =>
            cast rfl
              (x ⟨some (.inl ⟨j, e₀⟩), Or.inr ⟨_, rfl, hs.symm⟩⟩))
        | none =>
          have hs : s = A.socketOut h := (A.socketOut_of_socketEquivOfNotIsForm h hopt).symm
          cast (congrArg A.socketPos hs.symm) ((A.socketPosOutEquiv h).symm fun e₀ =>
            cast rfl
              (x ⟨some (.inr e₀), Or.inr ⟨_, rfl, hs.symm⟩⟩))
    let coreStar : HyperTensorNetwork.{u} F :=
      { V := ULift.{u} A.Socket
        E := Option A.AllModes
        fintypeV := inferInstance
        decEqV := inferInstance
        fintypeE := inferInstance
        decEqE := inferInstance
        inc := fun v e => e = none ∨ ∃ e₀, e = some e₀ ∧ modeSocket e₀ = v.down
        decInc := fun _ _ => inferInstance
        boundary := fun e => e.isSome
        decBoundary := fun _ => inferInstance
        nondeg := fun e =>
          match e with
          | none => ⟨⟨A.socketIn ⟨0, A.arity_pos⟩⟩, Or.inl rfl⟩
          | some e₀ => ⟨⟨modeSocket e₀⟩, Or.inr ⟨e₀, rfl, rfl⟩⟩
        idx := fun e => match e with | none => ULift.{u} (Fin r) | some e₀ => A.allIdx e₀
        fintypeIdx := fun e => match e with
          | none => inferInstance
          | some e₀ => A.instFintypeAllIdx e₀
        decEqIdx := fun e => match e with
          | none => inferInstance
          | some e₀ => A.instDecEqAllIdx e₀
        nonemptyIdx := fun e => match e with
          | none => ⟨⟨⟨0, hr⟩⟩⟩
          | some e₀ => A.instNonemptyAllIdx e₀
        tensor := fun v x =>
          let i : Fin r := (x ⟨none, Or.inl rfl⟩).down
          f i v.down (extractSocketPos v.down x) }
    let R_star : Realization A :=
      { core := coreStar
        boundaryEquiv :=
          { toFun := fun e => match e with
              | ⟨some e₀, _⟩ => e₀
              | ⟨none, h⟩ => by simp [coreStar] at h
            invFun := fun e₀ => ⟨some e₀, rfl⟩
            left_inv := fun ⟨e, h⟩ => by cases e <;> simp [coreStar] at h ⊢
            right_inv := fun _ => rfl }
        idxEquiv := fun ⟨e, h⟩ => by
          cases e with
          | none => simp [coreStar] at h
          | some e₀ => exact Equiv.refl _
        value_eq := fun x => by
          let _ := coreStar.fintypeE
          let _ := coreStar.decEqE
          let _ := coreStar.fintypeIdx
          let _ := coreStar.decBoundary
          let _ := coreStar.fintypeV
          rw [coreStar.value_eq_sum_prod, ← A.coarseTensor_allPosEquivSocketPos x, hf]
          let intEq : Fin r ≃ Position coreStar.InternalMode (fun e => coreStar.idx e.1) :=
            { toFun := fun i e => by
                rcases e with ⟨e, h⟩
                cases e with
                | none => exact ⟨i⟩
                | some _ => exact False.elim (h rfl)
              invFun := fun j => (j ⟨none, by simp [coreStar]⟩).down
              left_inv := fun _ => rfl
              right_inv := fun j => by
                funext ⟨e, h⟩
                cases e with
                | none => rfl
                | some _ => exact False.elim (h rfl) }
          rw [← Fintype.sum_equiv intEq _ _ fun _ => rfl]
          refine Finset.sum_congr rfl fun i _ => ?_
          let vEq : A.Socket ≃ coreStar.V := Equiv.ulift.symm
          rw [← Fintype.prod_equiv vEq _ _ fun _ => rfl]
          refine Finset.prod_congr rfl fun s _ => ?_
          have htensor_eq : ∀ (v : coreStar.V)
              (y : Position {e : coreStar.E // coreStar.inc v e} (fun e => coreStar.idx e.1)),
              coreStar.tensor v y =
                f (y ⟨none, Or.inl rfl⟩).down v.down (extractSocketPos v.down y) := fun _ _ => rfl
          rw [htensor_eq]
          have hdown : (vEq s).down = s := rfl
          refine congrArg (fun a => f a (vEq s).down _) (by
            rw [coreStar.combinePos_of_not_boundary _ _ (by simp [coreStar])]; rfl) |>.trans
            (congrArg (f i s) ?_)
          dsimp only [extractSocketPos]
          have hcast_in : ∀ (s' : A.Socket) (j : Fin A.arity) (hs : s' = A.socketIn j)
              (g : Position (A.inModes j) (A.inIdx j)),
              (∀ e₀, g e₀ = A.socketPosInEquiv j (A.allPosEquivSocketPos x (A.socketIn j)) e₀) →
              cast (congrArg A.socketPos hs.symm) ((A.socketPosInEquiv j).symm g) =
                A.allPosEquivSocketPos x s' := by
            rintro _ j rfl g hg
            simp only [cast_eq]
            apply (A.socketPosInEquiv j).injective
            rw [Equiv.apply_symm_apply]
            exact funext hg
          have hcast_out : ∀ (h : ¬ IsEmpty A.outModes) (s' : A.Socket) (hs : s' = A.socketOut h)
              (g : Position A.outModes A.outIdx),
              (∀ e₀, g e₀ = A.socketPosOutEquiv h (A.allPosEquivSocketPos x (A.socketOut h)) e₀) →
              cast (congrArg A.socketPos hs.symm) ((A.socketPosOutEquiv h).symm g) =
                A.allPosEquivSocketPos x s' := by
            rintro h _ rfl g hg
            simp only [cast_eq]
            apply (A.socketPosOutEquiv h).injective
            rw [Equiv.apply_symm_apply]
            exact funext hg
          by_cases h : IsEmpty A.outModes
          · simp only [h, ↓reduceDIte]
            refine hcast_in (vEq s).down _ (A.socketIn_socketEquivOfIsForm h (vEq s).down).symm
              _ fun e₀ => ?_
            rw [A.socketPosInEquiv_allPosEquivSocketPos x _ e₀]
            have hb : coreStar.boundary (some (.inl ⟨A.socketEquivOfIsForm h (vEq s).down, e₀⟩)) :=
              rfl
            rw [coreStar.combinePos_of_boundary _ _ hb]
            rfl
          · simp only [h, ↓reduceDIte]
            split
            next j hopt =>
              refine hcast_in (vEq s).down j
                (A.socketIn_of_socketEquivOfNotIsForm h hopt).symm _ fun e₀ => ?_
              rw [A.socketPosInEquiv_allPosEquivSocketPos x j e₀]
              have hb : coreStar.boundary (some (.inl ⟨j, e₀⟩)) := rfl
              rw [coreStar.combinePos_of_boundary _ _ hb]
              rfl
            next hopt =>
              refine hcast_out h (vEq s).down
                (A.socketOut_of_socketEquivOfNotIsForm h hopt).symm _ fun e₀ => ?_
              rw [A.socketPosOutEquiv_allPosEquivSocketPos h x e₀]
              have hb : coreStar.boundary (some (.inr e₀)) := rfl
              rw [coreStar.combinePos_of_boundary _ _ hb]
              rfl }
    have hR_ll : (R_star.attach 0).IsLoopless := by
      intro e ⟨hnb, hcard1⟩
      cases e with
      | none =>
        let nE : (R_star.attach 0).E := none
        let inlV : coreStar.V → (R_star.attach 0).V := Sum.inl
        let fV : coreStar.V ↪ (R_star.attach 0).V := ⟨inlV, Sum.inl_injective⟩
        have hsub : (Finset.univ.map fV) ⊆
            Finset.univ.filter fun v : (R_star.attach 0).V => (R_star.attach 0).inc v nE := by
          intro v hv
          rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_univ] at hc
        have hle1 : Fintype.card coreStar.V ≤ 1 := hc.trans_eq (by convert hcard1)
        have hcardV : Fintype.card coreStar.V = Fintype.card A.Socket := Fintype.card_ulift _
        omega
      | some e₀ =>
        cases e₀ with
        | inr mo => exact hnb ⟨rfl, mo, rfl⟩
        | inl p =>
          rcases p with ⟨j, mj⟩
          let a0 : (R_star.attach 0).V := .inl ⟨A.socketIn j⟩
          let b0 : (R_star.attach 0).V := .inr j
          have hab : a0 ≠ b0 := fun h => nomatch
            (show (Sum.inl ⟨A.socketIn j⟩ : coreStar.V ⊕ Fin A.arity) = Sum.inr j from h)
          have hsub : ({a0, b0} : Finset (R_star.attach 0).V) ⊆
              Finset.univ.filter fun v => (R_star.attach 0).inc v (some (.inl ⟨j, mj⟩)) :=
            Finset.insert_subset
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨_, rfl, rfl⟩⟩)
              (Finset.singleton_subset_iff.mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, mj, rfl⟩))
          have hcard1' :
              (Finset.univ.filter fun v =>
                (R_star.attach 0).inc v (some (.inl ⟨j, mj⟩))).card = 1 := by
            convert hcard1
          have h2 := (Finset.card_pair hab).symm.le.trans (Finset.card_le_card hsub)
          omega
    let D := R_star.attach 0
    let _ := D.fintypeIdx
    let inlD : coreStar.V → D.V := Sum.inl
    let inrD : Fin A.arity → D.V := Sum.inr
    let toED : Option A.AllModes → D.E := id
    let isSock : D.V → Prop := fun v => Sum.isRight v = true
    have hprod_socketIn : ∀ j : Fin A.arity,
        (∏ e ∈ Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketIn j), Fintype.card (D.idx e)) =
          Fintype.card (A.socketPos (A.socketIn j)) := by
      intro j
      rw [Fintype.card_congr (A.socketPosInEquiv j), Fintype.card_pi]
      refine (Finset.prod_bij (fun (m₀ : A.inModes j) _ => toED (some (.inl ⟨j, m₀⟩)))
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, rfl⟩)
        (fun m₁ _ m₂ _ h => by
          have h' := Option.some.inj (show (some (.inl ⟨j, m₁⟩) : Option A.AllModes) =
            some (.inl ⟨j, m₂⟩) from h)
          exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h')).2)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨e₀, rfl, hms⟩
          cases e₀ with
          | inr mo => exact False.elim (A.socketIn_ne_socketOut (fun h => h.elim mo) j hms.symm)
          | inl p =>
            rcases p with ⟨j', m'⟩
            have hj' : j' = j := A.socketIn_injective hms
            subst hj'
            exact ⟨m', Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    have hprod_socketOut : ∀ h : ¬ IsEmpty A.outModes,
        (∏ e ∈ Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketOut h), Fintype.card (D.idx e)) =
          Fintype.card (A.socketPos (A.socketOut h)) := by
      intro h
      rw [Fintype.card_congr (A.socketPosOutEquiv h), Fintype.card_pi]
      refine (Finset.prod_bij (fun (mo : A.outModes) _ => toED (some (.inr mo)))
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, rfl⟩)
        (fun m₁ _ m₂ _ heq => Sum.inr.inj (Option.some.inj
          (show (some (.inr m₁) : Option A.AllModes) = some (.inr m₂) from heq)))
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨e₀, rfl, hms⟩
          cases e₀ with
          | inl p => exact False.elim (A.socketIn_ne_socketOut h p.1 hms)
          | inr mo => exact ⟨mo, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    have hsubBd_pair : ∀ j : Fin A.arity,
        D.subBoundary {inrD j, inlD ⟨A.socketIn j⟩} ⊆ {toED none} := by
      intro j e he
      rw [D.mem_subBoundary_iff] at he
      rw [Finset.mem_singleton]
      cases e with
      | none => rfl
      | some e₀ =>
        exfalso
        rcases he with ⟨⟨v, hv, hvinc⟩, hbd⟩
        have he₀_inl : ∃ m₀ : A.inModes j, e₀ = .inl ⟨j, m₀⟩ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · rcases hvinc with ⟨_, m₀, hm₀⟩
            exact ⟨m₀, by simpa [R_star] using hm₀⟩
          · rcases hvinc with hnone | ⟨e₁, heq, hms⟩
            · cases hnone
            · have := Option.some.inj heq; subst this
              cases e₀ with
              | inl p =>
                rcases p with ⟨j', m'⟩
                have hj' : j' = j := A.socketIn_injective hms
                subst hj'; exact ⟨m', rfl⟩
              | inr mo =>
                exact False.elim (A.socketIn_ne_socketOut (fun h => h.elim mo) j hms.symm)
        rcases he₀_inl with ⟨m₀, rfl⟩
        rcases hbd with hout | ⟨w, hw, hwinc⟩
        · rcases hout with ⟨_, m', hm'⟩
          simp [R_star] at hm'
        · cases w with
          | inr j' =>
            rcases hwinc with ⟨_, m', hm'⟩
            have hj' : j' = j := by
              have : (Sum.inl ⟨j, m₀⟩ : A.AllModes) = Sum.inl ⟨j', m'⟩ := by
                simpa [R_star] using hm'
              exact (Sigma.ext_iff.mp (Sum.inl.inj this)).1.symm
            subst hj'
            exact hw (Finset.mem_insert_self _ _)
          | inl u =>
            rcases hwinc with hnone | ⟨e₁, heq, hms⟩
            · cases hnone
            · have := Option.some.inj heq; subst this
              have hu : u = ⟨A.socketIn j⟩ := ULift.ext hms.symm
              subst hu
              exact hw (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsubBd_union_pairs : ∀ J : Finset (Fin A.arity),
        D.subBoundary (J.biUnion fun j => {inrD j, inlD ⟨A.socketIn j⟩}) ⊆ {toED none} := by
      intro J
      induction J using Finset.induction_on with
      | empty =>
        rw [Finset.biUnion_empty]
        intro e he; rw [D.mem_subBoundary_iff] at he; rcases he.1 with ⟨v, hv, _⟩; simp at hv
      | @insert j J _ ih =>
        rw [Finset.biUnion_insert]
        exact (D.subBoundary_union_subset _ _).trans (Finset.union_subset (hsubBd_pair j) ih)
    have hprod_le_r : ∀ S : Finset D.E, S ⊆ {toED none} → ∏ e ∈ S, Fintype.card (D.idx e) ≤ r := by
      intro S hS
      calc ∏ e ∈ S, Fintype.card (D.idx e)
          ≤ ∏ e ∈ ({toED none} : Finset D.E), Fintype.card (D.idx e) :=
            Finset.prod_le_prod_of_subset_of_one_le hS fun e _ _ =>
              Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
        _ = r := by
            rw [Finset.prod_singleton]
            change Fintype.card (ULift.{u} (Fin r)) = r
            simp
    have hvol_sock_le : ∀ j : Fin A.arity, D.subVolume {inrD j} ≤ m := by
      intro j
      have hsub : D.subBoundary {inrD j} ⊆
          Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketIn j) := by
        intro e he
        rw [D.mem_subBoundary_iff] at he
        rcases he.1 with ⟨v, hv, hvinc⟩
        rw [Finset.mem_singleton] at hv; subst hv
        cases e with
        | none => rcases hvinc with ⟨hbd, _⟩; simp [R_star, coreStar] at hbd
        | some e₀ =>
          rcases hvinc with ⟨_, m₀, hm₀⟩
          have he₀ : e₀ = .inl ⟨j, m₀⟩ := by simpa [R_star] using hm₀
          subst he₀
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, rfl⟩
      rw [D.subVolume_eq_prod]
      calc ∏ e ∈ D.subBoundary {inrD j}, Fintype.card (D.idx e)
          ≤ ∏ e ∈ Finset.univ.filter (fun e : D.E =>
              ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketIn j), Fintype.card (D.idx e) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
              Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
        _ = Fintype.card (A.socketPos (A.socketIn j)) := hprod_socketIn j
        _ ≤ m := hm_ge (A.socketIn j)
    have hcost_pair_le : ∀ j : Fin A.arity,
        D.nodeCost (.leaf (inrD j)) (.leaf (inlD ⟨A.socketIn j⟩)) ≤ r * m := by
      intro j
      have hD_ll : D.IsLoopless := hR_ll
      rw [hD_ll.nodeCost_leaf_leaf, D.contractCost_eq_prod]
      have hsub : D.incidentModes {inrD j, inlD ⟨A.socketIn j⟩} ⊆
          insert (toED none) (Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketIn j)) := by
        intro e he
        rw [D.mem_incidentModes_iff] at he
        rcases he with ⟨v, hv, hvinc⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        cases e with
        | none => exact Finset.mem_insert_self _ _
        | some e₀ =>
          apply Finset.mem_insert_of_mem
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, rfl, ?_⟩
          rcases hv with rfl | rfl
          · rcases hvinc with ⟨_, m₀, hm₀⟩
            have he₀ : e₀ = .inl ⟨j, m₀⟩ := by simpa [R_star] using hm₀
            subst he₀; rfl
          · rcases hvinc with hnone | ⟨e₁, heq, hms⟩
            · cases hnone
            · exact (Option.some.inj heq) ▸ hms
      have hnotmem : toED none ∉
          Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketIn j) := by
        intro hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨e₀, heq, _⟩
        cases (show (none : Option A.AllModes) = some e₀ from heq)
      calc ∏ e ∈ D.incidentModes {inrD j, inlD ⟨A.socketIn j⟩}, Fintype.card (D.idx e)
          ≤ ∏ e ∈ insert (toED none) (Finset.univ.filter (fun e : D.E =>
              ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = A.socketIn j)), Fintype.card (D.idx e) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
              Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
        _ = r * Fintype.card (A.socketPos (A.socketIn j)) := by
            rw [Finset.prod_insert hnotmem, hprod_socketIn j]
            congr 1
            change Fintype.card (ULift.{u} (Fin r)) = r
            simp
        _ ≤ r * m := Nat.mul_le_mul_left r (hm_ge (A.socketIn j))
    let pairTree : Fin A.arity → BinTree D.V :=
      fun j => .node (.leaf (inrD j)) (.leaf (inlD ⟨A.socketIn j⟩))
    have hpair_set : ∀ j : Fin A.arity,
        treeFinset (pairTree j) = {inrD j, inlD ⟨A.socketIn j⟩} := fun j => by
      dsimp only [pairTree]
      rw [treeFinset_node, treeFinset_leaf, treeFinset_leaf]
      ext x; simp
    have hpair_am : ∀ j : Fin A.arity,
        D.execTreeAmortizedCost isSock (pairTree j) ≤ max r m := by
      intro j
      dsimp only [pairTree]
      rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf,
        D.execTreeAmortizedCost_leaf]
      have hl : HyperTensorNetwork.subtreeHasSocket isSock (BinTree.leaf (inrD j)) :=
        ⟨inrD j, by simp , rfl⟩
      have hr' : ¬ HyperTensorNetwork.subtreeHasSocket isSock
          (BinTree.leaf (inlD ⟨A.socketIn j⟩)) := by
        rintro ⟨v, hv, hrv⟩; simp only [treeLeaves_leaf,
          List.mem_singleton] at hv; subst hv; cases hrv
      rw [D.nodeAmortizedCost_left hl hr', treeFinset_node, treeFinset_leaf, treeFinset_leaf]
      have hset_eq : ({inrD j} ∪ {inlD ⟨A.socketIn j⟩} : Finset D.V) =
          {inrD j, inlD ⟨A.socketIn j⟩} := by ext x; simp
      rw [hset_eq, D.subVolume_eq_prod]
      exact max_le (max_le ((hprod_le_r _ (hsubBd_pair j)).trans (le_max_left _ _))
        ((hvol_sock_le j).trans (le_max_right _ _))) (by simp)
    let chain : (n : ℕ) → n < A.arity → BinTree D.V :=
      Nat.rec (fun h0 => pairTree ⟨0, h0⟩)
        (fun n ih hn => .node (ih (Nat.lt_of_succ_lt hn)) (pairTree ⟨n + 1, hn⟩))
    have hchain_zero : ∀ h0, chain 0 h0 = pairTree ⟨0, h0⟩ := fun _ => rfl
    have hchain_succ : ∀ n hn, chain (n + 1) hn =
        .node (chain n (Nat.lt_of_succ_lt hn)) (pairTree ⟨n + 1, hn⟩) := fun _ _ => rfl
    have hchain_spec : ∀ (n : ℕ) (hn : n < A.arity),
        (treeLeaves (chain n hn)).Nodup ∧
        treeFinset (chain n hn) =
          (Finset.univ.filter fun j : Fin A.arity => j.1 ≤ n).biUnion
            (fun j => {inrD j, inlD ⟨A.socketIn j⟩}) ∧
        HyperTensorNetwork.subtreeHasSocket isSock (chain n hn) ∧
        D.execTreeCost (chain n hn) ≤ r * m ∧
        D.execTreeAmortizedCost isSock (chain n hn) ≤ max r m := by
      intro n
      induction n with
      | zero =>
        intro h0
        let j0 : Fin A.arity := ⟨0, h0⟩
        rw [hchain_zero h0]
        refine ⟨by simp [pairTree], ?_,
          ⟨inrD j0, by simp [pairTree, j0], rfl⟩, ?_, hpair_am j0⟩
        · have hfilt : (Finset.univ.filter fun j : Fin A.arity => j.1 ≤ 0) = {j0} := by
            ext j; simp [j0, Fin.ext_iff]
          rw [hfilt, Finset.singleton_biUnion]
          exact hpair_set j0
        · dsimp only [pairTree]
          rw [D.execTreeCost_node, D.execTreeCost_leaf, D.execTreeCost_leaf]
          exact max_le (hcost_pair_le j0) (by simp)
      | succ n ih =>
        intro hn
        obtain ⟨hnd, hset, hs, hcost, ham⟩ := ih (Nat.lt_of_succ_lt hn)
        let jn : Fin A.arity := ⟨n + 1, hn⟩
        have hdisj : Disjoint (treeFinset (chain n (Nat.lt_of_succ_lt hn)))
            (treeFinset (pairTree jn)) := by
          rw [hset, hpair_set jn, Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_biUnion.mp hv1 with ⟨j, hj, hvj⟩
          have hjle : j.1 ≤ n := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ jn := fun h => by have := congrArg Fin.val h; dsimp [jn] at this; omega
          simp only [Finset.mem_singleton, Finset.mem_insert] at hvj hv2
          rcases hvj with rfl | rfl <;> rcases hv2 with h2 | h2
          · exact hjne (Sum.inr.inj h2)
          · exact nomatch (show (Sum.inr j : coreStar.V ⊕ Fin A.arity) =
              Sum.inl ⟨A.socketIn jn⟩ from h2)
          · exact nomatch (show (Sum.inl ⟨A.socketIn j⟩ : coreStar.V ⊕ Fin A.arity) =
              Sum.inr jn from h2)
          · exact hjne (A.socketIn_injective (congrArg ULift.down (Sum.inl.inj h2)))
        have hnode_le_r : D.nodeCost (chain n (Nat.lt_of_succ_lt hn)) (pairTree jn) ≤ r := by
          rw [D.nodeCost_eq_prod]
          refine hprod_le_r _ (Finset.union_subset ?_ ?_)
          · rw [hset]; exact hsubBd_union_pairs _
          · rw [hpair_set jn]; exact hsubBd_pair jn
        have hp_cost : D.execTreeCost (pairTree jn) ≤ r * m := by
          dsimp only [pairTree]
          rw [D.execTreeCost_node, D.execTreeCost_leaf, D.execTreeCost_leaf]
          exact max_le (hcost_pair_le jn) (by simp)
        rw [hchain_succ n hn]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [treeLeaves_node, List.nodup_append]
          exact ⟨hnd, by simp [pairTree], fun a ha b hb heq => by
            subst heq
            exact Finset.disjoint_left.mp hdisj
              ((mem_treeFinset_iff_mem_treeLeaves _ a).mpr ha)
              ((mem_treeFinset_iff_mem_treeLeaves _ a).mpr hb)⟩
        · rw [treeFinset_node, hset, hpair_set jn]
          have hfilt : (Finset.univ.filter fun j : Fin A.arity => j.1 ≤ n + 1) =
              insert jn (Finset.univ.filter fun j : Fin A.arity => j.1 ≤ n) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, jn]; omega
          rw [hfilt, Finset.biUnion_insert, Finset.union_comm]
        · rcases hs with ⟨v, hv, hrv⟩
          exact ⟨v, by rw [treeLeaves_node, List.mem_append]; exact Or.inl hv, hrv⟩
        · rw [D.execTreeCost_node]
          exact max_le (hnode_le_r.trans (Nat.le_mul_of_pos_right r hm_pos)) (max_le hcost hp_cost)
        · rw [D.execTreeAmortizedCost_node]
          have hna_le : D.nodeAmortizedCost isSock
              (chain n (Nat.lt_of_succ_lt hn)) (pairTree jn) ≤ max r m :=
            (D.nodeAmortizedCost_le_nodeCost _ _ _).trans (hnode_le_r.trans (le_max_left _ _))
          exact max_le hna_le (max_le ham (hpair_am jn))
    let baseTree := chain (A.arity - 1) (Nat.sub_lt A.arity_pos Nat.one_pos)
    obtain ⟨hb_nd, hb_set, hb_sock, hb_cost, hb_am⟩ :=
      hchain_spec (A.arity - 1) (Nat.sub_lt A.arity_pos Nat.one_pos)
    have hfilt_all :
        (Finset.univ.filter fun j : Fin A.arity => j.1 ≤ A.arity - 1) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := j.isLt; omega
    rw [hfilt_all] at hb_set
    by_cases hform : IsEmpty A.outModes
    · have ht_part : D.IsExecTree baseTree := by
        refine ⟨hb_nd, ?_⟩
        ext v
        rw [← mem_treeFinset_iff_mem_leafSet baseTree v, hb_set]
        simp only [Set.mem_univ, iff_true]
        cases v with
        | inr j => exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_insert_self _ _⟩
        | inl s =>
          let j : Fin A.arity := A.socketEquivOfIsForm hform s.down
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
          change inlD s ∈ _
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_singleton]
          exact congrArg inlD (ULift.ext (A.socketIn_socketEquivOfIsForm hform s.down).symm)
      have hle := mapCost_kronPow_le_amortized R_star hR_ll baseTree ht_part k hk
      have hk_eq : k = (k - 1) + 1 := by omega
      calc mapCost (A.kronPow k hk)
          ≤ (D.execTreeAmortizedCost isSock baseTree) ^ (k - 1) *
              D.execTreeCost baseTree := hle
        _ ≤ (max r m) ^ (k - 1) * (r * m) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hb_am _) hb_cost
        _ = (max r m) ^ k * min r m := by rw [← hmax_mul_min, ← mul_assoc, ← pow_succ, ← hk_eq]
    · let outSock : A.Socket := A.socketOut hform
      let outV : D.V := inlD ⟨outSock⟩
      let fullTree : BinTree D.V := .node baseTree (.leaf outV)
      have hout_notin : outV ∉ treeFinset baseTree := by
        rw [hb_set]
        intro hm
        rcases Finset.mem_biUnion.mp hm with ⟨j, _, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h1 | h2
        · exact nomatch (show (Sum.inl ⟨outSock⟩ : coreStar.V ⊕ Fin A.arity) = Sum.inr j from h1)
        · exact A.socketIn_ne_socketOut hform j (congrArg ULift.down (Sum.inl.inj h2)).symm
      have ht_part : D.IsExecTree fullTree := by
        refine ⟨?_, ?_⟩
        · dsimp only [fullTree]
          rw [treeLeaves_node, List.nodup_append]
          refine ⟨hb_nd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
          simp only [treeLeaves_leaf, List.mem_singleton] at hb
          subst hb; subst heq
          exact hout_notin ((mem_treeFinset_iff_mem_treeLeaves baseTree _).mpr ha)
        · ext v
          rw [← mem_treeFinset_iff_mem_leafSet fullTree v]
          dsimp only [fullTree]
          rw [treeFinset_node, hb_set, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton]
          simp only [Set.mem_univ, iff_true]
          cases v with
          | inr j =>
            exact Or.inl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_insert_self _ _⟩)
          | inl s =>
            cases hopt : A.socketEquivOfNotIsForm hform s.down with
            | none =>
              right
              exact congrArg inlD
                (ULift.ext (A.socketOut_of_socketEquivOfNotIsForm hform hopt).symm)
            | some j =>
              left
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
              change inlD s ∈ _
              apply Finset.mem_insert_of_mem
              rw [Finset.mem_singleton]
              exact congrArg inlD
                (ULift.ext (A.socketIn_of_socketEquivOfNotIsForm hform hopt).symm)
      have hout_sub : D.subBoundary {outV} ⊆
          insert (toED none) (Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = outSock)) := by
        intro e he
        rw [D.mem_subBoundary_iff] at he
        rcases he.1 with ⟨v, hv, hvinc⟩
        rw [Finset.mem_singleton] at hv; subst hv
        cases e with
        | none => exact Finset.mem_insert_self _ _
        | some e₀ =>
          apply Finset.mem_insert_of_mem
          rcases hvinc with hnone | ⟨e₁, heq, hms⟩
          · cases hnone
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, rfl, (Option.some.inj heq) ▸ hms⟩
      have hfull_sub : D.subBoundary (treeFinset fullTree) ⊆
          Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = outSock) := by
        intro e he
        rw [D.mem_subBoundary_iff] at he
        have hall : treeFinset fullTree = Finset.univ := by
          ext v
          rw [mem_treeFinset_iff_mem_leafSet, ht_part.2]
          simp
        rw [hall] at he
        rcases he.2 with hbd | ⟨v, hv, _⟩
        · cases e with
          | none => rcases hbd with ⟨hb, _⟩; simp [R_star, coreStar] at hb
          | some e₀ =>
            rcases hbd with ⟨_, mo, hm⟩
            have he₀ : e₀ = .inr mo := by simpa [R_star] using hm
            subst he₀
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, rfl⟩
        · exact False.elim (hv (Finset.mem_univ v))
      have hnotmem_out : toED none ∉
          Finset.univ.filter (fun e : D.E =>
            ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = outSock) := by
        intro hm
        rcases (Finset.mem_filter.mp hm).2 with ⟨e₀, heq, _⟩
        cases (show (none : Option A.AllModes) = some e₀ from heq)
      have htop_nodeCost : D.nodeCost baseTree (.leaf outV) ≤ r * m := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf]
        have hsub : D.subBoundary (treeFinset baseTree) ∪ D.subBoundary {outV} ⊆
            insert (toED none) (Finset.univ.filter (fun e : D.E =>
              ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = outSock)) :=
          Finset.union_subset
            ((hb_set ▸ hsubBd_union_pairs Finset.univ).trans (by
              intro x hx; rw [Finset.mem_singleton] at hx
              rw [hx]; exact Finset.mem_insert_self _ _))
            hout_sub
        calc ∏ e ∈ D.subBoundary (treeFinset baseTree) ∪ D.subBoundary {outV},
              Fintype.card (D.idx e)
            ≤ ∏ e ∈ insert (toED none) (Finset.univ.filter (fun e : D.E =>
                ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = outSock)), Fintype.card (D.idx e) :=
              Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
                Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
          _ = r * Fintype.card (A.socketPos outSock) := by
              rw [Finset.prod_insert hnotmem_out, hprod_socketOut hform]
              congr 1
              change Fintype.card (ULift.{u} (Fin r)) = r
              simp
          _ ≤ r * m := Nat.mul_le_mul_left r (hm_ge outSock)
      have htop_am : D.nodeAmortizedCost isSock baseTree (.leaf outV) ≤ max r m := by
        have hr' : ¬ HyperTensorNetwork.subtreeHasSocket isSock (BinTree.leaf outV) := by
          rintro ⟨v, hv, hrv⟩; simp only [treeLeaves_leaf,
            List.mem_singleton] at hv; subst hv; cases hrv
        rw [D.nodeAmortizedCost_left hb_sock hr']
        have hvol_full : D.subVolume (treeFinset fullTree) ≤ m := by
          rw [D.subVolume_eq_prod]
          calc ∏ e ∈ D.subBoundary (treeFinset fullTree), Fintype.card (D.idx e)
              ≤ ∏ e ∈ Finset.univ.filter (fun e : D.E =>
                  ∃ e₀, e = toED (some e₀) ∧ modeSocket e₀ = outSock), Fintype.card (D.idx e) :=
                Finset.prod_le_prod_of_subset_of_one_le hfull_sub fun e _ _ =>
                  Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
            _ = Fintype.card (A.socketPos outSock) := hprod_socketOut hform
            _ ≤ m := hm_ge outSock
        have hvol_base : D.subVolume (treeFinset baseTree) ≤ r := by
          rw [D.subVolume_eq_prod]
          exact hprod_le_r _ (hb_set ▸ hsubBd_union_pairs Finset.univ)
        exact max_le (hvol_full.trans (le_max_right _ _)) (hvol_base.trans (le_max_left _ _))
      have hfull_cost : D.execTreeCost fullTree ≤ r * m := by
        dsimp only [fullTree]
        rw [D.execTreeCost_node, D.execTreeCost_leaf]
        exact max_le htop_nodeCost (max_le hb_cost (by simp))
      have hfull_am : D.execTreeAmortizedCost isSock fullTree ≤ max r m := by
        dsimp only [fullTree]
        rw [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf]
        exact max_le htop_am (max_le hb_am (by simp))
      have hle := mapCost_kronPow_le_amortized R_star hR_ll fullTree ht_part k hk
      have hk_eq : k = (k - 1) + 1 := by omega
      calc mapCost (A.kronPow k hk)
          ≤ (D.execTreeAmortizedCost isSock fullTree) ^ (k - 1) *
              D.execTreeCost fullTree := hle
        _ ≤ (max r m) ^ (k - 1) * (r * m) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hfull_am _) hfull_cost
        _ = (max r m) ^ k * min r m := by rw [← hmax_mul_min, ← mul_assoc, ← pow_succ, ← hk_eq]

/-- **Corollary 5.2 (Submultiplicativity of low-rank executions)**: For any multilinear map `A`
with `1 ≤ A.tensorRank` (equivalently `A ≠ 0`) and every `k ≥ 1`,
`c(A^{\otimes k}) ≤ max(r, m)^k * min(r, m)` where `r = rk T(A)` and `m = max_s |J(E_s)|`. -/
theorem mapCost_kronPow_le_rank {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F)
    (hr : 1 ≤ A.tensorRank) (k : ℕ) (hk : 0 < k) :
    mapCost (A.kronPow k hk) ≤
      (max A.tensorRank A.maxSocketVolume) ^ k * min A.tensorRank A.maxSocketVolume :=
  mapCost_kronPow_le_of_hasTensorRankLe hr A.hasTensorRankLe_tensorRank k hk

/-- Every socketed multilinear map has positive tensor-network cost `1 ≤ mapCost A`. -/
theorem one_le_mapCost {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F) :
    1 ≤ mapCost A := by
  obtain ⟨R, hR⟩ := exists_minCost_realization A
  rw [← hR]
  have hge2 : 2 ≤ Fintype.card (R.attach 0).V := by
    let m₀ : A.inModes ⟨0, A.arity_pos⟩ := Classical.choice (A.nonemptyInModes ⟨0, A.arity_pos⟩)
    let b₀ := R.boundaryEquiv.symm (.inl ⟨⟨0, A.arity_pos⟩, m₀⟩)
    obtain ⟨u, _⟩ := R.core.nondeg b₀.1
    exact (Finset.card_pair (by simp :
      (Sum.inl u : (R.attach 0).V) ≠ .inr ⟨0, A.arity_pos⟩)).symm.le.trans (Finset.card_le_univ _)
  have : Nonempty (R.attach 0).V := ⟨.inr ⟨0, A.arity_pos⟩⟩
  obtain ⟨E, hE⟩ := (R.attach 0).exists_minCost_execution
  change 1 ≤ (R.attach 0).netCost
  rw [← hE]
  cases E with
  | done hcard _ => omega
  | step W _ _ _ =>
    rw [HyperTensorNetwork.Execution.cost_step]
    exact le_trans (Nat.succ_le_of_lt ((R.attach 0).contractCost_pos W)) (le_max_left _ _)

/-- **Boundary note for Corollary 5.2 (Case-1 counterexample at `A = 0`)**: For the zero 1-linear
map `A₀ : ℚ^{Fin 1} → ℚ^{Fin 1}`, the tensor rank is `r = 0`, so `max(r, m)^k * min(r, m) = 0`,
strictly smaller than `mapCost (A₀.kronPow k hk) ≥ 1`. Thus the nonvanishing hypothesis `1 ≤ r`
(`A ≠ 0`) is necessary for Corollary 5.2. -/
theorem corollary_5_2_counterexample_zero (k : ℕ) (hk : 0 < k) :
    ∃ A : SocketedMap.{0} ℚ,
      A.tensorRank = 0 ∧
      (max A.tensorRank A.maxSocketVolume) ^ k * min A.tensorRank A.maxSocketVolume <
        mapCost (A.kronPow k hk) := by
  let A₀ : SocketedMap.{0} ℚ :=
    { arity := 1
      arity_pos := Nat.one_pos
      inModes _ := PUnit
      fintypeInModes _ := inferInstance
      decEqInModes _ := inferInstance
      nonemptyInModes _ := inferInstance
      outModes := PUnit
      fintypeOutModes := inferInstance
      decEqOutModes := inferInstance
      inIdx _ _ := Fin 1
      fintypeInIdx _ _ := inferInstance
      decEqInIdx _ _ := inferInstance
      nonemptyInIdx _ _ := inferInstance
      outIdx _ := Fin 1
      fintypeOutIdx _ := inferInstance
      decEqOutIdx _ := inferInstance
      nonemptyOutIdx _ := inferInstance
      map := 0 }
  have hr0 : A₀.tensorRank = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨fun i => i.elim0, fun y => ?_⟩
    rw [A₀.coarseTensor_eq_hatTensor, A₀.hatTensor_eq_map_basis]
    simp [A₀]
  refine ⟨A₀, hr0, ?_⟩
  rw [hr0, min_eq_left (Nat.zero_le _), mul_zero]
  exact one_le_mapCost (A₀.kronPow k hk)

end Papers.toc_v018a016
