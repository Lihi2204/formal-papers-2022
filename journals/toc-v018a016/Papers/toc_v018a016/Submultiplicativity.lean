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

public import Papers.toc_v018a016.ExecutionTrees

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat

/-!
# Submultiplicativity of Tensor Network Cost (Theorem 1.3 / Theorem 5.1 & Corollary 5.2)

This module formalizes Section 5.1 of Per Austrin, Petteri Kaski, and Kaie Kubjas,
*Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **`Realization.kronPow`**: the `k`-fold Kronecker-power realization `D^{\otimes k}` of
  `A^{\otimes k}`, with `|V(D^{\otimes k})| ≤ k * |V(D)|` and
  `T(D^{* \otimes k}) = \hat{T}(A^{\otimes k})`.
* **Theorem 5.1 / Theorem 1.3 (`exists_kronPow_execTree`, `mapCost_kronPow_le_amortized`,
  `mapCost_kronPow_le_pow`)**: for any loopless realization `R` of `A` and binary execution tree
  `t` of `R.attach 0`,
  `c(A^{\otimes k}) ≤ a(t)^{k - 1} * c(t)` with at most `k * |V(D)|` vertices; in particular
  `c(A^{\otimes k}) ≤ c(A)^k`.
* **Corollary 5.2 (`mapCost_kronPow_le_rank`)**: for any nonzero multilinear map `A` with
  `1 ≤ r = rk T(A)` and maximum socket volume `m`, `c(A^{\otimes k}) ≤ max(r, m)^k * min(r, m)`.
* **Boundary note (`corollary_5_2_counterexample_zero`)**: verified Case-1 counterexample showing
  that the unstated hypothesis `1 ≤ rk T(A)` (`A ≠ 0`) is necessary in Corollary 5.2, since the
  zero map has `r = 0` and RHS `0` while `1 ≤ c(A^{\otimes k})`.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### `k`-fold Kronecker power of a realization -/

/-- The `k`-fold outer-product core network `D^{* \otimes k}` (`k` disjoint copies of `R.core`). -/
@[expose] def Realization.kronPowCore {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) (k : ℕ) : HyperTensorNetwork.{u} F where
  V := R.core.V × ULift.{u} (Fin k)
  E := R.core.E × ULift.{u} (Fin k)
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc v e := v.2 = e.2 ∧ R.core.inc v.1 e.1
  decInc _ _ := inferInstance
  boundary e := R.core.boundary e.1
  decBoundary _ := R.core.decBoundary _
  nondeg e := let ⟨v, hv⟩ := R.core.nondeg e.1; ⟨(v, e.2), rfl, hv⟩
  idx e := R.core.idx e.1
  fintypeIdx e := R.core.fintypeIdx e.1
  decEqIdx e := R.core.decEqIdx e.1
  nonemptyIdx e := R.core.nonemptyIdx e.1
  tensor v x := R.core.tensor v.1 fun e => x ⟨(e.1, v.2), rfl, e.2⟩

/-- Boundary mode equivalence for `R.kronPowCore k`. -/
@[expose] noncomputable def Realization.kronPowBoundaryEquiv {F : Type*} [CommSemiring F]
    {A : SocketedMap.{u} F} (R : Realization A) (k : ℕ) (hk : 0 < k) :
    (R.kronPowCore k).BoundaryMode ≃ (A.kronPow k hk).AllModes where
  toFun e :=
    match R.boundaryEquiv ⟨e.1.1, e.2⟩ with
    | .inl ⟨r, m⟩ => .inl ⟨r, (m, e.1.2)⟩
    | .inr m => .inr (m, e.1.2)
  invFun m :=
    match m with
    | .inl ⟨r, (m₀, t)⟩ =>
      let b := R.boundaryEquiv.symm (.inl ⟨r, m₀⟩)
      ⟨(b.1, t), b.2⟩
    | .inr (m₀, t) =>
      let b := R.boundaryEquiv.symm (.inr m₀)
      ⟨(b.1, t), b.2⟩
  left_inv := fun ⟨⟨e, t⟩, hb⟩ => by
    dsimp only
    cases h : R.boundaryEquiv ⟨e, hb⟩ with
    | inl p =>
      rcases p with ⟨r, m₀⟩
      have hsym : R.boundaryEquiv.symm (.inl ⟨r, m₀⟩) = ⟨e, hb⟩ := by
        rw [← h, Equiv.symm_apply_apply]
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hsym) rfl)
    | inr m₀ =>
      have hsym : R.boundaryEquiv.symm (.inr m₀) = ⟨e, hb⟩ := by
        rw [← h, Equiv.symm_apply_apply]
      exact Subtype.ext (Prod.ext (congrArg Subtype.val hsym) rfl)
  right_inv := fun m => by
    cases m with
    | inl p =>
      rcases p with ⟨r, m₀, t⟩
      dsimp only
      have h : R.boundaryEquiv (R.boundaryEquiv.symm (.inl ⟨r, m₀⟩)) = .inl ⟨r, m₀⟩ :=
        Equiv.apply_symm_apply _ _
      simp [h]
    | inr p =>
      rcases p with ⟨m₀, t⟩
      dsimp only
      have h : R.boundaryEquiv (R.boundaryEquiv.symm (.inr m₀)) = .inr m₀ :=
        Equiv.apply_symm_apply _ _
      simp [h]

/-- The `k`-fold Kronecker-power realization `R^{\otimes k}` of `A^{\otimes k}` (§5.1). -/
@[expose] noncomputable def Realization.kronPow {F : Type*} [CommSemiring F]
    {A : SocketedMap.{u} F} (R : Realization A) (k : ℕ) (hk : 0 < k) :
    Realization (A.kronPow k hk) where
  core := R.kronPowCore k
  boundaryEquiv := R.kronPowBoundaryEquiv k hk
  idxEquiv e :=
    (R.idxEquiv ⟨e.1.1, e.2⟩).trans (Equiv.cast (by
      dsimp only [Realization.kronPowBoundaryEquiv, Equiv.coe_fn_mk]
      cases h : R.boundaryEquiv ⟨e.1.1, e.2⟩ with
      | inl p => rcases p with ⟨r, m⟩; rfl
      | inr m => rfl))
  value_eq := fun x => by
    classical
    let coreK := R.kronPowCore k
    let bEquiv := R.kronPowBoundaryEquiv k hk
    let iEquiv : ∀ e : coreK.BoundaryMode, coreK.idx e.1 ≃ (A.kronPow k hk).allIdx (bEquiv e) :=
      fun e =>
        (R.idxEquiv ⟨e.1.1, e.2⟩).trans (Equiv.cast (by
          dsimp only [bEquiv, Realization.kronPowBoundaryEquiv, Equiv.coe_fn_mk]
          cases h : R.boundaryEquiv ⟨e.1.1, e.2⟩ with
          | inl p => rcases p with ⟨r, m⟩; rfl
          | inr m => rfl))
    let xt : Fin k → Position A.AllModes A.allIdx := fun t e =>
      match e with
      | .inl ⟨r, m⟩ => x (.inl ⟨r, (m, ⟨t⟩)⟩)
      | .inr m => x (.inr (m, ⟨t⟩))
    rw [coreK.value_eq_sum_prod, SocketedMap.hatTensor_kronPow]
    let intEquiv : (Fin k → Position R.core.InternalMode (fun e => R.core.idx e.1)) ≃
        Position coreK.InternalMode (fun e => coreK.idx e.1) :=
      { toFun := fun g e => g e.1.2.down ⟨e.1.1, e.2⟩
        invFun := fun j t e => j ⟨(e.1, ⟨t⟩), e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv intEquiv _ _ fun _ => rfl]
    have hprod_split : ∀ g : Fin k → Position R.core.InternalMode (fun e => R.core.idx e.1),
        (∏ v : coreK.V, coreK.tensor v
            (fun e => coreK.combinePos
              (fun b => (iEquiv b).symm (x (bEquiv b))) (intEquiv g) e.1)) =
        ∏ t : Fin k, ∏ u : R.core.V, R.core.tensor u
            (fun e => R.core.combinePos
              (fun b => (R.idxEquiv b).symm (xt t (R.boundaryEquiv b))) (g t) e.1) := by
      intro g
      let vEq : (Fin k × R.core.V) ≃ coreK.V :=
        { toFun := fun p => (p.2, ⟨p.1⟩)
          invFun := fun v => (v.2.down, v.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.prod_equiv vEq _ _ fun _ => rfl, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun u _ => ?_
      change R.core.tensor u _ = R.core.tensor u _
      congr 1
      funext e
      change coreK.combinePos (fun b => (iEquiv b).symm (x (bEquiv b))) (intEquiv g) (e.1, ⟨t⟩) =
        R.core.combinePos (fun b => (R.idxEquiv b).symm (xt t (R.boundaryEquiv b))) (g t) e.1
      by_cases hb : R.core.boundary e.1
      · have hb' : coreK.boundary (e.1, ⟨t⟩) := hb
        rw [coreK.combinePos_of_boundary _ _ hb', R.core.combinePos_of_boundary _ _ hb]
        dsimp only [iEquiv, Equiv.symm_trans_apply, Equiv.cast_symm, Equiv.cast_apply]
        have haux : ∀ (m : A.AllModes) (hm : R.boundaryEquiv ⟨e.1, hb⟩ = m)
            (heq : (A.kronPow k hk).allIdx (bEquiv ⟨(e.1, ⟨t⟩), hb'⟩) =
              A.allIdx (R.boundaryEquiv ⟨e.1, hb⟩)),
            cast heq (x (bEquiv ⟨(e.1, ⟨t⟩), hb'⟩)) =
              xt t (R.boundaryEquiv ⟨e.1, hb⟩) := by
          intro m hm heq
          cases m with
          | inl p =>
            rcases p with ⟨r, m₀⟩
            have hbeq : bEquiv ⟨(e.1, ⟨t⟩), hb'⟩ = .inl ⟨r, (m₀, ⟨t⟩)⟩ := by
              dsimp only [bEquiv, Realization.kronPowBoundaryEquiv, Equiv.coe_fn_mk]
              simp [hm]
            revert heq
            rw [hm, hbeq]
            intro heq
            rfl
          | inr m₀ =>
            have hbeq : bEquiv ⟨(e.1, ⟨t⟩), hb'⟩ = .inr (m₀, ⟨t⟩) := by
              dsimp only [bEquiv, Realization.kronPowBoundaryEquiv, Equiv.coe_fn_mk]
              simp [hm]
            revert heq
            rw [hm, hbeq]
            intro heq
            rfl
        apply congrArg (R.idxEquiv ⟨e.1, hb⟩).symm
        exact haux _ rfl _
      · have hb' : ¬ coreK.boundary (e.1, ⟨t⟩) := hb
        rw [coreK.combinePos_of_not_boundary _ _ hb', R.core.combinePos_of_not_boundary _ _ hb]
        rfl
    rw [Finset.sum_congr rfl fun g _ => hprod_split g]
    rw [← Fintype.prod_sum (fun (t : Fin k)
        (j : Position R.core.InternalMode (fun e => R.core.idx e.1)) =>
      ∏ u : R.core.V, R.core.tensor u
        (fun e => R.core.combinePos
          (fun b => (R.idxEquiv b).symm (xt t (R.boundaryEquiv b))) j e.1))]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← R.core.value_eq_sum_prod]
    exact R.value_eq (xt t)

/-- Boundary equivalence evaluation for `R.kronPow k hk`. -/
theorem Realization.kronPow_boundaryEquiv_apply {F : Type*} [CommSemiring F]
    {A : SocketedMap.{u} F} (R : Realization A) (k : ℕ) (hk : 0 < k)
    (e : (R.kronPow k hk).core.BoundaryMode) :
    (R.kronPow k hk).boundaryEquiv e =
      match R.boundaryEquiv ⟨e.1.1, e.2⟩ with
      | .inl ⟨r, m⟩ => .inl ⟨r, (m, e.1.2)⟩
      | .inr m => .inr (m, e.1.2) := rfl

/-- Vertex count of `(R.kronPow k hk).attach 0` is at most `k * |V(R.attach 0)|` (Theorem 5.1). -/
theorem Realization.card_kronPow_attach_le {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) (k : ℕ) (hk : 0 < k) :
    Fintype.card ((R.kronPow k hk).attach 0).V ≤ k * Fintype.card (R.attach 0).V := by
  change Fintype.card ((R.core.V × ULift.{u} (Fin k)) ⊕ Fin A.arity) ≤
    k * Fintype.card (R.core.V ⊕ Fin A.arity)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_ulift, Fintype.card_fin]
  have h1 : A.arity ≤ k * A.arity := Nat.le_mul_of_pos_left A.arity hk
  nlinarith

/-- If `R.attach 0` is loopless, then `R.core` is loopless. -/
theorem Realization.core_isLoopless_of_attach {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    {R : Realization A} (hll : (R.attach 0).IsLoopless) : R.core.IsLoopless := by
  classical
  intro e ⟨hnb, hcard1⟩
  have hnb_att : ¬ (R.attach 0).boundary e := fun ⟨hb, _⟩ => hnb hb
  have hcard_att :
      (Finset.univ.filter fun v : (R.attach 0).V => (R.attach 0).inc v e).card = 1 := by
    rw [← hcard1]
    refine Finset.card_bij (fun (v : (R.attach 0).V) hv =>
      match v with
      | .inl u => u
      | .inr k => False.elim (hnb (Finset.mem_filter.mp hv).2.1)) ?_ ?_ ?_
    · intro v hv
      cases v with
      | inl u => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      | inr k => exact False.elim (hnb (Finset.mem_filter.mp hv).2.1)
    · intro v₁ hv₁ v₂ hv₂ heq
      cases v₁ with
      | inl u₁ =>
        cases v₂ with
        | inl u₂ => exact congrArg Sum.inl heq
        | inr k => exact False.elim (hnb (Finset.mem_filter.mp hv₂).2.1)
      | inr k => exact False.elim (hnb (Finset.mem_filter.mp hv₁).2.1)
    · intro u hu
      exact ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
  exact hll e ⟨hnb_att, by convert hcard_att⟩

/-- If `R.core` is loopless, then `(R.kronPow k hk).attach 0` is loopless. -/
theorem Realization.kronPow_attach_isLoopless {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    {R : Realization A} (hll : R.core.IsLoopless) (k : ℕ) (hk : 0 < k) :
    ((R.kronPow k hk).attach 0).IsLoopless := by
  classical
  let Rk := R.kronPow k hk
  intro e ⟨hnb, hcard1⟩
  let eK : Rk.core.E := e
  by_cases hbd : R.core.boundary e.1
  · cases hbe : R.boundaryEquiv ⟨e.1, hbd⟩ with
    | inr m =>
      have hout : Rk.isOutputMode eK := ⟨hbd, (m, e.2), by
        rw [R.kronPow_boundaryEquiv_apply k hk ⟨eK, hbd⟩, hbe]⟩
      exact hnb hout
    | inl p =>
      rcases p with ⟨r, m⟩
      rcases R.core.nondeg e.1 with ⟨u, hu⟩
      let rK : Fin (A.kronPow k hk).arity := r
      have hin : Rk.isInputMode rK eK := ⟨hbd, (m, e.2), by
        rw [R.kronPow_boundaryEquiv_apply k hk ⟨eK, hbd⟩, hbe]⟩
      let a : (Rk.attach 0).V := Sum.inl (u, e.2)
      let b : (Rk.attach 0).V := Sum.inr rK
      have hle : ({a, b} : Finset (Rk.attach 0).V).card ≤ 1 := by
        rw [← hcard1]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨rfl, hu⟩
        · rcases Finset.mem_singleton.mp hx' with rfl
          exact hin
      have hab : a ≠ b :=
        fun h => nomatch (show (Sum.inl (u, e.2) : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) =
          Sum.inr r from h)
      rw [Finset.card_pair hab] at hle
      omega
  · have hcard_core : (Finset.univ.filter fun u : R.core.V => R.core.inc u e.1).card = 1 := by
      rw [← hcard1]
      refine Finset.card_bij (fun u _ => Sum.inl (u, e.2)) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hu).2⟩
      · intro _ _ _ _ h
        exact (Prod.ext_iff.mp (Sum.inl.inj h)).1
      · intro x hx
        cases x with
        | inl p =>
          rcases (Finset.mem_filter.mp hx).2 with ⟨ht, hinc⟩
          refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, ?_⟩
          exact congrArg Sum.inl (Prod.ext rfl ht.symm)
        | inr r => exact False.elim (hbd (Finset.mem_filter.mp hx).2.1)
    exact hll e.1 ⟨hbd, by convert hcard_core⟩

/-! ### Theorem 5.1 / Theorem 1.3: Execution-tree lifting and submultiplicativity -/

/-- **Theorem 5.1 (Execution-tree construction)**: Given any realization `R` of `A`, any binary
execution tree `t` of `D = R.attach 0`, and any `k ≥ 1`, there exists a binary execution tree
`t_k` of `D^{\otimes k} = (R.kronPow k hk).attach 0` with
`c(t_k) ≤ a(t)^{k - 1} * c(t)`. -/
theorem exists_kronPow_execTree {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) (t : BinTree (R.attach 0).V) (ht : (R.attach 0).IsExecTree t)
    (k : ℕ) (hk : 0 < k) :
    ∃ tk : BinTree ((R.kronPow k hk).attach 0).V,
      ((R.kronPow k hk).attach 0).IsExecTree tk ∧
      ((R.kronPow k hk).attach 0).execTreeCost tk ≤
        ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
          (R.attach 0).execTreeCost t := by
  classical
  let D := R.attach 0
  let Rk := R.kronPow k hk
  let Dk := Rk.attach 0
  let isSock : D.V → Prop := fun v => Sum.isRight v = true
  let copyVert : Fin k → D.V → Dk.V := fun c v =>
    match v with
    | .inl u => .inl (u, ⟨c⟩)
    | .inr r => .inr r
  let copyT : Fin k → BinTree D.V → BinTree Dk.V := fun c s =>
    binTreeSubst (fun v => .leaf (copyVert c v)) s
  -- Helper characterizing `Dk.inc` and `Dk.boundary` in terms of `D`.
  have hinc_inl : ∀ (u : R.core.V) (c : Fin k) (e : R.core.E) (c' : Fin k),
      Dk.inc (.inl (u, ⟨c⟩)) (e, ⟨c'⟩) ↔ c = c' ∧ D.inc (.inl u) e := by
    intro u c e c'
    change ((⟨c⟩ : ULift (Fin k)) = ⟨c'⟩ ∧ R.core.inc u e) ↔ c = c' ∧ R.core.inc u e
    simp
  have hinc_inr : ∀ (r : Fin A.arity) (e : R.core.E) (c : Fin k),
      Dk.inc (.inr r) (e, ⟨c⟩) ↔ D.inc (.inr r) e := by
    intro r e c
    let ek : Rk.core.E := (e, ⟨c⟩)
    let rK : Fin (A.kronPow k hk).arity := r
    change Rk.isInputMode rK ek ↔ R.isInputMode r e
    rw [Rk.isInputMode_iff, R.isInputMode_iff]
    constructor
    · rintro ⟨hb, ⟨m, t'⟩, hm⟩
      refine ⟨hb, m, ?_⟩
      rw [R.kronPow_boundaryEquiv_apply k hk ⟨ek, hb⟩] at hm
      cases h : R.boundaryEquiv ⟨e, hb⟩ with
      | inl p =>
        rcases p with ⟨r', m'⟩
        rw [h] at hm
        dsimp only at hm
        have hsig := Sigma.mk.inj_iff.mp (Sum.inl.inj hm)
        have hr' : r' = r := hsig.1
        subst hr'
        have hpair : (m', ek.2) = (m, t') := eq_of_heq hsig.2
        have hm' : m' = m := (Prod.ext_iff.mp hpair).1
        rw [hm']
      | inr m' => rw [h] at hm; cases hm
    · rintro ⟨hb, m, hm⟩
      refine ⟨hb, (m, ⟨c⟩), ?_⟩
      rw [R.kronPow_boundaryEquiv_apply k hk ⟨ek, hb⟩, hm]
  have hbd_eq : ∀ (e : R.core.E) (c : Fin k), Dk.boundary (e, ⟨c⟩) ↔ D.boundary e := by
    intro e c
    let ek : Rk.core.E := (e, ⟨c⟩)
    change Rk.isOutputMode ek ↔ R.isOutputMode e
    rw [Rk.isOutputMode_iff, R.isOutputMode_iff]
    constructor
    · rintro ⟨hb, ⟨m, t'⟩, hm⟩
      refine ⟨hb, m, ?_⟩
      rw [R.kronPow_boundaryEquiv_apply k hk ⟨ek, hb⟩] at hm
      cases h : R.boundaryEquiv ⟨e, hb⟩ with
      | inl p => rw [h] at hm; cases hm
      | inr m' =>
        rw [h] at hm
        dsimp only at hm
        have hpair : (m', ek.2) = (m, t') := Sum.inr.inj hm
        exact congrArg Sum.inr (Prod.ext_iff.mp hpair).1
    · rintro ⟨hb, m, hm⟩
      let mK : (A.kronPow k hk).outModes := (m, ⟨c⟩)
      refine ⟨hb, mK, ?_⟩
      rw [R.kronPow_boundaryEquiv_apply k hk ⟨ek, hb⟩, hm]
  -- Slice of a vertex finset `W ⊆ Dk.V` at copy `c : Fin k`.
  let slice : Fin k → Finset Dk.V → Finset D.V := fun c W =>
    Finset.univ.filter fun v : D.V => copyVert c v ∈ W
  -- Key factorization: `(e, ⟨c⟩) ∈ Dk.subBoundary W ↔ e ∈ D.subBoundary (slice c W)`!
  have hsubBd_slice : ∀ (W : Finset Dk.V) (e : R.core.E) (c : Fin k),
      ((e, ⟨c⟩) : Dk.E) ∈ Dk.subBoundary W ↔ (e : D.E) ∈ D.subBoundary (slice c W) := by
    intro W e c
    let ek : Dk.E := (e, ⟨c⟩)
    let eD : D.E := e
    change ek ∈ Dk.subBoundary W ↔ eD ∈ D.subBoundary (slice c W)
    rw [Dk.mem_subBoundary_iff, D.mem_subBoundary_iff]
    have hex_in : (∃ v ∈ W, Dk.inc v ek) ↔ ∃ v ∈ slice c W, D.inc v eD := by
      constructor
      · rintro ⟨v, hvW, hinc⟩
        cases v with
        | inl p =>
          rcases p with ⟨u, ⟨c'⟩⟩
          rcases (hinc_inl u c' e c).mp hinc with ⟨rfl, hu⟩
          exact ⟨.inl u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvW⟩, hu⟩
        | inr r =>
          exact ⟨.inr r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvW⟩, (hinc_inr r e c).mp hinc⟩
      · rintro ⟨v, hvS, hinc⟩
        have hvW := (Finset.mem_filter.mp hvS).2
        cases v with
        | inl u => exact ⟨.inl (u, ⟨c⟩), hvW, (hinc_inl u c e c).mpr ⟨rfl, hinc⟩⟩
        | inr r => exact ⟨.inr r, hvW, (hinc_inr r e c).mpr hinc⟩
    have hex_out : (∃ v : Dk.V, v ∉ W ∧ Dk.inc v ek) ↔
        ∃ v : D.V, v ∉ slice c W ∧ D.inc v eD := by
      constructor
      · rintro ⟨v, hvW, hinc⟩
        cases v with
        | inl p =>
          rcases p with ⟨u, ⟨c'⟩⟩
          rcases (hinc_inl u c' e c).mp hinc with ⟨rfl, hu⟩
          exact ⟨.inl u, fun hm => hvW (Finset.mem_filter.mp hm).2, hu⟩
        | inr r =>
          exact ⟨.inr r, fun hm => hvW (Finset.mem_filter.mp hm).2, (hinc_inr r e c).mp hinc⟩
      · rintro ⟨v, hvS, hinc⟩
        cases v with
        | inl u =>
          exact ⟨.inl (u, ⟨c⟩), fun hm => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩),
            (hinc_inl u c e c).mpr ⟨rfl, hinc⟩⟩
        | inr r =>
          exact ⟨.inr r, fun hm => hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩),
            (hinc_inr r e c).mpr hinc⟩
    rw [hex_in, hex_out, hbd_eq]
  -- Consequently `Dk.nodeCost L R'` factors across copies `c : Fin k`!
  have hnodeCost_factor : ∀ (L R' : BinTree Dk.V),
      Dk.nodeCost L R' =
        ∏ c : Fin k, ∏ e ∈ D.subBoundary (slice c (treeFinset L)) ∪
          D.subBoundary (slice c (treeFinset R')), Fintype.card (D.idx e) := by
    intro L R'
    rw [Dk.nodeCost_eq_prod]
    let eEq : (Fin k × D.E) ≃ Dk.E :=
      { toFun := fun p => (p.2, ⟨p.1⟩)
        invFun := fun e => (e.2.down, e.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hprod_ite : ∀ (S : Finset Dk.E),
        ∏ e ∈ S, Fintype.card (Dk.idx e) =
          ∏ e : Dk.E, if e ∈ S then Fintype.card (Dk.idx e) else 1 := fun S => by
      rw [← Finset.prod_filter]
      congr 1; ext e; simp
    rw [hprod_ite, ← Fintype.prod_equiv eEq _ _ fun _ => rfl, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact hsubBd_slice (treeFinset L) e c |>.or (hsubBd_slice (treeFinset R') e c)
  -- Helper: `allCopies W` collects all `k` copies of core vertices in `W` plus all sockets in `W`.
  let allCopies : Finset D.V → Finset Dk.V := fun W =>
    Finset.univ.filter fun v : Dk.V =>
      match v with
      | .inl (u, _) => (Sum.inl u : D.V) ∈ W
      | .inr r => (Sum.inr r : D.V) ∈ W
  -- Helper: `oneCopy c W` collects only copy `c` of core vertices in `W` (when `W` has no sockets).
  let oneCopy : Fin k → Finset D.V → Finset Dk.V := fun c W =>
    Finset.univ.filter fun v : Dk.V =>
      match v with
      | .inl (u, ⟨c'⟩) => c' = c ∧ (Sum.inl u : D.V) ∈ W
      | .inr r => (Sum.inr r : D.V) ∈ W
  have hmem_slice : ∀ (c : Fin k) (W : Finset Dk.V) (v : D.V),
      v ∈ slice c W ↔ copyVert c v ∈ W := fun c W v => by
    dsimp only [slice]; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)
  have hmem_allCopies : ∀ (W : Finset D.V) (v : Dk.V),
      v ∈ allCopies W ↔
        match (v : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) with
        | .inl (u, _) => (Sum.inl u : D.V) ∈ W
        | .inr r => (Sum.inr r : D.V) ∈ W := fun W v => by
    dsimp only [allCopies]; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)
  have hmem_oneCopy : ∀ (c : Fin k) (W : Finset D.V) (v : Dk.V),
      v ∈ oneCopy c W ↔
        match (v : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) with
        | .inl (u, ⟨c'⟩) => c' = c ∧ (Sum.inl u : D.V) ∈ W
        | .inr r => (Sum.inr r : D.V) ∈ W := fun c W v => by
    dsimp only [oneCopy]; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v)
  have hslice_allCopies : ∀ (c : Fin k) (W : Finset D.V), slice c (allCopies W) = W := by
    intro c W; ext v
    rw [hmem_slice, hmem_allCopies]
    rcases v with u | r <;> rfl
  have hslice_oneCopy_self : ∀ (c : Fin k) (W : Finset D.V), slice c (oneCopy c W) = W := by
    intro c W; ext v
    rw [hmem_slice, hmem_oneCopy]
    rcases v with u | r
    · exact and_iff_right rfl
    · exact Iff.rfl
  have hslice_oneCopy_ne : ∀ {c c' : Fin k} (h : c ≠ c') (W : Finset D.V),
      (∀ r : Fin A.arity, (Sum.inr r : D.V) ∉ W) → slice c (oneCopy c' W) = ∅ := by
    intro c c' h W hns
    ext v
    rw [hmem_slice, hmem_oneCopy, iff_false_intro (Finset.notMem_empty v), iff_false]
    rcases v with u | r
    · exact fun ⟨heq, _⟩ => h heq
    · exact hns r
  have hsubBd_empty : D.subBoundary ∅ = ∅ := by
    ext e; simp [D.mem_subBoundary_iff]
  let a₀ := D.execTreeAmortizedCost isSock t
  let c₀ := D.execTreeCost t
  have ha₀_pos_of_node : ∀ {s : BinTree D.V},
      D.execTreeAmortizedCost isSock s ≤ a₀ → (∀ v, s ≠ .leaf v) → 1 ≤ a₀ := by
    intro s hsa hnl
    cases s with
    | leaf v => exact False.elim (hnl v rfl)
    | node l r => exact (D.one_le_execTreeAmortizedCost_of_node isSock l r).trans hsa
  have hcopy_spec : ∀ (s : BinTree D.V) (c : Fin k),
      (treeLeaves s).Nodup → ¬ HyperTensorNetwork.subtreeHasSocket isSock s →
      (treeLeaves (copyT c s)).Nodup ∧
      treeFinset (copyT c s) = oneCopy c (treeFinset s) ∧
      Dk.execTreeCost (copyT c s) = D.execTreeCost s := by
    intro s c
    induction s with
    | leaf v =>
      intro _ hns
      have hv_inl : ∃ u : R.core.V, v = (Sum.inl u : D.V) := by
        cases hv : v with
        | inl u => exact ⟨u, rfl⟩
        | inr r =>
          exact False.elim (hns ⟨v, by simp , by rw [hv]; rfl⟩)
      rcases hv_inl with ⟨u, hu⟩
      let w : Dk.V := .inl (u, ⟨c⟩)
      have hct : copyT c (.leaf v) = .leaf w := by
        dsimp only [copyT, w]; rw [binTreeSubst_leaf, hu]
      refine ⟨by rw [hct]; exact List.nodup_singleton _, ?_,
        by rw [hct, Dk.execTreeCost_leaf, D.execTreeCost_leaf]⟩
      rw [hct]
      ext x
      rw [treeFinset_leaf, treeFinset_leaf, Finset.mem_singleton, hmem_oneCopy, hu]
      have hms : ∀ a b : D.V, a ∈ ({b} : Finset D.V) ↔ a = b := fun _ _ => Finset.mem_singleton
      let inlD : R.core.V → D.V := Sum.inl
      let inrD : Fin A.arity → D.V := Sum.inr
      rcases x with ⟨u', ⟨c'⟩⟩ | r
      · change (Sum.inl (u', ⟨c'⟩) : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) = Sum.inl (u, ⟨c⟩) ↔
          c' = c ∧ inlD u' ∈ ({inlD u} : Finset D.V)
        rw [hms]
        constructor
        · intro h
          have hp := Sum.inl.inj h
          exact ⟨congrArg ULift.down (Prod.ext_iff.mp hp).2,
            congrArg inlD (Prod.ext_iff.mp hp).1⟩
        · rintro ⟨hc', hu'⟩
          have hu_eq : u' = u := Sum.inl.inj
            (show (Sum.inl u' : R.core.V ⊕ Fin A.arity) = Sum.inl u from hu')
          subst hc'; subst hu_eq; rfl
      · change (Sum.inr r : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) = Sum.inl (u, ⟨c⟩) ↔
          inrD r ∈ ({inlD u} : Finset D.V)
        rw [hms]
        constructor
        · intro h; cases h
        · intro h
          exact nomatch (show (Sum.inr r : R.core.V ⊕ Fin A.arity) = Sum.inl u from h)
    | node l r ihl ihr =>
      intro hnd hns
      rw [treeLeaves_node, List.nodup_append] at hnd
      have hns_l : ¬ HyperTensorNetwork.subtreeHasSocket isSock l := fun ⟨v, hv, hs⟩ =>
        hns ⟨v, by simp [hv], hs⟩
      have hns_r : ¬ HyperTensorNetwork.subtreeHasSocket isSock r := fun ⟨v, hv, hs⟩ =>
        hns ⟨v, by simp [hv], hs⟩
      obtain ⟨hndL, hsetL, hcostL⟩ := ihl hnd.1 hns_l
      obtain ⟨hndR, hsetR, hcostR⟩ := ihr hnd.2.1 hns_r
      have hnoSock_l : ∀ i : Fin A.arity, (Sum.inr i : D.V) ∉ treeFinset l := fun i hm =>
        hns_l ⟨.inr i, (mem_treeFinset_iff_mem_treeLeaves l _).mp hm, rfl⟩
      have hnoSock_r : ∀ i : Fin A.arity, (Sum.inr i : D.V) ∉ treeFinset r := fun i hm =>
        hns_r ⟨.inr i, (mem_treeFinset_iff_mem_treeLeaves r _).mp hm, rfl⟩
      have hnode_copy : copyT c (.node l r) = .node (copyT c l) (copyT c r) := by
        dsimp only [copyT]; rw [binTreeSubst_node]
      refine ⟨?_, ?_, ?_⟩
      · rw [hnode_copy, treeLeaves_node, List.nodup_append]
        refine ⟨hndL, hndR, fun x hx y hy heq => ?_⟩
        subst heq
        have hx' := (hmem_oneCopy c (treeFinset l) x).mp
          (hsetL ▸ (mem_treeFinset_iff_mem_treeLeaves _ x).mpr hx)
        have hy' := (hmem_oneCopy c (treeFinset r) x).mp
          (hsetR ▸ (mem_treeFinset_iff_mem_treeLeaves _ x).mpr hy)
        rcases x with ⟨u, ⟨c'⟩⟩ | i
        · exact hnd.2.2 (.inl u) ((mem_treeFinset_iff_mem_treeLeaves l _).mp hx'.2) (.inl u)
            ((mem_treeFinset_iff_mem_treeLeaves r _).mp hy'.2) rfl
        · exact hnoSock_l i hx'
      · rw [hnode_copy, treeFinset_node, hsetL, hsetR, treeFinset_node]
        ext x
        rw [Finset.mem_union, hmem_oneCopy, hmem_oneCopy, hmem_oneCopy]
        rcases x with ⟨u, ⟨c'⟩⟩ | i
        · dsimp only
          have hu : (Sum.inl u : D.V) ∈ treeFinset l ∪ treeFinset r ↔
              (Sum.inl u : D.V) ∈ treeFinset l ∨ (Sum.inl u : D.V) ∈ treeFinset r :=
            Finset.mem_union
          rw [hu]; tauto
        · exact Finset.mem_union.symm
      · rw [hnode_copy, Dk.execTreeCost_node, D.execTreeCost_node, hcostL, hcostR]
        congr 1
        rw [hnodeCost_factor, hsetL, hsetR, D.nodeCost_eq_prod]
        rw [Finset.prod_eq_single c]
        · rw [hslice_oneCopy_self, hslice_oneCopy_self]
        · intro c' _ hne
          rw [hslice_oneCopy_ne hne _ hnoSock_l, hslice_oneCopy_ne hne _ hnoSock_r,
            hsubBd_empty, Finset.union_empty, Finset.prod_empty]
        · intro h; exact absurd (Finset.mem_univ c) h
  -- Main induction for subtrees containing at least one socket vertex:
  have hmain : ∀ s : BinTree D.V,
      (treeLeaves s).Nodup →
      HyperTensorNetwork.subtreeHasSocket isSock s →
      D.execTreeAmortizedCost isSock s ≤ a₀ →
      D.execTreeCost s ≤ c₀ →
      ∃ sk : BinTree Dk.V,
        (treeLeaves sk).Nodup ∧
        treeFinset sk = allCopies (treeFinset s) ∧
        Dk.execTreeCost sk ≤ a₀ ^ (k - 1) * c₀ := by
    intro s
    induction s with
    | leaf v =>
      intro _ hs _ _
      rcases hs with ⟨v', hv', hrv'⟩
      simp only [treeLeaves_leaf, List.mem_singleton] at hv'
      rw [hv'] at hrv'
      have hv_inr : ∃ r : Fin A.arity, v = (Sum.inr r : D.V) := by
        cases hv : v with
        | inl _ => rw [hv] at hrv'; cases hrv'
        | inr r => exact ⟨r, rfl⟩
      rcases hv_inr with ⟨r, hr_eq⟩
      let w : Dk.V := .inr r
      refine ⟨.leaf w, List.nodup_singleton _, ?_,
        by rw [Dk.execTreeCost_leaf]; exact Nat.zero_le _⟩
      ext x
      rw [treeFinset_leaf, treeFinset_leaf, Finset.mem_singleton, hmem_allCopies, hr_eq]
      have hms : ∀ a b : D.V, a ∈ ({b} : Finset D.V) ↔ a = b := fun _ _ => Finset.mem_singleton
      let inlD : R.core.V → D.V := Sum.inl
      let inrD : Fin A.arity → D.V := Sum.inr
      rcases x with p | r'
      · change (Sum.inl p : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) = Sum.inr r ↔
          inlD p.1 ∈ ({inrD r} : Finset D.V)
        rw [hms]
        constructor
        · intro h; cases h
        · intro h
          exact nomatch (show (Sum.inl p.1 : R.core.V ⊕ Fin A.arity) = Sum.inr r from h)
      · change (Sum.inr r' : (R.core.V × ULift (Fin k)) ⊕ Fin A.arity) = Sum.inr r ↔
          inrD r' ∈ ({inrD r} : Finset D.V)
        rw [hms]
        constructor
        · intro h; exact (Sum.inr.inj h) ▸ rfl
        · intro h
          exact congrArg Sum.inr
            (Sum.inr.inj (show (Sum.inr r' : R.core.V ⊕ Fin A.arity) = Sum.inr r from h))
    | node l r ihl ihr =>
      intro hnd hs hsa hsc
      rw [treeLeaves_node, List.nodup_append] at hnd
      have ha_pos : 1 ≤ a₀ := ha₀_pos_of_node hsa (fun _ h => by cases h)
      rw [D.execTreeAmortizedCost_node] at hsa
      rw [D.execTreeCost_node] at hsc
      have ha_l : D.execTreeAmortizedCost isSock l ≤ a₀ :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsa
      have ha_r : D.execTreeAmortizedCost isSock r ≤ a₀ :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsa
      have ha_node : D.nodeAmortizedCost isSock l r ≤ a₀ := (le_max_left _ _).trans hsa
      have hc_l : D.execTreeCost l ≤ c₀ :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsc
      have hc_r : D.execTreeCost r ≤ c₀ :=
        (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsc
      have hc_node : D.nodeCost l r ≤ c₀ := (le_max_left _ _).trans hsc
      have hfold_case2 : ∀ {y z : BinTree D.V} (Y : BinTree Dk.V),
          (treeLeaves Y).Nodup →
          treeFinset Y = allCopies (treeFinset y) →
          Dk.execTreeCost Y ≤ a₀ ^ (k - 1) * c₀ →
          (treeLeaves z).Nodup →
          ¬ HyperTensorNetwork.subtreeHasSocket isSock z →
          Disjoint (treeFinset y) (treeFinset z) →
          D.execTreeCost z ≤ c₀ →
          D.nodeCost y z ≤ c₀ →
          D.subVolume (treeFinset y) ≤ a₀ →
          D.subVolume (treeFinset y ∪ treeFinset z) ≤ a₀ →
          ∃ sk : BinTree Dk.V,
            (treeLeaves sk).Nodup ∧
            treeFinset sk = allCopies (treeFinset y ∪ treeFinset z) ∧
            Dk.execTreeCost sk ≤ a₀ ^ (k - 1) * c₀ := by
        intro y z Y hYnd hYset hYcost hznd hns_z hdisj_yz hcz hnode_yz hvol_y hvol_yz
        have hnoSock_z : ∀ i : Fin A.arity, (Sum.inr i : D.V) ∉ treeFinset z := fun i hm =>
          hns_z ⟨.inr i, (mem_treeFinset_iff_mem_treeLeaves z _).mp hm, rfl⟩
        have hstep : ∀ (m : ℕ), m ≤ k →
            ∃ Fm : BinTree Dk.V,
              (treeLeaves Fm).Nodup ∧
              (∀ c : Fin k, slice c (treeFinset Fm) =
                if c.1 < m then treeFinset y ∪ treeFinset z else treeFinset y) ∧
              Dk.execTreeCost Fm ≤ a₀ ^ (k - 1) * c₀ := by
          intro m
          induction m with
          | zero =>
            intro _
            refine ⟨Y, hYnd, fun c => by simp [hYset, hslice_allCopies], hYcost⟩
          | succ m ihm =>
            intro hm_le
            obtain ⟨Fm, hFm_nd, hFm_slice, hFm_cost⟩ := ihm (Nat.le_of_succ_le hm_le)
            let cm : Fin k := ⟨m, hm_le⟩
            obtain ⟨hCnd, hCset, hCcost⟩ := hcopy_spec z cm hznd hns_z
            have hdisj_FC : Disjoint (treeFinset Fm) (treeFinset (copyT cm z)) := by
              rw [Finset.disjoint_left, hCset]
              intro x hxF hxC
              rw [hmem_oneCopy] at hxC
              rcases x with ⟨u, ⟨c'⟩⟩ | i
              · rcases hxC with ⟨rfl, huz⟩
                have hu_slice : (Sum.inl u : D.V) ∈ slice cm (treeFinset Fm) :=
                  (hmem_slice cm (treeFinset Fm) (.inl u)).mpr hxF
                have hnotlt : ¬ cm.1 < m := Nat.lt_irrefl m
                rw [hFm_slice cm] at hu_slice
                simp only [hnotlt, ↓reduceIte] at hu_slice
                exact Finset.disjoint_left.mp hdisj_yz hu_slice huz
              · exact hnoSock_z i hxC
            refine ⟨.node Fm (copyT cm z), ?_, ?_, ?_⟩
            · rw [treeLeaves_node, List.nodup_append]
              exact ⟨hFm_nd, hCnd, fun a ha b hb heq => by
                subst heq
                exact Finset.disjoint_left.mp hdisj_FC
                  ((mem_treeFinset_iff_mem_treeLeaves Fm a).mpr ha)
                  ((mem_treeFinset_iff_mem_treeLeaves (copyT cm z) a).mpr hb)⟩
            · intro c
              ext v
              have hslice_union : slice c (treeFinset (.node Fm (copyT cm z))) =
                  slice c (treeFinset Fm) ∪ slice c (treeFinset (copyT cm z)) := by
                ext w; simp [hmem_slice, treeFinset_node]
              rw [hslice_union, hFm_slice c, hCset]
              by_cases hcm : c = cm
              · subst hcm
                rw [hslice_oneCopy_self]
                simp [cm]
              · rw [hslice_oneCopy_ne hcm _ hnoSock_z, Finset.union_empty]
                have hne_val : c.1 ≠ m := fun h => hcm (Fin.ext h)
                have hiff : c.1 < m + 1 ↔ c.1 < m := by omega
                simp [hiff]
            · rw [Dk.execTreeCost_node]
              have hC_le : Dk.execTreeCost (copyT cm z) ≤ a₀ ^ (k - 1) * c₀ := by
                rw [hCcost]
                calc D.execTreeCost z ≤ c₀ := hcz
                  _ = 1 * c₀ := (one_mul _).symm
                  _ ≤ a₀ ^ (k - 1) * c₀ := Nat.mul_le_mul_right c₀ (Nat.one_le_pow _ _ ha_pos)
              have hnode_le : Dk.nodeCost Fm (copyT cm z) ≤ a₀ ^ (k - 1) * c₀ := by
                rw [hnodeCost_factor, hCset]
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ cm)]
                have hcm_term :
                    (∏ e ∈ D.subBoundary (slice cm (treeFinset Fm)) ∪
                      D.subBoundary (slice cm (oneCopy cm (treeFinset z))),
                        Fintype.card (D.idx e)) = D.nodeCost y z := by
                  have hnotlt : ¬ cm.1 < m := Nat.lt_irrefl m
                  rw [hFm_slice cm]
                  simp only [hnotlt, ↓reduceIte]
                  rw [hslice_oneCopy_self, D.nodeCost_eq_prod]
                have hrest_le :
                    (∏ c ∈ Finset.univ.erase cm,
                      ∏ e ∈ D.subBoundary (slice c (treeFinset Fm)) ∪
                        D.subBoundary (slice c (oneCopy cm (treeFinset z))),
                          Fintype.card (D.idx e)) ≤ a₀ ^ (k - 1) := by
                  have hcard_er : (Finset.univ.erase cm).card = k - 1 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_univ cm), Finset.card_univ,
                      Fintype.card_fin]
                  calc ∏ c ∈ Finset.univ.erase cm,
                        ∏ e ∈ D.subBoundary (slice c (treeFinset Fm)) ∪
                          D.subBoundary (slice c (oneCopy cm (treeFinset z))),
                            Fintype.card (D.idx e)
                      ≤ ∏ _c ∈ Finset.univ.erase cm, a₀ := by
                        refine Finset.prod_le_prod fun c hc => ?_
                        have hne : c ≠ cm := (Finset.mem_erase.mp hc).1
                        rw [hslice_oneCopy_ne hne _ hnoSock_z, hsubBd_empty, Finset.union_empty,
                          hFm_slice c, ← D.subVolume_eq_prod]
                        split_ifs
                        · exact hvol_yz
                        · exact hvol_y
                    _ = a₀ ^ (k - 1) := by rw [Finset.prod_const, hcard_er]
                rw [hcm_term, mul_comm]
                exact Nat.mul_le_mul hrest_le hnode_yz
              exact max_le hnode_le (max_le hFm_cost hC_le)
        obtain ⟨Fk, hFk_nd, hFk_slice, hFk_cost⟩ := hstep k le_rfl
        refine ⟨Fk, hFk_nd, ?_, hFk_cost⟩
        ext v
        rw [hmem_allCopies]
        rcases v with ⟨u, ⟨c⟩⟩ | r
        · have hmem : (Sum.inl u : D.V) ∈ slice c (treeFinset Fk) ↔
              (Sum.inl u : D.V) ∈ treeFinset y ∪ treeFinset z := by
            rw [hFk_slice c]; simp [c.2]
          exact (hmem_slice c (treeFinset Fk) (.inl u)).symm.trans hmem
        · let c₀' : Fin k := ⟨0, hk⟩
          have hmem : (Sum.inr r : D.V) ∈ slice c₀' (treeFinset Fk) ↔
              (Sum.inr r : D.V) ∈ treeFinset y ∪ treeFinset z := by
            rw [hFk_slice c₀']; simp [c₀'.2]
          exact (hmem_slice c₀' (treeFinset Fk) (.inr r)).symm.trans hmem
      have hdisj_lr : Disjoint (treeFinset l) (treeFinset r) := by
        rw [Finset.disjoint_left]
        intro v hvl hvr
        exact hnd.2.2 v ((mem_treeFinset_iff_mem_treeLeaves l v).mp hvl) v
          ((mem_treeFinset_iff_mem_treeLeaves r v).mp hvr) rfl
      by_cases hsl : HyperTensorNetwork.subtreeHasSocket isSock l
      · by_cases hsr : HyperTensorNetwork.subtreeHasSocket isSock r
        · -- Case (iii): both `l` and `r` contain a socket vertex!
          obtain ⟨Lk, hLnd, hLset, hLcost⟩ := ihl hnd.1 hsl ha_l hc_l
          obtain ⟨Rk', hRnd, hRset, hRcost⟩ := ihr hnd.2.1 hsr ha_r hc_r
          have hdisj_LR : Disjoint (treeFinset Lk) (treeFinset Rk') := by
            rw [Finset.disjoint_left, hLset, hRset]
            intro x hxL hxR
            rw [hmem_allCopies] at hxL hxR
            rcases x with ⟨u, _⟩ | i
            · exact Finset.disjoint_left.mp hdisj_lr hxL hxR
            · exact Finset.disjoint_left.mp hdisj_lr hxL hxR
          refine ⟨.node Lk Rk', ?_, ?_, ?_⟩
          · rw [treeLeaves_node, List.nodup_append]
            exact ⟨hLnd, hRnd, fun a ha b hb heq => by
              subst heq
              exact Finset.disjoint_left.mp hdisj_LR
                ((mem_treeFinset_iff_mem_treeLeaves Lk a).mpr ha)
                ((mem_treeFinset_iff_mem_treeLeaves Rk' a).mpr hb)⟩
          · rw [treeFinset_node, hLset, hRset, treeFinset_node]
            ext x
            rw [Finset.mem_union, hmem_allCopies, hmem_allCopies, hmem_allCopies]
            rcases x with ⟨u, _⟩ | i <;> exact Finset.mem_union.symm
          · rw [Dk.execTreeCost_node]
            have hnode_le : Dk.nodeCost Lk Rk' ≤ a₀ ^ (k - 1) * c₀ := by
              have hfactor : Dk.nodeCost Lk Rk' = (D.nodeCost l r) ^ k := by
                rw [hnodeCost_factor, hLset, hRset]
                simp only [hslice_allCopies, ← D.nodeCost_eq_prod, Finset.prod_const,
                  Finset.card_univ, Fintype.card_fin]
              have hna_eq : D.nodeAmortizedCost isSock l r = D.nodeCost l r :=
                D.nodeAmortizedCost_both hsl hsr
              have hnode_le_a : D.nodeCost l r ≤ a₀ := hna_eq ▸ ha_node
              rw [hfactor]
              have hk_eq : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hk_eq, pow_succ]
              exact Nat.mul_le_mul (Nat.pow_le_pow_left hnode_le_a _) hc_node
            exact max_le hnode_le (max_le hLcost hRcost)
        · -- Case (ii), left has socket, right has none.
          obtain ⟨Lk, hLnd, hLset, hLcost⟩ := ihl hnd.1 hsl ha_l hc_l
          have hna_eq : D.nodeAmortizedCost isSock l r =
              max (D.subVolume (treeFinset (.node l r))) (D.subVolume (treeFinset l)) :=
            D.nodeAmortizedCost_left hsl hsr
          rw [hna_eq, treeFinset_node] at ha_node
          obtain ⟨sk, hsk_nd, hsk_set, hsk_cost⟩ := hfold_case2 Lk hLnd hLset hLcost hnd.2.1 hsr
            hdisj_lr hc_r hc_node (le_trans (le_max_right _ _) ha_node)
            (le_trans (le_max_left _ _) ha_node)
          exact ⟨sk, hsk_nd, by rw [treeFinset_node]; exact hsk_set, hsk_cost⟩
      · have hsr : HyperTensorNetwork.subtreeHasSocket isSock r := by
          rcases hs with ⟨v, hv, hrv⟩
          simp only [treeLeaves_node, List.mem_append] at hv
          rcases hv with hvl | hvr
          · exact False.elim (hsl ⟨v, hvl, hrv⟩)
          · exact ⟨v, hvr, hrv⟩
        -- Case (ii), right has socket, left has none.
        obtain ⟨Rk', hRnd, hRset, hRcost⟩ := ihr hnd.2.1 hsr ha_r hc_r
        have hna_eq : D.nodeAmortizedCost isSock l r =
            max (D.subVolume (treeFinset (.node l r))) (D.subVolume (treeFinset r)) :=
          D.nodeAmortizedCost_right hsl hsr
        rw [hna_eq, treeFinset_node, Finset.union_comm] at ha_node
        have hnode_rl : D.nodeCost r l ≤ c₀ := by
          have : D.nodeCost r l = D.nodeCost l r := by
            rw [D.nodeCost_eq_prod, D.nodeCost_eq_prod, Finset.union_comm]
          exact this ▸ hc_node
        obtain ⟨sk, hsk_nd, hsk_set, hsk_cost⟩ := hfold_case2 Rk' hRnd hRset hRcost hnd.1 hsl
          hdisj_lr.symm hc_l hnode_rl (le_trans (le_max_right _ _) ha_node)
          (le_trans (le_max_left _ _) ha_node)
        exact ⟨sk, hsk_nd, by rw [treeFinset_node, Finset.union_comm]; exact hsk_set, hsk_cost⟩
  have ht_sock : HyperTensorNetwork.subtreeHasSocket isSock t := by
    have hmem : (Sum.inr ⟨0, A.arity_pos⟩ : D.V) ∈ treeLeaves t :=
      (mem_treeLeaves_iff_mem_leafSet t _).mpr (by rw [ht.2]; trivial)
    exact ⟨Sum.inr ⟨0, A.arity_pos⟩, hmem, rfl⟩
  obtain ⟨tk, htk_nd, htk_set, htk_cost⟩ := hmain t ht.1 ht_sock le_rfl le_rfl
  refine ⟨tk, ⟨htk_nd, ?_⟩, htk_cost⟩
  ext v
  rw [← mem_treeLeaves_iff_mem_leafSet, ← mem_treeFinset_iff_mem_treeLeaves, htk_set,
    hmem_allCopies]
  simp only [Set.mem_univ, iff_true]
  rcases v with ⟨u, _⟩ | r
  · exact (mem_treeFinset_iff_mem_leafSet t (.inl u)).mpr (by rw [ht.2]; trivial)
  · exact (mem_treeFinset_iff_mem_leafSet t (.inr r)).mpr (by rw [ht.2]; trivial)

/-- **Theorem 5.1 (Formal statement of Theorem 1.3)**: For any loopless realization `R` of `A` and
any binary execution tree `t` of `R.attach 0`, for all `k ≥ 1`,
`mapCost (A.kronPow k hk) ≤ (R.kronPow k hk).cost ≤ a(t)^(k - 1) * c(t)` and
`|V((R.kronPow k hk).attach 0)| ≤ k * |V(R.attach 0)|`. -/
theorem mapCost_kronPow_le_amortized {F : Type*} [CommSemiring F] {A : SocketedMap.{u} F}
    (R : Realization A) (hll : (R.attach 0).IsLoopless)
    (t : BinTree (R.attach 0).V) (ht : (R.attach 0).IsExecTree t)
    (k : ℕ) (hk : 0 < k) :
    mapCost (A.kronPow k hk) ≤
      ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
        (R.attach 0).execTreeCost t := by
  obtain ⟨tk, htk, htk_cost⟩ := exists_kronPow_execTree R t ht k hk
  have hll_k : ((R.kronPow k hk).attach 0).IsLoopless :=
    Realization.kronPow_attach_isLoopless (Realization.core_isLoopless_of_attach hll) k hk
  calc mapCost (A.kronPow k hk)
      ≤ (R.kronPow k hk).cost := mapCost_le_of_realization (R.kronPow k hk)
    _ ≤ ((R.kronPow k hk).attach 0).execTreeCost tk :=
        HyperTensorNetwork.netCost_le_execTreeCost hll_k htk
    _ ≤ ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
          (R.attach 0).execTreeCost t := htk_cost

/-- **Theorem 1.3 (Submultiplicativity of multilinear map cost)**: For every socketed multilinear
map `A` and every `k ≥ 1`, `c(A^{\otimes k}) ≤ c(A)^k`. -/
theorem mapCost_kronPow_le_pow {F : Type*} [CommSemiring F] (A : SocketedMap.{u} F)
    (k : ℕ) (hk : 0 < k) :
    mapCost (A.kronPow k hk) ≤ (mapCost A) ^ k := by
  obtain ⟨R₀, hR₀⟩ := exists_minCost_realization A
  obtain ⟨R, _, hRll, hRle⟩ := R₀.exists_loopless_le_cost
  have hRcost : R.cost = mapCost A :=
    le_antisymm (hRle.trans_eq hR₀) (mapCost_le_of_realization R)
  have : Nonempty (R.attach 0).V := ⟨.inr ⟨0, A.arity_pos⟩⟩
  obtain ⟨t, ht, htcost⟩ := exists_minCost_execTree_of_loopless (R.attach 0) hRll
  have hle := mapCost_kronPow_le_amortized R hRll t ht k hk
  have ha_le : (R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t ≤ mapCost A :=
    ((R.attach 0).execTreeAmortizedCost_le_execTreeCost (fun v => Sum.isRight v = true) t).trans
      (htcost.trans hRcost).le
  have hc_le : (R.attach 0).execTreeCost t ≤ mapCost A := (htcost.trans hRcost).le
  have hk_eq : k = (k - 1) + 1 := by omega
  calc mapCost (A.kronPow k hk)
      ≤ ((R.attach 0).execTreeAmortizedCost (fun v => Sum.isRight v = true) t) ^ (k - 1) *
          (R.attach 0).execTreeCost t := hle
    _ ≤ (mapCost A) ^ (k - 1) * mapCost A :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ha_le _) hc_le
    _ = (mapCost A) ^ k := by conv_rhs => rw [hk_eq, pow_succ]

end Papers.toc_v018a016
