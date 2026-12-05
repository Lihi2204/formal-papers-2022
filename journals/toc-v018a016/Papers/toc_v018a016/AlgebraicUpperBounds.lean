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

public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
public import Papers.toc_v018a016.ConcreteMaps
public import Papers.toc_v018a016.Submultiplicativity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Fast Fourier Transforms and Yates' Algorithm (§5.5–§5.6)

This module formalizes Yates' algorithm, the discrete Fourier transforms on `ℤ_{2^k}` and `ℤ_2^k`,
and the fast zeta and Möbius transforms from Sections 5.5 and 5.6 of Per Austrin, Petteri Kaski,
and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Yates' algorithm (§5.6)**: `linearMap`, `yates_kronPow_linear` via Theorem 5.1.
* **Lemma 5.8 (`lemma_5_8_dft_cyclic`)**: DFT on `ℤ_{2^k}` (`dftCyclicMap`, linked to `Cslib.dft`)
  in `execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 3 * 2^k * k` (`O(2^k k)` operations).
* **Lemma 5.9 (`lemma_5_9_dft_elemAbelian`)**: Walsh–Hadamard DFT on `ℤ_2^k` in
  `execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 2^{k+1} * k` (`O(2^k k)` operations).
* **Fast zeta & Möbius transforms (§5.6)**: `fast_zeta_transform`, `fast_mobius_transform` in
  `O(2^k k)` operations.
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Bit-vector encoding `(Fin k → Bool) ≃ Fin (2 ^ k)` -/

/-- Natural number encoded in little-endian binary by a `k`-bit vector `x : Fin k → Bool`. -/
@[expose] def bitsVal {k : ℕ} (x : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if x i then 2 ^ i.1 else 0

theorem bitsVal_lt {k : ℕ} (x : Fin k → Bool) : bitsVal x < 2 ^ k := by
  induction k with
  | zero => simp [bitsVal]
  | succ m ih =>
    rw [bitsVal, Fin.sum_univ_castSucc]
    have hlt := ih (fun i => x i.castSucc)
    dsimp only [bitsVal] at hlt
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    cases x (Fin.last m) <;> simp only [Fin.val_castSucc, Fin.val_last, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero] <;> omega

theorem bitsVal_testBit {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    (bitsVal x).testBit i.1 = x i := by
  induction k with
  | zero => exact i.elim0
  | succ m ih =>
    rw [bitsVal, Fin.sum_univ_succ]
    have hsum : (∑ j : Fin m, if x j.succ then 2 ^ (j.succ : ℕ) else 0) =
        2 * bitsVal (fun j => x j.succ) := by
      rw [bitsVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]
      split_ifs <;> ring
    rw [hsum]
    simp only [Fin.val_zero, pow_zero]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp
    · intro j
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * bitsVal (fun t => x t.succ)) / 2 =
          bitsVal (fun t => x t.succ) := by
        cases x 0
        · simp
        · simp; omega
      rw [hdiv]
      exact ih (fun t => x t.succ) j

theorem bitsVal_of_testBit {k : ℕ} (n : ℕ) (hn : n < 2 ^ k) :
    bitsVal (fun i : Fin k => n.testBit i.1) = n := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at hn; simp [bitsVal]; omega
  | succ m ih =>
    rw [bitsVal, Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ m := by
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
      omega
    have hsum : (∑ i : Fin m, if n.testBit (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
        2 * bitsVal (fun i : Fin m => (n / 2).testBit i.1) := by
      rw [bitsVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ]
      split_ifs <;> ring
    rw [hsum, ih (n / 2) hdiv]
    simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Canonical little-endian bijection between `k`-bit vectors and `Fin (2 ^ k)`. -/
@[expose] def bitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun x := ⟨bitsVal x, bitsVal_lt x⟩
  invFun m i := m.1.testBit i.1
  left_inv x := funext fun i => bitsVal_testBit x i
  right_inv m := Fin.ext (bitsVal_of_testBit m.1 m.2)

/-- Underlying natural number of `bitsEquiv k x`. -/
@[simp]
theorem bitsEquiv_apply_val {k : ℕ} (x : Fin k → Bool) : (bitsEquiv k x : ℕ) = bitsVal x := rfl

/-! ### Section 5.6: Yates' algorithm for Kronecker powers of linear maps -/

/-- The 1-linear socketed map `x ↦ M *ᵥ x` for a `t × s` matrix `M` (`s, t ≥ 1`). -/
@[expose] noncomputable def linearMap (F : Type*) [CommSemiring F] (s t : ℕ)
    (hs : 0 < s) (ht : 0 < t) (M : Matrix (Fin t) (Fin s) F) : SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ 1 Nat.one_pos
    (fun _ => PUnit.{1}) inferInstance inferInstance (fun _ => ⟨PUnit.unit⟩)
    PUnit.{1} inferInstance inferInstance
    (fun _ _ => Fin s) inferInstance inferInstance (fun _ _ => ⟨⟨0, hs⟩⟩)
    (fun _ => Fin t) inferInstance inferInstance (fun _ => ⟨⟨0, ht⟩⟩)
    fun j j' => M (j' PUnit.unit) (j 0 PUnit.unit)

/-- Fine-grained tensor of `linearMap`. -/
theorem hatTensor_linearMap {F : Type*} [CommSemiring F] {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (M : Matrix (Fin t) (Fin s) F)
    (j : ∀ _ : Fin 1, Position PUnit.{1} (fun _ => Fin s))
    (j' : Position PUnit.{1} (fun _ => Fin t)) :
    (linearMap F s t hs ht M).hatTensor ((linearMap F s t hs ht M).combinePos j j') =
      M (j' PUnit.unit) (j 0 PUnit.unit) := by
  let _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- `linearMap` evaluates matrix-vector multiplication `M *ᵥ x`. -/
theorem linearMap_apply {F : Type*} [CommSemiring F] {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (M : Matrix (Fin t) (Fin s) F) (x : Fin s → F) (i : Fin t) :
    (linearMap F s t hs ht M).map (fun _ p => x (p PUnit.unit)) (fun _ => i) =
      M.mulVec x i := by
  classical
  change (∑ j : (∀ _ : Fin 1, Position PUnit.{1} (fun _ => Fin s)),
    M i (j 0 PUnit.unit) * ∏ k : Fin 1, x (j k PUnit.unit)) = ∑ a : Fin s, M i a * x a
  let e : Fin s ≃ (∀ _ : Fin 1, Position PUnit.{1} (fun _ => Fin s)) :=
    { toFun := fun a _ _ => a
      invFun := fun j => j 0 PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun j => funext fun k => funext fun u => by
        rw [Fin.fin_one_eq_zero k] }
  refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
  simp [e]

/-- 1-vertex core network realizing `linearMap F s t hs ht M` with 0 internal modes. -/
@[expose] noncomputable def linearMapCore (F : Type*) (s t : ℕ)
    (hs : 0 < s) (ht : 0 < t) (M : Matrix (Fin t) (Fin s) F) : HyperTensorNetwork.{0} F where
  V := PUnit.{1}
  E := Bool
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc _ _ := True
  decInc _ _ := inferInstance
  boundary _ := True
  decBoundary _ := inferInstance
  nondeg _ := ⟨PUnit.unit, True.intro⟩
  idx := fun b => match b with | false => Fin s | true => Fin t
  fintypeIdx := fun b => match b with | false => inferInstance | true => inferInstance
  decEqIdx := fun b => match b with | false => inferInstance | true => inferInstance
  nonemptyIdx := fun b => match b with | false => ⟨⟨0, hs⟩⟩ | true => ⟨⟨0, ht⟩⟩
  tensor _ x := M (x ⟨true, True.intro⟩) (x ⟨false, True.intro⟩)

/-- 1-vertex core realization of `linearMap F s t hs ht M`. -/
@[expose] noncomputable def linearMapRealization (F : Type*) [CommSemiring F] (s t : ℕ)
    (hs : 0 < s) (ht : 0 < t) (M : Matrix (Fin t) (Fin s) F) :
    Realization (linearMap F s t hs ht M) :=
  let A := linearMap F s t hs ht M
  { core := linearMapCore F s t hs ht M
    boundaryEquiv :=
      { toFun := fun ⟨b, _⟩ => match b with
          | false => .inl ⟨(0 : Fin 1), PUnit.unit⟩
          | true => .inr PUnit.unit
        invFun := fun a => match a with
          | .inl _ => ⟨false, True.intro⟩
          | .inr _ => ⟨true, True.intro⟩
        left_inv := fun ⟨b, _⟩ => by cases b <;> rfl
        right_inv := fun a => by
          cases a with
          | inl q => rcases q with ⟨k, u⟩; rw [Fin.fin_one_eq_zero k]; cases u; rfl
          | inr u => cases u; rfl }
    idxEquiv := fun ⟨b, _⟩ => match b with
      | false => Equiv.refl (Fin s)
      | true => Equiv.refl (Fin t)
    value_eq := fun x => by
      classical
      let core := linearMapCore F s t hs ht M
      let bPos : Position core.BoundaryMode (fun e => core.idx e.1) := fun ⟨b, _⟩ =>
        match b with
        | false => x (.inl ⟨(0 : Fin 1), PUnit.unit⟩)
        | true => x (.inr PUnit.unit)
      refine (congrArg core.value (show _ = bPos from funext fun ⟨b, _⟩ => by
        cases b <;> rfl)).trans ?_
      rw [core.value_eq_sum_prod]
      have hemp : IsEmpty core.InternalMode := ⟨fun ⟨_, h⟩ => h True.intro⟩
      let eInt : PUnit.{1} ≃ Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun _ e => hemp.elim e
          invFun := fun _ => PUnit.unit
          left_inv := fun u => by cases u; rfl
          right_inv := fun y => funext fun e => hemp.elim e }
      let _ := core.fintypeE
      let _ := core.fintypeIdx
      rw [← Fintype.sum_equiv eInt _ _ fun _ => rfl]
      have hterm : core.tensor PUnit.unit
          (fun e => core.combinePos bPos (eInt PUnit.unit) e.1) =
          M (x (.inr PUnit.unit)) (x (.inl ⟨(0 : Fin 1), PUnit.unit⟩)) := by
        have hf : core.combinePos bPos (eInt PUnit.unit) false =
            x (.inl ⟨(0 : Fin 1), PUnit.unit⟩) := by
          rw [core.combinePos_of_boundary bPos _ (e := false) True.intro]
        have ht' : core.combinePos bPos (eInt PUnit.unit) true = x (.inr PUnit.unit) := by
          rw [core.combinePos_of_boundary bPos _ (e := true) True.intro]
        change M (core.combinePos bPos (eInt PUnit.unit) true)
          (core.combinePos bPos (eInt PUnit.unit) false) = _
        rw [hf, ht']
      rw [Fintype.sum_unique]
      change (∏ v : PUnit.{1},
        core.tensor v (fun e => core.combinePos bPos (eInt PUnit.unit) e.1)) = _
      rw [Fintype.prod_unique, hterm]
      let j : ∀ _ : Fin 1, Position PUnit.{1} (fun _ => Fin s) :=
        fun k _ => x (.inl ⟨k, PUnit.unit⟩)
      let j' : Position PUnit.{1} (fun _ => Fin t) := fun _ => x (.inr PUnit.unit)
      have hx : x = A.combinePos j j' := by
        funext e
        cases e with
        | inl q => rcases q with ⟨k, u⟩; cases u; rfl
        | inr u => cases u; rfl
      rw [hx]
      exact (hatTensor_linearMap hs ht M j j').symm }

/-- **Section 5.6 (Yates' algorithm)**: For any `t × s` matrix `M` (`s, t ≥ 1`) and `k ≥ 1`,
`(linearMap F s t hs ht M).kronPow k hk` admits a loopless tensor network execution with
`k + 1` vertices, `execTreeCost ≤ (max s t)^(k - 1) * (s * t)`, and
`execTreeOpCount ≤ k * ((max s t)^(k - 1) * (s * t))`. -/
theorem yates_kronPow_linear {F : Type*} [CommSemiring F] {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (M : Matrix (Fin t) (Fin s) F) (k : ℕ) (hk : 0 < k) :
    let Rk := (linearMapRealization F s t hs ht M).kronPow k hk
    let Dk := Rk.attach 0
    Dk.IsLoopless ∧
    ∃ tk : BinTree Dk.V, Dk.IsExecTree tk ∧
      Rk.cost ≤ (max s t) ^ (k - 1) * (s * t) ∧
      Dk.execTreeCost tk ≤ (max s t) ^ (k - 1) * (s * t) ∧
      Dk.execTreeOpCount tk ≤ k * ((max s t) ^ (k - 1) * (s * t)) := by
  classical
  let R := linearMapRealization F s t hs ht M
  let D := R.attach 0
  have hcore_ll : R.core.IsLoopless := fun e ⟨hnb, _⟩ => hnb True.intro
  have hll : ((R.kronPow k hk).attach 0).IsLoopless :=
    Realization.kronPow_attach_isLoopless hcore_ll k hk
  let inlD : D.V := Sum.inl PUnit.unit
  let inrD : D.V := Sum.inr (0 : Fin 1)
  let t0 : BinTree D.V := .node (.leaf inrD) (.leaf inlD)
  let eF : D.E := false
  let eT : D.E := true
  have hne_FT : eF ≠ eT := fun h => by dsimp only [eF, eT] at h; cases h
  have hbd_D : ∀ e : D.E, D.boundary e ↔ e = eT := fun e => by
    refine (R.isOutputMode_iff (e := (e : R.core.E))).trans ?_
    cases e with
    | false => exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun h => by dsimp only [eT] at h; cases h)⟩
    | true => exact ⟨fun _ => rfl, fun _ => ⟨True.intro, PUnit.unit, rfl⟩⟩
  have hinc_in : ∀ e : D.E, D.inc inrD e ↔ e = eF := fun e => by
    let k0 : Fin (linearMap F s t hs ht M).arity := (0 : Fin 1)
    refine (R.isInputMode_iff (k := k0) (e := (e : R.core.E))).trans ?_
    cases e with
    | false => exact ⟨fun _ => rfl, fun _ => ⟨True.intro, PUnit.unit, rfl⟩⟩
    | true => exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun h => by dsimp only [eF] at h; cases h)⟩
  have hprod_mono : ∀ {S₁ S₂ : Finset D.E}, S₁ ⊆ S₂ →
      ∏ e ∈ S₁, Fintype.card (D.idx e) ≤ ∏ e ∈ S₂, Fintype.card (D.idx e) := fun hsub =>
    Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
      Fintype.card_pos_iff.mpr (D.nonemptyIdx e)
  have hsub_inr : D.subBoundary {inrD} ⊆ {eF} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.1 with ⟨v, hv, hinc⟩
    rw [Finset.mem_singleton] at hv; subst hv
    rw [hinc_in] at hinc; rw [hinc]; exact Finset.mem_singleton_self _
  have hsub_t0 : D.subBoundary (treeFinset t0) ⊆ {eT} := fun e he => by
    rw [D.mem_subBoundary_iff] at he
    rcases he.2 with hbd | ⟨w, hw, _⟩
    · rw [hbd_D] at hbd; rw [hbd]; exact Finset.mem_singleton_self _
    · exfalso; apply hw
      simp only [t0, treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton]
      cases w with
      | inl u => cases u; exact Or.inr rfl
      | inr j => rw [Fin.fin_one_eq_zero j]; exact Or.inl rfl
  have hcost0 : D.nodeCost (.leaf inrD) (.leaf inlD) ≤ s * t := by
    rw [D.nodeCost_eq_prod]
    calc ∏ e ∈ D.subBoundary (treeFinset (.leaf inrD)) ∪ D.subBoundary (treeFinset (.leaf inlD)),
          Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eF, eT} : Finset D.E), Fintype.card (D.idx e) :=
          hprod_mono fun e _ => by
            cases e with
            | false => exact Finset.mem_insert_self _ _
            | true => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      _ = s * t := by
          rw [Finset.prod_pair hne_FT]
          change Fintype.card (Fin s) * Fintype.card (Fin t) = s * t
          simp
  have hvol_inr : D.subVolume {inrD} ≤ s := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary {inrD}, Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eF} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_inr
      _ = s := by rw [Finset.prod_singleton]; exact Fintype.card_fin s
  have hvol_t0 : D.subVolume (treeFinset t0) ≤ t := by
    rw [D.subVolume_eq_prod]
    calc ∏ e ∈ D.subBoundary (treeFinset t0), Fintype.card (D.idx e)
        ≤ ∏ e ∈ ({eT} : Finset D.E), Fintype.card (D.idx e) := hprod_mono hsub_t0
      _ = t := by rw [Finset.prod_singleton]; exact Fintype.card_fin t
  have ht0_exec : D.IsExecTree t0 := by
    refine ⟨?_, ?_⟩
    · change [inrD, inlD].Nodup
      rw [List.nodup_cons]
      exact ⟨(fun h => by rw [List.mem_singleton] at h; dsimp only [inrD, inlD] at h; cases h),
        List.nodup_singleton _⟩
    · ext v
      simp only [t0, BinTree.leafSet_node, BinTree.leafSet_leaf, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_univ, iff_true]
      cases v with
      | inl u => cases u; exact Or.inr rfl
      | inr j => rw [Fin.fin_one_eq_zero j]; exact Or.inl rfl
  have ht0_cost : D.execTreeCost t0 ≤ s * t := by
    change D.execTreeCost (.node (.leaf inrD) (.leaf inlD)) ≤ s * t
    simp only [D.execTreeCost_node, D.execTreeCost_leaf]
    exact max_le hcost0 (by simp)
  have ht0_amort : D.execTreeAmortizedCost (fun v => Sum.isRight v = true) t0 ≤ max s t := by
    let isSock : D.V → Prop := fun v => Sum.isRight v = true
    have hs_r : HyperTensorNetwork.subtreeHasSocket isSock (.leaf inrD) :=
      ⟨inrD, by simp , rfl⟩
    have hns_l : ¬ HyperTensorNetwork.subtreeHasSocket isSock (.leaf inlD) := by
      rintro ⟨v, hv, h⟩
      simp only [treeLeaves_leaf, List.mem_singleton] at hv
      subst hv; cases h
    change D.execTreeAmortizedCost isSock (.node (.leaf inrD) (.leaf inlD)) ≤ max s t
    simp only [D.execTreeAmortizedCost_node, D.execTreeAmortizedCost_leaf]
    refine max_le ?_ (by simp)
    rw [D.nodeAmortizedCost_left hs_r hns_l, treeFinset_leaf]
    exact max_le (hvol_t0.trans (le_max_right _ _)) (hvol_inr.trans (le_max_left _ _))
  obtain ⟨tk, htk, htk_cost⟩ := exists_kronPow_execTree R t0 ht0_exec k hk
  let Rk := R.kronPow k hk
  let Dk := Rk.attach 0
  have hcost_f : Dk.execTreeCost tk ≤ (max s t) ^ (k - 1) * (s * t) :=
    htk_cost.trans (Nat.mul_le_mul (Nat.pow_le_pow_left ht0_amort _) ht0_cost)
  have hop_f : Dk.execTreeOpCount tk ≤ k * ((max s t) ^ (k - 1) * (s * t)) := by
    have hcard : Fintype.card Dk.V = k + 1 := by
      change Fintype.card ((PUnit.{1} × ULift.{0} (Fin k)) ⊕ Fin 1) = k + 1
      simp
    have hlen_pos : ∀ u : BinTree Dk.V, 1 ≤ (treeLeaves u).length := fun u => by
      induction u with
      | leaf _ => simp
      | node _ _ ihl _ => simp only [treeLeaves_node, List.length_append]; omega
    have hgen : ∀ (u : BinTree Dk.V),
        Dk.execTreeOpCount u ≤ ((treeLeaves u).length - 1) * Dk.execTreeCost u := by
      intro u
      induction u with
      | leaf _ => simp
      | node l r ihl ihr =>
        have hl1 : 1 ≤ (treeLeaves l).length := hlen_pos l
        have hr1 : 1 ≤ (treeLeaves r).length := hlen_pos r
        simp only [Dk.execTreeOpCount_node, Dk.execTreeCost_node, treeLeaves_node,
          List.length_append]
        set M := max (Dk.nodeCost l r) (max (Dk.execTreeCost l) (Dk.execTreeCost r))
        have h1 : Dk.nodeCost l r ≤ M := le_max_left _ _
        have h2 : Dk.execTreeOpCount l ≤ ((treeLeaves l).length - 1) * M :=
          ihl.trans (Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _)))
        have h3 : Dk.execTreeOpCount r ≤ ((treeLeaves r).length - 1) * M :=
          ihr.trans (Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _)))
        have hsum :
            ((treeLeaves l).length + (treeLeaves r).length - 1) * M =
              M + ((treeLeaves l).length - 1) * M + ((treeLeaves r).length - 1) * M := by
          have : (treeLeaves l).length + (treeLeaves r).length - 1 =
              1 + ((treeLeaves l).length - 1) + ((treeLeaves r).length - 1) := by omega
          rw [this]; ring
        omega
    have hlen : (treeLeaves tk).length = k + 1 := by
      rw [← List.toFinset_card_of_nodup htk.1]
      have heq : (treeLeaves tk).toFinset = Finset.univ := by
        ext v
        simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
        exact (mem_treeLeaves_iff_mem_leafSet tk v).mpr (by rw [htk.2]; trivial)
      rw [heq, Finset.card_univ, hcard]
    have hle := hgen tk
    rw [hlen, Nat.add_sub_cancel] at hle
    exact hle.trans (Nat.mul_le_mul_left k hcost_f)
  exact ⟨hll, tk, htk,
    (HyperTensorNetwork.netCost_le_execTreeCost hll htk).trans hcost_f, hcost_f, hop_f⟩

/-- The `2 × 2` Walsh–Hadamard matrix `H₂ = [[1, 1], [1, -1]]` (equation (5.10)). -/
@[expose] def hadamard2 (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if i = 1 ∧ j = 1 then -1 else 1

/-- The `2 × 2` upper-triangular zeta matrix `Z₂ = [[1, 1], [0, 1]]` (§5.6). -/
@[expose] def zeta2 (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if i.1 ≤ j.1 then 1 else 0

/-- The `2 × 2` upper-triangular Möbius matrix `M₂ = [[1, -1], [0, 1]]` (§5.6). -/
@[expose] def mobius2 (F : Type*) [CommRing F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j => if i = j then 1 else if i.1 < j.1 then -1 else 0

private theorem kronPow_twoByTwo_upper (F : Type*) [CommRing F]
    (M : Matrix (Fin 2) (Fin 2) F) (k : ℕ) (hk : 0 < k) :
    let A := (linearMap F 2 2 (by decide) (by decide) M).kronPow k hk
    ∃ (R : Realization A) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 2 ^ (k + 1) * k := by
  obtain ⟨hll, tk, htk, hrc, hcost, hop⟩ :=
    yates_kronPow_linear (F := F) (by decide) (by decide) M k hk
  have hpow : (max 2 2) ^ (k - 1) * (2 * 2) = 2 ^ (k + 1) := by
    have : k - 1 + 2 = k + 1 := by omega
    rw [max_self, show 2 * 2 = 2 ^ 2 by decide, ← pow_add, this]
  rw [hpow] at hrc hcost hop
  exact ⟨(linearMapRealization F 2 2 (by decide) (by decide) M).kronPow k hk,
    tk, hll, htk, hrc, hcost, by rw [mul_comm] at hop; exact hop⟩

/-- **Lemma 5.9**: The discrete Fourier transform on `ℤ_2^k` (`(linearMap F 2 2 _ _ H₂).kronPow k`)
can be computed by a loopless tensor network in `execTreeCost ≤ 2^{k+1}` and
`execTreeOpCount ≤ 2^{k+1} * k` (`O(2^k k)` operations). -/
theorem lemma_5_9_dft_elemAbelian (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    let A := (linearMap F 2 2 (by decide) (by decide) (hadamard2 F)).kronPow k hk
    ∃ (R : Realization A) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 2 ^ (k + 1) * k :=
  kronPow_twoByTwo_upper F (hadamard2 F) k hk

/-- **Section 5.6 (Fast zeta transform)**: `Z₂^{\otimes k}` on `({0,1}^k, ⊆)` is computed in
`execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 2^{k+1} * k` operations. -/
theorem fast_zeta_transform (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    let A := (linearMap F 2 2 (by decide) (by decide) (zeta2 F)).kronPow k hk
    ∃ (R : Realization A) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 2 ^ (k + 1) * k :=
  kronPow_twoByTwo_upper F (zeta2 F) k hk

/-- **Section 5.6 (Fast Möbius transform)**: `M₂^{\otimes k}` on `({0,1}^k, ⊆)` is computed in
`execTreeCost ≤ 2^{k+1}` and `execTreeOpCount ≤ 2^{k+1} * k` operations. -/
theorem fast_mobius_transform (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) :
    let A := (linearMap F 2 2 (by decide) (by decide) (mobius2 F)).kronPow k hk
    ∃ (R : Realization A) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧ (R.attach 0).IsExecTree t ∧ R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 2 ^ (k + 1) * k :=
  kronPow_twoByTwo_upper F (mobius2 F) k hk

/-! ### Section 5.5: Lemma 5.8 — Discrete Fourier transform on `ℤ_{2^k}` -/

/-- The 1-linear socketed map for the DFT on `ℤ_{2^k}` at `ρ : F` (`k ≥ 1`), with `k` binary
input modes and `k` binary output modes (§3.1, §5.5). -/
@[expose] noncomputable def dftCyclicMap (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) (ρ : F) :
    SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ 1 Nat.one_pos
    (fun _ => Fin k) inferInstance inferInstance (fun _ => ⟨⟨0, hk⟩⟩)
    (Fin k) inferInstance inferInstance
    (fun _ _ => Bool) inferInstance inferInstance (fun _ _ => ⟨false⟩)
    (fun _ => Bool) inferInstance inferInstance (fun _ => ⟨false⟩)
    fun j j' => ρ ^ (bitsVal (j 0) * bitsVal j')

/-- Fine-grained tensor of `dftCyclicMap`. -/
theorem hatTensor_dftCyclicMap {F : Type*} [CommRing F] {k : ℕ} (hk : 0 < k) (ρ : F)
    (j : ∀ _ : Fin 1, Position (Fin k) (fun _ => Bool)) (j' : Position (Fin k) (fun _ => Bool)) :
    (dftCyclicMap F k hk ρ).hatTensor ((dftCyclicMap F k hk ρ).combinePos j j') =
      ρ ^ (bitsVal (j 0) * bitsVal j') := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- `dftCyclicMap` coincides with `Cslib.dft` under `bitsEquiv k`. -/
theorem dftCyclicMap_apply_eq_cslib_dft {F : Type*} [CommRing F] {k : ℕ} (hk : 0 < k) (ρ : F)
    (f : Fin (2 ^ k) → F) (y : Fin k → Bool) :
    (dftCyclicMap F k hk ρ).map (fun _ x => f (bitsEquiv k x)) y =
      Cslib.dft ρ f (bitsEquiv k y) := by
  classical
  change (∑ j : (∀ _ : Fin 1, Position (Fin k) (fun _ => Bool)),
      ρ ^ (bitsVal (j 0) * bitsVal y) * ∏ s : Fin 1, f (bitsEquiv k (j s))) =
    ∑ i : Fin (2 ^ k), f i * ρ ^ ((i : ℕ) * (bitsEquiv k y : ℕ))
  let e : (Fin k → Bool) ≃ (∀ _ : Fin 1, Position (Fin k) (fun _ => Bool)) :=
    { toFun := fun x _ => x
      invFun := fun j => j 0
      left_inv := fun _ => rfl
      right_inv := fun j => funext fun s => by rw [Fin.fin_one_eq_zero s] }
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl]
  refine Fintype.sum_equiv (bitsEquiv k) _ _ fun x => ?_
  simp only [e, Equiv.coe_fn_mk, Fintype.prod_unique]
  change ρ ^ (bitsVal x * bitsVal y) * f (bitsEquiv k x) =
    f (bitsEquiv k x) * ρ ^ (bitsVal x * bitsVal y)
  ring

/-- Algebraic Gentleman–Sande factorization identity (5.11): when `ρ ^ (2^(k - 1)) = -1`,
the product of the `k` butterfly and `k` twiddle factors equals `ρ ^ (bitsVal a * bitsVal y)`. -/
theorem dftCyclic_factorization {F : Type*} [CommRing F] {k : ℕ} (hk : 0 < k) {ρ : F}
    (hneg : ρ ^ (2 ^ (k - 1)) = -1) (a y : Fin k → Bool) :
    (∏ s : Fin k,
      (if a ⟨k - 1 - s.1, by omega⟩ && y s then (-1 : F) else 1) *
        (if y s then ρ ^ (2 ^ s.1 * ∑ i : Fin k, if i.1 < k - 1 - s.1 ∧ a i then 2 ^ i.1 else 0)
         else 1)) =
      ρ ^ (bitsVal a * bitsVal y) := by
  have hρ_pow : ρ ^ (2 ^ k) = 1 := by
    have hk_eq : 2 ^ k = 2 ^ (k - 1) * 2 := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hk_eq, pow_mul, hneg]; norm_num
  have hstage : ∀ s : Fin k,
      (if a ⟨k - 1 - s.1, by omega⟩ && y s then (-1 : F) else 1) *
        (if y s then ρ ^ (2 ^ s.1 * ∑ i : Fin k, if i.1 < k - 1 - s.1 ∧ a i then 2 ^ i.1 else 0)
         else 1) =
      ρ ^ ((if y s then 2 ^ s.1 else 0) * bitsVal a) := by
    intro s
    cases hy : y s
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      have hbut : (if a ⟨k - 1 - s.1, by omega⟩ then (-1 : F) else 1) =
          ρ ^ (2 ^ s.1 * if a ⟨k - 1 - s.1, by omega⟩ then 2 ^ (k - 1 - s.1) else 0) := by
        cases a ⟨k - 1 - s.1, by omega⟩
        · simp
        · simp only [↓reduceIte, ← pow_add]
          have hsum : s.1 + (k - 1 - s.1) = k - 1 := by omega
          rw [hsum, hneg]
      rw [hbut, ← pow_add, ← mul_add]
      have hsplit : bitsVal a =
          (if a ⟨k - 1 - s.1, by omega⟩ then 2 ^ (k - 1 - s.1) else 0) +
          (∑ i : Fin k, if i.1 < k - 1 - s.1 ∧ a i then 2 ^ i.1 else 0) +
          (∑ i : Fin k, if k - 1 - s.1 < i.1 ∧ a i then 2 ^ i.1 else 0) := by
        rw [bitsVal]
        let r : Fin k := ⟨k - 1 - s.1, by omega⟩
        have hpart : ∀ i : Fin k,
            (if a i then 2 ^ i.1 else 0) =
              (if i = r then (if a i then 2 ^ i.1 else 0) else 0) +
              (if i.1 < r.1 ∧ a i then 2 ^ i.1 else 0) +
              (if r.1 < i.1 ∧ a i then 2 ^ i.1 else 0) := fun i => by
          rcases lt_trichotomy i.1 r.1 with hlt | heq | hgt
          · have hne : i ≠ r := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
            have hng : ¬ r.1 < i.1 := by omega
            cases a i <;> simp [hne, hlt, hng]
          · have hir : i = r := Fin.ext heq
            subst hir
            cases a r <;> simp
          · have hne : i ≠ r := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
            have hnl : ¬ i.1 < r.1 := by omega
            cases a i <;> simp [hne, hgt, hnl]
        calc (∑ i : Fin k, if a i then 2 ^ i.1 else 0)
            = ∑ i : Fin k, ((if i = r then (if a i then 2 ^ i.1 else 0) else 0) +
                (if i.1 < r.1 ∧ a i then 2 ^ i.1 else 0) +
                (if r.1 < i.1 ∧ a i then 2 ^ i.1 else 0)) :=
                Finset.sum_congr rfl fun i _ => hpart i
          _ = (∑ i : Fin k, if i = r then (if a i then 2 ^ i.1 else 0) else 0) +
                (∑ i : Fin k, if i.1 < r.1 ∧ a i then 2 ^ i.1 else 0) +
                (∑ i : Fin k, if r.1 < i.1 ∧ a i then 2 ^ i.1 else 0) := by
                simp only [Finset.sum_add_distrib]
          _ = _ := by
                rw [Finset.sum_ite_eq' Finset.univ r]; simp [r]
      have hhi_one :
          ρ ^ (2 ^ s.1 * ∑ i : Fin k, if k - 1 - s.1 < i.1 ∧ a i then 2 ^ i.1 else 0) = 1 := by
        have hdvd : 2 ^ k ∣
            2 ^ s.1 * ∑ i : Fin k, if k - 1 - s.1 < i.1 ∧ a i then 2 ^ i.1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.dvd_sum fun i _ => ?_
          split_ifs with h
          · rw [← pow_add]
            exact Nat.pow_dvd_pow 2 (by omega)
          · simp
        rcases hdvd with ⟨q, hq⟩
        rw [hq, pow_mul, hρ_pow, one_pow]
      conv_rhs => rw [hsplit, mul_add, pow_add, hhi_one, mul_one]
  rw [Finset.prod_congr rfl fun s _ => hstage s, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.sum_mul, mul_comm]; rfl

/-- Core 0-internal-mode Gentleman–Sande tensor network for `dftCyclicMap F k hk ρ` (`k` butterfly
vertices + `k` twiddle vertices; modes are `k` input bits `inl i` and `k` output bits `inr s`). -/
@[expose] noncomputable def dftCyclicCore (F : Type*) [CommRing F] (k : ℕ) (ρ : F) :
    HyperTensorNetwork.{0} F where
  V := Fin k ⊕ Fin k
  E := Fin k ⊕ Fin k
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc v e :=
    match v, e with
    | .inl s, .inl i => i.1 = k - 1 - s.1
    | .inl s, .inr s' => s = s'
    | .inr s, .inr s' => s = s'
    | .inr s, .inl i => i.1 < k - 1 - s.1
  decInc v e :=
    match v, e with
    | .inl s, .inl i => inferInstanceAs (Decidable (i.1 = k - 1 - s.1))
    | .inl s, .inr s' => inferInstanceAs (Decidable (s = s'))
    | .inr s, .inr s' => inferInstanceAs (Decidable (s = s'))
    | .inr s, .inl i => inferInstanceAs (Decidable (i.1 < k - 1 - s.1))
  boundary _ := True
  decBoundary _ := inferInstance
  nondeg e := by
    cases e with
    | inl i => exact ⟨.inl ⟨k - 1 - i.1, by omega⟩, by dsimp; omega⟩
    | inr s => exact ⟨.inl s, rfl⟩
  idx _ := Bool
  fintypeIdx _ := inferInstance
  decEqIdx _ := inferInstance
  nonemptyIdx _ := ⟨false⟩
  tensor v x :=
    match v with
    | .inl s =>
        cond ((x ⟨.inl ⟨k - 1 - s.1, by omega⟩, rfl⟩ : Bool) && (x ⟨.inr s, rfl⟩ : Bool))
          (-1 : F) 1
    | .inr s =>
        cond (x ⟨.inr s, rfl⟩ : Bool)
          (ρ ^ (2 ^ s.1 * ∑ i : Fin k,
            if h : i.1 < k - 1 - s.1 then
              cond (x ⟨.inl i, h⟩ : Bool) (2 ^ i.1) 0
            else 0))
          1

/-- Exact Gentleman–Sande realization of `dftCyclicMap F k hk ρ` when `ρ ^ (2 ^ (k - 1)) = -1`. -/
@[expose] noncomputable def dftCyclicRealization (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k)
    (ρ : F) (hneg : ρ ^ (2 ^ (k - 1)) = -1) :
    Realization (dftCyclicMap F k hk ρ) :=
  let A := dftCyclicMap F k hk ρ
  { core := dftCyclicCore F k ρ
    boundaryEquiv :=
      { toFun := fun ⟨e, _⟩ => match e with
          | .inl i => .inl ⟨(0 : Fin 1), i⟩
          | .inr s => .inr s
        invFun := fun a => match a with
          | .inl ⟨_, i⟩ => ⟨.inl i, True.intro⟩
          | .inr s => ⟨.inr s, True.intro⟩
        left_inv := fun ⟨e, _⟩ => by cases e <;> rfl
        right_inv := fun a => by
          cases a with
          | inl q => rcases q with ⟨u, i⟩; rw [Fin.fin_one_eq_zero u]
          | inr _ => rfl }
    idxEquiv := fun ⟨e, _⟩ => match e with
      | .inl _ => Equiv.refl Bool
      | .inr _ => Equiv.refl Bool
    value_eq := fun x => by
      classical
      let core := dftCyclicCore F k ρ
      let aFn : Fin k → Bool := fun i => x (.inl ⟨(0 : Fin 1), i⟩)
      let yFn : Fin k → Bool := fun s => x (.inr s)
      let bPos : Position core.BoundaryMode (fun e => core.idx e.1) := fun ⟨e, _⟩ =>
        match e with | .inl i => aFn i | .inr s => yFn s
      refine (congrArg core.value (show _ = bPos from funext fun ⟨e, _⟩ => by
        cases e <;> rfl)).trans ?_
      rw [core.value_eq_sum_prod]
      have hemp : IsEmpty core.InternalMode := ⟨fun ⟨_, h⟩ => h True.intro⟩
      let eInt : PUnit.{1} ≃ Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun _ e => hemp.elim e
          invFun := fun _ => PUnit.unit
          left_inv := fun u => by cases u; rfl
          right_inv := fun y => funext fun e => hemp.elim e }
      let _ := core.fintypeE
      let _ := core.fintypeIdx
      rw [← Fintype.sum_equiv eInt _ _ fun _ => rfl, Fintype.sum_unique]
      let pos := core.combinePos bPos (eInt PUnit.unit)
      have hp_l : ∀ i : Fin k, pos (.inl i) = aFn i := fun i => by
        dsimp only [pos]; rw [core.combinePos_of_boundary bPos _ (e := .inl i) True.intro]
      have hp_r : ∀ s : Fin k, pos (.inr s) = yFn s := fun s => by
        dsimp only [pos]; rw [core.combinePos_of_boundary bPos _ (e := .inr s) True.intro]
      change (∏ v : Fin k ⊕ Fin k, core.tensor v (fun e => pos e.1)) = _
      rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      have hterm : ∀ s : Fin k,
          core.tensor (.inl s) (fun e => pos e.1) * core.tensor (.inr s) (fun e => pos e.1) =
          (if aFn ⟨k - 1 - s.1, by omega⟩ && yFn s then (-1 : F) else 1) *
            (if yFn s then
              ρ ^ (2 ^ s.1 * ∑ i : Fin k, if i.1 < k - 1 - s.1 ∧ aFn i then 2 ^ i.1 else 0)
             else 1) := by
        intro s
        dsimp only [core, dftCyclicCore]
        have h1 : (pos (.inl ⟨k - 1 - s.1, by omega⟩) : Bool) = aFn ⟨k - 1 - s.1, by omega⟩ :=
          hp_l ⟨k - 1 - s.1, by omega⟩
        have h2 : (pos (.inr s) : Bool) = yFn s := hp_r s
        congr 1
        · rw [h1, h2]; cases (aFn ⟨k - 1 - s.1, by omega⟩ && yFn s) <;> simp
        · rw [h2]
          cases hy : yFn s
          · simp
          · simp only [Bool.cond_true, ↓reduceIte]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hlt : i.1 < k - 1 - s.1
            · rw [dite_eq_left hlt, hp_l i]
              cases aFn i <;> simp [hlt]
            · rw [dite_eq_right hlt]; simp [hlt]
      rw [Finset.prod_congr rfl fun s _ => hterm s, dftCyclic_factorization hk hneg aFn yFn]
      let j : ∀ _ : Fin 1, Position (Fin k) (fun _ => Bool) :=
        fun u i => x (.inl ⟨u, i⟩)
      let j' : Position (Fin k) (fun _ => Bool) := yFn
      have hx : x = A.combinePos j j' := by
        funext e
        cases e with
        | inl q => rcases q with ⟨u, i⟩; rfl
        | inr s => rfl
      rw [hx]
      exact (hatTensor_dftCyclicMap hk ρ j j').symm }

/-- Prefix binary execution tree for `dftCyclicRealization`: folds `(.inl s)` then `(.inr s)` for
`s = 0, ..., m - 1` onto a base tree (e.g. `.leaf (Sum.inr 0)`). -/
@[expose] def dftPrefixTree (k : ℕ) {V : Type*} (injL injR : Fin k → V) (base : BinTree V) :
    (m : ℕ) → m ≤ k → BinTree V
  | 0, _ => base
  | m + 1, hm =>
      .node (.node (dftPrefixTree k injL injR base m (by omega))
        (.leaf (injL ⟨m, hm⟩)))
        (.leaf (injR ⟨m, hm⟩))

/-- Base case (`m = 0`) of `dftPrefixTree`. -/
@[simp]
theorem dftPrefixTree_zero (k : ℕ) {V : Type*} (injL injR : Fin k → V) (base : BinTree V)
    (hm : 0 ≤ k) : dftPrefixTree k injL injR base 0 hm = base := rfl

/-- Step case (`m + 1`) of `dftPrefixTree`. -/
@[simp]
theorem dftPrefixTree_succ (k : ℕ) {V : Type*} (injL injR : Fin k → V) (base : BinTree V)
    (m : ℕ) (hm : m + 1 ≤ k) :
    dftPrefixTree k injL injR base (m + 1) hm =
      .node (.node (dftPrefixTree k injL injR base m (by omega))
        (.leaf (injL ⟨m, hm⟩)))
        (.leaf (injR ⟨m, hm⟩)) := rfl

theorem mem_treeLeaves_dftPrefix {k : ℕ} {V : Type*} (injL injR : Fin k → V)
    (base : BinTree V) (m : ℕ) (hm : m ≤ k) (v : V) :
    v ∈ treeLeaves (dftPrefixTree k injL injR base m hm) ↔
      v ∈ treeLeaves base ∨
        ∃ s : Fin k, s.1 < m ∧ (v = injL s ∨ v = injR s) := by
  induction m with
  | zero => simp [dftPrefixTree]
  | succ m ih =>
    simp only [dftPrefixTree, treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton,
      ih (by omega)]
    constructor
    · rintro (((hb | ⟨s, hs, h⟩) | rfl) | rfl)
      · exact Or.inl hb
      · exact Or.inr ⟨s, by omega, h⟩
      · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, Or.inl rfl⟩
      · exact Or.inr ⟨⟨m, hm⟩, Nat.lt_succ_self m, Or.inr rfl⟩
    · rintro (hb | ⟨s, hs, h⟩)
      · exact Or.inl (Or.inl (Or.inl hb))
      · by_cases hsm : s.1 = m
        · have hsEq : s = ⟨m, hm⟩ := Fin.ext hsm
          subst hsEq
          rcases h with rfl | rfl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl
        · exact Or.inl (Or.inl (Or.inr ⟨s, by omega, h⟩))

theorem nodup_dftPrefix {k : ℕ} {V : Type*} {injL injR : Fin k → V}
    (hinjL : Function.Injective injL) (hinjR : Function.Injective injR)
    (hdisjLR : ∀ s₁ s₂, injL s₁ ≠ injR s₂)
    {base : BinTree V} (hbase : (treeLeaves base).Nodup)
    (hdisjB : ∀ s, injL s ∉ treeLeaves base ∧ injR s ∉ treeLeaves base)
    (m : ℕ) (hm : m ≤ k) :
    (treeLeaves (dftPrefixTree k injL injR base m hm)).Nodup := by
  induction m with
  | zero => exact hbase
  | succ m ih =>
    rw [dftPrefixTree, treeLeaves_node, List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
    · rw [treeLeaves_node, List.nodup_append]
      refine ⟨ih (by omega), List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      simp only [treeLeaves_leaf, List.mem_singleton] at hb
      subst hb; subst heq
      rw [mem_treeLeaves_dftPrefix] at ha
      rcases ha with hbase_m | ⟨s, hs, hEq | hEq⟩
      · exact (hdisjB ⟨m, hm⟩).1 hbase_m
      · have := congrArg Fin.val (hinjL hEq); dsimp only at this; omega
      · exact hdisjLR ⟨m, hm⟩ s hEq
    · simp only [treeLeaves_leaf, List.mem_singleton] at hb
      subst hb; subst heq
      simp only [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton,
        mem_treeLeaves_dftPrefix] at ha
      rcases ha with (hbase_m | ⟨s, hs, hEq | hEq⟩) | hEq
      · exact (hdisjB ⟨m, hm⟩).2 hbase_m
      · exact (hdisjLR s ⟨m, hm⟩) hEq.symm
      · have := congrArg Fin.val (hinjR hEq); dsimp only at this; omega
      · exact (hdisjLR ⟨m, hm⟩ ⟨m, hm⟩) hEq.symm

/-- **Lemma 5.8**: For every `k ≥ 1` and every `ρ : F` with `ρ ^ (2 ^ (k - 1)) = -1` (in
particular, every primitive `2^k`-th root of unity via `IsPrimitiveRoot.pow_two_pow_eq_neg_one`),
the discrete Fourier transform on `ℤ_{2^k}` (`dftCyclicMap F k hk ρ`) is computed by a loopless
tensor network execution with `execTreeCost ≤ 2^{k+1}`, `R.cost ≤ 2^{k+1}`, and
`execTreeOpCount ≤ 3 * 2^k * k` (`O(2^k k)` operations). -/
theorem lemma_5_8_dft_cyclic (F : Type*) [CommRing F] (k : ℕ) (hk : 0 < k) (ρ : F)
    (hneg : ρ ^ (2 ^ (k - 1)) = -1) :
    ∃ (R : Realization (dftCyclicMap F k hk ρ)) (t : BinTree (R.attach 0).V),
      (R.attach 0).IsLoopless ∧
      (R.attach 0).IsExecTree t ∧
      R.cost ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeCost t ≤ 2 ^ (k + 1) ∧
      (R.attach 0).execTreeOpCount t ≤ 3 * 2 ^ k * k := by
  classical
  let R := dftCyclicRealization F k hk ρ hneg
  let D := R.attach 0
  let toED : Fin k ⊕ Fin k → D.E := id
  let vIn : D.V := Sum.inr (0 : Fin 1)
  have hinc_in : ∀ e : D.E, D.inc vIn e ↔ ∃ i : Fin k, e = toED (.inl i) :=
    fun e => by
      let k0 : Fin (dftCyclicMap F k hk ρ).arity := (0 : Fin 1)
      refine (R.isInputMode_iff (k := k0) (e := (e : R.core.E))).trans ?_
      cases e with
      | inl i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨True.intro, i, rfl⟩⟩
      | inr _ => exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun ⟨_, h⟩ => by cases h)⟩
  have hbd_D : ∀ e : D.E, D.boundary e ↔ ∃ s : Fin k, e = toED (.inr s) := fun e => by
    refine (R.isOutputMode_iff (e := (e : R.core.E))).trans ?_
    cases e with
    | inl _ => exact ⟨(fun ⟨_, _, h⟩ => by cases h), (fun ⟨_, h⟩ => by cases h)⟩
    | inr s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => ⟨True.intro, s, rfl⟩⟩
  have hll : D.IsLoopless := by
    intro e ⟨hnb, hcard1⟩
    cases e with
    | inr s => exact hnb ((hbd_D (toED (.inr s))).mpr ⟨s, rfl⟩)
    | inl i =>
      let v₁ : D.V := Sum.inl (.inl ⟨k - 1 - i.1, by omega⟩)
      have hv₁ : D.inc v₁ (toED (.inl i)) := by
        change i.1 = k - 1 - (k - 1 - i.1); omega
      have hv₂ : D.inc vIn (toED (.inl i)) := (hinc_in (toED (.inl i))).mpr ⟨i, rfl⟩
      have hsub : ({v₁, vIn} : Finset D.V) ⊆
          Finset.univ.filter fun v : D.V => D.inc v (toED (.inl i)) := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (show v₁ ≠ vIn from Sum.inl_ne_inr)] at hle
      have h1 : (Finset.univ.filter fun v : D.V => D.inc v (toED (.inl i))).card = 1 := hcard1
      omega
  let injL : Fin k → D.V := fun s => Sum.inl (.inl s)
  let injR : Fin k → D.V := fun s => Sum.inl (.inr s)
  let base : BinTree D.V := .leaf vIn
  let tFull : BinTree D.V := dftPrefixTree k injL injR base k le_rfl
  have hprod_card : ∀ S : Finset D.E,
      (∏ e ∈ S, Fintype.card (D.idx e)) = 2 ^ S.card := fun S => by
    have hc : ∀ e ∈ S, Fintype.card (D.idx e) = 2 := fun _ _ => Fintype.card_bool
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  -- Mode set of cardinality `k` after `m` stages: `inr s` for `s < m`, `inl i` for `i < k - m`.
  let fromED : D.E → Fin k ⊕ Fin k := id
  let stageModes (m : ℕ) : Finset D.E :=
    Finset.univ.filter fun e : D.E =>
      match fromED e with
      | .inl i => i.1 < k - m
      | .inr s => s.1 < m
  have hcard_stage : ∀ m ≤ k, (stageModes m).card = k := by
    intro m hm
    let φ : Fin k → D.E := fun j =>
      if h : j.1 < m then toED (.inr ⟨j.1, by omega⟩) else toED (.inl ⟨j.1 - m, by omega⟩)
    have hcard_eq : (stageModes m).card = (Finset.univ : Finset (Fin k)).card := by
      refine (Finset.card_bij (fun (j : Fin k) _ => φ j) ?_ ?_ ?_).symm
      · intro j _
        dsimp only [stageModes, φ]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases h : j.1 < m
        · rw [dite_eq_left h]; exact h
        · rw [dite_eq_right h]; change j.1 - m < k - m; omega
      · intro j₁ _ j₂ _ hEq
        dsimp only [φ] at hEq
        by_cases h1 : j₁.1 < m <;> by_cases h2 : j₂.1 < m
        · rw [dite_eq_left h1, dite_eq_left h2] at hEq
          exact Fin.ext (congrArg Fin.val (Sum.inr.inj hEq))
        · rw [dite_eq_left h1, dite_eq_right h2] at hEq; cases hEq
        · rw [dite_eq_right h1, dite_eq_left h2] at hEq; cases hEq
        · rw [dite_eq_right h1, dite_eq_right h2] at hEq
          have hsub := congrArg Fin.val (Sum.inl.inj hEq)
          dsimp only at hsub
          exact Fin.ext (by omega)
      · intro e he
        rw [Finset.mem_filter] at he
        cases e with
        | inl i =>
          have hi : i.1 < k - m := he.2
          refine ⟨⟨m + i.1, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [φ]
          rw [dite_eq_right (by omega : ¬ m + i.1 < m)]
          exact congrArg (fun a => toED (.inl a)) (Fin.ext (by dsimp only; omega))
        | inr s =>
          have hs : s.1 < m := he.2
          refine ⟨s, Finset.mem_univ _, ?_⟩
          dsimp only [φ]
          rw [dite_eq_left hs]
          rfl
    rw [hcard_eq, Finset.card_fin]
  have hsub_stage : ∀ (m : ℕ) (hm : m ≤ k),
      D.subBoundary (treeFinset (dftPrefixTree k injL injR base m hm)) ⊆ stageModes m := by
    intro m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd
      rcases hbd with ⟨s, rfl⟩
      rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv
      have hsm : s.1 < m := by
        rcases hv with hbase_v | ⟨s', hs', rfl | rfl⟩
        · dsimp only [base] at hbase_v; rw [treeLeaves_leaf] at hbase_v
          rw [List.mem_singleton] at hbase_v; subst hbase_v
          rcases (hinc_in (toED (.inr s))).mp hinc with ⟨_, h⟩; cases h
        · have hEq : s' = s := hinc; subst hEq; exact hs'
        · have hEq : s' = s := hinc; subst hEq; exact hs'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩
    · rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv hw
      cases e with
      | inr s =>
        have hsm : s.1 < m := by
          rcases hv with hbase_v | ⟨s', hs', rfl | rfl⟩
          · dsimp only [base] at hbase_v; rw [treeLeaves_leaf] at hbase_v
            rw [List.mem_singleton] at hbase_v; subst hbase_v
            rcases (hinc_in (toED (.inr s))).mp hinc with ⟨_, h⟩; cases h
          · have hEq : s' = s := hinc; subst hEq; exact hs'
          · have hEq : s' = s := hinc; subst hEq; exact hs'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩
      | inl i =>
        have hi_lt : i.1 < k - m := by
          cases w with
          | inr u =>
            exfalso; apply hw; left
            rw [Fin.fin_one_eq_zero u]; exact List.mem_singleton.mpr rfl
          | inl w0 =>
            cases w0 with
            | inl s =>
              have hEq : i.1 = k - 1 - s.1 := hwinc
              have hnot_lt : ¬ s.1 < m := fun hlt => hw (Or.inr ⟨s, hlt, Or.inl rfl⟩)
              omega
            | inr s =>
              have hlt : i.1 < k - 1 - s.1 := hwinc
              have hnot_lt : ¬ s.1 < m := fun hlt' => hw (Or.inr ⟨s, hlt', Or.inr rfl⟩)
              omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩
  have hsub_afterL : ∀ (m : ℕ) (hm : m < k),
      D.subBoundary (treeFinset (.node (dftPrefixTree k injL injR base m (by omega))
        (.leaf (injL ⟨m, hm⟩)))) ⊆ stageModes (m + 1) := by
    intro m hm e he
    rw [D.mem_subBoundary_iff] at he
    rcases he with ⟨⟨v, hv, hinc⟩, hbd | ⟨w, hw, hwinc⟩⟩
    · rw [hbd_D] at hbd
      rcases hbd with ⟨s, rfl⟩
      rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv
      have hsm : s.1 < m + 1 := by
        rcases hv with (hbase_v | ⟨s', hs', rfl | rfl⟩) | rfl
        · dsimp only [base] at hbase_v; rw [treeLeaves_leaf] at hbase_v
          rw [List.mem_singleton] at hbase_v; subst hbase_v
          rcases (hinc_in (toED (.inr s))).mp hinc with ⟨_, h⟩; cases h
        · have hEq : s' = s := hinc; subst hEq; omega
        · have hEq : s' = s := hinc; subst hEq; omega
        · have hEq : (⟨m, hm⟩ : Fin k) = s := hinc; subst hEq; exact Nat.lt_succ_self m
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩
    · rw [treeFinset_node, treeFinset_leaf, Finset.mem_union, Finset.mem_singleton,
        mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_dftPrefix] at hv hw
      cases e with
      | inr s =>
        have hsm : s.1 < m + 1 := by
          rcases hv with (hbase_v | ⟨s', hs', rfl | rfl⟩) | rfl
          · dsimp only [base] at hbase_v; rw [treeLeaves_leaf] at hbase_v
            rw [List.mem_singleton] at hbase_v; subst hbase_v
            rcases (hinc_in (toED (.inr s))).mp hinc with ⟨_, h⟩; cases h
          · have hEq : s' = s := hinc; subst hEq; omega
          · have hEq : s' = s := hinc; subst hEq; omega
          · have hEq : (⟨m, hm⟩ : Fin k) = s := hinc; subst hEq; exact Nat.lt_succ_self m
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩
      | inl i =>
        have hi_lt : i.1 < k - (m + 1) := by
          cases w with
          | inr u =>
            exfalso; apply hw; left; left
            rw [Fin.fin_one_eq_zero u]; exact List.mem_singleton.mpr rfl
          | inl w0 =>
            cases w0 with
            | inl s =>
              have hEq : i.1 = k - 1 - s.1 := hwinc
              have hnot_le : ¬ s.1 ≤ m := by
                intro hle
                by_cases hsm : s.1 = m
                · apply hw; right; congr 2; exact Fin.ext hsm
                · exact hw (Or.inl (Or.inr ⟨s, by omega, Or.inl rfl⟩))
              omega
            | inr s =>
              have hlt : i.1 < k - 1 - s.1 := hwinc
              have hnot_lt : ¬ s.1 < m := fun hlt' => hw (Or.inl (Or.inr ⟨s, hlt', Or.inr rfl⟩))
              omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩
  have hprefix_bounds : ∀ (m : ℕ) (hm : m ≤ k),
      D.execTreeCost (dftPrefixTree k injL injR base m hm) ≤ 2 ^ (k + 1) ∧
      D.execTreeOpCount (dftPrefixTree k injL injR base m hm) ≤ 3 * 2 ^ k * m := by
    intro m hm
    induction m with
    | zero =>
      dsimp only [dftPrefixTree, base]
      rw [D.execTreeCost_leaf, D.execTreeOpCount_leaf]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨ih_cost, ih_op⟩ := ih (by omega)
      have hL_node : D.nodeCost (dftPrefixTree k injL injR base m (by omega))
          (.leaf (injL ⟨m, hm⟩)) ≤ 2 ^ (k + 1) := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf, hprod_card]
        have hunion : D.subBoundary (treeFinset (dftPrefixTree k injL injR base m (by omega))) ∪
            D.subBoundary {injL ⟨m, hm⟩} ⊆ insert (toED (.inr ⟨m, hm⟩)) (stageModes m) := by
          refine Finset.union_subset ((hsub_stage m (by omega)).trans (Finset.subset_insert _ _)) ?_
          intro e he
          rw [D.mem_subBoundary_iff] at he
          rcases he.1 with ⟨v, hv, hinc⟩
          rw [Finset.mem_singleton] at hv; subst hv
          cases e with
          | inl i =>
            have hEq : i.1 = k - 1 - m := hinc
            exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.1 < k - m by omega⟩)
          | inr s =>
            have hEq : (⟨m, hm⟩ : Fin k) = s := hinc
            subst hEq; exact Finset.mem_insert_self _ _
        have hcard_le : (D.subBoundary (treeFinset (dftPrefixTree k injL injR base m (by omega))) ∪
            D.subBoundary {injL ⟨m, hm⟩}).card ≤ k + 1 :=
          (Finset.card_le_card hunion).trans ((Finset.card_insert_le _ _).trans
            (by rw [hcard_stage m (by omega)]))
        exact Nat.pow_le_pow_right (by decide) hcard_le
      have hR_node : D.nodeCost (.node (dftPrefixTree k injL injR base m (by omega))
          (.leaf (injL ⟨m, hm⟩))) (.leaf (injR ⟨m, hm⟩)) ≤ 2 ^ k := by
        rw [D.nodeCost_eq_prod, treeFinset_leaf, hprod_card]
        have hunion : D.subBoundary (treeFinset (.node (dftPrefixTree k injL injR base m (by omega))
            (.leaf (injL ⟨m, hm⟩)))) ∪ D.subBoundary {injR ⟨m, hm⟩} ⊆ stageModes (m + 1) := by
          refine Finset.union_subset (hsub_afterL m hm) ?_
          intro e he
          rw [D.mem_subBoundary_iff] at he
          rcases he.1 with ⟨v, hv, hinc⟩
          rw [Finset.mem_singleton] at hv; subst hv
          cases e with
          | inl i =>
            have hlt : i.1 < k - 1 - m := hinc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.1 < k - (m + 1) by omega⟩
          | inr s =>
            have hEq : (⟨m, hm⟩ : Fin k) = s := hinc
            subst hEq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self m⟩
        have hcard_le := (Finset.card_le_card hunion).trans (le_of_eq (hcard_stage (m + 1) hm))
        exact Nat.pow_le_pow_right (by decide) hcard_le
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      simp only [dftPrefixTree, D.execTreeCost_node, D.execTreeCost_leaf,
        D.execTreeOpCount_node, D.execTreeOpCount_leaf]
      refine ⟨max_le (by omega) (max_le (max_le hL_node (max_le ih_cost (Nat.zero_le _)))
        (Nat.zero_le _)), ?_⟩
      have hmul : 3 * 2 ^ k * (m + 1) = 3 * 2 ^ k * m + 2 ^ (k + 1) + 2 ^ k := by rw [hpow2]; ring
      omega
  have htFull_exec : D.IsExecTree tFull := by
    have hdisjB : ∀ s : Fin k, injL s ∉ treeLeaves base ∧ injR s ∉ treeLeaves base := fun s => by
      dsimp only [base]; rw [treeLeaves_leaf]
      rw [List.mem_singleton, List.mem_singleton]
      exact ⟨(fun h => by dsimp only [injL, vIn] at h; cases h),
        (fun h => by dsimp only [injR, vIn] at h; cases h)⟩
    refine ⟨nodup_dftPrefix (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
      (fun _ _ h => Sum.inr.inj (Sum.inl.inj h))
      (fun _ _ h => by cases Sum.inl.inj h)
      (show (treeLeaves base).Nodup from List.nodup_singleton vIn) hdisjB k le_rfl, ?_⟩
    ext v
    simp only [Set.mem_univ, iff_true, ← mem_treeLeaves_iff_mem_leafSet]
    rw [mem_treeLeaves_dftPrefix]
    cases v with
    | inr u => left; rw [Fin.fin_one_eq_zero u]; exact List.mem_singleton.mpr rfl
    | inl v0 =>
      right
      cases v0 with
      | inl s => exact ⟨s, s.2, Or.inl rfl⟩
      | inr s => exact ⟨s, s.2, Or.inr rfl⟩
  obtain ⟨hcost_f, hop_f⟩ := hprefix_bounds k le_rfl
  exact ⟨R, tFull, hll, htFull_exec,
    (HyperTensorNetwork.netCost_le_execTreeCost hll htFull_exec).trans hcost_f, hcost_f, hop_f⟩

end Papers.toc_v018a016
