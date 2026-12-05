module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.RevResSimulations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Pointer-Level Grid Formulations, Lemma 9 (`lem:revres-sopl`), and Lemma 10

Defines pointer-level `SoPL_L` / `EoPL_L` formulations (`GridPtrFormulation`), proves Lemma 9
(`lemma_revres_to_sopl`, `lemma_revrest_to_eopl`, `main.tex:1304-1371`), and proves Lemma 10
(`lemma_reversible_weakening`, `lemma_reversible_resolution`, `main.tex:1423-1433`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Pointer-level `SoPL_L` / `EoPL_L` formulations and bit-level bridges -/

/-- Pointer-level `SoPL_L` (`isEoPL = false`) or `EoPL_L` (`isEoPL = true`) formulation of a
total search problem `R` (`main.tex:1322, 1566`). -/
public structure GridPtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (L : ℕ) [NeZero L] (isEoPL : Bool) where
  /-- Decision tree computing the optional successor pointer of each grid node. -/
  succ : Fin L × Fin L → DecisionTree ι (Option (Fin L))
  /-- Decision tree computing the optional predecessor pointer of each grid node. -/
  pred : Fin L × Fin L → DecisionTree ι (Option (Fin L))
  /-- Decision tree extracting an `R`-solution from a grid witness node. -/
  sol : Fin L × Fin L → DecisionTree ι O
  /-- Soundness: every `SoPL`/`EoPL` witness maps to a valid `R`-solution. -/
  correct : ∀ (x : ι → Bool) (u : Fin L × Fin L),
    let y : GridVar L → Bool := fun
      | (false, v, t) => encodeOpt L (ptrBits L) ((succ v).eval x) t
      | (true, v, t) => encodeOpt L (ptrBits L) ((pred v).eval x) t
    (if isEoPL then eoplRel y u else soplRel y u) → R.rel x ((sol u).eval x)

/-- Depth bound for a pointer-level grid formulation. -/
@[expose] public def GridPtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {isEoPL : Bool} (F : GridPtrFormulation R L isEoPL) (d : ℕ) : Prop :=
  (∀ u, (F.succ u).depth ≤ d) ∧ (∀ u, (F.pred u).depth ≤ d) ∧ (∀ u, (F.sol u).depth ≤ d)

/-- Pointer-level `SOPL^{dt}(R)` complexity `min (⌈log₂ L⌉ + d)` (`main.tex:1228`). -/
@[expose] public noncomputable def soplPtrComplexity {ι O : Type*} (R : TotalSearchProblem ι O) :
    ℕ :=
  sInf { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ) (F : GridPtrFormulation R L false),
    F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }

/-- Pointer-level `EOPL^{dt}(R)` complexity `min (⌈log₂ L⌉ + d)` (`main.tex:1228`). -/
@[expose] public noncomputable def eoplPtrComplexity {ι O : Type*} (R : TotalSearchProblem ι O) :
    ℕ :=
  sInf { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ) (F : GridPtrFormulation R L true),
    F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }

/-- Convert a pointer-level `SoPL_L` formulation of depth `d` to a bit-level `Formulation` of
depth `d`. -/
public def GridPtrFormulation.toSoPLFormulation {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : GridPtrFormulation R L false) :
    Formulation R (soplProblem L) where
  f
    | (false, v, t) => (F.succ v).map fun o => encodeOpt L (ptrBits L) o t
    | (true, v, t) => (F.pred v).map fun o => encodeOpt L (ptrBits L) o t
  g := F.sol
  correct x u hu := by
    apply F.correct x u
    have hfun :
        (fun j : GridVar L =>
          (match j with
          | (false, v, t) => (F.succ v).map fun o => encodeOpt L (ptrBits L) o t
          | (true, v, t) => (F.pred v).map fun o => encodeOpt L (ptrBits L) o t).eval x) =
        fun
          | (false, v, t) => encodeOpt L (ptrBits L) ((F.succ v).eval x) t
          | (true, v, t) => encodeOpt L (ptrBits L) ((F.pred v).eval x) t := by
      funext ⟨isPred, v, t⟩
      cases isPred <;> simp [DecisionTree.eval_map]
    simp only [soplProblem_rel] at hu
    rw [hfun] at hu
    simpa using hu

public theorem GridPtrFormulation.toSoPLFormulation_hasDepth {ι O : Type*}
    {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L] {d : ℕ}
    (F : GridPtrFormulation R L false) (hd : F.HasDepth d) :
    F.toSoPLFormulation.HasDepth d := by
  refine ⟨fun j => ?_, hd.2.2⟩
  rcases j with ⟨isPred, v, t⟩
  cases isPred <;> simp [GridPtrFormulation.toSoPLFormulation, DecisionTree.depth_map,
    hd.1 v, hd.2.1 v]

/-- Convert a pointer-level `EoPL_L` formulation of depth `d` to a bit-level `Formulation` of
depth `d`. -/
public def GridPtrFormulation.toEoPLFormulation {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : GridPtrFormulation R L true) :
    Formulation R (eoplProblem L) where
  f
    | (false, v, t) => (F.succ v).map fun o => encodeOpt L (ptrBits L) o t
    | (true, v, t) => (F.pred v).map fun o => encodeOpt L (ptrBits L) o t
  g := F.sol
  correct x u hu := by
    apply F.correct x u
    have hfun :
        (fun j : GridVar L =>
          (match j with
          | (false, v, t) => (F.succ v).map fun o => encodeOpt L (ptrBits L) o t
          | (true, v, t) => (F.pred v).map fun o => encodeOpt L (ptrBits L) o t).eval x) =
        fun
          | (false, v, t) => encodeOpt L (ptrBits L) ((F.succ v).eval x) t
          | (true, v, t) => encodeOpt L (ptrBits L) ((F.pred v).eval x) t := by
      funext ⟨isPred, v, t⟩
      cases isPred <;> simp [DecisionTree.eval_map]
    simp only [eoplProblem_rel] at hu
    rw [hfun] at hu
    simpa using hu

public theorem GridPtrFormulation.toEoPLFormulation_hasDepth {ι O : Type*}
    {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L] {d : ℕ}
    (F : GridPtrFormulation R L true) (hd : F.HasDepth d) :
    F.toEoPLFormulation.HasDepth d := by
  refine ⟨fun j => ?_, hd.2.2⟩
  rcases j with ⟨isPred, v, t⟩
  cases isPred <;> simp [GridPtrFormulation.toEoPLFormulation, DecisionTree.depth_map,
    hd.1 v, hd.2.1 v]

/-- Convert a bit-level `SoPL_L` formulation of depth `d` to a pointer-level `SoPL_L` formulation
of depth at most `max d (ptrBits L * d)`. -/
public def ofSoPLFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L]
    (F : Formulation R (soplProblem L)) : GridPtrFormulation R L false where
  succ v := (dtCombineBits fun t => F.f (false, v, t)).map (decodeOpt L)
  pred v := (dtCombineBits fun t => F.f (true, v, t)).map (decodeOpt L)
  sol := F.g
  correct x u hu := by
    apply F.correct x u
    have hsucc : ∀ v, gridSucc (fun j => (F.f j).eval x) v =
        gridSucc (fun
          | (false, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeOpt L)).eval x) t
          | (true, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeOpt L)).eval x) t) v := by
      intro v
      simp only [gridSucc_eq_decodeOpt, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _).symm
    have hpred : ∀ v, gridPred (fun j => (F.f j).eval x) v =
        gridPred (fun
          | (false, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeOpt L)).eval x) t
          | (true, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeOpt L)).eval x) t) v := by
      intro v
      simp only [gridPred_eq_decodeOpt, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _).symm
    simpa [soplProblem_rel, soplRel_iff, gridActive_iff, gridProperSink_iff, gridHasPred_iff,
      hsucc, hpred] using hu

public theorem ofSoPLFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {d : ℕ} (F : Formulation R (soplProblem L)) (hd : F.HasDepth d) :
    (ofSoPLFormulation F).HasDepth (max d (ptrBits L * d)) := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => le_trans (hd.2 u) (le_max_left _ _)⟩
  · rw [ofSoPLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (false, u, t)) (le_max_right _ _)
  · rw [ofSoPLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (true, u, t)) (le_max_right _ _)

/-- Convert a bit-level `EoPL_L` formulation of depth `d` to a pointer-level `EoPL_L` formulation
of depth at most `max d (ptrBits L * d)`. -/
public def ofEoPLFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L]
    (F : Formulation R (eoplProblem L)) : GridPtrFormulation R L true where
  succ v := (dtCombineBits fun t => F.f (false, v, t)).map (decodeOpt L)
  pred v := (dtCombineBits fun t => F.f (true, v, t)).map (decodeOpt L)
  sol := F.g
  correct x u hu := by
    apply F.correct x u
    have hsucc : ∀ v, gridSucc (fun j => (F.f j).eval x) v =
        gridSucc (fun
          | (false, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeOpt L)).eval x) t
          | (true, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeOpt L)).eval x) t) v := by
      intro v
      simp only [gridSucc_eq_decodeOpt, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _).symm
    have hpred : ∀ v, gridPred (fun j => (F.f j).eval x) v =
        gridPred (fun
          | (false, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeOpt L)).eval x) t
          | (true, w, t) =>
            encodeOpt L (ptrBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeOpt L)).eval x) t) v := by
      intro v
      simp only [gridPred_eq_decodeOpt, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _).symm
    simpa [eoplProblem_rel, eoplRel_iff, soplRel_iff, gridActive_iff, gridProperSink_iff,
      gridProperSource_iff,
      gridHasPred_iff, hsucc, hpred] using hu

public theorem ofEoPLFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {d : ℕ} (F : Formulation R (eoplProblem L)) (hd : F.HasDepth d) :
    (ofEoPLFormulation F).HasDepth (max d (ptrBits L * d)) := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => le_trans (hd.2 u) (le_max_left _ _)⟩
  · rw [ofEoPLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (false, u, t)) (le_max_right _ _)
  · rw [ofEoPLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (true, u, t)) (le_max_right _ _)

/-! ## Lemma 9 (`lem:revres-sopl`, `main.tex:1304-1371`): `RevRes` to `SoPL` / `EoPL` -/

/-- Decision tree testing whether a list of literals is completely falsified. -/
private def dtListAllFalse {V : Type*} : List (Literal V) → DecisionTree V Bool
  | [] => DecisionTree.leaf true
  | (v, true) :: ls => DecisionTree.node v (dtListAllFalse ls) (DecisionTree.leaf false)
  | (v, false) :: ls => DecisionTree.node v (DecisionTree.leaf false) (dtListAllFalse ls)

private theorem eval_dtListAllFalse {V : Type*} (L : List (Literal V)) (x : V → Bool) :
    (dtListAllFalse L).eval x = true ↔ ∀ l ∈ L, x l.1 ≠ l.2 := by
  induction L with
  | nil => simp [dtListAllFalse]
  | cons l ls ih =>
    rcases l with ⟨v, b⟩
    cases b
    · simp only [dtListAllFalse, DecisionTree.eval_node, List.mem_cons, forall_eq_or_imp]
      cases hx : x v <;> simp [ih]
    · simp only [dtListAllFalse, DecisionTree.eval_node, List.mem_cons, forall_eq_or_imp]
      cases hx : x v <;> simp [ih]

private theorem depth_dtListAllFalse_le {V : Type*} (L : List (Literal V)) :
    (dtListAllFalse L).depth ≤ L.length := by
  induction L with
  | nil => simp [dtListAllFalse, DecisionTree.depth_leaf]
  | cons l ls ih =>
    rcases l with ⟨v, b⟩
    cases b <;> simp only [dtListAllFalse, DecisionTree.depth_node, DecisionTree.depth_leaf,
      List.length_cons] <;> omega

private theorem perm_exists_equiv {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂.get (e i) = L₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons x _ ih =>
    rcases ih with ⟨e, he⟩
    refine ⟨{
      toFun := Fin.cases 0 (fun j => (e j).succ)
      invFun := Fin.cases 0 (fun j => (e.symm j).succ)
      left_inv := Fin.cases rfl (fun j => by simp)
      right_inv := Fin.cases rfl (fun j => by simp)
    }, fun i => Fin.cases (by simp) (fun j => by simpa using he j) i⟩
  | swap x y l =>
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [e]
    | 1 => simp [e]
    | k + 2 =>
      have hne0 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      have hne1 : (⟨k + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      have hsw : e ⟨k + 2, hk⟩ = ⟨k + 2, by simp only [List.length_cons] at hk ⊢; exact hk⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      rw [hsw]; rfl
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1⟩
    rcases ih2 with ⟨e2, he2⟩
    exact ⟨e1.trans e2, fun i => (he2 (e1 i)).trans (he1 i)⟩

/-- Local depth-1 reversible matching between two list representations of adjacent `RevRes`
configurations (`main.tex:1325-1344`). -/
private theorem revResStep_list_matching {V : Type*} [DecidableEq V]
    {L₁ L₂ : List (RevClause V)}
    (hstep : RevResStep V (L₁ : Multiset (RevClause V)) (L₂ : Multiset (RevClause V))) :
    ∃ (fwd : Fin L₁.length → DecisionTree V (Fin L₂.length))
      (bwd : Fin L₂.length → DecisionTree V (Fin L₁.length)),
      (∀ a, (fwd a).depth ≤ 1) ∧
      (∀ b, (bwd b).depth ≤ 1) ∧
      (∀ x a, evalRevClause x (L₁.get a) = false →
        evalRevClause x (L₂.get ((fwd a).eval x)) = false ∧
        (bwd ((fwd a).eval x)).eval x = a) ∧
      (∀ x b, evalRevClause x (L₂.get b) = false →
        evalRevClause x (L₁.get ((bwd b).eval x)) = false ∧
        (fwd ((bwd b).eval x)).eval x = b) := by
  have hweaken : ∀ (rest : Multiset (RevClause V)) (C : RevClause V) (v : V)
      (A B : List (RevClause V)),
      (A : Multiset (RevClause V)) = C ::ₘ rest →
      (B : Multiset (RevClause V)) = insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest →
      ∃ (fwd : Fin A.length → DecisionTree V (Fin B.length))
        (bwd : Fin B.length → DecisionTree V (Fin A.length)),
        (∀ a, (fwd a).depth ≤ 1) ∧
        (∀ b, (bwd b).depth ≤ 1) ∧
        (∀ x a, evalRevClause x (A.get a) = false →
          evalRevClause x (B.get ((fwd a).eval x)) = false ∧
          (bwd ((fwd a).eval x)).eval x = a) ∧
        (∀ x b, evalRevClause x (B.get b) = false →
          evalRevClause x (A.get ((bwd b).eval x)) = false ∧
          (fwd ((bwd b).eval x)).eval x = b) := by
    intro rest C v A B hA hB
    let R := rest.toList
    have hR : (R : Multiset (RevClause V)) = rest := Multiset.coe_toList rest
    have hpermA : A.Perm (C :: R) := Multiset.coe_eq_coe.mp (by rw [hA, ← hR]; rfl)
    have hpermB : B.Perm (insert (v, true) C :: insert (v, false) C :: R) :=
      Multiset.coe_eq_coe.mp (by rw [hB, ← hR]; rfl)
    obtain ⟨eA, heA⟩ := perm_exists_equiv hpermA
    obtain ⟨eB, heB⟩ := perm_exists_equiv hpermB
    let a0 : Fin A.length := eA.symm ⟨0, by simp⟩
    let bt : Fin B.length := eB.symm ⟨0, by simp⟩
    let bf : Fin B.length := eB.symm ⟨1, by simp⟩
    let fwd : Fin A.length → DecisionTree V (Fin B.length) := fun a =>
      if h0 : (eA a).val = 0 then
        DecisionTree.node v (DecisionTree.leaf bt) (DecisionTree.leaf bf)
      else
        DecisionTree.leaf (eB.symm ⟨(eA a).val + 1, by
          have := (eA a).isLt; simp only [List.length_cons] at this ⊢; omega⟩)
    let bwd : Fin B.length → DecisionTree V (Fin A.length) := fun b =>
      if h0 : (eB b).val = 0 then DecisionTree.leaf a0
      else if h1 : (eB b).val = 1 then DecisionTree.leaf a0
      else DecisionTree.leaf (eA.symm ⟨(eB b).val - 1, by
        have := (eB b).isLt; simp only [List.length_cons] at this ⊢; omega⟩)
    have hget_a0 : A.get a0 = C := by
      have := heA a0; simpa [a0] using this.symm
    have hget_bt : B.get bt = insert (v, true) C := by
      have := heB bt; simpa [bt] using this.symm
    have hget_bf : B.get bf = insert (v, false) C := by
      have := heB bf; simpa [bf] using this.symm
    refine ⟨fwd, bwd, ?_, ?_, ?_, ?_⟩
    · intro a; dsimp only [fwd]
      split_ifs <;> simp [DecisionTree.depth_node, DecisionTree.depth_leaf]
    · intro b; dsimp only [bwd]; split_ifs <;> simp [DecisionTree.depth_leaf]
    · intro x a hfa
      dsimp only [fwd]
      by_cases h0 : (eA a).val = 0
      · simp only [h0, ↓reduceDIte, DecisionTree.eval_node, DecisionTree.eval_leaf]
        have ha_eq : a = a0 := eA.injective (Fin.ext (by simp [a0, h0]))
        rw [ha_eq, hget_a0] at hfa
        cases hxv : x v
        · simp only [Bool.cond_false]
          refine ⟨?_, ?_⟩
          · rw [hget_bt, evalRevClause_insert, hfa]; simp [hxv]
          · simp [bwd, bt, ha_eq]
        · simp only [Bool.cond_true]
          refine ⟨?_, ?_⟩
          · rw [hget_bf, evalRevClause_insert, hfa]; simp [hxv]
          · simp [bwd, bf, ha_eq]
      · simp only [h0, ↓reduceDIte, DecisionTree.eval_leaf]
        set idxB : Fin (insert (v, true) C :: insert (v, false) C :: R).length :=
          ⟨(eA a).val + 1, by have := (eA a).isLt; simp only [List.length_cons] at this ⊢; omega⟩
        have hEq_get : B.get (eB.symm idxB) = A.get a := by
          have h1 := (heB (eB.symm idxB)).symm
          have h2 := (heA a).symm
          rw [Equiv.apply_symm_apply] at h1
          rw [h1, h2]
          rcases hEA : eA a with ⟨k, hk⟩
          match k with
          | 0 => exact absurd (by simp [hEA]) h0
          | k + 1 => simp [idxB, hEA]
        refine ⟨by rw [hEq_get]; exact hfa, ?_⟩
        dsimp only [bwd]
        have hne0 : (eB (eB.symm idxB)).val ≠ 0 := by simp [idxB]
        have hne1 : (eB (eB.symm idxB)).val ≠ 1 := by
          dsimp only [idxB]; simp only [Equiv.apply_symm_apply]; omega
        simp only [hne0, hne1, ↓reduceDIte, DecisionTree.eval_leaf]
        apply eA.injective
        apply Fin.ext
        simp [idxB]
    · intro x b hfb
      dsimp only [bwd]
      by_cases h0 : (eB b).val = 0
      · simp only [h0, ↓reduceDIte, DecisionTree.eval_leaf]
        have hb_eq : b = bt := eB.injective (Fin.ext (by simp [bt, h0]))
        rw [hb_eq, hget_bt, evalRevClause_insert] at hfb
        have hxv : x v = false := by
          cases h : x v
          · rfl
          · simp [h] at hfb
        have hC : evalRevClause x C = false := by simpa [hxv] using hfb
        refine ⟨by rw [hget_a0]; exact hC, ?_⟩
        simp [fwd, a0, hxv, hb_eq]
      · by_cases h1 : (eB b).val = 1
        · rw [dite_eq_right h0, dite_eq_left h1, DecisionTree.eval_leaf]
          have hb_eq : b = bf := eB.injective (Fin.ext (by simp [bf, h1]))
          rw [hb_eq, hget_bf, evalRevClause_insert] at hfb
          have hxv : x v = true := by
            cases h : x v
            · simp [h] at hfb
            · rfl
          have hC : evalRevClause x C = false := by simpa [hxv] using hfb
          refine ⟨by rw [hget_a0]; exact hC, ?_⟩
          simp [fwd, a0, hxv, hb_eq]
        · simp only [h0, h1, ↓reduceDIte, DecisionTree.eval_leaf]
          set idxA : Fin (C :: R).length :=
            ⟨(eB b).val - 1, by have := (eB b).isLt; simp only [List.length_cons] at this ⊢; omega⟩
          have hEq_get : A.get (eA.symm idxA) = B.get b := by
            have hA' := (heA (eA.symm idxA)).symm
            have hB' := (heB b).symm
            rw [Equiv.apply_symm_apply] at hA'
            rw [hA', hB']
            rcases hEB : eB b with ⟨k, hk⟩
            match k with
            | 0 => exact absurd (by simp [hEB]) h0
            | 1 => exact absurd (by simp [hEB]) h1
            | k + 2 => simp [idxA, hEB]
          refine ⟨by rw [hEq_get]; exact hfb, ?_⟩
          dsimp only [fwd]
          have hne0 : (eA (eA.symm idxA)).val ≠ 0 := by simp [idxA]; omega
          simp only [hne0, ↓reduceDIte, DecisionTree.eval_leaf]
          apply eB.injective
          apply Fin.ext
          simp only [Equiv.apply_symm_apply, idxA]
          omega
  generalize hM1 : (L₁ : Multiset (RevClause V)) = M₁ at hstep
  generalize hM2 : (L₂ : Multiset (RevClause V)) = M₂ at hstep
  cases hstep with
  | weaken rest C v _ _ =>
    exact hweaken rest C v L₁ L₂ hM1 hM2
  | resolve rest C v _ _ =>
    obtain ⟨bwd, fwd, hb, hf, h1, h2⟩ := hweaken rest C v L₂ L₁ hM2 hM1
    exact ⟨fwd, bwd, hf, hb, h2, h1⟩

/-- **Lemma 9 (`lem:revres-sopl`, `main.tex:1304-1371`, `RevRes` part)**: a width-`d`, size-`L`
`RevRes` refutation of `φ` yields a depth-`(d + 1)` pointer-level `SoPL_L`-formulation of
`S(φ)`. -/
public theorem lemma_revres_to_sopl {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (π : RevResDeriv V) (href : π.IsRefutation φ)
    {d L : ℕ} [NeZero L] (hw : π.width ≤ d) (hL : π.size ≤ L) :
    ∃ F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L false,
      F.HasDepth (d + 1) := by
  classical
  have hφne : 0 < φ.length := by
    by_contra h0
    simp only [not_lt, Nat.le_zero, List.length_eq_zero_iff] at h0
    exact hunsat ⟨fun _ => false, by simp [h0, CNF.eval]⟩
  let defOut : Fin φ.length := ⟨0, hφne⟩
  let t : ℕ := π.configs.length
  have ht_pos : 0 < t := List.length_pos_iff.mpr π.nonempty
  have hcard_pos : ∀ k : Fin t, 1 ≤ (π.configs.get k).card := fun k =>
    revRes_configs_card_pos π href (List.get_mem _ k)
  have ht_le_L : t ≤ L := by
    have hsum : t ≤ π.size := by
      simp only [RevResDeriv.size_eq_sum]
      have hge : ∀ M ∈ π.configs, 1 ≤ M.card := fun M hM => revRes_configs_card_pos π href hM
      have hgen : ∀ (K : List (Multiset (RevClause V))), (∀ M ∈ K, 1 ≤ M.card) →
          K.length ≤ (K.map Multiset.card).sum := by
        intro K hK
        induction K with
        | nil => simp
        | cons a b ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hK a List.mem_cons_self
          have := ih (fun M hM => hK M (List.mem_cons_of_mem a hM))
          omega
      exact hgen π.configs hge
    omega
  have hcard_le_L : ∀ k : Fin t, (π.configs.get k).card ≤ L := fun k => by
    have hle : (π.configs.get k).card ≤ π.size :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨π.configs.get k, List.get_mem _ k, rfl⟩)
    omega
  -- Choose list representation `row r` for grid row `r < t` (`π.configs[t - 1 - r]`),
  -- with row `0` (`π.finish`) starting with `∅`.
  obtain ⟨restFin, hfin_eq⟩ := Multiset.exists_cons_of_mem href.2
  let row (r : Fin t) : List (RevClause V) :=
    if r.val = 0 then ∅ :: restFin.toList
    else (π.configs.get ⟨t - 1 - r.val, by omega⟩).toList
  have hrow_coe : ∀ r : Fin t,
      (row r : Multiset (RevClause V)) = π.configs.get ⟨t - 1 - r.val, by omega⟩ := by
    intro r
    dsimp only [row]
    split_ifs with hr0
    · have hlast : π.configs.get ⟨t - 1 - r.val, by omega⟩ = π.finish := by
        have : t - 1 - r.val = π.configs.length - 1 := by omega
        simp [RevResDeriv.finish_eq_getLast, List.getLast_eq_getElem, this]
      rw [hlast, hfin_eq]
      change (∅ ::ₘ (restFin.toList : Multiset (RevClause V))) = _
      rw [Multiset.coe_toList]
    · exact Multiset.coe_toList _
  have hrow_len_le : ∀ r : Fin t, (row r).length ≤ L := fun r => by
    have hcoe := congrArg Multiset.card (hrow_coe r)
    rw [Multiset.coe_card] at hcoe
    rw [hcoe]
    exact hcard_le_L _
  -- Extract step matchings between row `r` (config `t-1-r`) and row `r+1` (config `t-2-r`).
  have hstep_adj : ∀ (r : Fin t) (hr : r.val + 1 < t),
      RevResStep V (row ⟨r.val + 1, hr⟩ : Multiset (RevClause V))
        (row r : Multiset (RevClause V)) := by
    intro r hr
    rw [hrow_coe, hrow_coe]
    have hch := List.isChain_iff_getElem.mp π.valid (t - 2 - r.val) (by omega)
    have hidx1 : t - 1 - (r.val + 1) = t - 2 - r.val := by omega
    have hidx2 : t - 1 - r.val = (t - 2 - r.val) + 1 := by omega
    simp only [List.get_eq_getElem, hidx1, hidx2]
    exact hch
  -- Notice: `revResStep_list_matching (hstep_adj r hr)` gives:
  -- `upTree` (from row `r+1` to row `r`, i.e., `pred` of row `r+1`) and
  -- `downTree` (from row `r` to row `r+1`, i.e., `succ` of row `r`)!
  let matchOf (r : Fin t) (hr : r.val + 1 < t) :=
    revResStep_list_matching (hstep_adj r hr)
  let upTree (r : Fin t) (hr : r.val + 1 < t) :=
    Classical.choose (matchOf r hr)
  let downTree (r : Fin t) (hr : r.val + 1 < t) :=
    Classical.choose (Classical.choose_spec (matchOf r hr))
  have hmatch_spec : ∀ (r : Fin t) (hr : r.val + 1 < t),
      (∀ a, (upTree r hr a).depth ≤ 1) ∧
      (∀ b, (downTree r hr b).depth ≤ 1) ∧
      (∀ x a, evalRevClause x ((row ⟨r.val + 1, hr⟩).get a) = false →
        evalRevClause x ((row r).get ((upTree r hr a).eval x)) = false ∧
        (downTree r hr ((upTree r hr a).eval x)).eval x = a) ∧
      (∀ x b, evalRevClause x ((row r).get b) = false →
        evalRevClause x ((row ⟨r.val + 1, hr⟩).get ((downTree r hr b).eval x)) = false ∧
        (upTree r hr ((downTree r hr b).eval x)).eval x = b) :=
    fun r hr => Classical.choose_spec (Classical.choose_spec (matchOf r hr))
  let clauseAt (u : Fin L × Fin L) : Option (RevClause V) :=
    if hr : u.1.val < t then
      if hj : u.2.val < (row ⟨u.1.val, hr⟩).length then
        some ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
      else none
    else none
  let testFalse (C : RevClause V) : DecisionTree V Bool := dtListAllFalse C.toList
  have heval_testFalse : ∀ (C : RevClause V) (x : V → Bool),
      (testFalse C).eval x = true ↔ evalRevClause x C = false := by
    intro C x
    rw [eval_dtListAllFalse, ← Bool.not_eq_true, evalRevClause_eq_true_iff]
    push Not
    simp only [Finset.mem_toList]
  have hdepth_testFalse : ∀ (C : RevClause V), (testFalse C).depth ≤ C.card := by
    intro C
    have := depth_dtListAllFalse_le C.toList
    rwa [Finset.length_toList] at this
  have hcard_row : ∀ (r : Fin t) (j : Fin (row r).length), ((row r).get j).card ≤ d := by
    intro r j
    have hmem : (row r).get j ∈ π.configs.get ⟨t - 1 - r.val, by omega⟩ := by
      rw [← hrow_coe r]
      exact Multiset.mem_coe.mpr (List.get_mem _ j)
    exact le_trans (π.card_le_width (List.get_mem _ _) hmem) hw
  let zL : Fin L := ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩
  let succDT (u : Fin L × Fin L) : DecisionTree V (Option (Fin L)) :=
    if hr : u.1.val < t then
      if hj : u.2.val < (row ⟨u.1.val, hr⟩).length then
        let C := (row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩
        if hr1 : u.1.val + 1 < t then
          (testFalse C).bind fun isF =>
            if isF then
              (downTree ⟨u.1.val, hr⟩ hr1 ⟨u.2.val, hj⟩).map fun k =>
                some ⟨k.val, lt_of_lt_of_le k.isLt (hrow_len_le ⟨u.1.val + 1, hr1⟩)⟩
            else DecisionTree.leaf none
        else if u.1.val + 1 = L then
          (testFalse C).map fun isF => if isF then some zL else none
        else
          DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  let predDT (u : Fin L × Fin L) : DecisionTree V (Option (Fin L)) :=
    if hr : u.1.val < t then
      if hj : u.2.val < (row ⟨u.1.val, hr⟩).length then
        let C := (row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩
        if hpos : 0 < u.1.val then
          have hrPrev : u.1.val - 1 < t := by omega
          have hrNext : (⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1 < t := by dsimp; omega
          have hrowEq : row ⟨(⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1, hrNext⟩ =
              row ⟨u.1.val, hr⟩ := by
            congr 1; apply Fin.ext; dsimp; omega
          (testFalse C).bind fun isF =>
            if isF then
              (upTree ⟨u.1.val - 1, hrPrev⟩ hrNext
                ⟨u.2.val, by rw [hrowEq]; exact hj⟩).map fun k =>
                  some ⟨k.val, lt_of_lt_of_le k.isLt (hrow_len_le ⟨u.1.val - 1, hrPrev⟩)⟩
            else DecisionTree.leaf none
        else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  let solDT (u : Fin L × Fin L) : DecisionTree V (Fin φ.length) :=
    if hr : u.1.val = t - 1 then
      if hj : u.2.val < (row ⟨t - 1, by omega⟩).length then
        let C := (row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj⟩
        have hCstart : C ∈ π.start := by
          have hmem : C ∈ π.configs.get ⟨t - 1 - (t - 1), by omega⟩ := by
            rw [← hrow_coe ⟨t - 1, by omega⟩]
            exact Multiset.mem_coe.mpr (List.get_mem _ _)
          have h0 : (⟨t - 1 - (t - 1), by omega⟩ : Fin t) = ⟨0, ht_pos⟩ := Fin.ext (by dsimp; omega)
          rw [h0] at hmem
          simpa [RevResDeriv.start_eq_head, List.head_eq_getElem] using hmem
        have hex : ∃ i : Fin φ.length, (φ.get i).toFinset = C := by
          rcases href.1 C hCstart with ⟨c, hc, hEq⟩
          rcases List.get_of_mem hc with ⟨i, rfl⟩
          exact ⟨i, hEq⟩
        DecisionTree.leaf (Classical.choose hex)
      else DecisionTree.leaf defOut
    else DecisionTree.leaf defOut
  -- Verify correctness of `succDT`, `predDT`, `solDT`.
  refine ⟨⟨succDT, predDT, solDT, ?_⟩, ?_⟩
  · intro x u y hu
    have hgy_succ : ∀ v, gridSucc y v = (succDT v).eval x := fun v =>
      decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
    have hgy_pred : ∀ v, gridPred y v = (predDT v).eval x := fun v =>
      decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
    -- Characterize `gridActive y u` and `gridHasPred y u` for every grid node `u`.
    have hact_iff : ∀ v : Fin L × Fin L,
        gridActive y v ↔
          ∃ (hr : v.1.val < t) (hj : v.2.val < (row ⟨v.1.val, hr⟩).length),
            (v.1.val + 1 < t ∨ v.1.val + 1 = L) ∧
            evalRevClause x ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩) = false := by
      intro v
      simp only [gridActive_iff]
      by_cases hvL : v.1.val + 1 < L
      · simp only [hvL, ↓reduceDIte, hgy_succ, hgy_pred]
        constructor
        · rintro ⟨k, hs, _⟩
          dsimp only [succDT] at hs
          by_cases hr : v.1.val < t
          · simp only [hr, ↓reduceDIte] at hs
            by_cases hj : v.2.val < (row ⟨v.1.val, hr⟩).length
            · simp only [hj, ↓reduceDIte] at hs
              by_cases hr1 : v.1.val + 1 < t
              · simp only [hr1, ↓reduceDIte, DecisionTree.eval_bind] at hs
                refine ⟨hr, hj, Or.inl hr1, ?_⟩
                cases htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x
                · rw [htf] at hs; simp [DecisionTree.eval_leaf] at hs
                · exact (heval_testFalse _ x).mp htf
              · have hneL : v.1.val + 1 ≠ L := by omega
                simp [hr1, hneL, DecisionTree.eval_leaf] at hs
            · simp [hj, DecisionTree.eval_leaf] at hs
          · simp [hr, DecisionTree.eval_leaf] at hs
        · rintro ⟨hr, hj, hlt | heqL, hF⟩
          · have htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x = true :=
              (heval_testFalse _ x).mpr hF
            set kIdx := (downTree ⟨v.1.val, hr⟩ hlt ⟨v.2.val, hj⟩).eval x
            have hkL : kIdx.val < L := lt_of_lt_of_le kIdx.isLt (hrow_len_le ⟨v.1.val + 1, hlt⟩)
            refine ⟨⟨kIdx.val, hkL⟩, ?_, ?_⟩
            · simp only [succDT, hr, hj, hlt, ↓reduceDIte, DecisionTree.eval_bind, htf,
                ↓reduceIte, DecisionTree.eval_map, kIdx]
            · have hsp := (hmatch_spec ⟨v.1.val, hr⟩ hlt).2.2.2 x ⟨v.2.val, hj⟩ hF
              have htf2 : (testFalse ((row ⟨v.1.val + 1, hlt⟩).get kIdx)).eval x = true :=
                (heval_testFalse _ x).mpr hsp.1
              have hpos1 : 0 < v.1.val + 1 := Nat.succ_pos _
              simp only [predDT, hlt, kIdx.isLt, hpos1, ↓reduceDIte, DecisionTree.eval_bind,
                htf2, ↓reduceIte, DecisionTree.eval_map, Option.some.injEq]
              apply Fin.ext
              have hup := hsp.2
              have hsub_eq : (⟨v.1.val + 1 - 1, by omega⟩ : Fin t) = ⟨v.1.val, hr⟩ :=
                Fin.ext (by simp)
              have hcast : ∀ (h1 : v.1.val + 1 - 1 < t)
                  (h2 : (⟨v.1.val + 1 - 1, h1⟩ : Fin t).val + 1 < t)
                  (hk' : kIdx.val < (row ⟨(⟨v.1.val + 1 - 1, h1⟩ : Fin t).val + 1, h2⟩).length),
                  ((upTree ⟨v.1.val + 1 - 1, h1⟩ h2 ⟨kIdx.val, hk'⟩).eval x).val = v.2.val := by
                intro h1 h2 hk'
                have : upTree ⟨v.1.val + 1 - 1, h1⟩ h2 ⟨kIdx.val, hk'⟩ =
                    upTree ⟨v.1.val, hr⟩ hlt kIdx := by
                  have hr_eq : (⟨v.1.val + 1 - 1, h1⟩ : Fin t) = ⟨v.1.val, hr⟩ := Fin.ext (by simp)
                  cases hr_eq
                  congr 1
                rw [this, hup]
              exact hcast _ _ _
          · omega
      · simp only [hvL, ↓reduceDIte, hgy_succ]
        have hv_eq : v.1.val + 1 = L := by have := v.1.isLt; omega
        constructor
        · intro hsome
          dsimp only [succDT] at hsome
          by_cases hr : v.1.val < t
          · simp only [hr, ↓reduceDIte] at hsome
            by_cases hj : v.2.val < (row ⟨v.1.val, hr⟩).length
            · have hnotL : ¬ (L < t) := by omega
              simp only [hj, hv_eq, hnotL, ↓reduceDIte, ↓reduceIte, DecisionTree.eval_map] at hsome
              refine ⟨hr, hj, Or.inr hv_eq, ?_⟩
              cases htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x
              · rw [htf] at hsome; simp at hsome
              · exact (heval_testFalse _ x).mp htf
            · simp [hj, DecisionTree.eval_leaf] at hsome
          · simp [hr, DecisionTree.eval_leaf] at hsome
        · rintro ⟨hr, hj, _, hF⟩
          have hnot1 : ¬ (v.1.val + 1 < t) := by omega
          have htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x = true :=
            (heval_testFalse _ x).mpr hF
          dsimp only [succDT]
          rw [dite_eq_left hr, dite_eq_left hj, dite_eq_right hnot1, ite_eq_left hv_eq,
            DecisionTree.eval_map, htf]
          simp
    have hrow_get_eq : ∀ {r₁ r₂ : Fin t} (hr_eq : r₁ = r₂) {j : ℕ}
        (h1 : j < (row r₁).length) (h2 : j < (row r₂).length),
        (row r₁).get ⟨j, h1⟩ = (row r₂).get ⟨j, h2⟩ := by
      intro r₁ r₂ hr_eq; subst hr_eq; intro j _ _; rfl
    -- Helper: if `u.1.val = t - 1` and `u.2.val < (row ⟨t-1, _⟩).length` and clause at `u` is
    -- falsified, then `solDT u` outputs a falsified clause of `φ`.
    have hsol_at_start : ∀ (hr : u.1.val = t - 1) (hj : u.2.val < (row ⟨t - 1, by omega⟩).length),
        evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj⟩) = false →
        (searchProblemOfCNF φ hunsat).rel x ((solDT u).eval x) := by
      intro hr hj hF
      simp only [solDT, hr, hj, ↓reduceDIte, DecisionTree.eval_leaf, searchProblemOfCNF_rel]
      set C := (row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj⟩
      have hCstart : C ∈ π.start := by
        have hmem : C ∈ π.configs.get ⟨t - 1 - (t - 1), by omega⟩ := by
          rw [← hrow_coe ⟨t - 1, by omega⟩]
          exact Multiset.mem_coe.mpr (List.get_mem _ _)
        have h0 : (⟨t - 1 - (t - 1), by omega⟩ : Fin t) = ⟨0, ht_pos⟩ := Fin.ext (by dsimp; omega)
        rw [h0] at hmem
        simpa [RevResDeriv.start_eq_head, List.head_eq_getElem] using hmem
      have hex : ∃ i : Fin φ.length, (φ.get i).toFinset = C := by
        rcases href.1 C hCstart with ⟨c, hc, hEq⟩
        rcases List.get_of_mem hc with ⟨i, rfl⟩
        exact ⟨i, hEq⟩
      have hspec : (φ.get (Classical.choose hex)).toFinset = C := Classical.choose_spec hex
      rw [← evalRevClause_toFinset, hspec]
      exact hF
    -- Case split on the 3 `soplRel` solution types.
    rcases hu with ⟨hu1, hu2, hnotact⟩ | ⟨hulast, hact⟩ | ⟨hnotact, hpos, a, hpred, hsucc⟩
    · -- Type 1: distinguished node `(0, 0)` is inactive (possible only if `t = 1`).
      have h0lt : u.1.val < t := by omega
      have hrow0 : row ⟨u.1.val, h0lt⟩ = ∅ :: restFin.toList := by simp [row, hu1]
      have hj0 : u.2.val < (row ⟨u.1.val, h0lt⟩).length := by rw [hrow0, hu2]; simp
      have hC0 : (row ⟨u.1.val, h0lt⟩).get ⟨u.2.val, hj0⟩ = ∅ := by
        simp only [List.get_eq_getElem, hrow0, hu2, List.getElem_cons_zero]
      have hF0 : evalRevClause x ((row ⟨u.1.val, h0lt⟩).get ⟨u.2.val, hj0⟩) = false := by
        rw [hC0]; simp [evalRevClause_eq_decide]
      have ht1 : t = 1 := by
        by_contra hne
        have hlt : u.1.val + 1 < t := by omega
        exact hnotact ((hact_iff u).mpr ⟨h0lt, hj0, Or.inl hlt, hF0⟩)
      have hu_last : u.1.val = t - 1 := by omega
      have hj0' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
        have : (⟨u.1.val, h0lt⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hu_last
        simpa [this] using hj0
      have hF0' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj0'⟩) = false := by
        rw [← hrow_get_eq (Fin.ext hu_last) hj0 hj0']; exact hF0
      exact hsol_at_start hu_last hj0' hF0'
    · -- Type 2: active sink on last row (`u.1.val + 1 = L`).
      rcases (hact_iff u).mp hact with ⟨hr, hj, _, hF⟩
      have hu_last : u.1.val = t - 1 := by omega
      have hj' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
        have : (⟨u.1.val, hr⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hu_last
        simpa [this] using hj
      have hF' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj'⟩) = false := by
        rw [← hrow_get_eq (Fin.ext hu_last) hj hj']; exact hF
      exact hsol_at_start hu_last hj' hF'
    · -- Type 3: proper sink (`¬ gridActive y u`, matched predecessor `a`).
      rw [hgy_pred] at hpred
      dsimp only [predDT] at hpred
      by_cases hr : u.1.val < t
      · simp only [hr, ↓reduceDIte] at hpred
        by_cases hj : u.2.val < (row ⟨u.1.val, hr⟩).length
        · simp only [hj, hpos, ↓reduceDIte, DecisionTree.eval_bind] at hpred
          cases htf : (testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)).eval x
          · rw [htf] at hpred; simp [DecisionTree.eval_leaf] at hpred
          · have hF := (heval_testFalse _ x).mp htf
            have hu_last : u.1.val = t - 1 := by
              by_contra hne
              have hlt : u.1.val + 1 < t := by omega
              exact hnotact ((hact_iff u).mpr ⟨hr, hj, Or.inl hlt, hF⟩)
            have hj' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
              have : (⟨u.1.val, hr⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hu_last
              simpa [this] using hj
            have hF' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj'⟩) = false := by
              rw [← hrow_get_eq (Fin.ext hu_last) hj hj']; exact hF
            exact hsol_at_start hu_last hj' hF'
        · simp [hj, DecisionTree.eval_leaf] at hpred
      · simp [hr, DecisionTree.eval_leaf] at hpred
  · -- Depth bound `≤ d + 1`.
    refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
    · dsimp only [succDT]
      split_ifs with hr hj hr1 hL1
      · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun b => ?_) ?_
        · split_ifs
          · rw [DecisionTree.depth_map]
            exact (hmatch_spec ⟨u.1.val, hr⟩ hr1).2.1 ⟨u.2.val, hj⟩
          · simp [DecisionTree.depth_leaf]
        · have h1 := hdepth_testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
          have h2 := hcard_row ⟨u.1.val, hr⟩ ⟨u.2.val, hj⟩
          omega
      · rw [DecisionTree.depth_map]
        have h1 := hdepth_testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
        have h2 := hcard_row ⟨u.1.val, hr⟩ ⟨u.2.val, hj⟩
        omega
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
    · dsimp only [predDT]
      split_ifs with hr hj hpos
      · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun b => ?_) ?_
        · split_ifs
          · rw [DecisionTree.depth_map]
            exact (hmatch_spec ⟨u.1.val - 1, by omega⟩ (by dsimp; omega)).1 _
          · simp [DecisionTree.depth_leaf]
        · have h1 := hdepth_testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
          have h2 := hcard_row ⟨u.1.val, hr⟩ ⟨u.2.val, hj⟩
          omega
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
    · dsimp only [solDT]
      split_ifs <;> simp [DecisionTree.depth_leaf]

/-- **Lemma 9 (`lem:revres-sopl`, `main.tex:1304-1371`, `RevResT` part)**: a width-`d`, size-`L`
`RevResT` refutation of `φ` yields a depth-`(d + 1)` pointer-level `EoPL_L`-formulation of
`S(φ)`. -/
public theorem lemma_revrest_to_eopl {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (π : RevResDeriv V) (hrefT : π.IsRefutationT φ)
    {d L : ℕ} [NeZero L] (hw : π.width ≤ d) (hL : π.size ≤ L) :
    ∃ F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L true,
      F.HasDepth (d + 1) := by
  classical
  rcases hrefT with ⟨hstart_mem, restFin, hfin_eq, hrest_weak⟩
  have href : π.IsRefutation φ := ⟨hstart_mem, by rw [hfin_eq]; exact Multiset.mem_cons_self _ _⟩
  have hφne : 0 < φ.length := by
    by_contra h0
    simp only [not_lt, Nat.le_zero, List.length_eq_zero_iff] at h0
    exact hunsat ⟨fun _ => false, by simp [h0, CNF.eval]⟩
  let defOut : Fin φ.length := ⟨0, hφne⟩
  let t : ℕ := π.configs.length
  have ht_pos : 0 < t := List.length_pos_iff.mpr π.nonempty
  have ht_le_L : t ≤ L := by
    have hsum : t ≤ π.size := by
      simp only [RevResDeriv.size_eq_sum]
      have hge : ∀ M ∈ π.configs, 1 ≤ M.card := fun M hM => revRes_configs_card_pos π href hM
      have hgen : ∀ (K : List (Multiset (RevClause V))), (∀ M ∈ K, 1 ≤ M.card) →
          K.length ≤ (K.map Multiset.card).sum := by
        intro K hK
        induction K with
        | nil => simp
        | cons a b ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hK a List.mem_cons_self
          have := ih (fun M hM => hK M (List.mem_cons_of_mem a hM))
          omega
      exact hgen π.configs hge
    omega
  have hcard_le_L : ∀ k : Fin t, (π.configs.get k).card ≤ L := fun k => by
    have hle : (π.configs.get k).card ≤ π.size :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.mpr ⟨π.configs.get k, List.get_mem _ k, rfl⟩)
    omega
  let row (r : Fin t) : List (RevClause V) :=
    if r.val = 0 then ∅ :: restFin.toList
    else (π.configs.get ⟨t - 1 - r.val, by omega⟩).toList
  have hrow_coe : ∀ r : Fin t,
      (row r : Multiset (RevClause V)) = π.configs.get ⟨t - 1 - r.val, by omega⟩ := by
    intro r; dsimp only [row]; split_ifs with hr0
    · have hlast : π.configs.get ⟨t - 1 - r.val, by omega⟩ = π.finish := by
        have : t - 1 - r.val = π.configs.length - 1 := by omega
        simp [RevResDeriv.finish_eq_getLast, List.getLast_eq_getElem, this]
      rw [hlast, hfin_eq]
      change (∅ ::ₘ (restFin.toList : Multiset (RevClause V))) = _
      rw [Multiset.coe_toList]
    · exact Multiset.coe_toList _
  have hrow_len_le : ∀ r : Fin t, (row r).length ≤ L := fun r => by
    have hcoe := congrArg Multiset.card (hrow_coe r)
    rw [Multiset.coe_card] at hcoe; rw [hcoe]; exact hcard_le_L _
  have hstep_adj : ∀ (r : Fin t) (hr : r.val + 1 < t),
      RevResStep V (row ⟨r.val + 1, hr⟩ : Multiset (RevClause V))
        (row r : Multiset (RevClause V)) := by
    intro r hr
    rw [hrow_coe, hrow_coe]
    have hch := List.isChain_iff_getElem.mp π.valid (t - 2 - r.val) (by omega)
    have hidx1 : t - 1 - (r.val + 1) = t - 2 - r.val := by omega
    have hidx2 : t - 1 - r.val = (t - 2 - r.val) + 1 := by omega
    simp only [List.get_eq_getElem, hidx1, hidx2]
    exact hch
  let matchOf (r : Fin t) (hr : r.val + 1 < t) := revResStep_list_matching (hstep_adj r hr)
  let upTree (r : Fin t) (hr : r.val + 1 < t) := Classical.choose (matchOf r hr)
  let downTree (r : Fin t) (hr : r.val + 1 < t) :=
    Classical.choose (Classical.choose_spec (matchOf r hr))
  have hmatch_spec : ∀ (r : Fin t) (hr : r.val + 1 < t),
      (∀ a, (upTree r hr a).depth ≤ 1) ∧
      (∀ b, (downTree r hr b).depth ≤ 1) ∧
      (∀ x a, evalRevClause x ((row ⟨r.val + 1, hr⟩).get a) = false →
        evalRevClause x ((row r).get ((upTree r hr a).eval x)) = false ∧
        (downTree r hr ((upTree r hr a).eval x)).eval x = a) ∧
      (∀ x b, evalRevClause x ((row r).get b) = false →
        evalRevClause x ((row ⟨r.val + 1, hr⟩).get ((downTree r hr b).eval x)) = false ∧
        (upTree r hr ((downTree r hr b).eval x)).eval x = b) :=
    fun r hr => Classical.choose_spec (Classical.choose_spec (matchOf r hr))
  let testFalse (C : RevClause V) : DecisionTree V Bool := dtListAllFalse C.toList
  have heval_testFalse : ∀ (C : RevClause V) (x : V → Bool),
      (testFalse C).eval x = true ↔ evalRevClause x C = false := by
    intro C x
    rw [eval_dtListAllFalse, ← Bool.not_eq_true, evalRevClause_eq_true_iff]
    push Not; simp only [Finset.mem_toList]
  have hdepth_testFalse : ∀ (C : RevClause V), (testFalse C).depth ≤ C.card := fun C => by
    have := depth_dtListAllFalse_le C.toList; rwa [Finset.length_toList] at this
  have hcard_row : ∀ (r : Fin t) (j : Fin (row r).length), ((row r).get j).card ≤ d := by
    intro r j
    have hmem : (row r).get j ∈ π.configs.get ⟨t - 1 - r.val, by omega⟩ := by
      rw [← hrow_coe r]; exact Multiset.mem_coe.mpr (List.get_mem _ j)
    exact le_trans (π.card_le_width (List.get_mem _ _) hmem) hw
  let zL : Fin L := ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩
  let succDT (u : Fin L × Fin L) : DecisionTree V (Option (Fin L)) :=
    if hr : u.1.val < t then
      if hj : u.2.val < (row ⟨u.1.val, hr⟩).length then
        let C := (row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩
        if hr1 : u.1.val + 1 < t then
          (testFalse C).bind fun isF =>
            if isF then
              (downTree ⟨u.1.val, hr⟩ hr1 ⟨u.2.val, hj⟩).map fun k =>
                some ⟨k.val, lt_of_lt_of_le k.isLt (hrow_len_le ⟨u.1.val + 1, hr1⟩)⟩
            else DecisionTree.leaf none
        else if u.1.val + 1 = L then
          (testFalse C).map fun isF => if isF then some zL else none
        else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  let predDT (u : Fin L × Fin L) : DecisionTree V (Option (Fin L)) :=
    if hr : u.1.val < t then
      if hj : u.2.val < (row ⟨u.1.val, hr⟩).length then
        let C := (row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩
        if hpos : 0 < u.1.val then
          have hrPrev : u.1.val - 1 < t := by omega
          have hrNext : (⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1 < t := by dsimp; omega
          have hrowEq : row ⟨(⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1, hrNext⟩ =
              row ⟨u.1.val, hr⟩ := by
            congr 1; apply Fin.ext; dsimp; omega
          (testFalse C).bind fun isF =>
            if isF then
              (upTree ⟨u.1.val - 1, hrPrev⟩ hrNext
                ⟨u.2.val, by rw [hrowEq]; exact hj⟩).map fun k =>
                  some ⟨k.val, lt_of_lt_of_le k.isLt (hrow_len_le ⟨u.1.val - 1, hrPrev⟩)⟩
            else DecisionTree.leaf none
        else DecisionTree.leaf none
      else DecisionTree.leaf none
    else DecisionTree.leaf none
  -- Solution tree: on row `t - 1` (`π.start`) outputs the clause in `φ`;
  -- on row `0`, column `j ≥ 1` (`restFin`) outputs the clause of `φ` weakened to `C_{0, j}`!
  let solDT (u : Fin L × Fin L) : DecisionTree V (Fin φ.length) :=
    if hr : u.1.val = t - 1 then
      if hj : u.2.val < (row ⟨t - 1, by omega⟩).length then
        let C := (row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj⟩
        have hCstart : C ∈ π.start := by
          have hmem : C ∈ π.configs.get ⟨t - 1 - (t - 1), by omega⟩ := by
            rw [← hrow_coe ⟨t - 1, by omega⟩]
            exact Multiset.mem_coe.mpr (List.get_mem _ _)
          have h0 : (⟨t - 1 - (t - 1), by omega⟩ : Fin t) = ⟨0, ht_pos⟩ := Fin.ext (by dsimp; omega)
          rw [h0] at hmem
          simpa [RevResDeriv.start_eq_head, List.head_eq_getElem] using hmem
        have hex : ∃ i : Fin φ.length, (φ.get i).toFinset = C := by
          rcases hstart_mem C hCstart with ⟨c, hc, hEq⟩
          rcases List.get_of_mem hc with ⟨i, rfl⟩
          exact ⟨i, hEq⟩
        DecisionTree.leaf (Classical.choose hex)
      else DecisionTree.leaf defOut
    else if hr0 : u.1.val = 0 then
      if hjpos : 0 < u.2.val then
        if hj : u.2.val - 1 < restFin.toList.length then
          let C := restFin.toList.get ⟨u.2.val - 1, hj⟩
          have hCrest : C ∈ restFin := Multiset.mem_toList.mp (List.get_mem _ _)
          have hex : ∃ i : Fin φ.length, (φ.get i).toFinset ⊆ C := by
            rcases hrest_weak C hCrest with ⟨c, hc, hsub⟩
            rcases List.get_of_mem hc with ⟨i, rfl⟩
            exact ⟨i, hsub⟩
          DecisionTree.leaf (Classical.choose hex)
        else DecisionTree.leaf defOut
      else DecisionTree.leaf defOut
    else DecisionTree.leaf defOut
  refine ⟨⟨succDT, predDT, solDT, ?_⟩, ?_⟩
  · intro x u y hu
    have hgy_succ : ∀ v, gridSucc y v = (succDT v).eval x := fun v =>
      decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
    have hgy_pred : ∀ v, gridPred y v = (predDT v).eval x := fun v =>
      decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _
    have hact_iff : ∀ v : Fin L × Fin L,
        gridActive y v ↔
          ∃ (hr : v.1.val < t) (hj : v.2.val < (row ⟨v.1.val, hr⟩).length),
            (v.1.val + 1 < t ∨ v.1.val + 1 = L) ∧
            evalRevClause x ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩) = false := by
      intro v; simp only [gridActive_iff]
      by_cases hvL : v.1.val + 1 < L
      · simp only [hvL, ↓reduceDIte, hgy_succ, hgy_pred]
        constructor
        · rintro ⟨k, hs, _⟩; dsimp only [succDT] at hs
          by_cases hr : v.1.val < t
          · simp only [hr, ↓reduceDIte] at hs
            by_cases hj : v.2.val < (row ⟨v.1.val, hr⟩).length
            · simp only [hj, ↓reduceDIte] at hs
              by_cases hr1 : v.1.val + 1 < t
              · simp only [hr1, ↓reduceDIte, DecisionTree.eval_bind] at hs
                refine ⟨hr, hj, Or.inl hr1, ?_⟩
                cases htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x
                · rw [htf] at hs; simp [DecisionTree.eval_leaf] at hs
                · exact (heval_testFalse _ x).mp htf
              · have hneL : v.1.val + 1 ≠ L := by omega
                simp [hr1, hneL, DecisionTree.eval_leaf] at hs
            · simp [hj, DecisionTree.eval_leaf] at hs
          · simp [hr, DecisionTree.eval_leaf] at hs
        · rintro ⟨hr, hj, hlt | heqL, hF⟩
          · have htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x = true :=
              (heval_testFalse _ x).mpr hF
            set kIdx := (downTree ⟨v.1.val, hr⟩ hlt ⟨v.2.val, hj⟩).eval x
            have hkL : kIdx.val < L := lt_of_lt_of_le kIdx.isLt (hrow_len_le ⟨v.1.val + 1, hlt⟩)
            refine ⟨⟨kIdx.val, hkL⟩, ?_, ?_⟩
            · simp only [succDT, hr, hj, hlt, ↓reduceDIte, DecisionTree.eval_bind, htf,
                ↓reduceIte, DecisionTree.eval_map, kIdx]
            · have hsp := (hmatch_spec ⟨v.1.val, hr⟩ hlt).2.2.2 x ⟨v.2.val, hj⟩ hF
              have htf2 : (testFalse ((row ⟨v.1.val + 1, hlt⟩).get kIdx)).eval x = true :=
                (heval_testFalse _ x).mpr hsp.1
              have hpos1 : 0 < v.1.val + 1 := Nat.succ_pos _
              simp only [predDT, hlt, kIdx.isLt, hpos1, ↓reduceDIte, DecisionTree.eval_bind,
                htf2, ↓reduceIte, DecisionTree.eval_map, Option.some.injEq]
              apply Fin.ext
              have hup := hsp.2
              have hcast : ∀ (h1 : v.1.val + 1 - 1 < t)
                  (h2 : (⟨v.1.val + 1 - 1, h1⟩ : Fin t).val + 1 < t)
                  (hk' : kIdx.val < (row ⟨(⟨v.1.val + 1 - 1, h1⟩ : Fin t).val + 1, h2⟩).length),
                  ((upTree ⟨v.1.val + 1 - 1, h1⟩ h2 ⟨kIdx.val, hk'⟩).eval x).val = v.2.val := by
                intro h1 h2 hk'
                have : upTree ⟨v.1.val + 1 - 1, h1⟩ h2 ⟨kIdx.val, hk'⟩ =
                    upTree ⟨v.1.val, hr⟩ hlt kIdx := by
                  have hr_eq : (⟨v.1.val + 1 - 1, h1⟩ : Fin t) = ⟨v.1.val, hr⟩ := Fin.ext (by simp)
                  cases hr_eq; congr 1
                rw [this, hup]
              exact hcast _ _ _
          · omega
      · simp only [hvL, ↓reduceDIte, hgy_succ]
        have hv_eq : v.1.val + 1 = L := by have := v.1.isLt; omega
        constructor
        · intro hsome; dsimp only [succDT] at hsome
          by_cases hr : v.1.val < t
          · simp only [hr, ↓reduceDIte] at hsome
            by_cases hj : v.2.val < (row ⟨v.1.val, hr⟩).length
            · have hnotL : ¬ (L < t) := by omega
              simp only [hj, hv_eq, hnotL, ↓reduceDIte, ↓reduceIte, DecisionTree.eval_map] at hsome
              refine ⟨hr, hj, Or.inr hv_eq, ?_⟩
              cases htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x
              · rw [htf] at hsome; simp at hsome
              · exact (heval_testFalse _ x).mp htf
            · simp [hj, DecisionTree.eval_leaf] at hsome
          · simp [hr, DecisionTree.eval_leaf] at hsome
        · rintro ⟨hr, hj, _, hF⟩
          have hnot1 : ¬ (v.1.val + 1 < t) := by omega
          have htf : (testFalse ((row ⟨v.1.val, hr⟩).get ⟨v.2.val, hj⟩)).eval x = true :=
            (heval_testFalse _ x).mpr hF
          dsimp only [succDT]
          rw [dite_eq_left hr, dite_eq_left hj, dite_eq_right hnot1, ite_eq_left hv_eq,
            DecisionTree.eval_map, htf]
          simp
    have hrow_get_eq : ∀ {r₁ r₂ : Fin t} (hr_eq : r₁ = r₂) {j : ℕ}
        (h1 : j < (row r₁).length) (h2 : j < (row r₂).length),
        (row r₁).get ⟨j, h1⟩ = (row r₂).get ⟨j, h2⟩ := by
      intro r₁ r₂ hr_eq; subst hr_eq; intro j _ _; rfl
    -- Every falsified node on rows `1 ≤ r < t` has an active predecessor on row `r - 1`!
    have hhasPred_of_pos : ∀ (hr : u.1.val < t) (hj : u.2.val < (row ⟨u.1.val, hr⟩).length)
        (hpos : 0 < u.1.val),
        evalRevClause x ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩) = false →
        gridHasPred y u := by
      intro hr hj hpos hF
      have hrPrev : u.1.val - 1 < t := by omega
      have hrNext : (⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1 < t := by dsimp; omega
      have hrowEq : row ⟨(⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1, hrNext⟩ = row ⟨u.1.val, hr⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      set aIdx := (upTree ⟨u.1.val - 1, hrPrev⟩ hrNext ⟨u.2.val, by rw [hrowEq]; exact hj⟩).eval x
      have haL : aIdx.val < L := lt_of_lt_of_le aIdx.isLt (hrow_len_le ⟨u.1.val - 1, hrPrev⟩)
      refine ⟨hpos, ⟨aIdx.val, haL⟩, ?_, ?_⟩
      · rw [hgy_pred]
        have htf : (testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)).eval x = true :=
          (heval_testFalse _ x).mpr hF
        simp only [predDT, hr, hj, hpos, ↓reduceDIte, DecisionTree.eval_bind, htf,
          ↓reduceIte, DecisionTree.eval_map, aIdx]
      · rw [hgy_succ]
        have hF' : evalRevClause x
            ((row ⟨(⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1, hrNext⟩).get
              ⟨u.2.val, by rw [hrowEq]; exact hj⟩) = false := by
          have heq : (⟨(⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1, hrNext⟩ : Fin t) =
              ⟨u.1.val, hr⟩ := Fin.ext (by dsimp; omega)
          rw [hrow_get_eq heq _ hj]; exact hF
        have hsp := (hmatch_spec ⟨u.1.val - 1, hrPrev⟩ hrNext).2.2.1 x
          ⟨u.2.val, by rw [hrowEq]; exact hj⟩ hF'
        have htf2 : (testFalse ((row ⟨u.1.val - 1, hrPrev⟩).get aIdx)).eval x = true :=
          (heval_testFalse _ x).mpr hsp.1
        have hlt2 : u.1.val - 1 + 1 < t := by omega
        simp only [succDT, hrPrev, aIdx.isLt, hlt2, ↓reduceDIte, DecisionTree.eval_bind,
          htf2, ↓reduceIte, DecisionTree.eval_map, Option.some.injEq]
        apply Fin.ext
        exact congrArg
          (Fin.val (n := (row ⟨(⟨u.1.val - 1, hrPrev⟩ : Fin t).val + 1, hrNext⟩).length))
          hsp.2
    have hsol_at_start : ∀ (hr : u.1.val = t - 1) (hj : u.2.val < (row ⟨t - 1, by omega⟩).length),
        evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj⟩) = false →
        (searchProblemOfCNF φ hunsat).rel x ((solDT u).eval x) := by
      intro hr hj hF
      simp only [solDT, hr, hj, ↓reduceDIte, DecisionTree.eval_leaf, searchProblemOfCNF_rel]
      set C := (row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj⟩
      have hCstart : C ∈ π.start := by
        have hmem : C ∈ π.configs.get ⟨t - 1 - (t - 1), by omega⟩ := by
          rw [← hrow_coe ⟨t - 1, by omega⟩]
          exact Multiset.mem_coe.mpr (List.get_mem _ _)
        have h0 : (⟨t - 1 - (t - 1), by omega⟩ : Fin t) = ⟨0, ht_pos⟩ := Fin.ext (by dsimp; omega)
        rw [h0] at hmem
        simpa [RevResDeriv.start_eq_head, List.head_eq_getElem] using hmem
      have hex : ∃ i : Fin φ.length, (φ.get i).toFinset = C := by
        rcases hstart_mem C hCstart with ⟨c, hc, hEq⟩
        rcases List.get_of_mem hc with ⟨i, rfl⟩
        exact ⟨i, hEq⟩
      have hspec : (φ.get (Classical.choose hex)).toFinset = C := Classical.choose_spec hex
      rw [← evalRevClause_toFinset, hspec]; exact hF
    rcases hu with hsopl | ⟨hne00, hact, hnopred⟩
    · rcases hsopl with ⟨hu1, hu2, hnotact⟩ | ⟨hulast, hact⟩ | ⟨hnotact, hpos, a, hpred, _⟩
      · have h0lt : u.1.val < t := by omega
        have hrow0 : row ⟨u.1.val, h0lt⟩ = ∅ :: restFin.toList := by simp [row, hu1]
        have hj0 : u.2.val < (row ⟨u.1.val, h0lt⟩).length := by rw [hrow0, hu2]; simp
        have hC0 : (row ⟨u.1.val, h0lt⟩).get ⟨u.2.val, hj0⟩ = ∅ := by
          simp only [List.get_eq_getElem, hrow0, hu2, List.getElem_cons_zero]
        have hF0 : evalRevClause x ((row ⟨u.1.val, h0lt⟩).get ⟨u.2.val, hj0⟩) = false := by
          rw [hC0]; simp [evalRevClause_eq_decide]
        have ht1 : t = 1 := by
          by_contra hne
          exact hnotact ((hact_iff u).mpr ⟨h0lt, hj0, Or.inl (by omega), hF0⟩)
        have hu_last : u.1.val = t - 1 := by omega
        have hj0' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
          have : (⟨u.1.val, h0lt⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hu_last
          simpa [this] using hj0
        have hF0' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj0'⟩) = false := by
          rw [← hrow_get_eq (Fin.ext hu_last) hj0 hj0']; exact hF0
        exact hsol_at_start hu_last hj0' hF0'
      · rcases (hact_iff u).mp hact with ⟨hr, hj, _, hF⟩
        have hu_last : u.1.val = t - 1 := by omega
        have hj' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
          have : (⟨u.1.val, hr⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hu_last
          simpa [this] using hj
        have hF' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj'⟩) = false := by
          rw [← hrow_get_eq (Fin.ext hu_last) hj hj']; exact hF
        exact hsol_at_start hu_last hj' hF'
      · rw [hgy_pred] at hpred; dsimp only [predDT] at hpred
        by_cases hr : u.1.val < t
        · simp only [hr, ↓reduceDIte] at hpred
          by_cases hj : u.2.val < (row ⟨u.1.val, hr⟩).length
          · simp only [hj, hpos, ↓reduceDIte, DecisionTree.eval_bind] at hpred
            cases htf : (testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)).eval x
            · rw [htf] at hpred; simp [DecisionTree.eval_leaf] at hpred
            · have hF := (heval_testFalse _ x).mp htf
              have hu_last : u.1.val = t - 1 := by
                by_contra hne
                exact hnotact ((hact_iff u).mpr ⟨hr, hj, Or.inl (by omega), hF⟩)
              have hj' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
                have : (⟨u.1.val, hr⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hu_last
                simpa [this] using hj
              have hF' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj'⟩) = false := by
                rw [← hrow_get_eq (Fin.ext hu_last) hj hj']; exact hF
              exact hsol_at_start hu_last hj' hF'
          · simp [hj, DecisionTree.eval_leaf] at hpred
        · simp [hr, DecisionTree.eval_leaf] at hpred
    · -- Type 4: proper source (`u ≠ (0, 0)`, `gridActive y u`, `¬ gridHasPred y u`).
      rcases (hact_iff u).mp hact with ⟨hr, hj, _, hF⟩
      have hu1 : u.1.val = 0 := by
        by_contra hne
        exact hnopred (hhasPred_of_pos hr hj (Nat.pos_of_ne_zero hne) hF)
      have hu2pos : 0 < u.2.val := by
        rcases hne00 with h1 | h2
        · exact absurd hu1 h1
        · exact Nat.pos_of_ne_zero h2
      by_cases hlast : u.1.val = t - 1
      · have hj' : u.2.val < (row ⟨t - 1, by omega⟩).length := by
          have : (⟨u.1.val, hr⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext hlast
          simpa [this] using hj
        have hF' : evalRevClause x ((row ⟨t - 1, by omega⟩).get ⟨u.2.val, hj'⟩) = false := by
          rw [← hrow_get_eq (Fin.ext hlast) hj hj']; exact hF
        exact hsol_at_start hlast hj' hF'
      · have hrow0 : row ⟨u.1.val, hr⟩ = ∅ :: restFin.toList := by simp [row, hu1]
        have hj_rest : u.2.val - 1 < restFin.toList.length := by
          rw [hrow0, List.length_cons] at hj; omega
        have hC_eq : (row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩ =
            restFin.toList.get ⟨u.2.val - 1, hj_rest⟩ := by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          have h1 : (row ⟨u.1.val, hr⟩)[u.2.val]'hj =
              (∅ :: restFin.toList)[u.2.val]'(by rwa [← hrow0]) := by congr 1
          have h2 : (∅ :: restFin.toList)[u.2.val]'(by rwa [← hrow0]) =
              (∅ :: restFin.toList)[(u.2.val - 1) + 1]'(by
                rw [List.length_cons]; exact Nat.add_lt_add_right hj_rest 1) := by
            congr 1; omega
          rw [h1, h2, List.getElem_cons_succ]
        rw [hC_eq] at hF
        set C := restFin.toList.get ⟨u.2.val - 1, hj_rest⟩
        have hCrest : C ∈ restFin := Multiset.mem_toList.mp (List.get_mem _ _)
        have hex : ∃ i : Fin φ.length, (φ.get i).toFinset ⊆ C := by
          rcases hrest_weak C hCrest with ⟨c, hc, hsub⟩
          rcases List.get_of_mem hc with ⟨i, rfl⟩
          exact ⟨i, hsub⟩
        have hsol_ev : (solDT u).eval x = Classical.choose hex := by
          dsimp only [solDT]
          rw [dite_eq_right hlast, dite_eq_left hu1, dite_eq_left hu2pos, dite_eq_left hj_rest,
            DecisionTree.eval_leaf]
        change (φ.get ((solDT u).eval x)).eval x = false
        rw [hsol_ev]
        have hsub : (φ.get (Classical.choose hex)).toFinset ⊆ C := Classical.choose_spec hex
        rw [← evalRevClause_toFinset]
        by_contra hne
        simp only [Bool.not_eq_false] at hne
        rcases (evalRevClause_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
        have htrue : evalRevClause x C = true :=
          (evalRevClause_eq_true_iff x C).mpr ⟨l, hsub hl, hxl⟩
        rw [htrue] at hF
        exact Bool.false_ne_true hF.symm
  · refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
    · dsimp only [succDT]
      split_ifs with hr hj hr1 hL1
      · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun b => ?_) ?_
        · split_ifs
          · rw [DecisionTree.depth_map]
            exact (hmatch_spec ⟨u.1.val, hr⟩ hr1).2.1 ⟨u.2.val, hj⟩
          · simp [DecisionTree.depth_leaf]
        · have h1 := hdepth_testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
          have h2 := hcard_row ⟨u.1.val, hr⟩ ⟨u.2.val, hj⟩
          omega
      · rw [DecisionTree.depth_map]
        have h1 := hdepth_testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
        have h2 := hcard_row ⟨u.1.val, hr⟩ ⟨u.2.val, hj⟩
        omega
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
    · dsimp only [predDT]
      split_ifs with hr hj hpos
      · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 1) fun b => ?_) ?_
        · split_ifs
          · rw [DecisionTree.depth_map]
            exact (hmatch_spec ⟨u.1.val - 1, by omega⟩ (by dsimp; omega)).1 _
          · simp [DecisionTree.depth_leaf]
        · have h1 := hdepth_testFalse ((row ⟨u.1.val, hr⟩).get ⟨u.2.val, hj⟩)
          have h2 := hcard_row ⟨u.1.val, hr⟩ ⟨u.2.val, hj⟩
          omega
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
      · simp [DecisionTree.depth_leaf]
    · dsimp only [solDT]
      split_ifs <;> simp [DecisionTree.depth_leaf]

/-! ## Lemma 10 (`lem:reversible-weakening`, `main.tex:1423-1433`): block weakening in `RevRes` -/

/-- **Lemma 10 (`lem:reversible-weakening`, `main.tex:1423-1433`, forward direction)**:
from `{C}` disjoint from an injective `k`-bit variable block `var`, derive the `2^k` clauses
`{C ∪ (blockNeClause var v).toFinset : v < 2^k}` in width `≤ C.card + k`, `≤ 2^k`
configurations, and max multiset cardinality `≤ 2^k` (size `≤ 4^k`). -/
public theorem lemma_reversible_weakening {V : Type*} [DecidableEq V]
    {k : ℕ} (C : RevClause V) (var : Fin k → V)
    (hinj : Function.Injective var)
    (hdisj : ∀ t : Fin k, (var t, true) ∉ C ∧ (var t, false) ∉ C) :
    ∃ π : RevResDeriv V,
      π.start = {C} ∧
      π.finish =
        ((List.range (2 ^ k)).map fun v => C ∪ (blockNeClause var v).toFinset :
          Multiset (RevClause V)) ∧
      π.width ≤ C.card + k ∧
      π.configs.length ≤ 2 ^ k ∧
      (∀ M ∈ π.configs, M.card ≤ 2 ^ k) := by
  induction k generalizing C with
  | zero =>
    refine ⟨RevResDeriv.refl {C}, rfl, ?_, ?_, by simp [RevResDeriv.refl_configs], ?_⟩
    · simp [RevResDeriv.refl_finish, blockNeClause_eq_map]
    · rw [RevResDeriv.width_le_iff]; simp [RevResDeriv.refl_configs]
    · intro M hM; simp only [RevResDeriv.refl_configs, List.mem_singleton] at hM; subst hM; simp
  | succ k ih =>
    have h0 := hdisj 0
    have hstep0 : RevResStep V {C}
        (insert (var 0, true) C ::ₘ insert (var 0, false) C ::ₘ 0) :=
      RevResStep.weaken 0 C (var 0) h0.1 h0.2
    let var' : Fin k → V := fun t => var t.succ
    have hinj' : Function.Injective var' := fun a b h => Fin.succ_injective _ (hinj h)
    have hdisj_b : ∀ (b : Bool) (t : Fin k),
        (var' t, true) ∉ insert (var 0, b) C ∧ (var' t, false) ∉ insert (var 0, b) C := by
      intro b t
      have hne : var t.succ ≠ var 0 := fun h => Fin.succ_ne_zero t (hinj h)
      have hdt := hdisj t.succ
      exact ⟨fun h => by
          rcases Finset.mem_insert.mp h with heq | hC
          · exact hne (congrArg Prod.fst heq)
          · exact hdt.1 hC,
        fun h => by
          rcases Finset.mem_insert.mp h with heq | hC
          · exact hne (congrArg Prod.fst heq)
          · exact hdt.2 hC⟩
    obtain ⟨π0, hs0, hf0, hw0, hlen0, hc0⟩ := ih (insert (var 0, true) C) var' hinj' (hdisj_b true)
    obtain ⟨π1, hs1, hf1, hw1, hlen1, hc1⟩ :=
      ih (insert (var 0, false) C) var' hinj' (hdisj_b false)
    have hcard_ins : ∀ b : Bool, (insert (var 0, b) C).card ≤ C.card + 1 := fun b =>
      Finset.card_insert_le _ _
    have hdst1_w : ∀ D ∈ π0.finish, D.card ≤ C.card + (k + 1) := fun D hD =>
      le_trans (π0.card_le_width (List.getLast_mem π0.nonempty) hD)
        (by have := hcard_ins true; omega)
    let πA := RevResDeriv.single hstep0
    let πB := π0.addRight {insert (var 0, false) C}
    let πC := π1.addRight π0.finish
    have hlinkAB : πA.finish = πB.start := by
      rw [RevResDeriv.start_addRight, hs0]
      simp [πA, RevResDeriv.single_finish]
    have hlinkBC : (πA.trans πB hlinkAB).finish = πC.start := by
      rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight, hs1,
        add_comm]
    let π := (πA.trans πB hlinkAB).trans πC hlinkBC
    -- Match `π0.finish + π1.finish` with `List.range (2 ^ (k + 1))` via `v ↦ 2 * v` and `2 * v +
    -- 1`.
    have hblock_step : ∀ (v : ℕ),
        (blockNeClause var (2 * v)).toFinset =
          insert (var 0, true) (blockNeClause var' v).toFinset ∧
        (blockNeClause var (2 * v + 1)).toFinset =
          insert (var 0, false) (blockNeClause var' v).toFinset := by
      intro v
      have hdiv0 : (2 * v) / 2 = v := by omega
      have hdiv1 : (2 * v + 1) / 2 = v := by omega
      have hmod0 : (2 * v) % 2 = 0 := by omega
      have hmod1 : (2 * v + 1) % 2 = 1 := by omega
      constructor
      · ext ⟨u, b⟩
        simp only [blockNeClause_eq_map, List.mem_toFinset, List.mem_map, List.mem_finRange,
          true_and,
          Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨t, rfl, rfl⟩
          refine Fin.cases ?_ ?_ t
          · left; simp [Nat.testBit_zero, hmod0]
          · intro j; right; exact ⟨j, rfl, by simp [Nat.testBit_add_one, hdiv0]⟩
        · rintro (⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
          · exact ⟨0, rfl, by simp [Nat.testBit_zero, hmod0]⟩
          · exact ⟨j.succ, rfl, by simp [Nat.testBit_add_one, hdiv0]⟩
      · ext ⟨u, b⟩
        simp only [blockNeClause_eq_map, List.mem_toFinset, List.mem_map, List.mem_finRange,
          true_and,
          Finset.mem_insert, Prod.mk.injEq]
        constructor
        · rintro ⟨t, rfl, rfl⟩
          refine Fin.cases ?_ ?_ t
          · left; simp [Nat.testBit_zero, hmod1]
          · intro j; right; exact ⟨j, rfl, by simp [Nat.testBit_add_one, hdiv1]⟩
        · rintro (⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
          · exact ⟨0, rfl, by simp [Nat.testBit_zero, hmod1]⟩
          · exact ⟨j.succ, rfl, by simp [Nat.testBit_add_one, hdiv1]⟩
    have hrange_split :
        ((List.range (2 ^ (k + 1))).map fun v => C ∪ (blockNeClause var v).toFinset :
          Multiset (RevClause V)) =
        ((List.range (2 ^ k)).map fun v => insert (var 0,
          true) C ∪ (blockNeClause var' v).toFinset :
          Multiset (RevClause V)) +
        ((List.range (2 ^ k)).map fun v => insert (var 0,
          false) C ∪ (blockNeClause var' v).toFinset :
          Multiset (RevClause V)) := by
      have hgen : ∀ n : ℕ,
          ((List.range (2 * n)).map fun v => C ∪ (blockNeClause var v).toFinset :
            Multiset (RevClause V)) =
          ((List.range n).map fun v => insert (var 0, true) C ∪ (blockNeClause var' v).toFinset :
            Multiset (RevClause V)) +
          ((List.range n).map fun v => insert (var 0, false) C ∪ (blockNeClause var' v).toFinset :
            Multiset (RevClause V)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih' =>
          have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
          rw [h2, List.range_succ, List.range_succ, List.range_succ]
          simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, List.append_assoc]
          have heq1 : C ∪ (blockNeClause var (2 * n)).toFinset =
              insert (var 0, true) C ∪ (blockNeClause var' n).toFinset := by
            rw [(hblock_step n).1]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          have heq2 : C ∪ (blockNeClause var (2 * n + 1)).toFinset =
              insert (var 0, false) C ∪ (blockNeClause var' n).toFinset := by
            rw [(hblock_step n).2]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rw [ih', heq1, heq2]
          abel
      rw [pow_succ, mul_comm]
      exact hgen (2 ^ k)
    refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
    · rw [RevResDeriv.start_trans, RevResDeriv.start_trans]; rfl
    · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hf0, hf1, add_comm, hrange_split]
    · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
      · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
        · rw [RevResDeriv.width_le_iff]
          intro M hM D hD
          simp only [πA, RevResDeriv.single_configs, List.mem_cons, List.not_mem_nil,
            or_false] at hM
          rcases hM with rfl | rfl
          · simp only [Multiset.mem_singleton] at hD; subst hD; omega
          · rcases Multiset.mem_cons.mp hD with rfl | hD
            · have := hcard_ins true; omega
            · rcases Multiset.mem_cons.mp hD with rfl | hD
              · have := hcard_ins false; omega
              · simp at hD
        · refine RevResDeriv.width_addRight_le π0 _ _ (by have := hcard_ins true; omega) ?_
          intro D hD; simp only [Multiset.mem_singleton] at hD; subst hD
          have := hcard_ins false; omega
      · exact RevResDeriv.width_addRight_le π1 _ _ (by have := hcard_ins false; omega) hdst1_w
    · rw [RevResDeriv.length_trans, RevResDeriv.length_trans]
      have hlA : πA.configs.length = 2 := rfl
      have hlB : πB.configs.length = π0.configs.length := List.length_map _
      have hlC : πC.configs.length = π1.configs.length := List.length_map _
      have hpos0 : 1 ≤ π0.configs.length := List.length_pos_iff.mpr π0.nonempty
      have hpos1 : 1 ≤ π1.configs.length := List.length_pos_iff.mpr π1.nonempty
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    · intro M hM
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      rcases List.mem_append.mp hM with hAB | hC
      · rcases List.mem_append.mp hAB with hA | hB
        · simp only [πA, RevResDeriv.single_configs, List.mem_cons, List.not_mem_nil,
          or_false] at hA
          rcases hA with rfl | rfl <;> simp <;> omega
        · rcases List.mem_map.mp (List.mem_of_mem_tail hB) with ⟨M₀, hM₀, rfl⟩
          have := hc0 M₀ hM₀
          simp only [Multiset.card_add, Multiset.card_singleton]
          omega
      · rcases List.mem_map.mp (List.mem_of_mem_tail hC) with ⟨M₀, hM₀, rfl⟩
        have h1 := hc1 M₀ hM₀
        have h2 := hc0 π0.finish (List.getLast_mem π0.nonempty)
        rw [Multiset.card_add]
        omega

/-- **Lemma 10 (`lem:reversible-weakening`, reverse direction)**: reversible resolution over a
`k`-bit pointer block derives `{C}` with the same width and size bounds. -/
public theorem lemma_reversible_resolution {V : Type*} [DecidableEq V]
    {k : ℕ} (C : RevClause V) (var : Fin k → V)
    (hinj : Function.Injective var)
    (hdisj : ∀ t : Fin k, (var t, true) ∉ C ∧ (var t, false) ∉ C) :
    ∃ π : RevResDeriv V,
      π.start =
        ((List.range (2 ^ k)).map fun v => C ∪ (blockNeClause var v).toFinset :
          Multiset (RevClause V)) ∧
      π.finish = {C} ∧
      π.width ≤ C.card + k ∧
      π.configs.length ≤ 2 ^ k ∧
      (∀ M ∈ π.configs, M.card ≤ 2 ^ k) := by
  obtain ⟨π, hs, hf, hw, hl, hc⟩ := lemma_reversible_weakening C var hinj hdisj
  refine ⟨π.symm, (RevResDeriv.start_symm π).trans hf, (RevResDeriv.finish_symm π).trans hs,
    (RevResDeriv.width_symm π).le.trans hw, by simpa [RevResDeriv.symm_configs] using hl, ?_⟩
  intro M hM
  exact hc M (List.mem_reverse.mp hM)

end

end Papers.arxiv_2205_02168
