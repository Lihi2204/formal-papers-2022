/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.ComplexityDefs
public import CslibFrontier.Computability.Complexity.Classes.LogSpace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Maximal End-Component Union and `BoundWeaklySync ∈ P`

This module implements and verifies a polynomial-time algorithm computing the union `ℰ` of all
end-components of an input MDP (`MDPInstance.ecMask`), together with the resulting polynomial-time
membership proof `boundWeaklySync_mem_P : BoundWeaklySync ∈ P encMDP`.

`MDPInstance.ecMask` is reused by `ComplexityP.lean` (for `P`-completeness of `BoundWeaklySync`)
and by `ComplexityCoNP.lean` (for `coNP` membership of `BoundAlwaysSync` and `BoundStronglySync`).

## Main definitions

* `MDPInstance.ecMask`: bit-vector of length `I.n` whose `q`-th entry is `true` iff
  `q ∈ I.toMDP.endComponentUnion`.

## Main results

* `MDPInstance.ecMask_getD_iff`: `I.ecMask.getD q.1 false = true ↔ q ∈ I.toMDP.endComponentUnion`.
* `MDPInstance.computableInPolyTime_ecMask`: `MDPInstance.ecMask` is computable in polynomial time.
* `boundWeaklySync_mem_P`: `BoundWeaklySync ∈ P encMDP`.
-/

open Cslib.Complexity Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2204_12814

section PolyTimeMEC

/-- Flat `n × n` matrix indexing helper for
`(List.range n).flatMap fun u => (List.range n).map (f u)`. -/
private theorem getD_flatMap_range_map {n : ℕ} (f : ℕ → ℕ → Bool) {u v : ℕ}
    (hu : u < n) (hv : v < n) :
    ((List.range n).flatMap fun x => (List.range n).map (f x)).getD (u * n + v) false = f u v := by
  let rowFn (x : ℕ) : List Bool := (List.range n).map (f x)
  have hult : u < (List.range n).length := by simp [hu]
  have hsp : List.range n = (List.range n).take u ++ u :: (List.range n).drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u (List.range n)]
    rw [List.drop_eq_getElem_cons hult]; simp
  have htl : (((List.range n).take u).flatMap rowFn).length = u * n := by
    rw [List.length_flatMap]
    have hm : (((List.range n).take u).map fun x => (rowFn x).length) = List.replicate u n :=
      List.ext_getElem (by simp [hu.le]) fun _ _ _ => by simp [rowFn]
    rw [hm, List.sum_replicate, smul_eq_mul]
  change ((List.range n).flatMap rowFn).getD (u * n + v) false = f u v
  rw [hsp, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), htl, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [rowFn, hv])]
  simp [rowFn, hv]

private theorem length_flatMap_range_map (n : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range n).flatMap fun x => (List.range n).map (f x)).length = n * n := by
  simp [List.length_flatMap, List.map_const']

/-- Identity Boolean matrix of size `n × n`. -/
private def boolMatId (n : ℕ) : List Bool :=
  (List.range n).flatMap fun u => (List.range n).map fun v => decide (u = v)

/-- One step of reflexive-transitive closure `R ↦ R ∨ (R · A)` for `n × n` Boolean matrices. -/
private def boolMatReachStep (n : ℕ) (A R : List Bool) : List Bool :=
  (List.range n).flatMap fun u =>
    (List.range n).map fun v =>
      R.getD (u * n + v) false ||
        (List.range n).any fun w => R.getD (u * n + w) false && A.getD (w * n + v) false

/-- Reflexive-transitive closure `(I ∨ A)^n` of an `n × n` Boolean adjacency matrix. -/
private def boolMatReach (n : ℕ) (A : List Bool) : List Bool :=
  (boolMatReachStep n A)^[n] (boolMatId n)

private theorem length_boolMatReachStep_iterate (n : ℕ) (A : List Bool) (k : ℕ) :
    ((boolMatReachStep n A)^[k] (boolMatId n)).length = n * n := by
  cases k with
  | zero => exact length_flatMap_range_map n _
  | succ k => rw [Function.iterate_succ_apply']; exact length_flatMap_range_map n _

private theorem walkRel_iff_exists_seq {Q : Type*} {r : Q → Q → Prop} {k : ℕ} {u v : Q} :
    WalkRel r k u v ↔
      ∃ f : Fin (k + 1) → Q, f 0 = u ∧ f (Fin.last k) = v ∧
        ∀ j : Fin k, r (f j.castSucc) (f j.succ) := by
  constructor
  · induction k generalizing v with
    | zero =>
      intro h; rw [walkRel_zero] at h
      exact ⟨fun _ => u, rfl, h, fun j => j.elim0⟩
    | succ k ih =>
      intro h; rw [walkRel_succ] at h
      obtain ⟨w, hwalk, hwv⟩ := h
      obtain ⟨f, hf0, hfk, hstep⟩ := ih hwalk
      refine ⟨Fin.snoc f v, by simp [Fin.snoc, hf0], by simp, fun j => ?_⟩
      by_cases hj : j.1 < k
      · have h1 : j.castSucc = (⟨j.1, hj⟩ : Fin k).castSucc.castSucc := Fin.ext rfl
        have h2 : j.succ = (⟨j.1, hj⟩ : Fin k).succ.castSucc := Fin.ext rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep ⟨j.1, hj⟩
      · have hjeq : j.1 = k := by omega
        have h1 : j.castSucc = (Fin.last k).castSucc := Fin.ext hjeq
        have h2 : j.succ = Fin.last (k + 1) := Fin.ext (by simp [hjeq])
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last, hfk]
        exact hwv
  · rintro ⟨f, hf0, hfk, hstep⟩
    induction k generalizing v with
    | zero => rw [walkRel_zero]; exact hf0.symm.trans hfk
    | succ k ih =>
      rw [walkRel_succ]
      refine ⟨f (Fin.last k).castSucc, ?_, ?_⟩
      · exact ih (f := fun i => f i.castSucc) hf0 rfl fun j => hstep j.castSucc
      · rw [← hfk]
        exact hstep (Fin.last k)

/-- Shortest-walk pigeonhole on `Fin n`: any reflexive-transitive path has length `≤ n`. -/
private theorem reflTransGen_iff_exists_walk_le {n : ℕ} {r : Fin n → Fin n → Prop}
    {u v : Fin n} :
    Relation.ReflTransGen r u v ↔ ∃ k ≤ n, WalkRel r k u v := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_walkRel_iff_reflTransGen.mpr h
    clear h
    induction k using Nat.strong_induction_on generalizing u v with
    | _ k ih =>
      by_cases hkn : k ≤ n
      · exact ⟨k, hkn, hk⟩
      · obtain ⟨f, hf0, hfk, hstep⟩ := walkRel_iff_exists_seq.mp hk
        have hlt : Fintype.card (Fin n) < Fintype.card (Fin (k + 1)) := by
          simp only [Fintype.card_fin]; omega
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
        wlog hltij : i.1 < j.1 generalizing i j
        · exact this j i hij.symm hfeq.symm (by omega)
        let k' := i.1 + (k - j.1)
        have hk'lt : k' < k := by have := j.isLt; omega
        let g : Fin (k' + 1) → Fin n := fun t =>
          if h : t.1 ≤ i.1 then f ⟨t.1, by omega⟩ else f ⟨j.1 + (t.1 - i.1), by omega⟩
        have hw' : WalkRel r k' u v := by
          refine walkRel_iff_exists_seq.mpr ⟨g, ?_, ?_, ?_⟩
          · simp [g, hf0]
          · simp only [g, Fin.val_last]
            split_ifs with h
            · have h1 : (⟨k', by omega⟩ : Fin (k + 1)) = i := Fin.ext (by dsimp [k']; omega)
              have h2 : Fin.last k = j :=
                Fin.ext (by simp only [Fin.val_last]; dsimp [k'] at h; have := j.isLt; omega)
              rw [h1, hfeq, ← h2, hfk]
            · convert hfk using 2; ext; dsimp [k']; omega
          · intro t
            simp only [g, Fin.val_castSucc, Fin.val_succ]
            by_cases ht1 : t.1 + 1 ≤ i.1
            · have ht0 : t.1 ≤ i.1 := by omega
              simp only [ht0, ht1, ↓reduceDIte]
              exact hstep ⟨t.1, by omega⟩
            · by_cases ht0 : t.1 ≤ i.1
              · have hti : t.1 = i.1 := by omega
                simp only [ht0, ht1, ↓reduceDIte]
                have hleft : (⟨t.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext hti
                have hright : (⟨j.1 + (t.1 + 1 - i.1), by omega⟩ : Fin (k + 1)) =
                    (⟨j.1, by have := t.isLt; dsimp [k'] at this; omega⟩ : Fin k).succ :=
                  Fin.ext (by simp; omega)
                rw [hleft, hfeq, hright]
                exact hstep ⟨j.1, by have := t.isLt; dsimp [k'] at this; omega⟩
              · simp only [ht0, ht1, ↓reduceDIte]
                have hidx : j.1 + (t.1 - i.1) < k := by
                  have := t.isLt; dsimp [k'] at this; omega
                have hleft : (⟨j.1 + (t.1 - i.1), by omega⟩ : Fin (k + 1)) =
                    (⟨j.1 + (t.1 - i.1), hidx⟩ : Fin k).castSucc := Fin.ext rfl
                have hright : (⟨j.1 + (t.1 + 1 - i.1), by omega⟩ : Fin (k + 1)) =
                    (⟨j.1 + (t.1 - i.1), hidx⟩ : Fin k).succ := Fin.ext (by simp; omega)
                rw [hleft, hright]
                exact hstep ⟨j.1 + (t.1 - i.1), hidx⟩
        exact ih k' hk'lt hw'
  · rintro ⟨k, _, hk⟩
    exact exists_walkRel_iff_reflTransGen.mp ⟨k, hk⟩

private theorem boolMatReachStep_iterate_getD_iff (n : ℕ) (A : List Bool) (k : ℕ)
    (u v : Fin n) :
    ((boolMatReachStep n A)^[k] (boolMatId n)).getD (u.1 * n + v.1) false = true ↔
      ∃ l ≤ k, WalkRel (fun x y : Fin n => A.getD (x.1 * n + y.1) false = true) l u v := by
  induction k generalizing u v with
  | zero =>
    simp only [Function.iterate_zero, id_eq, boolMatId, getD_flatMap_range_map _ u.isLt v.isLt,
      decide_eq_true_eq, Nat.le_zero, exists_eq_left, walkRel_zero, Fin.ext_iff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', boolMatReachStep, getD_flatMap_range_map _ u.isLt v.isLt]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (h | ⟨w, hw, h1, h2⟩)
      · obtain ⟨l, hl, hwalk⟩ := (ih u v).mp h
        exact ⟨l, by omega, hwalk⟩
      · obtain ⟨l, hl, hwalk⟩ := (ih u ⟨w, hw⟩).mp h1
        exact ⟨l + 1, by omega, by rw [walkRel_succ]; exact ⟨⟨w, hw⟩, hwalk, h2⟩⟩
    · rintro ⟨l, hl, hwalk⟩
      cases l with
      | zero =>
        rw [walkRel_zero] at hwalk; subst hwalk
        exact Or.inl ((ih u u).mpr ⟨0, Nat.zero_le _, by rw [walkRel_zero]⟩)
      | succ l' =>
        rw [walkRel_succ] at hwalk
        obtain ⟨w, hwalk', hstep⟩ := hwalk
        exact Or.inr ⟨w.1, w.isLt, (ih u w).mpr ⟨l', by omega, hwalk'⟩, hstep⟩

/-- Exact reachability characterization of `boolMatReach`. -/
private theorem boolMatReach_getD_iff (n : ℕ) (A : List Bool) (u v : Fin n) :
    (boolMatReach n A).getD (u.1 * n + v.1) false = true ↔
      Relation.ReflTransGen (fun x y : Fin n => A.getD (x.1 * n + y.1) false = true) u v := by
  rw [boolMatReach, boolMatReachStep_iterate_getD_iff, reflTransGen_iff_exists_walk_le]

@[fun_prop]
private theorem computableInPolyTime_boolMatId :
    ComputableInPolyTime boolMatId encUnary encBits := by
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

@[fun_prop]
private theorem computableInPolyTime_boolMatReachStep :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => boolMatReachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

@[fun_prop]
private theorem computableInPolyTime_boolMatReach :
    ComputableInPolyTime (fun p : ℕ × List Bool => boolMatReach p.1 p.2)
      (encPair encUnary encBits) encBits := by
  refine ComputableInPolyTime.iterateWith (encPar := encPair encUnary encBits)
    (par := id) (count := Prod.fst) (init := fun p => boolMatId p.1)
    (step := fun p R => boolMatReachStep p.1 p.2 R)
    .id' (ComputableInPolyTime.fst encUnary encBits)
    (computableInPolyTime_boolMatId.comp (ComputableInPolyTime.fst encUnary encBits))
    computableInPolyTime_boolMatReachStep
    (bound := fun p => p.1 * p.1) ?_ ?_
  · refine PolyBounded.of_forall_le 1 2 fun p => ?_
    have h1 : p.1 ≤ (encPair encUnary encBits p).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    have h2 : p.1 * p.1 ≤ ((encPair encUnary encBits p).length + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simpa using h2
  · intro p i _
    simp only [encBits_apply, id_eq, length_boolMatReachStep_iterate, le_rfl]

@[fun_prop]
private theorem computableInPolyTime_boolMatReach' {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {A : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encBits) :
    ComputableInPolyTime (fun x => boolMatReach (n x) (A x)) enc encBits :=
  computableInPolyTime_boolMatReach.comp (hn.prod hA)

/-- Whether `(q, a, q')` has a positive transition bit in `I.transWord`. -/
private def hasTransBit (I : MDPInstance) (q a q' : ℕ) : Bool :=
  (List.range I.bitWidth).any fun k =>
    I.transWord.getD (((q * I.m + a) * I.n + q') * I.bitWidth + k) false

private theorem hasTransBit_iff (I : MDPInstance) (q : Fin I.n) (a : Fin I.m) (q' : Fin I.n) :
    hasTransBit I q.1 a.1 q'.1 = true ↔ q' ∈ (I.toMDP.delta q a).support := by
  rw [I.mem_delta_support_iff, hasTransBit, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbit⟩
    refine ⟨⟨k, List.mem_range.mp hk⟩, ?_⟩
    rwa [I.getD_transWord q a q' ⟨k, List.mem_range.mp hk⟩] at hbit
  · rintro ⟨k, hk⟩
    refine ⟨k.1, List.mem_range.mpr k.isLt, ?_⟩
    rwa [I.getD_transWord q a q' k]

@[fun_prop]
private theorem computableInPolyTime_hasTransBit' {α : Type} {enc : α ↪ List Bool}
    {I : α → MDPInstance} {q a q' : α → ℕ}
    (hI : ComputableInPolyTime I enc encMDP) (hq : ComputableInPolyTime q enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hq' : ComputableInPolyTime q' enc encUnary) :
    ComputableInPolyTime (fun x => hasTransBit (I x) (q x) (a x) (q' x)) enc encBool := by
  unfold hasTransBit
  fun_prop

/-- Whether action `a` at state `q` stays inside the equivalence class `{q' | R(q, q')}`. -/
private def goodAct (I : MDPInstance) (R : List Bool) (q a : ℕ) : Bool :=
  (List.range I.n).all fun q' => !(hasTransBit I q a q') || R.getD (q * I.n + q') false

private theorem goodAct_iff (I : MDPInstance) (R : List Bool) (q : Fin I.n) (a : Fin I.m) :
    goodAct I R q.1 a.1 = true ↔
      ∀ q' : Fin I.n, q' ∈ (I.toMDP.delta q a).support →
        R.getD (q.1 * I.n + q'.1) false = true := by
  simp only [goodAct, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h q' hq'
    rcases h q'.1 q'.isLt with hno | hyes
    · exact absurd ((hasTransBit_iff I q a q').mpr hq') (by simp [hno])
    · exact hyes
  · intro h q' hq'
    by_cases ht : hasTransBit I q.1 a.1 q' = true
    · exact Or.inr (h ⟨q', hq'⟩ ((hasTransBit_iff I q a ⟨q', hq'⟩).mp ht))
    · exact Or.inl (Bool.eq_false_iff.mpr ht)

@[fun_prop]
private theorem computableInPolyTime_goodAct' {α : Type} {enc : α ↪ List Bool}
    {I : α → MDPInstance} {R : α → List Bool} {q a : α → ℕ}
    (hI : ComputableInPolyTime I enc encMDP) (hR : ComputableInPolyTime R enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => goodAct (I x) (R x) (q x) (a x)) enc encBool := by
  unfold goodAct
  fun_prop

/-- Adjacency matrix of edges generated by `goodAct I R` actions. -/
private def stepEdgeMat (I : MDPInstance) (R : List Bool) : List Bool :=
  (List.range I.n).flatMap fun u =>
    (List.range I.n).map fun v =>
      (List.range I.m).any fun a => goodAct I R u a && hasTransBit I u a v

/-- One equivalence-relation refinement step: restrict `R` to pairs mutually reachable via
`stepEdgeMat I R`. -/
private def ecRefineStep (I : MDPInstance) (R : List Bool) : List Bool :=
  let reach := boolMatReach I.n (stepEdgeMat I R)
  (List.range I.n).flatMap fun u =>
    (List.range I.n).map fun v =>
      R.getD (u * I.n + v) false && reach.getD (u * I.n + v) false && reach.getD (v * I.n + u) false

/-- Fixed-point relation matrix after `I.n * I.n` refinement iterations. -/
private def ecRel (I : MDPInstance) : List Bool :=
  (ecRefineStep I)^[I.n * I.n] (List.replicate (I.n * I.n) true)

/-- Polynomial-time computable bit-vector of length `I.n` deciding membership in the maximal
end-component union `I.toMDP.endComponentUnion` (`ℰ`). -/
def MDPInstance.ecMask (I : MDPInstance) : List Bool :=
  let R := ecRel I
  (List.range I.n).map fun q => (List.range I.m).any fun a => goodAct I R q a

/-- `I.ecMask` has length `I.n`. -/
@[simp] theorem MDPInstance.length_ecMask (I : MDPInstance) : I.ecMask.length = I.n := by
  simp [MDPInstance.ecMask]

private theorem ecRefineStep_getD_iff (I : MDPInstance) (R : List Bool) (u v : Fin I.n) :
    (ecRefineStep I R).getD (u.1 * I.n + v.1) false = true ↔
      R.getD (u.1 * I.n + v.1) false = true ∧
      Relation.ReflTransGen
        (fun x y : Fin I.n =>
          ∃ a : Fin I.m, goodAct I R x.1 a.1 = true ∧ y ∈ (I.toMDP.delta x a).support) u v ∧
      Relation.ReflTransGen
        (fun x y : Fin I.n =>
          ∃ a : Fin I.m, goodAct I R x.1 a.1 = true ∧ y ∈ (I.toMDP.delta x a).support) v u := by
  have hedge : ∀ x y : Fin I.n,
      (stepEdgeMat I R).getD (x.1 * I.n + y.1) false = true ↔
        ∃ a : Fin I.m, goodAct I R x.1 a.1 = true ∧ y ∈ (I.toMDP.delta x a).support := by
    intro x y
    rw [stepEdgeMat, getD_flatMap_range_map _ x.isLt y.isLt]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨a, ha, hga, ht⟩
      exact ⟨⟨a, ha⟩, hga, (hasTransBit_iff I x ⟨a, ha⟩ y).mp ht⟩
    · rintro ⟨a, hga, ht⟩
      exact ⟨a.1, a.isLt, hga, (hasTransBit_iff I x a y).mpr ht⟩
  have hrt : ∀ x y : Fin I.n,
      (boolMatReach I.n (stepEdgeMat I R)).getD (x.1 * I.n + y.1) false = true ↔
        Relation.ReflTransGen
          (fun p q : Fin I.n =>
            ∃ a : Fin I.m, goodAct I R p.1 a.1 = true ∧ q ∈ (I.toMDP.delta p a).support) x y := by
    intro x y
    rw [boolMatReach_getD_iff]
    exact ⟨Relation.ReflTransGen.mono (fun p q h => (hedge p q).mp h) x y,
      Relation.ReflTransGen.mono (fun p q h => (hedge p q).mpr h) x y⟩
  simp only [ecRefineStep, getD_flatMap_range_map _ u.isLt v.isLt, Bool.and_eq_true, hrt, and_assoc]

/-- Each refinement iterate defines an equivalence relation on `Fin I.n`. -/
private theorem ecRefineStep_iterate_equiv (I : MDPInstance) (k : ℕ) :
    let Rel (u v : Fin I.n) : Prop :=
      ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)).getD (u.1 * I.n + v.1) false = true
    (∀ u, Rel u u) ∧ (∀ u v, Rel u v → Rel v u) ∧ (∀ u v w, Rel u v → Rel v w → Rel u w) := by
  induction k with
  | zero =>
    have htrue : ∀ u v : Fin I.n,
        (List.replicate (I.n * I.n) true).getD (u.1 * I.n + v.1) false = true := fun u v => by
      have hlt : u.1 * I.n + v.1 < I.n * I.n := by
        have hu : u.1 + 1 ≤ I.n := u.isLt
        have hm : (u.1 + 1) * I.n ≤ I.n * I.n := Nat.mul_le_mul_right _ hu
        have hv := v.isLt; nlinarith
      simp [List.getD_eq_getElem?_getD, hlt]
    exact ⟨fun u => htrue u u, fun u v _ => htrue v u, fun u _ w _ _ => htrue u w⟩
  | succ k ih =>
    obtain ⟨hrefl, hsymm, htrans⟩ := ih
    dsimp only
    simp only [Function.iterate_succ_apply', ecRefineStep_getD_iff]
    refine ⟨fun u => ⟨hrefl u, .refl, .refl⟩,
      fun u v ⟨h1, h2, h3⟩ => ⟨hsymm u v h1, h3, h2⟩,
      fun u v w ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ => ⟨htrans u v w h1 h4, h2.trans h5, h6.trans h3⟩⟩

/-- Refinement is antitone on `Fin I.n × Fin I.n`. -/
private theorem ecRefineStep_anti (I : MDPInstance) (R : List Bool) (u v : Fin I.n) :
    (ecRefineStep I R).getD (u.1 * I.n + v.1) false = true →
      R.getD (u.1 * I.n + v.1) false = true :=
  fun h => ((ecRefineStep_getD_iff I R u v).mp h).1

/-- Refinement depends only on the `Fin I.n × Fin I.n` relation induced by `R`. -/
private theorem ecRefineStep_congr (I : MDPInstance) {R₁ R₂ : List Bool}
    (h : ∀ u v : Fin I.n,
      R₁.getD (u.1 * I.n + v.1) false = true ↔ R₂.getD (u.1 * I.n + v.1) false = true)
    (u v : Fin I.n) :
    (ecRefineStep I R₁).getD (u.1 * I.n + v.1) false = true ↔
      (ecRefineStep I R₂).getD (u.1 * I.n + v.1) false = true := by
  have hg : ∀ (x : Fin I.n) (a : Fin I.m),
      goodAct I R₁ x.1 a.1 = true ↔ goodAct I R₂ x.1 a.1 = true := fun x a => by
    simp only [goodAct_iff, h]
  simp only [ecRefineStep_getD_iff, h, hg]

/-- `ecRel I` is a fixed point of `ecRefineStep I` on `Fin I.n × Fin I.n`. -/
private theorem ecRel_fixed (I : MDPInstance) (u v : Fin I.n) :
    (ecRefineStep I (ecRel I)).getD (u.1 * I.n + v.1) false = true ↔
      (ecRel I).getD (u.1 * I.n + v.1) false = true := by
  let S (k : ℕ) : Finset (Fin I.n × Fin I.n) :=
    Finset.univ.filter fun p =>
      ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)).getD (p.1.1 * I.n + p.2.1) false =
        true
  have hS_iff : ∀ k (x y : Fin I.n), (x, y) ∈ S k ↔
      ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)).getD (x.1 * I.n + y.1) false =
        true := fun k x y => by simp [S]
  have hsub : ∀ k, S (k + 1) ⊆ S k := fun k p hp => by
    rw [hS_iff] at hp ⊢
    rw [Function.iterate_succ_apply'] at hp
    exact ecRefineStep_anti I _ p.1 p.2 hp
  have hfix_prop : ∀ k, S (k + 1) = S k → ∀ m, S (k + m) = S k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hkm : ∀ x y : Fin I.n,
          ((ecRefineStep I)^[k + m] (List.replicate (I.n * I.n) true)).getD
            (x.1 * I.n + y.1) false = true ↔
          ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)).getD
            (x.1 * I.n + y.1) false = true := fun x y => by
        rw [← hS_iff, ← hS_iff, ih]
      have hk1 : ∀ x y : Fin I.n,
          (ecRefineStep I ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true))).getD
            (x.1 * I.n + y.1) false = true ↔
          ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)).getD
            (x.1 * I.n + y.1) false = true := fun x y => by
        rw [← Function.iterate_succ_apply' (ecRefineStep I), ← hS_iff, ← hS_iff, hk]
      ext ⟨x, y⟩
      rw [hS_iff, hS_iff, Nat.add_succ, Function.iterate_succ_apply']
      exact (ecRefineStep_congr I hkm x y).trans (hk1 x y)
  have hex : ∃ k ≤ I.n * I.n, S (k + 1) = S k := by
    by_contra hall
    push Not at hall
    have hdrop : ∀ k ≤ I.n * I.n + 1, (S k).card + k ≤ I.n * I.n := by
      intro k hk
      induction k with
      | zero =>
        calc (S 0).card + 0 = (S 0).card := Nat.add_zero _
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = I.n * I.n := by simp [Fintype.card_prod]
      | succ k ih =>
        have hss : S (k + 1) ⊂ S k :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, hall k (by omega)⟩
        have hlt : (S (k + 1)).card < (S k).card := Finset.card_lt_card hss
        have := ih (by omega); omega
    have := hdrop (I.n * I.n + 1) le_rfl
    omega
  obtain ⟨k, hk, hSk⟩ := hex
  have h1 := hfix_prop k hSk (I.n * I.n - k)
  have h2 := hfix_prop k hSk (I.n * I.n - k + 1)
  rw [Nat.add_sub_of_le hk] at h1
  rw [show k + (I.n * I.n - k + 1) = I.n * I.n + 1 by omega] at h2
  have heq : S (I.n * I.n + 1) = S (I.n * I.n) := h2.trans h1.symm
  have hmem : (u, v) ∈ S (I.n * I.n + 1) ↔ (u, v) ∈ S (I.n * I.n) := by rw [heq]
  rw [hS_iff, hS_iff, Function.iterate_succ_apply'] at hmem
  exact hmem

/-- **Exact correctness of `MDPInstance.ecMask`**: bit `q` is `true` iff `q ∈ ℰ`. -/
theorem MDPInstance.ecMask_getD_iff (I : MDPInstance) (q : Fin I.n) :
    I.ecMask.getD q.1 false = true ↔ q ∈ I.toMDP.endComponentUnion := by
  have hget : I.ecMask.getD q.1 false =
      (List.range I.m).any fun a => goodAct I (ecRel I) q.1 a := by
    simp [MDPInstance.ecMask, List.getD_eq_getElem?_getD, q.isLt]
  rw [hget, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hga⟩
    have ha' : a < I.m := List.mem_range.mp ha
    obtain ⟨hrefl, hsymm, htrans⟩ := ecRefineStep_iterate_equiv I (I.n * I.n)
    let C : Set (Fin I.n) := {u | (ecRel I).getD (q.1 * I.n + u.1) false = true}
    have hqC : q ∈ C := hrefl q
    have hstay_of_good : ∀ u ∈ C, ∀ act : Fin I.m, goodAct I (ecRel I) u.1 act.1 = true →
        act ∈ I.toMDP.stayActions C u := by
      intro u huC act hact
      rw [I.toMDP.mem_stayActions_iff]
      intro v hv
      exact htrans q u v huC ((goodAct_iff I (ecRel I) u act).mp hact v hv)
    have hclosed : I.toMDP.IsClosed C := by
      rw [I.toMDP.isClosed_iff]
      intro u huC
      by_cases huq : u = q
      · subst huq; exact ⟨⟨a, ha'⟩, hstay_of_good u hqC ⟨a, ha'⟩ hga⟩
      · have hfix := (ecRel_fixed I q u).mpr huC
        have hreach : Relation.ReflTransGen
            (fun x y : Fin I.n =>
              ∃ act : Fin I.m, goodAct I (ecRel I) x.1 act.1 = true ∧
                y ∈ (I.toMDP.delta x act).support) u q :=
          ((ecRefineStep_getD_iff I (ecRel I) q u).mp hfix).2.2
        cases hreach using Relation.ReflTransGen.head_induction_on with
        | refl => exact absurd rfl huq
        | @head _ _ hstep _ =>
          obtain ⟨act, hact, _⟩ := hstep
          exact ⟨act, hstay_of_good u huC act hact⟩
    have hconn : ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen (I.toMDP.ecEdge C) u v := by
      intro u huC v hvC
      have huv : (ecRel I).getD (u.1 * I.n + v.1) false = true :=
        htrans u q v (hsymm q u huC) hvC
      have hreach := ((ecRefineStep_getD_iff I (ecRel I) u v).mp ((ecRel_fixed I u v).mpr huv)).2.1
      have hlift : ∀ x y : Fin I.n, x ∈ C →
          Relation.ReflTransGen
            (fun p r : Fin I.n =>
              ∃ act : Fin I.m, goodAct I (ecRel I) p.1 act.1 = true ∧
                r ∈ (I.toMDP.delta p act).support) x y →
          Relation.ReflTransGen (I.toMDP.ecEdge C) x y := by
        intro x y hxC hxy
        induction hxy with
        | refl => exact .refl
        | @tail w z hxw hwz ih =>
          have hwC : w ∈ C := by
            clear ih hwz
            induction hxw with
            | refl => exact hxC
            | tail _ hst ih' =>
              obtain ⟨act, hact, hmem⟩ := hst
              exact (I.toMDP.mem_stayActions_iff.mp (hstay_of_good _ ih' act hact)) hmem
          obtain ⟨act, hact, hz⟩ := hwz
          have hst := hstay_of_good w hwC act hact
          have hzC : z ∈ C := (I.toMDP.mem_stayActions_iff.mp hst) hz
          exact .tail ih ((I.toMDP.ecEdge_iff).mpr ⟨hwC, hzC, act, hst, hz⟩)
      exact hlift u v huC hreach
    exact (I.toMDP.mem_endComponentUnion_iff).mpr
      ⟨C, (I.toMDP.isEndComponent_iff).mpr ⟨⟨q, hqC⟩, hclosed, hconn⟩, hqC⟩
  · intro hqE
    obtain ⟨C, hEC, hqC⟩ := (I.toMDP.mem_endComponentUnion_iff).mp hqE
    obtain ⟨_, hclosed, hconn⟩ := (I.toMDP.isEndComponent_iff).mp hEC
    have hinv : ∀ k, ∀ u ∈ C, ∀ v ∈ C,
        ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)).getD (u.1 * I.n + v.1) false =
          true := by
      intro k
      induction k with
      | zero =>
        intro u _ v _
        have hlt : u.1 * I.n + v.1 < I.n * I.n := by
          have hu : u.1 + 1 ≤ I.n := u.isLt
          have hm : (u.1 + 1) * I.n ≤ I.n * I.n := Nat.mul_le_mul_right _ hu
          have hv := v.isLt; nlinarith
        simp [List.getD_eq_getElem?_getD, hlt]
      | succ k ih =>
        intro u huC v hvC
        rw [Function.iterate_succ_apply', ecRefineStep_getD_iff]
        have hsub : ∀ x y : Fin I.n, I.toMDP.ecEdge C x y →
            ∃ act : Fin I.m,
              goodAct I ((ecRefineStep I)^[k] (List.replicate (I.n * I.n) true)) x.1 act.1 = true ∧
              y ∈ (I.toMDP.delta x act).support := by
          intro x y hxy
          obtain ⟨hxC, _, act, hst, hy⟩ := (I.toMDP.ecEdge_iff).mp hxy
          refine ⟨act, (goodAct_iff I _ x act).mpr fun z hz => ?_, hy⟩
          exact ih x hxC z ((I.toMDP.mem_stayActions_iff.mp hst) hz)
        exact ⟨ih u huC v hvC,
          Relation.ReflTransGen.mono hsub u v (hconn u huC v hvC),
          Relation.ReflTransGen.mono hsub v u (hconn v hvC u huC)⟩
    obtain ⟨act, hst⟩ := (I.toMDP.isClosed_iff.mp hclosed) q hqC
    refine ⟨act.1, List.mem_range.mpr act.isLt, (goodAct_iff I (ecRel I) q act).mpr fun z hz => ?_⟩
    exact hinv (I.n * I.n) q hqC z ((I.toMDP.mem_stayActions_iff.mp hst) hz)

@[fun_prop]
private theorem computableInPolyTime_stepEdgeMat :
    ComputableInPolyTime (fun p : MDPInstance × List Bool => stepEdgeMat p.1 p.2)
      (encPair encMDP encBits) encBits := by
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

@[fun_prop]
private theorem computableInPolyTime_ecRefineStep :
    ComputableInPolyTime (fun p : MDPInstance × List Bool => ecRefineStep p.1 p.2)
      (encPair encMDP encBits) encBits := by
  have h1 : ComputableInPolyTime
      (fun p : MDPInstance × List Bool => (p, boolMatReach p.1.n (stepEdgeMat p.1 p.2)))
      (encPair encMDP encBits) (encPair (encPair encMDP encBits) encBits) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (MDPInstance × List Bool) × List Bool =>
        (List.range q.1.1.n).flatMap fun u => (List.range q.1.1.n).map fun v =>
          q.1.2.getD (u * q.1.1.n + v) false && q.2.getD (u * q.1.1.n + v) false &&
            q.2.getD (v * q.1.1.n + u) false)
      (encPair (encPair encMDP encBits) encBits) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
      (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))
  exact h2.comp h1

@[fun_prop]
private theorem computableInPolyTime_ecRel :
    ComputableInPolyTime ecRel encMDP encBits := by
  refine ComputableInPolyTime.iterateWith (encPar := encMDP)
    (par := id) (count := fun I : MDPInstance => I.n * I.n)
    (init := fun I : MDPInstance => List.replicate (I.n * I.n) true)
    (step := ecRefineStep)
    .id' (by fun_prop) (by fun_prop) computableInPolyTime_ecRefineStep
    (bound := fun I => I.n * I.n) ?_ ?_
  · refine PolyBounded.of_forall_le 1 2 fun I => ?_
    have hlen := I.length_encode
    have h1 : I.n ≤ (encMDP I).length := by simp only [encMDP_apply]; omega
    have h2 : I.n * I.n ≤ ((encMDP I).length + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simpa using h2
  · intro I i _
    simp only [encBits_apply, id_eq]
    cases i with
    | zero => simp
    | succ i => rw [Function.iterate_succ_apply']; exact (length_flatMap_range_map I.n _).le

/-- `MDPInstance.ecMask` is computable in polynomial time. -/
@[fun_prop]
theorem MDPInstance.computableInPolyTime_ecMask :
    ComputableInPolyTime MDPInstance.ecMask encMDP encBits := by
  have h1 : ComputableInPolyTime (fun I : MDPInstance => (I, ecRel I)) encMDP
      (encPair encMDP encBits) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : MDPInstance × List Bool =>
        (List.range p.1.n).map fun q => (List.range p.1.m).any fun a => goodAct p.1 p.2 q a)
      (encPair encMDP encBits) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)
  exact h2.comp h1

/-- Uniform transition adjacency matrix of `I`. -/
private def uniformAdjMat (I : MDPInstance) : List Bool :=
  (List.range I.n).flatMap fun u =>
    (List.range I.n).map fun v =>
      (List.range I.m).any fun a => hasTransBit I u a v

@[fun_prop]
private theorem computableInPolyTime_uniformAdjMat :
    ComputableInPolyTime uniformAdjMat encMDP encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop)
    (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop))

/-- Polynomial-time decider for `BoundWeaklySync`. -/
private def boundWeaklyDecider (I : MDPInstance) : Bool :=
  let reach := boolMatReach I.n (uniformAdjMat I)
  let ec := I.ecMask
  (List.range I.n).any fun q₀ =>
    ((List.range I.bitWidth).any fun k => I.initWord.getD (q₀ * I.bitWidth + k) false) &&
    (List.range I.n).any fun q =>
      ec.getD q false && I.targetWord.getD q false && reach.getD (q₀ * I.n + q) false

private theorem boundWeaklyDecider_eq_true_iff (I : MDPInstance) :
    boundWeaklyDecider I = true ↔ I ∈ BoundWeaklySync := by
  have hadj : ∀ u v : Fin I.n,
      (uniformAdjMat I).getD (u.1 * I.n + v.1) false = true ↔ I.toMDP.uniformEdge u v := by
    intro u v
    rw [uniformAdjMat, getD_flatMap_range_map _ u.isLt v.isLt, List.any_eq_true,
      I.toMDP.uniformEdge_iff]
    constructor
    · rintro ⟨a, ha, ht⟩
      exact ⟨⟨a, List.mem_range.mp ha⟩, (hasTransBit_iff I u ⟨a, List.mem_range.mp ha⟩ v).mp ht⟩
    · rintro ⟨a, ht⟩
      exact ⟨a.1, List.mem_range.mpr a.isLt, (hasTransBit_iff I u a v).mpr ht⟩
  have hreach : ∀ u v : Fin I.n,
      (boolMatReach I.n (uniformAdjMat I)).getD (u.1 * I.n + v.1) false = true ↔
        Relation.ReflTransGen I.toMDP.uniformEdge u v := fun u v => by
    rw [boolMatReach_getD_iff]
    exact ⟨Relation.ReflTransGen.mono (fun x y h => (hadj x y).mp h) u v,
      Relation.ReflTransGen.mono (fun x y h => (hadj x y).mpr h) u v⟩
  have hinit : ∀ q₀ : Fin I.n,
      (∃ k < I.bitWidth, I.initWord.getD (q₀.1 * I.bitWidth + k) false = true) ↔
        q₀ ∈ I.initDist.support := fun q₀ => by
    rw [I.mem_initDist_support_iff]
    constructor
    · rintro ⟨k, hk, hbit⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rwa [I.getD_initWord q₀ ⟨k, hk⟩] at hbit
    · rintro ⟨k, hk⟩
      refine ⟨k.1, k.isLt, ?_⟩
      rwa [I.getD_initWord q₀ k]
  rw [mem_boundWeaklySync_iff]
  simp only [boundWeaklyDecider, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨q₀, hq₀lt, hi, q, hqlt, ⟨hec, htgt⟩, hr⟩
    refine ⟨⟨q₀, hq₀lt⟩, (hinit ⟨q₀, hq₀lt⟩).mp hi, ⟨q, hqlt⟩,
      ⟨(I.ecMask_getD_iff ⟨q, hqlt⟩).mp hec, ?_⟩, (hreach ⟨q₀, hq₀lt⟩ ⟨q, hqlt⟩).mp hr⟩
    rw [I.mem_targetSet_iff, ← I.getD_targetWord ⟨q, hqlt⟩]; exact htgt
  · rintro ⟨q₀, hq₀, q, ⟨hqE, hqT⟩, hr⟩
    refine ⟨q₀.1, q₀.isLt, (hinit q₀).mpr hq₀, q.1, q.isLt,
      ⟨(I.ecMask_getD_iff q).mpr hqE, ?_⟩, (hreach q₀ q).mpr hr⟩
    rw [I.getD_targetWord q]; exact (I.mem_targetSet_iff q).mp hqT

/-- `BoundWeaklySync` is decidable in polynomial time (`BoundWeaklySync ∈ P encMDP`). -/
theorem boundWeaklySync_mem_P : BoundWeaklySync ∈ P encMDP := by
  refine ⟨boundWeaklyDecider, ?_, fun I => (boundWeaklyDecider_eq_true_iff I).symm⟩
  have h1 : ComputableInPolyTime
      (fun I : MDPInstance => (I, boolMatReach I.n (uniformAdjMat I), I.ecMask)) encMDP
      (encPair encMDP (encPair encBits encBits)) := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : MDPInstance × List Bool × List Bool =>
        (List.range p.1.n).any fun q₀ =>
          ((List.range p.1.bitWidth).any fun k =>
            p.1.initWord.getD (q₀ * p.1.bitWidth + k) false) &&
          (List.range p.1.n).any fun q =>
            p.2.2.getD q false && p.1.targetWord.getD q false &&
              p.2.1.getD (q₀ * p.1.n + q) false)
      (encPair encMDP (encPair encBits encBits)) encBool := by fun_prop
  exact h2.comp h1

end PolyTimeMEC

end Papers.arxiv_2204_12814
