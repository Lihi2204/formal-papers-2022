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
public import Papers.arxiv_2205_02168.RevResPrune
public import Papers.arxiv_2205_02168.RevResSimulations
public import Papers.arxiv_2205_02168.RevResToGrid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Layer-by-Layer Reversible Resolution Simulation of `SoPL_L` / `EoPL_L` (Section 6.3)

This module defines the layer multisets `gridLayerI` associated to a pointer-level
`SoPL_L`/`EoPL_L` formulation `F` of `S(φ)` and establishes the three modular reversible
resolution transitions needed for the `SoPL_L → RevRes` and `EoPL_L → RevResT` simulation
(`main.tex:1558-1641`):
- `gridLayerI_base_last`: derives the last-row layer `gridLayerI F lastL` from weakenings of `φ`.
- `gridLayerI_claim_step` (Claim, `main.tex:1579-1636`): transitions from row `i` to row `i - 1`
  using `dtPruneBind_comm`, consuming proper-sink weakenings and emitting proper-source clauses
  (which are weakenings of `φ` when `isEoPL = true`).
- `gridLayerI_row0`: derives `∅` from row `0` plus inactive-root weakenings.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

private theorem multiset_map_finset_sum {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem multiset_filter_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem mem_finset_sum_multiset {α ι : Type*} {s : Finset ι} {f : ι → Multiset α} {a : α} :
    a ∈ ∑ i ∈ s, f i ↔ ∃ i ∈ s, a ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Multiset.mem_add, ih]
    simp [Finset.mem_insert]

private theorem multiset_finset_sum_bind {α β ι : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → Multiset β) :
    (∑ i ∈ s, f i).bind g = ∑ i ∈ s, (f i).bind g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Grid assignment induced by a pointer-level `SoPL_L`/`EoPL_L` formulation `F` at input `x`. -/
@[expose] public def gridPtrEval {V : Type*} {φ : CNF V} {hunsat : ¬ φ.Satisfiable}
    {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (x : V → Bool) : GridVar L → Bool
  | (false, v, t) => encodeOpt L (ptrBits L) ((F.succ v).eval x) t
  | (true, v, t) => encodeOpt L (ptrBits L) ((F.pred v).eval x) t

public theorem gridSucc_gridPtrEval {V : Type*} {φ : CNF V} {hunsat : ¬ φ.Satisfiable}
    {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (x : V → Bool) (v : Fin L × Fin L) :
    gridSucc (gridPtrEval F x) v = (F.succ v).eval x :=
  decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _

public theorem gridPred_gridPtrEval {V : Type*} {φ : CNF V} {hunsat : ¬ φ.Satisfiable}
    {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (x : V → Bool) (v : Fin L × Fin L) :
    gridPred (gridPtrEval F x) v = (F.pred v).eval x :=
  decodeOpt_encodeOpt (lt_two_pow_ptrBits L) _

/-- Pruned clause multiset encoding an active verified edge `(i, j) → (i + 1, k)` under `F`. -/
@[expose] public def gridLayerEdgePairs {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (i : Fin L) (hi : i.val + 1 < L) (j k : Fin L) : Multiset (RevClause V) :=
  (((dtPrunePairs ∅ (F.succ (i, j))).filter fun p => p.2 = some k).bind fun p =>
    (dtPrunePairs p.1 (F.pred (⟨i.val + 1, hi⟩, k))).filter fun q => q.2 = some j).map Prod.fst

/-- Layer multiset `I_i` encoding "every node on row `i` is inactive" (`main.tex:1573-1577`). -/
@[expose] public def gridLayerI {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (i : Fin L) : Multiset (RevClause V) :=
  if hi : i.val + 1 < L then
    ∑ j : Fin L, ∑ k : Fin L, gridLayerEdgePairs F i hi j k
  else
    ∑ j : Fin L, ((dtPrunePairs ∅ (F.succ (i, j))).filter fun p => p.2.isSome).map Prod.fst

/-- Weakening a clause `D` that witnesses a `SoPL_L`/`EoPL_L` solution at `u` by `F.sol u` yields
non-tautological weakenings of clauses of `φ`. -/
public theorem gridLayerI_sol_weak {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (D : RevClause V) (u : Fin L × Fin L) (hDnt : D.IsNonTaut)
    (hsol : ∀ x : V → Bool, evalRevClause x D = false →
      (if isEoPL then eoplRel (gridPtrEval F x) u else soplRel (gridPtrEval F x) u))
    {E : RevClause V} (hE : E ∈ (dtPrunePairs D (F.sol u)).map Prod.fst) :
    E.IsNonTaut ∧ ∃ c ∈ φ, c.toFinset ⊆ E := by
  rcases Multiset.mem_map.mp hE with ⟨⟨E', idx⟩, hmem, rfl⟩
  have hEnt : E'.IsNonTaut := dtPrunePairs_isNonTaut hDnt (F.sol u) hmem
  refine ⟨hEnt, φ.get idx, List.get_mem φ idx, ?_⟩
  refine subset_of_nonTaut_imp_false hEnt fun x hEf => ?_
  have hDf : evalRevClause x D = false := by
    by_contra hne; simp only [Bool.not_eq_false] at hne
    rcases (evalRevClause_eq_true_iff x D).mp hne with ⟨l, hl, hxl⟩
    have hsub := dtPrunePairs_subset D (F.sol u) hmem
    have := (evalRevClause_eq_true_iff x E').mpr ⟨l, hsub hl, hxl⟩
    rw [this] at hEf; exact Bool.false_ne_true hEf.symm
  have hev : (F.sol u).eval x = idx := dtPrunePairs_eval_eq D (F.sol u) hmem hEf
  have hcorr := F.correct x u (hsol x hDf)
  simpa [searchProblemOfCNF_rel, hev] using hcorr

public theorem gridLayerI_isNonTaut_width {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) (i : Fin L) {C : RevClause V} (hC : C ∈ gridLayerI F i) :
    C.IsNonTaut ∧ C.card ≤ 2 * d := by
  dsimp only [gridLayerI] at hC
  split_ifs at hC with hi
  · rw [mem_finset_sum_multiset] at hC
    rcases hC with ⟨j, _, hj⟩
    rw [mem_finset_sum_multiset] at hj
    rcases hj with ⟨k, _, hk⟩
    rcases Multiset.mem_map.mp hk with ⟨⟨C', b⟩, hmem, rfl⟩
    rcases Multiset.mem_bind.mp hmem with ⟨⟨D, a⟩, hD, hC'⟩
    have hDp := (Multiset.mem_filter.mp hD).1
    have hCp := (Multiset.mem_filter.mp hC').1
    have hDnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (F.succ (i, j)) hDp
    have hCnt := dtPrunePairs_isNonTaut hDnt (F.pred (⟨i.val + 1, hi⟩, k)) hCp
    have hDw := dtPrunePairs_width_le ∅ (F.succ (i, j)) hDp
    have hCw := dtPrunePairs_width_le D (F.pred (⟨i.val + 1, hi⟩, k)) hCp
    have hd1 := hd.1 (i, j); have hd2 := hd.2.1 (⟨i.val + 1, hi⟩, k)
    simp only [Finset.card_empty, zero_add] at hDw hCw
    refine ⟨hCnt, ?_⟩
    change C'.card ≤ 2 * d; omega
  · rw [mem_finset_sum_multiset] at hC
    rcases hC with ⟨j, _, hj⟩
    rcases Multiset.mem_map.mp hj with ⟨⟨C', o⟩, hmem, rfl⟩
    have hp := (Multiset.mem_filter.mp hmem).1
    have hnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (F.succ (i, j)) hp
    have hw := dtPrunePairs_width_le ∅ (F.succ (i, j)) hp
    have hd1 := hd.1 (i, j)
    simp only [Finset.card_empty, zero_add] at hw
    refine ⟨hnt, ?_⟩
    change C'.card ≤ 2 * d; omega

public theorem gridLayerI_card_le {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) (i : Fin L) :
    (gridLayerI F i).card ≤ L ^ 2 * 2 ^ (2 * d) := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  dsimp only [gridLayerI]
  split_ifs with hi
  · rw [Multiset.card_sum]
    calc ∑ j : Fin L, (∑ k : Fin L, gridLayerEdgePairs F i hi j k).card
        ≤ ∑ _j : Fin L, ∑ _k : Fin L, 2 ^ (2 * d) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Multiset.card_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp only [gridLayerEdgePairs]
          rw [Multiset.card_map, Multiset.card_bind]
          have h1 : (((dtPrunePairs ∅ (F.succ (i, j))).filter fun p => p.2 = some k).map
              fun p => ((dtPrunePairs p.1 (F.pred (⟨i.val + 1, hi⟩, k))).filter
                fun q => q.2 = some j).card).sum ≤
              ((dtPrunePairs ∅ (F.succ (i, j))).filter fun p => p.2 = some k).card * 2 ^ d :=
            multiset_map_sum_le_card_mul _ _ _ fun p _ =>
              le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
                (le_trans (dtPrunePairs_card_le _ _)
                  (Nat.pow_le_pow_right (by decide) (hd.2.1 _)))
          have h2 : ((dtPrunePairs ∅ (F.succ (i, j))).filter fun p => p.2 = some k).card ≤
              2 ^ d :=
            le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
              (le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hd.1 _)))
          have hpow : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
          exact le_trans h1 (by rw [← hpow]; exact Nat.mul_le_mul_right _ h2)
      _ = L ^ 2 * 2 ^ (2 * d) := by simp [sq, mul_assoc]
  · rw [Multiset.card_sum]
    calc ∑ j : Fin L, (((dtPrunePairs ∅ (F.succ (i, j))).filter fun p => p.2.isSome).map
            Prod.fst).card
        ≤ ∑ _j : Fin L, 2 ^ d := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Multiset.card_map]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hd.1 _)))
      _ = L * 2 ^ d := by simp
      _ ≤ L ^ 2 * 2 ^ (2 * d) := by
          have h1 : L ≤ L ^ 2 := by nlinarith
          have h2 : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.mul_le_mul h1 h2

/-- Activity decision tree for row `i`, column `j` under `F`. -/
private def gridActTree {V : Type*} {φ : CNF V} {hunsat : ¬ φ.Satisfiable}
    {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (i j : Fin L) : DecisionTree V Bool :=
  if hi1 : i.val + 1 < L then
    (F.succ (i, j)).bind fun o =>
      match o with
      | none => DecisionTree.leaf false
      | some k => (F.pred (⟨i.val + 1, hi1⟩, k)).map fun p => decide (p = some j)
  else
    (F.succ (i, j)).map Option.isSome

private theorem depth_gridActTree_le {V : Type*} {φ : CNF V} {hunsat : ¬ φ.Satisfiable}
    {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) (i j : Fin L) :
    (gridActTree F i j).depth ≤ 2 * d := by
  dsimp only [gridActTree]
  split_ifs with hi1
  · refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun o => ?_) ?_
    · cases o
      · simp [DecisionTree.depth_leaf]
      · rw [DecisionTree.depth_map]; exact hd.2.1 _
    · have := hd.1 (i, j); omega
  · rw [DecisionTree.depth_map]; have := hd.1 (i, j); omega

private theorem eval_gridActTree {V : Type*} {φ : CNF V} {hunsat : ¬ φ.Satisfiable}
    {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (i j : Fin L) (x : V → Bool) :
    (gridActTree F i j).eval x = true ↔ gridActive (gridPtrEval F x) (i, j) := by
  simp only [gridActive_iff]
  dsimp only [gridActTree]
  split_ifs with hi1
  · simp only [DecisionTree.eval_bind, gridSucc_gridPtrEval, gridPred_gridPtrEval]
    cases hs : (F.succ (i, j)).eval x with
    | none => simp
    | some k =>
      simp only [DecisionTree.eval_map, decide_eq_true_eq]
      constructor
      · intro hp; exact ⟨k, rfl, hp⟩
      · rintro ⟨k', hk', hp⟩; cases Option.some.inj hk'; exact hp
  · simp [DecisionTree.eval_map, gridSucc_gridPtrEval]

private theorem gridLayerI_eq_sum_actTree {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL) (i : Fin L) :
    gridLayerI F i =
      ∑ j : Fin L,
        ((dtPrunePairs ∅ (gridActTree F i j)).filter fun p => p.2 = true).map Prod.fst := by
  dsimp only [gridLayerI, gridActTree]
  split_ifs with hi1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [dtPrunePairs_bind, Multiset.filter_bind]
    have hpart : ∀ (M : Multiset (RevClause V × Option (Fin L))),
        (M.bind fun p =>
          (dtPrunePairs p.1 (match p.2 with
            | none => DecisionTree.leaf false
            | some k =>
              (F.pred (⟨i.val + 1, hi1⟩, k)).map fun r => decide (r = some j))).filter
              fun q => q.2 = true).map Prod.fst =
        ∑ k : Fin L,
          ((M.filter fun p => p.2 = some k).bind fun p =>
            (dtPrunePairs p.1 (F.pred (⟨i.val + 1, hi1⟩, k))).filter
              fun q => q.2 = some j).map Prod.fst := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons p rest ih =>
        rw [Multiset.cons_bind, Multiset.map_add, ih]
        rcases p with ⟨D, o⟩
        cases o with
        | none =>
          have hfilt : ∀ k : Fin L,
              (((D, none) ::ₘ rest).filter fun p => p.2 = some k) =
              rest.filter fun p => p.2 = some k := fun k => by simp
          simp [dtPrunePairs_leaf, hfilt]
        | some k0 =>
          have hstep : ∀ k : Fin L,
              ((((D, some k0) ::ₘ rest).filter fun p => p.2 = some k).bind fun p =>
                (dtPrunePairs p.1 (F.pred (⟨i.val + 1, hi1⟩, k))).filter
                  fun q => q.2 = some j).map Prod.fst =
              (if k = k0 then
                ((dtPrunePairs D (F.pred (⟨i.val + 1, hi1⟩, k0))).filter
                  fun q => q.2 = some j).map Prod.fst
              else 0) +
              ((rest.filter fun p => p.2 = some k).bind fun p =>
                (dtPrunePairs p.1 (F.pred (⟨i.val + 1, hi1⟩, k))).filter
                  fun q => q.2 = some j).map Prod.fst := by
            intro k
            rw [Multiset.filter_cons]
            by_cases hEq : k = k0
            · subst hEq; simp
            · have hne : some k0 ≠ some k := fun h => hEq (Option.some.inj h).symm
              simp [hne, hEq]
          simp_rw [hstep]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k0]
          simp only [Finset.mem_univ, ↓reduceIte, dtPrunePairs_map]
          congr 1
          have hmf : ∀ (K : Multiset (RevClause V × Option (Fin L))),
              ((K.map fun q => (q.1, decide (q.2 = some j))).filter
                fun q => q.2 = true).map Prod.fst =
              (K.filter fun q => q.2 = some j).map Prod.fst := by
            intro K
            induction K using Multiset.induction_on with
            | empty => simp
            | cons q r ihk =>
              rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
              by_cases hq : q.2 = some j <;> simp [hq, ihk]
          exact hmf _
    exact (hpart (dtPrunePairs ∅ (F.succ (i, j)))).symm
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [dtPrunePairs_map]
    have hmf : ∀ (K : Multiset (RevClause V × Option (Fin L))),
        ((K.map fun q => (q.1, q.2.isSome)).filter fun q => q.2 = true).map Prod.fst =
        (K.filter fun q => q.2.isSome).map Prod.fst := by
      intro K
      induction K using Multiset.induction_on with
      | empty => simp
      | cons q r ihk =>
        rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
        cases hq : q.2.isSome <;> simp [ihk]
    exact (hmf _).symm

/-- **Step A**: Derive `gridLayerI F lastL` from a multiset `Wlast` of weakenings of `φ`. -/
public theorem gridLayerI_base_last {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) :
    let lastL : Fin L := ⟨L - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne L)) zero_lt_one⟩
    ∃ (Wlast : Multiset (RevClause V)) (πlast : RevResDeriv V),
      (∀ D ∈ Wlast, D.IsNonTaut ∧ D.card ≤ 2 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D) ∧
      Wlast.card ≤ L * 2 ^ (2 * d) ∧
      πlast.start = Wlast ∧
      πlast.finish = gridLayerI F lastL ∧
      πlast.width ≤ 2 * d ∧
      πlast.configs.length ≤ 1 + L * 2 ^ (2 * d) ∧
      (∀ M ∈ πlast.configs, M.card ≤ (L * 2 ^ d + 1) * 2 ^ d) := by
  intro lastL
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let Mlast : Multiset (RevClause V × Fin L) :=
    ∑ j : Fin L, ((dtPrunePairs ∅ (F.succ (lastL, j))).filter fun p => p.2.isSome).map
      fun p => (p.1, j)
  have hMlast_fst : Mlast.map Prod.fst = gridLayerI F lastL := by
    have hnotlt : ¬ (lastL.val + 1 < L) := by dsimp [lastL]; omega
    simp only [gridLayerI, hnotlt, ↓reduceDIte, Mlast]
    rw [multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Multiset.map_map]; rfl
  have hMlast_card : Mlast.card ≤ L * 2 ^ d := by
    dsimp only [Mlast]
    rw [Multiset.card_sum]
    calc ∑ j : Fin L, (((dtPrunePairs ∅ (F.succ (lastL, j))).filter fun p => p.2.isSome).map
            fun p => (p.1, j)).card
        ≤ ∑ _j : Fin L, 2 ^ d := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Multiset.card_map]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hd.1 _)))
      _ = L * 2 ^ d := by simp
  obtain ⟨πfwd, hsf, hff, hwf, hlf, hcf⟩ := revRes_expand_multiset Mlast
    (fun j => F.sol (lastL, j)) d d
    (fun p hp => by
      rcases mem_finset_sum_multiset.mp hp with ⟨j, _, hj⟩
      rcases Multiset.mem_map.mp hj with ⟨q, hq, rfl⟩
      have h1 := dtPrunePairs_width_le ∅ (F.succ (lastL, j)) (Multiset.mem_filter.mp hq).1
      have h2 := hd.1 (lastL, j)
      simp only [Finset.card_empty, zero_add] at h1
      dsimp only; omega)
    (fun p _ => hd.2.2 _)
  let Wlast := (Mlast.bind fun p => dtPrunePairs p.1 (F.sol (lastL, p.2))).map Prod.fst
  refine ⟨Wlast, πfwd.symm, ?_, ?_, (RevResDeriv.start_symm _).trans hff,
    (RevResDeriv.finish_symm _).trans (hsf.trans hMlast_fst),
    (RevResDeriv.width_symm _).le.trans (by omega), ?_, ?_⟩
  · intro E hE
    rcases Multiset.mem_map.mp hE with ⟨⟨E', idx⟩, hmem, rfl⟩
    rcases Multiset.mem_bind.mp hmem with ⟨⟨D, j⟩, hDj, hE'⟩
    rcases mem_finset_sum_multiset.mp hDj with ⟨j', _, hj'⟩
    rcases Multiset.mem_map.mp hj' with ⟨⟨D', o⟩, hDo, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hD_eq, hj_eq⟩
    subst hD_eq; subst j'
    rcases Multiset.mem_filter.mp hDo with ⟨hDp, hsome⟩
    have hDnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (F.succ (lastL, j)) hDp
    have hDw := dtPrunePairs_width_le ∅ (F.succ (lastL, j)) hDp
    have hEw := dtPrunePairs_width_le D' (F.sol (lastL, j)) hE'
    have hsol_j : ∀ x : V → Bool, evalRevClause x D' = false →
        (if isEoPL then eoplRel (gridPtrEval F x) (lastL, j)
          else soplRel (gridPtrEval F x) (lastL, j)) := by
      intro x hDf
      have hev := dtPrunePairs_eval_eq ∅ (F.succ (lastL, j)) hDp hDf
      have hact : gridActive (gridPtrEval F x) (lastL, j) := by
        simp only [gridActive_iff]
        have hnotlt : ¬ (lastL.val + 1 < L) := by dsimp [lastL]; omega
        simp only [hnotlt, ↓reduceDIte, gridSucc_gridPtrEval, hev]
        exact hsome
      have hsopl : soplRel (gridPtrEval F x) (lastL, j) :=
        Or.inr (Or.inl ⟨by dsimp [lastL]; omega, hact⟩)
      cases isEoPL
      · exact hsopl
      · exact Or.inl hsopl
    have hwk := gridLayerI_sol_weak F D' (lastL, j) hDnt hsol_j
      (Multiset.mem_map.mpr ⟨(E', idx), hE', rfl⟩)
    have h1 := hd.1 (lastL, j); have h2 := hd.2.2 (lastL, j)
    simp only [Finset.card_empty, zero_add] at hDw hEw
    refine ⟨hwk.1, ?_, hwk.2⟩
    change E'.card ≤ 2 * d
    omega
  · have hWcard : Wlast.card ≤ Mlast.card * 2 ^ d := by
      dsimp only [Wlast]; rw [Multiset.card_map, Multiset.card_bind]
      exact multiset_map_sum_le_card_mul _ _ _ fun p _ => le_trans (dtPrunePairs_card_le _ _)
        (Nat.pow_le_pow_right (by decide) (hd.2.2 _))
    have hpow : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
    calc Wlast.card ≤ Mlast.card * 2 ^ d := hWcard
      _ ≤ (L * 2 ^ d) * 2 ^ d := Nat.mul_le_mul_right _ hMlast_card
      _ = L * 2 ^ (2 * d) := by rw [mul_assoc, hpow]
  · simp only [RevResDeriv.symm_configs, List.length_reverse]
    have hpow : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
    calc πfwd.configs.length ≤ 1 + Mlast.card * 2 ^ d := hlf
      _ ≤ 1 + (L * 2 ^ d) * 2 ^ d := Nat.add_le_add_left (Nat.mul_le_mul_right _ hMlast_card) 1
      _ = 1 + L * 2 ^ (2 * d) := by rw [mul_assoc, hpow]
  · intro M hM
    have h1 := hcf M (List.mem_reverse.mp hM)
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.add_le_add_right hMlast_card 1))

/-- **Step B (Claim `main.tex:1579-1636`)**: for any row `i` with `0 < i.val`, reversibly derive
`gridLayerI F (i - 1) + Jjunk` from `gridLayerI F i + Fsink`, where `Fsink` consists of
weakenings of `φ` and, when `isEoPL = true`, `Jjunk` also consists of weakenings of `φ`. -/
public theorem gridLayerI_claim_step {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) (i : Fin L) (hi0 : 0 < i.val) :
    ∃ (Fsink Jjunk : Multiset (RevClause V)) (πstep : RevResDeriv V),
      (∀ D ∈ Fsink, D.IsNonTaut ∧ D.card ≤ 5 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D) ∧
      (∀ D ∈ Jjunk, D.IsNonTaut ∧ D.card ≤ 5 * d ∧
        (isEoPL = true → ∃ c ∈ φ, c.toFinset ⊆ D)) ∧
      Fsink.card ≤ L ^ 2 * 2 ^ (5 * d) ∧
      Jjunk.card ≤ L ^ 2 * 2 ^ (5 * d) ∧
      πstep.start = gridLayerI F i + Fsink ∧
      πstep.finish = gridLayerI F ⟨i.val - 1, by omega⟩ + Jjunk ∧
      πstep.width ≤ 5 * d ∧
      πstep.configs.length ≤ 6 * L ^ 2 * 2 ^ (5 * d) + 10 ∧
      (∀ M ∈ πstep.configs, M.card ≤ 4 * (L + 1) ^ 2 * 2 ^ (5 * d)) := by
  classical
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let prev : Fin L := ⟨i.val - 1, by omega⟩
  have hprev_lt : prev.val + 1 < L := by dsimp [prev]; omega
  have hprev_succ : (⟨prev.val + 1, hprev_lt⟩ : Fin L) = i := Fin.ext (by dsimp [prev]; omega)
  let actTree (j : Fin L) : DecisionTree V Bool := gridActTree F i j
  let predSuccTree (j : Fin L) : DecisionTree V Bool :=
    (F.pred (i, j)).bind fun oa =>
      match oa with
      | none => DecisionTree.leaf false
      | some a => (F.succ (prev, a)).map fun ob => decide (ob = some j)
  have hlayerI_eq : gridLayerI F i =
      ∑ j : Fin L, ((dtPrunePairs ∅ (actTree j)).filter fun p => p.2 = true).map Prod.fst :=
    gridLayerI_eq_sum_actTree F i
  have hlayerPrev_eq : gridLayerI F prev =
      ∑ j : Fin L,
        ((dtPrunePairs ∅ (predSuccTree j)).filter fun p => p.2 = true).map Prod.fst := by
    simp only [gridLayerI, hprev_lt, ↓reduceDIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [predSuccTree]
    rw [dtPrunePairs_bind, Multiset.filter_bind]
    have hpart : ∀ (M : Multiset (RevClause V × Option (Fin L))),
        (M.bind fun p =>
          (dtPrunePairs p.1 (match p.2 with
            | none => DecisionTree.leaf false
            | some a => (F.succ (prev, a)).map fun ob => decide (ob = some j))).filter
              fun q => q.2 = true).map Prod.fst =
        ∑ a : Fin L,
          ((M.filter fun p => p.2 = some a).bind fun p =>
            (dtPrunePairs p.1 (F.succ (prev, a))).filter
              fun q => q.2 = some j).map Prod.fst := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons p rest ih =>
        rw [Multiset.cons_bind, Multiset.map_add, ih]
        rcases p with ⟨D, o⟩
        cases o with
        | none =>
          have hfilt : ∀ a : Fin L,
              (((D, none) ::ₘ rest).filter fun p => p.2 = some a) =
              rest.filter fun p => p.2 = some a := fun a => by simp
          simp [dtPrunePairs_leaf, hfilt]
        | some a0 =>
          have hstep : ∀ a : Fin L,
              ((((D, some a0) ::ₘ rest).filter fun p => p.2 = some a).bind fun p =>
                (dtPrunePairs p.1 (F.succ (prev, a))).filter
                  fun q => q.2 = some j).map Prod.fst =
              (if a = a0 then
                ((dtPrunePairs D (F.succ (prev, a0))).filter
                  fun q => q.2 = some j).map Prod.fst
              else 0) +
              ((rest.filter fun p => p.2 = some a).bind fun p =>
                (dtPrunePairs p.1 (F.succ (prev, a))).filter
                  fun q => q.2 = some j).map Prod.fst := by
            intro a
            rw [Multiset.filter_cons]
            by_cases hEq : a = a0
            · subst hEq; simp
            · have hne : some a0 ≠ some a := fun h => hEq (Option.some.inj h).symm
              simp [hne, hEq]
          simp_rw [hstep]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a0]
          simp only [Finset.mem_univ, ↓reduceIte, dtPrunePairs_map]
          congr 1
          have hmf : ∀ (K : Multiset (RevClause V × Option (Fin L))),
              ((K.map fun q => (q.1, decide (q.2 = some j))).filter
                fun q => q.2 = true).map Prod.fst =
              (K.filter fun q => q.2 = some j).map Prod.fst := by
            intro K
            induction K using Multiset.induction_on with
            | empty => simp
            | cons q r ihk =>
              rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
              by_cases hq : q.2 = some j <;> simp [hq, ihk]
          exact hmf _
    rw [hpart]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [gridLayerEdgePairs]
    rw [hprev_succ]
    have hcomm := congrArg (fun M =>
      (M.filter fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst)
      (dtPruneBind_comm ∅ (F.succ (prev, a)) (F.pred (i, j)))
    have hfilt_lhs :
        (((dtPrunePairs ∅ (F.succ (prev, a))).bind fun p =>
            (dtPrunePairs p.1 (F.pred (i, j))).map fun q => (q.1, p.2, q.2)).filter
          fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst =
        (((dtPrunePairs ∅ (F.succ (prev, a))).filter fun p => p.2 = some j).bind fun p =>
          (dtPrunePairs p.1 (F.pred (i, j))).filter fun q => q.2 = some a).map Prod.fst := by
      have hgen : ∀ (M : Multiset (RevClause V × Option (Fin L))),
          ((M.bind fun p =>
            (dtPrunePairs p.1 (F.pred (i, j))).map fun q => (q.1, p.2, q.2)).filter
              fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst =
          ((M.filter fun p => p.2 = some j).bind fun p =>
            (dtPrunePairs p.1 (F.pred (i, j))).filter fun q => q.2 = some a).map Prod.fst := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons p rest ih =>
          rw [Multiset.cons_bind, Multiset.filter_add, Multiset.map_add, ih]
          by_cases hp : p.2 = some j
          · rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun h => (h hp).elim),
              Multiset.add_bind, Multiset.singleton_bind, Multiset.map_add, hp]
            congr 1
            have hinner : ∀ (K : Multiset (RevClause V × Option (Fin L))),
                ((K.map fun q => (q.1, some j, q.2)).filter
                  fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst =
                (K.filter fun q => q.2 = some a).map Prod.fst := by
              intro K
              induction K using Multiset.induction_on with
              | empty => simp
              | cons q r ihk =>
                rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
                by_cases hq : q.2 = some a <;> simp [hq, ihk]
            exact hinner _
          · rw [Multiset.filter_cons, ite_eq_right_iff.mpr (fun h => (hp h).elim)]
            have hzero : ((dtPrunePairs p.1 (F.pred (i, j))).map fun q => (q.1, p.2, q.2)).filter
                (fun t => t.2.1 = some j ∧ t.2.2 = some a) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro t ht; rcases Multiset.mem_map.mp ht with ⟨q, _, rfl⟩; simp [hp]
            simp [hzero]
      exact hgen _
    have hfilt_rhs :
        (((dtPrunePairs ∅ (F.pred (i, j))).bind fun q =>
            (dtPrunePairs q.1 (F.succ (prev, a))).map fun p => (p.1, p.2, q.2)).filter
          fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst =
        (((dtPrunePairs ∅ (F.pred (i, j))).filter fun q => q.2 = some a).bind fun q =>
          (dtPrunePairs q.1 (F.succ (prev, a))).filter fun p => p.2 = some j).map Prod.fst := by
      have hgen : ∀ (M : Multiset (RevClause V × Option (Fin L))),
          ((M.bind fun q =>
            (dtPrunePairs q.1 (F.succ (prev, a))).map fun p => (p.1, p.2, q.2)).filter
              fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst =
          ((M.filter fun q => q.2 = some a).bind fun q =>
            (dtPrunePairs q.1 (F.succ (prev, a))).filter fun p => p.2 = some j).map Prod.fst := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons q rest ih =>
          rw [Multiset.cons_bind, Multiset.filter_add, Multiset.map_add, ih]
          by_cases hq : q.2 = some a
          · rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun h => (h hq).elim),
              Multiset.add_bind, Multiset.singleton_bind, Multiset.map_add, hq]
            congr 1
            have hinner : ∀ (K : Multiset (RevClause V × Option (Fin L))),
                ((K.map fun p => (p.1, p.2, some a)).filter
                  fun t => t.2.1 = some j ∧ t.2.2 = some a).map Prod.fst =
                (K.filter fun p => p.2 = some j).map Prod.fst := by
              intro K
              induction K using Multiset.induction_on with
              | empty => simp
              | cons p r ihk =>
                rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
                by_cases hp : p.2 = some j <;> simp [hp, ihk]
            exact hinner _
          · rw [Multiset.filter_cons, ite_eq_right_iff.mpr (fun h => (hq h).elim)]
            have hzero : ((dtPrunePairs q.1 (F.succ (prev, a))).map fun p => (p.1, p.2, q.2)).filter
                (fun t => t.2.1 = some j ∧ t.2.2 = some a) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro t ht; rcases Multiset.mem_map.mp ht with ⟨p, _, rfl⟩; simp [hq]
            simp [hzero]
      exact hgen _
    rw [hfilt_lhs, hfilt_rhs] at hcomm
    exact hcomm
  have hact_depth : ∀ j : Fin L, (actTree j).depth ≤ 2 * d := fun j =>
    depth_gridActTree_le F hd i j
  have hpred_depth : ∀ j : Fin L, (predSuccTree j).depth ≤ 2 * d := fun j => by
    dsimp only [predSuccTree]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := d) fun o => ?_) ?_
    · cases o
      · simp [DecisionTree.depth_leaf]
      · rw [DecisionTree.depth_map]; exact hd.1 _
    · have := hd.2.1 (i, j); omega
  have heval_actTree : ∀ (j : Fin L) (x : V → Bool),
      (actTree j).eval x = true ↔ gridActive (gridPtrEval F x) (i, j) := fun j x =>
    eval_gridActTree F i j x
  have heval_predSuccTree : ∀ (j : Fin L) (x : V → Bool),
      (predSuccTree j).eval x = true ↔ gridHasPred (gridPtrEval F x) (i, j) := by
    intro j x
    simp only [gridHasPred_iff]
    dsimp only [predSuccTree]
    simp only [DecisionTree.eval_bind, gridSucc_gridPtrEval, gridPred_gridPtrEval]
    cases hp : (F.pred (i, j)).eval x with
    | none =>
      simp only [DecisionTree.eval_leaf, Bool.false_eq_true, false_iff, not_exists]
      intro _ a ha; simp at ha
    | some a =>
      simp only [DecisionTree.eval_map, decide_eq_true_eq]
      constructor
      · intro hs; exact ⟨hi0, a, rfl, hs⟩
      · rintro ⟨_, a', ha', hs⟩; cases Option.some.inj ha'; exact hs
  let M_act : Multiset (RevClause V × Fin L) :=
    ∑ j : Fin L, ((dtPrunePairs ∅ (actTree j)).filter fun p => p.2 = true).map fun p => (p.1, j)
  let M_pred : Multiset (RevClause V × Fin L) :=
    ∑ j : Fin L,
      ((dtPrunePairs ∅ (predSuccTree j)).filter fun p => p.2 = true).map fun p => (p.1, j)
  have hM_act_fst : M_act.map Prod.fst = gridLayerI F i := by
    rw [hlayerI_eq]; dsimp only [M_act]; rw [multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Multiset.map_map]; rfl
  have hM_pred_fst : M_pred.map Prod.fst = gridLayerI F prev := by
    rw [hlayerPrev_eq]; dsimp only [M_pred]; rw [multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Multiset.map_map]; rfl
  have hM_act_card : M_act.card ≤ L * 2 ^ (2 * d) := by
    dsimp only [M_act]; rw [Multiset.card_sum]
    calc ∑ j : Fin L, (((dtPrunePairs ∅ (actTree j)).filter fun p => p.2 = true).map
            fun p => (p.1, j)).card
        ≤ ∑ _j : Fin L, 2 ^ (2 * d) := Finset.sum_le_sum fun j _ => by
          rw [Multiset.card_map]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (le_trans (dtPrunePairs_card_le _ _)
              (Nat.pow_le_pow_right (by decide) (hact_depth j)))
      _ = L * 2 ^ (2 * d) := by simp
  have hM_pred_card : M_pred.card ≤ L * 2 ^ (2 * d) := by
    dsimp only [M_pred]; rw [Multiset.card_sum]
    calc ∑ j : Fin L, (((dtPrunePairs ∅ (predSuccTree j)).filter fun p => p.2 = true).map
            fun p => (p.1, j)).card
        ≤ ∑ _j : Fin L, 2 ^ (2 * d) := Finset.sum_le_sum fun j _ => by
          rw [Multiset.card_map]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (le_trans (dtPrunePairs_card_le _ _)
              (Nat.pow_le_pow_right (by decide) (hpred_depth j)))
      _ = L * 2 ^ (2 * d) := by simp
  obtain ⟨πA1, hsA1, hfA1, hwA1, hlA1, hcA1⟩ := revRes_expand_multiset M_act predSuccTree
    (2 * d) (2 * d)
    (fun p hp => by
      rcases mem_finset_sum_multiset.mp hp with ⟨j, _, hj⟩
      rcases Multiset.mem_map.mp hj with ⟨q, hq, rfl⟩
      have h1 := dtPrunePairs_width_le ∅ (actTree j) (Multiset.mem_filter.mp hq).1
      have h2 := hact_depth j; simp only [Finset.card_empty, zero_add] at h1; dsimp only; omega)
    (fun p _ => hpred_depth p.2)
  obtain ⟨πB1, hsB1, hfB1, hwB1, hlB1, hcB1⟩ := revRes_expand_multiset M_pred actTree
    (2 * d) (2 * d)
    (fun p hp => by
      rcases mem_finset_sum_multiset.mp hp with ⟨j, _, hj⟩
      rcases Multiset.mem_map.mp hj with ⟨q, hq, rfl⟩
      have h1 := dtPrunePairs_width_le ∅ (predSuccTree j) (Multiset.mem_filter.mp hq).1
      have h2 := hpred_depth j; simp only [Finset.card_empty, zero_add] at h1; dsimp only; omega)
    (fun p _ => hact_depth p.2)
  let A_full : Multiset (RevClause V × Fin L × Bool) :=
    ∑ j : Fin L,
      ((dtPrunePairs ∅ (actTree j)).filter fun p => p.2 = true).bind fun p =>
        (dtPrunePairs p.1 (predSuccTree j)).map fun q => (q.1, j, q.2)
  let B_full : Multiset (RevClause V × Fin L × Bool) :=
    ∑ j : Fin L,
      ((dtPrunePairs ∅ (predSuccTree j)).filter fun p => p.2 = true).bind fun p =>
        (dtPrunePairs p.1 (actTree j)).map fun q => (q.1, j, q.2)
  have hA_fst : A_full.map Prod.fst =
      (M_act.bind fun p => dtPrunePairs p.1 (predSuccTree p.2)).map Prod.fst := by
    dsimp only [A_full, M_act]
    rw [multiset_finset_sum_bind, multiset_map_finset_sum, multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Multiset.map_bind, Multiset.bind_map]
  have hB_fst : B_full.map Prod.fst =
      (M_pred.bind fun p => dtPrunePairs p.1 (actTree p.2)).map Prod.fst := by
    dsimp only [B_full, M_pred]
    rw [multiset_finset_sum_bind, multiset_map_finset_sum, multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Multiset.map_bind, Multiset.bind_map]
  let T_A : Multiset (RevClause V) := (A_full.filter fun t => t.2.2 = true).map Prod.fst
  let T_B : Multiset (RevClause V) := (B_full.filter fun t => t.2.2 = true).map Prod.fst
  let J_raw : Multiset (RevClause V × Fin L) :=
    (A_full.filter fun t => t.2.2 = false).map fun t => (t.1, t.2.1)
  let F_raw : Multiset (RevClause V × Fin L) :=
    (B_full.filter fun t => t.2.2 = false).map fun t => (t.1, t.2.1)
  have hT_eq : T_A = T_B := by
    dsimp only [T_A, T_B, A_full, B_full]
    rw [multiset_filter_finset_sum, multiset_map_finset_sum, multiset_filter_finset_sum,
      multiset_map_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcomm := congrArg (fun M =>
      (M.filter fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst)
      (dtPruneBind_comm ∅ (actTree j) (predSuccTree j))
    have hfl :
        (((dtPrunePairs ∅ (actTree j)).bind fun p =>
            (dtPrunePairs p.1 (predSuccTree j)).map fun q => (q.1, p.2, q.2)).filter
          fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst =
        ((((dtPrunePairs ∅ (actTree j)).filter fun p => p.2 = true).bind fun p =>
            (dtPrunePairs p.1 (predSuccTree j)).map fun q => (q.1, j, q.2)).filter
          fun t => t.2.2 = true).map Prod.fst := by
      have hgen : ∀ (M : Multiset (RevClause V × Bool)),
          ((M.bind fun p =>
            (dtPrunePairs p.1 (predSuccTree j)).map fun q => (q.1, p.2, q.2)).filter
              fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst =
          (((M.filter fun p => p.2 = true).bind fun p =>
            (dtPrunePairs p.1 (predSuccTree j)).map fun q => (q.1, j, q.2)).filter
              fun t => t.2.2 = true).map Prod.fst := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons p rest ih =>
          rw [Multiset.cons_bind, Multiset.filter_add, Multiset.map_add, ih]
          by_cases hp : p.2 = true
          · rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun h => (h hp).elim),
              Multiset.add_bind, Multiset.singleton_bind, Multiset.filter_add,
              Multiset.map_add, hp]
            congr 1
            have hinner : ∀ (K : Multiset (RevClause V × Bool)),
                ((K.map fun q => (q.1, true, q.2)).filter
                  fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst =
                ((K.map fun q => (q.1, j, q.2)).filter fun t => t.2.2 = true).map Prod.fst := by
              intro K
              induction K using Multiset.induction_on with
              | empty => simp
              | cons q r ihk =>
                rw [Multiset.map_cons, Multiset.map_cons, Multiset.filter_cons,
                  Multiset.filter_cons]
                cases q.2 <;> simp [ihk]
            exact hinner _
          · have hpf : p.2 = false := Bool.eq_false_iff.mpr hp
            rw [Multiset.filter_cons, ite_eq_right_iff.mpr (fun h => (hp h).elim), hpf]
            have h0 : ((dtPrunePairs p.1 (predSuccTree j)).map fun q => (q.1, false, q.2)).filter
                (fun t => t.2.1 = true ∧ t.2.2 = true) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro t ht; rcases Multiset.mem_map.mp ht with ⟨q, _, rfl⟩; simp
            simp [h0]
      exact hgen _
    have hfr :
        (((dtPrunePairs ∅ (predSuccTree j)).bind fun q =>
            (dtPrunePairs q.1 (actTree j)).map fun p => (p.1, p.2, q.2)).filter
          fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst =
        ((((dtPrunePairs ∅ (predSuccTree j)).filter fun q => q.2 = true).bind fun q =>
            (dtPrunePairs q.1 (actTree j)).map fun p => (p.1, j, p.2)).filter
          fun t => t.2.2 = true).map Prod.fst := by
      have hgen : ∀ (M : Multiset (RevClause V × Bool)),
          ((M.bind fun q =>
            (dtPrunePairs q.1 (actTree j)).map fun p => (p.1, p.2, q.2)).filter
              fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst =
          (((M.filter fun q => q.2 = true).bind fun q =>
            (dtPrunePairs q.1 (actTree j)).map fun p => (p.1, j, p.2)).filter
              fun t => t.2.2 = true).map Prod.fst := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons q rest ih =>
          rw [Multiset.cons_bind, Multiset.filter_add, Multiset.map_add, ih]
          by_cases hq : q.2 = true
          · rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun h => (h hq).elim),
              Multiset.add_bind, Multiset.singleton_bind, Multiset.filter_add,
              Multiset.map_add, hq]
            congr 1
            have hinner : ∀ (K : Multiset (RevClause V × Bool)),
                ((K.map fun p => (p.1, p.2, true)).filter
                  fun t => t.2.1 = true ∧ t.2.2 = true).map Prod.fst =
                ((K.map fun p => (p.1, j, p.2)).filter fun t => t.2.2 = true).map Prod.fst := by
              intro K
              induction K using Multiset.induction_on with
              | empty => simp
              | cons p r ihk =>
                rw [Multiset.map_cons, Multiset.map_cons, Multiset.filter_cons,
                  Multiset.filter_cons]
                cases p.2 <;> simp [ihk]
            exact hinner _
          · have hqf : q.2 = false := Bool.eq_false_iff.mpr hq
            rw [Multiset.filter_cons, ite_eq_right_iff.mpr (fun h => (hq h).elim), hqf]
            have h0 : ((dtPrunePairs q.1 (actTree j)).map fun p => (p.1, p.2, false)).filter
                (fun t => t.2.1 = true ∧ t.2.2 = true) = 0 := by
              rw [Multiset.filter_eq_nil]
              intro t ht; rcases Multiset.mem_map.mp ht with ⟨p, _, rfl⟩; simp
            simp [h0]
      exact hgen _
    rw [hfl, hfr] at hcomm
    exact hcomm
  have hsplit_bool : ∀ (K : Multiset (RevClause V × Fin L × Bool)),
      K.map Prod.fst =
        (K.filter fun t => t.2.2 = true).map Prod.fst +
        ((K.filter fun t => t.2.2 = false).map fun t => (t.1, t.2.1)).map Prod.fst := by
    intro K
    induction K using Multiset.induction_on with
    | empty => simp
    | cons t r ih =>
      rcases t with ⟨C, j, b⟩
      cases b <;> simp [ih, Multiset.add_cons, Multiset.cons_add]
  have hA_split : πA1.finish = T_A + J_raw.map Prod.fst := by
    rw [hfA1, ← hA_fst]; exact hsplit_bool A_full
  have hB_split : πB1.finish = T_A + F_raw.map Prod.fst := by
    rw [hfB1, ← hB_fst, hT_eq]; exact hsplit_bool B_full
  have hA_card : A_full.card ≤ L * 2 ^ (4 * d) := by
    have h2 : A_full.card ≤ M_act.card * 2 ^ (2 * d) := by
      rw [← Multiset.card_map Prod.fst, hA_fst, Multiset.card_map, Multiset.card_bind]
      exact multiset_map_sum_le_card_mul _ _ _ fun p _ => le_trans (dtPrunePairs_card_le _ _)
        (Nat.pow_le_pow_right (by decide) (hpred_depth p.2))
    have hpow : 2 ^ (2 * d) * 2 ^ (2 * d) = 2 ^ (4 * d) := by rw [← pow_add]; congr 1; omega
    calc A_full.card ≤ M_act.card * 2 ^ (2 * d) := h2
      _ ≤ (L * 2 ^ (2 * d)) * 2 ^ (2 * d) := Nat.mul_le_mul_right _ hM_act_card
      _ = L * 2 ^ (4 * d) := by rw [mul_assoc, hpow]
  have hB_card : B_full.card ≤ L * 2 ^ (4 * d) := by
    have h2 : B_full.card ≤ M_pred.card * 2 ^ (2 * d) := by
      rw [← Multiset.card_map Prod.fst, hB_fst, Multiset.card_map, Multiset.card_bind]
      exact multiset_map_sum_le_card_mul _ _ _ fun p _ => le_trans (dtPrunePairs_card_le _ _)
        (Nat.pow_le_pow_right (by decide) (hact_depth p.2))
    have hpow : 2 ^ (2 * d) * 2 ^ (2 * d) = 2 ^ (4 * d) := by rw [← pow_add]; congr 1; omega
    calc B_full.card ≤ M_pred.card * 2 ^ (2 * d) := h2
      _ ≤ (L * 2 ^ (2 * d)) * 2 ^ (2 * d) := Nat.mul_le_mul_right _ hM_pred_card
      _ = L * 2 ^ (4 * d) := by rw [mul_assoc, hpow]
  have hJraw_card : J_raw.card ≤ L * 2 ^ (4 * d) := by
    dsimp only [J_raw]; rw [Multiset.card_map]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hA_card
  have hFraw_card : F_raw.card ≤ L * 2 ^ (4 * d) := by
    dsimp only [F_raw]; rw [Multiset.card_map]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hB_card
  have hT_card : T_A.card ≤ L * 2 ^ (4 * d) := by
    dsimp only [T_A]; rw [Multiset.card_map]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hA_card
  have hFraw_spec : ∀ p ∈ F_raw, p.1.IsNonTaut ∧ p.1.card ≤ 4 * d ∧
      ∀ x : V → Bool, evalRevClause x p.1 = false → gridProperSink (gridPtrEval F x) (i, p.2) := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨⟨D, j, b⟩, hmem, rfl⟩
    rcases Multiset.mem_filter.mp hmem with ⟨hB, hb⟩
    rcases mem_finset_sum_multiset.mp hB with ⟨j', _, hj'⟩
    rcases Multiset.mem_bind.mp hj' with ⟨⟨E, b1⟩, hE, hD⟩
    rcases Multiset.mem_map.mp hD with ⟨⟨D', b2⟩, hD', hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, hjb⟩
    rcases Prod.mk.inj hjb with ⟨hjj', hbb⟩
    subst j'; subst hbb
    rcases Multiset.mem_filter.mp hE with ⟨hEp, hb1⟩
    have hEnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (predSuccTree j) hEp
    have hDnt := dtPrunePairs_isNonTaut hEnt (actTree j) hD'
    have hEw := dtPrunePairs_width_le ∅ (predSuccTree j) hEp
    have hDw := dtPrunePairs_width_le E (actTree j) hD'
    have h1 := hpred_depth j; have h2 := hact_depth j
    simp only [Finset.card_empty, zero_add] at hEw hDw
    refine ⟨hDnt, by dsimp only; omega, fun x hDf => ?_⟩
    have hEf : evalRevClause x E = false := by
      by_contra hne; simp only [Bool.not_eq_false] at hne
      rcases (evalRevClause_eq_true_iff x E).mp hne with ⟨l, hl, hxl⟩
      have hsub := dtPrunePairs_subset E (actTree j) hD'
      have := (evalRevClause_eq_true_iff x D').mpr ⟨l, hsub hl, hxl⟩
      rw [this] at hDf; exact Bool.false_ne_true hDf.symm
    have hev1 : (predSuccTree j).eval x = true := (dtPrunePairs_eval_eq ∅ _ hEp hEf).trans hb1
    have hev2 : (actTree j).eval x = false := (dtPrunePairs_eval_eq E _ hD' hDf).trans hb
    exact ⟨fun hact => Bool.false_ne_true (hev2.symm.trans ((heval_actTree j x).mpr hact)),
      (heval_predSuccTree j x).mp hev1⟩
  have hJraw_spec : ∀ p ∈ J_raw, p.1.IsNonTaut ∧ p.1.card ≤ 4 * d ∧
      ∀ x : V → Bool, evalRevClause x p.1 = false →
        gridProperSource (gridPtrEval F x) (i, p.2) := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨⟨D, j, b⟩, hmem, rfl⟩
    rcases Multiset.mem_filter.mp hmem with ⟨hA, hb⟩
    rcases mem_finset_sum_multiset.mp hA with ⟨j', _, hj'⟩
    rcases Multiset.mem_bind.mp hj' with ⟨⟨E, b1⟩, hE, hD⟩
    rcases Multiset.mem_map.mp hD with ⟨⟨D', b2⟩, hD', hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, hjb⟩
    rcases Prod.mk.inj hjb with ⟨hjj', hbb⟩
    subst j'; subst hbb
    rcases Multiset.mem_filter.mp hE with ⟨hEp, hb1⟩
    have hEnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (actTree j) hEp
    have hDnt := dtPrunePairs_isNonTaut hEnt (predSuccTree j) hD'
    have hEw := dtPrunePairs_width_le ∅ (actTree j) hEp
    have hDw := dtPrunePairs_width_le E (predSuccTree j) hD'
    have h1 := hact_depth j; have h2 := hpred_depth j
    simp only [Finset.card_empty, zero_add] at hEw hDw
    refine ⟨hDnt, by dsimp only; omega, fun x hDf => ?_⟩
    have hEf : evalRevClause x E = false := by
      by_contra hne; simp only [Bool.not_eq_false] at hne
      rcases (evalRevClause_eq_true_iff x E).mp hne with ⟨l, hl, hxl⟩
      have hsub := dtPrunePairs_subset E (predSuccTree j) hD'
      have := (evalRevClause_eq_true_iff x D').mpr ⟨l, hsub hl, hxl⟩
      rw [this] at hDf; exact Bool.false_ne_true hDf.symm
    have hev1 : (actTree j).eval x = true := (dtPrunePairs_eval_eq ∅ _ hEp hEf).trans hb1
    have hev2 : (predSuccTree j).eval x = false := (dtPrunePairs_eval_eq E _ hD' hDf).trans hb
    exact ⟨(heval_actTree j x).mp hev1,
      fun hpred => Bool.false_ne_true (hev2.symm.trans ((heval_predSuccTree j x).mpr hpred))⟩
  obtain ⟨πF, hsF, hfF, hwF, hlF, hcF⟩ := revRes_expand_multiset F_raw (fun j => F.sol (i, j))
    (4 * d) d (fun p hp => (hFraw_spec p hp).2.1) (fun p _ => hd.2.2 _)
  let Fsink := (F_raw.bind fun p => dtPrunePairs p.1 (F.sol (i, p.2))).map Prod.fst
  have hFsink_spec : ∀ D ∈ Fsink, D.IsNonTaut ∧ D.card ≤ 5 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D := by
    intro D hD
    rcases Multiset.mem_map.mp hD with ⟨⟨E, idx⟩, hmem, rfl⟩
    rcases Multiset.mem_bind.mp hmem with ⟨⟨C0, j⟩, hCj, hE⟩
    have hsp := hFraw_spec (C0, j) hCj
    have hwk := gridLayerI_sol_weak F C0 (i, j) hsp.1 (fun x hCf => by
      have hsopl : soplRel (gridPtrEval F x) (i, j) := Or.inr (Or.inr (hsp.2.2 x hCf))
      cases isEoPL
      · exact hsopl
      · exact Or.inl hsopl) (Multiset.mem_map.mpr ⟨(E, idx), hE, rfl⟩)
    have hEw := dtPrunePairs_width_le C0 (F.sol (i, j)) hE
    have hC0w := hsp.2.1
    have h3 := hd.2.2 (i, j)
    dsimp only at hEw hC0w
    refine ⟨hwk.1, ?_, hwk.2⟩
    change E.card ≤ 5 * d; omega
  have hFsink_card : Fsink.card ≤ L ^ 2 * 2 ^ (5 * d) := by
    have h1 : Fsink.card ≤ F_raw.card * 2 ^ d := by
      dsimp only [Fsink]; rw [Multiset.card_map, Multiset.card_bind]
      exact multiset_map_sum_le_card_mul _ _ _ fun p _ => le_trans (dtPrunePairs_card_le _ _)
        (Nat.pow_le_pow_right (by decide) (hd.2.2 _))
    have hpow : 2 ^ (4 * d) * 2 ^ d = 2 ^ (5 * d) := by rw [← pow_add]; congr 1; omega
    have hLle : L ≤ L ^ 2 := by nlinarith
    calc Fsink.card ≤ F_raw.card * 2 ^ d := h1
      _ ≤ (L * 2 ^ (4 * d)) * 2 ^ d := Nat.mul_le_mul_right _ hFraw_card
      _ = L * 2 ^ (5 * d) := by rw [mul_assoc, hpow]
      _ ≤ L ^ 2 * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hLle
  obtain ⟨πJ, hsJ, hfJ, hwJ, hlJ, hcJ⟩ := revRes_expand_multiset J_raw (fun j => F.sol (i, j))
    (4 * d) d (fun p hp => (hJraw_spec p hp).2.1) (fun p _ => hd.2.2 _)
  let Jjunk := (J_raw.bind fun p => dtPrunePairs p.1 (F.sol (i, p.2))).map Prod.fst
  have hJjunk_spec : ∀ D ∈ Jjunk, D.IsNonTaut ∧ D.card ≤ 5 * d ∧
      (isEoPL = true → ∃ c ∈ φ, c.toFinset ⊆ D) := by
    intro D hD
    rcases Multiset.mem_map.mp hD with ⟨⟨E, idx⟩, hmem, rfl⟩
    rcases Multiset.mem_bind.mp hmem with ⟨⟨C0, j⟩, hCj, hE⟩
    have hsp := hJraw_spec (C0, j) hCj
    have hEnt := dtPrunePairs_isNonTaut hsp.1 (F.sol (i, j)) hE
    have hEw := dtPrunePairs_width_le C0 (F.sol (i, j)) hE
    have hC0w := hsp.2.1
    have h3 := hd.2.2 (i, j)
    dsimp only at hEw hC0w
    refine ⟨hEnt, ?_, fun his => ?_⟩
    · change E.card ≤ 5 * d; omega
    have hwk := gridLayerI_sol_weak F C0 (i, j) hsp.1 (fun x hCf => by
      simp only [his, ↓reduceIte]
      exact Or.inr ⟨Or.inl (Nat.ne_of_gt hi0), hsp.2.2 x hCf⟩)
      (Multiset.mem_map.mpr ⟨(E, idx), hE, rfl⟩)
    exact hwk.2
  have hJjunk_card : Jjunk.card ≤ L ^ 2 * 2 ^ (5 * d) := by
    have h1 : Jjunk.card ≤ J_raw.card * 2 ^ d := by
      dsimp only [Jjunk]; rw [Multiset.card_map, Multiset.card_bind]
      exact multiset_map_sum_le_card_mul _ _ _ fun p _ => le_trans (dtPrunePairs_card_le _ _)
        (Nat.pow_le_pow_right (by decide) (hd.2.2 _))
    have hpow : 2 ^ (4 * d) * 2 ^ d = 2 ^ (5 * d) := by rw [← pow_add]; congr 1; omega
    have hLle : L ≤ L ^ 2 := by nlinarith
    calc Jjunk.card ≤ J_raw.card * 2 ^ d := h1
      _ ≤ (L * 2 ^ (4 * d)) * 2 ^ d := Nat.mul_le_mul_right _ hJraw_card
      _ = L * 2 ^ (5 * d) := by rw [mul_assoc, hpow]
      _ ≤ L ^ 2 * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hLle
  let p1 := πA1.addRight Fsink
  let p2 := πJ.addRight (T_A + Fsink)
  let p3 := πF.symm.addRight (T_A + Jjunk)
  let p4 := πB1.symm.addRight Jjunk
  have hl12 : p1.finish = p2.start := by
    rw [RevResDeriv.finish_addRight, RevResDeriv.start_addRight, hA_split, hsJ]
    abel
  have hl23 : (p1.trans p2 hl12).finish = p3.start := by
    rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight,
      RevResDeriv.start_symm, hfJ, hfF]
    abel
  have hl34 : ((p1.trans p2 hl12).trans p3 hl23).finish = p4.start := by
    rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight,
      RevResDeriv.start_symm, RevResDeriv.finish_symm, hsF, hB_split]
    abel
  let πstep := ((p1.trans p2 hl12).trans p3 hl23).trans p4 hl34
  have hTA_w : ∀ C ∈ T_A, C.card ≤ 5 * d := fun C hC => by
    have hmem : C ∈ πA1.finish := by rw [hA_split]; exact Multiset.mem_add.mpr (Or.inl hC)
    exact le_trans (πA1.card_le_width (List.getLast_mem πA1.nonempty) hmem) (by omega)
  have hpow_le : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b hab =>
    Nat.pow_le_pow_right (by decide) hab
  have hpow24 : 2 ^ (2 * d) * 2 ^ (2 * d) = 2 ^ (4 * d) := by rw [← pow_add]; congr 1; omega
  have hpow45 : 2 ^ (4 * d) * 2 ^ d = 2 ^ (5 * d) := by rw [← pow_add]; congr 1; omega
  have h1pow : 1 ≤ 2 ^ (5 * d) := Nat.one_le_pow _ _ (by decide)
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL12 : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
  refine ⟨Fsink, Jjunk, πstep, hFsink_spec, hJjunk_spec, hFsink_card, hJjunk_card,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [RevResDeriv.start_trans, RevResDeriv.start_trans, RevResDeriv.start_trans,
      RevResDeriv.start_addRight, hsA1, hM_act_fst]
  · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.finish_symm,
      hsB1, hM_pred_fst]
  · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
      · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
        · exact RevResDeriv.width_addRight_le πA1 Fsink (5 * d) (by omega)
            (fun C hC => (hFsink_spec C hC).2.1)
        · refine RevResDeriv.width_addRight_le πJ _ (5 * d) (by omega) fun C hC => ?_
          rcases Multiset.mem_add.mp hC with h1 | h2
          · exact hTA_w C h1
          · exact (hFsink_spec C h2).2.1
      · refine RevResDeriv.width_addRight_le πF.symm _ (5 * d)
          ((RevResDeriv.width_symm _).le.trans (by omega)) fun C hC => ?_
        rcases Multiset.mem_add.mp hC with h1 | h2
        · exact hTA_w C h1
        · exact (hJjunk_spec C h2).2.1
    · exact RevResDeriv.width_addRight_le πB1.symm Jjunk (5 * d)
        ((RevResDeriv.width_symm _).le.trans (by omega)) (fun C hC => (hJjunk_spec C hC).2.1)
  · rw [RevResDeriv.length_trans, RevResDeriv.length_trans, RevResDeriv.length_trans]
    have hlen1 : p1.configs.length ≤ 1 + L * 2 ^ (4 * d) := by
      have : p1.configs.length = πA1.configs.length := List.length_map _
      rw [this]
      calc πA1.configs.length ≤ 1 + M_act.card * 2 ^ (2 * d) := hlA1
        _ ≤ 1 + (L * 2 ^ (2 * d)) * 2 ^ (2 * d) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hM_act_card) 1
        _ = 1 + L * 2 ^ (4 * d) := by rw [mul_assoc, hpow24]
    have hlen2 : p2.configs.length ≤ 1 + L * 2 ^ (5 * d) := by
      have : p2.configs.length = πJ.configs.length := List.length_map _
      rw [this]
      calc πJ.configs.length ≤ 1 + J_raw.card * 2 ^ d := hlJ
        _ ≤ 1 + (L * 2 ^ (4 * d)) * 2 ^ d :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hJraw_card) 1
        _ = 1 + L * 2 ^ (5 * d) := by rw [mul_assoc, hpow45]
    have hlen3 : p3.configs.length ≤ 1 + L * 2 ^ (5 * d) := by
      have : p3.configs.length = πF.configs.length := by
        simp [p3, RevResDeriv.addRight_configs, RevResDeriv.symm_configs]
      rw [this]
      calc πF.configs.length ≤ 1 + F_raw.card * 2 ^ d := hlF
        _ ≤ 1 + (L * 2 ^ (4 * d)) * 2 ^ d :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hFraw_card) 1
        _ = 1 + L * 2 ^ (5 * d) := by rw [mul_assoc, hpow45]
    have hlen4 : p4.configs.length ≤ 1 + L * 2 ^ (4 * d) := by
      have : p4.configs.length = πB1.configs.length := by
        simp [p4, RevResDeriv.addRight_configs, RevResDeriv.symm_configs]
      rw [this]
      calc πB1.configs.length ≤ 1 + M_pred.card * 2 ^ (2 * d) := hlB1
        _ ≤ 1 + (L * 2 ^ (2 * d)) * 2 ^ (2 * d) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hM_pred_card) 1
        _ = 1 + L * 2 ^ (4 * d) := by rw [mul_assoc, hpow24]
    have h4le5 : L * 2 ^ (4 * d) ≤ L ^ 2 * 2 ^ (5 * d) :=
      Nat.mul_le_mul hL2 (hpow_le (4 * d) (5 * d) (by omega))
    have h5le5 : L * 2 ^ (5 * d) ≤ L ^ 2 * 2 ^ (5 * d) := Nat.mul_le_mul_right _ hL2
    have h6 : 6 * L ^ 2 * 2 ^ (5 * d) = 6 * (L ^ 2 * 2 ^ (5 * d)) := by ring
    omega
  · intro M hM
    have h4le5 : 2 ^ (4 * d) ≤ 2 ^ (5 * d) := hpow_le (4 * d) (5 * d) (by omega)
    have h2le5 : 2 ^ (2 * d) ≤ 2 ^ (5 * d) := hpow_le (2 * d) (5 * d) (by omega)
    have h1le5 : 2 ^ d ≤ 2 ^ (5 * d) := hpow_le d (5 * d) (by omega)
    have hLsq_le : L ^ 2 * 2 ^ (5 * d) ≤ (L + 1) ^ 2 * 2 ^ (5 * d) :=
      Nat.mul_le_mul_right _ (by omega)
    have hL1_le : (L + 1) * 2 ^ (5 * d) ≤ (L + 1) ^ 2 * 2 ^ (5 * d) :=
      Nat.mul_le_mul_right _ (by omega)
    have hL_le : L * 2 ^ (5 * d) ≤ (L + 1) ^ 2 * 2 ^ (5 * d) :=
      Nat.mul_le_mul_right _ (by omega)
    have h1_le : 2 ^ (5 * d) ≤ (L + 1) ^ 2 * 2 ^ (5 * d) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hF_le : Fsink.card ≤ (L + 1) ^ 2 * 2 ^ (5 * d) := le_trans hFsink_card hLsq_le
    have hJ_le : Jjunk.card ≤ (L + 1) ^ 2 * 2 ^ (5 * d) := le_trans hJjunk_card hLsq_le
    have hT_le : T_A.card ≤ (L + 1) ^ 2 * 2 ^ (5 * d) :=
      le_trans hT_card (le_trans (Nat.mul_le_mul_left _ h4le5) hL_le)
    have hcard_p1 : ∀ K ∈ p1.configs, K.card ≤ 4 * (L + 1) ^ 2 * 2 ^ (5 * d) := fun K hK => by
      rcases List.mem_map.mp hK with ⟨M₀, hM₀, rfl⟩
      rw [Multiset.card_add]
      have h1 : M₀.card ≤ (L * 2 ^ (2 * d) + 1) * 2 ^ (2 * d) :=
        le_trans (hcA1 M₀ hM₀) (Nat.mul_le_mul_right _ (Nat.add_le_add_right hM_act_card 1))
      have h1' : M₀.card ≤ L * 2 ^ (4 * d) + 2 ^ (2 * d) := by
        rw [add_mul, one_mul, mul_assoc, hpow24] at h1; exact h1
      have h1'' : L * 2 ^ (4 * d) ≤ L * 2 ^ (5 * d) := Nat.mul_le_mul_left _ h4le5
      have hmul4 : 4 * (L + 1) ^ 2 * 2 ^ (5 * d) = 4 * ((L + 1) ^ 2 * 2 ^ (5 * d)) := by ring
      omega
    have hcard_p2 : ∀ K ∈ p2.configs, K.card ≤ 4 * (L + 1) ^ 2 * 2 ^ (5 * d) := fun K hK => by
      rcases List.mem_map.mp hK with ⟨M₀, hM₀, rfl⟩
      rw [Multiset.card_add, Multiset.card_add]
      have h1 : M₀.card ≤ (L * 2 ^ (4 * d) + 1) * 2 ^ d :=
        le_trans (hcJ M₀ hM₀) (Nat.mul_le_mul_right _ (Nat.add_le_add_right hJraw_card 1))
      have h1' : M₀.card ≤ L * 2 ^ (5 * d) + 2 ^ d := by
        rw [add_mul, one_mul, mul_assoc, hpow45] at h1; exact h1
      have hmul4 : 4 * (L + 1) ^ 2 * 2 ^ (5 * d) = 4 * ((L + 1) ^ 2 * 2 ^ (5 * d)) := by ring
      omega
    have hcard_p3 : ∀ K ∈ p3.configs, K.card ≤ 4 * (L + 1) ^ 2 * 2 ^ (5 * d) := fun K hK => by
      rcases List.mem_map.mp hK with ⟨M₀, hM₀, rfl⟩
      rw [Multiset.card_add, Multiset.card_add]
      have h1 : M₀.card ≤ (L * 2 ^ (4 * d) + 1) * 2 ^ d :=
        le_trans (hcF M₀ (List.mem_reverse.mp hM₀))
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hFraw_card 1))
      have h1' : M₀.card ≤ L * 2 ^ (5 * d) + 2 ^ d := by
        rw [add_mul, one_mul, mul_assoc, hpow45] at h1; exact h1
      have hmul4 : 4 * (L + 1) ^ 2 * 2 ^ (5 * d) = 4 * ((L + 1) ^ 2 * 2 ^ (5 * d)) := by ring
      omega
    have hcard_p4 : ∀ K ∈ p4.configs, K.card ≤ 4 * (L + 1) ^ 2 * 2 ^ (5 * d) := fun K hK => by
      rcases List.mem_map.mp hK with ⟨M₀, hM₀, rfl⟩
      rw [Multiset.card_add]
      have h1 : M₀.card ≤ (L * 2 ^ (2 * d) + 1) * 2 ^ (2 * d) :=
        le_trans (hcB1 M₀ (List.mem_reverse.mp hM₀))
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right hM_pred_card 1))
      have h1' : M₀.card ≤ L * 2 ^ (4 * d) + 2 ^ (2 * d) := by
        rw [add_mul, one_mul, mul_assoc, hpow24] at h1; exact h1
      have h1'' : L * 2 ^ (4 * d) ≤ L * 2 ^ (5 * d) := Nat.mul_le_mul_left _ h4le5
      have hmul4 : 4 * (L + 1) ^ 2 * 2 ^ (5 * d) = 4 * ((L + 1) ^ 2 * 2 ^ (5 * d)) := by ring
      omega
    rcases List.mem_append.mp hM with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hcard_p1 M h1
        · exact hcard_p2 M (List.mem_of_mem_tail h2)
      · exact hcard_p3 M (List.mem_of_mem_tail h3)
    · exact hcard_p4 M (List.mem_of_mem_tail h4)

/-- **Step D**: At row `zL = 0`, combine `gridLayerI F zL` with inactive-root weakenings `Wroot`
to derive `∅ ::ₘ Jrow0`, where `Jrow0` consists of weakenings of `φ` when `isEoPL = true`. -/
public theorem gridLayerI_row0 {V : Type*} [DecidableEq V] {φ : CNF V}
    {hunsat : ¬ φ.Satisfiable} {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) :
    let zL : Fin L := ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩
    ∃ (Wroot Jrow0 : Multiset (RevClause V)) (π0 : RevResDeriv V),
      (∀ D ∈ Wroot, D.IsNonTaut ∧ D.card ≤ 3 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D) ∧
      (∀ D ∈ Jrow0, D.IsNonTaut ∧ D.card ≤ 3 * d ∧
        (isEoPL = true → ∃ c ∈ φ, c.toFinset ⊆ D)) ∧
      Wroot.card ≤ 2 ^ (3 * d) ∧
      Jrow0.card ≤ L * 2 ^ (3 * d) ∧
      π0.start = gridLayerI F zL + Wroot ∧
      π0.finish = (∅ : RevClause V) ::ₘ Jrow0 ∧
      π0.width ≤ 3 * d ∧
      π0.configs.length ≤ 2 * (L + 1) * 2 ^ (3 * d) + 4 ∧
      (∀ M ∈ π0.configs, M.card ≤ 3 * (L + 1) * 2 ^ (3 * d)) := by
  intro zL
  let act0 (j : Fin L) : DecisionTree V Bool := gridActTree F zL j
  have hact0_depth : ∀ j : Fin L, (act0 j).depth ≤ 2 * d := fun j =>
    depth_gridActTree_le F hd zL j
  have heval_act0 : ∀ (j : Fin L) (x : V → Bool),
      (act0 j).eval x = true ↔ gridActive (gridPtrEval F x) (zL, j) := fun j x =>
    eval_gridActTree F zL j x
  have hlayer0_eq : gridLayerI F zL =
      ∑ j : Fin L, ((dtPrunePairs ∅ (act0 j)).filter fun p => p.2 = true).map Prod.fst :=
    gridLayerI_eq_sum_actTree F zL
  let I00 : Multiset (RevClause V) :=
    ((dtPrunePairs ∅ (act0 zL)).filter fun p => p.2 = true).map Prod.fst
  let M_other : Multiset (RevClause V × Fin L) :=
    ∑ j ∈ Finset.univ.erase zL,
      ((dtPrunePairs ∅ (act0 j)).filter fun p => p.2 = true).map fun p => (p.1, j)
  have hsplit0 : gridLayerI F zL = I00 + M_other.map Prod.fst := by
    rw [hlayer0_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ zL)]
    dsimp only [I00, M_other]
    rw [multiset_map_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [Multiset.map_map]; rfl
  let M_inact0 : Multiset (RevClause V × Unit) :=
    ((dtPrunePairs ∅ (act0 zL)).filter fun p => p.2 = false).map fun p => (p.1, ())
  have hact0_split : (dtPrunePairs ∅ (act0 zL)).map Prod.fst = I00 + M_inact0.map Prod.fst := by
    have hgen : ∀ (K : Multiset (RevClause V × Bool)),
        K.map Prod.fst =
          (K.filter fun p => p.2 = true).map Prod.fst +
          ((K.filter fun p => p.2 = false).map fun p => (p.1, ())).map Prod.fst := by
      intro K; induction K using Multiset.induction_on with
      | empty => simp
      | cons p r ih =>
        rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
        cases hp : p.2 <;> simp [ih]
    exact hgen _
  obtain ⟨πroot, hsRoot, hfRoot, hwRoot, hlRoot, hcRoot⟩ := lemma_dt_resolution_prune ∅ (act0 zL)
  obtain ⟨πWr, hsWr, hfWr, hwWr, hlWr, hcWr⟩ :=
    revRes_expand_multiset M_inact0 (fun _ => F.sol (zL, zL)) (2 * d) d
      (fun p hp => by
        rcases Multiset.mem_map.mp hp with ⟨q, hq, rfl⟩
        have h1 := dtPrunePairs_width_le ∅ (act0 zL) (Multiset.mem_filter.mp hq).1
        have h2 := hact0_depth zL
        simp only [Finset.card_empty, zero_add] at h1
        dsimp only; omega)
      (fun _ _ => hd.2.2 _)
  obtain ⟨πJr, hsJr, hfJr, hwJr, hlJr, hcJr⟩ :=
    revRes_expand_multiset M_other (fun j => F.sol (zL, j)) (2 * d) d
      (fun p hp => by
        rcases mem_finset_sum_multiset.mp hp with ⟨j, _, hj⟩
        rcases Multiset.mem_map.mp hj with ⟨q, hq, rfl⟩
        have h1 := dtPrunePairs_width_le ∅ (act0 j) (Multiset.mem_filter.mp hq).1
        have h2 := hact0_depth j
        simp only [Finset.card_empty, zero_add] at h1
        dsimp only; omega)
      (fun p _ => hd.2.2 _)
  let Wroot := (M_inact0.bind fun p => dtPrunePairs p.1 (F.sol (zL, zL))).map Prod.fst
  let Jrow0 := (M_other.bind fun p => dtPrunePairs p.1 (F.sol (zL, p.2))).map Prod.fst
  have hMinact_card : M_inact0.card ≤ 2 ^ (2 * d) := by
    dsimp only [M_inact0]; rw [Multiset.card_map]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
      (le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hact0_depth zL)))
  have hMother_card : M_other.card ≤ L * 2 ^ (2 * d) := by
    dsimp only [M_other]; rw [Multiset.card_sum]
    calc ∑ j ∈ Finset.univ.erase zL, (((dtPrunePairs ∅ (act0 j)).filter fun p => p.2 = true).map
            fun p => (p.1, j)).card
        ≤ ∑ _j ∈ Finset.univ.erase zL, 2 ^ (2 * d) := Finset.sum_le_sum fun j _ => by
          rw [Multiset.card_map]
          exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
            (le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hact0_depth j)))
      _ ≤ L * 2 ^ (2 * d) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) (by simp))
  have hI00_card : I00.card ≤ 2 ^ (2 * d) := by
    dsimp only [I00]; rw [Multiset.card_map]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _))
      (le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hact0_depth zL)))
  have hpow23 : 2 ^ (2 * d) * 2 ^ d = 2 ^ (3 * d) := by rw [← pow_add]; congr 1; omega
  have hWroot_card : Wroot.card ≤ 2 ^ (3 * d) := by
    dsimp only [Wroot]; rw [Multiset.card_map, Multiset.card_bind]
    calc _ ≤ M_inact0.card * 2 ^ d := multiset_map_sum_le_card_mul _ _ _ fun p _ =>
          le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hd.2.2 _))
      _ ≤ 2 ^ (2 * d) * 2 ^ d := Nat.mul_le_mul_right _ hMinact_card
      _ = 2 ^ (3 * d) := hpow23
  have hJrow0_card : Jrow0.card ≤ L * 2 ^ (3 * d) := by
    dsimp only [Jrow0]; rw [Multiset.card_map, Multiset.card_bind]
    calc _ ≤ M_other.card * 2 ^ d := multiset_map_sum_le_card_mul _ _ _ fun p _ =>
          le_trans (dtPrunePairs_card_le _ _) (Nat.pow_le_pow_right (by decide) (hd.2.2 _))
      _ ≤ (L * 2 ^ (2 * d)) * 2 ^ d := Nat.mul_le_mul_right _ hMother_card
      _ = L * 2 ^ (3 * d) := by rw [mul_assoc, hpow23]
  have hWroot_spec : ∀ D ∈ Wroot, D.IsNonTaut ∧ D.card ≤ 3 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D := by
    intro D hD
    rcases Multiset.mem_map.mp hD with ⟨⟨E, idx⟩, hmem, rfl⟩
    rcases Multiset.mem_bind.mp hmem with ⟨⟨C0, _⟩, hC0, hE⟩
    rcases Multiset.mem_map.mp hC0 with ⟨⟨C0', b⟩, hCb, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    rcases Multiset.mem_filter.mp hCb with ⟨hCp, hbf⟩
    have hCnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (act0 zL) hCp
    have hCw := dtPrunePairs_width_le ∅ (act0 zL) hCp
    have hEw := dtPrunePairs_width_le C0' (F.sol (zL, zL)) hE
    have hwk := gridLayerI_sol_weak F C0' (zL, zL) hCnt (fun x hCf => by
      have hev := (dtPrunePairs_eval_eq ∅ (act0 zL) hCp hCf).trans hbf
      have hnotact : ¬ gridActive (gridPtrEval F x) (zL, zL) := fun hact =>
        Bool.false_ne_true (hev.symm.trans ((heval_act0 zL x).mpr hact))
      have hsopl : soplRel (gridPtrEval F x) (zL, zL) := Or.inl ⟨rfl, rfl, hnotact⟩
      cases isEoPL
      · exact hsopl
      · exact Or.inl hsopl) (Multiset.mem_map.mpr ⟨(E, idx), hE, rfl⟩)
    have h1 := hact0_depth zL; have h2 := hd.2.2 (zL, zL)
    simp only [Finset.card_empty, zero_add] at hCw hEw
    refine ⟨hwk.1, ?_, hwk.2⟩
    change E.card ≤ 3 * d; omega
  have hJrow0_spec : ∀ D ∈ Jrow0, D.IsNonTaut ∧ D.card ≤ 3 * d ∧
      (isEoPL = true → ∃ c ∈ φ, c.toFinset ⊆ D) := by
    intro D hD
    rcases Multiset.mem_map.mp hD with ⟨⟨E, idx⟩, hmem, rfl⟩
    rcases Multiset.mem_bind.mp hmem with ⟨⟨C0, j⟩, hCj, hE⟩
    rcases mem_finset_sum_multiset.mp hCj with ⟨j', hj'ne, hj'⟩
    rcases Multiset.mem_map.mp hj' with ⟨⟨C0', b⟩, hCb, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hC_eq, hj_eq⟩
    subst hC_eq; subst j'
    rcases Multiset.mem_filter.mp hCb with ⟨hCp, hbt⟩
    have hCnt := dtPrunePairs_isNonTaut RevClause.isNonTaut_empty (act0 j) hCp
    have hEnt := dtPrunePairs_isNonTaut hCnt (F.sol (zL, j)) hE
    have hCw := dtPrunePairs_width_le ∅ (act0 j) hCp
    have hEw := dtPrunePairs_width_le C0' (F.sol (zL, j)) hE
    have h1 := hact0_depth j; have h2 := hd.2.2 (zL, j)
    simp only [Finset.card_empty, zero_add] at hCw hEw
    refine ⟨hEnt, ?_, fun his => ?_⟩
    · change E.card ≤ 3 * d; omega
    have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj'ne).1 (Fin.ext h)
    have hwk := gridLayerI_sol_weak F C0' (zL, j) hCnt (fun x hCf => by
      simp only [his, ↓reduceIte]
      have hev := (dtPrunePairs_eval_eq ∅ (act0 j) hCp hCf).trans hbt
      have hact : gridActive (gridPtrEval F x) (zL, j) := (heval_act0 j x).mp hev
      have hnopred : ¬ gridHasPred (gridPtrEval F x) (zL, j) := by
        rintro ⟨hpos, _⟩; simp [zL] at hpos
      exact Or.inr ⟨Or.inr hj0, hact, hnopred⟩) (Multiset.mem_map.mpr ⟨(E, idx), hE, rfl⟩)
    exact hwk.2
  let q1 := πWr.symm.addRight (I00 + M_other.map Prod.fst)
  let q2 := πroot.addRight (M_other.map Prod.fst)
  let q3 := πJr.addRight {(∅ : RevClause V)}
  have hlq12 : q1.finish = q2.start := by
    rw [RevResDeriv.finish_addRight, RevResDeriv.finish_symm, RevResDeriv.start_addRight,
      hsWr, hsRoot, hact0_split]; abel
  have hlq23 : (q1.trans q2 hlq12).finish = q3.start := by
    rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight,
      hfRoot, hsJr]; abel
  let π0 := (q1.trans q2 hlq12).trans q3 hlq23
  have h2le3 : 2 ^ (2 * d) ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1le3 : 2 ^ d ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1pow : 1 ≤ 2 ^ (3 * d) := Nat.one_le_pow _ _ (by decide)
  refine ⟨Wroot, Jrow0, π0, hWroot_spec, hJrow0_spec, hWroot_card, hJrow0_card,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [RevResDeriv.start_trans, RevResDeriv.start_trans, RevResDeriv.start_addRight,
      RevResDeriv.start_symm, hfWr, hsplit0]; abel
  · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfJr]; simp [Jrow0, add_comm]
  · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
      · refine RevResDeriv.width_addRight_le πWr.symm _ (3 * d)
          ((RevResDeriv.width_symm _).le.trans (by omega)) fun C hC => ?_
        have hmem : C ∈ gridLayerI F zL := by rw [hsplit0]; exact hC
        exact le_trans (gridLayerI_isNonTaut_width F hd zL hmem).2 (by omega)
      · refine RevResDeriv.width_addRight_le πroot _ (3 * d)
          (le_trans hwRoot (by have := hact0_depth zL; simp; omega)) fun C hC => ?_
        have hmem : C ∈ gridLayerI F zL := by rw [hsplit0]; exact Multiset.mem_add.mpr (Or.inr hC)
        exact le_trans (gridLayerI_isNonTaut_width F hd zL hmem).2 (by omega)
    · refine RevResDeriv.width_addRight_le πJr _ (3 * d) (by omega) fun C hC => ?_
      simp only [Multiset.mem_singleton] at hC; subst hC; simp
  · rw [RevResDeriv.length_trans, RevResDeriv.length_trans]
    have h1 : q1.configs.length ≤ 1 + 2 ^ (3 * d) := by
      have : q1.configs.length = πWr.configs.length := by
        simp [q1, RevResDeriv.addRight_configs, RevResDeriv.symm_configs]
      rw [this]
      calc πWr.configs.length ≤ 1 + M_inact0.card * 2 ^ d := hlWr
        _ ≤ 1 + 2 ^ (2 * d) * 2 ^ d := Nat.add_le_add_left (Nat.mul_le_mul_right _ hMinact_card) 1
        _ = 1 + 2 ^ (3 * d) := by rw [hpow23]
    have h2 : q2.configs.length ≤ 2 ^ (2 * d) := by
      have : q2.configs.length = πroot.configs.length := List.length_map _
      rw [this]
      exact le_trans hlRoot (Nat.pow_le_pow_right (by decide) (hact0_depth zL))
    have h3 : q3.configs.length ≤ 1 + L * 2 ^ (3 * d) := by
      have : q3.configs.length = πJr.configs.length := List.length_map _
      rw [this]
      calc πJr.configs.length ≤ 1 + M_other.card * 2 ^ d := hlJr
        _ ≤ 1 + (L * 2 ^ (2 * d)) * 2 ^ d :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hMother_card) 1
        _ = 1 + L * 2 ^ (3 * d) := by rw [mul_assoc, hpow23]
    have hmul2 : 2 * (L + 1) * 2 ^ (3 * d) = 2 * (L * 2 ^ (3 * d)) + 2 * 2 ^ (3 * d) := by ring
    omega
  · intro M hM
    have hMother3 : M_other.card ≤ L * 2 ^ (3 * d) :=
      le_trans hMother_card (Nat.mul_le_mul_left L h2le3)
    have hmul3 : 3 * (L + 1) * 2 ^ (3 * d) = 3 * (L * 2 ^ (3 * d)) + 3 * 2 ^ (3 * d) := by ring
    have hMmap : (M_other.map Prod.fst).card = M_other.card := Multiset.card_map _ _
    rcases List.mem_append.mp hM with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨M₀, hM₀, rfl⟩
        rw [Multiset.card_add, Multiset.card_add, hMmap]
        have h0 : M₀.card ≤ (2 ^ (2 * d) + 1) * 2 ^ d :=
          le_trans (hcWr M₀ (List.mem_reverse.mp hM₀))
            (Nat.mul_le_mul_right _ (Nat.add_le_add_right hMinact_card 1))
        rw [add_mul, one_mul, hpow23] at h0
        omega
      · rcases List.mem_map.mp (List.mem_of_mem_tail h2) with ⟨M₀, hM₀, rfl⟩
        rw [Multiset.card_add, hMmap]
        have h0 : M₀.card ≤ 2 ^ (2 * d) :=
          le_trans (hcRoot M₀ hM₀) (Nat.pow_le_pow_right (by decide) (hact0_depth zL))
        omega
    · rcases List.mem_map.mp (List.mem_of_mem_tail h3) with ⟨M₀, hM₀, rfl⟩
      rw [Multiset.card_add, Multiset.card_singleton]
      have h0 : M₀.card ≤ (L * 2 ^ (2 * d) + 1) * 2 ^ d :=
        le_trans (hcJr M₀ hM₀) (Nat.mul_le_mul_right _ (Nat.add_le_add_right hMother_card 1))
      rw [add_mul, one_mul, mul_assoc, hpow23] at h0
      omega

end

end Papers.arxiv_2205_02168
