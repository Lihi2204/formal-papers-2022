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

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.NormalForm
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Separations in Proof Complexity and TFNP

This module defines the core objects used throughout the formalization of Göös et al.
("Separations in Proof Complexity and TFNP", `arXiv:2205.02168`):

- Total query search problems, CNF search problems `S(F)`, CNF encodings from decision-tree
  verifiers, decision-tree formulations (`Formulation`), and decision-tree complexity classes
  (`TFNP^{dt}`, `FP^{dt}`, `PLS^{dt}`, `PPAD^{dt}`, `PPADS^{dt}`, `PPA^{dt}`, `PPP^{dt}`,
  `SOPL^{dt}`, `EOPL^{dt}`, `UEOPL^{dt}`).
- Binary encoding helpers and the search problem zoo (`Pigeon`, `SoL`, `EoL`, `Lonely`, `SoD`,
  `SoPL`, `EoPL`, `UEoPL`) together with explicit CNF encodings.
- Propositional proof systems: Resolution (`Res`), Nullstellensatz (`F-NS`),
  `ε`-approximate Nullstellensatz (`ε-NS`), multilinear polynomials and unary Nullstellensatz
  (`uNS`), real and unary Sherali–Adams (`SA`, `uSA`), Reversible Resolution (`RevRes`, `RevResT`),
  and MaxSAT Resolution (`MaxRes`, `MaxResW`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Binary encoding helpers -/

/-- The `k`-bit binary encoding of a natural number `v`. -/
@[expose] public def bitOfNat (k v : ℕ) (t : Fin k) : Bool :=
  v.testBit t.val

public theorem bitOfNat_apply (k v : ℕ) (t : Fin k) :
    bitOfNat k v t = v.testBit t.val := rfl

/-- Decode a `k`-bit string into a natural number in `[0, 2^k)`. -/
@[expose] public def decodeNat {k : ℕ} (b : Fin k → Bool) : ℕ :=
  ∑ t : Fin k, if b t then 2 ^ t.val else 0

public theorem decodeNat_eq_sum {k : ℕ} (b : Fin k → Bool) :
    decodeNat b = ∑ t : Fin k, if b t then 2 ^ t.val else 0 := rfl

public theorem decodeNat_lt {k : ℕ} (b : Fin k → Bool) : decodeNat b < 2 ^ k := by
  induction k with
  | zero => simp [decodeNat]
  | succ k ih =>
    unfold decodeNat
    rw [Fin.sum_univ_castSucc]
    have hlt : decodeNat (fun t : Fin k => b t.castSucc) < 2 ^ k := ih _
    unfold decodeNat at hlt
    dsimp only at hlt
    simp only [Fin.val_castSucc, Fin.val_last]
    split_ifs <;> omega

public theorem decodeNat_bitOfNat {k v : ℕ} (hv : v < 2 ^ k) :
    decodeNat (bitOfNat k v) = v := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hv
    simp [decodeNat, hv]
  | succ k ih =>
    unfold decodeNat
    rw [Fin.sum_univ_succ]
    have hdiv : v / 2 < 2 ^ k := by omega
    have hrec := ih hdiv
    unfold decodeNat at hrec
    have hsum :
        (∑ x : Fin k, if bitOfNat (k + 1) v x.succ = true then 2 ^ (x.succ : ℕ) else 0) =
          2 * ∑ x : Fin k, if bitOfNat k (v / 2) x = true then 2 ^ (x : ℕ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hb : bitOfNat (k + 1) v x.succ = bitOfNat k (v / 2) x := by
        simp [bitOfNat, Fin.val_succ, Nat.testBit_add_one]
      rw [hb, Fin.val_succ]
      split_ifs <;> ring
    rw [hsum, hrec]
    simp only [Fin.val_zero, pow_zero, bitOfNat, Nat.testBit_zero, decide_eq_true_eq]
    split_ifs <;> omega

public theorem testBit_decodeNat {k : ℕ} (b : Fin k → Bool) (t : Fin k) :
    (decodeNat b).testBit t.val = b t := by
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    unfold decodeNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    set rest := ∑ x : Fin k, if b x.succ then 2 ^ x.val else 0
    have hmul :
        (∑ x : Fin k, if b x.succ then 2 ^ (x.val + 1) else 0) = 2 * rest := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [hmul]
    refine Fin.cases ?_ ?_ t
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases h0 : b 0 <;> simp [Nat.add_mod]
    · intro j
      simp only [Fin.val_succ, Nat.testBit_add_one]
      have hdiv : ((if b 0 = true then 1 else 0) + 2 * rest) / 2 = rest := by
        cases b 0
        · simp
        · simp; omega
      rw [hdiv]
      exact ih (fun x => b x.succ) j

public theorem bitOfNat_decodeNat {k : ℕ} (b : Fin k → Bool) :
    bitOfNat k (decodeNat b) = b := by
  funext t
  exact testBit_decodeNat b t

public theorem decodeNat_eq_iff {k : ℕ} (b : Fin k → Bool) {v : ℕ} (hv : v < 2 ^ k) :
    decodeNat b = v ↔ b = bitOfNat k v := by
  constructor
  · intro h
    rw [← h, bitOfNat_decodeNat]
  · intro h
    rw [h, decodeNat_bitOfNat hv]

/-- Decode a `k`-bit string into `Option (Fin n)`: `0` and out-of-range values map to `none`,
while `v ∈ {1, ..., n}` maps to `some ⟨v - 1, _⟩`. -/
@[expose] public def decodeOpt (n : ℕ) {k : ℕ} (b : Fin k → Bool) : Option (Fin n) :=
  let v := decodeNat b
  if h : 0 < v ∧ v ≤ n then some ⟨v - 1, by omega⟩ else none

public theorem decodeOpt_eq_dite (n : ℕ) {k : ℕ} (b : Fin k → Bool) :
    decodeOpt n b =
      if h : 0 < decodeNat b ∧ decodeNat b ≤ n then some ⟨decodeNat b - 1, by omega⟩
      else none := rfl

/-- Encode `Option (Fin n)` into a `k`-bit string: `none ↦ 0^k`, `some j ↦ j + 1`. -/
@[expose] public def encodeOpt (n k : ℕ) : Option (Fin n) → (Fin k → Bool)
  | none => fun _ => false
  | some j => bitOfNat k (j.val + 1)

public theorem decodeOpt_encodeOpt {n k : ℕ} (hk : n < 2 ^ k) (o : Option (Fin n)) :
    decodeOpt n (encodeOpt n k o) = o := by
  cases o with
  | none =>
    simp [decodeOpt, encodeOpt, decodeNat]
  | some j =>
    have hj : j.val + 1 < 2 ^ k := by omega
    simp only [decodeOpt, encodeOpt, decodeNat_bitOfNat hj]
    have hcond : 0 < j.val + 1 ∧ j.val + 1 ≤ n := ⟨Nat.succ_pos _, j.isLt⟩
    simp [hcond]

public theorem decodeOpt_eq_some_iff {n k : ℕ} (b : Fin k → Bool) (j : Fin n) :
    decodeOpt n b = some j ↔ decodeNat b = j.val + 1 := by
  unfold decodeOpt
  dsimp only
  constructor
  · intro h
    split_ifs at h with hcond
    · injection h with hfin
      have hv := congrArg Fin.val hfin
      dsimp at hv
      omega
  · intro h
    have hcond : 0 < decodeNat b ∧ decodeNat b ≤ n := by omega
    split_ifs
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Decode a `k`-bit string into `Fin m` (`m ≥ 1`), clamping out-of-range values to `0`. -/
@[expose] public def decodeFin (m : ℕ) [NeZero m] {k : ℕ} (b : Fin k → Bool) : Fin m :=
  let v := decodeNat b
  if h : v < m then ⟨v, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩

public theorem decodeFin_eq_dite (m : ℕ) [NeZero m] {k : ℕ} (b : Fin k → Bool) :
    decodeFin m b =
      if h : decodeNat b < m then ⟨decodeNat b, h⟩
      else ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ := rfl

/-- Encode `Fin m` into a `k`-bit string. -/
@[expose] public def encodeFin (k : ℕ) {m : ℕ} (j : Fin m) : Fin k → Bool :=
  bitOfNat k j.val

public theorem decodeFin_encodeFin {m k : ℕ} [NeZero m] (hk : m ≤ 2 ^ k) (j : Fin m) :
    decodeFin m (encodeFin k j) = j := by
  have hj : j.val < 2 ^ k := lt_of_lt_of_le j.isLt hk
  simp [decodeFin, encodeFin, decodeNat_bitOfNat hj, j.isLt]

/-- The clause asserting that the `k`-bit block `var` is NOT equal to `v` in binary. -/
@[expose] public def blockNeClause {V : Type*} {k : ℕ} (var : Fin k → V) (v : ℕ) : Clause V :=
  (List.finRange k).map fun t => (var t, !(v.testBit t.val))

public theorem blockNeClause_eq_map {V : Type*} {k : ℕ} (var : Fin k → V) (v : ℕ) :
    blockNeClause var v = (List.finRange k).map fun t => (var t, !(v.testBit t.val)) := rfl

public theorem eval_blockNeClause_iff {V : Type*} {k : ℕ} (var : Fin k → V) (v : ℕ)
    (x : V → Bool) :
    (blockNeClause var v).eval x = true ↔ (fun t => x (var t)) ≠ bitOfNat k v := by
  rw [Clause.eval_eq_true_iff]
  simp only [blockNeClause, List.mem_map, List.mem_finRange, true_and, ne_eq, funext_iff,
    not_forall, bitOfNat]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    exact ⟨t, by cases h : v.testBit t.val <;> simp_all⟩
  · rintro ⟨t, ht⟩
    exact ⟨(var t, !(v.testBit t.val)), ⟨t, rfl⟩, by cases h : v.testBit t.val <;> simp_all⟩

public theorem length_blockNeClause {V : Type*} {k : ℕ} (var : Fin k → V) (v : ℕ) :
    (blockNeClause var v).length = k := by
  simp [blockNeClause]

/-! ## Total query search problems, `S(F)`, formulations, and `TFNP^{dt}` -/

/-- A total query search problem over Boolean inputs `ι → Bool` with output type `O`. -/
@[ext]
public structure TotalSearchProblem (ι O : Type*) where
  /-- Search relation `(x, o) ∈ R`. -/
  rel : (ι → Bool) → O → Prop
  /-- Every input admits at least one valid solution. -/
  total : ∀ x, ∃ o, rel x o

/-- The canonical search problem `S(F)` associated to an unsatisfiable CNF formula `F`:
given `x`, output an index `i` of a clause falsified by `x`. -/
@[expose] public def searchProblemOfCNF {V : Type*} (φ : CNF V) (hunsat : ¬ φ.Satisfiable) :
    TotalSearchProblem V (Fin φ.length) where
  rel x i := (φ.get i).eval x = false
  total x := by
    by_contra h
    push Not at h
    apply hunsat
    refine ⟨x, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_iff_get.mp hc with ⟨i, rfl⟩
    have hi := h i
    cases hc' : (φ.get i).eval x <;> simp_all

public theorem searchProblemOfCNF_rel {V : Type*} (φ : CNF V) (hunsat : ¬ φ.Satisfiable)
    (x : V → Bool) (i : Fin φ.length) :
    (searchProblemOfCNF φ hunsat).rel x i ↔ (φ.get i).eval x = false := Iff.rfl

/-- Encode a total search problem with decision-tree verifiers `T : O → DecisionTree V Bool`
as a CNF formula `⋀_{o ∈ O} ¬ T_o(x)`. -/
public noncomputable def cnfOfVerifiers {V O : Type*} [DecidableEq V] [Fintype O]
    (T : O → DecisionTree V Bool) : CNF V :=
  Finset.univ.toList.flatMap fun o => ((T o).map (!·)).toCNF

public theorem eval_cnfOfVerifiers_iff {V O : Type*} [DecidableEq V] [Fintype O]
    (T : O → DecisionTree V Bool) (x : V → Bool) :
    (cnfOfVerifiers T).eval x = true ↔ ∀ o : O, (T o).eval x = false := by
  unfold cnfOfVerifiers
  rw [CNF.eval_flatMap_eq_true_iff]
  simp only [Finset.mem_toList, Finset.mem_univ, forall_const, DecisionTree.eval_toCNF,
    DecisionTree.eval_map, Bool.not_eq_true']

public theorem not_satisfiable_cnfOfVerifiers {V O : Type*} [DecidableEq V] [Fintype O]
    {R : TotalSearchProblem V O} {T : O → DecisionTree V Bool}
    (hT : ∀ o x, (T o).eval x = true ↔ R.rel x o) :
    ¬ (cnfOfVerifiers T).Satisfiable := by
  rintro ⟨x, hx⟩
  rw [eval_cnfOfVerifiers_iff] at hx
  rcases R.total x with ⟨o, ho⟩
  have h1 := (hT o x).mpr ho
  have h2 := hx o
  simp_all

public theorem width_cnfOfVerifiers_le {V O : Type*} [DecidableEq V] [Fintype O]
    {T : O → DecisionTree V Bool} {d : ℕ} (hd : ∀ o, (T o).depth ≤ d)
    {c : Clause V} (hc : c ∈ cnfOfVerifiers T) :
    c.length ≤ d := by
  unfold cnfOfVerifiers at hc
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨o, _, hco⟩
  have hle := DecisionTree.length_le_depth_of_mem_toCNF hco
  rw [DecisionTree.depth_map] at hle
  exact le_trans hle (hd o)

/-- A decision-tree formulation (reduction) from `R` to `S`. -/
public structure Formulation {ι κ O O' : Type*}
    (R : TotalSearchProblem ι O) (S : TotalSearchProblem κ O') where
  /-- Decision trees computing each input bit of `S`. -/
  f : κ → DecisionTree ι Bool
  /-- Decision trees mapping each solution of `S` back to a solution of `R`. -/
  g : O' → DecisionTree ι O
  /-- Correctness of the reduction. -/
  correct : ∀ (x : ι → Bool) (o' : O'),
    S.rel (fun j => (f j).eval x) o' → R.rel x ((g o').eval x)

/-- Depth bound predicate for a formulation. -/
@[expose] public def Formulation.HasDepth {ι κ O O' : Type*}
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'}
    (F : Formulation R S) (d : ℕ) : Prop :=
  (∀ j, (F.f j).depth ≤ d) ∧ (∀ o', (F.g o').depth ≤ d)

/-- Exact depth of a formulation with finite target input and output types. -/
public def Formulation.depth {ι κ O O' : Type*} [Fintype κ] [Fintype O']
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'}
    (F : Formulation R S) : ℕ :=
  max (Finset.univ.sup fun j => (F.f j).depth) (Finset.univ.sup fun o' => (F.g o').depth)

public theorem Formulation.depth_le_iff {ι κ O O' : Type*} [Fintype κ] [Fintype O']
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'}
    (F : Formulation R S) {d : ℕ} :
    F.depth ≤ d ↔ F.HasDepth d := by
  simp [Formulation.depth, Formulation.HasDepth, Finset.sup_le_iff]

/-- Complexity `⌈log₂ m⌉ + depth` of a formulation. -/
@[expose] public def Formulation.complexity {ι κ O O' : Type*} [Fintype κ] [Fintype O']
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'}
    (F : Formulation R S) : ℕ :=
  Nat.clog 2 (Fintype.card κ) + F.depth

public theorem Formulation.complexity_eq_add_depth {ι κ O O' : Type*} [Fintype κ] [Fintype O']
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'}
    (F : Formulation R S) :
    F.complexity = Nat.clog 2 (Fintype.card κ) + F.depth := rfl

/-- Identity formulation of depth `1`. -/
public def Formulation.id {ι O : Type*} (R : TotalSearchProblem ι O) : Formulation R R where
  f j := DecisionTree.node j (DecisionTree.leaf false) (DecisionTree.leaf true)
  g o := DecisionTree.leaf o
  correct x o ho := by
    have hfun : (fun j => (DecisionTree.node j (DecisionTree.leaf false)
        (DecisionTree.leaf true)).eval x) = x := by
      funext j
      simp only [DecisionTree.eval_node, DecisionTree.eval_leaf]
      cases x j <;> rfl
    simpa [hfun] using ho

/-- Composition of two decision-tree formulations. -/
public def Formulation.comp {ι κ μ O O' O'' : Type*}
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'} {T : TotalSearchProblem μ O''}
    (F₁ : Formulation R S) (F₂ : Formulation S T) : Formulation R T where
  f k := (F₂.f k).substitute F₁.f
  g o'' := ((F₂.g o'').substitute F₁.f).bind F₁.g
  correct x o'' ho'' := by
    simp only [DecisionTree.eval_bind, DecisionTree.eval_substitute]
    apply F₁.correct x
    apply F₂.correct (fun j => (F₁.f j).eval x) o''
    simpa [DecisionTree.eval_substitute] using ho''

private theorem depth_substitute_le_mul {ι κ β : Type*}
    (t : DecisionTree ι β) (s : ι → DecisionTree κ Bool) {d : ℕ}
    (hs : ∀ i, (s i).depth ≤ d) :
    (t.substitute s).depth ≤ t.depth * d := by
  induction t with
  | leaf b =>
    simp [DecisionTree.substitute_leaf, DecisionTree.depth_leaf]
  | node i l r ihl ihr =>
    rw [DecisionTree.substitute_node, DecisionTree.depth_node]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := max l.depth r.depth * d) ?_) ?_
    · intro b
      cases b with
      | false =>
        exact le_trans ihl (Nat.mul_le_mul_right d (le_max_left _ _))
      | true =>
        exact le_trans ihr (Nat.mul_le_mul_right d (le_max_right _ _))
    · have hsi := hs i
      nlinarith

public theorem Formulation.comp_hasDepth {ι κ μ O O' O'' : Type*}
    {R : TotalSearchProblem ι O} {S : TotalSearchProblem κ O'} {T : TotalSearchProblem μ O''}
    {F₁ : Formulation R S} {F₂ : Formulation S T} {d₁ d₂ : ℕ}
    (h₁ : F₁.HasDepth d₁) (h₂ : F₂.HasDepth d₂) :
    (F₁.comp F₂).HasDepth (d₂ * d₁ + d₁) := by
  refine ⟨?_, ?_⟩
  · intro k
    dsimp only [Formulation.comp]
    have hk := depth_substitute_le_mul (F₂.f k) F₁.f h₁.1
    have h2k := h₂.1 k
    nlinarith
  · intro o''
    dsimp only [Formulation.comp]
    refine le_trans (DecisionTree.depth_bind_le _ _ h₁.2) ?_
    have ho := depth_substitute_le_mul (F₂.g o'') F₁.f h₁.1
    have h2o := h₂.2 o''
    nlinarith

/-- A sequence of total query search problems `R = (R_n)_{n ∈ ℕ}`. -/
public structure QuerySearchProblemSeq where
  /-- Number of input bits of the `n`-th instance. -/
  inputLen : ℕ → ℕ
  /-- Output set of the `n`-th instance. -/
  Output : ℕ → Type
  /-- Finiteness of the output set. -/
  [fintypeOutput : ∀ n, Fintype (Output n)]
  /-- The `n`-th total search problem. -/
  problem : ∀ n, TotalSearchProblem (Fin (inputLen n)) (Output n)

public instance instFintypeQuerySearchProblemSeqOutput (S : QuerySearchProblemSeq) (n : ℕ) :
    Fintype (S.Output n) :=
  S.fintypeOutput n

/-- Minimum formulation complexity `S^{dt}(R)` of reducing `R` to some instance `S_m` in `S`. -/
@[expose] public noncomputable def dtComplexity (S : QuerySearchProblemSeq) {ι O : Type*}
    (R : TotalSearchProblem ι O) : ℕ :=
  sInf { c : ℕ | ∃ m, ∃ F : Formulation R (S.problem m), F.complexity ≤ c }

public theorem dtComplexity_nonempty (S : QuerySearchProblemSeq) {ι O : Type*} [Finite ι]
    (R : TotalSearchProblem ι O) :
    { c : ℕ | ∃ m, ∃ F : Formulation R (S.problem m), F.complexity ≤ c }.Nonempty := by
  classical
  let _ := Fintype.ofFinite ι
  let F : Formulation R (S.problem 0) := {
    f := fun _ => DecisionTree.leaf false
    g := fun _ =>
      DecisionTree.queryAll (fun x => Classical.choose (R.total x))
        Finset.univ.toList (fun _ => false)
    correct := fun x _ _ => by
      have h : (fun j => if j ∈ Finset.univ.toList then x j else false) = x := by
        funext j
        simp
      rw [DecisionTree.eval_queryAll, h]
      exact Classical.choose_spec (R.total x)
  }
  exact ⟨F.complexity, 0, F, le_rfl⟩

public theorem dtComplexity_le {S : QuerySearchProblemSeq} {ι O : Type*}
    {R : TotalSearchProblem ι O} {m : ℕ} (F : Formulation R (S.problem m)) :
    dtComplexity S R ≤ F.complexity :=
  Nat.sInf_le ⟨m, F, le_rfl⟩

public theorem exists_formulation_of_dtComplexity_le {S : QuerySearchProblemSeq} {ι O : Type*}
    [Finite ι] {R : TotalSearchProblem ι O} {c : ℕ} (h : dtComplexity S R ≤ c) :
    ∃ m, ∃ F : Formulation R (S.problem m), F.complexity ≤ c := by
  rcases Nat.sInf_mem (dtComplexity_nonempty S R) with ⟨m, F, hF⟩
  exact ⟨m, F, le_trans hF h⟩

/-- Polylogarithmic bound in the input length `N`. -/
@[expose] public def IsPolyLogIn (N : ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n, f n ≤ C * (Nat.clog 2 (N n + 2)) ^ k

/-- Membership in `TFNP^{dt}`: solutions are verifiable by `poly(log N)`-depth decision trees. -/
@[expose] public def InTFNPdt (R : QuerySearchProblemSeq) : Prop :=
  ∃ C k : ℕ, ∀ n (o : R.Output n),
    ∃ T : DecisionTree (Fin (R.inputLen n)) Bool,
      T.depth ≤ C * (Nat.clog 2 (R.inputLen n + 2)) ^ k ∧
      ∀ x, T.eval x = true ↔ (R.problem n).rel x o

/-- Membership in `FP^{dt}`: solvable by `poly(log N)`-depth decision trees. -/
@[expose] public def InFPdt (R : QuerySearchProblemSeq) : Prop :=
  InTFNPdt R ∧ ∃ C k : ℕ, ∀ n,
    ∃ T : DecisionTree (Fin (R.inputLen n)) (R.Output n),
      T.depth ≤ C * (Nat.clog 2 (R.inputLen n + 2)) ^ k ∧
      ∀ x, (R.problem n).rel x (T.eval x)

/-- Membership in the black-box class `S^{dt}` generated by a complete problem sequence `S`. -/
@[expose] public def InClassDt (S R : QuerySearchProblemSeq) : Prop :=
  InTFNPdt R ∧ IsPolyLogIn R.inputLen (fun n => dtComplexity S (R.problem n))

/-! ## Search problem zoo (Section 3.2) -/

/-- Pointer width `⌈log₂ (n + 1)⌉` for values in `{0, ..., n}` (encoding `Option (Fin n)`). -/
@[expose] public def ptrBits (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 1)

public theorem ptrBits_eq_clog (n : ℕ) : ptrBits n = Nat.clog 2 (n + 1) := rfl

public theorem lt_two_pow_ptrBits (n : ℕ) : n < 2 ^ ptrBits n := by
  unfold ptrBits
  have h : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
  omega

/-- Pointer width `⌈log₂ m⌉` for values in `Fin m` (`m ≥ 1`). -/
@[expose] public def finBits (m : ℕ) : ℕ :=
  Nat.clog 2 m

public theorem finBits_eq_clog (m : ℕ) : finBits m = Nat.clog 2 m := rfl

public theorem le_two_pow_finBits (m : ℕ) : m ≤ 2 ^ finBits m :=
  Nat.le_pow_clog (by decide) m

/-! ### `Pigeon_n` (`PPP`) -/

/-- Input bit index for `Pigeon_n` (`n` pigeons mapped to `n - 1` holes in binary). -/
public abbrev PigeonVar (n : ℕ) := Fin n × Fin (finBits (n - 1))

/-- Hole pointer of pigeon `u` decoded from a Boolean input to `Pigeon_n`. -/
@[expose] public def pigeonHole {n : ℕ} [NeZero (n - 1)]
    (x : PigeonVar n → Bool) (u : Fin n) : Fin (n - 1) :=
  decodeFin (n - 1) (fun t => x (u, t))

public theorem pigeonHole_eq_decodeFin {n : ℕ} [NeZero (n - 1)]
    (x : PigeonVar n → Bool) (u : Fin n) :
    pigeonHole x u = decodeFin (n - 1) (fun t => x (u, t)) := rfl

/-- Solution predicate for `Pigeon_n` (`n ≥ 2`). -/
@[expose] public def pigeonRel {n : ℕ} [NeZero (n - 1)]
    (x : PigeonVar n → Bool) (o : Fin n × Fin n) : Prop :=
  o.1 ≠ o.2 ∧ pigeonHole x o.1 = pigeonHole x o.2

/-- Total search problem `Pigeon_n` (`n ≥ 2`). -/
@[expose] public def pigeonProblem (n : ℕ) (hn : 2 ≤ n) :
    TotalSearchProblem (PigeonVar n) (Fin n × Fin n) :=
  have : NeZero (n - 1) := ⟨by omega⟩
  { rel := pigeonRel
    total := fun x => by
      have hcard : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
        simp only [Fintype.card_fin]
        omega
      rcases Fintype.exists_ne_map_eq_of_card_lt (pigeonHole x) hcard with ⟨u, v, huv, heq⟩
      exact ⟨(u, v), huv, heq⟩ }

/-! ### `SoL_n` (`PPADS`) and `EoL_n` (`PPAD`) -/

/-- Input bit index for `SoL_n` / `EoL_n`: `false` selects successor, `true` selects predecessor. -/
public abbrev LineVar (n : ℕ) := Bool × Fin n × Fin (finBits n)

/-- Successor pointer in `SoL_n` / `EoL_n`. -/
@[expose] public def lineSucc {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u : Fin n) : Fin n :=
  decodeFin n (fun t => x (false, u, t))

public theorem lineSucc_eq_decodeFin {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u : Fin n) :
    lineSucc x u = decodeFin n (fun t => x (false, u, t)) := rfl

/-- Predecessor pointer in `SoL_n` / `EoL_n`. -/
@[expose] public def linePred {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u : Fin n) : Fin n :=
  decodeFin n (fun t => x (true, u, t))

public theorem linePred_eq_decodeFin {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u : Fin n) :
    linePred x u = decodeFin n (fun t => x (true, u, t)) := rfl

/-- Directed edge `(u, v)` in the induced `SoL_n` / `EoL_n` graph (no edges enter node `0`). -/
@[expose] public def lineEdge {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u v : Fin n) : Prop :=
  v.val ≠ 0 ∧ lineSucc x u = v ∧ linePred x v = u

/-- Node `u` has an outgoing edge in `SoL_n` / `EoL_n`. -/
@[expose] public def lineHasOut {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u : Fin n) : Prop :=
  (lineSucc x u).val ≠ 0 ∧ linePred x (lineSucc x u) = u

public theorem lineHasOut_iff {n : ℕ} [NeZero n] (x : LineVar n → Bool) (u : Fin n) :
    lineHasOut x u ↔ (lineSucc x u).val ≠ 0 ∧ linePred x (lineSucc x u) = u := Iff.rfl

/-- Node `v` has an incoming edge in `SoL_n` / `EoL_n`. -/
@[expose] public def lineHasIn {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) : Prop :=
  v.val ≠ 0 ∧ lineSucc x (linePred x v) = v

public theorem lineHasIn_iff {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) :
    lineHasIn x v ↔ v.val ≠ 0 ∧ lineSucc x (linePred x v) = v := Iff.rfl

public instance instDecidableLineHasOut {n : ℕ} [NeZero n]
    (x : LineVar n → Bool) (u : Fin n) : Decidable (lineHasOut x u) :=
  inferInstanceAs (Decidable (_ ∧ _))

public instance instDecidableLineHasIn {n : ℕ} [NeZero n]
    (x : LineVar n → Bool) (v : Fin n) : Decidable (lineHasIn x v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Proper sink in `SoL_n` / `EoL_n`: `in-degree = 1, out-degree = 0`. -/
@[expose] public def lineProperSink {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) : Prop :=
  lineHasIn x v ∧ ¬ lineHasOut x v

public theorem lineProperSink_iff {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) :
    lineProperSink x v ↔ lineHasIn x v ∧ ¬ lineHasOut x v := Iff.rfl

/-- Proper source in `SoL_n` / `EoL_n`: `in-degree = 0, out-degree = 1`. -/
@[expose] public def lineProperSource {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) :
    Prop :=
  ¬ lineHasIn x v ∧ lineHasOut x v

public theorem lineProperSource_iff {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) :
    lineProperSource x v ↔ ¬ lineHasIn x v ∧ lineHasOut x v := Iff.rfl

/-- Solution relation for `SoL_n`. -/
@[expose] public def solRel {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) : Prop :=
  (v.val = 0 ∧ ¬ lineHasOut x v) ∨ (v.val ≠ 0 ∧ lineProperSink x v)

public theorem solRel_iff {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) :
    solRel x v ↔ (v.val = 0 ∧ ¬ lineHasOut x v) ∨ (v.val ≠ 0 ∧ lineProperSink x v) := Iff.rfl

/-- Solution relation for `EoL_n`. -/
@[expose] public def eolRel {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) : Prop :=
  solRel x v ∨ (v.val ≠ 0 ∧ lineProperSource x v)

public theorem eolRel_iff {n : ℕ} [NeZero n] (x : LineVar n → Bool) (v : Fin n) :
    eolRel x v ↔ solRel x v ∨ (v.val ≠ 0 ∧ lineProperSource x v) := Iff.rfl

public theorem line_card_hasOut_eq_hasIn {n : ℕ} [NeZero n] (x : LineVar n → Bool) :
    (Finset.univ.filter (fun u : Fin n => lineHasOut x u)).card =
      (Finset.univ.filter (fun v : Fin n => lineHasIn x v)).card := by
  refine Finset.card_bij (fun u _ => lineSucc x u) ?_ ?_ ?_
  · intro u hu
    have hu' : lineHasOut x u := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1, by rw [hu'.2]⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : lineHasOut x u₁ := (Finset.mem_filter.mp hu₁).2
    have h2 : lineHasOut x u₂ := (Finset.mem_filter.mp hu₂).2
    rw [← h1.2, heq, h2.2]
  · intro v hv
    have hv' : lineHasIn x v := (Finset.mem_filter.mp hv).2
    refine ⟨linePred x v, ?_, hv'.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv'.2]; exact hv'.1, by rw [hv'.2]⟩

public theorem exists_solRel {n : ℕ} [NeZero n] (x : LineVar n → Bool) :
    ∃ v : Fin n, solRel x v := by
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  by_cases hz : lineHasOut x z
  · by_contra hno
    push Not at hno
    have hsub :
        Finset.univ.filter (fun v : Fin n => lineHasIn x v) ⊆
          (Finset.univ.filter (fun u : Fin n => lineHasOut x u)).erase z := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hv0 : v.val ≠ 0 := hv.1
      have hvne : v ≠ z := fun h => hv0 (congrArg Fin.val h)
      have hnot : ¬ solRel x v := hno v
      have hout : lineHasOut x v := by
        by_contra hnout
        exact hnot (Or.inr ⟨hv0, hv, hnout⟩)
      exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hout⟩⟩
    have hle := Finset.card_le_card hsub
    have hmem : z ∈ Finset.univ.filter (fun u : Fin n => lineHasOut x u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    rw [Finset.card_erase_of_mem hmem, line_card_hasOut_eq_hasIn] at hle
    have hpos : 0 < (Finset.univ.filter (fun u : Fin n => lineHasOut x u)).card :=
      Finset.card_pos.mpr ⟨z, hmem⟩
    rw [line_card_hasOut_eq_hasIn] at hpos
    omega
  · exact ⟨z, Or.inl ⟨rfl, hz⟩⟩

/-- Total search problem `SoL_n` (`n ≥ 1`). -/
@[expose] public def solProblem (n : ℕ) [NeZero n] : TotalSearchProblem (LineVar n) (Fin n) where
  rel := solRel
  total := exists_solRel

public theorem solProblem_rel (n : ℕ) [NeZero n] : (solProblem n).rel = solRel := rfl

/-- Total search problem `EoL_n` (`n ≥ 1`). -/
@[expose] public def eolProblem (n : ℕ) [NeZero n] : TotalSearchProblem (LineVar n) (Fin n) where
  rel := eolRel
  total x := let ⟨v, hv⟩ := exists_solRel x; ⟨v, Or.inl hv⟩

public theorem eolProblem_rel (n : ℕ) [NeZero n] : (eolProblem n).rel = eolRel := rfl

/-! ### `Lonely_{2n}` (`PPA`) -/

/-- Input bit index for `Lonely_{2n}` (`2n` vertices with partner pointers). -/
public abbrev LonelyVar (n : ℕ) := Fin (2 * n) × Fin (finBits (2 * n))

/-- Partner pointer in `Lonely_{2n}`. -/
@[expose] public def lonelyPtr {n : ℕ} [NeZero n]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) : Fin (2 * n) :=
  have : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  decodeFin (2 * n) (fun t => x (u, t))

public theorem lonelyPtr_eq_decodeFin {n : ℕ} [NeZero n] [NeZero (2 * n)]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) :
    lonelyPtr x u = decodeFin (2 * n) (fun t => x (u, t)) := rfl

/-- Vertex `u` is properly paired with a distinct partner in `Lonely_{2n}`. -/
@[expose] public def lonelyPaired {n : ℕ} [NeZero n]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) : Prop :=
  lonelyPtr x u ≠ u ∧ lonelyPtr x (lonelyPtr x u) = u

public theorem lonelyPaired_iff {n : ℕ} [NeZero n]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) :
    lonelyPaired x u ↔ lonelyPtr x u ≠ u ∧ lonelyPtr x (lonelyPtr x u) = u := Iff.rfl

public instance instDecidableLonelyPaired {n : ℕ} [NeZero n]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) : Decidable (lonelyPaired x u) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Solution relation for `Lonely_{2n}`: `0` if `0` is paired, or `u ≠ 0` if `u` is unpaired. -/
@[expose] public def lonelyRel {n : ℕ} [NeZero n]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) : Prop :=
  (u.val = 0 ∧ lonelyPaired x u) ∨ (u.val ≠ 0 ∧ ¬ lonelyPaired x u)

public theorem lonelyRel_iff {n : ℕ} [NeZero n]
    (x : LonelyVar n → Bool) (u : Fin (2 * n)) :
    lonelyRel x u ↔ (u.val = 0 ∧ lonelyPaired x u) ∨ (u.val ≠ 0 ∧ ¬ lonelyPaired x u) := Iff.rfl

public theorem even_card_lonelyPaired {n : ℕ} [NeZero n] (x : LonelyVar n → Bool) :
    Even (Finset.univ.filter (fun u : Fin (2 * n) => lonelyPaired x u)).card := by
  classical
  let S := Finset.univ.filter (fun u : Fin (2 * n) => lonelyPaired x u)
  let f : Fin (2 * n) → Fin (2 * n) := lonelyPtr x
  have hinv : ∀ u ∈ S, f (f u) = u := fun u hu => (Finset.mem_filter.mp hu).2.2
  have hne : ∀ u ∈ S, f u ≠ u := fun u hu => (Finset.mem_filter.mp hu).2.1
  have hmem : ∀ u ∈ S, f u ∈ S := by
    intro u hu
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h
      exact h1 (by rw [h2] at h; exact h.symm)
    · rw [h2]
  have hpair : ∀ (T : Finset (Fin (2 * n))),
      (∀ u ∈ T, f u ∈ T ∧ f (f u) = u ∧ f u ≠ u) → Even T.card := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_cases hneT : T.Nonempty
      · rcases hneT with ⟨u, hu⟩
        rcases hT u hu with ⟨hfu, hffu, hune⟩
        let T' := (T.erase u).erase (f u)
        have hss : T' ⊂ T := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro w hw
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          · intro heq
            have : u ∈ T' := heq.symm ▸ hu
            exact (Finset.notMem_erase u T) (Finset.mem_of_mem_erase this)
        have hT' : ∀ w ∈ T', f w ∈ T' ∧ f (f w) = w ∧ f w ≠ w := by
          intro w hw
          have hw1 : w ≠ f u := (Finset.mem_erase.mp hw).1
          have hw2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          rcases hT w hwT with ⟨hfwT, hffw, hfwne⟩
          refine ⟨?_, hffw, hfwne⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfwT⟩⟩
          · intro h
            apply hw2
            rw [← hffw, h, hffu]
          · intro h
            apply hw1
            rw [← hffw, h]
        have hev := ih T' hss hT'
        have hfu_mem : f u ∈ T.erase u := Finset.mem_erase.mpr ⟨hune, hfu⟩
        have hcard : T.card = T'.card + 2 := by
          have h1 := Finset.card_erase_add_one hfu_mem
          have h2 := Finset.card_erase_add_one hu
          dsimp only [T']
          omega
        rw [hcard]
        exact hev.add (by decide)
      · rw [Finset.not_nonempty_iff_eq_empty] at hneT
        simp [hneT]
  exact hpair S (fun u hu => ⟨hmem u hu, hinv u hu, hne u hu⟩)

public theorem exists_lonelyRel {n : ℕ} [NeZero n] (x : LonelyVar n → Bool) :
    ∃ u : Fin (2 * n), lonelyRel x u := by
  have hn : 0 < 2 * n := by have := NeZero.ne n; omega
  let z : Fin (2 * n) := ⟨0, hn⟩
  by_cases hz : lonelyPaired x z
  · exact ⟨z, Or.inl ⟨rfl, hz⟩⟩
  · by_contra hno
    push Not at hno
    have hfilt :
        Finset.univ.filter (fun u : Fin (2 * n) => lonelyPaired x u) =
          Finset.univ.erase z := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hu heq
        exact hz (heq ▸ hu)
      · intro hne
        have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
        by_contra hnp
        exact hno u (Or.inr ⟨hu0, hnp⟩)
    have hev := even_card_lonelyPaired x
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin] at hev
    rcases hev with ⟨k, hk⟩
    omega

/-- Total search problem `Lonely_{2n}` (`n ≥ 1`), complete for `PPA^{dt}`. -/
@[expose] public def lonelyProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (LonelyVar n) (Fin (2 * n)) where
  rel := lonelyRel
  total := exists_lonelyRel

public theorem lonelyProblem_rel (n : ℕ) [NeZero n] : (lonelyProblem n).rel = lonelyRel := rfl

/-! ### `SoD_n` (`PLS`), `SoPL_n` (`SOPL`), `EoPL_n` (`EOPL`), and `UEoPL_n` (`UEOPL`) -/

/-- Input bit index for `SoD_n`: each node `(i, j) ∈ Fin n × Fin n` has a `ptrBits n`-bit
successor pointer. -/
public abbrev SoDVar (n : ℕ) := (Fin n × Fin n) × Fin (ptrBits n)

/-- Successor pointer of grid node `u` in `SoD_n`. -/
@[expose] public def sodSucc {n : ℕ} (x : SoDVar n → Bool) (u : Fin n × Fin n) : Option (Fin n) :=
  decodeOpt n (fun t => x (u, t))

public theorem sodSucc_eq_decodeOpt {n : ℕ} (x : SoDVar n → Bool) (u : Fin n × Fin n) :
    sodSucc x u = decodeOpt n (fun t => x (u, t)) := rfl

/-- Active node predicate in `SoD_n`. -/
@[expose] public def sodActive {n : ℕ} (x : SoDVar n → Bool) (u : Fin n × Fin n) : Prop :=
  (sodSucc x u).isSome

public theorem sodActive_iff {n : ℕ} (x : SoDVar n → Bool) (u : Fin n × Fin n) :
    sodActive x u ↔ (sodSucc x u).isSome := Iff.rfl

/-- Solution relation for `SoD_n`. -/
@[expose] public def sodRel {n : ℕ} (x : SoDVar n → Bool) (u : Fin n × Fin n) : Prop :=
  (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ sodActive x u) ∨
  (u.1.val + 1 = n ∧ sodActive x u) ∨
  (∃ (h : u.1.val + 1 < n) (k : Fin n),
    sodSucc x u = some k ∧ ¬ sodActive x (⟨u.1.val + 1, h⟩, k))

public theorem sodRel_iff {n : ℕ} (x : SoDVar n → Bool) (u : Fin n × Fin n) :
    sodRel x u ↔
      (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ sodActive x u) ∨
      (u.1.val + 1 = n ∧ sodActive x u) ∨
      (∃ (h : u.1.val + 1 < n) (k : Fin n),
        sodSucc x u = some k ∧ ¬ sodActive x (⟨u.1.val + 1, h⟩, k)) := Iff.rfl

public theorem exists_sodRel {n : ℕ} [NeZero n] (x : SoDVar n → Bool) :
    ∃ u : Fin n × Fin n, sodRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  by_cases h0 : sodActive x (z, z)
  · suffices ∀ (d : ℕ) (i j : Fin n), i.val + d = n - 1 → sodActive x (i, j) →
        ∃ u, sodRel x u by
      exact this (n - 1) z z (by simp [z]) h0
    intro d
    induction d with
    | zero =>
      intro i j hi hact
      exact ⟨(i, j), Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)⟩
    | succ d ih =>
      intro i j hi hact
      have hilt : i.val + 1 < n := by omega
      cases hs : sodSucc x (i, j) with
      | none =>
        simp [sodActive, hs] at hact
      | some k =>
        by_cases hk : sodActive x (⟨i.val + 1, hilt⟩, k)
        · exact ih ⟨i.val + 1, hilt⟩ k (by dsimp; omega) hk
        · exact ⟨(i, j), Or.inr (Or.inr ⟨hilt, k, hs, hk⟩)⟩
  · exact ⟨(z, z), Or.inl ⟨rfl, rfl, h0⟩⟩

/-- Total search problem `SoD_n` (`n ≥ 1`), complete for `PLS^{dt}`. -/
@[expose] public def sodProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (SoDVar n) (Fin n × Fin n) where
  rel := sodRel
  total := exists_sodRel

public theorem sodProblem_rel (n : ℕ) [NeZero n] : (sodProblem n).rel = sodRel := rfl

/-- Input bit index for `SoPL_n`/`EoPL_n`/`UEoPL_n`: `false` = succ, `true` = pred. -/
public abbrev GridVar (n : ℕ) := Bool × (Fin n × Fin n) × Fin (ptrBits n)

/-- Successor pointer in `SoPL_n` / `EoPL_n` / `UEoPL_n`. -/
@[expose] public def gridSucc {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Option (Fin n) :=
  decodeOpt n (fun t => x (false, u, t))

public theorem gridSucc_eq_decodeOpt {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    gridSucc x u = decodeOpt n (fun t => x (false, u, t)) := rfl

/-- Predecessor pointer in `SoPL_n` / `EoPL_n` / `UEoPL_n`. -/
@[expose] public def gridPred {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Option (Fin n) :=
  decodeOpt n (fun t => x (true, u, t))

public theorem gridPred_eq_decodeOpt {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    gridPred x u = decodeOpt n (fun t => x (true, u, t)) := rfl

/-- Active node predicate in `SoPL_n` / `EoPL_n` / `UEoPL_n`:
on row `i < n - 1`, `s_{i,j} = k` and `p_{i+1,k} = j`; on row `n - 1`, `s_{n-1,j} ≠ none`. -/
@[expose] public def gridActive {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Prop :=
  if h : u.1.val + 1 < n then
    ∃ k : Fin n, gridSucc x u = some k ∧ gridPred x (⟨u.1.val + 1, h⟩, k) = some u.2
  else
    (gridSucc x u).isSome

public theorem gridActive_iff {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    gridActive x u ↔
      if h : u.1.val + 1 < n then
        ∃ k : Fin n, gridSucc x u = some k ∧ gridPred x (⟨u.1.val + 1, h⟩, k) = some u.2
      else (gridSucc x u).isSome := Iff.rfl

/-- Whether node `u` has an active predecessor in `SoPL_n` / `EoPL_n` / `UEoPL_n`. -/
@[expose] public def gridHasPred {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Prop :=
  ∃ (h : 0 < u.1.val) (a : Fin n),
    gridPred x u = some a ∧ gridSucc x (⟨u.1.val - 1, by omega⟩, a) = some u.2

public theorem gridHasPred_iff {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    gridHasPred x u ↔
      ∃ (h : 0 < u.1.val) (a : Fin n),
        gridPred x u = some a ∧ gridSucc x (⟨u.1.val - 1, by omega⟩, a) = some u.2 := Iff.rfl

/-- Proper sink in `SoPL_n`: inactive node with an active predecessor. -/
@[expose] public def gridProperSink {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Prop :=
  ¬ gridActive x u ∧ gridHasPred x u

public theorem gridProperSink_iff {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    gridProperSink x u ↔ ¬ gridActive x u ∧ gridHasPred x u := Iff.rfl

/-- Proper source in `EoPL_n`: active node with no active predecessor. -/
@[expose] public def gridProperSource {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Prop :=
  gridActive x u ∧ ¬ gridHasPred x u

public theorem gridProperSource_iff {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    gridProperSource x u ↔ gridActive x u ∧ ¬ gridHasPred x u := Iff.rfl

/-- Solution relation for `SoPL_n`. -/
@[expose] public def soplRel {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Prop :=
  (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ gridActive x u) ∨
  (u.1.val + 1 = n ∧ gridActive x u) ∨
  gridProperSink x u

public theorem soplRel_iff {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    soplRel x u ↔
      (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ gridActive x u) ∨
      (u.1.val + 1 = n ∧ gridActive x u) ∨
      gridProperSink x u := Iff.rfl

/-- Solution relation for `EoPL_n`. -/
@[expose] public def eoplRel {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) : Prop :=
  soplRel x u ∨ ((u.1.val ≠ 0 ∨ u.2.val ≠ 0) ∧ gridProperSource x u)

public theorem eoplRel_iff {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    eoplRel x u ↔ soplRel x u ∨ ((u.1.val ≠ 0 ∨ u.2.val ≠ 0) ∧ gridProperSource x u) := Iff.rfl

/-- Output type for `UEoPL_n`: either an `EoPL_n` node or a violation pair `(i, j, j')`. -/
public abbrev UEoPLOut (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)

/-- Solution relation for `UEoPL_n`. -/
@[expose] public def ueoplRel {n : ℕ} (x : GridVar n → Bool) : UEoPLOut n → Prop
  | Sum.inl u => eoplRel x u
  | Sum.inr (i, j, j') => j ≠ j' ∧ gridActive x (i, j) ∧ gridActive x (i, j')

public theorem ueoplRel_inl {n : ℕ} (x : GridVar n → Bool) (u : Fin n × Fin n) :
    ueoplRel x (Sum.inl u) ↔ eoplRel x u := Iff.rfl

public theorem ueoplRel_inr {n : ℕ} (x : GridVar n → Bool) (i j j' : Fin n) :
    ueoplRel x (Sum.inr (i, j, j')) ↔ j ≠ j' ∧ gridActive x (i, j) ∧ gridActive x (i, j') :=
  Iff.rfl

public theorem exists_soplRel {n : ℕ} [NeZero n] (x : GridVar n → Bool) :
    ∃ u : Fin n × Fin n, soplRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  by_cases h0 : gridActive x (z, z)
  · suffices ∀ (d : ℕ) (i j : Fin n), i.val + d = n - 1 → gridActive x (i, j) →
        ∃ u, soplRel x u by
      exact this (n - 1) z z (by simp [z]) h0
    intro d
    induction d with
    | zero =>
      intro i j hi hact
      exact ⟨(i, j), Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)⟩
    | succ d ih =>
      intro i j hi hact
      have hilt : i.val + 1 < n := by omega
      simp only [gridActive, hilt, ↓reduceDIte] at hact
      rcases hact with ⟨k, hs, hp⟩
      let next : Fin n × Fin n := (⟨i.val + 1, hilt⟩, k)
      by_cases hnext : gridActive x next
      · exact ih ⟨i.val + 1, hilt⟩ k (by dsimp; omega) hnext
      · refine ⟨next, Or.inr (Or.inr ⟨hnext, ?_⟩)⟩
        exact ⟨Nat.succ_pos i.val, j, hp, by simpa [next] using hs⟩
  · exact ⟨(z, z), Or.inl ⟨rfl, rfl, h0⟩⟩

/-- Total search problem `SoPL_n` (`n ≥ 1`), complete for `SOPL^{dt}`. -/
@[expose] public def soplProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (GridVar n) (Fin n × Fin n) where
  rel := soplRel
  total := exists_soplRel

public theorem soplProblem_rel (n : ℕ) [NeZero n] : (soplProblem n).rel = soplRel := rfl

/-- Total search problem `EoPL_n` (`n ≥ 1`), complete for `EOPL^{dt}`. -/
@[expose] public def eoplProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (GridVar n) (Fin n × Fin n) where
  rel := eoplRel
  total x := let ⟨u, hu⟩ := exists_soplRel x; ⟨u, Or.inl hu⟩

public theorem eoplProblem_rel (n : ℕ) [NeZero n] : (eoplProblem n).rel = eoplRel := rfl

/-- Total search problem `UEoPL_n` (`n ≥ 1`), complete for `UEOPL^{dt}`. -/
@[expose] public def ueoplProblem (n : ℕ) [NeZero n] :
    TotalSearchProblem (GridVar n) (UEoPLOut n) where
  rel := ueoplRel
  total x := let ⟨u, hu⟩ := exists_soplRel x; ⟨Sum.inl u, Or.inl hu⟩

/-! ### Canonical problem sequences and black-box `TFNP^{dt}` classes -/

/-- Reindex a total search problem along an equivalence `Fin m ≃ ι` of input bits. -/
@[expose] public def TotalSearchProblem.reindex {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) : TotalSearchProblem κ O where
  rel x o := R.rel (x ∘ e.symm) o
  total x := R.total (x ∘ e.symm)

public theorem TotalSearchProblem.reindex_rel {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) (x : κ → Bool) (o : O) :
    (R.reindex e).rel x o ↔ R.rel (x ∘ e.symm) o := Iff.rfl

/-- Convert a family of problems over `Fintype` inputs into a `QuerySearchProblemSeq`. -/
@[expose] public noncomputable def mkProblemSeq {ι O : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (O n)]
    (P : ∀ n, TotalSearchProblem (ι n) (O n)) : QuerySearchProblemSeq where
  inputLen n := Fintype.card (ι n)
  Output := O
  problem n := (P n).reindex (Fintype.equivFin (ι n)).symm

public theorem mkProblemSeq_inputLen {ι O : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (O n)]
    (P : ∀ n, TotalSearchProblem (ι n) (O n)) (n : ℕ) :
    (mkProblemSeq P).inputLen n = Fintype.card (ι n) := rfl

public theorem mkProblemSeq_output {ι O : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (O n)]
    (P : ∀ n, TotalSearchProblem (ι n) (O n)) (n : ℕ) :
    (mkProblemSeq P).Output n = O n := rfl

public theorem mkProblemSeq_problem {ι O : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (O n)]
    (P : ∀ n, TotalSearchProblem (ι n) (O n)) (n : ℕ) :
    (mkProblemSeq P).problem n = (P n).reindex (Fintype.equivFin (ι n)).symm := rfl

/-- Equivalence formulation between a problem and its `reindex` (depth 1). -/
@[expose] public def TotalSearchProblem.toReindexFormulation {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) : Formulation R (R.reindex e) where
  f k := DecisionTree.node (e k) (DecisionTree.leaf false) (DecisionTree.leaf true)
  g o := DecisionTree.leaf o
  correct x o ho := by
    have hfun : (fun k => (DecisionTree.node (e k) (DecisionTree.leaf false)
        (DecisionTree.leaf true)).eval x) ∘ e.symm = x := by
      funext i
      simp only [Function.comp_apply, DecisionTree.eval_node, DecisionTree.eval_leaf,
        Equiv.apply_symm_apply]
      cases x i <;> rfl
    dsimp only [TotalSearchProblem.reindex] at ho
    rw [hfun] at ho
    exact ho

public theorem TotalSearchProblem.toReindexFormulation_f {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) (k : κ) :
    (R.toReindexFormulation e).f k =
      DecisionTree.node (e k) (DecisionTree.leaf false) (DecisionTree.leaf true) := rfl

public theorem TotalSearchProblem.toReindexFormulation_g {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) (o : O) :
    (R.toReindexFormulation e).g o = DecisionTree.leaf o := rfl

/-- Inverse equivalence formulation from `R.reindex e` back to `R` (depth 1). -/
@[expose] public def TotalSearchProblem.ofReindexFormulation {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) : Formulation (R.reindex e) R where
  f i := DecisionTree.node (e.symm i) (DecisionTree.leaf false) (DecisionTree.leaf true)
  g o := DecisionTree.leaf o
  correct x o ho := by
    have hfun : (fun i => (DecisionTree.node (e.symm i) (DecisionTree.leaf false)
        (DecisionTree.leaf true)).eval x) = x ∘ e.symm := by
      funext i
      simp only [Function.comp_apply, DecisionTree.eval_node, DecisionTree.eval_leaf]
      cases x (e.symm i) <;> rfl
    dsimp only [TotalSearchProblem.reindex]
    rw [hfun] at ho
    exact ho

public theorem TotalSearchProblem.ofReindexFormulation_f {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) (i : ι) :
    (R.ofReindexFormulation e).f i =
      DecisionTree.node (e.symm i) (DecisionTree.leaf false) (DecisionTree.leaf true) := rfl

public theorem TotalSearchProblem.ofReindexFormulation_g {ι κ O : Type*} (e : κ ≃ ι)
    (R : TotalSearchProblem ι O) (o : O) :
    (R.ofReindexFormulation e).g o = DecisionTree.leaf o := rfl

/-- Query search problem sequence for `Pigeon` (complete for `PPP^{dt}`). -/
@[expose] public noncomputable def pigeonSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => pigeonProblem (n + 2) (by omega))

public theorem pigeonSeq_inputLen (n : ℕ) :
    pigeonSeq.inputLen n = Fintype.card (PigeonVar (n + 2)) := rfl

public theorem pigeonSeq_eq_mkProblemSeq :
    pigeonSeq = mkProblemSeq (fun n => pigeonProblem (n + 2) (by omega)) := rfl

/-- Query search problem sequence for `Sink-of-Line` (complete for `PPADS^{dt}`). -/
@[expose] public noncomputable def solSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => solProblem (n + 1))

public theorem solSeq_inputLen (n : ℕ) :
    solSeq.inputLen n = Fintype.card (LineVar (n + 1)) := rfl

public theorem solSeq_eq_mkProblemSeq :
    solSeq = mkProblemSeq (fun n => solProblem (n + 1)) := rfl

/-- Query search problem sequence for `End-of-Line` (complete for `PPAD^{dt}`). -/
@[expose] public noncomputable def eolSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => eolProblem (n + 1))

public theorem eolSeq_inputLen (n : ℕ) :
    eolSeq.inputLen n = Fintype.card (LineVar (n + 1)) := rfl

public theorem eolSeq_eq_mkProblemSeq :
    eolSeq = mkProblemSeq (fun n => eolProblem (n + 1)) := rfl

/-- Query search problem sequence for `Lonely` (complete for `PPA^{dt}`). -/
@[expose] public noncomputable def lonelySeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => lonelyProblem (n + 1))

public theorem lonelySeq_inputLen (n : ℕ) :
    lonelySeq.inputLen n = Fintype.card (LonelyVar (n + 1)) := rfl

public theorem lonelySeq_eq_mkProblemSeq :
    lonelySeq = mkProblemSeq (fun n => lonelyProblem (n + 1)) := rfl

/-- Query search problem sequence for `Sink-of-DAG` (complete for `PLS^{dt}`). -/
@[expose] public noncomputable def sodSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => sodProblem (n + 1))

public theorem sodSeq_inputLen (n : ℕ) :
    sodSeq.inputLen n = Fintype.card (SoDVar (n + 1)) := rfl

public theorem sodSeq_eq_mkProblemSeq :
    sodSeq = mkProblemSeq (fun n => sodProblem (n + 1)) := rfl

/-- Query search problem sequence for `Sink-of-Potential-Line` (complete for `SOPL^{dt}`). -/
@[expose] public noncomputable def soplSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => soplProblem (n + 1))

public theorem soplSeq_inputLen (n : ℕ) :
    soplSeq.inputLen n = Fintype.card (GridVar (n + 1)) := rfl

public theorem soplSeq_eq_mkProblemSeq :
    soplSeq = mkProblemSeq (fun n => soplProblem (n + 1)) := rfl

/-- Query search problem sequence for `End-of-Potential-Line` (complete for `EOPL^{dt}`). -/
@[expose] public noncomputable def eoplSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => eoplProblem (n + 1))

public theorem eoplSeq_inputLen (n : ℕ) :
    eoplSeq.inputLen n = Fintype.card (GridVar (n + 1)) := rfl

public theorem eoplSeq_eq_mkProblemSeq :
    eoplSeq = mkProblemSeq (fun n => eoplProblem (n + 1)) := rfl

/-- Query search problem sequence for `Unique-End-of-Potential-Line` (`UEOPL^{dt}`). -/
@[expose] public noncomputable def ueoplSeq : QuerySearchProblemSeq :=
  mkProblemSeq (fun n => ueoplProblem (n + 1))

public theorem ueoplSeq_inputLen (n : ℕ) :
    ueoplSeq.inputLen n = Fintype.card (GridVar (n + 1)) := rfl

public theorem ueoplSeq_eq_mkProblemSeq :
    ueoplSeq = mkProblemSeq (fun n => ueoplProblem (n + 1)) := rfl

/-- The black-box class `PPP^{dt} = Pigeon^{dt}`. -/
@[expose] public def PPPdt (R : QuerySearchProblemSeq) : Prop := InClassDt pigeonSeq R

/-- The black-box class `PPADS^{dt} = SoL^{dt}`. -/
@[expose] public def PPADSdt (R : QuerySearchProblemSeq) : Prop := InClassDt solSeq R

/-- The black-box class `PPAD^{dt} = EoL^{dt}`. -/
@[expose] public def PPADdt (R : QuerySearchProblemSeq) : Prop := InClassDt eolSeq R

/-- The black-box class `PPA^{dt} = Lonely^{dt}`. -/
@[expose] public def PPAdt (R : QuerySearchProblemSeq) : Prop := InClassDt lonelySeq R

/-- The black-box class `PLS^{dt} = SoD^{dt}`. -/
@[expose] public def PLSdt (R : QuerySearchProblemSeq) : Prop := InClassDt sodSeq R

/-- The black-box class `SOPL^{dt} = SoPL^{dt}`. -/
@[expose] public def SOPLdt (R : QuerySearchProblemSeq) : Prop := InClassDt soplSeq R

/-- The black-box class `EOPL^{dt} = EoPL^{dt}`. -/
@[expose] public def EOPLdt (R : QuerySearchProblemSeq) : Prop := InClassDt eoplSeq R

/-- The black-box class `UEOPL^{dt} = UEoPL^{dt}`. -/
@[expose] public def UEOPLdt (R : QuerySearchProblemSeq) : Prop := InClassDt ueoplSeq R

end

end Papers.arxiv_2205_02168
