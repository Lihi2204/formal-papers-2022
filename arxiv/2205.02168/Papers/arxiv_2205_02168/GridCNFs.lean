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
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2205_02168.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Explicit CNF Encodings for Grid TFNP Problems

This module constructs explicit `O(log n)`-width CNF contradictions encoding the grid-based TFNP
problems of Göös et al. (`arXiv:2205.02168`), beginning with `soplCNF` (Sink-of-Potential-Line).

## Main definitions
- `gridSuccVar`, `gridPredVar`: variable accessors for successor and predecessor pointer blocks.
- `soplActiveSinkClause`, `soplCNF`, `soplSinkIndices`: explicit `O(log n)`-width CNF encoding of
  `SoPL_n` (`main.tex:1395-1409`).

## Main results
- `soplCNF_width_le`: every clause of `soplCNF n` has width at most `4 * ptrBits n`.
- `eval_soplCNF_eq_true_iff`, `not_satisfiable_soplCNF`: exact semantic fidelity and
  unsatisfiability of `soplCNF n`.
- `eval_soplCNF_non_sink_of_only_active_sinks`: every non-sink clause is satisfied on any input
  whose only `SoPL_n` solutions are active sinks on the last row.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-- Variable accessor for the successor block of grid node `u` in `GridVar n`. -/
@[expose] public def gridSuccVar {n : ℕ} (u : Fin n × Fin n) : Fin (ptrBits n) → GridVar n :=
  fun t => (false, u, t)

public theorem gridSuccVar_apply {n : ℕ} (u : Fin n × Fin n) (t : Fin (ptrBits n)) :
    gridSuccVar u t = (false, u, t) := rfl

/-- Variable accessor for the predecessor block of grid node `u` in `GridVar n`. -/
@[expose] public def gridPredVar {n : ℕ} (u : Fin n × Fin n) : Fin (ptrBits n) → GridVar n :=
  fun t => (true, u, t)

public theorem gridPredVar_apply {n : ℕ} (u : Fin n × Fin n) (t : Fin (ptrBits n)) :
    gridPredVar u t = (true, u, t) := rfl

/-- Active-sink clause for last-row node `(last, j)` and nonzero successor value `v ∈ {1, ..., n}`:
asserts `s_{(last, j)} ≠ v`. -/
@[expose] public def soplActiveSinkClause (n : ℕ) [NeZero n] (j k : Fin n) : Clause (GridVar n) :=
  blockNeClause
    (gridSuccVar (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩, j))
    (k.val + 1)

public theorem soplActiveSinkClause_eq_blockNeClause (n : ℕ) [NeZero n] (j k : Fin n) :
    soplActiveSinkClause n j k =
      blockNeClause
        (gridSuccVar (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) zero_lt_one⟩, j))
        (k.val + 1) := rfl

/-- Explicit `O(log n)`-width CNF encoding `soplCNF n` of `SoPL_n` (`main.tex:1395-1409`):
every clause has width at most `4 * ptrBits n`, and an assignment satisfies `soplCNF n` iff it
has no `SoPL_n` solution (`∀ u, ¬ soplRel x u`). -/
@[expose] public def soplCNF (n : ℕ) [NeZero n] : CNF (GridVar n) :=
  let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let sinkClauses : CNF (GridVar n) :=
    (List.finRange n).flatMap fun j =>
      (List.finRange n).map fun k => soplActiveSinkClause n j k
  let outVals : List ℕ := 0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)
  let srcNonNull : CNF (GridVar n) :=
    outVals.map fun v => blockNeClause (gridSuccVar (z, z)) v
  let srcMatch : CNF (GridVar n) :=
    if h1 : 1 < n then
      (List.finRange n).flatMap fun k =>
        ((List.range (2 ^ ptrBits n)).filter (· ≠ 1)).map fun v =>
          blockNeClause (gridSuccVar (z, z)) (k.val + 1) ++
          blockNeClause (gridPredVar (⟨1, h1⟩, k)) v
    else []
  let noProperSinkMid : CNF (GridVar n) :=
    (List.finRange n).flatMap fun i =>
      if hi2 : i.val + 2 < n then
        let i1 : Fin n := ⟨i.val + 1, by omega⟩
        let i2 : Fin n := ⟨i.val + 2, hi2⟩
        (List.finRange n).flatMap fun j =>
          (List.finRange n).flatMap fun a =>
            (outVals.map fun v =>
              blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
              blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
              blockNeClause (gridSuccVar (i1, a)) v) ++
            ((List.finRange n).flatMap fun b =>
              ((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun c =>
                blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                blockNeClause (gridSuccVar (i1, a)) (b.val + 1) ++
                blockNeClause (gridPredVar (i2, b)) c)
      else []
  let noProperSinkLast : CNF (GridVar n) :=
    if hn2 : 1 < n then
      let prev : Fin n := ⟨n - 2, by omega⟩
      (List.finRange n).flatMap fun j =>
        (List.finRange n).flatMap fun a =>
          outVals.map fun v =>
            blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
            blockNeClause (gridPredVar (last, a)) (j.val + 1) ++
            blockNeClause (gridSuccVar (last, a)) v
    else []
  sinkClauses ++ srcNonNull ++ srcMatch ++ noProperSinkMid ++ noProperSinkLast

public theorem soplCNF_eq_append (n : ℕ) [NeZero n] :
    soplCNF n =
      let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      let z : Fin n := ⟨0, hn⟩
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      let sinkClauses : CNF (GridVar n) :=
        (List.finRange n).flatMap fun j =>
          (List.finRange n).map fun k => soplActiveSinkClause n j k
      let outVals : List ℕ := 0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)
      let srcNonNull : CNF (GridVar n) :=
        outVals.map fun v => blockNeClause (gridSuccVar (z, z)) v
      let srcMatch : CNF (GridVar n) :=
        if h1 : 1 < n then
          (List.finRange n).flatMap fun k =>
            ((List.range (2 ^ ptrBits n)).filter (· ≠ 1)).map fun v =>
              blockNeClause (gridSuccVar (z, z)) (k.val + 1) ++
              blockNeClause (gridPredVar (⟨1, h1⟩, k)) v
        else []
      let noProperSinkMid : CNF (GridVar n) :=
        (List.finRange n).flatMap fun i =>
          if hi2 : i.val + 2 < n then
            let i1 : Fin n := ⟨i.val + 1, by omega⟩
            let i2 : Fin n := ⟨i.val + 2, hi2⟩
            (List.finRange n).flatMap fun j =>
              (List.finRange n).flatMap fun a =>
                (outVals.map fun v =>
                  blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                  blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                  blockNeClause (gridSuccVar (i1, a)) v) ++
                ((List.finRange n).flatMap fun b =>
                  ((List.range (2 ^ ptrBits n)).filter (· ≠ a.val + 1)).map fun c =>
                    blockNeClause (gridSuccVar (i, j)) (a.val + 1) ++
                    blockNeClause (gridPredVar (i1, a)) (j.val + 1) ++
                    blockNeClause (gridSuccVar (i1, a)) (b.val + 1) ++
                    blockNeClause (gridPredVar (i2, b)) c)
          else []
      let noProperSinkLast : CNF (GridVar n) :=
        if hn2 : 1 < n then
          let prev : Fin n := ⟨n - 2, by omega⟩
          (List.finRange n).flatMap fun j =>
            (List.finRange n).flatMap fun a =>
              outVals.map fun v =>
                blockNeClause (gridSuccVar (prev, j)) (a.val + 1) ++
                blockNeClause (gridPredVar (last, a)) (j.val + 1) ++
                blockNeClause (gridSuccVar (last, a)) v
        else []
      sinkClauses ++ srcNonNull ++ srcMatch ++ noProperSinkMid ++ noProperSinkLast := rfl

/-- Every clause of `soplCNF n` has width at most `4 * ptrBits n`. -/
public theorem soplCNF_width_le (n : ℕ) [NeZero n] {c : Clause (GridVar n)}
    (hc : c ∈ soplCNF n) :
    c.length ≤ 4 * ptrBits n := by
  unfold soplCNF at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
    List.mem_cons, List.mem_filter, List.mem_range, true_and] at hc
  rcases hc with (((⟨j, k, rfl⟩ | ⟨v, _, rfl⟩) | h3) | h4) | h5
  · simp [soplActiveSinkClause, length_blockNeClause]; omega
  · simp [length_blockNeClause]; omega
  · split_ifs at h3 with h1
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter,
        List.mem_range, true_and] at h3
      rcases h3 with ⟨k, v, _, rfl⟩
      simp [length_blockNeClause]; omega
    · simp at h3
  · rcases h4 with ⟨i, hi⟩
    split_ifs at hi with hi2
    · simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
        List.mem_cons, List.mem_filter, List.mem_range, true_and] at hi
      rcases hi with ⟨j, a, ⟨v, _, rfl⟩ | ⟨b, c, _, rfl⟩⟩
      · simp [length_blockNeClause]; omega
      · simp [length_blockNeClause]; omega
    · simp at hi
  · split_ifs at h5 with hn2
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_cons,
        List.mem_filter, List.mem_range, true_and] at h5
      rcases h5 with ⟨j, a, v, _, rfl⟩
      simp [length_blockNeClause]; omega
    · simp at h5

public theorem eval_blockNeClause_decodeOpt_eq_some {n : ℕ} {V : Type*}
    (var : Fin (ptrBits n) → V) (k : Fin n) (x : V → Bool) :
    (blockNeClause var (k.val + 1)).eval x = true ↔
      decodeOpt n (fun t => x (var t)) ≠ some k := by
  rw [eval_blockNeClause_iff, ne_eq, ne_eq, decodeOpt_eq_some_iff]
  have hlt : k.val + 1 < 2 ^ ptrBits n := by
    have := lt_two_pow_ptrBits n
    omega
  rw [decodeNat_eq_iff (fun t => x (var t)) hlt]

public theorem eval_blockNeClause_outVals_iff {n : ℕ} {V : Type*}
    (var : Fin (ptrBits n) → V) (x : V → Bool) :
    (∀ v ∈ (0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)),
      (blockNeClause var v).eval x = true) ↔
    (decodeOpt n (fun t => x (var t))).isSome := by
  set b : Fin (ptrBits n) → Bool := fun t => x (var t)
  have hlt : decodeNat b < 2 ^ ptrBits n := decodeNat_lt b
  constructor
  · intro hall
    simp only [decodeOpt_eq_dite]
    have hne0 : decodeNat b ≠ 0 := by
      have h0 := hall 0 (by simp)
      rw [eval_blockNeClause_iff] at h0
      intro heq
      exact h0 ((decodeNat_eq_iff b (Nat.two_pow_pos _)).mp heq)
    have hle : decodeNat b ≤ n := by
      by_contra hgt
      have hv : decodeNat b ∈ 0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v) := by
        refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩)
        exact decide_eq_true (by omega)
      have hne := hall (decodeNat b) hv
      rw [eval_blockNeClause_iff] at hne
      exact hne ((decodeNat_eq_iff b hlt).mp rfl)
    have hcond : 0 < decodeNat b ∧ decodeNat b ≤ n := by omega
    split_ifs
    rfl
  · intro hsome v hv
    simp only [decodeOpt_eq_dite] at hsome
    split_ifs at hsome with hcond
    · rw [eval_blockNeClause_iff]
      intro heq
      have hval : decodeNat b = v := by
        have hvlt : v < 2 ^ ptrBits n := by
          simp only [List.mem_cons, List.mem_filter, List.mem_range] at hv
          rcases hv with rfl | ⟨h1, _⟩
          · exact Nat.two_pow_pos _
          · exact h1
        exact (decodeNat_eq_iff b hvlt).mpr heq
      simp only [List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
      rcases hv with rfl | ⟨_, hgt⟩ <;> omega
    · simp at hsome

private theorem eval_blockNeClause_gridSucc {n : ℕ} (u : Fin n × Fin n) (k : Fin n)
    (x : GridVar n → Bool) :
    (blockNeClause (gridSuccVar u) (k.val + 1)).eval x = true ↔ gridSucc x u ≠ some k :=
  eval_blockNeClause_decodeOpt_eq_some (gridSuccVar u) k x

private theorem eval_blockNeClause_gridPred {n : ℕ} (u : Fin n × Fin n) (k : Fin n)
    (x : GridVar n → Bool) :
    (blockNeClause (gridPredVar u) (k.val + 1)).eval x = true ↔ gridPred x u ≠ some k :=
  eval_blockNeClause_decodeOpt_eq_some (gridPredVar u) k x

private theorem eval_blockNeClause_outVals_gridSucc {n : ℕ} (u : Fin n × Fin n)
    (x : GridVar n → Bool) :
    (∀ v ∈ (0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)),
      (blockNeClause (gridSuccVar u) v).eval x = true) ↔ (gridSucc x u).isSome :=
  eval_blockNeClause_outVals_iff (gridSuccVar u) x

/-- A Boolean input `x` satisfies `soplCNF n` iff `x` has no `SoPL_n` solution. -/
public theorem eval_soplCNF_eq_true_iff (n : ℕ) [NeZero n] (x : GridVar n → Bool) :
    (soplCNF n).eval x = true ↔ ∀ u : Fin n × Fin n, ¬ soplRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  constructor
  · intro hsat u hsol
    rw [CNF.eval_eq_true_iff] at hsat
    have hmem : ∀ c ∈ soplCNF n, c.eval x = true := hsat
    rcases hsol with ⟨hu1, hu2, hnotact⟩ | ⟨hulast, hact⟩ | ⟨hnotact, hpos, a, hp, hs⟩
    · have hu : u = (z, z) := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
      subst hu
      have hs_some : (gridSucc x (z, z)).isSome := by
        rw [← eval_blockNeClause_outVals_gridSucc]
        intro v hv
        apply hmem
        unfold soplCNF
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩))))
      by_cases h1 : 1 < n
      · cases hsz : gridSucc x (z, z) with
        | none => simp [hsz] at hs_some
        | some k =>
          apply hnotact
          simp only [gridActive_iff]
          have hlt : (z, z).1.val + 1 < n := by simp [z]; omega
          simp only [hlt, ↓reduceDIte]
          refine ⟨k, hsz, ?_⟩
          rw [gridPred_eq_decodeOpt, decodeOpt_eq_some_iff]
          by_contra hne
          have hvlt : decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k) t)) < 2 ^ ptrBits n :=
            decodeNat_lt _
          have hcl_mem :
              blockNeClause (gridSuccVar (z, z)) (k.val + 1) ++
                blockNeClause (gridPredVar (⟨1, h1⟩, k))
                  (decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k) t))) ∈
              soplCNF n := by
            unfold soplCNF
            simp only [List.mem_append]
            refine Or.inl (Or.inl (Or.inr ?_))
            simp only [h1, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_finRange,
              List.mem_filter, List.mem_range, true_and]
            exact ⟨k, decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k) t)),
              ⟨hvlt, decide_eq_true (by simpa [z, gridPredVar] using hne)⟩, rfl⟩
          have hev := hmem _ hcl_mem
          rw [Clause.eval_eq_true_iff] at hev
          rcases hev with ⟨l, hl, hxl⟩
          rw [List.mem_append] at hl
          rcases hl with hl | hl
          · have : (blockNeClause (gridSuccVar (z, z)) (k.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridSucc] at this
            exact this hsz
          · have : (blockNeClause (gridPredVar (⟨1, h1⟩, k))
                (decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k) t)))).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_iff] at this
            exact this ((decodeNat_eq_iff _ hvlt).mp rfl)
      · apply hnotact
        simp only [gridActive_iff]
        have hnotlt : ¬ ((z, z).1.val + 1 < n) := by simp [z]; omega
        simp only [hnotlt, ↓reduceDIte]
        exact hs_some
    · have hu1 : u.1 = last := Fin.ext (by simp [last]; omega)
      simp only [gridActive_iff] at hact
      have hnotlt : ¬ (u.1.val + 1 < n) := by omega
      simp only [hnotlt, ↓reduceDIte] at hact
      cases hs : gridSucc x u with
      | none => simp [hs] at hact
      | some k =>
        have hcl_mem : soplActiveSinkClause n u.2 k ∈ soplCNF n := by
          unfold soplCNF
          simp only [List.mem_append]
          refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨u.2, k, rfl⟩
        have hev := hmem _ hcl_mem
        unfold soplActiveSinkClause at hev
        rw [eval_blockNeClause_gridSucc] at hev
        apply hev
        have hu_eq : (last, u.2) = u := Prod.ext hu1.symm rfl
        simpa [last, hu_eq] using hs
    · let i : Fin n := ⟨u.1.val - 1, by omega⟩
      have hu_eq : u = (⟨i.val + 1, by dsimp [i]; omega⟩, u.2) := by
        apply Prod.ext
        · apply Fin.ext; dsimp [i]; omega
        · rfl
      by_cases hi2 : i.val + 2 < n
      · have hu_succ_some : (gridSucc x u).isSome := by
          rw [← eval_blockNeClause_outVals_gridSucc]
          intro v hv
          have hcl_mem :
              blockNeClause (gridSuccVar (i, a)) (u.2.val + 1) ++
                blockNeClause (gridPredVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2)) (a.val + 1) ++
                blockNeClause (gridSuccVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2)) v ∈
              soplCNF n := by
            unfold soplCNF
            simp only [List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨i, ?_⟩
            simp only [hi2, ↓reduceDIte, List.mem_flatMap, List.mem_append, List.mem_map,
              List.mem_finRange, true_and]
            exact ⟨a, u.2, Or.inl ⟨v, hv, rfl⟩⟩
          have hev := hmem _ hcl_mem
          rw [Clause.eval_eq_true_iff] at hev
          rcases hev with ⟨l, hl, hxl⟩
          simp only [List.mem_append] at hl
          rcases hl with (hl | hl) | hl
          · have hne : (blockNeClause (gridSuccVar (i, a)) (u.2.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridSucc] at hne
            exact absurd hs hne
          · have hne : (blockNeClause (gridPredVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2))
                (a.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridPred] at hne
            exact absurd (by simpa [← hu_eq] using hp) hne
          · have : (blockNeClause (gridSuccVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2)) v).eval x =
                true := (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            simpa [← hu_eq] using this
        cases hsu : gridSucc x u with
        | none => simp [hsu] at hu_succ_some
        | some b =>
          apply hnotact
          simp only [gridActive_iff]
          have hult : u.1.val + 1 < n := by dsimp [i] at hi2; omega
          simp only [hult, ↓reduceDIte]
          refine ⟨b, hsu, ?_⟩
          rw [gridPred_eq_decodeOpt, decodeOpt_eq_some_iff]
          by_contra hne
          let i2 : Fin n := ⟨i.val + 2, hi2⟩
          have hi2_eq : (⟨u.1.val + 1, hult⟩ : Fin n) = i2 := Fin.ext (by dsimp [i, i2]; omega)
          let c := decodeNat (fun t => x (gridPredVar (i2, b) t))
          have hclt : c < 2 ^ ptrBits n := decodeNat_lt _
          have hcne : c ≠ u.2.val + 1 := by
            simpa [c, gridPredVar, ← hi2_eq] using hne
          have hcl_mem :
              blockNeClause (gridSuccVar (i, a)) (u.2.val + 1) ++
                blockNeClause (gridPredVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2)) (a.val + 1) ++
                blockNeClause (gridSuccVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2)) (b.val + 1) ++
                blockNeClause (gridPredVar (i2, b)) c ∈ soplCNF n := by
            unfold soplCNF
            simp only [List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨i, ?_⟩
            simp only [hi2, ↓reduceDIte, List.mem_flatMap, List.mem_append, List.mem_map,
              List.mem_finRange, List.mem_filter, List.mem_range, true_and]
            exact ⟨a, u.2, Or.inr ⟨b, c, ⟨hclt, by simpa using hcne⟩, rfl⟩⟩
          have hev := hmem _ hcl_mem
          rw [Clause.eval_eq_true_iff] at hev
          rcases hev with ⟨l, hl, hxl⟩
          simp only [List.mem_append] at hl
          rcases hl with ((hl | hl) | hl) | hl
          · have hne1 : (blockNeClause (gridSuccVar (i, a)) (u.2.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridSucc] at hne1
            exact absurd hs hne1
          · have hne2 : (blockNeClause (gridPredVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2))
                (a.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridPred] at hne2
            exact absurd (by simpa [← hu_eq] using hp) hne2
          · have hne3 : (blockNeClause (gridSuccVar (⟨i.val + 1, by dsimp [i]; omega⟩, u.2))
                (b.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridSucc] at hne3
            exact absurd (by simpa [← hu_eq] using hsu) hne3
          · have hne4 : (blockNeClause (gridPredVar (i2, b)) c).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_iff] at hne4
            exact hne4 ((decodeNat_eq_iff _ hclt).mp rfl)
      · have hn2 : 1 < n := by dsimp [i] at hi2; omega
        have hi_prev : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp [i] at hi2 ⊢; omega)
        have hu_last : u = (last, u.2) :=
          Prod.ext (Fin.ext (by dsimp [i, last] at hi2 ⊢; omega)) rfl
        have hu_succ_some : (gridSucc x u).isSome := by
          rw [← eval_blockNeClause_outVals_gridSucc]
          intro v hv
          have hcl_mem :
              blockNeClause (gridSuccVar (⟨n - 2, by omega⟩, a)) (u.2.val + 1) ++
                blockNeClause (gridPredVar (last, u.2)) (a.val + 1) ++
                blockNeClause (gridSuccVar (last, u.2)) v ∈ soplCNF n := by
            unfold soplCNF
            simp only [List.mem_append]
            refine Or.inr ?_
            simp only [hn2, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_finRange,
              true_and]
            exact ⟨a, u.2, v, hv, rfl⟩
          have hev := hmem _ hcl_mem
          rw [Clause.eval_eq_true_iff] at hev
          rcases hev with ⟨l, hl, hxl⟩
          simp only [List.mem_append] at hl
          rcases hl with (hl | hl) | hl
          · have hne1 : (blockNeClause (gridSuccVar (⟨n - 2, by omega⟩, a))
                (u.2.val + 1)).eval x = true := (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridSucc] at hne1
            have hs' : gridSucc x (⟨n - 2, by omega⟩, a) = some u.2 := by
              rw [← hi_prev]; exact hs
            exact absurd hs' hne1
          · have hne2 : (blockNeClause (gridPredVar (last, u.2)) (a.val + 1)).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [eval_blockNeClause_gridPred] at hne2
            have hp' : gridPred x (last, u.2) = some a := by rw [← hu_last]; exact hp
            exact absurd hp' hne2
          · have : (blockNeClause (gridSuccVar (last, u.2)) v).eval x = true :=
              (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
            rw [hu_last]
            exact this
        apply hnotact
        simp only [gridActive_iff]
        have hnotlt : ¬ (u.1.val + 1 < n) := by rw [hu_last]; simp [last]; omega
        simp only [hnotlt, ↓reduceDIte]
        exact hu_succ_some
  · intro hnosol
    exfalso
    rcases exists_soplRel x with ⟨u, hu⟩
    exact hnosol u hu

/-- `soplCNF n` is unsatisfiable. -/
public theorem not_satisfiable_soplCNF (n : ℕ) [NeZero n] : ¬ (soplCNF n).Satisfiable := by
  rintro ⟨x, hx⟩
  rw [eval_soplCNF_eq_true_iff] at hx
  rcases exists_soplRel x with ⟨u, hu⟩
  exact hx u hu

/-- Indices in `soplCNF n` corresponding to the active-sink clauses for last-row column `j`. -/
@[expose] public def soplSinkIndices (n : ℕ) [NeZero n] (j : Fin n) :
    Finset (Fin (soplCNF n).length) :=
  Finset.univ.filter fun idx => ∃ k : Fin n, (soplCNF n).get idx = soplActiveSinkClause n j k

/-- Every clause of `soplCNF n` NOT among `soplActiveSinkClause` is satisfied on any input whose
only `SoPL_n` solutions are active sinks on the last row. -/
public theorem eval_soplCNF_non_sink_of_only_active_sinks {n : ℕ} [NeZero n]
    {x : GridVar n → Bool}
    (honly : ∀ u : Fin n × Fin n, soplRel x u → u.1.val + 1 = n ∧ gridActive x u)
    {idx : Fin (soplCNF n).length}
    (hnot : ∀ j : Fin n, idx ∉ soplSinkIndices n j) :
    ((soplCNF n).get idx).eval x = true := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  set cl := (soplCNF n).get idx
  have hmem : cl ∈ soplCNF n := List.get_mem (soplCNF n) idx
  unfold soplCNF at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨j, k, heq⟩
    exfalso
    apply hnot j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, heq.symm⟩
  · simp only [List.mem_map] at h2
    rcases h2 with ⟨v, hv, heq⟩
    rw [← heq]
    have hact0 : gridActive x (z, z) := by
      by_contra hnotact
      have hsol : soplRel x (z, z) := Or.inl ⟨rfl, rfl, hnotact⟩
      exact hnotact (honly (z, z) hsol).2
    have hsome0 : (gridSucc x (z, z)).isSome := by
      simp only [gridActive_iff] at hact0
      split_ifs at hact0
      · rcases hact0 with ⟨k, hk, _⟩; simp [hk]
      · exact hact0
    exact (eval_blockNeClause_outVals_gridSucc (z, z) x).mpr hsome0 v hv
  · split_ifs at h3 with h1
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter,
        List.mem_range, true_and] at h3
      rcases h3 with ⟨k, v, ⟨hvlt, hvne⟩, heq⟩
      rw [← heq]
      have hact0 : gridActive x (z, z) := by
        by_contra hnotact
        exact hnotact (honly (z, z) (Or.inl ⟨rfl, rfl, hnotact⟩)).2
      simp only [gridActive_iff] at hact0
      have hlt : (z, z).1.val + 1 < n := by simp [z]; omega
      simp only [hlt, ↓reduceDIte] at hact0
      rcases hact0 with ⟨k₀, hsk₀, hpk₀⟩
      rw [Clause.eval_eq_true_iff]
      by_cases hkk : k = k₀
      · subst hkk
        have hne : (blockNeClause (gridPredVar (⟨1, h1⟩, k)) v).eval x = true := by
          rw [eval_blockNeClause_iff]
          intro hbit
          have hdec := (decodeNat_eq_iff _ hvlt).mpr hbit
          have hp1 : decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k) t)) = 1 :=
            (decodeOpt_eq_some_iff _ z).mp hpk₀
          have : v ≠ 1 := of_decide_eq_true hvne
          omega
        rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
        exact ⟨l, List.mem_append_right _ hl, hxl⟩
      · have hne : (blockNeClause (gridSuccVar (z, z)) (k.val + 1)).eval x = true := by
          rw [eval_blockNeClause_gridSucc]
          intro heq'
          have : k₀ = k := Option.some.inj (hsk₀.symm.trans heq')
          exact hkk this.symm
        rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
        exact ⟨l, List.mem_append_left _ hl, hxl⟩
    · simp at h3
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
    rcases h4 with ⟨i, hi⟩
    split_ifs at hi with hi2
    · simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
        List.mem_filter, List.mem_range, true_and] at hi
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      let i2 : Fin n := ⟨i.val + 2, hi2⟩
      rcases hi with ⟨j, a, ⟨v, hv, heq⟩ | ⟨b, c, ⟨hclt, hcne⟩, heq⟩⟩
      · rw [← heq]
        by_cases hedge : gridSucc x (i, j) = some a ∧ gridPred x (i1, a) = some j
        · have hact : gridActive x (i1, a) := by
            by_contra hna
            have hps : gridProperSink x (i1, a) :=
              ⟨hna, Nat.succ_pos i.val, j, hedge.2, by simpa [i1] using hedge.1⟩
            have hlast := (honly (i1, a) (Or.inr (Or.inr hps))).1
            dsimp [i1] at hlast
            omega
          simp only [gridActive_iff] at hact
          have hi1lt : (i1, a).1.val + 1 < n := by dsimp [i1]; omega
          simp only [hi1lt, ↓reduceDIte] at hact
          rcases hact with ⟨k, hsk, _⟩
          have hne :=
            (eval_blockNeClause_outVals_gridSucc (i1, a) x).mpr (by simp [hsk]) v hv
          rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
          exact (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_right _ hl, hxl⟩
        · rw [not_and_or] at hedge
          rcases hedge with hns | hnp
          · have hne : (blockNeClause (gridSuccVar (i, j)) (a.val + 1)).eval x = true :=
              (eval_blockNeClause_gridSucc (i, j) a x).mpr hns
            rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
            exact (Clause.eval_eq_true_iff x _).mpr
              ⟨l, List.mem_append_left _ (List.mem_append_left _ hl), hxl⟩
          · have hne : (blockNeClause (gridPredVar (i1, a)) (j.val + 1)).eval x = true :=
              (eval_blockNeClause_gridPred (i1, a) j x).mpr hnp
            rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
            exact (Clause.eval_eq_true_iff x _).mpr
              ⟨l, List.mem_append_left _ (List.mem_append_right _ hl), hxl⟩
      · rw [← heq]
        by_cases hedge : gridSucc x (i, j) = some a ∧ gridPred x (i1, a) = some j ∧
            gridSucc x (i1, a) = some b
        · have hact : gridActive x (i1, a) := by
            by_contra hna
            have hps : gridProperSink x (i1, a) :=
              ⟨hna, Nat.succ_pos i.val, j, hedge.2.1, by simpa [i1] using hedge.1⟩
            have hlast := (honly (i1, a) (Or.inr (Or.inr hps))).1
            dsimp [i1] at hlast
            omega
          simp only [gridActive_iff] at hact
          have hi1lt : (i1, a).1.val + 1 < n := by dsimp [i1]; omega
          simp only [hi1lt, ↓reduceDIte] at hact
          rcases hact with ⟨b', hsb', hpb'⟩
          have hbb' : b' = b := Option.some.inj (hsb'.symm.trans hedge.2.2)
          subst hbb'
          have hne : (blockNeClause (gridPredVar (i2, b')) c).eval x = true := by
            rw [eval_blockNeClause_iff]
            intro hbit
            have hdec := (decodeNat_eq_iff _ hclt).mpr hbit
            have hp_eq : decodeNat (fun t => x (gridPredVar (i2, b') t)) = a.val + 1 :=
              (decodeOpt_eq_some_iff _ a).mp (by simpa [i1, i2, gridPred_eq_decodeOpt,
                gridPredVar] using hpb')
            have : c ≠ a.val + 1 := of_decide_eq_true hcne
            omega
          rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
          exact (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_right _ hl, hxl⟩
        · by_cases h1 : gridSucc x (i, j) = some a
          · by_cases h2 : gridPred x (i1, a) = some j
            · have h3 : gridSucc x (i1, a) ≠ some b := fun h => hedge ⟨h1, h2, h⟩
              have hne := (eval_blockNeClause_gridSucc (i1, a) b x).mpr h3
              rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
              exact (Clause.eval_eq_true_iff x _).mpr
                ⟨l, List.mem_append_left _ (List.mem_append_right _ hl), hxl⟩
            · have hne := (eval_blockNeClause_gridPred (i1, a) j x).mpr h2
              rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
              exact (Clause.eval_eq_true_iff x _).mpr
                ⟨l, List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ hl)), hxl⟩
          · have hne := (eval_blockNeClause_gridSucc (i, j) a x).mpr h1
            rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
            exact (Clause.eval_eq_true_iff x _).mpr
              ⟨l, List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ hl)), hxl⟩
    · simp at hi
  · split_ifs at h5 with hn2
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h5
      let prev : Fin n := ⟨n - 2, by omega⟩
      rcases h5 with ⟨j, a, v, hv, heq⟩
      rw [← heq]
      by_cases hedge : gridSucc x (prev, j) = some a ∧ gridPred x (last, a) = some j
      · have hact : gridActive x (last, a) := by
          by_contra hna
          have hps : gridProperSink x (last, a) :=
            ⟨hna, by simp [last]; omega, j, hedge.2, by
              have hprev_eq : (⟨last.val - 1, by omega⟩ : Fin n) = prev :=
                Fin.ext (by simp [last, prev]; omega)
              rw [hprev_eq]; exact hedge.1⟩
          exact hna (honly (last, a) (Or.inr (Or.inr hps))).2
        simp only [gridActive_iff] at hact
        have hnotlt : ¬ ((last, a).1.val + 1 < n) := by simp [last]; omega
        simp only [hnotlt, ↓reduceDIte] at hact
        have hne := (eval_blockNeClause_outVals_gridSucc (last, a) x).mpr hact v hv
        rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
        exact (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_right _ hl, hxl⟩
      · rw [not_and_or] at hedge
        rcases hedge with hns | hnp
        · have hne := (eval_blockNeClause_gridSucc (prev, j) a x).mpr hns
          rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
          exact (Clause.eval_eq_true_iff x _).mpr
            ⟨l, List.mem_append_left _ (List.mem_append_left _ hl), hxl⟩
        · have hne := (eval_blockNeClause_gridPred (last, a) j x).mpr hnp
          rcases (Clause.eval_eq_true_iff x _).mp hne with ⟨l, hl, hxl⟩
          exact (Clause.eval_eq_true_iff x _).mpr
            ⟨l, List.mem_append_left _ (List.mem_append_right _ hl), hxl⟩
    · simp at h5

/-- Every individual clause `c ∈ soplCNF n` witnesses a fixed `SoPL_n` solution node `u`: whenever
`c` is falsified by `x`, `u` is a valid `SoPL_n` solution for `x`. -/
public theorem soplCNF_clause_sound_node (n : ℕ) [NeZero n] {c : Clause (GridVar n)}
    (hc : c ∈ soplCNF n) :
    ∃ u : Fin n × Fin n, ∀ x : GridVar n → Bool, c.eval x = false → soplRel x u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have happ : ∀ {c₁ c₂ : Clause (GridVar n)} {x : GridVar n → Bool},
      (c₁ ++ c₂).eval x = false → c₁.eval x = false ∧ c₂.eval x = false := by
    intro c₁ c₂ x hf
    constructor
    · rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
      rintro ⟨l, hl, hxl⟩
      have ht : (c₁ ++ c₂).eval x = true :=
        (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_left _ hl, hxl⟩
      rw [hf] at ht; exact Bool.false_ne_true ht
    · rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
      rintro ⟨l, hl, hxl⟩
      have ht : (c₁ ++ c₂).eval x = true :=
        (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_right _ hl, hxl⟩
      rw [hf] at ht; exact Bool.false_ne_true ht
  have hsucc_eq : ∀ {u : Fin n × Fin n} {k : Fin n} {x : GridVar n → Bool},
      (blockNeClause (gridSuccVar u) (k.val + 1)).eval x = false → gridSucc x u = some k := by
    intro u k x hf
    by_contra hne
    have ht := (eval_blockNeClause_gridSucc u k x).mpr hne
    rw [hf] at ht; exact Bool.false_ne_true ht
  have hpred_eq : ∀ {u : Fin n × Fin n} {k : Fin n} {x : GridVar n → Bool},
      (blockNeClause (gridPredVar u) (k.val + 1)).eval x = false → gridPred x u = some k := by
    intro u k x hf
    by_contra hne
    have ht := (eval_blockNeClause_gridPred u k x).mpr hne
    rw [hf] at ht; exact Bool.false_ne_true ht
  have hnot_some : ∀ {u : Fin n × Fin n} {v : ℕ} {x : GridVar n → Bool},
      v ∈ (0 :: (List.range (2 ^ ptrBits n)).filter (fun v => n < v)) →
      (blockNeClause (gridSuccVar u) v).eval x = false → ¬ (gridSucc x u).isSome := by
    intro u v x hv hf hsome
    have ht := (eval_blockNeClause_outVals_gridSucc u x).mpr hsome v hv
    rw [hf] at ht; exact Bool.false_ne_true ht
  unfold soplCNF at hc
  simp only [List.mem_append] at hc
  rcases hc with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨j, k, rfl⟩
    refine ⟨(last, j), fun x hf => ?_⟩
    have hs : gridSucc x (last, j) = some k := hsucc_eq hf
    refine Or.inr (Or.inl ⟨by simp [last]; omega, ?_⟩)
    simp only [gridActive_iff]
    have hnotlt : ¬ ((last, j).1.val + 1 < n) := by simp [last]; omega
    simp only [hnotlt, ↓reduceDIte, hs, Option.isSome_some]
  · simp only [List.mem_map] at h2
    rcases h2 with ⟨v, hv, rfl⟩
    refine ⟨(z, z), fun x hf => Or.inl ⟨rfl, rfl, fun hact => ?_⟩⟩
    have hns := hnot_some hv hf
    simp only [gridActive_iff] at hact
    split_ifs at hact with hlt
    · rcases hact with ⟨k, hsk, _⟩; exact hns (by rw [hsk]; rfl)
    · exact hns hact
  · split_ifs at h3 with h1
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter,
        List.mem_range, decide_eq_true_eq, true_and] at h3
      rcases h3 with ⟨k, v, ⟨hvlt, hvne⟩, rfl⟩
      refine ⟨(z, z), fun x hf => Or.inl ⟨rfl, rfl, fun hact => ?_⟩⟩
      rcases happ hf with ⟨hf1, hf2⟩
      have hs : gridSucc x (z, z) = some k := hsucc_eq hf1
      have hdec : decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k) t)) = v := by
        have hnt : ¬ (blockNeClause (gridPredVar (⟨1, h1⟩, k)) v).eval x = true := by
          rw [hf2]; exact Bool.false_ne_true
        rw [eval_blockNeClause_iff, not_not] at hnt
        exact (decodeNat_eq_iff _ hvlt).mpr hnt
      simp only [gridActive_iff] at hact
      have hlt : (z, z).1.val + 1 < n := by simp [z]; omega
      simp only [hlt, ↓reduceDIte] at hact
      rcases hact with ⟨k', hsk', hpk'⟩
      have hk' : k' = k := Option.some.inj (hsk'.symm.trans hs)
      subst hk'
      have hdec1 : decodeNat (fun t => x (gridPredVar (⟨1, h1⟩, k') t)) = 1 :=
        (decodeOpt_eq_some_iff _ z).mp (by simpa [z, gridPred_eq_decodeOpt, gridPredVar] using hpk')
      omega
    · simp at h3
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h4
    rcases h4 with ⟨i, hi⟩
    split_ifs at hi with hi2
    · let i1 : Fin n := ⟨i.val + 1, by omega⟩
      let i2 : Fin n := ⟨i.val + 2, hi2⟩
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hi
      rcases hi with ⟨j, a, ha⟩
      rw [List.mem_append] at ha
      rcases ha with ha1 | ha2
      · simp only [List.mem_map] at ha1
        rcases ha1 with ⟨v, hv, rfl⟩
        refine ⟨(i1, a), fun x hf => Or.inr (Or.inr ?_)⟩
        rcases happ hf with ⟨hf12, hf3⟩
        rcases happ hf12 with ⟨hf1, hf2⟩
        have hs : gridSucc x (i, j) = some a := hsucc_eq hf1
        have hp : gridPred x (i1, a) = some j := hpred_eq hf2
        have hns := hnot_some hv hf3
        refine ⟨fun hact => ?_, Nat.succ_pos i.val, j, hp, by simpa [i1] using hs⟩
        simp only [gridActive_iff] at hact
        have hlt : (i1, a).1.val + 1 < n := by dsimp [i1]; omega
        simp only [hlt, ↓reduceDIte] at hact
        rcases hact with ⟨b, hsb, _⟩
        exact hns (by rw [hsb]; rfl)
      · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, List.mem_filter,
          List.mem_range, decide_eq_true_eq, true_and] at ha2
        rcases ha2 with ⟨b, w, ⟨hwlt, hwne⟩, rfl⟩
        refine ⟨(i1, a), fun x hf => Or.inr (Or.inr ?_)⟩
        rcases happ hf with ⟨hf123, hf4⟩
        rcases happ hf123 with ⟨hf12, hf3⟩
        rcases happ hf12 with ⟨hf1, hf2⟩
        have hs1 : gridSucc x (i, j) = some a := hsucc_eq hf1
        have hp1 : gridPred x (i1, a) = some j := hpred_eq hf2
        have hs2 : gridSucc x (i1, a) = some b := hsucc_eq hf3
        have hdec : decodeNat (fun t => x (gridPredVar (i2, b) t)) = w := by
          have hnt : ¬ (blockNeClause (gridPredVar (i2, b)) w).eval x = true := by
            rw [hf4]; exact Bool.false_ne_true
          rw [eval_blockNeClause_iff, not_not] at hnt
          exact (decodeNat_eq_iff _ hwlt).mpr hnt
        refine ⟨fun hact => ?_, Nat.succ_pos i.val, j, hp1, by simpa [i1] using hs1⟩
        simp only [gridActive_iff] at hact
        have hlt : (i1, a).1.val + 1 < n := by dsimp [i1]; omega
        simp only [hlt, ↓reduceDIte] at hact
        rcases hact with ⟨b', hsb', hpb'⟩
        have hb' : b' = b := Option.some.inj (hsb'.symm.trans hs2)
        subst hb'
        have hdeca : decodeNat (fun t => x (gridPredVar (i2, b') t)) = a.val + 1 :=
          (decodeOpt_eq_some_iff _ a).mp (by simpa [i1, i2, gridPred_eq_decodeOpt,
            gridPredVar] using hpb')
        omega
    · simp at hi
  · split_ifs at h5 with hn2
    · let prev : Fin n := ⟨n - 2, by omega⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h5
      rcases h5 with ⟨j, a, v, hv, rfl⟩
      refine ⟨(last, a), fun x hf => Or.inr (Or.inr ?_)⟩
      rcases happ hf with ⟨hf12, hf3⟩
      rcases happ hf12 with ⟨hf1, hf2⟩
      have hs : gridSucc x (prev, j) = some a := hsucc_eq hf1
      have hp : gridPred x (last, a) = some j := hpred_eq hf2
      have hns := hnot_some hv hf3
      have hprev_eq : (⟨last.val - 1, by omega⟩ : Fin n) = prev :=
        Fin.ext (by simp [last, prev]; omega)
      refine ⟨fun hact => ?_, by simp [last]; omega, j, hp, by rw [hprev_eq]; exact hs⟩
      simp only [gridActive_iff] at hact
      have hnotlt : ¬ ((last, a).1.val + 1 < n) := by simp [last]; omega
      simp only [hnotlt, ↓reduceDIte] at hact
      exact hns hact
    · simp at h5

end

end Papers.arxiv_2205_02168
