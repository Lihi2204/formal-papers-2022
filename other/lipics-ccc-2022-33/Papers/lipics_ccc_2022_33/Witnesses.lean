/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Further Collapses in TFNP",
   lipics-ccc-2022-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_33.Defs
import Papers.lipics_ccc_2022_33.GridBasics
import CslibFrontier.Tactic.PolyTime

/-!
# Unconditional Non-Degenerate Joint Witnesses

This module constructs unconditional non-degenerate witness instances and verified solutions
(`N ≥ 2`, `M ≥ 2`, with non-empty circuit edges) for all canonical Grid problems in
`Papers.«lipics-ccc-2022-33»`: `SoD`, `SoPL`, `EoPL`, `InjPHP`, `BijPHP`, `PigeonCircuit`, and
`SoDNoMerge`.

## Main results

* `Papers.«lipics-ccc-2022-33».exists_witness_SoD`
* `Papers.«lipics-ccc-2022-33».exists_witness_SoPL`
* `Papers.«lipics-ccc-2022-33».exists_witness_EoPL`
* `Papers.«lipics-ccc-2022-33».exists_witness_InjPHP`
* `Papers.«lipics-ccc-2022-33».exists_witness_BijPHP`
* `Papers.«lipics-ccc-2022-33».exists_witness_PigeonCircuit`
* `Papers.«lipics-ccc-2022-33».exists_witness_SoDNoMerge`
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

private def witnessSuccFn (p : Nat × Nat × Nat) : Option Nat :=
  if p.2.1 = 1 ∧ p.2.2 = 1 then some 1 else none

private def witnessPredFn (p : Nat × Nat × Nat) : Option Nat :=
  if p.2.1 = 1 ∧ p.2.2 = 2 then some 1 else none

private theorem witnessSuccFn_polyTime :
    ComputableInPolyTime witnessSuccFn
      (encPair encNat (encPair encNat encNat)) (encOption encNat) := by
  unfold witnessSuccFn
  polytime

private theorem witnessPredFn_polyTime :
    ComputableInPolyTime witnessPredFn
      (encPair encNat (encPair encNat encNat)) (encOption encNat) := by
  unfold witnessPredFn
  polytime

private theorem exists_witness_grid_codes (M : ℕ) (hM : 2 ≤ M) :
    ∃ cS cP : CircuitCode,
      evalRaw 2 M cS 1 1 = some 1 ∧
      evalRaw 2 M cS 1 2 = none ∧
      evalRaw 2 M cS 2 1 = none ∧
      evalRaw 2 M cP 1 2 = some 1 := by
  have hS : ∀ (_a : ℕ) (x y v : ℕ), witnessSuccFn (0, x, y) = some v → 1 ≤ v ∧ v ≤ 2 := by
    intro _ x y v hv
    unfold witnessSuccFn at hv
    split_ifs at hv
    cases hv
    exact ⟨le_rfl, Nat.le_succ 1⟩
  have hP : ∀ (_a : ℕ) (x y v : ℕ), witnessPredFn (0, x, y) = some v → 1 ≤ v ∧ v ≤ 2 := by
    intro _ x y v hv
    unfold witnessPredFn at hv
    split_ifs at hv
    cases hv
    exact ⟨le_rfl, Nat.le_succ 1⟩
  obtain ⟨codeS, -, hevalS⟩ := exists_gridCircuitCode
    (enc := encNat) (N := fun _ => 2) (M := fun _ => M) (F := witnessSuccFn)
    (const 2) (const M) witnessSuccFn_polyTime
    (fun a x y v hv => by simpa using hS a x y v hv)
  obtain ⟨codeP, -, hevalP⟩ := exists_gridCircuitCode
    (enc := encNat) (N := fun _ => 2) (M := fun _ => M) (F := witnessPredFn)
    (const 2) (const M) witnessPredFn_polyTime
    (fun a x y v hv => by simpa using hP a x y v hv)
  refine ⟨codeS 0, codeP 0, ?_, ?_, ?_, ?_⟩
  · simpa [witnessSuccFn] using hevalS 0 1 1 (Nat.le_succ 1) (by omega)
  · simpa [witnessSuccFn] using hevalS 0 1 2 (Nat.le_succ 1) hM
  · simpa [witnessSuccFn] using hevalS 0 2 1 le_rfl (by omega)
  · simpa [witnessPredFn] using hevalP 0 1 2 (Nat.le_succ 1) hM

/-- Unconditional non-degenerate witness for `SoD` (`N = 2, M = 3`). -/
theorem exists_witness_SoD :
    ∃ (I : SoDInstance) (w : List Bool), 2 ≤ I.1.N ∧ 3 ≤ I.1.M ∧ SoD I w := by
  obtain ⟨cS, cP, hS11, hS12, -, -⟩ := exists_witness_grid_codes 3 (Nat.le_succ 2)
  let raw : GridInstance := ⟨2, 3, 1, 0, false, false, cS, cP⟩
  have hvalid : raw.IsSoD :=
    ⟨⟨Nat.zero_lt_one, Nat.le_succ 1, Nat.le_succ 2, fun _ => ⟨rfl, rfl⟩⟩,
      rfl, rfl, rfl, rfl⟩
  let I : SoDInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeGridSolution 2 3 (.interception 1 1), le_rfl, le_rfl, ?_⟩
  refine gridRel_iff.mpr ⟨.interception 1 1, rfl, isGridSolution_interception_iff.mpr
    ⟨le_rfl, Nat.le_succ 1, le_rfl, le_rfl, 1, ?_, ?_⟩⟩
  · exact succBar_eq_some_iff.mpr
      ⟨le_rfl, Nat.le_succ 1, le_rfl, le_trans (Nat.le_succ 2) le_rfl, hS11, fun h => by cases h⟩
  · cases hEv : I.1.succ 1 2 with
    | none => rfl
    | some v =>
      have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
      change evalRaw 2 3 cS 1 2 = some v at hR
      rw [hS12] at hR; cases hR

/-- Unconditional non-degenerate witness for `SoPL` (`N = 2, M = 3`). -/
theorem exists_witness_SoPL :
    ∃ (I : SoPLInstance) (w : List Bool), 2 ≤ I.1.N ∧ 3 ≤ I.1.M ∧ SoPL I w := by
  obtain ⟨cS, cP, hS11, hS12, -, hP12⟩ := exists_witness_grid_codes 3 (Nat.le_succ 2)
  let raw : GridInstance := ⟨2, 3, 1, 0, true, false, cS, cP⟩
  have hvalid : raw.IsSoPL :=
    ⟨⟨Nat.zero_lt_one, Nat.le_succ 1, Nat.le_succ 2, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl⟩
  let I : SoPLInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeGridSolution 2 3 (.interception 1 1), le_rfl, le_rfl, ?_⟩
  refine gridRel_iff.mpr ⟨.interception 1 1, rfl, isGridSolution_interception_iff.mpr
    ⟨le_rfl, Nat.le_succ 1, le_rfl, le_rfl, 1, ?_, ?_⟩⟩
  · exact succBar_eq_some_iff.mpr
      ⟨le_rfl, Nat.le_succ 1, le_rfl, le_trans (Nat.le_succ 2) le_rfl, hS11, fun _ => hP12⟩
  · cases hEv : I.1.succ 1 2 with
    | none => rfl
    | some v =>
      have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
      change evalRaw 2 3 cS 1 2 = some v at hR
      rw [hS12] at hR; cases hR

/-- Unconditional non-degenerate witness for `EoPL` (`N = 2, M = 3`). -/
theorem exists_witness_EoPL :
    ∃ (I : EoPLInstance) (w : List Bool), 2 ≤ I.1.N ∧ 3 ≤ I.1.M ∧ EoPL I w := by
  obtain ⟨cS, cP, hS11, hS12, -, hP12⟩ := exists_witness_grid_codes 3 (Nat.le_succ 2)
  let raw : GridInstance := ⟨2, 3, 1, 0, true, true, cS, cP⟩
  have hvalid : raw.IsEoPL :=
    ⟨⟨Nat.zero_lt_one, Nat.le_succ 1, Nat.le_succ 2, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl⟩
  let I : EoPLInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeGridSolution 2 3 (.interception 1 1), le_rfl, le_rfl, ?_⟩
  refine gridRel_iff.mpr ⟨.interception 1 1, rfl, isGridSolution_interception_iff.mpr
    ⟨le_rfl, Nat.le_succ 1, le_rfl, le_rfl, 1, ?_, ?_⟩⟩
  · exact succBar_eq_some_iff.mpr
      ⟨le_rfl, Nat.le_succ 1, le_rfl, le_trans (Nat.le_succ 2) le_rfl, hS11, fun _ => hP12⟩
  · cases hEv : I.1.succ 1 2 with
    | none => rfl
    | some v =>
      have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
      change evalRaw 2 3 cS 1 2 = some v at hR
      rw [hS12] at hR; cases hR

/-- Unconditional non-degenerate witness for `InjPHP` (`N = 2, M = 2, B = 1`). -/
theorem exists_witness_InjPHP :
    ∃ (I : InjPHPInstance) (w : List Bool), 2 ≤ I.1.N ∧ 2 ≤ I.1.M ∧ InjPHP I w := by
  obtain ⟨cS, cP, -, -, hS21, -⟩ := exists_witness_grid_codes 2 le_rfl
  let raw : GridInstance := ⟨2, 2, 2, 1, true, false, cS, cP⟩
  have hvalid : raw.IsInjPHP :=
    ⟨⟨Nat.lt_succ_self 1, le_rfl, le_rfl, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  let I : InjPHPInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeGridSolution 2 2 (.missingPigeon 2), le_rfl, le_rfl, ?_⟩
  refine gridRel_iff.mpr ⟨.missingPigeon 2, rfl, isGridSolution_missingPigeon_iff.mpr
    ⟨Nat.le_succ 1, le_rfl, ?_⟩⟩
  cases hEv : I.1.succ 2 1 with
  | none => rfl
  | some v =>
    have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
    change evalRaw 2 2 cS 2 1 = some v at hR
    rw [hS21] at hR; cases hR

/-- Unconditional non-degenerate witness for `BijPHP` (`N = 2, M = 2, B = 1`). -/
theorem exists_witness_BijPHP :
    ∃ (I : BijPHPInstance) (w : List Bool), 2 ≤ I.1.N ∧ 2 ≤ I.1.M ∧ BijPHP I w := by
  obtain ⟨cS, cP, -, -, hS21, -⟩ := exists_witness_grid_codes 2 le_rfl
  let raw : GridInstance := ⟨2, 2, 2, 1, true, true, cS, cP⟩
  have hvalid : raw.IsBijPHP :=
    ⟨⟨Nat.lt_succ_self 1, le_rfl, le_rfl, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  let I : BijPHPInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeGridSolution 2 2 (.missingPigeon 2), le_rfl, le_rfl, ?_⟩
  refine gridRel_iff.mpr ⟨.missingPigeon 2, rfl, isGridSolution_missingPigeon_iff.mpr
    ⟨Nat.le_succ 1, le_rfl, ?_⟩⟩
  cases hEv : I.1.succ 2 1 with
  | none => rfl
  | some v =>
    have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
    change evalRaw 2 2 cS 2 1 = some v at hR
    rw [hS21] at hR; cases hR

/-- Unconditional non-degenerate witness for `PigeonCircuit` (`N = 2, M = 2, B = 1`). -/
theorem exists_witness_PigeonCircuit :
    ∃ (I : PigeonCircuitInstance) (w : List Bool),
      2 ≤ I.1.N ∧ 2 ≤ I.1.M ∧ PigeonCircuit I w := by
  obtain ⟨cS, cP, -, -, hS21, -⟩ := exists_witness_grid_codes 2 le_rfl
  let raw : ExtGridInstance := ⟨2, 2, 2, 1, false, false, true, cS, cP⟩
  have hvalid : raw.IsPigeonCircuit :=
    ⟨⟨Nat.lt_succ_self 1, le_rfl, le_rfl, fun _ => rfl, fun h => by cases h.2⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  let I : PigeonCircuitInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeExtGridSolution 2 2 (.base (.missingPigeon 2)), le_rfl, le_rfl, ?_⟩
  refine extGridRel_iff.mpr ⟨.base (.missingPigeon 2), rfl,
    isExtGridSolution_base_iff.mpr (isGridSolution_missingPigeon_iff.mpr
      ⟨Nat.le_succ 1, le_rfl, ?_⟩)⟩
  cases hEv : I.1.toGrid.succ 2 1 with
  | none => rfl
  | some v =>
    have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
    change evalRaw 2 2 cS 2 1 = some v at hR
    rw [hS21] at hR; cases hR

/-- Unconditional non-degenerate witness for `SoDNoMerge` (`N = 2, M = 3`). -/
theorem exists_witness_SoDNoMerge :
    ∃ (I : SoDNoMergeInstance) (w : List Bool),
      2 ≤ I.1.N ∧ 3 ≤ I.1.M ∧ SoDNoMerge I w := by
  obtain ⟨cS, cP, hS11, hS12, -, -⟩ := exists_witness_grid_codes 3 (Nat.le_succ 2)
  let raw : ExtGridInstance := ⟨2, 3, 1, 0, false, false, true, cS, cP⟩
  have hvalid : raw.IsSoDNoMerge :=
    ⟨⟨Nat.zero_lt_one, Nat.le_succ 1, Nat.le_succ 2, fun _ => rfl, fun h => by cases h.2⟩,
      rfl, rfl, rfl, rfl⟩
  let I : SoDNoMergeInstance := ⟨raw, hvalid⟩
  refine ⟨I, encodeExtGridSolution 2 3 (.base (.interception 1 1)), le_rfl, le_rfl, ?_⟩
  refine extGridRel_iff.mpr ⟨.base (.interception 1 1), rfl,
    isExtGridSolution_base_iff.mpr (isGridSolution_interception_iff.mpr
      ⟨le_rfl, Nat.le_succ 1, le_rfl, le_rfl, 1, ?_, ?_⟩)⟩
  · exact succBar_eq_some_iff.mpr
      ⟨le_rfl, Nat.le_succ 1, le_rfl, le_trans (Nat.le_succ 2) le_rfl, hS11, fun h => by cases h⟩
  · cases hEv : I.1.toGrid.succ 1 2 with
    | none => rfl
    | some v =>
      have hR := (succBar_eq_some_iff.mp hEv).2.2.2.2.1
      change evalRaw 2 3 cS 1 2 = some v at hR
      rw [hS12] at hR; cases hR

end Papers.lipics_ccc_2022_33
