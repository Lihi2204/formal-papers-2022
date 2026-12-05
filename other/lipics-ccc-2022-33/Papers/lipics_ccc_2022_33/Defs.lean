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

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.PotentialLine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Core Definitions for *Further Collapses in TFNP*

This module defines the search-problem meet operator `A ⋏ B` (Section 1), the unified `Grid`
problem (Definition 3) and its canonical special cases `SoD`, `SoPL`, `EoPL`, `INJ-PHP`,
`BIJ-PHP` (Section 2), the path-pigeonhole restrictions `Path-INJ-PHP_f` and `Path-BIJ-PHP_f`
(Section 3), and the collision-extended `Grid` problem capturing `PPP`, `Pigeon-Circuit`, and
`SoD` without merging (Section 6) from Göös, Hollender, Jain, Maystre, Pires, Robere, and Tao
(CCC 2022, DOI `10.4230/LIPIcs.CCC.2022.33`).

## Main definitions

* `Papers.«lipics-ccc-2022-33».searchMeet`: meet `A ⋏ B` of two search problems.
* `Papers.«lipics-ccc-2022-33».GridInstance`, `GridSolution`, `IsGridSolution`, `Grid`:
  Definition 3 of the unified Grid problem.
* `Papers.«lipics-ccc-2022-33».SoD`, `SoPL`, `EoPL`, `InjPHP`, `BijPHP`: canonical complete
  restrictions of `Grid`.
* `Papers.«lipics-ccc-2022-33».PathInjPHP`, `PathBijPHP`: path-pigeonhole restrictions.
* `Papers.«lipics-ccc-2022-33».ExtGridInstance`, `ExtGridSolution`, `ExtGrid`, `CollidingGrid`,
  `PigeonCircuit`, `PathPigeonCircuit`, `SoDNoMerge`: Section 6 collision-extended Grid problems.
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Search problem meet (`A ⋏ B`, Section 1) -/

/-- The **meet** `R₁ ⋏ R₂` of two search problems (Section 1): given a pair of instances
`(a₁, a₂)`, output either a solution to `a₁` (tagged `false`) or a solution to `a₂` (tagged
`true`). -/
def searchMeet {α₁ α₂ : Type} (R₁ : α₁ → List Bool → Prop) (R₂ : α₂ → List Bool → Prop)
    (p : α₁ × α₂) : List Bool → Prop
  | [] => False
  | false :: w => R₁ p.1 w
  | true :: w => R₂ p.2 w

@[simp]
theorem searchMeet_nil {α₁ α₂ : Type} {R₁ : α₁ → List Bool → Prop} {R₂ : α₂ → List Bool → Prop}
    {p : α₁ × α₂} : ¬ searchMeet R₁ R₂ p [] := id

@[simp]
theorem searchMeet_false_cons {α₁ α₂ : Type} {R₁ : α₁ → List Bool → Prop}
    {R₂ : α₂ → List Bool → Prop} {p : α₁ × α₂} {w : List Bool} :
    searchMeet R₁ R₂ p (false :: w) ↔ R₁ p.1 w := Iff.rfl

@[simp]
theorem searchMeet_true_cons {α₁ α₂ : Type} {R₁ : α₁ → List Bool → Prop}
    {R₂ : α₂ → List Bool → Prop} {p : α₁ × α₂} {w : List Bool} :
    searchMeet R₁ R₂ p (true :: w) ↔ R₂ p.2 w := Iff.rfl

/-! ### Raw and syntactically consistent grid circuit evaluation -/

/-- Fixed-width binary encoding of a grid coordinate `(x, y)` on `[N] × [M]`. -/
def gridInput (N M x y : ℕ) : List Bool :=
  binaryWord N.size x ++ binaryWord M.size y

theorem gridInput_eq (N M x y : ℕ) :
    gridInput N M x y = binaryWord N.size x ++ binaryWord M.size y := by rfl

/-- Raw evaluation of a boolean circuit `code : [N] × [M] → [N] ∪ {null}` on `(x, y)`.
Outputs `some v` if the decoded binary value lies in `[N] = {1, …, N}`, and `none` (`null`)
otherwise. -/
def evalRaw (N M : ℕ) (code : CircuitCode) (x y : ℕ) : Option ℕ :=
  let v := binaryValue (evalCircuitCode N.size code (gridInput N M x y))
  if 1 ≤ v ∧ v ≤ N then some v else none

theorem evalRaw_eq (N M : ℕ) (code : CircuitCode) (x y : ℕ) :
    evalRaw N M code x y =
      let v := binaryValue (evalCircuitCode N.size code (gridInput N M x y))
      if 1 ≤ v ∧ v ≤ N then some v else none := by rfl

theorem evalRaw_eq_some_bounds {N M : ℕ} {code : CircuitCode} {x y v : ℕ}
    (h : evalRaw N M code x y = some v) : 1 ≤ v ∧ v ≤ N := by
  unfold evalRaw at h
  dsimp only at h
  split_ifs at h with hb
  · cases h; exact hb

/-- Syntactically consistent successor map `S̄` (Definition 3): returns `none` outside
`[N] × [M - 1]`, and when `r = true` returns `none` unless `P(x', y + 1) = x`. -/
def succBar (N M : ℕ) (r : Bool) (S P : CircuitCode) (x y : ℕ) : Option ℕ :=
  if 1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M then
    match evalRaw N M S x y with
    | none => none
    | some x' =>
      if r then
        if evalRaw N M P x' (y + 1) = some x then some x' else none
      else some x'
  else none

/-- Syntactically consistent predecessor map `P̄` (Definition 3): active only when `r = true` on
`[N] × {2, …, M}`, returning `some x'` iff `P(x, y) = x'` and `S(x', y - 1) = x`. -/
def predBar (N M : ℕ) (r : Bool) (S P : CircuitCode) (x y : ℕ) : Option ℕ :=
  if r = true ∧ 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M then
    match evalRaw N M P x y with
    | none => none
    | some x' =>
      if evalRaw N M S x' (y - 1) = some x then some x' else none
  else none

theorem succBar_eq (N M : ℕ) (r : Bool) (S P : CircuitCode) (x y : ℕ) :
    succBar N M r S P x y =
      if 1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M then
        match evalRaw N M S x y with
        | none => none
        | some x' =>
          if r then
            if evalRaw N M P x' (y + 1) = some x then some x' else none
          else some x'
      else none := by rfl

theorem predBar_eq (N M : ℕ) (r : Bool) (S P : CircuitCode) (x y : ℕ) :
    predBar N M r S P x y =
      if r = true ∧ 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M then
        match evalRaw N M P x y with
        | none => none
        | some x' =>
          if evalRaw N M S x' (y - 1) = some x then some x' else none
      else none := by rfl

theorem succBar_eq_some_iff {N M : ℕ} {r : Bool} {S P : CircuitCode} {x y x' : ℕ} :
    succBar N M r S P x y = some x' ↔
      1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M ∧ evalRaw N M S x y = some x' ∧
        (r = true → evalRaw N M P x' (y + 1) = some x) := by
  unfold succBar
  by_cases hdom : 1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)]
    cases hS : evalRaw N M S x y with
    | none => simp [hdom]
    | some v =>
      dsimp only
      cases r
      · simp [hdom, eq_comm]
      · by_cases hP : evalRaw N M P v (y + 1) = some x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hP)]
          constructor
          · intro hv; cases hv; exact ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2, rfl, fun _ => hP⟩
          · rintro ⟨-, -, -, -, hv, -⟩; exact hv
        · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hP)]
          simp only [reduceCtorEq, false_iff]
          rintro ⟨-, -, -, -, hv, hp⟩
          cases hv; exact hP (hp trivial)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h1, h2, h3, h4, -⟩
    exact hdom ⟨h1, h2, h3, h4⟩

theorem predBar_eq_some_iff {N M : ℕ} {r : Bool} {S P : CircuitCode} {x y x' : ℕ} :
    predBar N M r S P x y = some x' ↔
      r = true ∧ 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M ∧ evalRaw N M P x y = some x' ∧
        evalRaw N M S x' (y - 1) = some x := by
  unfold predBar
  by_cases hdom : r = true ∧ 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hdom)]
    cases hP : evalRaw N M P x y with
    | none => simp [hdom]
    | some v =>
      dsimp only
      by_cases hS : evalRaw N M S v (y - 1) = some x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)]
        constructor
        · intro hv; cases hv
          exact ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1, hdom.2.2.2.2, rfl, hS⟩
        · rintro ⟨-, -, -, -, -, hv, -⟩; exact hv
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨-, -, -, -, -, hv, hs⟩
        cases hv; exact hS hs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hdom)]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨h0, h1, h2, h3, h4, -⟩
    exact hdom ⟨h0, h1, h2, h3, h4⟩

theorem succBar_eq_some_bounds {N M : ℕ} {r : Bool} {S P : CircuitCode} {x y x' : ℕ}
    (h : succBar N M r S P x y = some x') :
    1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M ∧ 1 ≤ x' ∧ x' ≤ N := by
  obtain ⟨h1, h2, h3, h4, hS, -⟩ := succBar_eq_some_iff.mp h
  have hv := evalRaw_eq_some_bounds hS
  exact ⟨h1, h2, h3, h4, hv.1, hv.2⟩

theorem predBar_eq_some_bounds {N M : ℕ} {r : Bool} {S P : CircuitCode} {x y x' : ℕ}
    (h : predBar N M r S P x y = some x') :
    r = true ∧ 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M ∧ 1 ≤ x' ∧ x' ≤ N := by
  obtain ⟨h0, h1, h2, h3, h4, hP, -⟩ := predBar_eq_some_iff.mp h
  have hv := evalRaw_eq_some_bounds hP
  exact ⟨h0, h1, h2, h3, h4, hv.1, hv.2⟩

/-- Consistency of `succBar` and `predBar` when `r = true` (Definition 3). -/
theorem succBar_eq_some_iff_predBar_eq_some {N M : ℕ} {S P : CircuitCode} {x x' y : ℕ} :
    succBar N M true S P x y = some x' ↔ predBar N M true S P x' (y + 1) = some x := by
  rw [succBar_eq_some_iff, predBar_eq_some_iff]
  constructor
  · rintro ⟨_, _, hy1, hyM, hS, hP⟩
    have hv := evalRaw_eq_some_bounds hS
    exact ⟨rfl, hv.1, hv.2, by omega, hyM, hP rfl, by simpa using hS⟩
  · rintro ⟨_, _, _, hy2, hyM, hP, hS⟩
    have hv := evalRaw_eq_some_bounds hP
    exact ⟨hv.1, hv.2, by omega, hyM, by simpa using hS, fun _ => hP⟩

theorem succBar_injective {N M : ℕ} {S P : CircuitCode} {y x₁ x₂ x' : ℕ}
    (h₁ : succBar N M true S P x₁ y = some x') (h₂ : succBar N M true S P x₂ y = some x') :
    x₁ = x₂ := by
  rw [succBar_eq_some_iff_predBar_eq_some] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-! ### Definition 3: The Grid problem -/

/-- Raw instance of the **Grid** problem (Definition 3): dimensions `N, M`, source/sink counts
`A, B`, flags `r` (reversible) and `b` (bijective), and successor/predecessor circuits `S, P`. -/
@[ext]
structure GridInstance where
  /-- Number of rows `N`. -/
  N : ℕ
  /-- Number of columns `M`. -/
  M : ℕ
  /-- Number of distinguished starting paths `A` on column `1`. -/
  A : ℕ
  /-- Number of valid termination holes `B` on column `M`. -/
  B : ℕ
  /-- Reversibility bit `r`. -/
  r : Bool
  /-- Bijectivity bit `b`. -/
  b : Bool
  /-- Successor circuit `S : [N] × [M] → [N] ∪ {null}`. -/
  S : CircuitCode
  /-- Predecessor circuit `P : [N] × [M] → [N] ∪ {null}`. -/
  P : CircuitCode
  deriving DecidableEq, Inhabited

/-- Binary encoding of `GridInstance` (`N, M, A, B` in binary, `r, b` as booleans, `S, P` as
circuit codes). -/
enc_structure encGridInstance : GridInstance where
  N : encNat,
  M : encNat,
  A : encNat,
  B : encNat,
  r : encBool,
  b : encBool,
  S : encCode,
  P : encCode

attribute [local fun_prop]
  encGridInstance_N_polyTime encGridInstance_M_polyTime
  encGridInstance_A_polyTime encGridInstance_B_polyTime
  encGridInstance_r_polyTime encGridInstance_b_polyTime
  encGridInstance_S_polyTime encGridInstance_P_polyTime
  encGridInstance_mk_polyTime

/-- Parameter validity for a `GridInstance` (Definition 3): `N ≥ A > B ≥ 0`, `M ≥ 2`, and if
`r = false` then `b = false` and `B = 0`. -/
abbrev GridInstance.Valid (I : GridInstance) : Prop :=
  I.B < I.A ∧ I.A ≤ I.N ∧ 2 ≤ I.M ∧ (I.r = false → I.b = false ∧ I.B = 0)

/-- Consistent successor evaluation `S̄(x, y)` of a `GridInstance`. -/
abbrev GridInstance.succ (I : GridInstance) (x y : ℕ) : Option ℕ :=
  succBar I.N I.M I.r I.S I.P x y

/-- Consistent predecessor evaluation `P̄(x, y)` of a `GridInstance`. -/
abbrev GridInstance.pred (I : GridInstance) (x y : ℕ) : Option ℕ :=
  predBar I.N I.M I.r I.S I.P x y

/-- Structured witness types for solutions of the **Grid** problem (Definition 3, items 1–4b). -/
inductive GridSolution where
  /-- Item 1 (missing pigeon/source): `x ∈ [A]` with `S̄(x, 1) = null`. -/
  | missingPigeon (x : ℕ)
  /-- Item 2 (invalid hole/sink): `x ∈ [N]` with `S̄(x, M - 1) > B`. -/
  | invalidHole (x : ℕ)
  /-- Item 3 (pigeon interception/sink): `x ∈ [N], y ∈ [M - 2]` with `S̄(x, y) = x'` and
  `S̄(x', y + 1) = null`. -/
  | interception (x y : ℕ)
  /-- Item 4a (pigeon genesis/source, `r = 1, b = 1`): `(x, y) ∈ ([N] × [M - 1]) \ ([A] × {1})`
  with `S̄(x, y) ≠ null` and `P̄(x, y) = null`. -/
  | genesis (x y : ℕ)
  /-- Item 4b (empty hole/sink, `r = 1, b = 1`): `x ∈ [B]` with `P̄(x, M) = null`. -/
  | emptyHole (x : ℕ)
  deriving DecidableEq, Repr

/-- Exact Definition 3 validity predicate for a `GridSolution` on a `GridInstance`. -/
def IsGridSolution (I : GridInstance) : GridSolution → Prop
  | .missingPigeon x =>
    1 ≤ x ∧ x ≤ I.A ∧ I.succ x 1 = none
  | .invalidHole x =>
    1 ≤ x ∧ x ≤ I.N ∧ ∃ x', I.succ x (I.M - 1) = some x' ∧ I.B < x'
  | .interception x y =>
    1 ≤ x ∧ x ≤ I.N ∧ 1 ≤ y ∧ y + 2 ≤ I.M ∧
      ∃ x', I.succ x y = some x' ∧ I.succ x' (y + 1) = none
  | .genesis x y =>
    I.r = true ∧ I.b = true ∧ 1 ≤ x ∧ x ≤ I.N ∧ 1 ≤ y ∧ y + 1 ≤ I.M ∧
      ¬ (x ≤ I.A ∧ y = 1) ∧ (I.succ x y).isSome ∧ I.pred x y = none
  | .emptyHole x =>
    I.r = true ∧ I.b = true ∧ 1 ≤ x ∧ x ≤ I.B ∧ I.pred x I.M = none

theorem isGridSolution_missingPigeon_iff {I : GridInstance} {x : ℕ} :
    IsGridSolution I (.missingPigeon x) ↔ 1 ≤ x ∧ x ≤ I.A ∧ I.succ x 1 = none := Iff.rfl

theorem isGridSolution_invalidHole_iff {I : GridInstance} {x : ℕ} :
    IsGridSolution I (.invalidHole x) ↔
      1 ≤ x ∧ x ≤ I.N ∧ ∃ x', I.succ x (I.M - 1) = some x' ∧ I.B < x' := Iff.rfl

theorem isGridSolution_interception_iff {I : GridInstance} {x y : ℕ} :
    IsGridSolution I (.interception x y) ↔
      1 ≤ x ∧ x ≤ I.N ∧ 1 ≤ y ∧ y + 2 ≤ I.M ∧
        ∃ x', I.succ x y = some x' ∧ I.succ x' (y + 1) = none := Iff.rfl

theorem isGridSolution_genesis_iff {I : GridInstance} {x y : ℕ} :
    IsGridSolution I (.genesis x y) ↔
      I.r = true ∧ I.b = true ∧ 1 ≤ x ∧ x ≤ I.N ∧ 1 ≤ y ∧ y + 1 ≤ I.M ∧
        ¬ (x ≤ I.A ∧ y = 1) ∧ (I.succ x y).isSome ∧ I.pred x y = none := Iff.rfl

theorem isGridSolution_emptyHole_iff {I : GridInstance} {x : ℕ} :
    IsGridSolution I (.emptyHole x) ↔
      I.r = true ∧ I.b = true ∧ 1 ≤ x ∧ x ≤ I.B ∧ I.pred x I.M = none := Iff.rfl

/-- Fixed-width bitstring encoding of a tagged grid solution `(tag, x₁, x₂, y)` of length
`3 + 2 * N.size + M.size`. -/
def encodeSolBits (N M : ℕ) (b₀ b₁ b₂ : Bool) (x₁ x₂ y : ℕ) : List Bool :=
  [b₀, b₁, b₂] ++ binaryWord N.size x₁ ++ binaryWord N.size x₂ ++ binaryWord M.size y

theorem encodeSolBits_eq (N M : ℕ) (b₀ b₁ b₂ : Bool) (x₁ x₂ y : ℕ) :
    encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y =
      [b₀, b₁, b₂] ++ binaryWord N.size x₁ ++ binaryWord N.size x₂ ++ binaryWord M.size y := by rfl

/-- Canonical bitstring encoding of a `GridSolution` for grid dimensions `(N, M)`. -/
def encodeGridSolution (N M : ℕ) : GridSolution → List Bool
  | .missingPigeon x => encodeSolBits N M false false false x 0 0
  | .invalidHole x => encodeSolBits N M false false true x 0 0
  | .interception x y => encodeSolBits N M false true false x 0 y
  | .genesis x y => encodeSolBits N M false true true x 0 y
  | .emptyHole x => encodeSolBits N M true false false x 0 0

@[simp]
theorem encodeGridSolution_missingPigeon (N M x : ℕ) :
    encodeGridSolution N M (.missingPigeon x) = encodeSolBits N M false false false x 0 0 := by rfl

@[simp]
theorem encodeGridSolution_invalidHole (N M x : ℕ) :
    encodeGridSolution N M (.invalidHole x) = encodeSolBits N M false false true x 0 0 := by rfl

@[simp]
theorem encodeGridSolution_interception (N M x y : ℕ) :
    encodeGridSolution N M (.interception x y) = encodeSolBits N M false true false x 0 y := by rfl

@[simp]
theorem encodeGridSolution_genesis (N M x y : ℕ) :
    encodeGridSolution N M (.genesis x y) = encodeSolBits N M false true true x 0 y := by rfl

@[simp]
theorem encodeGridSolution_emptyHole (N M x : ℕ) :
    encodeGridSolution N M (.emptyHole x) = encodeSolBits N M true false false x 0 0 := by rfl

/-- Search relation of the **Grid** problem on bitstring witnesses. -/
def GridRel (I : GridInstance) (w : List Bool) : Prop :=
  ∃ s : GridSolution, encodeGridSolution I.N I.M s = w ∧ IsGridSolution I s

theorem gridRel_iff {I : GridInstance} {w : List Bool} :
    GridRel I w ↔ ∃ s : GridSolution, encodeGridSolution I.N I.M s = w ∧ IsGridSolution I s :=
  Iff.rfl

/-- Embedding of any subtype of `GridInstance` into `List Bool` via `encGridInstance`. -/
abbrev encGridSubtype (P : GridInstance → Prop) : { I : GridInstance // P I } ↪ List Bool :=
  (Function.Embedding.subtype P).trans encGridInstance

/-- Valid instances of the general **Grid** problem (Definition 3). -/
abbrev ValidGrid := { I : GridInstance // I.Valid }

/-- Encoding of `ValidGrid` instances. -/
abbrev encValidGrid : ValidGrid ↪ List Bool := encGridSubtype GridInstance.Valid

/-- The general **Grid** total search problem (Definition 3). -/
abbrev Grid (I : ValidGrid) (w : List Bool) : Prop := GridRel I.1 w

/-! ### Canonical complete special cases of `Grid` (Section 2 & Section 3) -/

/-- Parameter predicate for **Sink-of-DAG** (`SoD`): `r = 0, b = 0, A = 1, B = 0`. -/
abbrev GridInstance.IsSoD (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = false ∧ I.b = false ∧ I.A = 1 ∧ I.B = 0

/-- Parameter predicate for **Sink-of-Potential-Line** (`SoPL`): `r = 1, b = 0, A = 1, B = 0`. -/
abbrev GridInstance.IsSoPL (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = true ∧ I.b = false ∧ I.A = 1 ∧ I.B = 0

/-- Parameter predicate for **End-of-Potential-Line** (`EoPL`): `r = 1, b = 1, A = 1, B = 0`. -/
abbrev GridInstance.IsEoPL (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = true ∧ I.b = true ∧ I.A = 1 ∧ I.B = 0

/-- Parameter predicate for **Injective Pigeonhole Principle** (`INJ-PHP`):
`r = 1, b = 0, M = 2, N = A = B + 1`. -/
abbrev GridInstance.IsInjPHP (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = true ∧ I.b = false ∧ I.M = 2 ∧ I.N = I.A ∧ I.A = I.B + 1

/-- Parameter predicate for **Bijective Pigeonhole Principle** (`BIJ-PHP`):
`r = 1, b = 1, M = 2, N = A = B + 1`. -/
abbrev GridInstance.IsBijPHP (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = true ∧ I.b = true ∧ I.M = 2 ∧ I.N = I.A ∧ I.A = I.B + 1

/-- Parameter predicate for **Path-INJ-PHP_f** (Section 3): `r = 1, b = 0, A = f(B)`. -/
abbrev GridInstance.IsPathInjPHP (f : ℕ → ℕ) (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = true ∧ I.b = false ∧ I.A = f I.B

/-- Parameter predicate for **Path-BIJ-PHP_f** (Section 3): `r = 1, b = 1, A = f(B)`. -/
abbrev GridInstance.IsPathBijPHP (f : ℕ → ℕ) (I : GridInstance) : Prop :=
  I.Valid ∧ I.r = true ∧ I.b = true ∧ I.A = f I.B

/-- Instance type of Grid `SoD`. -/
abbrev SoDInstance := { I : GridInstance // I.IsSoD }
/-- Instance type of Grid `SoPL`. -/
abbrev SoPLInstance := { I : GridInstance // I.IsSoPL }
/-- Instance type of Grid `EoPL`. -/
abbrev EoPLInstance := { I : GridInstance // I.IsEoPL }
/-- Instance type of Grid `INJ-PHP`. -/
abbrev InjPHPInstance := { I : GridInstance // I.IsInjPHP }
/-- Instance type of Grid `BIJ-PHP`. -/
abbrev BijPHPInstance := { I : GridInstance // I.IsBijPHP }
/-- Instance type of Grid `Path-INJ-PHP_f`. -/
abbrev PathInjPHPInstance (f : ℕ → ℕ) := { I : GridInstance // I.IsPathInjPHP f }
/-- Instance type of Grid `Path-BIJ-PHP_f`. -/
abbrev PathBijPHPInstance (f : ℕ → ℕ) := { I : GridInstance // I.IsPathBijPHP f }

/-- Encoding of `SoDInstance`. -/
abbrev encSoD : SoDInstance ↪ List Bool := encGridSubtype GridInstance.IsSoD
/-- Encoding of `SoPLInstance`. -/
abbrev encSoPL : SoPLInstance ↪ List Bool := encGridSubtype GridInstance.IsSoPL
/-- Encoding of `EoPLInstance`. -/
abbrev encEoPL : EoPLInstance ↪ List Bool := encGridSubtype GridInstance.IsEoPL
/-- Encoding of `InjPHPInstance`. -/
abbrev encInjPHP : InjPHPInstance ↪ List Bool := encGridSubtype GridInstance.IsInjPHP
/-- Encoding of `BijPHPInstance`. -/
abbrev encBijPHP : BijPHPInstance ↪ List Bool := encGridSubtype GridInstance.IsBijPHP
/-- Encoding of `PathInjPHPInstance f`. -/
abbrev encPathInjPHP (f : ℕ → ℕ) : PathInjPHPInstance f ↪ List Bool :=
  encGridSubtype (GridInstance.IsPathInjPHP f)
/-- Encoding of `PathBijPHPInstance f`. -/
abbrev encPathBijPHP (f : ℕ → ℕ) : PathBijPHPInstance f ↪ List Bool :=
  encGridSubtype (GridInstance.IsPathBijPHP f)

/-- Grid **Sink-of-DAG** (`SoD`, Section 2). -/
abbrev SoD (I : SoDInstance) (w : List Bool) : Prop := GridRel I.1 w
/-- Grid **Sink-of-Potential-Line** (`SoPL`, Section 2). -/
abbrev SoPL (I : SoPLInstance) (w : List Bool) : Prop := GridRel I.1 w
/-- Grid **End-of-Potential-Line** (`EoPL`, Section 2). -/
abbrev EoPL (I : EoPLInstance) (w : List Bool) : Prop := GridRel I.1 w
/-- Grid **Injective Pigeonhole Principle** (`INJ-PHP`, Section 2). -/
abbrev InjPHP (I : InjPHPInstance) (w : List Bool) : Prop := GridRel I.1 w
/-- Grid **Bijective Pigeonhole Principle** (`BIJ-PHP`, Section 2). -/
abbrev BijPHP (I : BijPHPInstance) (w : List Bool) : Prop := GridRel I.1 w
/-- Grid **Path-INJ-PHP_f** (Section 3). -/
abbrev PathInjPHP (f : ℕ → ℕ) (I : PathInjPHPInstance f) (w : List Bool) : Prop := GridRel I.1 w
/-- Grid **Path-BIJ-PHP_f** (Section 3). -/
abbrev PathBijPHP (f : ℕ → ℕ) (I : PathBijPHPInstance f) (w : List Bool) : Prop := GridRel I.1 w

/-! ### Section 6: Extended Grid problem with collision bit `c` -/

/-- Extended **Grid** instance (Section 6), adding the collision bit `c ∈ {0, 1}`. -/
@[ext]
structure ExtGridInstance where
  /-- Number of rows `N`. -/
  N : ℕ
  /-- Number of columns `M`. -/
  M : ℕ
  /-- Number of starting paths `A`. -/
  A : ℕ
  /-- Number of valid termination holes `B`. -/
  B : ℕ
  /-- Reversibility bit `r`. -/
  r : Bool
  /-- Bijectivity bit `b`. -/
  b : Bool
  /-- Collision bit `c`. -/
  c : Bool
  /-- Successor circuit `S`. -/
  S : CircuitCode
  /-- Predecessor circuit `P`. -/
  P : CircuitCode
  deriving DecidableEq, Inhabited

/-- Binary encoding of `ExtGridInstance`. -/
enc_structure encExtGridInstance : ExtGridInstance where
  N : encNat,
  M : encNat,
  A : encNat,
  B : encNat,
  r : encBool,
  b : encBool,
  c : encBool,
  S : encCode,
  P : encCode

attribute [local fun_prop]
  encExtGridInstance_N_polyTime encExtGridInstance_M_polyTime
  encExtGridInstance_A_polyTime encExtGridInstance_B_polyTime
  encExtGridInstance_r_polyTime encExtGridInstance_b_polyTime
  encExtGridInstance_c_polyTime encExtGridInstance_S_polyTime
  encExtGridInstance_P_polyTime encExtGridInstance_mk_polyTime

/-- Parameter validity for `ExtGridInstance` (Section 6): `N ≥ A > B ≥ 0`, `M ≥ 2`, if `r = 0`
then `b = 0`, and if `r = 0` and `c = 0` then `B = 0`. -/
abbrev ExtGridInstance.Valid (I : ExtGridInstance) : Prop :=
  I.B < I.A ∧ I.A ≤ I.N ∧ 2 ≤ I.M ∧
    (I.r = false → I.b = false) ∧ (I.r = false ∧ I.c = false → I.B = 0)

/-- Consistent successor evaluation `S̄(x, y)` of an `ExtGridInstance`. -/
abbrev ExtGridInstance.succ (I : ExtGridInstance) (x y : ℕ) : Option ℕ :=
  succBar I.N I.M I.r I.S I.P x y

/-- Consistent predecessor evaluation `P̄(x, y)` of an `ExtGridInstance`. -/
abbrev ExtGridInstance.pred (I : ExtGridInstance) (x y : ℕ) : Option ℕ :=
  predBar I.N I.M I.r I.S I.P x y

/-- Forget the collision bit to obtain a base `GridInstance`. -/
abbrev ExtGridInstance.toGrid (I : ExtGridInstance) : GridInstance :=
  ⟨I.N, I.M, I.A, I.B, I.r, I.b, I.S, I.P⟩

/-- Solution witnesses for the collision-extended **Grid** problem (Section 6, items 1–5). -/
inductive ExtGridSolution where
  /-- Any Definition 3 solution (items 1–4b). -/
  | base (s : GridSolution)
  /-- Item 5 (pigeon collision/merging, `r = 0, c = 1`): distinct `x₁, x₂ ∈ [N]` and `y ∈ [M - 1]`
  with `S(x₁, y) = S(x₂, y) ≠ null`. -/
  | collision (x₁ x₂ y : ℕ)
  deriving DecidableEq, Repr

/-- Exact Section 6 validity predicate for an `ExtGridSolution`. -/
def IsExtGridSolution (I : ExtGridInstance) : ExtGridSolution → Prop
  | .base s => IsGridSolution I.toGrid s
  | .collision x₁ x₂ y =>
    I.r = false ∧ I.c = true ∧ 1 ≤ x₁ ∧ x₁ ≤ I.N ∧ 1 ≤ x₂ ∧ x₂ ≤ I.N ∧
      1 ≤ y ∧ y + 1 ≤ I.M ∧ x₁ ≠ x₂ ∧ ∃ x', I.succ x₁ y = some x' ∧ I.succ x₂ y = some x'

theorem isExtGridSolution_base_iff {I : ExtGridInstance} {s : GridSolution} :
    IsExtGridSolution I (.base s) ↔ IsGridSolution I.toGrid s := Iff.rfl

theorem isExtGridSolution_collision_iff {I : ExtGridInstance} {x₁ x₂ y : ℕ} :
    IsExtGridSolution I (.collision x₁ x₂ y) ↔
      I.r = false ∧ I.c = true ∧ 1 ≤ x₁ ∧ x₁ ≤ I.N ∧ 1 ≤ x₂ ∧ x₂ ≤ I.N ∧
        1 ≤ y ∧ y + 1 ≤ I.M ∧ x₁ ≠ x₂ ∧
          ∃ x', I.succ x₁ y = some x' ∧ I.succ x₂ y = some x' := Iff.rfl

/-- Canonical bitstring encoding of an `ExtGridSolution` (length `3 + 2 * N.size + M.size`). -/
def encodeExtGridSolution (N M : ℕ) : ExtGridSolution → List Bool
  | .base s => encodeGridSolution N M s
  | .collision x₁ x₂ y => encodeSolBits N M true false true x₁ x₂ y

@[simp]
theorem encodeExtGridSolution_base (N M : ℕ) (s : GridSolution) :
    encodeExtGridSolution N M (.base s) = encodeGridSolution N M s := by rfl

@[simp]
theorem encodeExtGridSolution_collision (N M x₁ x₂ y : ℕ) :
    encodeExtGridSolution N M (.collision x₁ x₂ y) =
      encodeSolBits N M true false true x₁ x₂ y := by rfl

/-- Search relation of the collision-extended **Grid** problem. -/
def ExtGridRel (I : ExtGridInstance) (w : List Bool) : Prop :=
  ∃ s : ExtGridSolution, encodeExtGridSolution I.N I.M s = w ∧ IsExtGridSolution I s

theorem extGridRel_iff {I : ExtGridInstance} {w : List Bool} :
    ExtGridRel I w ↔
      ∃ s : ExtGridSolution, encodeExtGridSolution I.N I.M s = w ∧ IsExtGridSolution I s :=
  Iff.rfl

/-- Embedding of any subtype of `ExtGridInstance` into `List Bool`. -/
abbrev encExtGridSubtype (P : ExtGridInstance → Prop) :
    { I : ExtGridInstance // P I } ↪ List Bool :=
  (Function.Embedding.subtype P).trans encExtGridInstance

/-- Extended Grid with `r = 0, c = 1` (Section 6: lies in `PPP`). -/
abbrev ExtGridInstance.IsCollidingGrid (I : ExtGridInstance) : Prop :=
  I.Valid ∧ I.r = false ∧ I.c = true

/-- **Pigeon-Circuit** (Section 6): `r = 0, c = 1, M = 2, N = A = B + 1` (`PPP`-complete). -/
abbrev ExtGridInstance.IsPigeonCircuit (I : ExtGridInstance) : Prop :=
  I.Valid ∧ I.r = false ∧ I.c = true ∧ I.M = 2 ∧ I.N = I.A ∧ I.A = I.B + 1

/-- Path version of **Pigeon-Circuit** (Section 6): `r = 0, c = 1, A = f(B)`. -/
abbrev ExtGridInstance.IsPathPigeonCircuit (f : ℕ → ℕ) (I : ExtGridInstance) : Prop :=
  I.Valid ∧ I.r = false ∧ I.c = true ∧ I.A = f I.B

/-- **SoD without merging** (Section 6): `r = 0, c = 1, A = 1, B = 0` (`PLS ∩ PPP`-complete). -/
abbrev ExtGridInstance.IsSoDNoMerge (I : ExtGridInstance) : Prop :=
  I.Valid ∧ I.r = false ∧ I.c = true ∧ I.A = 1 ∧ I.B = 0

/-- Valid instances of the collision-extended Grid problem. -/
abbrev ValidExtGrid := { I : ExtGridInstance // I.Valid }
/-- Instance type of `CollidingGrid` (`r = 0, c = 1`). -/
abbrev CollidingGridInstance := { I : ExtGridInstance // I.IsCollidingGrid }
/-- Instance type of `Pigeon-Circuit`. -/
abbrev PigeonCircuitInstance := { I : ExtGridInstance // I.IsPigeonCircuit }
/-- Instance type of `Path-Pigeon-Circuit_f`. -/
abbrev PathPigeonCircuitInstance (f : ℕ → ℕ) := { I : ExtGridInstance // I.IsPathPigeonCircuit f }
/-- Instance type of `SoD` without merging. -/
abbrev SoDNoMergeInstance := { I : ExtGridInstance // I.IsSoDNoMerge }

/-- Encoding of `ValidExtGrid`. -/
abbrev encValidExtGrid : ValidExtGrid ↪ List Bool := encExtGridSubtype ExtGridInstance.Valid
/-- Encoding of `CollidingGridInstance`. -/
abbrev encCollidingGrid : CollidingGridInstance ↪ List Bool :=
  encExtGridSubtype ExtGridInstance.IsCollidingGrid
/-- Encoding of `PigeonCircuitInstance`. -/
abbrev encPigeonCircuit : PigeonCircuitInstance ↪ List Bool :=
  encExtGridSubtype ExtGridInstance.IsPigeonCircuit
/-- Encoding of `PathPigeonCircuitInstance f`. -/
abbrev encPathPigeonCircuit (f : ℕ → ℕ) : PathPigeonCircuitInstance f ↪ List Bool :=
  encExtGridSubtype (ExtGridInstance.IsPathPigeonCircuit f)
/-- Encoding of `SoDNoMergeInstance`. -/
abbrev encSoDNoMerge : SoDNoMergeInstance ↪ List Bool :=
  encExtGridSubtype ExtGridInstance.IsSoDNoMerge

/-- General collision-extended **Grid** search problem (Section 6). -/
abbrev ExtGrid (I : ValidExtGrid) (w : List Bool) : Prop := ExtGridRel I.1 w
/-- Extended Grid with `r = 0, c = 1` (Section 6). -/
abbrev CollidingGrid (I : CollidingGridInstance) (w : List Bool) : Prop := ExtGridRel I.1 w
/-- **Pigeon-Circuit** search problem (Section 6). -/
abbrev PigeonCircuit (I : PigeonCircuitInstance) (w : List Bool) : Prop := ExtGridRel I.1 w
/-- **Path-Pigeon-Circuit_f** search problem (Section 6). -/
abbrev PathPigeonCircuit (f : ℕ → ℕ) (I : PathPigeonCircuitInstance f) (w : List Bool) : Prop :=
  ExtGridRel I.1 w
/-- **SoD without merging** search problem (Section 6). -/
abbrev SoDNoMerge (I : SoDNoMergeInstance) (w : List Bool) : Prop := ExtGridRel I.1 w

end Papers.lipics_ccc_2022_33
