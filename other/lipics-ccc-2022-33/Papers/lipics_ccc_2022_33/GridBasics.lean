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
import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Size

/-!
# Foundations for the Grid Problem and Search-Problem Meets

This module establishes the foundational properties of `searchMeet`, `Grid`, and `ExtGrid` used
across all reductions in Göös et al. (CCC 2022):

* Polynomial-time computability of subtype embeddings, `evalRaw`, `succBar`, `predBar`, and
  fixed-width solution encoders/decoders.
* Uniform polynomial-time circuit compilation (`exists_gridCircuitCode`) compiling any
  polynomial-time grid transition function `F : α × ℕ × ℕ → Option ℕ` into a `CircuitCode`.
* `FNP` membership and totality (`IsTotalSearch`) of `Grid`, `ExtGrid`, and all canonical
  restrictions (`SoD`, `SoPL`, `EoPL`, `InjPHP`, `BijPHP`, `PathInjPHP`, `PathBijPHP`,
  `CollidingGrid`, `PigeonCircuit`, `PathPigeonCircuit`, `SoDNoMerge`).
* Meet completeness (`searchReducible_searchMeet`, `subset_of_searchMeet_reducible`).
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Subtype encoding & polytime combinators -/

/-- Projection from a `GridInstance` subtype is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gridSubtype_val {P : GridInstance → Prop} :
    ComputableInPolyTime (Subtype.val : { I : GridInstance // P I } → GridInstance)
      (encGridSubtype P) encGridInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projection from an `ExtGridInstance` subtype is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_extGridSubtype_val {P : ExtGridInstance → Prop} :
    ComputableInPolyTime (Subtype.val : { I : ExtGridInstance // P I } → ExtGridInstance)
      (encExtGridSubtype P) encExtGridInstance :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Lifting a polynomial-time map into a subtype encoded via `Function.Embedding.subtype` is
polynomial-time. -/
theorem computableInPolyTime_subtype_mk {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : β → Prop} {f : α → β} (hf : ComputableInPolyTime f encA encB) (hP : ∀ a, P (f a)) :
    ComputableInPolyTime (fun a => (⟨f a, hP a⟩ : { b : β // P b })) encA
      ((Function.Embedding.subtype P).trans encB) := by
  rcases hf with ⟨T, S, hT, hS, k, State, inst, tm, h⟩
  exact ⟨T, S, hT, hS, k, State, inst, tm, h⟩

/-- Lifting a polynomial-time map into a `GridInstance` subtype is polynomial-time. -/
theorem computableInPolyTime_gridSubtype_mk {α : Type} {enc : α ↪ List Bool}
    {P : GridInstance → Prop} {f : α → GridInstance}
    (hf : ComputableInPolyTime f enc encGridInstance) (hP : ∀ a, P (f a)) :
    ComputableInPolyTime (fun a => (⟨f a, hP a⟩ : { I : GridInstance // P I }))
      enc (encGridSubtype P) :=
  computableInPolyTime_subtype_mk hf hP

/-- Lifting a polynomial-time map into an `ExtGridInstance` subtype is polynomial-time. -/
theorem computableInPolyTime_extGridSubtype_mk {α : Type} {enc : α ↪ List Bool}
    {P : ExtGridInstance → Prop} {f : α → ExtGridInstance}
    (hf : ComputableInPolyTime f enc encExtGridInstance) (hP : ∀ a, P (f a)) :
    ComputableInPolyTime (fun a => (⟨f a, hP a⟩ : { I : ExtGridInstance // P I }))
      enc (encExtGridSubtype P) :=
  computableInPolyTime_subtype_mk hf hP

/-! ### Fixed-width binary word & solution bitstring helpers -/

theorem length_encodeSolBits (N M : ℕ) (b₀ b₁ b₂ : Bool) (x₁ x₂ y : ℕ)
    (hx₁ : x₁ ≤ N) (hx₂ : x₂ ≤ N) (hy : y ≤ M) :
    (encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y).length = 3 + 2 * N.size + M.size := by
  have hl1 : (binaryWord N.size x₁).length = N.size :=
    length_binaryWord (hx₁.trans_lt (Nat.lt_size_self N))
  have hl2 : (binaryWord N.size x₂).length = N.size :=
    length_binaryWord (hx₂.trans_lt (Nat.lt_size_self N))
  have hl3 : (binaryWord M.size y).length = M.size :=
    length_binaryWord (hy.trans_lt (Nat.lt_size_self M))
  rw [encodeSolBits_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, hl1, hl2, hl3]
  omega

/-- Extract the 3-bit tag of an encoded grid solution. -/
def decodeSolTag (w : List Bool) : Bool × Bool × Bool :=
  (w.getD 0 false, w.getD 1 false, w.getD 2 false)

/-- Extract the first row coordinate `x₁` from an encoded grid solution. -/
def decodeSolX1 (N : ℕ) (w : List Bool) : ℕ :=
  binaryValue ((w.drop 3).take N.size)

/-- Extract the second row coordinate `x₂` from an encoded grid solution. -/
def decodeSolX2 (N : ℕ) (w : List Bool) : ℕ :=
  binaryValue ((w.drop (3 + N.size)).take N.size)

/-- Extract the column coordinate `y` from an encoded grid solution. -/
def decodeSolY (N : ℕ) (w : List Bool) : ℕ :=
  binaryValue (w.drop (3 + 2 * N.size))

theorem decodeSolTag_eq (w : List Bool) :
    decodeSolTag w = (w.getD 0 false, w.getD 1 false, w.getD 2 false) := by rfl

theorem decodeSolX1_eq (N : ℕ) (w : List Bool) :
    decodeSolX1 N w = binaryValue ((w.drop 3).take N.size) := by rfl

theorem decodeSolX2_eq (N : ℕ) (w : List Bool) :
    decodeSolX2 N w = binaryValue ((w.drop (3 + N.size)).take N.size) := by rfl

theorem decodeSolY_eq (N : ℕ) (w : List Bool) :
    decodeSolY N w = binaryValue (w.drop (3 + 2 * N.size)) := by rfl

theorem decodeSolBits_roundtrip {N M : ℕ} {b₀ b₁ b₂ : Bool} {x₁ x₂ y : ℕ}
    (hx₁ : x₁ ≤ N) (hx₂ : x₂ ≤ N) (_hy : y ≤ M) :
    let w := encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y
    decodeSolTag w = (b₀, b₁, b₂) ∧
      decodeSolX1 N w = x₁ ∧ decodeSolX2 N w = x₂ ∧ decodeSolY N w = y := by
  have hl1 : (binaryWord N.size x₁).length = N.size :=
    length_binaryWord (hx₁.trans_lt (Nat.lt_size_self N))
  have hl2 : (binaryWord N.size x₂).length = N.size :=
    length_binaryWord (hx₂.trans_lt (Nat.lt_size_self N))
  have htag : decodeSolTag (encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y) = (b₀, b₁, b₂) := by
    rw [decodeSolTag_eq, encodeSolBits_eq]; simp
  have hx1' : decodeSolX1 N (encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y) = x₁ := by
    rw [decodeSolX1_eq, encodeSolBits_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons,
      List.drop_zero]
    rw [List.take_left' hl1, binaryValue_binaryWord]
  have hx2' : decodeSolX2 N (encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y) = x₂ := by
    rw [decodeSolX2_eq, encodeSolBits_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
      List.drop_zero, List.drop_left' hl1, List.take_left' hl2, binaryValue_binaryWord]
  have hy' : decodeSolY N (encodeSolBits N M b₀ b₁ b₂ x₁ x₂ y) = y := by
    rw [decodeSolY_eq, encodeSolBits_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [show 3 + 2 * N.size = (3 + N.size) + N.size by omega, ← List.drop_drop, ← List.drop_drop,
      List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
      List.drop_left' hl1, List.drop_left' hl2, binaryValue_binaryWord]
  exact ⟨htag, hx1', hx2', hy'⟩

theorem isGridSolution_bounds {I : GridInstance} (hV : I.Valid) {s : GridSolution}
    (hs : IsGridSolution I s) :
    match s with
    | .missingPigeon x => x ≤ I.N
    | .invalidHole x => x ≤ I.N
    | .interception x y => x ≤ I.N ∧ y ≤ I.M
    | .genesis x y => x ≤ I.N ∧ y ≤ I.M
    | .emptyHole x => x ≤ I.N := by
  rcases hV with ⟨hBA, hAN, _hM, _⟩
  cases s with
  | missingPigeon x =>
    rw [isGridSolution_missingPigeon_iff] at hs; exact hs.2.1.trans hAN
  | invalidHole x =>
    rw [isGridSolution_invalidHole_iff] at hs; exact hs.2.1
  | interception x y =>
    rw [isGridSolution_interception_iff] at hs; exact ⟨hs.2.1, by omega⟩
  | genesis x y =>
    rw [isGridSolution_genesis_iff] at hs; exact ⟨hs.2.2.2.1, by omega⟩
  | emptyHole x =>
    rw [isGridSolution_emptyHole_iff] at hs; exact hs.2.2.2.1.trans (hBA.le.trans hAN)

theorem isExtGridSolution_bounds {I : ExtGridInstance} (hV : I.Valid) {s : ExtGridSolution}
    (hs : IsExtGridSolution I s) :
    match s with
    | .base (.missingPigeon x) => x ≤ I.N
    | .base (.invalidHole x) => x ≤ I.N
    | .base (.interception x y) => x ≤ I.N ∧ y ≤ I.M
    | .base (.genesis x y) => x ≤ I.N ∧ y ≤ I.M
    | .base (.emptyHole x) => x ≤ I.N
    | .collision x₁ x₂ y => x₁ ≤ I.N ∧ x₂ ≤ I.N ∧ y ≤ I.M := by
  rcases hV with ⟨hBA, hAN, _hM, _, _⟩
  cases s with
  | base sb =>
    rw [isExtGridSolution_base_iff] at hs
    cases sb with
    | missingPigeon x =>
      rw [isGridSolution_missingPigeon_iff] at hs; exact hs.2.1.trans hAN
    | invalidHole x =>
      rw [isGridSolution_invalidHole_iff] at hs; exact hs.2.1
    | interception x y =>
      rw [isGridSolution_interception_iff] at hs; dsimp only at hs; exact ⟨hs.2.1, by omega⟩
    | genesis x y =>
      rw [isGridSolution_genesis_iff] at hs; dsimp only at hs; exact ⟨hs.2.2.2.1, by omega⟩
    | emptyHole x =>
      rw [isGridSolution_emptyHole_iff] at hs; exact hs.2.2.2.1.trans (hBA.le.trans hAN)
  | collision x₁ x₂ y =>
    rw [isExtGridSolution_collision_iff] at hs
    exact ⟨hs.2.2.2.1, hs.2.2.2.2.2.1, by omega⟩

theorem encodeSolBits_reconstruct {N M : ℕ} {w : List Bool}
    (hlen : w.length = 3 + 2 * N.size + M.size) :
    encodeSolBits N M (w.getD 0 false) (w.getD 1 false) (w.getD 2 false)
      (decodeSolX1 N w) (decodeSolX2 N w) (decodeSolY N w) = w := by
  have hbw : ∀ (k : ℕ) (u : List Bool), u.length = k → binaryWord k (binaryValue u) = u := by
    intro k u hu
    exact binaryValue_injective_of_length_eq
      ((length_binaryWord (hu ▸ binaryValue_lt_two_pow u)).trans hu.symm)
      (binaryValue_binaryWord k (binaryValue u))
  have hl1 : ((w.drop 3).take N.size).length = N.size := by simp [hlen]; omega
  have hl2 : ((w.drop (3 + N.size)).take N.size).length = N.size := by simp [hlen]; omega
  have hl3 : (w.drop (3 + 2 * N.size)).length = M.size := by simp [hlen]
  rw [encodeSolBits_eq, decodeSolX1_eq, decodeSolX2_eq, decodeSolY_eq]
  rw [hbw N.size _ hl1, hbw N.size _ hl2, hbw M.size _ hl3]
  have h3 : [w.getD 0 false, w.getD 1 false, w.getD 2 false] = w.take 3 := by
    rcases w with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp
  rw [h3]
  have hsplit1 : w.take 3 ++ (w.drop 3).take N.size = w.take (3 + N.size) :=
    (List.take_add (i := 3) (j := N.size) (l := w)).symm
  have hsplit2 : w.take (3 + N.size) ++ (w.drop (3 + N.size)).take N.size =
      w.take (3 + 2 * N.size) := by
    rw [show 3 + 2 * N.size = (3 + N.size) + N.size by omega]
    exact (List.take_add (i := 3 + N.size) (j := N.size) (l := w)).symm
  rw [hsplit1, hsplit2, List.take_append_drop]

/-! ### Polynomial-time computability of grid evaluation and solution encoding -/

@[fun_prop]
theorem computableInPolyTime_gridInput {α : Type} {enc : α ↪ List Bool}
    {N M x y : α → ℕ}
    (hN : ComputableInPolyTime N enc encNat) (hM : ComputableInPolyTime M enc encNat)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => gridInput (N a) (M a) (x a) (y a)) enc encBits := by
  have heq : (fun a => gridInput (N a) (M a) (x a) (y a)) =
      fun a => binaryWord (N a).size (x a) ++ binaryWord (M a).size (y a) := by
    funext a; exact gridInput_eq _ _ _ _
  rw [heq]
  exact bitsAppend
    (binaryWord_polyTime (binary_size.comp hN) hx)
    (binaryWord_polyTime (binary_size.comp hM) hy)

@[fun_prop]
theorem computableInPolyTime_evalRaw {α : Type} {enc : α ↪ List Bool}
    {N M x y : α → ℕ} {code : α → CircuitCode}
    (hN : ComputableInPolyTime N enc encNat) (hM : ComputableInPolyTime M enc encNat)
    (hcode : ComputableInPolyTime code enc encCode)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => evalRaw (N a) (M a) (code a) (x a) (y a))
      enc (encOption encNat) := by
  have heq : (fun a => evalRaw (N a) (M a) (code a) (x a) (y a)) = fun a =>
      let v := binaryValue (evalCircuitCode (N a).size (code a)
        (gridInput (N a) (M a) (x a) (y a)))
      if decide (1 ≤ v) && decide (v ≤ N a) then some v else none := by
    funext a; rw [evalRaw_eq]; dsimp only; simp [Bool.and_eq_true]
  rw [heq]
  have hv : ComputableInPolyTime
      (fun a => binaryValue (evalCircuitCode (N a).size (code a)
        (gridInput (N a) (M a) (x a) (y a)))) enc encNat :=
    computableInPolyTime_binaryValue_comp
      (computableInPolyTime_evalCircuitCode (binary_size.comp hN) hcode
        (computableInPolyTime_gridInput hN hM hx hy))
  polytime

@[fun_prop]
theorem computableInPolyTime_succBar {α : Type} {enc : α ↪ List Bool}
    {N M x y : α → ℕ} {r : α → Bool} {S P : α → CircuitCode}
    (hN : ComputableInPolyTime N enc encNat) (hM : ComputableInPolyTime M enc encNat)
    (hr : ComputableInPolyTime r enc encBool)
    (hS : ComputableInPolyTime S enc encCode) (hP : ComputableInPolyTime P enc encCode)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => succBar (N a) (M a) (r a) (S a) (P a) (x a) (y a))
      enc (encOption encNat) := by
  have heq : (fun a => succBar (N a) (M a) (r a) (S a) (P a) (x a) (y a)) = fun a =>
      if decide (1 ≤ x a) && decide (x a ≤ N a) &&
          decide (1 ≤ y a) && decide (y a + 1 ≤ M a) then
        (evalRaw (N a) (M a) (S a) (x a) (y a)).elim none fun x' =>
          if r a then
            let p := evalRaw (N a) (M a) (P a) x' (y a + 1)
            if p.isSome && decide (p.getD 0 = x a) then some x' else none
          else some x'
      else none := by
    funext a; rw [succBar_eq]
    by_cases hd : 1 ≤ x a ∧ x a ≤ N a ∧ 1 ≤ y a ∧ y a + 1 ≤ M a
    · simp only [hd, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      cases evalRaw (N a) (M a) (S a) (x a) (y a) with
      | none => rfl
      | some x' =>
        simp only [Option.elim_some]
        cases r a <;> simp only [Bool.false_eq_true, ↓reduceIte]
        cases evalRaw (N a) (M a) (P a) x' (y a + 1) <;> simp
    · have hdf : ¬ ((decide (1 ≤ x a) && decide (x a ≤ N a) &&
          decide (1 ≤ y a) && decide (y a + 1 ≤ M a)) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hd ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hd),
        ite_eq_right_of_eq_false _ _ (eq_false hdf)]
  rw [heq]
  have hSval := computableInPolyTime_evalRaw hN hM hS hx hy
  have hPval : ComputableInPolyTime
      (fun p : α × ℕ => evalRaw (N p.1) (M p.1) (P p.1) p.2 (y p.1 + 1))
      (encPair enc encNat) (encOption encNat) :=
    computableInPolyTime_evalRaw (hN.comp (fst _ _)) (hM.comp (fst _ _))
      (hP.comp (fst _ _)) (snd _ _) (binary_add' (hy.comp (fst _ _)) (const 1))
  polytime

@[fun_prop]
theorem computableInPolyTime_predBar {α : Type} {enc : α ↪ List Bool}
    {N M x y : α → ℕ} {r : α → Bool} {S P : α → CircuitCode}
    (hN : ComputableInPolyTime N enc encNat) (hM : ComputableInPolyTime M enc encNat)
    (hr : ComputableInPolyTime r enc encBool)
    (hS : ComputableInPolyTime S enc encCode) (hP : ComputableInPolyTime P enc encCode)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => predBar (N a) (M a) (r a) (S a) (P a) (x a) (y a))
      enc (encOption encNat) := by
  have heq : (fun a => predBar (N a) (M a) (r a) (S a) (P a) (x a) (y a)) = fun a =>
      if r a && decide (1 ≤ x a) && decide (x a ≤ N a) &&
          decide (2 ≤ y a) && decide (y a ≤ M a) then
        (evalRaw (N a) (M a) (P a) (x a) (y a)).elim none fun x' =>
          let s := evalRaw (N a) (M a) (S a) x' (y a - 1)
          if s.isSome && decide (s.getD 0 = x a) then some x' else none
      else none := by
    funext a; rw [predBar_eq]
    by_cases hd : r a = true ∧ 1 ≤ x a ∧ x a ≤ N a ∧ 2 ≤ y a ∧ y a ≤ M a
    · simp only [hd, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      cases evalRaw (N a) (M a) (P a) (x a) (y a) with
      | none => rfl
      | some x' =>
        simp only [Option.elim_some]
        cases evalRaw (N a) (M a) (S a) x' (y a - 1) <;> simp
    · have hdf : (r a && decide (1 ≤ x a) && decide (x a ≤ N a) &&
          decide (2 ≤ y a) && decide (y a ≤ M a)) = false := by
        cases hc : r a && decide (1 ≤ x a) && decide (x a ≤ N a) &&
            decide (2 ≤ y a) && decide (y a ≤ M a)
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact (hd ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩).elim
      simp [hd, hdf]
  rw [heq]
  have hPval := computableInPolyTime_evalRaw hN hM hP hx hy
  have hSval : ComputableInPolyTime
      (fun p : α × ℕ => evalRaw (N p.1) (M p.1) (S p.1) p.2 (y p.1 - 1))
      (encPair enc encNat) (encOption encNat) :=
    computableInPolyTime_evalRaw (hN.comp (fst _ _)) (hM.comp (fst _ _))
      (hS.comp (fst _ _)) (snd _ _) (binary_sub' (hy.comp (fst _ _)) (const 1))
  polytime

@[fun_prop]
theorem computableInPolyTime_encodeSolBits {α : Type} {enc : α ↪ List Bool}
    {N M x₁ x₂ y : α → ℕ} {b₀ b₁ b₂ : α → Bool}
    (hN : ComputableInPolyTime N enc encNat) (hM : ComputableInPolyTime M enc encNat)
    (hb₀ : ComputableInPolyTime b₀ enc encBool) (hb₁ : ComputableInPolyTime b₁ enc encBool)
    (hb₂ : ComputableInPolyTime b₂ enc encBool)
    (hx₁ : ComputableInPolyTime x₁ enc encNat) (hx₂ : ComputableInPolyTime x₂ enc encNat)
    (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime
      (fun a => encodeSolBits (N a) (M a) (b₀ a) (b₁ a) (b₂ a) (x₁ a) (x₂ a) (y a))
      enc encBits := by
  have heq : (fun a => encodeSolBits (N a) (M a) (b₀ a) (b₁ a) (b₂ a) (x₁ a) (x₂ a) (y a)) =
      fun a => [b₀ a, b₁ a, b₂ a] ++ binaryWord (N a).size (x₁ a) ++
        binaryWord (N a).size (x₂ a) ++ binaryWord (M a).size (y a) := by
    funext a; exact encodeSolBits_eq _ _ _ _ _ _ _ _
  rw [heq]
  have h1 := binaryWord_polyTime (binary_size.comp hN) hx₁
  have h2 := binaryWord_polyTime (binary_size.comp hN) hx₂
  have h3 := binaryWord_polyTime (binary_size.comp hM) hy
  polytime

@[fun_prop]
theorem computableInPolyTime_decodeSolX1 {α : Type} {enc : α ↪ List Bool}
    {N : α → ℕ} {w : α → List Bool}
    (hN : ComputableInPolyTime N enc encNat) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => decodeSolX1 (N a) (w a)) enc encNat := by
  have heq : (fun a => decodeSolX1 (N a) (w a)) =
      fun a => binaryValue (((w a).drop 3).take (N a).size) := by
    funext a; exact decodeSolX1_eq _ _
  rw [heq]
  have _hNs : ComputableInPolyTime (fun a => (N a).size) enc encUnary := binary_size.comp hN
  have hslice : ComputableInPolyTime (fun a => ((w a).drop 3).take (N a).size) enc encBits := by
    polytime
  exact computableInPolyTime_binaryValue_comp hslice

@[fun_prop]
theorem computableInPolyTime_decodeSolX2 {α : Type} {enc : α ↪ List Bool}
    {N : α → ℕ} {w : α → List Bool}
    (hN : ComputableInPolyTime N enc encNat) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => decodeSolX2 (N a) (w a)) enc encNat := by
  have heq : (fun a => decodeSolX2 (N a) (w a)) =
      fun a => binaryValue (((w a).drop (3 + (N a).size)).take (N a).size) := by
    funext a; exact decodeSolX2_eq _ _
  rw [heq]
  have _hNs : ComputableInPolyTime (fun a => (N a).size) enc encUnary := binary_size.comp hN
  have hslice : ComputableInPolyTime
      (fun a => ((w a).drop (3 + (N a).size)).take (N a).size) enc encBits := by polytime
  exact computableInPolyTime_binaryValue_comp hslice

@[fun_prop]
theorem computableInPolyTime_decodeSolY {α : Type} {enc : α ↪ List Bool}
    {N : α → ℕ} {w : α → List Bool}
    (hN : ComputableInPolyTime N enc encNat) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => decodeSolY (N a) (w a)) enc encNat := by
  have heq : (fun a => decodeSolY (N a) (w a)) =
      fun a => binaryValue ((w a).drop (3 + 2 * (N a).size)) := by
    funext a; exact decodeSolY_eq _ _
  rw [heq]
  have _hNs : ComputableInPolyTime (fun a => (N a).size) enc encUnary := binary_size.comp hN
  have hslice : ComputableInPolyTime (fun a => (w a).drop (3 + 2 * (N a).size)) enc encBits := by
    polytime
  exact computableInPolyTime_binaryValue_comp hslice

/-! ### Uniform polynomial-time circuit compilation for Grid transitions -/

/-- Compile any polynomial-time grid transition function `F : α × ℕ × ℕ → Option ℕ` whose
outputs lie in `[N a]` into a polynomial-time computable `CircuitCode` family matching `F`
on all `(x, y)` with `x ≤ N a` and `y ≤ M a`. -/
theorem exists_gridCircuitCode {α : Type} {enc : α ↪ List Bool}
    {N M : α → ℕ} {F : α × ℕ × ℕ → Option ℕ}
    (hN : ComputableInPolyTime N enc encNat)
    (hM : ComputableInPolyTime M enc encNat)
    (hF : ComputableInPolyTime F (encPair enc (encPair encNat encNat)) (encOption encNat))
    (hbounds : ∀ a x y v, F (a, x, y) = some v → 1 ≤ v ∧ v ≤ N a) :
    ∃ code : α → CircuitCode,
      ComputableInPolyTime code enc encCode ∧
      ∀ a x y, x ≤ N a → y ≤ M a → evalRaw (N a) (M a) (code a) x y = F (a, x, y) := by
  let inLen : α → ℕ := fun a => (N a).size + (M a).size
  let outLen : α → ℕ := fun a => (N a).size
  let G : α × List Bool → List Bool := fun p =>
    let x := binaryValue (p.2.take (N p.1).size)
    let y := binaryValue (p.2.drop (N p.1).size)
    let v := (F (p.1, x, y)).getD 0
    binaryWord (N p.1).size v
  have hin : ComputableInPolyTime inLen enc encUnary :=
    unary_add.comp ((binary_size.comp hN).prod (binary_size.comp hM))
  have hout : ComputableInPolyTime outLen enc encUnary := binary_size.comp hN
  have hG : ComputableInPolyTime G (encPair enc encBits) encBits := by
    have hN1 : ComputableInPolyTime (fun p : α × List Bool => N p.1)
        (encPair enc encBits) encNat := hN.comp (fst enc encBits)
    have hNs : ComputableInPolyTime (fun p : α × List Bool => (N p.1).size)
        (encPair enc encBits) encUnary := binary_size.comp hN1
    have htake : ComputableInPolyTime (fun p : α × List Bool => p.2.take (N p.1).size)
        (encPair enc encBits) encBits := by polytime
    have hdrop : ComputableInPolyTime (fun p : α × List Bool => p.2.drop (N p.1).size)
        (encPair enc encBits) encBits := by polytime
    have hx : ComputableInPolyTime (fun p : α × List Bool => binaryValue (p.2.take (N p.1).size))
        (encPair enc encBits) encNat := computableInPolyTime_binaryValue_comp htake
    have hy : ComputableInPolyTime (fun p : α × List Bool => binaryValue (p.2.drop (N p.1).size))
        (encPair enc encBits) encNat := computableInPolyTime_binaryValue_comp hdrop
    have hv : ComputableInPolyTime
        (fun p : α × List Bool => (F (p.1, binaryValue (p.2.take (N p.1).size),
          binaryValue (p.2.drop (N p.1).size))).getD 0) (encPair enc encBits) encNat :=
      optionGetDWithInput (hF.comp ((fst enc encBits).prod (hx.prod hy))) (const 0)
    exact binaryWord_polyTime hNs hv
  have hGlen : ∀ a u, u.length = inLen a → (G (a, u)).length = outLen a := by
    intro a u _
    dsimp only [G, outLen]
    cases hFv : F (a, binaryValue (u.take (N a).size), binaryValue (u.drop (N a).size)) with
    | none =>
      simp only [Option.getD_none]
      exact length_binaryWord (Nat.pos_of_ne_zero (by positivity))
    | some v =>
      simp only [Option.getD_some]
      exact length_binaryWord ((hbounds a _ _ v hFv).2.trans_lt (Nat.lt_size_self (N a)))
  obtain ⟨code, hcode, hsem⟩ := exists_uniformCircuitCodes hin hout hG hGlen
  refine ⟨code, hcode, fun a x y hx hy => ?_⟩
  have hxw : (binaryWord (N a).size x).length = (N a).size :=
    length_binaryWord (hx.trans_lt (Nat.lt_size_self (N a)))
  have hyw : (binaryWord (M a).size y).length = (M a).size :=
    length_binaryWord (hy.trans_lt (Nat.lt_size_self (M a)))
  have hu : (gridInput (N a) (M a) x y).length = inLen a := by
    rw [gridInput_eq]; simp [inLen, hxw, hyw]
  have htake : (gridInput (N a) (M a) x y).take (N a).size = binaryWord (N a).size x := by
    rw [gridInput_eq, List.take_left' hxw]
  have hdrop : (gridInput (N a) (M a) x y).drop (N a).size = binaryWord (M a).size y := by
    rw [gridInput_eq, List.drop_left' hxw]
  have hev : evalCircuitCode (N a).size (code a) (gridInput (N a) (M a) x y) =
      binaryWord (N a).size ((F (a, x, y)).getD 0) := by
    rw [evalCircuitCode, hsem a _ hu]
    have hlenG := hGlen a _ hu
    rw [padBits_of_length_eq hlenG]
    simp only [G, htake, hdrop, binaryValue_binaryWord]
  rw [evalRaw_eq]
  dsimp only
  rw [hev, binaryValue_binaryWord]
  cases hFv : F (a, x, y) with
  | none => simp
  | some v =>
    have hb := hbounds a x y v hFv
    simp [hb.1, hb.2]

/-! ### Totality of `Grid` and `ExtGrid` -/

private theorem exists_extGrid_solution_no_merge_false {I : ExtGridInstance} (hV : I.Valid)
    (hr : I.r = false) (hc : I.c = false) :
    ∃ s : ExtGridSolution, IsExtGridSolution I s := by
  have hB : I.B = 0 := hV.2.2.2.2 ⟨hr, hc⟩
  have hA : 1 ≤ I.A := by have := hV.1; omega
  have _hAN : I.A ≤ I.N := hV.2.1
  have _hM : 2 ≤ I.M := hV.2.2.1
  by_contra hno
  push Not at hno
  suffices hwalk : ∀ k, k ≤ I.M - 2 → ∃ x, 1 ≤ x ∧ x ≤ I.N ∧ (I.succ x (k + 1)).isSome by
    obtain ⟨x, hx1, hxN, hs⟩ := hwalk (I.M - 2) le_rfl
    rw [show I.M - 2 + 1 = I.M - 1 by omega] at hs
    cases hS : I.succ x (I.M - 1) with
    | none => simp [hS] at hs
    | some x' =>
      have hb := succBar_eq_some_bounds hS
      have hgt : I.toGrid.B < x' := by change I.B < x'; omega
      exact hno (.base (.invalidHole x))
        (isExtGridSolution_base_iff.mpr (isGridSolution_invalidHole_iff.mpr
          ⟨hx1, hxN, x', hS, hgt⟩))
  intro k hk
  induction k with
  | zero =>
    cases hS : I.succ 1 1 with
    | none =>
      exact (hno (.base (.missingPigeon 1))
        (isExtGridSolution_base_iff.mpr (isGridSolution_missingPigeon_iff.mpr
          ⟨le_rfl, hA, hS⟩))).elim
    | some x' => exact ⟨1, le_rfl, by omega, by simp [hS]⟩
  | succ k ih =>
    obtain ⟨x, hx1, hxN, hs⟩ := ih (by omega)
    cases hS : I.succ x (k + 1) with
    | none => simp [hS] at hs
    | some x' =>
      have hb := succBar_eq_some_bounds hS
      cases hS2 : I.succ x' (k + 2) with
      | none =>
        have hkM : k + 1 + 2 ≤ I.toGrid.M := by change k + 1 + 2 ≤ I.M; omega
        exact (hno (.base (.interception x (k + 1)))
          (isExtGridSolution_base_iff.mpr (isGridSolution_interception_iff.mpr
            ⟨hx1, hxN, by omega, hkM, x', hS, hS2⟩))).elim
      | some x'' =>
        exact ⟨x', hb.2.2.2.2.1, hb.2.2.2.2.2, by simp [hS2]⟩

private theorem exists_extGrid_solution_inj {I : ExtGridInstance} (hV : I.Valid)
    (hrc : I.r = true ∨ (I.r = false ∧ I.c = true)) :
    ∃ s : ExtGridSolution, IsExtGridSolution I s := by
  rcases hV with ⟨hBA, hAN, hM, _, _⟩
  by_contra hno
  push Not at hno
  let act (y : ℕ) : Finset ℕ := (Finset.Icc 1 I.N).filter fun x => (I.succ x y).isSome
  have hinj : ∀ y, 1 ≤ y → y + 1 ≤ I.M →
      ∀ x₁ ∈ act y, ∀ x₂ ∈ act y, I.succ x₁ y = I.succ x₂ y → x₁ = x₂ := by
    intro y hy1 hyM x₁ hx₁ x₂ hx₂ heq
    simp only [act, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
    cases hS1 : I.succ x₁ y with
    | none => simp [hS1] at hx₁
    | some v =>
      rw [hS1] at heq
      rcases hrc with hr | ⟨hr, hc⟩
      · have hS1' : succBar I.N I.M true I.S I.P x₁ y = some v := hr ▸ hS1
        have hS2' : succBar I.N I.M true I.S I.P x₂ y = some v := hr ▸ heq.symm
        exact succBar_injective hS1' hS2'
      · by_contra hne
        exact hno (.collision x₁ x₂ y) (isExtGridSolution_collision_iff.mpr
          ⟨hr, hc, hx₁.1.1, hx₁.1.2, hx₂.1.1, hx₂.1.2, hy1, hyM, hne, v, hS1, heq.symm⟩)
  have hcard : ∀ y, 1 ≤ y → y + 1 ≤ I.M → I.A ≤ (act y).card := by
    intro y hy1 hyM
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases hy0 : y = 0
      · subst hy0
        have hsub : Finset.Icc 1 I.A ⊆ act 1 := by
          intro x hx
          simp only [Finset.mem_Icc] at hx
          simp only [act, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hx.1, hx.2.trans hAN⟩, ?_⟩
          cases hS : I.succ x 1 with
          | none =>
            exact (hno (.base (.missingPigeon x))
              (isExtGridSolution_base_iff.mpr (isGridSolution_missingPigeon_iff.mpr
                ⟨hx.1, hx.2, hS⟩))).elim
          | some _ => rfl
        calc I.A = (Finset.Icc 1 I.A).card := by simp
          _ ≤ (act 1).card := Finset.card_le_card hsub
      · have ih' := ih (by omega) (by omega)
        let f : ℕ → ℕ := fun x => (I.succ x y).getD 0
        have hmap : (act y).image f ⊆ act (y + 1) := by
          intro x' hx'
          rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
          simp only [act, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          cases hS : I.succ x y with
          | none => simp [hS] at hx
          | some v =>
            have hb := succBar_eq_some_bounds hS
            simp only [f, hS, Option.getD_some]
            refine ⟨⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩, ?_⟩
            cases hS2 : I.succ v (y + 1) with
            | none =>
              have hyM' : y + 2 ≤ I.toGrid.M := by change y + 2 ≤ I.M; omega
              exact (hno (.base (.interception x y))
                (isExtGridSolution_base_iff.mpr (isGridSolution_interception_iff.mpr
                  ⟨hx.1.1, hx.1.2, by omega, hyM', v, hS, hS2⟩))).elim
            | some _ => rfl
        have hfinj : Set.InjOn f (act y) := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hx₁' := (Finset.mem_filter.mp hx₁).2
          have hx₂' := (Finset.mem_filter.mp hx₂).2
          cases hS1 : I.succ x₁ y with
          | none => simp [hS1] at hx₁'
          | some v₁ =>
            cases hS2 : I.succ x₂ y with
            | none => simp [hS2] at hx₂'
            | some v₂ =>
              simp only [f, hS1, hS2, Option.getD_some] at heq
              subst heq
              exact hinj y (by omega) (by omega) x₁ hx₁ x₂ hx₂ (hS1.trans hS2.symm)
        calc I.A ≤ (act y).card := ih'
          _ = ((act y).image f).card := (Finset.card_image_of_injOn hfinj).symm
          _ ≤ (act (y + 1)).card := Finset.card_le_card hmap
  have hlast := hcard (I.M - 1) (by omega) (by omega)
  let f : ℕ → ℕ := fun x => (I.succ x (I.M - 1)).getD 0
  have hsubB : (act (I.M - 1)).image f ⊆ Finset.Icc 1 I.B := by
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    simp only [act, Finset.mem_filter, Finset.mem_Icc] at hx
    cases hS : I.succ x (I.M - 1) with
    | none => simp [hS] at hx
    | some v =>
      have hb := succBar_eq_some_bounds hS
      simp only [f, hS, Option.getD_some, Finset.mem_Icc]
      refine ⟨hb.2.2.2.2.1, ?_⟩
      by_contra hgt
      have hgt' : I.toGrid.B < v := by change I.B < v; omega
      exact hno (.base (.invalidHole x))
        (isExtGridSolution_base_iff.mpr (isGridSolution_invalidHole_iff.mpr
          ⟨hx.1.1, hx.1.2, v, hS, hgt'⟩))
  have hfinj : Set.InjOn f (act (I.M - 1)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' := (Finset.mem_filter.mp hx₁).2
    have hx₂' := (Finset.mem_filter.mp hx₂).2
    cases hS1 : I.succ x₁ (I.M - 1) with
    | none => simp [hS1] at hx₁'
    | some v₁ =>
      cases hS2 : I.succ x₂ (I.M - 1) with
      | none => simp [hS2] at hx₂'
      | some v₂ =>
        simp only [f, hS1, hS2, Option.getD_some] at heq
        subst heq
        exact hinj (I.M - 1) (by omega) (by omega) x₁ hx₁ x₂ hx₂ (hS1.trans hS2.symm)
  have hle : I.A ≤ I.B := calc
    I.A ≤ (act (I.M - 1)).card := hlast
    _ = ((act (I.M - 1)).image f).card := (Finset.card_image_of_injOn hfinj).symm
    _ ≤ (Finset.Icc 1 I.B).card := Finset.card_le_card hsubB
    _ = I.B := by simp
  omega

/-- Every valid `ExtGridInstance` has a valid solution. -/
theorem exists_extGridSolution {I : ExtGridInstance} (hV : I.Valid) :
    ∃ s : ExtGridSolution, IsExtGridSolution I s := by
  cases hr : I.r with
  | true => exact exists_extGrid_solution_inj hV (.inl hr)
  | false =>
    cases hc : I.c with
    | true => exact exists_extGrid_solution_inj hV (.inr ⟨hr, hc⟩)
    | false => exact exists_extGrid_solution_no_merge_false hV hr hc

/-- Every valid `GridInstance` has a valid Definition 3 solution. -/
theorem exists_gridSolution {I : GridInstance} (hV : I.Valid) :
    ∃ s : GridSolution, IsGridSolution I s := by
  let Ie : ExtGridInstance := ⟨I.N, I.M, I.A, I.B, I.r, I.b, false, I.S, I.P⟩
  have hVe : Ie.Valid := ⟨hV.1, hV.2.1, hV.2.2.1, fun hr => (hV.2.2.2 hr).1,
    fun h => (hV.2.2.2 h.1).2⟩
  obtain ⟨s, hs⟩ := exists_extGridSolution hVe
  cases s with
  | base sb => exact ⟨sb, isExtGridSolution_base_iff.mp hs⟩
  | collision _ _ _ =>
    have hc : false = true := (isExtGridSolution_collision_iff.mp hs).2.1
    cases hc

theorem isTotalSearch_Grid : IsTotalSearch Grid := fun I => by
  obtain ⟨s, hs⟩ := exists_gridSolution I.2
  exact ⟨encodeGridSolution I.1.N I.1.M s, gridRel_iff.mpr ⟨s, rfl, hs⟩⟩

theorem isTotalSearch_ExtGrid : IsTotalSearch ExtGrid := fun I => by
  obtain ⟨s, hs⟩ := exists_extGridSolution I.2
  exact ⟨encodeExtGridSolution I.1.N I.1.M s, extGridRel_iff.mpr ⟨s, rfl, hs⟩⟩

theorem isTotalSearch_gridSubtype {P : GridInstance → Prop} (hPV : ∀ I, P I → I.Valid) :
    IsTotalSearch (fun (I : { I : GridInstance // P I }) w => GridRel I.1 w) := fun I => by
  obtain ⟨s, hs⟩ := exists_gridSolution (hPV I.1 I.2)
  exact ⟨encodeGridSolution I.1.N I.1.M s, gridRel_iff.mpr ⟨s, rfl, hs⟩⟩

theorem isTotalSearch_extGridSubtype {P : ExtGridInstance → Prop} (hPV : ∀ I, P I → I.Valid) :
    IsTotalSearch (fun (I : { I : ExtGridInstance // P I }) w => ExtGridRel I.1 w) := fun I => by
  obtain ⟨s, hs⟩ := exists_extGridSolution (hPV I.1 I.2)
  exact ⟨encodeExtGridSolution I.1.N I.1.M s, extGridRel_iff.mpr ⟨s, rfl, hs⟩⟩

theorem isTotalSearch_SoD : IsTotalSearch SoD := isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_SoPL : IsTotalSearch SoPL := isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_EoPL : IsTotalSearch EoPL := isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_InjPHP : IsTotalSearch InjPHP := isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_BijPHP : IsTotalSearch BijPHP := isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_PathInjPHP (f : ℕ → ℕ) : IsTotalSearch (PathInjPHP f) :=
  isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_PathBijPHP (f : ℕ → ℕ) : IsTotalSearch (PathBijPHP f) :=
  isTotalSearch_gridSubtype fun _ h => h.1
theorem isTotalSearch_CollidingGrid : IsTotalSearch CollidingGrid :=
  isTotalSearch_extGridSubtype fun _ h => h.1
theorem isTotalSearch_PigeonCircuit : IsTotalSearch PigeonCircuit :=
  isTotalSearch_extGridSubtype fun _ h => h.1
theorem isTotalSearch_PathPigeonCircuit (f : ℕ → ℕ) : IsTotalSearch (PathPigeonCircuit f) :=
  isTotalSearch_extGridSubtype fun _ h => h.1
theorem isTotalSearch_SoDNoMerge : IsTotalSearch SoDNoMerge :=
  isTotalSearch_extGridSubtype fun _ h => h.1

/-! ### `FNP` membership of `Grid`, `ExtGrid`, and all special cases -/

/-- Polynomial-time boolean verifier for `GridRel` on a `GridInstance`. -/
def verifyGridSol (p : GridInstance × List Bool) : Bool :=
  let I := p.1
  let w := p.2
  if w.length = 3 + 2 * I.N.size + I.M.size then
    let x₁ := decodeSolX1 I.N w
    let x₂ := decodeSolX2 I.N w
    let y := decodeSolY I.N w
    let b₀ := w.getD 0 false
    let b₁ := w.getD 1 false
    let b₂ := w.getD 2 false
    if !b₀ && !b₁ && !b₂ then
      decide (x₂ = 0) && decide (y = 0) && decide (1 ≤ x₁) && decide (x₁ ≤ I.A) &&
        !(I.succ x₁ 1).isSome
    else if !b₀ && !b₁ && b₂ then
      decide (x₂ = 0) && decide (y = 0) && decide (1 ≤ x₁) && decide (x₁ ≤ I.N) &&
        (I.succ x₁ (I.M - 1)).isSome && decide (I.B < (I.succ x₁ (I.M - 1)).getD 0)
    else if !b₀ && b₁ && !b₂ then
      decide (x₂ = 0) && decide (1 ≤ x₁) && decide (x₁ ≤ I.N) &&
        decide (1 ≤ y) && decide (y + 2 ≤ I.M) &&
        (I.succ x₁ y).isSome && !(I.succ ((I.succ x₁ y).getD 0) (y + 1)).isSome
    else if !b₀ && b₁ && b₂ then
      I.r && I.b &&
        decide (x₂ = 0) && decide (1 ≤ x₁) && decide (x₁ ≤ I.N) &&
        decide (1 ≤ y) && decide (y + 1 ≤ I.M) && !(decide (x₁ ≤ I.A) && decide (y = 1)) &&
        (I.succ x₁ y).isSome && !(I.pred x₁ y).isSome
    else if b₀ && !b₁ && !b₂ then
      I.r && I.b && decide (x₂ = 0) && decide (y = 0) &&
        decide (1 ≤ x₁) && decide (x₁ ≤ I.B) && !(I.pred x₁ I.M).isSome
    else false
  else false

private theorem verifyGridSol_mp {I : GridInstance} {w : List Bool}
    (hv : verifyGridSol (I, w) = true) : GridRel I w := by
  unfold verifyGridSol at hv
  dsimp only at hv
  split_ifs at hv with hlen h0 h1 h2 h3 h4
  · have hb0 : w.getD 0 false = false := by revert h0; cases w.getD 0 false <;> simp
    have hb1 : w.getD 1 false = false := by revert h0; cases w.getD 1 false <;> simp
    have hb2 : w.getD 2 false = false := by revert h0; cases w.getD 2 false <;> simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hv
    have hrec := encodeSolBits_reconstruct hlen
    rw [hb0, hb1, hb2, hv.1.1.1.1, hv.1.1.1.2] at hrec
    exact gridRel_iff.mpr ⟨.missingPigeon (decodeSolX1 I.N w),
      by rw [encodeGridSolution_missingPigeon]; exact hrec,
      isGridSolution_missingPigeon_iff.mpr ⟨hv.1.1.2, hv.1.2, hv.2⟩⟩
  · have hb0 : w.getD 0 false = false := by revert h1; cases w.getD 0 false <;> simp
    have hb1 : w.getD 1 false = false := by revert h1; cases w.getD 1 false <;> simp
    have hb2 : w.getD 2 false = true := by revert h1; cases w.getD 2 false <;> simp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    cases hS : I.succ (decodeSolX1 I.N w) (I.M - 1) with
    | none => simp [hS] at hv
    | some x' =>
      simp only [hS, Option.getD_some] at hv
      have hrec := encodeSolBits_reconstruct hlen
      rw [hb0, hb1, hb2, hv.1.1.1.1.1, hv.1.1.1.1.2] at hrec
      exact gridRel_iff.mpr ⟨.invalidHole (decodeSolX1 I.N w),
        by rw [encodeGridSolution_invalidHole]; exact hrec,
        isGridSolution_invalidHole_iff.mpr ⟨hv.1.1.1.2, hv.1.1.2, x', hS, hv.2⟩⟩
  · have hb0 : w.getD 0 false = false := by revert h2; cases w.getD 0 false <;> simp
    have hb1 : w.getD 1 false = true := by revert h2; cases w.getD 1 false <;> simp
    have hb2 : w.getD 2 false = false := by revert h2; cases w.getD 2 false <;> simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hv
    cases hS : I.succ (decodeSolX1 I.N w) (decodeSolY I.N w) with
    | none => simp [hS] at hv
    | some x' =>
      simp only [hS, Option.getD_some] at hv
      have hrec := encodeSolBits_reconstruct hlen
      rw [hb0, hb1, hb2, hv.1.1.1.1.1.1] at hrec
      exact gridRel_iff.mpr ⟨.interception (decodeSolX1 I.N w) (decodeSolY I.N w),
        by rw [encodeGridSolution_interception]; exact hrec,
        isGridSolution_interception_iff.mpr
          ⟨hv.1.1.1.1.1.2, hv.1.1.1.1.2, hv.1.1.1.2, hv.1.1.2, x', hS, hv.2⟩⟩
  · have hb0 : w.getD 0 false = false := by revert h3; cases w.getD 0 false <;> simp
    have hb1 : w.getD 1 false = true := by revert h3; cases w.getD 1 false <;> simp
    have hb2 : w.getD 2 false = true := by revert h3; cases w.getD 2 false <;> simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hb⟩, hx2⟩, hx1⟩, hxN⟩, hy1⟩, hyM⟩, hns'⟩, hS⟩, hP⟩
    have hns : ¬ (decodeSolX1 I.N w ≤ I.A ∧ decodeSolY I.N w = 1) := by
      rintro ⟨h1, h2⟩; rcases hns' with h | h <;> exact h (by assumption)
    have hrec := encodeSolBits_reconstruct hlen
    rw [hb0, hb1, hb2, hx2] at hrec
    exact gridRel_iff.mpr ⟨.genesis (decodeSolX1 I.N w) (decodeSolY I.N w),
      by rw [encodeGridSolution_genesis]; exact hrec,
      isGridSolution_genesis_iff.mpr ⟨hr, hb, hx1, hxN, hy1, hyM, hns, hS, hP⟩⟩
  · have hb0 : w.getD 0 false = true := by revert h4; cases w.getD 0 false <;> simp
    have hb1 : w.getD 1 false = false := by revert h4; cases w.getD 1 false <;> simp
    have hb2 : w.getD 2 false = false := by revert h4; cases w.getD 2 false <;> simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hr, hb⟩, hx2⟩, hy0⟩, hx1⟩, hxB⟩, hP⟩
    have hrec := encodeSolBits_reconstruct hlen
    rw [hb0, hb1, hb2, hx2, hy0] at hrec
    exact gridRel_iff.mpr ⟨.emptyHole (decodeSolX1 I.N w),
      by rw [encodeGridSolution_emptyHole]; exact hrec,
      isGridSolution_emptyHole_iff.mpr ⟨hr, hb, hx1, hxB, hP⟩⟩

/-- Coordinate upper bounds on a `GridSolution` relative to grid dimensions `(N, M)`. -/
def GridSolution.InBounds (N M : ℕ) : GridSolution → Prop
  | .missingPigeon x => x ≤ N
  | .invalidHole x => x ≤ N
  | .interception x y => x ≤ N ∧ y ≤ M
  | .genesis x y => x ≤ N ∧ y ≤ M
  | .emptyHole x => x ≤ N

private theorem verifyGridSol_mpr_of_bounds {I : GridInstance} {s : GridSolution}
    (hs : IsGridSolution I s) (hb : s.InBounds I.N I.M) :
    verifyGridSol (I, encodeGridSolution I.N I.M s) = true := by
  unfold verifyGridSol
  cases s with
  | missingPigeon x =>
    rw [isGridSolution_missingPigeon_iff] at hs
    have hl := length_encodeSolBits I.N I.M false false false x 0 0
      hb (Nat.zero_le _) (Nat.zero_le _)
    have hrt := decodeSolBits_roundtrip hb (Nat.zero_le I.N) (Nat.zero_le I.M)
      (b₀ := false) (b₁ := false) (b₂ := false)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    simp only [encodeGridSolution_missingPigeon]
    have h0 : (encodeSolBits I.N I.M false false false x 0 0).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits I.N I.M false false false x 0 0).getD 1 false = false :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits I.N I.M false false false x 0 0).getD 2 false = false :=
      congrArg (fun p => p.2.2) hrt.1
    rw [hl, h0, h1, h2, hrt.2.1, hrt.2.2.1, hrt.2.2.2]
    simp [hs.1, hs.2.1, hs.2.2]
  | invalidHole x =>
    rw [isGridSolution_invalidHole_iff] at hs
    have hl := length_encodeSolBits I.N I.M false false true x 0 0
      hb (Nat.zero_le _) (Nat.zero_le _)
    have hrt := decodeSolBits_roundtrip hb (Nat.zero_le I.N) (Nat.zero_le I.M)
      (b₀ := false) (b₁ := false) (b₂ := true)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    simp only [encodeGridSolution_invalidHole]
    have h0 : (encodeSolBits I.N I.M false false true x 0 0).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits I.N I.M false false true x 0 0).getD 1 false = false :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits I.N I.M false false true x 0 0).getD 2 false = true :=
      congrArg (fun p => p.2.2) hrt.1
    rcases hs.2.2 with ⟨x', hS, hlt⟩
    rw [hl, h0, h1, h2, hrt.2.1, hrt.2.2.1, hrt.2.2.2]
    simp [hs.1, hs.2.1, hS, hlt]
  | interception x y =>
    rw [isGridSolution_interception_iff] at hs
    have hl := length_encodeSolBits I.N I.M false true false x 0 y hb.1 (Nat.zero_le _) hb.2
    have hrt := decodeSolBits_roundtrip hb.1 (Nat.zero_le I.N) hb.2
      (b₀ := false) (b₁ := true) (b₂ := false)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    simp only [encodeGridSolution_interception]
    have h0 : (encodeSolBits I.N I.M false true false x 0 y).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits I.N I.M false true false x 0 y).getD 1 false = true :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits I.N I.M false true false x 0 y).getD 2 false = false :=
      congrArg (fun p => p.2.2) hrt.1
    rcases hs.2.2.2.2 with ⟨x', hS, hS2⟩
    rw [hl, h0, h1, h2, hrt.2.1, hrt.2.2.1, hrt.2.2.2]
    simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hS, hS2]
  | genesis x y =>
    rw [isGridSolution_genesis_iff] at hs
    have hl := length_encodeSolBits I.N I.M false true true x 0 y hb.1 (Nat.zero_le _) hb.2
    have hrt := decodeSolBits_roundtrip hb.1 (Nat.zero_le I.N) hb.2
      (b₀ := false) (b₁ := true) (b₂ := true)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    simp only [encodeGridSolution_genesis]
    have h0 : (encodeSolBits I.N I.M false true true x 0 y).getD 0 false = false :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits I.N I.M false true true x 0 y).getD 1 false = true :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits I.N I.M false true true x 0 y).getD 2 false = true :=
      congrArg (fun p => p.2.2) hrt.1
    have hns : (decide (x ≤ I.A) && decide (y = 1)) = false := by
      cases hc : decide (x ≤ I.A) && decide (y = 1)
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact (hs.2.2.2.2.2.2.1 hc).elim
    rw [hl, h0, h1, h2, hrt.2.1, hrt.2.2.1, hrt.2.2.2]
    simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
      hns, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]
  | emptyHole x =>
    rw [isGridSolution_emptyHole_iff] at hs
    have hl := length_encodeSolBits I.N I.M true false false x 0 0
      hb (Nat.zero_le _) (Nat.zero_le _)
    have hrt := decodeSolBits_roundtrip hb (Nat.zero_le I.N) (Nat.zero_le I.M)
      (b₀ := true) (b₁ := false) (b₂ := false)
    dsimp only at hrt; rw [decodeSolTag_eq] at hrt
    simp only [encodeGridSolution_emptyHole]
    have h0 : (encodeSolBits I.N I.M true false false x 0 0).getD 0 false = true :=
      congrArg Prod.fst hrt.1
    have h1 : (encodeSolBits I.N I.M true false false x 0 0).getD 1 false = false :=
      congrArg (fun p => p.2.1) hrt.1
    have h2 : (encodeSolBits I.N I.M true false false x 0 0).getD 2 false = false :=
      congrArg (fun p => p.2.2) hrt.1
    rw [hl, h0, h1, h2, hrt.2.1, hrt.2.2.1, hrt.2.2.2]
    simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

theorem verifyGridSol_eq_true_iff {I : GridInstance} (hV : I.Valid) (w : List Bool) :
    verifyGridSol (I, w) = true ↔ GridRel I w :=
  ⟨verifyGridSol_mp, fun hw => by
    obtain ⟨s, rfl, hs⟩ := gridRel_iff.mp hw
    have hb : s.InBounds I.N I.M := by
      have h := isGridSolution_bounds hV hs
      cases s <;> exact h
    exact verifyGridSol_mpr_of_bounds hs hb⟩

/-- Polynomial-time computability of `verifyGridSol`. -/
theorem computableInPolyTime_verifyGridSol :
    ComputableInPolyTime verifyGridSol (encPair encGridInstance encBits) encBool := by
  have hI : ComputableInPolyTime (Prod.fst : GridInstance × List Bool → GridInstance)
      (encPair encGridInstance encBits) encGridInstance := fst _ _
  have hw : ComputableInPolyTime (Prod.snd : GridInstance × List Bool → List Bool)
      (encPair encGridInstance encBits) encBits := snd _ _
  have hN := encGridInstance_N_polyTime hI
  have hM := encGridInstance_M_polyTime hI
  have _hA := encGridInstance_A_polyTime hI
  have _hB := encGridInstance_B_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have _hb := encGridInstance_b_polyTime hI
  have hS := encGridInstance_S_polyTime hI
  have hP := encGridInstance_P_polyTime hI
  have _hNs : ComputableInPolyTime (fun p : GridInstance × List Bool => p.1.N.size)
      (encPair encGridInstance encBits) encUnary := binary_size.comp hN
  have _hMs : ComputableInPolyTime (fun p : GridInstance × List Bool => p.1.M.size)
      (encPair encGridInstance encBits) encUnary := binary_size.comp hM
  have hx1 := computableInPolyTime_decodeSolX1 hN hw
  have _hx2 := computableInPolyTime_decodeSolX2 hN hw
  have hy := computableInPolyTime_decodeSolY hN hw
  have hsucc1 := computableInPolyTime_succBar hN hM hr hS hP hx1 (const 1)
  have _hsuccM1 := computableInPolyTime_succBar hN hM hr hS hP hx1 (binary_sub' hM (const 1))
  have hsuccy := computableInPolyTime_succBar hN hM hr hS hP hx1 hy
  have hsuccNext := computableInPolyTime_succBar hN hM hr hS hP
    (optionGetDWithInput hsuccy (const 0)) (binary_add' hy (const 1))
  have hpredy := computableInPolyTime_predBar hN hM hr hS hP hx1 hy
  have hpredM := computableInPolyTime_predBar hN hM hr hS hP hx1 hM
  have hn1 : ComputableInPolyTime
      (fun p : GridInstance × List Bool => !(p.1.succ (decodeSolX1 p.1.N p.2) 1).isSome)
      (encPair encGridInstance encBits) encBool := bool_not.comp (optionIsSome hsucc1)
  have hnNext : ComputableInPolyTime
      (fun p : GridInstance × List Bool =>
        !(p.1.succ ((p.1.succ (decodeSolX1 p.1.N p.2) (decodeSolY p.1.N p.2)).getD 0)
          (decodeSolY p.1.N p.2 + 1)).isSome)
      (encPair encGridInstance encBits) encBool := bool_not.comp (optionIsSome hsuccNext)
  have hnPredY : ComputableInPolyTime
      (fun p : GridInstance × List Bool =>
        !(p.1.pred (decodeSolX1 p.1.N p.2) (decodeSolY p.1.N p.2)).isSome)
      (encPair encGridInstance encBits) encBool := bool_not.comp (optionIsSome hpredy)
  have hnPredM : ComputableInPolyTime
      (fun p : GridInstance × List Bool => !(p.1.pred (decodeSolX1 p.1.N p.2) p.1.M).isSome)
      (encPair encGridInstance encBits) encBool := bool_not.comp (optionIsSome hpredM)
  have hlen : ComputableInPolyTime
      (fun p : GridInstance × List Bool => decide (p.2.length = 3 + 2 * p.1.N.size + p.1.M.size))
      (encPair encGridInstance encBits) encBool := by polytime
  have hb0 : ComputableInPolyTime (fun p : GridInstance × List Bool => p.2.getD 0 false)
      (encPair encGridInstance encBits) encBool := by polytime
  have hb1 : ComputableInPolyTime (fun p : GridInstance × List Bool => p.2.getD 1 false)
      (encPair encGridInstance encBits) encBool := by polytime
  have hb2 : ComputableInPolyTime (fun p : GridInstance × List Bool => p.2.getD 2 false)
      (encPair encGridInstance encBits) encBool := by polytime
  have hnb0 := bool_not.comp hb0
  have hnb1 := bool_not.comp hb1
  have hnb2 := bool_not.comp hb2
  have htag0 := bool_and.comp ((bool_and.comp (hnb0.prod hnb1)).prod hnb2)
  have htag1 := bool_and.comp ((bool_and.comp (hnb0.prod hnb1)).prod hb2)
  have htag2 := bool_and.comp ((bool_and.comp (hnb0.prod hb1)).prod hnb2)
  have htag3 := bool_and.comp ((bool_and.comp (hnb0.prod hb1)).prod hb2)
  have htag4 := bool_and.comp ((bool_and.comp (hb0.prod hnb1)).prod hnb2)
  have h00 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
      decide (decodeSolX2 p.1.N p.2 = 0) && decide (decodeSolY p.1.N p.2 = 0) &&
      decide (1 ≤ decodeSolX1 p.1.N p.2) && decide (decodeSolX1 p.1.N p.2 ≤ p.1.A))
      (encPair encGridInstance encBits) encBool := by polytime
  have hc0 := bool_and.comp (h00.prod hn1)
  have hc1 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
      decide (decodeSolX2 p.1.N p.2 = 0) && decide (decodeSolY p.1.N p.2 = 0) &&
      decide (1 ≤ decodeSolX1 p.1.N p.2) && decide (decodeSolX1 p.1.N p.2 ≤ p.1.N) &&
      (p.1.succ (decodeSolX1 p.1.N p.2) (p.1.M - 1)).isSome &&
      decide (p.1.B < (p.1.succ (decodeSolX1 p.1.N p.2) (p.1.M - 1)).getD 0))
      (encPair encGridInstance encBits) encBool := by polytime
  have h20 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
      decide (decodeSolX2 p.1.N p.2 = 0) && decide (1 ≤ decodeSolX1 p.1.N p.2) &&
      decide (decodeSolX1 p.1.N p.2 ≤ p.1.N) && decide (1 ≤ decodeSolY p.1.N p.2) &&
      decide (decodeSolY p.1.N p.2 + 2 ≤ p.1.M) &&
      (p.1.succ (decodeSolX1 p.1.N p.2) (decodeSolY p.1.N p.2)).isSome)
      (encPair encGridInstance encBits) encBool := by polytime
  have hc2 := bool_and.comp (h20.prod hnNext)
  have h30 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
      p.1.r && p.1.b && decide (decodeSolX2 p.1.N p.2 = 0) &&
      decide (1 ≤ decodeSolX1 p.1.N p.2) && decide (decodeSolX1 p.1.N p.2 ≤ p.1.N) &&
      decide (1 ≤ decodeSolY p.1.N p.2) && decide (decodeSolY p.1.N p.2 + 1 ≤ p.1.M) &&
      !(decide (decodeSolX1 p.1.N p.2 ≤ p.1.A) && decide (decodeSolY p.1.N p.2 = 1)) &&
      (p.1.succ (decodeSolX1 p.1.N p.2) (decodeSolY p.1.N p.2)).isSome)
      (encPair encGridInstance encBits) encBool := by polytime
  have hc3 := bool_and.comp (h30.prod hnPredY)
  have h40 : ComputableInPolyTime (fun p : GridInstance × List Bool =>
      p.1.r && p.1.b && decide (decodeSolX2 p.1.N p.2 = 0) &&
      decide (decodeSolY p.1.N p.2 = 0) && decide (1 ≤ decodeSolX1 p.1.N p.2) &&
      decide (decodeSolX1 p.1.N p.2 ≤ p.1.B))
      (encPair encGridInstance encBits) encBool := by polytime
  have hc4 := bool_and.comp (h40.prod hnPredM)
  have hbranch4 := ComputableInPolyTime.ite htag4 hc4 (const false)
  have hbranch3 := ComputableInPolyTime.ite htag3 hc3 hbranch4
  have hbranch2 := ComputableInPolyTime.ite htag2 hc2 hbranch3
  have hbranch1 := ComputableInPolyTime.ite htag1 hc1 hbranch2
  have hbranch0 := ComputableInPolyTime.ite htag0 hc0 hbranch1
  have hfin := ComputableInPolyTime.ite hlen hbranch0 (const false)
  convert hfin using 1
  funext p
  simp only [verifyGridSol, decide_eq_true_eq, Function.comp_apply]

/-- Every valid subtype of `Grid` lies in `FNP`. -/
theorem gridSubtype_mem_FNP {P : GridInstance → Prop} (hPV : ∀ I, P I → I.Valid) :
    (fun (I : { I : GridInstance // P I }) w => GridRel I.1 w) ∈ FNP (encGridSubtype P) := by
  have hval := computableInPolyTime_gridSubtype_val (P := P)
  have hN := encGridInstance_N_polyTime hval
  have hM := encGridInstance_M_polyTime hval
  have hNs : ComputableInPolyTime (fun I : { I : GridInstance // P I } => I.1.N.size)
      (encGridSubtype P) encUnary := binary_size.comp hN
  have hMs : ComputableInPolyTime (fun I : { I : GridInstance // P I } => I.1.M.size)
      (encGridSubtype P) encUnary := binary_size.comp hM
  have hlenFun : ComputableInPolyTime
      (fun I : { I : GridInstance // P I } => 3 + 2 * I.1.N.size + I.1.M.size)
      (encGridSubtype P) encUnary := by polytime
  obtain ⟨poly, hpoly⟩ := (polyBounded hlenFun).exists_polynomial
  refine mem_FNP.mpr ⟨⟨poly, fun I w hw => ?_⟩,
    fun p => verifyGridSol (p.1.1, p.2), ?_,
    fun I w => (verifyGridSol_eq_true_iff (hPV I.1 I.2) w).symm⟩
  · rcases gridRel_iff.mp hw with ⟨s, rfl, hs⟩
    have hb := isGridSolution_bounds (hPV I.1 I.2) hs
    have hwl : (encodeGridSolution I.1.N I.1.M s).length = 3 + 2 * I.1.N.size + I.1.M.size := by
      cases s with
      | missingPigeon x =>
        rw [encodeGridSolution_missingPigeon]
        exact length_encodeSolBits _ _ _ _ _ x 0 0 hb (Nat.zero_le _) (Nat.zero_le _)
      | invalidHole x =>
        rw [encodeGridSolution_invalidHole]
        exact length_encodeSolBits _ _ _ _ _ x 0 0 hb (Nat.zero_le _) (Nat.zero_le _)
      | interception x y =>
        rw [encodeGridSolution_interception]
        exact length_encodeSolBits _ _ _ _ _ x 0 y hb.1 (Nat.zero_le _) hb.2
      | genesis x y =>
        rw [encodeGridSolution_genesis]
        exact length_encodeSolBits _ _ _ _ _ x 0 y hb.1 (Nat.zero_le _) hb.2
      | emptyHole x =>
        rw [encodeGridSolution_emptyHole]
        exact length_encodeSolBits _ _ _ _ _ x 0 0 hb (Nat.zero_le _) (Nat.zero_le _)
    exact hwl ▸ hpoly I
  · exact computableInPolyTime_verifyGridSol.comp
      ((computableInPolyTime_gridSubtype_val.comp (fst _ _)).prod (snd _ _))

theorem Grid_mem_FNP : Grid ∈ FNP encValidGrid := gridSubtype_mem_FNP fun _ h => h
theorem SoD_mem_FNP : SoD ∈ FNP encSoD := gridSubtype_mem_FNP fun _ h => h.1
theorem SoPL_mem_FNP : SoPL ∈ FNP encSoPL := gridSubtype_mem_FNP fun _ h => h.1
theorem EoPL_mem_FNP : EoPL ∈ FNP encEoPL := gridSubtype_mem_FNP fun _ h => h.1
theorem InjPHP_mem_FNP : InjPHP ∈ FNP encInjPHP := gridSubtype_mem_FNP fun _ h => h.1
theorem BijPHP_mem_FNP : BijPHP ∈ FNP encBijPHP := gridSubtype_mem_FNP fun _ h => h.1
theorem PathInjPHP_mem_FNP (f : ℕ → ℕ) : PathInjPHP f ∈ FNP (encPathInjPHP f) :=
  gridSubtype_mem_FNP fun _ h => h.1
theorem PathBijPHP_mem_FNP (f : ℕ → ℕ) : PathBijPHP f ∈ FNP (encPathBijPHP f) :=
  gridSubtype_mem_FNP fun _ h => h.1

/-- Polynomial-time boolean verifier for `ExtGridRel` on an `ExtGridInstance`. -/
def verifyExtGridSol (p : ExtGridInstance × List Bool) : Bool :=
  let I := p.1
  let w := p.2
  if w.length = 3 + 2 * I.N.size + I.M.size then
    let b₀ := w.getD 0 false
    let b₁ := w.getD 1 false
    let b₂ := w.getD 2 false
    if b₀ && !b₁ && b₂ then
      let x₁ := decodeSolX1 I.N w
      let x₂ := decodeSolX2 I.N w
      let y := decodeSolY I.N w
      (!I.r) && I.c &&
        decide (1 ≤ x₁) && decide (x₁ ≤ I.N) &&
        decide (1 ≤ x₂) && decide (x₂ ≤ I.N) &&
        decide (1 ≤ y) && decide (y + 1 ≤ I.M) && !decide (x₁ = x₂) &&
        (I.succ x₁ y).isSome && (I.succ x₂ y).isSome &&
        decide ((I.succ x₁ y).getD 0 = (I.succ x₂ y).getD 0)
    else verifyGridSol (I.toGrid, w)
  else false

theorem verifyExtGridSol_eq_true_iff {I : ExtGridInstance} (hV : I.Valid) (w : List Bool) :
    verifyExtGridSol (I, w) = true ↔ ExtGridRel I w := by
  constructor
  · intro hv
    unfold verifyExtGridSol at hv
    dsimp only at hv
    split_ifs at hv with hlen hcol
    · have hb0 : w.getD 0 false = true := by revert hcol; cases w.getD 0 false <;> simp
      have hb1 : w.getD 1 false = false := by revert hcol; cases w.getD 1 false <;> simp
      have hb2 : w.getD 2 false = true := by revert hcol; cases w.getD 2 false <;> simp
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hv
      cases hS1 : I.succ (decodeSolX1 I.N w) (decodeSolY I.N w) with
      | none => simp [hS1] at hv
      | some v1 =>
        cases hS2 : I.succ (decodeSolX2 I.N w) (decodeSolY I.N w) with
        | none => simp [hS2] at hv
        | some v2 =>
          simp only [hS1, hS2, Option.getD_some] at hv
          have hrec := encodeSolBits_reconstruct hlen
          rw [hb0, hb1, hb2] at hrec
          exact extGridRel_iff.mpr
            ⟨.collision (decodeSolX1 I.N w) (decodeSolX2 I.N w) (decodeSolY I.N w),
              by rw [encodeExtGridSolution_collision]; exact hrec,
              isExtGridSolution_collision_iff.mpr
                ⟨hv.1.1.1.1.1.1.1.1.1.1.1, hv.1.1.1.1.1.1.1.1.1.1.2,
                  hv.1.1.1.1.1.1.1.1.1.2, hv.1.1.1.1.1.1.1.1.2,
                  hv.1.1.1.1.1.1.1.2, hv.1.1.1.1.1.1.2,
                  hv.1.1.1.1.1.2, hv.1.1.1.1.2, hv.1.1.1.2, v1, hS1, hv.2 ▸ hS2⟩⟩
    · obtain ⟨sb, heq, hsb⟩ := gridRel_iff.mp (verifyGridSol_mp hv)
      exact extGridRel_iff.mpr ⟨.base sb, by rw [encodeExtGridSolution_base]; exact heq,
        isExtGridSolution_base_iff.mpr hsb⟩
  · intro hw
    obtain ⟨s, rfl, hs⟩ := extGridRel_iff.mp hw
    have hb := isExtGridSolution_bounds hV hs
    unfold verifyExtGridSol
    cases s with
    | collision x₁ x₂ y =>
      rw [isExtGridSolution_collision_iff] at hs
      have hl := length_encodeSolBits I.N I.M true false true x₁ x₂ y hb.1 hb.2.1 hb.2.2
      have hrt := decodeSolBits_roundtrip hb.1 hb.2.1 hb.2.2
        (b₀ := true) (b₁ := false) (b₂ := true)
      dsimp only at hrt; rw [decodeSolTag_eq] at hrt
      simp only [encodeExtGridSolution_collision]
      have h0 : (encodeSolBits I.N I.M true false true x₁ x₂ y).getD 0 false = true :=
        congrArg Prod.fst hrt.1
      have h1 : (encodeSolBits I.N I.M true false true x₁ x₂ y).getD 1 false = false :=
        congrArg (fun p => p.2.1) hrt.1
      have h2 : (encodeSolBits I.N I.M true false true x₁ x₂ y).getD 2 false = true :=
        congrArg (fun p => p.2.2) hrt.1
      rcases hs.2.2.2.2.2.2.2.2.2 with ⟨x', hS1, hS2⟩
      rw [hl, h0, h1, h2, hrt.2.1, hrt.2.2.1, hrt.2.2.2]
      simp [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hS1, hS2]
    | base sb =>
      have hsb : IsGridSolution I.toGrid sb := isExtGridSolution_base_iff.mp hs
      have hb' : sb.InBounds I.toGrid.N I.toGrid.M := by
        cases sb <;> exact hb
      have hl : (encodeGridSolution I.N I.M sb).length = 3 + 2 * I.N.size + I.M.size := by
        cases sb with
        | missingPigeon x =>
          rw [encodeGridSolution_missingPigeon]
          exact length_encodeSolBits _ _ _ _ _ x 0 0 hb' (Nat.zero_le _) (Nat.zero_le _)
        | invalidHole x =>
          rw [encodeGridSolution_invalidHole]
          exact length_encodeSolBits _ _ _ _ _ x 0 0 hb' (Nat.zero_le _) (Nat.zero_le _)
        | interception x y =>
          rw [encodeGridSolution_interception]
          exact length_encodeSolBits _ _ _ _ _ x 0 y hb'.1 (Nat.zero_le _) hb'.2
        | genesis x y =>
          rw [encodeGridSolution_genesis]
          exact length_encodeSolBits _ _ _ _ _ x 0 y hb'.1 (Nat.zero_le _) hb'.2
        | emptyHole x =>
          rw [encodeGridSolution_emptyHole]
          exact length_encodeSolBits _ _ _ _ _ x 0 0 hb' (Nat.zero_le _) (Nat.zero_le _)
      have hnotcol : ((encodeGridSolution I.N I.M sb).getD 0 false &&
          !(encodeGridSolution I.N I.M sb).getD 1 false &&
          (encodeGridSolution I.N I.M sb).getD 2 false) = false := by
        cases sb <;> simp [encodeGridSolution_missingPigeon, encodeGridSolution_invalidHole,
          encodeGridSolution_interception, encodeGridSolution_genesis,
          encodeGridSolution_emptyHole, encodeSolBits_eq]
      simp only [encodeExtGridSolution_base]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
      have hnc : ¬ (((encodeGridSolution I.N I.M sb).getD 0 false &&
          !(encodeGridSolution I.N I.M sb).getD 1 false &&
          (encodeGridSolution I.N I.M sb).getD 2 false) = true) := by
        rw [hnotcol]; decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnc)]
      exact verifyGridSol_mpr_of_bounds hsb hb'

theorem computableInPolyTime_verifyExtGridSol :
    ComputableInPolyTime verifyExtGridSol (encPair encExtGridInstance encBits) encBool := by
  have hI : ComputableInPolyTime (Prod.fst : ExtGridInstance × List Bool → ExtGridInstance)
      (encPair encExtGridInstance encBits) encExtGridInstance := fst _ _
  have hw : ComputableInPolyTime (Prod.snd : ExtGridInstance × List Bool → List Bool)
      (encPair encExtGridInstance encBits) encBits := snd _ _
  have hN := encExtGridInstance_N_polyTime hI
  have hM := encExtGridInstance_M_polyTime hI
  have hA := encExtGridInstance_A_polyTime hI
  have hB := encExtGridInstance_B_polyTime hI
  have hr := encExtGridInstance_r_polyTime hI
  have hb := encExtGridInstance_b_polyTime hI
  have _hc := encExtGridInstance_c_polyTime hI
  have hS := encExtGridInstance_S_polyTime hI
  have hP := encExtGridInstance_P_polyTime hI
  have _hNs : ComputableInPolyTime (fun p : ExtGridInstance × List Bool => p.1.N.size)
      (encPair encExtGridInstance encBits) encUnary := binary_size.comp hN
  have _hMs : ComputableInPolyTime (fun p : ExtGridInstance × List Bool => p.1.M.size)
      (encPair encExtGridInstance encBits) encUnary := binary_size.comp hM
  have htoG : ComputableInPolyTime (fun p : ExtGridInstance × List Bool => p.1.toGrid)
      (encPair encExtGridInstance encBits) encGridInstance :=
    encGridInstance_mk_polyTime hN hM hA hB hr hb hS hP
  have hx1 := computableInPolyTime_decodeSolX1 hN hw
  have hx2 := computableInPolyTime_decodeSolX2 hN hw
  have hy := computableInPolyTime_decodeSolY hN hw
  have _hS1 := computableInPolyTime_succBar hN hM hr hS hP hx1 hy
  have _hS2 := computableInPolyTime_succBar hN hM hr hS hP hx2 hy
  have hbase := computableInPolyTime_verifyGridSol.comp (htoG.prod hw)
  have _hlen : ComputableInPolyTime
      (fun p : ExtGridInstance × List Bool =>
        decide (p.2.length = 3 + 2 * p.1.N.size + p.1.M.size))
      (encPair encExtGridInstance encBits) encBool := by polytime
  have hcolBody : ComputableInPolyTime (fun p : ExtGridInstance × List Bool =>
      (!p.1.r) && p.1.c &&
      decide (1 ≤ decodeSolX1 p.1.N p.2) && decide (decodeSolX1 p.1.N p.2 ≤ p.1.N) &&
      decide (1 ≤ decodeSolX2 p.1.N p.2) && decide (decodeSolX2 p.1.N p.2 ≤ p.1.N) &&
      decide (1 ≤ decodeSolY p.1.N p.2) && decide (decodeSolY p.1.N p.2 + 1 ≤ p.1.M) &&
      !decide (decodeSolX1 p.1.N p.2 = decodeSolX2 p.1.N p.2) &&
      (p.1.succ (decodeSolX1 p.1.N p.2) (decodeSolY p.1.N p.2)).isSome &&
      (p.1.succ (decodeSolX2 p.1.N p.2) (decodeSolY p.1.N p.2)).isSome &&
      decide ((p.1.succ (decodeSolX1 p.1.N p.2) (decodeSolY p.1.N p.2)).getD 0 =
        (p.1.succ (decodeSolX2 p.1.N p.2) (decodeSolY p.1.N p.2)).getD 0))
      (encPair encExtGridInstance encBits) encBool := by polytime
  unfold verifyExtGridSol
  polytime

theorem extGridSubtype_mem_FNP {P : ExtGridInstance → Prop} (hPV : ∀ I, P I → I.Valid) :
    (fun (I : { I : ExtGridInstance // P I }) w => ExtGridRel I.1 w) ∈
      FNP (encExtGridSubtype P) := by
  have hval := computableInPolyTime_extGridSubtype_val (P := P)
  have hN := encExtGridInstance_N_polyTime hval
  have hM := encExtGridInstance_M_polyTime hval
  have hNs : ComputableInPolyTime (fun I : { I : ExtGridInstance // P I } => I.1.N.size)
      (encExtGridSubtype P) encUnary := binary_size.comp hN
  have hMs : ComputableInPolyTime (fun I : { I : ExtGridInstance // P I } => I.1.M.size)
      (encExtGridSubtype P) encUnary := binary_size.comp hM
  have hlenFun : ComputableInPolyTime
      (fun I : { I : ExtGridInstance // P I } => 3 + 2 * I.1.N.size + I.1.M.size)
      (encExtGridSubtype P) encUnary := by polytime
  obtain ⟨poly, hpoly⟩ := (polyBounded hlenFun).exists_polynomial
  refine mem_FNP.mpr ⟨⟨poly, fun I w hw => ?_⟩,
    fun p => verifyExtGridSol (p.1.1, p.2), ?_,
    fun I w => (verifyExtGridSol_eq_true_iff (hPV I.1 I.2) w).symm⟩
  · rcases extGridRel_iff.mp hw with ⟨s, rfl, hs⟩
    have hb := isExtGridSolution_bounds (hPV I.1 I.2) hs
    have hwl : (encodeExtGridSolution I.1.N I.1.M s).length =
        3 + 2 * I.1.N.size + I.1.M.size := by
      cases s with
      | collision x₁ x₂ y =>
        rw [encodeExtGridSolution_collision]
        exact length_encodeSolBits _ _ _ _ _ x₁ x₂ y hb.1 hb.2.1 hb.2.2
      | base sb =>
        rw [encodeExtGridSolution_base]
        cases sb with
        | missingPigeon x =>
          rw [encodeGridSolution_missingPigeon]
          exact length_encodeSolBits _ _ _ _ _ x 0 0 hb (Nat.zero_le _) (Nat.zero_le _)
        | invalidHole x =>
          rw [encodeGridSolution_invalidHole]
          exact length_encodeSolBits _ _ _ _ _ x 0 0 hb (Nat.zero_le _) (Nat.zero_le _)
        | interception x y =>
          rw [encodeGridSolution_interception]
          exact length_encodeSolBits _ _ _ _ _ x 0 y hb.1 (Nat.zero_le _) hb.2
        | genesis x y =>
          rw [encodeGridSolution_genesis]
          exact length_encodeSolBits _ _ _ _ _ x 0 y hb.1 (Nat.zero_le _) hb.2
        | emptyHole x =>
          rw [encodeGridSolution_emptyHole]
          exact length_encodeSolBits _ _ _ _ _ x 0 0 hb (Nat.zero_le _) (Nat.zero_le _)
    exact hwl ▸ hpoly I
  · exact computableInPolyTime_verifyExtGridSol.comp
      ((computableInPolyTime_extGridSubtype_val.comp (fst _ _)).prod (snd _ _))

theorem ExtGrid_mem_FNP : ExtGrid ∈ FNP encValidExtGrid := extGridSubtype_mem_FNP fun _ h => h
theorem CollidingGrid_mem_FNP : CollidingGrid ∈ FNP encCollidingGrid :=
  extGridSubtype_mem_FNP fun _ h => h.1
theorem PigeonCircuit_mem_FNP : PigeonCircuit ∈ FNP encPigeonCircuit :=
  extGridSubtype_mem_FNP fun _ h => h.1
theorem PathPigeonCircuit_mem_FNP (f : ℕ → ℕ) :
    PathPigeonCircuit f ∈ FNP (encPathPigeonCircuit f) :=
  extGridSubtype_mem_FNP fun _ h => h.1
theorem SoDNoMerge_mem_FNP : SoDNoMerge ∈ FNP encSoDNoMerge :=
  extGridSubtype_mem_FNP fun _ h => h.1

/-! ### Properties of the search-problem meet (`searchMeet`, Section 1) -/

private theorem nat_poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem isTotalSearch_searchMeet {α₁ α₂ : Type} {R₁ : α₁ → List Bool → Prop}
    {R₂ : α₂ → List Bool → Prop} (h₁ : IsTotalSearch R₁) :
    IsTotalSearch (searchMeet R₁ R₂) := fun p => by
  obtain ⟨w, hw⟩ := h₁ p.1
  exact ⟨false :: w, searchMeet_false_cons.mpr hw⟩

theorem searchMeet_mem_FNP {α₁ α₂ : Type} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {R₁ : α₁ → List Bool → Prop} {R₂ : α₂ → List Bool → Prop}
    (h₁ : R₁ ∈ FNP enc₁) (h₂ : R₂ ∈ FNP enc₂) :
    searchMeet R₁ R₂ ∈ FNP (encPair enc₁ enc₂) := by
  obtain ⟨⟨p₁, hp₁⟩, V₁, hV₁, hR₁⟩ := mem_FNP.mp h₁
  obtain ⟨⟨p₂, hp₂⟩, V₂, hV₂, hR₂⟩ := mem_FNP.mp h₂
  have hl1 : ∀ p : α₁ × α₂, (enc₁ p.1).length ≤ (encPair enc₁ enc₂ p).length := by
    rintro ⟨a₁, a₂⟩
    simp only [encPair_apply, List.length_append]
    have hf : (enc₁ a₁).length ≤ (Turing.MultiTapeTM.frame (enc₁ a₁)).length := by
      simp [Turing.MultiTapeTM.frame]; omega
    exact le_trans hf (Nat.le_add_right _ _)
  have hl2 : ∀ p : α₁ × α₂, (enc₂ p.2).length ≤ (encPair enc₁ enc₂ p).length := by
    rintro ⟨a₁, a₂⟩
    simp only [encPair_apply, List.length_append]
    exact Nat.le_add_left _ _
  refine mem_FNP.mpr ⟨⟨p₁ + p₂ + 1, fun p w hw => ?_⟩,
    fun x => !x.2.isEmpty &&
      if x.2.headD false then V₂ (x.1.2, x.2.tail) else V₁ (x.1.1, x.2.tail),
    by fun_prop, fun p w => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_one]
    cases w with
    | nil => exact (searchMeet_nil hw).elim
    | cons b u =>
      cases b with
      | false =>
        have hle := (hp₁ p.1 u (searchMeet_false_cons.mp hw)).trans
          (nat_poly_eval_mono p₁ (hl1 p))
        simp only [List.length_cons]; omega
      | true =>
        have hle := (hp₂ p.2 u (searchMeet_true_cons.mp hw)).trans
          (nat_poly_eval_mono p₂ (hl2 p))
        simp only [List.length_cons]; omega
  · cases w with
    | nil => simp
    | cons b u =>
      cases b <;> simp [hR₁, hR₂]

/-- Any problem reducing to both `R₁` and `R₂` reduces to their meet `R₁ ⋏ R₂`. -/
theorem searchReducible_searchMeet {α α₁ α₂ : Type}
    {enc : α ↪ List Bool} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {R : α → List Bool → Prop} {R₁ : α₁ → List Bool → Prop} {R₂ : α₂ → List Bool → Prop}
    (h₁ : SearchReducible enc enc₁ R R₁) (h₂ : SearchReducible enc enc₂ R R₂)
    (htot₁ : IsTotalSearch R₁) :
    SearchReducible enc (encPair enc₁ enc₂) R (searchMeet R₁ R₂) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, _, hsol₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, _, hsol₂⟩ := h₂
  refine SearchReducible.of_isTotalSearch (isTotalSearch_searchMeet htot₁)
    (hf₁.prod hf₂)
    (g := fun p => if p.2.headD false then g₂ (p.1, p.2.tail) else g₁ (p.1, p.2.tail))
    (by fun_prop) fun a w hw => ?_
  cases w with
  | nil => exact (searchMeet_nil hw).elim
  | cons b u =>
    cases b with
    | false => simpa using hsol₁ a u (searchMeet_false_cons.mp hw)
    | true => simpa using hsol₂ a u (searchMeet_true_cons.mp hw)

/-- The meet `R₁ ⋏ R₂` reduces to its left component `R₁` whenever `R₁` is total. -/
theorem searchMeet_searchReducible_left {α₁ α₂ : Type}
    {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {R₁ : α₁ → List Bool → Prop} {R₂ : α₂ → List Bool → Prop} (htot₁ : IsTotalSearch R₁) :
    SearchReducible (encPair enc₁ enc₂) enc₁ (searchMeet R₁ R₂) R₁ :=
  SearchReducible.of_isTotalSearch htot₁ (fst enc₁ enc₂)
    (g := fun p => false :: p.2) (by fun_prop) fun _ _ hw => searchMeet_false_cons.mpr hw

/-- The meet `R₁ ⋏ R₂` reduces to its right component `R₂` whenever `R₂` is total. -/
theorem searchMeet_searchReducible_right {α₁ α₂ : Type}
    {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool}
    {R₁ : α₁ → List Bool → Prop} {R₂ : α₂ → List Bool → Prop} (htot₂ : IsTotalSearch R₂) :
    SearchReducible (encPair enc₁ enc₂) enc₂ (searchMeet R₁ R₂) R₂ :=
  SearchReducible.of_isTotalSearch htot₂ (snd enc₁ enc₂)
    (g := fun p => true :: p.2) (by fun_prop) fun _ _ hw => searchMeet_true_cons.mpr hw

/-- General collapse criterion: if `R₁` is `𝒞₁`-complete, `R₂` is `𝒞₂`-complete, and
`R₁ ⋏ R₂ ≤ T` with `T ∈ 𝒞T` (where `𝒞T` is closed under search reductions on `FNP`), then
`𝒞₁ ∩ 𝒞₂ ⊆ 𝒞T`. -/
theorem subset_of_searchMeet_reducible
    {𝒞₁ 𝒞₂ 𝒞T : ∀ {α : Type}, (α ↪ List Bool) → Set (α → List Bool → Prop)}
    {α₁ α₂ β : Type} {enc₁ : α₁ ↪ List Bool} {enc₂ : α₂ ↪ List Bool} {encT : β ↪ List Bool}
    {R₁ : α₁ → List Bool → Prop} {R₂ : α₂ → List Bool → Prop} {T : β → List Bool → Prop}
    (hC₁ : SearchComplete 𝒞₁ enc₁ R₁) (hC₂ : SearchComplete 𝒞₂ enc₂ R₂)
    (htot₁ : IsTotalSearch R₁)
    (hred : SearchReducible (encPair enc₁ enc₂) encT (searchMeet R₁ R₂) T)
    (hT : T ∈ 𝒞T encT)
    (hFNP₁ : ∀ {α : Type} {enc : α ↪ List Bool}, 𝒞₁ enc ⊆ FNP enc)
    (hclosed : ∀ {α : Type} {enc : α ↪ List Bool} {R : α → List Bool → Prop},
      SearchReducible enc encT R T → R ∈ FNP enc → T ∈ 𝒞T encT → R ∈ 𝒞T enc)
    {α : Type} {enc : α ↪ List Bool} :
    𝒞₁ enc ∩ 𝒞₂ enc ⊆ 𝒞T enc := by
  intro R ⟨hR₁, hR₂⟩
  have h1 : SearchReducible enc enc₁ R R₁ := hC₁.2 enc R hR₁
  have h2 : SearchReducible enc enc₂ R R₂ := hC₂.2 enc R hR₂
  exact hclosed ((searchReducible_searchMeet h1 h2 htot₁).trans hred) (hFNP₁ hR₁) hT

end Papers.lipics_ccc_2022_33
