module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Logic.Relation
public import Papers.arxiv_2211_08787.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD

/-!
# Finite Automaton Encodings and Polynomial-Time Graph Reachability Primitives

Provides standard binary bitstring encodings (`Function.Embedding _ (List Bool)`) for finite
deterministic transition systems (`FinTS`), DPAs (`FinDPA`), DBAs (`FinDBA`), DCAs (`FinDCA`),
and transition-system homomorphisms (`FinHom`), together with their semantic realizations into
`Cslib.Automata.DA`, `DPA`, `DA.Buchi`, `DCA`, and `DAHom`.

Also establishes generic native multi-tape Turing-machine `ComputableInPolyTime` certificates for
simultaneous breadth-first reachability (`reachListFrom`) and nonempty-path reachability
(`reachPosListFrom`) on any finite vertex list, powering polynomial-time nontrivial MSCC tests
in Sections 3 and 4 of Löding & Stachon (`arXiv:2211.08787`).

## Main definitions

* `FinTS`, `FinDPA`, `FinDBA`, `FinDCA`, `FinHom`: concrete finite automaton representations.
* `encFinTS`, `encFinDPA`, `encFinDBA`, `encFinDCA`, `encFinHom`: binary bitstring encodings.
* `FinTS.toDA`, `FinDPA.toDPA`, `FinDBA.toBuchi`, `FinDCA.toDCA`, `FinHom.toDAHom`: semantic
  realizations on `Fin numStates` and `Fin numSymbols`.
* `reachListFrom`, `reachPosListFrom`: zero-or-more and one-or-more step reachability lists.

## Main results

* `mem_reachListFrom_iff`, `mem_reachPosListFrom_iff`: exact graph-theoretic characterizations
  via `Relation.ReflTransGen` and `Relation.TransGen`.
* `computableInPolyTime_reachListFrom`, `computableInPolyTime_reachPosListFrom`: uniform
  multi-tape polynomial-time certificates.
* `testBit_zero_eq_true_iff_odd`, `testBit_zero_eq_false_iff_even`: parity characterizations for
  bit-0 checks used in polynomial-time priority algorithms.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Turing.MultiTapeTM

/-! ### Concrete Finite Automaton Representations -/

/-- A concrete finite deterministic transition system represented by its transition table
`table : List (List ℕ)` and initial state `start : ℕ`. Row `q` gives the outgoing transitions
for each symbol `0 ≤ a < numSymbols`. -/
@[ext]
structure FinTS where
  /-- Transition table: `table[q][a]` is the successor of state `q` on symbol `a`. -/
  table : List (List ℕ)
  /-- Initial state index. -/
  start : ℕ
deriving DecidableEq

/-- Number of states in a concrete transition system. -/
@[expose]
def FinTS.numStates (T : FinTS) : ℕ :=
  T.table.length

/-- State count of a `FinTS` constructed from `table` and `start`. -/
@[simp]
theorem FinTS.numStates_mk (table : List (List ℕ)) (start : ℕ) :
    (FinTS.mk table start).numStates = table.length :=
  rfl

/-- Number of alphabet symbols in a concrete transition system (length of row `0`). -/
@[expose]
def FinTS.numSymbols (T : FinTS) : ℕ :=
  (T.table.headD []).length

/-- Alphabet size of a `FinTS` constructed from `table` and `start`. -/
@[simp]
theorem FinTS.numSymbols_mk (table : List (List ℕ)) (start : ℕ) :
    (FinTS.mk table start).numSymbols = (table.headD []).length :=
  rfl

/-- Totalized transition lookup in a concrete transition system. -/
@[expose]
def FinTS.step (T : FinTS) (q a : ℕ) : ℕ :=
  (T.table.getD q []).getD a 0

/-- Transition lookup in a `FinTS` constructed from `table` and `start`. -/
@[simp]
theorem FinTS.step_mk (table : List (List ℕ)) (start q a : ℕ) :
    (FinTS.mk table start).step q a = (table.getD q []).getD a 0 :=
  rfl

/-- Well-formedness of a `FinTS`: at least one state, valid initial state, uniform row length,
and every transition target lies below `numStates`. -/
def FinTS.WellFormed (T : FinTS) : Prop :=
  0 < T.numStates ∧ T.start < T.numStates ∧
    ∀ row ∈ T.table, row.length = T.numSymbols ∧ ∀ r ∈ row, r < T.numStates

/-- Characterization of `FinTS.WellFormed`. -/
theorem FinTS.wellFormed_iff {T : FinTS} :
    T.WellFormed ↔
      0 < T.numStates ∧ T.start < T.numStates ∧
        ∀ row ∈ T.table, row.length = T.numSymbols ∧ ∀ r ∈ row, r < T.numStates :=
  Iff.rfl

/-- Boolean checker for `FinTS.WellFormed`. -/
@[expose]
def FinTS.isWellFormed (T : FinTS) : Bool :=
  decide (0 < T.table.length) && decide (T.start < T.table.length) &&
    T.table.all fun row =>
      decide (row.length = T.numSymbols) && row.all fun r => decide (r < T.table.length)

/-- `FinTS.isWellFormed` decides `FinTS.WellFormed`. -/
theorem FinTS.isWellFormed_eq_true_iff (T : FinTS) :
    T.isWellFormed = true ↔ T.WellFormed := by
  simp only [FinTS.isWellFormed, FinTS.wellFormed_iff, FinTS.numStates, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  tauto

/-- Step targets in a well-formed `FinTS` stay below `numStates`. -/
theorem FinTS.step_lt {T : FinTS} (hT : T.WellFormed) {q a : ℕ}
    (hq : q < T.numStates) (ha : a < T.numSymbols) :
    T.step q a < T.numStates := by
  rw [FinTS.wellFormed_iff] at hT
  have hrow_mem : T.table[q]'hq ∈ T.table := List.getElem_mem hq
  obtain ⟨hlen, hbound⟩ := hT.2.2 _ hrow_mem
  have hget : T.table.getD q [] = T.table[q]'hq := List.getD_eq_getElem T.table [] hq
  have ha' : a < (T.table[q]'hq).length := hlen.symm ▸ ha
  have hval : T.step q a = (T.table[q]'hq)[a]'ha' := by
    rw [FinTS.step, hget, List.getD_eq_getElem _ 0 ha']
  rw [hval]
  exact hbound _ (List.getElem_mem ha')

/-- Semantic realization of a well-formed `FinTS` as a `Cslib.Automata.DA`. -/
@[expose]
def FinTS.toDA (T : FinTS) (hT : T.WellFormed) : DA (Fin T.numStates) (Fin T.numSymbols) where
  tr q a := ⟨T.step q.1 a.1, T.step_lt hT q.2 a.2⟩
  start := ⟨T.start, (FinTS.wellFormed_iff.1 hT).2.1⟩

/-- A concrete finite deterministic parity automaton (`FinTS` with priority list `prio`). -/
@[ext]
structure FinDPA where
  /-- Underlying finite transition system. -/
  toTS : FinTS
  /-- Priority list of length `toTS.numStates`. -/
  prio : List ℕ
deriving DecidableEq

/-- Well-formedness of a `FinDPA`. -/
def FinDPA.WellFormed (A : FinDPA) : Prop :=
  A.toTS.WellFormed ∧ A.prio.length = A.toTS.numStates

/-- Characterization of `FinDPA.WellFormed`. -/
theorem FinDPA.wellFormed_iff {A : FinDPA} :
    A.WellFormed ↔ A.toTS.WellFormed ∧ A.prio.length = A.toTS.numStates :=
  Iff.rfl

/-- Semantic realization of a well-formed `FinDPA` as a `DPA`. -/
@[expose]
def FinDPA.toDPA (A : FinDPA) (hA : A.WellFormed) :
    DPA (Fin A.toTS.numStates) (Fin A.toTS.numSymbols) where
  toDA := A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1
  prio q := A.prio.getD q.1 0

/-- A concrete finite deterministic Büchi automaton (`FinTS` with accepting-state flags). -/
@[ext]
structure FinDBA where
  /-- Underlying finite transition system. -/
  toTS : FinTS
  /-- Acceptance flags of length `toTS.numStates`. -/
  accept : List Bool
deriving DecidableEq

/-- Well-formedness of a `FinDBA`. -/
def FinDBA.WellFormed (A : FinDBA) : Prop :=
  A.toTS.WellFormed ∧ A.accept.length = A.toTS.numStates

/-- Characterization of `FinDBA.WellFormed`. -/
theorem FinDBA.wellFormed_iff {A : FinDBA} :
    A.WellFormed ↔ A.toTS.WellFormed ∧ A.accept.length = A.toTS.numStates :=
  Iff.rfl

/-- Semantic realization of a well-formed `FinDBA` as a `DA.Buchi`. -/
@[expose]
def FinDBA.toBuchi (A : FinDBA) (hA : A.WellFormed) :
    DA.Buchi (Fin A.toTS.numStates) (Fin A.toTS.numSymbols) where
  toDA := A.toTS.toDA (FinDBA.wellFormed_iff.1 hA).1
  accept := { q | A.accept.getD q.1 false = true }

/-- A concrete finite deterministic co-Büchi automaton (`FinTS` with accepting-state flags). -/
@[ext]
structure FinDCA where
  /-- Underlying finite transition system. -/
  toTS : FinTS
  /-- Acceptance flags of length `toTS.numStates`. -/
  accept : List Bool
deriving DecidableEq

/-- Well-formedness of a `FinDCA`. -/
def FinDCA.WellFormed (A : FinDCA) : Prop :=
  A.toTS.WellFormed ∧ A.accept.length = A.toTS.numStates

/-- Characterization of `FinDCA.WellFormed`. -/
theorem FinDCA.wellFormed_iff {A : FinDCA} :
    A.WellFormed ↔ A.toTS.WellFormed ∧ A.accept.length = A.toTS.numStates :=
  Iff.rfl

/-- Semantic realization of a well-formed `FinDCA` as a `DCA`. -/
@[expose]
def FinDCA.toDCA (A : FinDCA) (hA : A.WellFormed) :
    DCA (Fin A.toTS.numStates) (Fin A.toTS.numSymbols) where
  toDA := A.toTS.toDA (FinDCA.wellFormed_iff.1 hA).1
  accept := { q | A.accept.getD q.1 false = true }

/-- Concrete surjective homomorphism `h : T → T'` encoded as a list of target state indices. -/
def FinHomWellFormed (T T' : FinTS) (h : List ℕ) : Prop :=
  T.numSymbols = T'.numSymbols ∧
    h.length = T.numStates ∧
    (∀ q < T.numStates, h.getD q 0 < T'.numStates) ∧
    h.getD T.start 0 = T'.start ∧
    (∀ q < T.numStates, ∀ a < T.numSymbols,
      h.getD (T.step q a) 0 = T'.step (h.getD q 0) a) ∧
    (∀ q' < T'.numStates, ∃ q < T.numStates, h.getD q 0 = q')

/-- Characterization of `FinHomWellFormed`. -/
theorem finHomWellFormed_iff {T T' : FinTS} {h : List ℕ} :
    FinHomWellFormed T T' h ↔
      T.numSymbols = T'.numSymbols ∧
      h.length = T.numStates ∧
      (∀ q < T.numStates, h.getD q 0 < T'.numStates) ∧
      h.getD T.start 0 = T'.start ∧
      (∀ q < T.numStates, ∀ a < T.numSymbols,
        h.getD (T.step q a) 0 = T'.step (h.getD q 0) a) ∧
      (∀ q' < T'.numStates, ∃ q < T.numStates, h.getD q 0 = q') :=
  Iff.rfl

/-- Semantic realization of a well-formed `FinHom` as a `DAHom` (when alphabets have matching
size). -/
@[expose]
def finHomToDAHom {T T' : FinTS} (hT : T.WellFormed) (hT' : T'.WellFormed)
    (h : List ℕ) (hh : FinHomWellFormed T T' h) (hsym : T.numSymbols = T'.numSymbols) :
    DAHom (T.toDA hT)
      ({ tr := fun q a => (T'.toDA hT').tr q ⟨a.1, hsym ▸ a.2⟩
         start := (T'.toDA hT').start } : DA (Fin T'.numStates) (Fin T.numSymbols)) where
  toFun q := ⟨h.getD q.1 0, (finHomWellFormed_iff.1 hh).2.2.1 q.1 q.2⟩
  map_start := Fin.ext (finHomWellFormed_iff.1 hh).2.2.2.1
  map_tr q a := Fin.ext ((finHomWellFormed_iff.1 hh).2.2.2.2.1 q.1 q.2 a.1 a.2)

/-- `finHomToDAHom` is surjective. -/
theorem finHomToDAHom_surjective {T T' : FinTS} (hT : T.WellFormed) (hT' : T'.WellFormed)
    (h : List ℕ) (hh : FinHomWellFormed T T' h) (hsym : T.numSymbols = T'.numSymbols) :
    Function.Surjective (finHomToDAHom hT hT' h hh hsym) := by
  intro q'
  obtain ⟨q, hq, hqq'⟩ := (finHomWellFormed_iff.1 hh).2.2.2.2.2 q'.1 q'.2
  exact ⟨⟨q, hq⟩, Fin.ext hqq'⟩

/-! ### Binary Bitstring Encodings and `ComputableInPolyTime` Rules -/

/-- Binary encoding of `FinTS` as `(table, start)` under
`encPair (encList (encList encNat)) encNat`. -/
def encFinTS : FinTS ↪ List Bool where
  toFun T := encPair (encList (encList encNat)) encNat (T.table, T.start)
  inj' T₁ T₂ h := by
    have hp := (encPair (encList (encList encNat)) encNat).injective h
    exact FinTS.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2

/-- Evaluation lemma for `encFinTS`. -/
theorem encFinTS_apply (T : FinTS) :
    encFinTS T = encPair (encList (encList encNat)) encNat (T.table, T.start) := by
  rfl

/-- Binary encoding of `FinDPA` as `(toTS, prio)`. -/
def encFinDPA : FinDPA ↪ List Bool where
  toFun A := encPair encFinTS (encList encNat) (A.toTS, A.prio)
  inj' A₁ A₂ h := by
    have hp := (encPair encFinTS (encList encNat)).injective h
    exact FinDPA.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2

/-- Evaluation lemma for `encFinDPA`. -/
theorem encFinDPA_apply (A : FinDPA) :
    encFinDPA A = encPair encFinTS (encList encNat) (A.toTS, A.prio) := by
  rfl

/-- Binary encoding of `FinDBA` as `(toTS, accept)`. -/
def encFinDBA : FinDBA ↪ List Bool where
  toFun A := encPair encFinTS encBits (A.toTS, A.accept)
  inj' A₁ A₂ h := by
    have hp := (encPair encFinTS encBits).injective h
    exact FinDBA.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2

/-- Evaluation lemma for `encFinDBA`. -/
theorem encFinDBA_apply (A : FinDBA) :
    encFinDBA A = encPair encFinTS encBits (A.toTS, A.accept) := by
  rfl

/-- Binary encoding of `FinDCA` as `(toTS, accept)`. -/
def encFinDCA : FinDCA ↪ List Bool where
  toFun A := encPair encFinTS encBits (A.toTS, A.accept)
  inj' A₁ A₂ h := by
    have hp := (encPair encFinTS encBits).injective h
    exact FinDCA.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2

/-- Evaluation lemma for `encFinDCA`. -/
theorem encFinDCA_apply (A : FinDCA) :
    encFinDCA A = encPair encFinTS encBits (A.toTS, A.accept) := by
  rfl

/-- Reading `FinTS.table` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finTS_table {α : Type} {enc : α ↪ List Bool} {f : α → FinTS}
    (hf : ComputableInPolyTime f enc encFinTS) :
    ComputableInPolyTime (fun a => (f a).table) enc (encList (encList encNat)) := by
  have h1 : ComputableInPolyTime (fun T : FinTS => (T.table, T.start)) encFinTS
      (encPair (encList (encList encNat)) encNat) :=
    ComputableInPolyTime.id'.of_enc_eq fun T => (encFinTS_apply T).symm
  exact (ComputableInPolyTime.fst (encList (encList encNat)) encNat).comp (h1.comp hf)

/-- Reading `FinTS.start` is polynomial-time (binary). -/
@[fun_prop]
theorem computableInPolyTime_finTS_start {α : Type} {enc : α ↪ List Bool} {f : α → FinTS}
    (hf : ComputableInPolyTime f enc encFinTS) :
    ComputableInPolyTime (fun a => (f a).start) enc encNat := by
  have h1 : ComputableInPolyTime (fun T : FinTS => (T.table, T.start)) encFinTS
      (encPair (encList (encList encNat)) encNat) :=
    ComputableInPolyTime.id'.of_enc_eq fun T => (encFinTS_apply T).symm
  exact (ComputableInPolyTime.snd (encList (encList encNat)) encNat).comp (h1.comp hf)

/-- Constructing `FinTS.mk` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finTS_mk {α : Type} {enc : α ↪ List Bool}
    {table : α → List (List ℕ)} {start : α → ℕ}
    (ht : ComputableInPolyTime table enc (encList (encList encNat)))
    (hs : ComputableInPolyTime start enc encNat) :
    ComputableInPolyTime (fun a => FinTS.mk (table a) (start a)) enc encFinTS := by
  have h1 : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => FinTS.mk p.1 p.2)
      (encPair (encList (encList encNat)) encNat) encFinTS :=
    ComputableInPolyTime.id'.of_enc_eq fun ⟨t, s⟩ => encFinTS_apply ⟨t, s⟩
  exact h1.comp (ht.prod hs)

/-- Reading `FinTS.numStates` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finTS_numStates_unary {α : Type} {enc : α ↪ List Bool}
    {f : α → FinTS} (hf : ComputableInPolyTime f enc encFinTS) :
    ComputableInPolyTime (fun a => (f a).numStates) enc encUnary :=
  (ComputableInPolyTime.length_list (encList encNat)).comp (computableInPolyTime_finTS_table hf)

/-- Reading `FinTS.numSymbols` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finTS_numSymbols_unary {α : Type} {enc : α ↪ List Bool}
    {f : α → FinTS} (hf : ComputableInPolyTime f enc encFinTS) :
    ComputableInPolyTime (fun a => (f a).numSymbols) enc encUnary :=
  (ComputableInPolyTime.length_list encNat).comp
    ((ComputableInPolyTime.headD (encA := encList encNat)
      (encL := encList (encList encNat)) []).comp (computableInPolyTime_finTS_table hf))

/-- Evaluating `FinTS.step` at binary indices is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finTS_step {α : Type} {enc : α ↪ List Bool}
    {T : α → FinTS} {q a : α → ℕ}
    (hT : ComputableInPolyTime T enc encFinTS)
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => (T x).step (q x) (a x)) enc encNat := by
  have hrow : ComputableInPolyTime (fun x => (T x).table.getD (q x) []) enc (encList encNat) :=
    ComputableInPolyTime.listGetD_binary [] (computableInPolyTime_finTS_table hT) hq
  exact ComputableInPolyTime.listGetD_binary 0 hrow ha

/-- Reading `FinDPA.toTS` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finDPA_toTS {α : Type} {enc : α ↪ List Bool} {f : α → FinDPA}
    (hf : ComputableInPolyTime f enc encFinDPA) :
    ComputableInPolyTime (fun a => (f a).toTS) enc encFinTS := by
  have h1 : ComputableInPolyTime (fun A : FinDPA => (A.toTS, A.prio)) encFinDPA
      (encPair encFinTS (encList encNat)) :=
    ComputableInPolyTime.id'.of_enc_eq fun A => (encFinDPA_apply A).symm
  exact (ComputableInPolyTime.fst encFinTS (encList encNat)).comp (h1.comp hf)

/-- Reading `FinDPA.prio` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finDPA_prio {α : Type} {enc : α ↪ List Bool} {f : α → FinDPA}
    (hf : ComputableInPolyTime f enc encFinDPA) :
    ComputableInPolyTime (fun a => (f a).prio) enc (encList encNat) := by
  have h1 : ComputableInPolyTime (fun A : FinDPA => (A.toTS, A.prio)) encFinDPA
      (encPair encFinTS (encList encNat)) :=
    ComputableInPolyTime.id'.of_enc_eq fun A => (encFinDPA_apply A).symm
  exact (ComputableInPolyTime.snd encFinTS (encList encNat)).comp (h1.comp hf)

/-- Constructing `FinDPA.mk` is polynomial-time. -/
theorem computableInPolyTime_finDPA_mk {α : Type} {enc : α ↪ List Bool}
    {ts : α → FinTS} {prio : α → List ℕ}
    (hts : ComputableInPolyTime ts enc encFinTS)
    (hp : ComputableInPolyTime prio enc (encList encNat)) :
    ComputableInPolyTime (fun a => FinDPA.mk (ts a) (prio a)) enc encFinDPA := by
  exact (hts.prod hp).of_enc_eq fun a => encFinDPA_apply ⟨ts a, prio a⟩

/-- Reading `FinDBA.toTS` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finDBA_toTS {α : Type} {enc : α ↪ List Bool} {f : α → FinDBA}
    (hf : ComputableInPolyTime f enc encFinDBA) :
    ComputableInPolyTime (fun a => (f a).toTS) enc encFinTS := by
  have h1 : ComputableInPolyTime (fun A : FinDBA => (A.toTS, A.accept)) encFinDBA
      (encPair encFinTS encBits) :=
    ComputableInPolyTime.id'.of_enc_eq fun A => (encFinDBA_apply A).symm
  exact (ComputableInPolyTime.fst encFinTS encBits).comp (h1.comp hf)

/-- Reading `FinDBA.accept` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finDBA_accept {α : Type} {enc : α ↪ List Bool} {f : α → FinDBA}
    (hf : ComputableInPolyTime f enc encFinDBA) :
    ComputableInPolyTime (fun a => (f a).accept) enc encBits := by
  have h1 : ComputableInPolyTime (fun A : FinDBA => (A.toTS, A.accept)) encFinDBA
      (encPair encFinTS encBits) :=
    ComputableInPolyTime.id'.of_enc_eq fun A => (encFinDBA_apply A).symm
  exact (ComputableInPolyTime.snd encFinTS encBits).comp (h1.comp hf)

/-- Constructing `FinDBA.mk` is polynomial-time. -/
theorem computableInPolyTime_finDBA_mk {α : Type} {enc : α ↪ List Bool}
    {ts : α → FinTS} {acc : α → List Bool}
    (hts : ComputableInPolyTime ts enc encFinTS)
    (ha : ComputableInPolyTime acc enc encBits) :
    ComputableInPolyTime (fun a => FinDBA.mk (ts a) (acc a)) enc encFinDBA := by
  exact (hts.prod ha).of_enc_eq fun a => encFinDBA_apply ⟨ts a, acc a⟩

/-- Reading `FinDCA.toTS` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finDCA_toTS {α : Type} {enc : α ↪ List Bool} {f : α → FinDCA}
    (hf : ComputableInPolyTime f enc encFinDCA) :
    ComputableInPolyTime (fun a => (f a).toTS) enc encFinTS := by
  have h1 : ComputableInPolyTime (fun A : FinDCA => (A.toTS, A.accept)) encFinDCA
      (encPair encFinTS encBits) :=
    ComputableInPolyTime.id'.of_enc_eq fun A => (encFinDCA_apply A).symm
  exact (ComputableInPolyTime.fst encFinTS encBits).comp (h1.comp hf)

/-- Reading `FinDCA.accept` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_finDCA_accept {α : Type} {enc : α ↪ List Bool} {f : α → FinDCA}
    (hf : ComputableInPolyTime f enc encFinDCA) :
    ComputableInPolyTime (fun a => (f a).accept) enc encBits := by
  have h1 : ComputableInPolyTime (fun A : FinDCA => (A.toTS, A.accept)) encFinDCA
      (encPair encFinTS encBits) :=
    ComputableInPolyTime.id'.of_enc_eq fun A => (encFinDCA_apply A).symm
  exact (ComputableInPolyTime.snd encFinTS encBits).comp (h1.comp hf)

/-- Constructing `FinDCA.mk` is polynomial-time. -/
theorem computableInPolyTime_finDCA_mk {α : Type} {enc : α ↪ List Bool}
    {ts : α → FinTS} {acc : α → List Bool}
    (hts : ComputableInPolyTime ts enc encFinTS)
    (ha : ComputableInPolyTime acc enc encBits) :
    ComputableInPolyTime (fun a => FinDCA.mk (ts a) (acc a)) enc encFinDCA := by
  exact (hts.prod ha).of_enc_eq fun a => encFinDCA_apply ⟨ts a, acc a⟩

/-- `List.range n` encoded in binary (`encList encNat`) from unary `n` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_range_binary {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => List.range (n a)) enc (encList encNat) := by
  have hmap : ComputableInPolyTime (List.map (fun k : ℕ => k))
      (encList encUnary) (encList encNat) :=
    ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
  have hcomp := hmap.comp (ComputableInPolyTime.unary_range' hn)
  simpa only [Function.comp_def, List.map_id'] using hcomp

/-- Testing parity (`Nat.testBit n 0`, i.e. `Odd n`) on binary naturals is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isOdd_binary {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun a => (n a).testBit 0) enc encBool :=
  ComputableInPolyTime.binary_testBit hn (ComputableInPolyTime.const 0)

/-- `Nat.testBit n 0 = true` iff `Odd n`. -/
theorem testBit_zero_eq_true_iff_odd (n : ℕ) :
    n.testBit 0 = true ↔ Odd n := by
  rw [Nat.testBit_zero, Nat.odd_iff]
  simp

/-- `Nat.testBit n 0 = false` iff `Even n`. -/
theorem testBit_zero_eq_false_iff_even (n : ℕ) :
    n.testBit 0 = false ↔ Even n := by
  rw [← Bool.not_eq_true, testBit_zero_eq_true_iff_odd, ← Nat.not_odd_iff_even]

/-- Binary `≤` comparison is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_binary_le {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by
  have h := ComputableInPolyTime.decide_not (ComputableInPolyTime.binary_lt' hg hf)
  have heq : (fun a => decide (f a ≤ g a)) = fun a => decide (¬ g a < f a) := by
    funext a; simp only [Nat.not_lt]
  rwa [heq]

/-- `List.flatMap` with a fixed outer list and a polynomial-time inner list generator is
polynomial-time when the inner lists are uniformly sublists or uniformly length-bounded. -/
theorem computableInPolyTime_cartesian {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {lA : γ → List α} {lB : γ → List β}
    (hA : ComputableInPolyTime lA encIn (encList encA))
    (hB : ComputableInPolyTime lB encIn (encList encB)) :
    ComputableInPolyTime (fun x => (lA x).flatMap fun a => (lB x).map fun b => (a, b))
      encIn (encList (encPair encA encB)) := by
  have hstep : ComputableInPolyTime
      (fun p : (List β × List (α × β)) × α =>
        p.1.2 ++ p.1.1.map fun b => (p.2, b))
      (encPair (encPair (encList encB) (encList (encPair encA encB))) encA)
      (encList (encPair encA encB)) := by
    have hp := ComputableInPolyTime.fst (encPair (encList encB) (encList (encPair encA encB))) encA
    have ha := ComputableInPolyTime.snd (encPair (encList encB) (encList (encPair encA encB))) encA
    have hlB := hp.fst'
    have hacc := hp.snd'
    have hmapped : ComputableInPolyTime
        (fun p : (List β × List (α × β)) × α => p.1.1.map fun b => (p.2, b))
        (encPair (encPair (encList encB) (encList (encPair encA encB))) encA)
        (encList (encPair encA encB)) :=
      ComputableInPolyTime.mapWithInput hlB
        ((ha.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.listAppend' hacc hmapped
  have hfold : ComputableInPolyTime
      (fun x => (lA x).foldl (fun acc a => acc ++ (lB x).map fun b => (a, b)) [])
      encIn (encList (encPair encA encB)) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encA) (encL := encList encA) (encB := encList (encPair encA encB))
      (encP := encList encB) (step := fun lb acc a => acc ++ lb.map fun b => (a, b))
      hB hA (ComputableInPolyTime.const []) hstep
      (growth := fun x => (lB x).length * (2 * (2 * (encList encA (lA x)).length + 1 +
        (encList encB (lB x)).length) + 1)) ?_ ?_
    · have hlenB := ((ComputableInPolyTime.length_list encB).comp hB).polyBounded
      have hEA := hA.polyBounded_length
      have hEB := hB.polyBounded_length
      have h1 := ((PolyBounded.const 2).mul hEA).add (.const 1)
      have h2 := ((PolyBounded.const 2).mul (h1.add hEB)).add (.const 1)
      exact hlenB.mul h2
    · intro x state a ha
      rw [encList_append, List.length_append]
      apply Nat.add_le_add_left
      have hmem : ∀ p ∈ (lB x).map (fun b => (a, b)),
          (encPair encA encB p).length ≤
            2 * (encList encA (lA x)).length + 1 + (encList encB (lB x)).length := by
        intro p hp
        rcases List.mem_map.1 hp with ⟨b, hb, rfl⟩
        rw [length_encPair]
        have ha_le : (encA a).length ≤ (encList encA (lA x)).length :=
          SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA) (lA x) a ha
        have hb_le : (encB b).length ≤ (encList encB (lB x)).length :=
          SizedListEncoding.length_elem_le (encA := encB) (encL := encList encB) (lB x) b hb
        dsimp only
        omega
      have hle := length_encList_le (encPair encA encB) ((lB x).map (fun b => (a, b))) hmem
      simpa only [List.length_map] using hle
  have heq : (fun x => (lA x).foldl (fun acc a => acc ++ (lB x).map fun b => (a, b)) []) =
      fun x => (lA x).flatMap fun a => (lB x).map fun b => (a, b) := by
    funext x
    have haux : ∀ (l : List α) (acc : List (α × β)),
        l.foldl (fun s a => s ++ (lB x).map fun b => (a, b)) acc =
          acc ++ l.flatMap fun a => (lB x).map fun b => (a, b) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a l ih =>
        intro acc
        simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
    simpa using haux (lA x) []
  rwa [← heq]

/-! ### Generic Finite-Graph Reachability and Nontrivial-Cycle Primitives -/

section GraphReach

variable {α : Type*} [BEq α] [LawfulBEq α]

/-- One simultaneous breadth-first reachability expansion restricted to `verts`. -/
@[expose]
def stepReachList (verts : List α) (hasEdge : α → α → Bool) (s : List α) : List α :=
  verts.filter fun v => s.contains v || s.any fun u => hasEdge u v

/-- Zero-or-more step reachability inside `verts` starting from `u`. -/
@[expose]
def reachListFrom (verts : List α) (hasEdge : α → α → Bool) (u : α) : List α :=
  (stepReachList verts hasEdge)^[verts.length] (verts.filter (· == u))

/-- One-or-more step reachability inside `verts` starting from `u`. -/
@[expose]
def reachPosListFrom (verts : List α) (hasEdge : α → α → Bool) (u : α) : List α :=
  (stepReachList verts hasEdge)^[verts.length] (verts.filter (hasEdge u))

omit [LawfulBEq α] in
private theorem stepReachList_sublist (verts : List α) (hasEdge : α → α → Bool) (s : List α) :
    List.Sublist (stepReachList verts hasEdge s) verts :=
  List.filter_sublist

omit [LawfulBEq α] in
private theorem iter_stepReachList_sublist (verts : List α) (hasEdge : α → α → Bool)
    (init : List α) (hinit : List.Sublist init verts) (k : ℕ) :
    List.Sublist ((stepReachList verts hasEdge)^[k] init) verts := by
  induction k with
  | zero => exact hinit
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact stepReachList_sublist verts hasEdge _

omit [LawfulBEq α] in
/-- Every element of `reachListFrom verts hasEdge u` comes from `verts` in sublist order. -/
theorem reachListFrom_sublist (verts : List α) (hasEdge : α → α → Bool) (u : α) :
    List.Sublist (reachListFrom verts hasEdge u) verts :=
  iter_stepReachList_sublist verts hasEdge _ List.filter_sublist verts.length

private theorem mem_stepReachList_iff (verts : List α) (hasEdge : α → α → Bool)
    (s : List α) (v : α) :
    v ∈ stepReachList verts hasEdge s ↔
      v ∈ verts ∧ (v ∈ s ∨ ∃ u ∈ s, hasEdge u v = true) := by
  simp [stepReachList]

private theorem subset_stepReachList (verts : List α) (hasEdge : α → α → Bool)
    {s : List α} (hs : ∀ x ∈ s, x ∈ verts) :
    ∀ x ∈ s, x ∈ stepReachList verts hasEdge s := by
  intro x hx
  exact (mem_stepReachList_iff verts hasEdge s x).2 ⟨hs x hx, Or.inl hx⟩

private theorem iter_stepReachList_mono (verts : List α) (hasEdge : α → α → Bool)
    (init : List α) (hinit : ∀ x ∈ init, x ∈ verts) :
    ∀ k, ∀ x ∈ (stepReachList verts hasEdge)^[k] init,
      x ∈ (stepReachList verts hasEdge)^[k + 1] init := by
  intro k x hx
  rw [Function.iterate_succ_apply']
  apply subset_stepReachList verts hasEdge
  · intro y hy
    cases k with
    | zero => exact hinit y hy
    | succ k' =>
      rw [Function.iterate_succ_apply'] at hy
      exact ((mem_stepReachList_iff verts hasEdge _ y).1 hy).1
  · exact hx

private theorem iter_stepReachList_fixed (verts : List α) (hasEdge : α → α → Bool)
    (init : List α) (hinit : List.Sublist init verts) :
    ∀ v ∈ stepReachList verts hasEdge ((stepReachList verts hasEdge)^[verts.length] init),
      v ∈ (stepReachList verts hasEdge)^[verts.length] init := by
  classical
  have hsub : ∀ k, ((stepReachList verts hasEdge)^[k] init).toFinset ⊆ verts.toFinset := by
    intro k x hx
    rw [List.mem_toFinset] at hx ⊢
    exact (iter_stepReachList_sublist verts hasEdge init hinit k).subset hx
  have hmono : ∀ k, ((stepReachList verts hasEdge)^[k] init).toFinset ⊆
      ((stepReachList verts hasEdge)^[k + 1] init).toFinset := by
    intro k x hx
    rw [List.mem_toFinset] at hx ⊢
    exact iter_stepReachList_mono verts hasEdge init (fun y hy => hinit.subset hy) k x hx
  have hst : ∃ k ≤ verts.length,
      ((stepReachList verts hasEdge)^[k] init).toFinset =
        ((stepReachList verts hasEdge)^[k + 1] init).toFinset := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ verts.length + 1,
        k ≤ ((stepReachList verts hasEdge)^[k] init).toFinset.card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : ((stepReachList verts hasEdge)^[k] init).toFinset ⊂
            ((stepReachList verts hasEdge)^[k + 1] init).toFinset :=
          Finset.ssubset_iff_subset_ne.2 ⟨hmono k, hno k (by omega)⟩
        have hcard := Finset.card_lt_card hlt
        have hk' := ih (by omega)
        omega
    have hbig := hstrict (verts.length + 1) le_rfl
    have hle : ((stepReachList verts hasEdge)^[verts.length + 1] init).toFinset.card ≤
        verts.toFinset.card := Finset.card_le_card (hsub (verts.length + 1))
    have hvle : verts.toFinset.card ≤ verts.length := List.toFinset_card_le verts
    omega
  obtain ⟨k, hk, heq⟩ := hst
  have hfixed_from : ∀ m,
      ((stepReachList verts hasEdge)^[k + m] init).toFinset =
        ((stepReachList verts hasEdge)^[k] init).toFinset := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      ext x
      rw [← ih]
      simp only [List.mem_toFinset]
      have hsucc : k + (m + 1) = (k + m) + 1 := by omega
      rw [hsucc, Function.iterate_succ_apply', mem_stepReachList_iff]
      constructor
      · rintro ⟨hxV, hx | ⟨u, hu, huv⟩⟩
        · exact hx
        · have hu' : u ∈ (stepReachList verts hasEdge)^[k] init := by
            rw [← List.mem_toFinset, ← ih, List.mem_toFinset]; exact hu
          have hx' : x ∈ (stepReachList verts hasEdge)^[k + 1] init := by
            rw [Function.iterate_succ_apply', mem_stepReachList_iff]
            exact ⟨hxV, Or.inr ⟨u, hu', huv⟩⟩
          rw [← List.mem_toFinset, ih, heq, List.mem_toFinset]
          exact hx'
      · intro hx
        exact ⟨(iter_stepReachList_sublist verts hasEdge init hinit (k + m)).subset hx, Or.inl hx⟩
  intro v hv
  have hv' : v ∈ (stepReachList verts hasEdge)^[verts.length + 1] init := by
    rwa [Function.iterate_succ_apply']
  have h1 : verts.length = k + (verts.length - k) := by omega
  have h2 : verts.length + 1 = k + (verts.length - k + 1) := by omega
  rw [← List.mem_toFinset] at hv' ⊢
  rw [h2, hfixed_from] at hv'
  rw [h1, hfixed_from]
  exact hv'

/-- Exact characterization of `reachListFrom`: zero-or-more step reachability inside `verts`. -/
theorem mem_reachListFrom_iff (verts : List α) (hasEdge : α → α → Bool) (u v : α) :
    v ∈ reachListFrom verts hasEdge u ↔
      u ∈ verts ∧ v ∈ verts ∧
        Relation.ReflTransGen (fun x y => x ∈ verts ∧ y ∈ verts ∧ hasEdge x y = true) u v := by
  let R : α → α → Prop := fun x y => x ∈ verts ∧ y ∈ verts ∧ hasEdge x y = true
  constructor
  · intro hv
    have hsound : ∀ k w, w ∈ (stepReachList verts hasEdge)^[k] (verts.filter (· == u)) →
        u ∈ verts ∧ w ∈ verts ∧ Relation.ReflTransGen R u w := by
      intro k
      induction k with
      | zero =>
        intro w hw
        simp only [Function.iterate_zero, id_eq, List.mem_filter, beq_iff_eq] at hw
        rcases hw with ⟨hwV, rfl⟩
        exact ⟨hwV, hwV, Relation.ReflTransGen.refl⟩
      | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply', mem_stepReachList_iff] at hw
        rcases hw with ⟨hwV, hw | ⟨x, hx, hxw⟩⟩
        · exact ih w hw
        · obtain ⟨huV, hxV, hrx⟩ := ih x hx
          exact ⟨huV, hwV, hrx.tail ⟨hxV, hwV, hxw⟩⟩
    exact hsound verts.length v hv
  · rintro ⟨huV, hvV, hrel⟩
    induction hrel with
    | refl =>
      have h0 : u ∈ (stepReachList verts hasEdge)^[0] (verts.filter (· == u)) := by
        simp [huV]
      have hstep : ∀ k, u ∈ (stepReachList verts hasEdge)^[k] (verts.filter (· == u)) := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
          exact iter_stepReachList_mono verts hasEdge _
            (fun _ hy => (List.mem_filter.1 hy).1) k _ ih
      exact hstep verts.length
    | tail _ hxy ih =>
      obtain ⟨hxV, hyV, hxye⟩ := hxy
      have hx := ih hxV
      apply iter_stepReachList_fixed verts hasEdge (verts.filter (· == u)) List.filter_sublist
      exact (mem_stepReachList_iff verts hasEdge _ _).2 ⟨hyV, Or.inr ⟨_, hx, hxye⟩⟩

/-- Exact characterization of `reachPosListFrom`: nonempty-path reachability inside `verts`. -/
theorem mem_reachPosListFrom_iff (verts : List α) (hasEdge : α → α → Bool) {u : α}
    (huV : u ∈ verts) (v : α) :
    v ∈ reachPosListFrom verts hasEdge u ↔
      v ∈ verts ∧
        Relation.TransGen (fun x y => x ∈ verts ∧ y ∈ verts ∧ hasEdge x y = true) u v := by
  let R : α → α → Prop := fun x y => x ∈ verts ∧ y ∈ verts ∧ hasEdge x y = true
  constructor
  · intro hv
    have hsound : ∀ k w, w ∈ (stepReachList verts hasEdge)^[k] (verts.filter (hasEdge u)) →
        w ∈ verts ∧ Relation.TransGen R u w := by
      intro k
      induction k with
      | zero =>
        intro w hw
        simp only [Function.iterate_zero, id_eq, List.mem_filter] at hw
        exact ⟨hw.1, Relation.TransGen.single ⟨huV, hw.1, hw.2⟩⟩
      | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply', mem_stepReachList_iff] at hw
        rcases hw with ⟨hwV, hw | ⟨x, hx, hxw⟩⟩
        · exact ih w hw
        · obtain ⟨hxV, hrx⟩ := ih x hx
          exact ⟨hwV, hrx.tail ⟨hxV, hwV, hxw⟩⟩
    exact hsound verts.length v hv
  · rintro ⟨hvV, hrel⟩
    induction hrel with
    | single hux =>
      rename_i x
      obtain ⟨_, hxV, huxe⟩ := hux
      have h0 : x ∈ (stepReachList verts hasEdge)^[0] (verts.filter (hasEdge u)) := by
        simp [hxV, huxe]
      have hstep : ∀ k, x ∈ (stepReachList verts hasEdge)^[k] (verts.filter (hasEdge u)) := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
          exact iter_stepReachList_mono verts hasEdge _
            (fun _ hy => (List.mem_filter.1 hy).1) k _ ih
      exact hstep verts.length
    | tail _ hxy ih =>
      obtain ⟨hxV, hyV, hxye⟩ := hxy
      have hx := ih hxV
      apply iter_stepReachList_fixed verts hasEdge (verts.filter (hasEdge u)) List.filter_sublist
      exact (mem_stepReachList_iff verts hasEdge _ _).2 ⟨hyV, Or.inr ⟨_, hx, hxye⟩⟩

end GraphReach

section GraphReachPolyTime

variable {γ α : Type} [BEq α] [LawfulBEq α]
  {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}

/-- Uniform polynomial-time certificate for `reachListFrom`. -/
theorem computableInPolyTime_reachListFrom
    {verts : γ → List α} {hasEdge : γ → α → α → Bool} {u : γ → α}
    (hverts : ComputableInPolyTime verts encIn (encList encA))
    (hedge : ComputableInPolyTime (fun p : (γ × α) × α => hasEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool)
    (hu : ComputableInPolyTime u encIn encA) :
    ComputableInPolyTime (fun x => reachListFrom (verts x) (hasEdge x) (u x))
      encIn (encList encA) := by
  classical
  have hstep : ComputableInPolyTime
      (fun p : γ × List α => stepReachList (verts p.1) (hasEdge p.1) p.2)
      (encPair encIn (encList encA)) (encList encA) := by
    have hp1 := ComputableInPolyTime.fst encIn (encList encA)
    have hverts' := hverts.comp hp1
    have htest : ComputableInPolyTime
        (fun q : (γ × List α) × α =>
          q.1.2.contains q.2 || q.1.2.any fun w => hasEdge q.1.1 w q.2)
        (encPair (encPair encIn (encList encA)) encA) encBool := by
      have hq1 := ComputableInPolyTime.fst (encPair encIn (encList encA)) encA
      have hq2 := ComputableInPolyTime.snd (encPair encIn (encList encA)) encA
      have hs := hq1.snd'
      have hcont := ComputableInPolyTime.contains hs hq2
      have hany : ComputableInPolyTime
          (fun q : (γ × List α) × α => q.1.2.any fun w => hasEdge q.1.1 w q.2)
          (encPair (encPair encIn (encList encA)) encA) encBool := by
        refine ComputableInPolyTime.anyWithInput hs ?_
        have hr1 := ComputableInPolyTime.fst (encPair (encPair encIn (encList encA)) encA) encA
        have hr2 := ComputableInPolyTime.snd (encPair (encPair encIn (encList encA)) encA) encA
        exact hedge.comp (((hr1.fst'.fst').prod hr2).prod hr1.snd')
      exact ComputableInPolyTime.bool_or.comp (hcont.prod hany)
    exact ComputableInPolyTime.filterWithInput hverts' htest
  have hinit : ComputableInPolyTime (fun x => (verts x).filter (· == u x))
      encIn (encList encA) := by
    refine ComputableInPolyTime.filterWithInput hverts ?_
    have h1 := ComputableInPolyTime.fst encIn encA
    have h2 := ComputableInPolyTime.snd encIn encA
    have heq : (fun p : γ × α => p.2 == u p.1) = fun p => decide (p.2 = u p.1) := by
      funext p
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' h2 (hu.comp h1)
  have hcount : ComputableInPolyTime (fun x => (verts x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encA).comp hverts
  exact ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount hinit hstep
    hverts.polyBounded_length fun x i _ =>
      length_encList_sublist encA
        (iter_stepReachList_sublist (verts x) (hasEdge x) _ List.filter_sublist i)

/-- Uniform polynomial-time certificate for `reachPosListFrom`. -/
theorem computableInPolyTime_reachPosListFrom
    {verts : γ → List α} {hasEdge : γ → α → α → Bool} {u : γ → α}
    (hverts : ComputableInPolyTime verts encIn (encList encA))
    (hedge : ComputableInPolyTime (fun p : (γ × α) × α => hasEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool)
    (hu : ComputableInPolyTime u encIn encA) :
    ComputableInPolyTime (fun x => reachPosListFrom (verts x) (hasEdge x) (u x))
      encIn (encList encA) := by
  have hstep : ComputableInPolyTime
      (fun p : γ × List α => stepReachList (verts p.1) (hasEdge p.1) p.2)
      (encPair encIn (encList encA)) (encList encA) := by
    have hp1 := ComputableInPolyTime.fst encIn (encList encA)
    have hverts' := hverts.comp hp1
    have htest : ComputableInPolyTime
        (fun q : (γ × List α) × α =>
          q.1.2.contains q.2 || q.1.2.any fun w => hasEdge q.1.1 w q.2)
        (encPair (encPair encIn (encList encA)) encA) encBool := by
      have hq1 := ComputableInPolyTime.fst (encPair encIn (encList encA)) encA
      have hq2 := ComputableInPolyTime.snd (encPair encIn (encList encA)) encA
      have hs := hq1.snd'
      have hcont := ComputableInPolyTime.contains hs hq2
      have hany : ComputableInPolyTime
          (fun q : (γ × List α) × α => q.1.2.any fun w => hasEdge q.1.1 w q.2)
          (encPair (encPair encIn (encList encA)) encA) encBool := by
        refine ComputableInPolyTime.anyWithInput hs ?_
        have hr1 := ComputableInPolyTime.fst (encPair (encPair encIn (encList encA)) encA) encA
        have hr2 := ComputableInPolyTime.snd (encPair (encPair encIn (encList encA)) encA) encA
        exact hedge.comp (((hr1.fst'.fst').prod hr2).prod hr1.snd')
      exact ComputableInPolyTime.bool_or.comp (hcont.prod hany)
    exact ComputableInPolyTime.filterWithInput hverts' htest
  have hinit : ComputableInPolyTime (fun x => (verts x).filter (hasEdge x (u x)))
      encIn (encList encA) := by
    refine ComputableInPolyTime.filterWithInput hverts ?_
    have h1 := ComputableInPolyTime.fst encIn encA
    have h2 := ComputableInPolyTime.snd encIn encA
    exact hedge.comp ((h1.prod (hu.comp h1)).prod h2)
  have hcount : ComputableInPolyTime (fun x => (verts x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encA).comp hverts
  exact ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount hinit hstep
    hverts.polyBounded_length fun x i _ =>
      length_encList_sublist encA
        (iter_stepReachList_sublist (verts x) (hasEdge x) _ List.filter_sublist i)

end GraphReachPolyTime

end Papers.arxiv_2211_08787
