module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Naderian, "Non-Transferability in
   Communication Channels and Tarski`s Truth Theorem", arXiv:2210.08405,
   https://arxiv.org/abs/2210.08405. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Definability

/-!
# Core Definitions for Communication Channels and Arithmetical Truth

This module formalizes the communication-channel framework of Farhad Naderian,
*"Non-Transferability in Communication Channels and Tarski`s Truth Theorem"* (`arXiv:2210.08405`,
Section 1, Definitions 1–3, and the first-order arithmetic definitions underlying Section 3).

## Main definitions

- `UnaryProposition`: atomic 1-ary propositions `P_n(m)` and their negations `¬ P_n(m)`, with
  object code `0` denoting universal quantification over all objects `m ≥ 1` (Section 1, Eq. 1.1
  and Definition 1).
- `DataFrame`: triple `[Polarity, Code(P_n), Code(m)]` together with an unambiguous self-delimiting
  binary encoding `DataFrame.toBitString` / `DataFrame.ofBitString` and the paper's `ON(112)`
  frame example (Definition 1, `paper.md:66–100`).
- `ActiveChannel`: active communication channel `(Encode, TS, Decode)` with injective transmission
  system `TS`, plus `SyntacticActiveChannel` when `Decode` returns a proposition (Definition 2,
  `paper.md:102–108`).
- `ActiveChannel.Transferable`, `ActiveChannel.NonTransferable`, `ActiveChannel.AllTransferable`,
  `ActiveChannel.HasNonTransferable`: transferability of propositions over a channel (Definition 3,
  Eq. 2.1, `paper.md:110–115`).
- `ArithFunc`, `arithLanguage`, `numeral`: canonical first-order language of arithmetic
  `{0, 1, +, ·}` on `ℕ` built on `FirstOrder.Language`.
- `TruthDefinable`, `TarskiUndefinability`, `DefinableActiveChannel`,
  `ChannelNonTransferableForTS`, `DefinableChannelNonTransferable`: first-order definability
  notions for Tarski's undefinability theorem and arithmetically definable active communication
  channels (Section 3, `paper.md:216–296`).
-/

public section

namespace Papers.arxiv_2210_08405

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Section 1: Unary Predicates and Binary Data Frames (Definition 1) -/

/-- A 1-ary proposition `P_n(m)` (`polarity = true`) or `¬ P_n(m)` (`polarity = false`) from the
proposition universe `M` (Section 1, Eq. 1.1 and Definition 1, `paper.md:54–75`). Following
Definition 1 rules 5–6, `objCode = 0` refers universally to all objects `m ≥ 1`. -/
@[ext]
public structure UnaryProposition where
  /-- Polarity bit: `true` for the positive assertion `P_n(m)`, `false` for `¬ P_n(m)`. -/
  polarity : Bool
  /-- Numeric predicate code `n` (or ASCII code of the predicate name `P_n`). -/
  predCode : ℕ
  /-- Object identifier `m`, with `0` standing for universal quantification over all objects. -/
  objCode : ℕ
  deriving DecidableEq, Repr

/-- Semantic truth value of a `UnaryProposition` under an interpretation `I : ℕ → ℕ → Prop` of
the 1-ary predicates `P_n` on objects `m ≥ 1` (Definition 1 rules 4–6, `paper.md:71–73`). -/
@[expose] public def UnaryProposition.holds (I : ℕ → ℕ → Prop) (p : UnaryProposition) : Prop :=
  let atom : Prop :=
    if p.objCode = 0 then ∀ m : ℕ, 0 < m → I p.predCode m else I p.predCode p.objCode
  if p.polarity then atom else ¬ atom

/-- A positive proposition `P_n(m)` for an object `m ≠ 0` holds iff `I n m`. -/
@[simp]
public theorem UnaryProposition.holds_pos_of_ne_zero (I : ℕ → ℕ → Prop) (n : ℕ) {m : ℕ}
    (hm : m ≠ 0) :
    UnaryProposition.holds I ⟨true, n, m⟩ ↔ I n m := by
  simp [UnaryProposition.holds, hm]

/-- A negative proposition `¬ P_n(m)` for an object `m ≠ 0` holds iff `¬ I n m`. -/
@[simp]
public theorem UnaryProposition.holds_neg_of_ne_zero (I : ℕ → ℕ → Prop) (n : ℕ) {m : ℕ}
    (hm : m ≠ 0) :
    UnaryProposition.holds I ⟨false, n, m⟩ ↔ ¬ I n m := by
  simp [UnaryProposition.holds, hm]

/-- A universal positive proposition `P_n(0)` holds iff every object `m ≥ 1` has property `P_n`. -/
public theorem UnaryProposition.holds_pos_zero (I : ℕ → ℕ → Prop) (n : ℕ) :
    UnaryProposition.holds I ⟨true, n, 0⟩ ↔ ∀ m : ℕ, 0 < m → I n m := by
  simp [UnaryProposition.holds]

/-- A universal negative proposition `¬ P_n(0)` holds iff not every object `m ≥ 1` has `P_n`. -/
public theorem UnaryProposition.holds_neg_zero (I : ℕ → ℕ → Prop) (n : ℕ) :
    UnaryProposition.holds I ⟨false, n, 0⟩ ↔ ¬ ∀ m : ℕ, 0 < m → I n m := by
  simp [UnaryProposition.holds]

/-- A data frame `D = [Polarity, Code(P_n), Code(m)]` encoding a proposition (Definition 1,
`paper.md:66–75`). -/
@[ext]
public structure DataFrame where
  /-- Polarity bit (`true` for `1`, `false` for `0`). -/
  polarity : Bool
  /-- Binary/ASCII code of the predicate symbol `P_n`. -/
  predCode : ℕ
  /-- Binary code of the object `m` (`0` denoting universal quantification). -/
  objCode : ℕ
  deriving DecidableEq, Repr

/-- Encodes a `UnaryProposition` into its `DataFrame` (Definition 1, `paper.md:66–75`). -/
@[expose] public def UnaryProposition.toFrame (p : UnaryProposition) : DataFrame :=
  ⟨p.polarity, p.predCode, p.objCode⟩

/-- Decodes a `DataFrame` back into the corresponding `UnaryProposition` (Definition 1–2,
`paper.md:66–106`). -/
@[expose] public def DataFrame.toProposition (f : DataFrame) : UnaryProposition :=
  ⟨f.polarity, f.predCode, f.objCode⟩

/-- Frame encoding followed by syntactic decoding recovers the original `UnaryProposition`. -/
@[simp]
public theorem DataFrame.toProposition_toFrame (p : UnaryProposition) :
    p.toFrame.toProposition = p :=
  rfl

/-- Syntactic decoding followed by frame encoding recovers the original `DataFrame`. -/
@[simp]
public theorem UnaryProposition.toFrame_toProposition (f : DataFrame) :
    f.toProposition.toFrame = f :=
  rfl

/-- Natural-number binary representation as a list of bits (least-significant bit first, with `0`
represented as `[]`). -/
@[expose] public def natToBitsLSB : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBitsLSB ((n + 1) / 2)

/-- Decodes a least-significant-bit-first bit list back to a natural number. -/
@[expose] public def bitsLSBToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLSBToNat bs

/-- Binary encoding of natural numbers round-trips cleanly. -/
@[simp]
public theorem bitsLSBToNat_natToBitsLSB (n : ℕ) : bitsLSBToNat (natToBitsLSB n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [natToBitsLSB, bitsLSBToNat]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      simp only [natToBitsLSB, bitsLSBToNat, ih _ hlt]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
      · simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, zero_add]
        omega
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        omega

/-- Prefix-free self-delimiting binary encoding of a natural number: unary length prefix
`1^k 0` followed by the `k` bits of `natToBitsLSB n`, ensuring unambiguous frame field
separation (`paper.md:82, 100`). -/
@[expose] public def encodeNatPrefixFree (n : ℕ) : List Bool :=
  let bits := natToBitsLSB n
  List.replicate bits.length true ++ false :: bits

/-- Decodes one prefix-free natural number from the head of a bit stream, returning the decoded
number and remaining suffix. -/
@[expose] public def decodeNatPrefixFree : List Bool → Option (ℕ × List Bool) :=
  go 0
where
  /-- Counts leading `true` bits before the `false` delimiter, then reads that many payload bits. -/
  go : ℕ → List Bool → Option (ℕ × List Bool)
    | _, [] => none
    | len, true :: rest => go (len + 1) rest
    | len, false :: rest =>
      if len ≤ rest.length then
        some (bitsLSBToNat (rest.take len), rest.drop len)
      else
        none

private theorem decodeNatPrefixFree_go_replicate (k len : ℕ) (bits rest : List Bool)
    (hlen : bits.length = len + k) :
    decodeNatPrefixFree.go len (List.replicate k true ++ false :: bits ++ rest) =
      some (bitsLSBToNat bits, rest) := by
  induction k generalizing len with
  | zero =>
    have hbl : bits.length = len := by simpa using hlen
    simp only [List.replicate_zero, List.nil_append, List.cons_append, decodeNatPrefixFree.go,
      List.length_append, hbl, Nat.le_add_right, ↓reduceIte]
    rw [List.take_left' hbl, List.drop_left' hbl]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decodeNatPrefixFree.go]
    exact ih (len + 1) (by omega)

/-- Prefix-free decoding is a left inverse to `encodeNatPrefixFree` for any trailing suffix. -/
public theorem decodeNatPrefixFree_append (n : ℕ) (rest : List Bool) :
    decodeNatPrefixFree (encodeNatPrefixFree n ++ rest) = some (n, rest) := by
  unfold decodeNatPrefixFree encodeNatPrefixFree
  rw [List.append_assoc]
  simpa [bitsLSBToNat_natToBitsLSB] using
    decodeNatPrefixFree_go_replicate (natToBitsLSB n).length 0 (natToBitsLSB n) rest (by omega)

/-- Unambiguous binary bitstring encoding of a `DataFrame` (Definition 1 and `paper.md:100`):
polarity bit followed by self-delimiting binary codes of `predCode` and `objCode`. -/
@[expose] public def DataFrame.toBitString (f : DataFrame) : List Bool :=
  f.polarity :: (encodeNatPrefixFree f.predCode ++ encodeNatPrefixFree f.objCode)

/-- Unambiguous binary decoder for `DataFrame.toBitString` (`paper.md:100`). -/
@[expose] public def DataFrame.ofBitString : List Bool → Option DataFrame
  | [] => none
  | pol :: rest =>
    match decodeNatPrefixFree rest with
    | none => none
    | some (pCode, rest') =>
      match decodeNatPrefixFree rest' with
      | none => none
      | some (oCode, []) => some ⟨pol, pCode, oCode⟩
      | some (_, _ :: _) => none

/-- The frame bitstring decoder is an exact left inverse of `DataFrame.toBitString`. -/
@[simp]
public theorem DataFrame.ofBitString_toBitString (f : DataFrame) :
    DataFrame.ofBitString f.toBitString = some f := by
  have h2 : decodeNatPrefixFree (encodeNatPrefixFree f.objCode) = some (f.objCode, []) := by
    simpa using decodeNatPrefixFree_append f.objCode []
  simp [DataFrame.toBitString, DataFrame.ofBitString, decodeNatPrefixFree_append, h2]

/-- `DataFrame.toBitString` is injective (unambiguous binary framing, `paper.md:82, 100`). -/
public theorem DataFrame.toBitString_injective : Function.Injective DataFrame.toBitString := by
  intro f₁ f₂ h
  have h' := congrArg DataFrame.ofBitString h
  simpa using h'

/-- Concrete data frame example `F_{ON(112)} = (1, 0x4F4E, 112)` from Section 1 (`paper.md:84–90`),
where ASCII `"ON"` is `0x4F4E = 20302` (`0100111101001110₂`) and object `#112` is `1110000₂`. -/
@[expose] public def exampleON112 : DataFrame :=
  ⟨true, 0x4F4E, 112⟩

/-- Verification of the numerical ASCII and binary fields of the `ON(112)` example
(`paper.md:84–90`): `'O' = 0x4F`, `'N' = 0x4E`, and `112 = 64 + 32 + 16`. -/
public theorem exampleON112_spec :
    exampleON112.polarity = true ∧
      exampleON112.predCode = 0x4F * 256 + 0x4E ∧
      exampleON112.objCode = 112 ∧
      DataFrame.ofBitString exampleON112.toBitString = some exampleON112 := by
  refine ⟨rfl, ?_, rfl, DataFrame.ofBitString_toBitString exampleON112⟩
  decide

/-! ### Section 1: Active Communication Channels and Transferability (Definitions 2–3) -/

/-- An active communication channel `C = (Encode, TS, Decode)` transmitting propositions from `α`
over data frames `δ`, with an injective (one-to-one) transmission system `TS` (Definition 2,
`paper.md:102–108, 236`). The decoder returns the decoded proposition's semantic truth value
in `Prop`, accommodating both syntactic decoders composed with truth evaluation (Definition 2)
and unary truth-predicate decoders (Section 3, Eqs. 3.3 and 3.7). -/
@[ext]
public structure ActiveChannel (α : Type*) (δ : Type*) where
  /-- Encoder mapping propositions into data frames / codes. -/
  encode : α → δ
  /-- Transmission system mapping transmitted frames to received frames. -/
  ts : δ → δ
  /-- Decoder evaluating the truth value of the received frame. -/
  decode : δ → Prop
  /-- Activeness condition: `TS` is a one-to-one (injective) function (`paper.md:107, 236`). -/
  ts_injective : Function.Injective ts

/-- A syntactic active communication channel whose decoder reconstructs a proposition in `α`
from the received frame (Definition 2 bullet 3, `paper.md:106`). -/
@[ext]
public structure SyntacticActiveChannel (α : Type*) (δ : Type*) where
  /-- Encoder mapping propositions into data frames. -/
  encode : α → δ
  /-- Transmission system mapping transmitted frames to received frames. -/
  ts : δ → δ
  /-- Syntactic decoder reconstructing a proposition from the received frame. -/
  decodeProp : δ → α
  /-- Activeness condition: `TS` is injective (`paper.md:107, 236`). -/
  ts_injective : Function.Injective ts

/-- Every syntactic active channel induces an `ActiveChannel` under a truth semantics
`truth : α → Prop`. -/
@[expose] public def SyntacticActiveChannel.toActiveChannel {α δ : Type*}
    (C : SyntacticActiveChannel α δ) (truth : α → Prop) : ActiveChannel α δ where
  encode := C.encode
  ts := C.ts
  decode d := truth (C.decodeProp d)
  ts_injective := C.ts_injective

/-- A proposition `p : α` is *transferable* over an active channel `C` (with truth valuation
`truth : α → Prop`) iff the decoded received proposition is logically equivalent to `p`
(Definition 3, Eq. 2.1, `paper.md:110–115`):
`Decode(TS(Encode(p))) ↔ truth p`. -/
@[expose] public def ActiveChannel.Transferable {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) (p : α) : Prop :=
  C.decode (C.ts (C.encode p)) ↔ truth p

/-- A proposition `p : α` is *non-transferable* over `C` iff it is not transferable
(Definition 3 and Eq. 2.2, `paper.md:110–134`). -/
@[expose] public def ActiveChannel.NonTransferable {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) (p : α) : Prop :=
  ¬ C.Transferable truth p

/-- Every proposition in `α` is transferable over `C`. -/
@[expose] public def ActiveChannel.AllTransferable {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) : Prop :=
  ∀ p : α, C.Transferable truth p

/-- There exists at least one proposition in `α` that is non-transferable over `C`. -/
@[expose] public def ActiveChannel.HasNonTransferable {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) : Prop :=
  ∃ p : α, C.NonTransferable truth p

/-- Semantic characterization of transferability (Definition 3, Eq. 2.1). -/
public theorem ActiveChannel.transferable_iff {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) (p : α) :
    C.Transferable truth p ↔ (C.decode (C.ts (C.encode p)) ↔ truth p) :=
  Iff.rfl

/-- Semantic characterization of non-transferability (Definition 3, Eq. 2.2). -/
public theorem ActiveChannel.nonTransferable_iff {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) (p : α) :
    C.NonTransferable truth p ↔ ¬ C.Transferable truth p :=
  Iff.rfl

/-- Having a non-transferable proposition is equivalent to not transferring every proposition. -/
public theorem ActiveChannel.hasNonTransferable_iff_not_allTransferable {α δ : Type*}
    (C : ActiveChannel α δ) (truth : α → Prop) :
    C.HasNonTransferable truth ↔ ¬ C.AllTransferable truth := by
  simp [ActiveChannel.HasNonTransferable, ActiveChannel.NonTransferable,
    ActiveChannel.AllTransferable]

/-- If a syntactic channel satisfies `decodeProp (ts (encode p)) = p`, then `p` is transferable. -/
public theorem SyntacticActiveChannel.transferable_of_roundtrip {α δ : Type*}
    (C : SyntacticActiveChannel α δ) (truth : α → Prop) {p : α}
    (h : C.decodeProp (C.ts (C.encode p)) = p) :
    (C.toActiveChannel truth).Transferable truth p := by
  simp [ActiveChannel.Transferable, SyntacticActiveChannel.toActiveChannel, h]

/-! ### Section 3: First-Order Arithmetic Language and Definable Channels -/

/-- Function symbols of the first-order language of arithmetic `{0, 1, +, ·}` on `ℕ`. -/
public inductive ArithFunc : ℕ → Type
  /-- Constant symbol `0`. -/
  | zero : ArithFunc 0
  /-- Constant symbol `1`. -/
  | one : ArithFunc 0
  /-- Binary addition symbol `+`. -/
  | add : ArithFunc 2
  /-- Binary multiplication symbol `·`. -/
  | mul : ArithFunc 2
  deriving DecidableEq

/-- The canonical first-order language of arithmetic `{0, 1, +, ·}` (with equality built into
`FirstOrder.Language`). -/
@[expose] public def arithLanguage : FirstOrder.Language.{0, 0} where
  Functions := ArithFunc
  Relations _ := Empty

/-- Standard structure on `ℕ` for `arithLanguage` interpreting `0`, `1`, `+`, `·` as usual. -/
public instance instArithStructureNat : arithLanguage.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap r _ := Empty.elim r

/-- Term representing the constant `0` in `arithLanguage`. -/
@[expose] public def arithZero {α : Type*} : arithLanguage.Term α :=
  Term.func ArithFunc.zero default

/-- Term representing the constant `1` in `arithLanguage`. -/
@[expose] public def arithOne {α : Type*} : arithLanguage.Term α :=
  Term.func ArithFunc.one default

/-- Term representing the sum `t₁ + t₂` in `arithLanguage`. -/
@[expose] public def arithAdd {α : Type*} (t₁ t₂ : arithLanguage.Term α) :
    arithLanguage.Term α :=
  Term.func ArithFunc.add ![t₁, t₂]

/-- Term representing the product `t₁ · t₂` in `arithLanguage`. -/
@[expose] public def arithMul {α : Type*} (t₁ t₂ : arithLanguage.Term α) :
    arithLanguage.Term α :=
  Term.func ArithFunc.mul ![t₁, t₂]

/-- Canonical numeral term `n̄` representing `n : ℕ` in `arithLanguage`. -/
@[expose] public def numeral {α : Type*} : ℕ → arithLanguage.Term α
  | 0 => arithZero
  | n + 1 => arithAdd (numeral n) arithOne

/-- Realization of `arithZero` in `ℕ` is `0`. -/
@[simp]
public theorem realize_arithZero {α : Type*} (v : α → ℕ) :
    (arithZero : arithLanguage.Term α).realize v = 0 :=
  rfl

/-- Realization of `arithOne` in `ℕ` is `1`. -/
@[simp]
public theorem realize_arithOne {α : Type*} (v : α → ℕ) :
    (arithOne : arithLanguage.Term α).realize v = 1 :=
  rfl

/-- Realization of `arithAdd` in `ℕ` is natural-number addition. -/
@[simp]
public theorem realize_arithAdd {α : Type*} (v : α → ℕ)
    (t₁ t₂ : arithLanguage.Term α) :
    (arithAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v :=
  rfl

/-- Realization of `arithMul` in `ℕ` is natural-number multiplication. -/
@[simp]
public theorem realize_arithMul {α : Type*} (v : α → ℕ)
    (t₁ t₂ : arithLanguage.Term α) :
    (arithMul t₁ t₂).realize v = t₁.realize v * t₂.realize v :=
  rfl

/-- Realization of the numeral term `numeral n` in `ℕ` is `n`. -/
@[simp]
public theorem realize_numeral {α : Type*} (v : α → ℕ) (n : ℕ) :
    (numeral n : arithLanguage.Term α).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, ih]

/-- Relabeling preserves `arithZero`. -/
@[simp]
public theorem relabel_arithZero {α β : Type*} (g : α → β) :
    (arithZero : arithLanguage.Term α).relabel g = arithZero := by
  simp only [arithZero, Term.relabel]
  congr 1
  exact Subsingleton.elim _ _

/-- Relabeling preserves `arithOne`. -/
@[simp]
public theorem relabel_arithOne {α β : Type*} (g : α → β) :
    (arithOne : arithLanguage.Term α).relabel g = arithOne := by
  simp only [arithOne, Term.relabel]
  congr 1
  exact Subsingleton.elim _ _

/-- Relabeling distributes over `arithAdd`. -/
@[simp]
public theorem relabel_arithAdd {α β : Type*} (g : α → β) (t₁ t₂ : arithLanguage.Term α) :
    (arithAdd t₁ t₂).relabel g = arithAdd (t₁.relabel g) (t₂.relabel g) := by
  simp only [arithAdd, Term.relabel]
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Relabeling commutes with `numeral`. -/
@[simp]
public theorem relabel_numeral {α β : Type*} (g : α → β) (n : ℕ) :
    (numeral n : arithLanguage.Term α).relabel g = numeral n := by
  induction n with
  | zero => exact relabel_arithZero g
  | succ n ih => simp [numeral, ih]

/-! ### First-Order Truth Definability and Definable Active Channels (Section 3) -/

/-- Existence of a `∅`-definable truth predicate `T` for a first-order structure `(L, M)` under
a sentence encoding `encode : L.Sentence → M` (Section 3, Eq. 3.1, `paper.md:226–231`):
there exists a 1-ary `L`-definable predicate `T` on `M` satisfying `T (encode φ) ↔ M ⊨ φ` for
every sentence `φ`. -/
@[expose] public def TruthDefinable (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    (encode : L.Sentence → M) : Prop :=
  ∃ T : M → Prop, (∅ : Set M).Definable₁ L {n | T n} ∧ ∀ φ : L.Sentence, T (encode φ) ↔ M ⊨ φ

/-- Tarski's truth undefinability property for `(L, M, encode)`: no `∅`-definable unary predicate
on `M` satisfies the T-schema `T (encode φ) ↔ M ⊨ φ` for all `L`-sentences `φ`. -/
@[expose] public def TarskiUndefinability (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    (encode : L.Sentence → M) : Prop :=
  ¬ TruthDefinable L M encode

/-- An active communication channel over a first-order structure `(L, M)` with fixed sentence
encoder `encode : L.Sentence → M`, whose transmission system `ts : M → M` is an `∅`-definable
injection and whose decoder `decode : M → Prop` is an `∅`-definable unary predicate (matching the
arithmetical channel assumptions used in Section 3, `paper.md:216, 222–295`). -/
@[ext]
public structure DefinableActiveChannel (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    (encode : L.Sentence → M) where
  /-- Transmission system mapping encoded sentences to received codes. -/
  ts : M → M
  /-- Activeness condition: `ts` is injective (`paper.md:107, 236`). -/
  ts_injective : Function.Injective ts
  /-- The graph `{(x, y) | ts x = y}` is `∅`-definable in `(L, M)`. -/
  ts_definable : (∅ : Set M).Definable₂ L ts.graph
  /-- Decoder predicate assigning a truth value to each received code. -/
  decode : M → Prop
  /-- The decoder predicate is `∅`-definable in `(L, M)`. -/
  decode_definable : (∅ : Set M).Definable₁ L {n | decode n}

/-- Underlying `ActiveChannel` of a `DefinableActiveChannel`. -/
@[expose] public def DefinableActiveChannel.toActiveChannel {L : FirstOrder.Language} {M : Type*}
    [L.Structure M] {encode : L.Sentence → M}
    (C : DefinableActiveChannel L M encode) : ActiveChannel L.Sentence M where
  encode := encode
  ts := C.ts
  decode := C.decode
  ts_injective := C.ts_injective

/-- Channel non-transferability for a fixed transmission system `ts : M → M`: no `∅`-definable
decoder predicate can transfer every sentence of `L` across `(encode, ts)`. -/
@[expose] public def ChannelNonTransferableForTS (L : FirstOrder.Language) (M : Type*)
    [L.Structure M] (encode : L.Sentence → M) (ts : M → M) : Prop :=
  ∀ (decode : M → Prop), (∅ : Set M).Definable₁ L {n | decode n} →
    ∃ φ : L.Sentence, ¬ (decode (ts (encode φ)) ↔ M ⊨ φ)

/-- Non-transferability over all definable active communication channels on `(L, M, encode)`:
every `DefinableActiveChannel L M encode` has at least one non-transferable sentence. -/
@[expose] public def DefinableChannelNonTransferable (L : FirstOrder.Language) (M : Type*)
    [L.Structure M] (encode : L.Sentence → M) : Prop :=
  ∀ C : DefinableActiveChannel L M encode, C.toActiveChannel.HasNonTransferable (fun φ => M ⊨ φ)

/-- Minimal single-constant language used to demonstrate that `TruthDefinable` can genuinely hold
on a non-trivial finite structure. -/
public inductive BoolConstFunc : ℕ → Type
  /-- Constant symbol designating `false`. -/
  | ff : BoolConstFunc 0
  deriving DecidableEq

/-- First-order language with a single constant symbol `ff`. -/
@[expose] public def boolConstLanguage : FirstOrder.Language.{0, 0} where
  Functions := BoolConstFunc
  Relations _ := Empty

/-- Standard structure on `Bool` interpreting `ff` as `false`. -/
public instance instBoolConstStructure : boolConstLanguage.Structure Bool where
  funMap
    | .ff, _ => false
  RelMap r _ := Empty.elim r

end Papers.arxiv_2210_08405

end
