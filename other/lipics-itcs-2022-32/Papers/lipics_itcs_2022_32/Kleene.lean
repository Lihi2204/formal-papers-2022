module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bund, Christoph Lenzen, and Moti
   Medina, "Small Hazard-Free Transducers", lipics-itcs-2022-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Logics.Kleene.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Cslib.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.MapOp
import Mathlib.Tactic.FinCases

/-!
# Kleene Logic, Superposition, Resolution, and Hazard-Free Circuits

This module formalizes Section 1.1 of Bund, Lenzen, and Medina ("Small Hazard-Free Transducers",
LIPIcs ITCS 2022, DOI: 10.4230/LIPIcs.ITCS.2022.32):

- Kleene's strong three-valued logic `KleeneVal` (`Cslib.Logic.Kleene.Value`) and the Kleene
  interpretation `kleeneInterpretation` of the De Morgan circuit basis
  `Cslib.Circuits.Boolean.signature` (Table 1).
- Definition 1 (`superpose`, `superposeFamily`, `superposeVec`): binary and nonempty-set
  superposition `*`.
- Definition 2 (`resVal`, `res`, `resSet`): resolution of ternary values, strings, and sets.
- Observation 3 (`observation_3`, `observation_3_strict`): `X ⊆ res (* X)` with strict inclusion
  witness `{101, 110}`.
- Definition 4 (`hazardFreeExt`): the hazard-free extension `f_u : T^n → T^m`.
- Definition 5 (`Implements`, `HasHazard`, `IsKBitHazardFree`, `IsHazardFree`): `k`-bit hazards
  and `k`-bit hazard-free circuits.
- Monotone circuits are hazard-free (`monotone_circuit_isHazardFree`), and concrete toy examples
  from Section 1.1 (no excluded middle and naive multiplexer hazard).
-/

public section

namespace Papers.lipics_itcs_2022_32

open Cslib.Logic.Kleene
open Cslib.Circuits

/-- Kleene's three-valued truth type `{0, 1, u}` (`Cslib.Logic.Kleene.Value`). -/
abbrev KleeneVal : Type := Cslib.Logic.Kleene.Value

/-- A ternary string of length `n` over `{0, 1, u}`. -/
abbrev TernaryString (n : ℕ) : Type := Fin n → KleeneVal

/-- Embed a Boolean string into a ternary string coordinatewise. -/
def ofBoolVec {n : ℕ} (x : Cslib.BitString n) : TernaryString n :=
  fun i ↦ Value.ofBool (x i)

/-- Coordinate evaluation of `ofBoolVec`. -/
@[simp]
theorem ofBoolVec_apply {n : ℕ} (x : Cslib.BitString n) (i : Fin n) :
    ofBoolVec x i = Value.ofBool (x i) := by rfl

/-- `ofBoolVec` is injective. -/
theorem ofBoolVec_injective {n : ℕ} : Function.Injective (ofBoolVec (n := n)) := by
  intro x y h
  funext i
  exact Value.ofBool_injective (congrFun h i)

/-! ### Kleene Interpretation of De Morgan Circuits (Table 1) -/

/-- Kleene's strong three-valued interpretation of the De Morgan basis
`Cslib.Circuits.Boolean.signature` (Table 1 of the paper). -/
def kleeneInterpretation : Interpretation Boolean.signature KleeneVal
  | .const b, _ => Value.ofBool b
  | .not, x => (x 0)ᶜ
  | .and, x => x 0 ⊓ x 1
  | .or, x => x 0 ⊔ x 1

/-- Kleene evaluation of a constant gate. -/
@[simp]
theorem kleeneInterpretation_const (b : Bool) (x : Fin 0 → KleeneVal) :
    kleeneInterpretation (.const b) x = Value.ofBool b := by rfl

/-- Kleene evaluation of a negation gate. -/
@[simp]
theorem kleeneInterpretation_not (x : Fin 1 → KleeneVal) :
    kleeneInterpretation .not x = (x 0)ᶜ := by rfl

/-- Kleene evaluation of an AND gate. -/
@[simp]
theorem kleeneInterpretation_and (x : Fin 2 → KleeneVal) :
    kleeneInterpretation .and x = x 0 ⊓ x 1 := by rfl

/-- Kleene evaluation of an OR gate. -/
@[simp]
theorem kleeneInterpretation_or (x : Fin 2 → KleeneVal) :
    kleeneInterpretation .or x = x 0 ⊔ x 1 := by rfl

/-- `Value.ofBool` is a homomorphism from the Boolean interpretation to the Kleene
interpretation. -/
def ofBoolHom : Homomorphism Boolean.interpretation kleeneInterpretation where
  map := Value.ofBool
  homomorphic op args := by
    cases op with
    | const b => rfl
    | not => exact Value.ofBool_not (args 0)
    | and => exact Value.ofBool_and (args 0) (args 1)
    | or => exact Value.ofBool_or (args 0) (args 1)

/-- Evaluating a De Morgan circuit on Boolean inputs in Kleene logic agrees with Boolean
evaluation. -/
theorem eval_kleene_ofBoolVec {n m : ℕ} (c : Circuit Boolean.signature n m)
    (x : Cslib.BitString n) :
    c.eval kleeneInterpretation (ofBoolVec x) = ofBoolVec (c.eval Boolean.interpretation x) :=
  (c.map_eval ofBoolHom x).symm

/-- Every Kleene gate is monotone in the information order `InfoLE` (`u ⊑ 0`, `u ⊑ 1`). -/
theorem kleeneInterpretation_infoLE (op : Boolean.Op)
    {a b : Fin (Boolean.signature.Arity op) → KleeneVal}
    (h : ∀ i, Value.InfoLE (a i) (b i)) :
    Value.InfoLE (kleeneInterpretation op a) (kleeneInterpretation op b) := by
  cases op with
  | const v => exact Value.InfoLE.refl (Value.ofBool v)
  | not => exact Value.InfoLE.compl (h 0)
  | and => exact Value.InfoLE.inf (h 0) (h 1)
  | or => exact Value.InfoLE.sup (h 0) (h 1)

private theorem trace_kleene_infoLE {n g : ℕ} (p : Program Boolean.signature n g)
    {x y : TernaryString n} (h : ∀ i, Value.InfoLE (x i) (y i)) (w : Wire n g) :
    Value.InfoLE (p.trace kleeneInterpretation x w) (p.trace kleeneInterpretation y w) := by
  induction p with
  | empty =>
    cases w with
    | input i => exact h i
    | gate k => exact k.elim0
  | gate p line ih =>
    refine Wire.lastCases ?_ (fun w' ↦ ?_) w
    · change Value.InfoLE ((p.gate line).eval kleeneInterpretation x (Fin.last _))
        ((p.gate line).eval kleeneInterpretation y (Fin.last _))
      rw [Program.eval_gate_last, Program.eval_gate_last]
      exact kleeneInterpretation_infoLE line.op fun i ↦ ih (line.wires i)
    · rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w'

/-- Evaluating a De Morgan circuit in Kleene logic is monotone in the information order. -/
theorem eval_kleene_infoLE {n m : ℕ} (c : Circuit Boolean.signature n m)
    {x y : TernaryString n} (h : ∀ i, Value.InfoLE (x i) (y i)) (j : Fin m) :
    Value.InfoLE (c.eval kleeneInterpretation x j) (c.eval kleeneInterpretation y j) :=
  trace_kleene_infoLE c.program h (c.outputs j)

/-! ### Definition 1: Superposition -/

/-- Binary superposition `*` on `KleeneVal` (Definition 1): `x * y = x` if `x = y`, else `u`. -/
def superpose (x y : KleeneVal) : KleeneVal :=
  if x = y then x else .unknown

/-- Superposition is idempotent. -/
@[simp]
theorem superpose_self (x : KleeneVal) : superpose x x = x := by
  simp [superpose]

/-- Superposition with `.unknown` on the left yields `.unknown`. -/
@[simp]
theorem superpose_unknown_left (x : KleeneVal) : superpose .unknown x = .unknown := by
  cases x <;> rfl

/-- Superposition with `.unknown` on the right yields `.unknown`. -/
@[simp]
theorem superpose_unknown_right (x : KleeneVal) : superpose x .unknown = .unknown := by
  cases x <;> rfl

/-- Superposition of `.true` and `.false` yields `.unknown`. -/
@[simp]
theorem superpose_true_false : superpose .true .false = .unknown := by rfl

/-- Superposition of `.false` and `.true` yields `.unknown`. -/
@[simp]
theorem superpose_false_true : superpose .false .true = .unknown := by rfl

/-- Superposition is commutative. -/
theorem superpose_comm (x y : KleeneVal) : superpose x y = superpose y x := by
  cases x <;> cases y <;> rfl

/-- Superposition is associative. -/
theorem superpose_assoc (x y z : KleeneVal) :
    superpose (superpose x y) z = superpose x (superpose y z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Binary superposition equals a stable value iff both arguments equal that value. -/
theorem superpose_eq_ofBool_iff {x y : KleeneVal} {b : Bool} :
    superpose x y = Value.ofBool b ↔ x = Value.ofBool b ∧ y = Value.ofBool b := by
  cases x <;> cases y <;> cases b <;> decide

/-- Binary superposition lies below its left argument in the information order. -/
theorem superpose_infoLE_left (x y : KleeneVal) : Value.InfoLE (superpose x y) x := by
  cases x <;> cases y <;> decide

/-- Binary superposition lies below its right argument in the information order. -/
theorem superpose_infoLE_right (x y : KleeneVal) : Value.InfoLE (superpose x y) y := by
  cases x <;> cases y <;> decide

/-- Binary superposition is the meet in the information order `InfoLE`. -/
theorem infoLE_superpose_iff {z x y : KleeneVal} :
    Value.InfoLE z (superpose x y) ↔ Value.InfoLE z x ∧ Value.InfoLE z y := by
  cases z <;> cases x <;> cases y <;> decide

/-- Coordinatewise binary superposition on `ι → KleeneVal`. -/
def superposeFun {ι : Type*} (x y : ι → KleeneVal) : ι → KleeneVal :=
  fun i ↦ superpose (x i) (y i)

/-- Coordinate evaluation of `superposeFun`. -/
@[simp]
theorem superposeFun_apply {ι : Type*} (x y : ι → KleeneVal) (i : ι) :
    superposeFun x y i = superpose (x i) (y i) := by rfl

/-- Superposition `*_{a ∈ s} f a` of a nonempty finite family of `KleeneVal` values
(Definition 1). On a nonempty finset `s`, it equals `Value.ofBool b` iff every element in `s`
evaluates to `Value.ofBool b`, and `.unknown` otherwise. -/
def superposeFamily {α : Type*} (s : Finset α) (f : α → KleeneVal) : KleeneVal :=
  if ∀ a ∈ s, f a = .true then .true
  else if ∀ a ∈ s, f a = .false then .false
  else .unknown

/-- Characterization of `superposeFamily` equaling `.true` on a nonempty finset. -/
theorem superposeFamily_eq_true_iff {α : Type*} {s : Finset α} (_hs : s.Nonempty)
    {f : α → KleeneVal} :
    superposeFamily s f = .true ↔ ∀ a ∈ s, f a = .true := by
  unfold superposeFamily
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩

/-- Characterization of `superposeFamily` equaling `.false` on a nonempty finset. -/
theorem superposeFamily_eq_false_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → KleeneVal} :
    superposeFamily s f = .false ↔ ∀ a ∈ s, f a = .false := by
  unfold superposeFamily
  split_ifs with h1 h2
  · refine ⟨fun h ↦ (by cases h), fun h ↦ ?_⟩
    obtain ⟨a, ha⟩ := hs
    have ht := h1 a ha
    have hf := h a ha
    rw [ht] at hf
    cases hf
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩

/-- Characterization of `superposeFamily` equaling `Value.ofBool b` on a nonempty finset. -/
theorem superposeFamily_eq_ofBool_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → KleeneVal} {b : Bool} :
    superposeFamily s f = Value.ofBool b ↔ ∀ a ∈ s, f a = Value.ofBool b := by
  cases b
  · exact superposeFamily_eq_false_iff hs
  · exact superposeFamily_eq_true_iff hs

/-- Characterization of `superposeFamily` equaling `.unknown` on a nonempty finset. -/
theorem superposeFamily_eq_unknown_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → KleeneVal} :
    superposeFamily s f = .unknown ↔
      (∃ a ∈ s, f a ≠ .true) ∧ (∃ a ∈ s, f a ≠ .false) := by
  cases h : superposeFamily s f with
  | true =>
    have h1 := (superposeFamily_eq_true_iff hs).mp h
    simp only [reduceCtorEq, false_iff, not_and, not_exists, not_not]
    intro h'
    obtain ⟨a, ha, hne⟩ := h'
    exact absurd (h1 a ha) hne
  | false =>
    have h0 := (superposeFamily_eq_false_iff hs).mp h
    simp only [reduceCtorEq, false_iff, not_and, not_exists, not_not]
    intro _ a ha
    exact h0 a ha
  | unknown =>
    simp only [true_iff]
    constructor
    · by_contra hall
      push Not at hall
      have := (superposeFamily_eq_true_iff hs).mpr hall
      rw [this] at h
      cases h
    · by_contra hall
      push Not at hall
      have := (superposeFamily_eq_false_iff hs).mpr hall
      rw [this] at h
      cases h

/-- `superposeFamily` on a singleton `{a}` is `f a`. -/
@[simp]
theorem superposeFamily_singleton {α : Type*} (a : α) (f : α → KleeneVal) :
    superposeFamily {a} f = f a := by
  unfold superposeFamily
  cases h : f a <;> simp [h]

/-- `superposeFamily` on an insert equals binary `superpose` with the tail. -/
theorem superposeFamily_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (hs : s.Nonempty) (f : α → KleeneVal) :
    superposeFamily (insert a s) f = superpose (f a) (superposeFamily s f) := by
  have hne : (insert a s).Nonempty := Finset.insert_nonempty a s
  cases h : superpose (f a) (superposeFamily s f) with
  | true =>
    have ⟨ha, htail⟩ := (superpose_eq_ofBool_iff (b := true)).mp h
    rw [superposeFamily_eq_true_iff hne]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact (superposeFamily_eq_true_iff hs).mp htail x hx'
  | false =>
    have ⟨ha, htail⟩ := (superpose_eq_ofBool_iff (b := false)).mp h
    rw [superposeFamily_eq_false_iff hne]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact (superposeFamily_eq_false_iff hs).mp htail x hx'
  | unknown =>
    rw [superposeFamily_eq_unknown_iff hne]
    constructor
    · by_contra hall
      push Not at hall
      have ha : f a = .true := hall a (Finset.mem_insert_self a s)
      have htail : superposeFamily s f = .true :=
        (superposeFamily_eq_true_iff hs).mpr fun x hx ↦ hall x (Finset.mem_insert_of_mem hx)
      rw [ha, htail] at h
      cases h
    · by_contra hall
      push Not at hall
      have ha : f a = .false := hall a (Finset.mem_insert_self a s)
      have htail : superposeFamily s f = .false :=
        (superposeFamily_eq_false_iff hs).mpr fun x hx ↦ hall x (Finset.mem_insert_of_mem hx)
      rw [ha, htail] at h
      cases h

/-- `superposeFamily` on a union of nonempty finsets equals binary `superpose`. -/
theorem superposeFamily_union {α : Type*} [DecidableEq α] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → KleeneVal) :
    superposeFamily (s ∪ t) f = superpose (superposeFamily s f) (superposeFamily t f) := by
  have hne : (s ∪ t).Nonempty := hs.mono Finset.subset_union_left
  cases h : superpose (superposeFamily s f) (superposeFamily t f) with
  | true =>
    have ⟨h1, h2⟩ := (superpose_eq_ofBool_iff (b := true)).mp h
    rw [superposeFamily_eq_true_iff hne]
    intro x hx
    rcases Finset.mem_union.mp hx with hxs | hxt
    · exact (superposeFamily_eq_true_iff hs).mp h1 x hxs
    · exact (superposeFamily_eq_true_iff ht).mp h2 x hxt
  | false =>
    have ⟨h1, h2⟩ := (superpose_eq_ofBool_iff (b := false)).mp h
    rw [superposeFamily_eq_false_iff hne]
    intro x hx
    rcases Finset.mem_union.mp hx with hxs | hxt
    · exact (superposeFamily_eq_false_iff hs).mp h1 x hxs
    · exact (superposeFamily_eq_false_iff ht).mp h2 x hxt
  | unknown =>
    rw [superposeFamily_eq_unknown_iff hne]
    constructor
    · by_contra hall
      push Not at hall
      have h1 : superposeFamily s f = .true :=
        (superposeFamily_eq_true_iff hs).mpr fun x hx ↦ hall x (Finset.mem_union_left t hx)
      have h2 : superposeFamily t f = .true :=
        (superposeFamily_eq_true_iff ht).mpr fun x hx ↦ hall x (Finset.mem_union_right s hx)
      rw [h1, h2] at h
      cases h
    · by_contra hall
      push Not at hall
      have h1 : superposeFamily s f = .false :=
        (superposeFamily_eq_false_iff hs).mpr fun x hx ↦ hall x (Finset.mem_union_left t hx)
      have h2 : superposeFamily t f = .false :=
        (superposeFamily_eq_false_iff ht).mpr fun x hx ↦ hall x (Finset.mem_union_right s hx)
      rw [h1, h2] at h
      cases h

/-- `superposeFamily` is antitone in the subset with respect to `InfoLE` (larger set gives less
information, i.e., closer to `u`). -/
theorem superposeFamily_infoLE_of_subset {α : Type*} {s t : Finset α} (hs : s.Nonempty)
    (hst : s ⊆ t) (f : α → KleeneVal) :
    Value.InfoLE (superposeFamily t f) (superposeFamily s f) := by
  have ht : t.Nonempty := hs.mono hst
  cases h : superposeFamily t f with
  | unknown => exact Value.unknown_infoLE _
  | true =>
    have h1 := (superposeFamily_eq_true_iff ht).mp h
    have hs1 : superposeFamily s f = .true :=
      (superposeFamily_eq_true_iff hs).mpr fun a ha ↦ h1 a (hst ha)
    rw [hs1]
    exact Value.InfoLE.refl .true
  | false =>
    have h0 := (superposeFamily_eq_false_iff ht).mp h
    have hs0 : superposeFamily s f = .false :=
      (superposeFamily_eq_false_iff hs).mpr fun a ha ↦ h0 a (hst ha)
    rw [hs0]
    exact Value.InfoLE.refl .false

/-- `superposeFamily` lies below every element of the family in `InfoLE`. -/
theorem superposeFamily_infoLE_mem {α : Type*} {s : Finset α} {a : α} (ha : a ∈ s)
    (f : α → KleeneVal) :
    Value.InfoLE (superposeFamily s f) (f a) := by
  have hsub : {a} ⊆ s := Finset.singleton_subset_iff.mpr ha
  simpa only [superposeFamily_singleton] using
    superposeFamily_infoLE_of_subset (Finset.singleton_nonempty a) hsub f

/-- `superposeFamily` depends only on the image of `f` on `s`. -/
theorem superposeFamily_eq_of_image_eq {α β : Type*}
    {s : Finset α} {t : Finset β} (hs : s.Nonempty) (ht : t.Nonempty)
    {f : α → KleeneVal} {g : β → KleeneVal} (him : s.image f = t.image g) :
    superposeFamily s f = superposeFamily t g := by
  have hiff : ∀ v : KleeneVal, (∀ a ∈ s, f a = v) ↔ (∀ b ∈ t, g b = v) := by
    intro v
    constructor
    · intro h b hb
      have hmem : g b ∈ s.image f := him ▸ Finset.mem_image_of_mem g hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hmem
      exact hab ▸ h a ha
    · intro h a ha
      have hmem : f a ∈ t.image g := him.symm ▸ Finset.mem_image_of_mem f ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
      exact hba ▸ h b hb
  cases h : superposeFamily t g with
  | true =>
    exact (superposeFamily_eq_true_iff hs).mpr ((hiff .true).mpr
      ((superposeFamily_eq_true_iff ht).mp h))
  | false =>
    exact (superposeFamily_eq_false_iff hs).mpr ((hiff .false).mpr
      ((superposeFamily_eq_false_iff ht).mp h))
  | unknown =>
    rw [superposeFamily_eq_unknown_iff hs]
    have htu := (superposeFamily_eq_unknown_iff ht).mp h
    constructor
    · by_contra hall
      push Not at hall
      obtain ⟨b, hb, hne⟩ := htu.1
      exact hne ((hiff .true).mp hall b hb)
    · by_contra hall
      push Not at hall
      obtain ⟨b, hb, hne⟩ := htu.2
      exact hne ((hiff .false).mp hall b hb)

/-- Congruence of `superposeFamily` under pointwise equality on `s`. -/
theorem superposeFamily_congr {α : Type*} {s : Finset α} {f g : α → KleeneVal}
    (h : ∀ a ∈ s, f a = g a) :
    superposeFamily s f = superposeFamily s g := by
  unfold superposeFamily
  have h1 : (∀ a ∈ s, f a = .true) ↔ (∀ a ∈ s, g a = .true) :=
    forall₂_congr fun a ha ↦ by rw [h a ha]
  have h0 : (∀ a ∈ s, f a = .false) ↔ (∀ a ∈ s, g a = .false) :=
    forall₂_congr fun a ha ↦ by rw [h a ha]
  simp only [h1, h0]

/-- `superposeFamily` over an image `s.image g` equals `superposeFamily` over `s` composed with
`g`. -/
theorem superposeFamily_image {α β : Type*} [DecidableEq β] {s : Finset α} (hs : s.Nonempty)
    (g : α → β) (f : β → KleeneVal) :
    superposeFamily (s.image g) f = superposeFamily s (fun a ↦ f (g a)) := by
  apply superposeFamily_eq_of_image_eq (hs.image g) hs
  rw [Finset.image_image]
  rfl

/-- `superposeFamily` over a product `s ×ˢ t` equals iterated `superposeFamily`. -/
theorem superposeFamily_product {α β : Type*} {s : Finset α} {t : Finset β}
    (hs : s.Nonempty) (ht : t.Nonempty) (f : α → β → KleeneVal) :
    superposeFamily (s ×ˢ t) (fun p ↦ f p.1 p.2) =
      superposeFamily s (fun a ↦ superposeFamily t (fun b ↦ f a b)) := by
  have hst : (s ×ˢ t).Nonempty := hs.product ht
  cases h : superposeFamily s (fun a ↦ superposeFamily t (fun b ↦ f a b)) with
  | true =>
    have h1 := (superposeFamily_eq_true_iff hs).mp h
    rw [superposeFamily_eq_true_iff hst]
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact (superposeFamily_eq_true_iff ht).mp (h1 p.1 ha) p.2 hb
  | false =>
    have h0 := (superposeFamily_eq_false_iff hs).mp h
    rw [superposeFamily_eq_false_iff hst]
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact (superposeFamily_eq_false_iff ht).mp (h0 p.1 ha) p.2 hb
  | unknown =>
    rw [superposeFamily_eq_unknown_iff hst]
    have hu := (superposeFamily_eq_unknown_iff hs).mp h
    constructor
    · obtain ⟨a, ha, hne⟩ := hu.1
      have hnt : ¬ ∀ b ∈ t, f a b = .true := fun hall ↦
        hne ((superposeFamily_eq_true_iff ht).mpr hall)
      push Not at hnt
      obtain ⟨b, hb, hfb⟩ := hnt
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hfb⟩
    · obtain ⟨a, ha, hne⟩ := hu.2
      have hnf : ¬ ∀ b ∈ t, f a b = .false := fun hall ↦
        hne ((superposeFamily_eq_false_iff ht).mpr hall)
      push Not at hnf
      obtain ⟨b, hb, hfb⟩ := hnf
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hfb⟩

/-- Coordinatewise superposition `*_{a ∈ s} f a` of a family of ternary vectors. -/
def superposeVec {α : Type*} {ι : Type*} (s : Finset α) (f : α → ι → KleeneVal) :
    ι → KleeneVal :=
  fun i ↦ superposeFamily s (fun a ↦ f a i)

/-- Coordinate evaluation of `superposeVec`. -/
@[simp]
theorem superposeVec_apply {α : Type*} {ι : Type*} (s : Finset α) (f : α → ι → KleeneVal)
    (i : ι) :
    superposeVec s f i = superposeFamily s (fun a ↦ f a i) := by rfl

/-! ### Definition 2: Resolution & Observation 3 -/

/-- Resolution of a single ternary value (Definition 2): `res(u) = {false, true}` and
`res(b) = {b}` for `b ∈ Bool`. -/
def resVal : KleeneVal → Finset Bool
  | .true => {true}
  | .false => {false}
  | .unknown => Finset.univ

/-- Membership in `resVal x` is equivalent to `InfoLE x (ofBool b)`. -/
@[simp]
theorem mem_resVal_iff {x : KleeneVal} {b : Bool} :
    b ∈ resVal x ↔ Value.InfoLE x (Value.ofBool b) := by
  cases x <;> cases b <;> decide

/-- `resVal x` is nonempty for every ternary value `x`. -/
theorem resVal_nonempty (x : KleeneVal) : (resVal x).Nonempty := by
  cases x with
  | true => exact ⟨true, by simp [resVal]⟩
  | false => exact ⟨false, by simp [resVal]⟩
  | unknown => exact ⟨false, by simp [resVal]⟩

/-- Resolution `res(x)` of a ternary string `x : Fin n → KleeneVal` (Definition 2): all Boolean
strings agreeing with `x` on every stable coordinate. -/
def res {n : ℕ} (x : TernaryString n) : Finset (Cslib.BitString n) :=
  Finset.univ.filter fun y ↦ ∀ i, Value.InfoLE (x i) (Value.ofBool (y i))

/-- Membership in `res x` matches Definition 2: `x_i ≠ u → y_i = x_i`. -/
theorem mem_res_iff {n : ℕ} {x : TernaryString n} {y : Cslib.BitString n} :
    y ∈ res x ↔ ∀ i, x i ≠ .unknown → Value.ofBool (y i) = x i := by
  simp only [res, Finset.mem_filter, Finset.mem_univ, true_and, Value.infoLE_def]
  constructor
  · intro h i hi
    rcases h i with h1 | h2
    · exact absurd h1 hi
    · exact h2.symm
  · intro h i
    by_cases hi : x i = .unknown
    · exact Or.inl hi
    · exact Or.inr (h i hi).symm

/-- Membership in `res x` in terms of coordinatewise `InfoLE`. -/
theorem mem_res_iff_infoLE {n : ℕ} {x : TernaryString n} {y : Cslib.BitString n} :
    y ∈ res x ↔ ∀ i, Value.InfoLE (x i) (Value.ofBool (y i)) := by
  simp [res]

/-- The uniform resolution replacing every `.unknown` by `b : Bool`. -/
def resolveWith {n : ℕ} (b : Bool) (x : TernaryString n) : Cslib.BitString n :=
  fun i ↦ match x i with
    | .true => true
    | .false => false
    | .unknown => b

/-- Coordinatewise formula for `resolveWith`. -/
theorem resolveWith_apply {n : ℕ} (b : Bool) (x : TernaryString n) (i : Fin n) :
    resolveWith b x i = match x i with
      | .true => true
      | .false => false
      | .unknown => b := by rfl

/-- Every uniform resolution `resolveWith b x` belongs to `res x`. -/
theorem resolveWith_mem_res {n : ℕ} (b : Bool) (x : TernaryString n) :
    resolveWith b x ∈ res x := by
  rw [mem_res_iff_infoLE]
  intro i
  cases hx : x i <;> simp [resolveWith, hx, Value.infoLE_def]

/-- `res x` is always nonempty. -/
theorem res_nonempty {n : ℕ} (x : TernaryString n) : (res x).Nonempty :=
  ⟨resolveWith false x, resolveWith_mem_res false x⟩

/-- Resolution of a stable Boolean vector `ofBoolVec y` is the singleton `{y}`. -/
@[simp]
theorem res_ofBoolVec {n : ℕ} (y : Cslib.BitString n) : res (ofBoolVec y) = {y} := by
  ext z
  simp only [mem_res_iff_infoLE, ofBoolVec_apply, Value.ofBool_infoLE_iff, Value.ofBool_inj,
    Finset.mem_singleton, funext_iff, eq_comm]

/-- Number of unstable (`u`) positions in a ternary string. -/
def unknownCount {n : ℕ} (x : TernaryString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = .unknown).card

/-- Definitional formula for `unknownCount`. -/
theorem unknownCount_def {n : ℕ} (x : TernaryString n) :
    unknownCount x = (Finset.univ.filter fun i : Fin n ↦ x i = .unknown).card := by rfl

/-- `unknownCount x` is at most the string length `n`. -/
theorem unknownCount_le {n : ℕ} (x : TernaryString n) : unknownCount x ≤ n := by
  unfold unknownCount
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i = .unknown)

/-- Cardinality of `res x` equals `2 ^ unknownCount x`. -/
theorem card_res {n : ℕ} (x : TernaryString n) : (res x).card = 2 ^ unknownCount x := by
  have hbij : res x = Fintype.piFinset (fun i : Fin n ↦ resVal (x i)) := by
    ext y
    simp only [mem_res_iff_infoLE, Fintype.mem_piFinset, mem_resVal_iff]
  rw [hbij, Fintype.card_piFinset]
  have hprod : ∏ i : Fin n, (resVal (x i)).card =
      ∏ i : Fin n, if x i = .unknown then 2 else 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hx : x i <;> decide
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, unknownCount]

/-- Resolution of a finite set of ternary strings `X ⊆ T^n`: `res(X) = ⋃_{x ∈ X} res(x)`. -/
def resSet {n : ℕ} (X : Finset (TernaryString n)) : Finset (Cslib.BitString n) :=
  X.biUnion res

/-- **Observation 3**: For any nonempty `X ⊆ T^n`, `res(X) ⊆ res(* X)`. -/
theorem observation_3 {n : ℕ} {X : Finset (TernaryString n)} (_hX : X.Nonempty) :
    resSet X ⊆ res (superposeVec X id) := by
  intro y hy
  obtain ⟨x, hxX, hyx⟩ := Finset.mem_biUnion.mp hy
  rw [mem_res_iff_infoLE] at hyx ⊢
  intro i
  exact Value.InfoLE.trans (superposeFamily_infoLE_mem hxX (fun z ↦ z i)) (hyx i)

/-- **Observation 3 (Boolean specialization)**: For nonempty `X ⊆ B^n`, `X ⊆ res(* X)`. -/
theorem observation_3_bool {n : ℕ} {X : Finset (Cslib.BitString n)} (_hX : X.Nonempty) :
    X ⊆ res (superposeVec X ofBoolVec) := by
  intro y hy
  rw [mem_res_iff_infoLE]
  intro i
  exact superposeFamily_infoLE_mem hy (fun z ↦ ofBoolVec z i)

/-- **Observation 3 strict inclusion witness** (Section 1.1): for `X = {101, 110}`,
`res(* X) = {100, 101, 110, 111}` strictly contains `X`. -/
theorem observation_3_strict :
    let x₁ : Cslib.BitString 3 := ![true, false, true]
    let x₂ : Cslib.BitString 3 := ![true, true, false]
    let X : Finset (Cslib.BitString 3) := {x₁, x₂}
    X ⊂ res (superposeVec X ofBoolVec) := by
  intro x₁ x₂ X
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨observation_3_bool (Finset.insert_nonempty x₁ {x₂}), ?_⟩
  intro heq
  have hmem : (![true, false, false] : Cslib.BitString 3) ∈ res (superposeVec X ofBoolVec) := by
    rw [mem_res_iff_infoLE]
    intro i
    fin_cases i
    · have : superposeVec X ofBoolVec 0 = .true := by
        rw [superposeVec_apply, superposeFamily_eq_true_iff (Finset.insert_nonempty _ _)]
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> rfl
      change Value.InfoLE (superposeVec X ofBoolVec 0) .true
      rw [this]
      exact Value.InfoLE.refl .true
    · have : superposeVec X ofBoolVec 1 = .unknown := by
        rw [superposeVec_apply, superposeFamily_eq_unknown_iff (Finset.insert_nonempty _ _)]
        exact ⟨⟨x₁, Finset.mem_insert_self _ _, by decide⟩,
          ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩⟩
      change Value.InfoLE (superposeVec X ofBoolVec 1) _
      rw [this]
      exact Value.unknown_infoLE _
    · have : superposeVec X ofBoolVec 2 = .unknown := by
        rw [superposeVec_apply, superposeFamily_eq_unknown_iff (Finset.insert_nonempty _ _)]
        exact ⟨⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩,
          ⟨x₁, Finset.mem_insert_self _ _, by decide⟩⟩
      change Value.InfoLE (superposeVec X ofBoolVec 2) _
      rw [this]
      exact Value.unknown_infoLE _
  rw [← heq] at hmem
  simp only [X, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2
  · exact absurd (congrFun h1 2) (by decide)
  · exact absurd (congrFun h2 1) (by decide)

/-! ### Definition 4 & Definition 5: Hazard-Free Extensions and `k`-Bit Hazards -/

/-- **Definition 4 (Hazard-free Extension)**: For a Boolean function `f : B^n → B^m`, its
hazard-free extension `f_u : T^n → T^m` is `f_u(x) = *_{y ∈ res(x)} f(y)`. -/
def hazardFreeExt {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m) :
    TernaryString n → TernaryString m :=
  fun x ↦ superposeVec (res x) (fun y ↦ ofBoolVec (f y))

/-- Coordinatewise formula for `hazardFreeExt`. -/
theorem hazardFreeExt_apply {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m)
    (x : TernaryString n) (j : Fin m) :
    hazardFreeExt f x j = superposeFamily (res x) (fun y ↦ Value.ofBool (f y j)) := by rfl

/-- Value of `(f_u(x))_j` equals `Value.ofBool b` iff `f(y)_j = b` for every `y ∈ res(x)`. -/
theorem hazardFreeExt_eq_ofBool_iff {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m)
    (x : TernaryString n) (j : Fin m) (b : Bool) :
    hazardFreeExt f x j = Value.ofBool b ↔ ∀ y ∈ res x, f y j = b := by
  rw [hazardFreeExt, superposeVec_apply, superposeFamily_eq_ofBool_iff (res_nonempty x)]
  simp only [ofBoolVec_apply, Value.ofBool_inj]

/-- Value of `(f_u(x))_j` equals `.true` iff `f(y)_j = true` for every `y ∈ res(x)`. -/
theorem hazardFreeExt_eq_true_iff {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m)
    (x : TernaryString n) (j : Fin m) :
    hazardFreeExt f x j = .true ↔ ∀ y ∈ res x, f y j = true :=
  hazardFreeExt_eq_ofBool_iff f x j true

/-- Value of `(f_u(x))_j` equals `.false` iff `f(y)_j = false` for every `y ∈ res(x)`. -/
theorem hazardFreeExt_eq_false_iff {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m)
    (x : TernaryString n) (j : Fin m) :
    hazardFreeExt f x j = .false ↔ ∀ y ∈ res x, f y j = false :=
  hazardFreeExt_eq_ofBool_iff f x j false

/-- Value of `(f_u(x))_j` equals `.unknown` iff `res x` contains inputs mapping bit `j` to `false`
and to `true`. -/
theorem hazardFreeExt_eq_unknown_iff {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m)
    (x : TernaryString n) (j : Fin m) :
    hazardFreeExt f x j = .unknown ↔
      (∃ y ∈ res x, f y j = false) ∧ (∃ y ∈ res x, f y j = true) := by
  rw [hazardFreeExt, superposeVec_apply, superposeFamily_eq_unknown_iff (res_nonempty x)]
  constructor
  · rintro ⟨⟨y₀, hy₀, h0⟩, ⟨y₁, hy₁, h1⟩⟩
    refine ⟨⟨y₀, hy₀, ?_⟩, ⟨y₁, hy₁, ?_⟩⟩
    · cases h : f y₀ j <;> simp [h] at h0 ⊢
    · cases h : f y₁ j <;> simp [h] at h1 ⊢
  · rintro ⟨⟨y₀, hy₀, h0⟩, ⟨y₁, hy₁, h1⟩⟩
    exact ⟨⟨y₀, hy₀, by simp [h0]⟩, ⟨y₁, hy₁, by simp [h1]⟩⟩

/-- On Boolean inputs, the hazard-free extension agrees with `f`. -/
@[simp]
theorem hazardFreeExt_ofBoolVec {n m : ℕ} (f : Cslib.BitString n → Cslib.BitString m)
    (x : Cslib.BitString n) :
    hazardFreeExt f (ofBoolVec x) = ofBoolVec (f x) := by
  funext j
  simp [hazardFreeExt, superposeVec, res_ofBoolVec]

/-- A De Morgan circuit `c` *implements* `f : B^n → B^m` if `c` computes `f` on Boolean inputs. -/
def Implements {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) : Prop :=
  c.Computes Boolean.interpretation f

/-- Characterization of `Implements`. -/
theorem implements_iff {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) :
    Implements c f ↔ ∀ x : Cslib.BitString n, c.eval Boolean.interpretation x = f x := by rfl

/-- Any circuit implementing `f` is at most as precise as `f_u` in the information order:
`c(x)_j ⊑ (f_u(x))_j`, so `(f_u(x))_j = u` implies `c(x)_j = u` (Section 1.1). -/
theorem eval_kleene_infoLE_hazardFreeExt {n m : ℕ} {c : Circuit Boolean.signature n m}
    {f : Cslib.BitString n → Cslib.BitString m} (hc : Implements c f)
    (x : TernaryString n) (j : Fin m) :
    Value.InfoLE (c.eval kleeneInterpretation x j) (hazardFreeExt f x j) := by
  cases h : c.eval kleeneInterpretation x j with
  | unknown => exact Value.unknown_infoLE _
  | true =>
    have hall : ∀ y ∈ res x, f y j = true := by
      intro y hy
      have hle := eval_kleene_infoLE c (y := ofBoolVec y) (mem_res_iff_infoLE.mp hy) j
      rw [h, eval_kleene_ofBoolVec, hc y, ofBoolVec_apply, Value.true_infoLE_iff] at hle
      cases hf : f y j <;> simp [hf] at hle ⊢
    rw [(hazardFreeExt_eq_true_iff f x j).mpr hall]
    exact Value.InfoLE.refl .true
  | false =>
    have hall : ∀ y ∈ res x, f y j = false := by
      intro y hy
      have hle := eval_kleene_infoLE c (y := ofBoolVec y) (mem_res_iff_infoLE.mp hy) j
      rw [h, eval_kleene_ofBoolVec, hc y, ofBoolVec_apply, Value.false_infoLE_iff] at hle
      cases hf : f y j <;> simp [hf] at hle ⊢
    rw [(hazardFreeExt_eq_false_iff f x j).mpr hall]
    exact Value.InfoLE.refl .false

/-- **Definition 5 (Hazard)**: Circuit `c` implementing `f` has a hazard at `x ∈ T^n` iff
`c(x) ≠ f_u(x)`. -/
def HasHazard {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) (x : TernaryString n) : Prop :=
  c.eval kleeneInterpretation x ≠ hazardFreeExt f x

/-- **Definition 5 (`k`-Bit Hazard-Free)**: Circuit `c` is `k`-bit hazard-free for `f` if
`c(x) = f_u(x)` for every ternary input `x` containing at most `k` unstable bits (`u`). -/
def IsKBitHazardFree {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) (k : ℕ) : Prop :=
  ∀ x : TernaryString n, unknownCount x ≤ k → c.eval kleeneInterpretation x = hazardFreeExt f x

/-- Characterization of `IsKBitHazardFree`. -/
theorem isKBitHazardFree_iff {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) (k : ℕ) :
    IsKBitHazardFree c f k ↔
      ∀ x : TernaryString n, unknownCount x ≤ k →
        c.eval kleeneInterpretation x = hazardFreeExt f x := by rfl

/-- **Fully Hazard-Free**: Circuit `c` is hazard-free for `f` if `c(x) = f_u(x)` for all
ternary inputs `x ∈ T^n`. -/
def IsHazardFree {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) : Prop :=
  ∀ x : TernaryString n, c.eval kleeneInterpretation x = hazardFreeExt f x

/-- Characterization of `IsHazardFree`. -/
theorem isHazardFree_iff {n m : ℕ} (c : Circuit Boolean.signature n m)
    (f : Cslib.BitString n → Cslib.BitString m) :
    IsHazardFree c f ↔
      ∀ x : TernaryString n, c.eval kleeneInterpretation x = hazardFreeExt f x := by rfl

/-- A `k`-bit hazard-free circuit implements `f` on Boolean inputs (since
`unknownCount = 0 ≤ k`). -/
theorem IsKBitHazardFree.implements {n m k : ℕ} {c : Circuit Boolean.signature n m}
    {f : Cslib.BitString n → Cslib.BitString m} (hc : IsKBitHazardFree c f k) :
    Implements c f := by
  intro x
  have hu : unknownCount (ofBoolVec x) = 0 := by
    simp only [unknownCount, ofBoolVec_apply, Value.ofBool_ne_unknown, Finset.filter_false,
      Finset.card_empty]
  have heq := hc (ofBoolVec x) (by omega)
  rw [eval_kleene_ofBoolVec, hazardFreeExt_ofBoolVec] at heq
  exact ofBoolVec_injective heq

/-- A fully hazard-free circuit is `k`-bit hazard-free for every `k`. -/
theorem IsHazardFree.isKBitHazardFree {n m : ℕ} {c : Circuit Boolean.signature n m}
    {f : Cslib.BitString n → Cslib.BitString m} (hc : IsHazardFree c f) (k : ℕ) :
    IsKBitHazardFree c f k :=
  fun x _ ↦ hc x

/-- If `n ≤ k`, then `k`-bit hazard-freeness is equivalent to full hazard-freeness. -/
theorem isKBitHazardFree_iff_isHazardFree_of_le {n m k : ℕ} (hnk : n ≤ k)
    {c : Circuit Boolean.signature n m} {f : Cslib.BitString n → Cslib.BitString m} :
    IsKBitHazardFree c f k ↔ IsHazardFree c f :=
  ⟨fun hc x ↦ hc x ((unknownCount_le x).trans hnk), fun hc ↦ hc.isKBitHazardFree k⟩

/-! ### Monotone Circuits Are Hazard-Free -/

/-- Kleene interpretation of the monotone basis `Cslib.Circuits.Monotone.signature`. -/
def monotoneKleeneInterp : Interpretation Monotone.signature KleeneVal
  | .const b, _ => Value.ofBool b
  | .and, x => x 0 ⊓ x 1
  | .or, x => x 0 ⊔ x 1

/-- Evaluation of `monotoneKleeneInterp` on `.const b`. -/
@[simp]
theorem monotoneKleeneInterp_const (b : Bool) (x : Fin 0 → KleeneVal) :
    monotoneKleeneInterp (.const b) x = Value.ofBool b := by rfl

/-- Evaluation of `monotoneKleeneInterp` on `.and`. -/
@[simp]
theorem monotoneKleeneInterp_and (x : Fin 2 → KleeneVal) :
    monotoneKleeneInterp .and x = x 0 ⊓ x 1 := by rfl

/-- Evaluation of `monotoneKleeneInterp` on `.or`. -/
@[simp]
theorem monotoneKleeneInterp_or (x : Fin 2 → KleeneVal) :
    monotoneKleeneInterp .or x = x 0 ⊔ x 1 := by rfl

/-- `Monotone.toDeMorgan` preserves the Kleene interpretation. -/
theorem eval_mapOp_toDeMorgan_kleene {n m : ℕ} (c : Circuit Monotone.signature n m)
    (x : TernaryString n) :
    (c.mapOp Monotone.toDeMorgan).eval kleeneInterpretation x =
      c.eval monotoneKleeneInterp x := by
  have : Monotone.toDeMorgan.Preserves monotoneKleeneInterp kleeneInterpretation :=
    ⟨fun op _ ↦ by cases op <;> rfl⟩
  exact c.eval_mapOp (φ := Monotone.toDeMorgan) (I := monotoneKleeneInterp)
    (J := kleeneInterpretation) x

/-- Monotone Kleene evaluation at `x` has `.false` iff Boolean evaluation at `resolveWith true x`
is `false`, and `.true` iff Boolean evaluation at `resolveWith false x` is `true`. -/
theorem monotone_trace_kleene_iff {n g : ℕ} (p : Program Monotone.signature n g)
    (x : TernaryString n) (w : Wire n g) :
    (p.trace monotoneKleeneInterp x w = .false ↔
        p.trace Monotone.interpretation (resolveWith true x) w = false) ∧
    (p.trace monotoneKleeneInterp x w = .true ↔
        p.trace Monotone.interpretation (resolveWith false x) w = true) := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [Program.trace_input]
      cases hx : x i <;> simp [resolveWith, hx]
    | gate k => exact k.elim0
  | gate p line ih =>
    refine Wire.lastCases ?_ (fun w' ↦ ?_) w
    · change ((p.gate line).eval monotoneKleeneInterp x (Fin.last _) = .false ↔
          (p.gate line).eval Monotone.interpretation (resolveWith true x) (Fin.last _) = false) ∧
        ((p.gate line).eval monotoneKleeneInterp x (Fin.last _) = .true ↔
          (p.gate line).eval Monotone.interpretation (resolveWith false x) (Fin.last _) = true)
      rw [Program.eval_gate_last, Program.eval_gate_last, Program.eval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const b =>
        change (Value.ofBool b = .false ↔ b = false) ∧ (Value.ofBool b = .true ↔ b = true)
        cases b <;> decide
      | and =>
        have h0 := ih (wires 0)
        have h1 := ih (wires 1)
        change (p.trace monotoneKleeneInterp x (wires 0) ⊓
              p.trace monotoneKleeneInterp x (wires 1) = .false ↔
            (p.trace Monotone.interpretation (resolveWith true x) (wires 0) &&
              p.trace Monotone.interpretation (resolveWith true x) (wires 1)) = false) ∧
          (p.trace monotoneKleeneInterp x (wires 0) ⊓
              p.trace monotoneKleeneInterp x (wires 1) = .true ↔
            (p.trace Monotone.interpretation (resolveWith false x) (wires 0) &&
              p.trace Monotone.interpretation (resolveWith false x) (wires 1)) = true)
        simp only [Bool.and_eq_false_iff, Bool.and_eq_true, Value.inf_eq_true_iff]
        have hinf_false : ∀ a b : KleeneVal, a ⊓ b = .false ↔ a = .false ∨ b = .false := by
          decide
        rw [hinf_false]
        exact ⟨⟨fun h ↦ h.imp h0.1.mp h1.1.mp, fun h ↦ h.imp h0.1.mpr h1.1.mpr⟩,
          ⟨fun h ↦ ⟨h0.2.mp h.1, h1.2.mp h.2⟩, fun h ↦ ⟨h0.2.mpr h.1, h1.2.mpr h.2⟩⟩⟩
      | or =>
        have h0 := ih (wires 0)
        have h1 := ih (wires 1)
        change (p.trace monotoneKleeneInterp x (wires 0) ⊔
              p.trace monotoneKleeneInterp x (wires 1) = .false ↔
            (p.trace Monotone.interpretation (resolveWith true x) (wires 0) ||
              p.trace Monotone.interpretation (resolveWith true x) (wires 1)) = false) ∧
          (p.trace monotoneKleeneInterp x (wires 0) ⊔
              p.trace monotoneKleeneInterp x (wires 1) = .true ↔
            (p.trace Monotone.interpretation (resolveWith false x) (wires 0) ||
              p.trace Monotone.interpretation (resolveWith false x) (wires 1)) = true)
        simp only [Bool.or_eq_false_iff, Bool.or_eq_true, Value.sup_eq_false_iff,
          Value.sup_eq_true_iff]
        exact ⟨⟨fun h ↦ ⟨h0.1.mp h.1, h1.1.mp h.2⟩, fun h ↦ ⟨h0.1.mpr h.1, h1.1.mpr h.2⟩⟩,
          ⟨fun h ↦ h.imp h0.2.mp h1.2.mp, fun h ↦ h.imp h0.2.mpr h1.2.mpr⟩⟩
    · rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w'

/-- Boolean evaluation of a monotone program is monotone in the truth order `false ≤ true`. -/
theorem monotone_trace_bool_mono {n g : ℕ} (p : Program Monotone.signature n g)
    {x y : Cslib.BitString n} (hxy : ∀ i, x i ≤ y i) (w : Wire n g) :
    p.trace Monotone.interpretation x w ≤ p.trace Monotone.interpretation y w := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hxy i
    | gate k => exact k.elim0
  | gate p line ih =>
    refine Wire.lastCases ?_ (fun w' ↦ ?_) w
    · change (p.gate line).eval Monotone.interpretation x (Fin.last _) ≤
        (p.gate line).eval Monotone.interpretation y (Fin.last _)
      rw [Program.eval_gate_last, Program.eval_gate_last]
      exact Monotone.interpretation_mono line.op fun i ↦ ih (line.wires i)
    · rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w'

/-- Every resolution `y ∈ res x` lies above `resolveWith false x` in the truth order. -/
theorem resolveWith_false_le_of_mem_res {n : ℕ} {x : TernaryString n} {y : Cslib.BitString n}
    (hy : y ∈ res x) (i : Fin n) :
    resolveWith false x i ≤ y i := by
  have hi := mem_res_iff_infoLE.mp hy i
  unfold resolveWith
  cases hx : x i with
  | unknown => simp
  | true =>
    rw [hx, Value.true_infoLE_iff] at hi
    cases hyi : y i
    · rw [hyi] at hi; cases hi
    · rfl
  | false => simp

/-- Every resolution `y ∈ res x` lies below `resolveWith true x` in the truth order. -/
theorem le_resolveWith_true_of_mem_res {n : ℕ} {x : TernaryString n} {y : Cslib.BitString n}
    (hy : y ∈ res x) (i : Fin n) :
    y i ≤ resolveWith true x i := by
  have hi := mem_res_iff_infoLE.mp hy i
  unfold resolveWith
  cases hx : x i with
  | unknown => simp
  | true => simp
  | false =>
    rw [hx, Value.false_infoLE_iff] at hi
    cases hyi : y i
    · rfl
    · rw [hyi] at hi; cases hi

/-- **Monotone circuits are hazard-free** (Ikenmeyer et al. [10]; used in Corollary 14): every
monotone circuit embedded into the De Morgan basis via `Monotone.toDeMorgan` computes the
hazard-free extension of its Boolean function. -/
theorem monotone_circuit_isHazardFree {n m : ℕ} (c : Circuit Monotone.signature n m) :
    IsHazardFree (c.mapOp Monotone.toDeMorgan) (c.eval Monotone.interpretation) := by
  intro x
  funext j
  rw [eval_mapOp_toDeMorgan_kleene]
  have hiff := monotone_trace_kleene_iff c.program x (c.outputs j)
  cases hv : c.eval monotoneKleeneInterp x j with
  | true =>
    have hlo : c.eval Monotone.interpretation (resolveWith false x) j = true := hiff.2.mp hv
    symm
    rw [hazardFreeExt_eq_true_iff]
    intro y hy
    have hle := monotone_trace_bool_mono c.program (resolveWith_false_le_of_mem_res hy)
      (c.outputs j)
    change c.eval Monotone.interpretation (resolveWith false x) j ≤
      c.eval Monotone.interpretation y j at hle
    rw [hlo] at hle
    exact Bool.eq_true_of_true_le hle
  | false =>
    have hhi : c.eval Monotone.interpretation (resolveWith true x) j = false := hiff.1.mp hv
    symm
    rw [hazardFreeExt_eq_false_iff]
    intro y hy
    have hle := monotone_trace_bool_mono c.program (le_resolveWith_true_of_mem_res hy)
      (c.outputs j)
    change c.eval Monotone.interpretation y j ≤
      c.eval Monotone.interpretation (resolveWith true x) j at hle
    rw [hhi] at hle
    exact Bool.eq_false_of_le_false hle
  | unknown =>
    symm
    rw [hazardFreeExt_eq_unknown_iff]
    constructor
    · refine ⟨resolveWith false x, resolveWith_mem_res false x, ?_⟩
      cases h : c.eval Monotone.interpretation (resolveWith false x) j
      · rfl
      · have htrue : c.eval monotoneKleeneInterp x j = .true := hiff.2.mpr h
        rw [hv] at htrue
        cases htrue
    · refine ⟨resolveWith true x, resolveWith_mem_res true x, ?_⟩
      cases h : c.eval Monotone.interpretation (resolveWith true x) j
      · have hfalse : c.eval monotoneKleeneInterp x j = .false := hiff.1.mpr h
        rw [hv] at hfalse
        cases hfalse
      · rfl

/-! ### Section 1.1 Examples: Laws of Excluded Middle and Naive Multiplexer Hazard -/

/-- In Kleene logic, `or(u, not(u)) ≠ 1` and `and(u, not(u)) ≠ 0` (Section 1). -/
theorem kleene_no_excluded_middle :
    (Value.unknown ⊔ Value.unknownᶜ ≠ .true) ∧ (Value.unknown ⊓ Value.unknownᶜ ≠ .false) := by
  decide

/-- The naive multiplexer formula `or(and(a, not(s)), and(b, s))` has a 1-bit hazard at
`(1, 1, u)` (Section 1.1). -/
theorem naive_mux_hazard_at_one_one_unknown :
    let a : KleeneVal := .true
    let b : KleeneVal := .true
    let s : KleeneVal := .unknown
    ((a ⊓ sᶜ) ⊔ (b ⊓ s)) = .unknown ∧
      hazardFreeExt (fun v : Cslib.BitString 3 ↦ fun _ : Fin 1 ↦ if v 2 then v 1 else v 0)
        ![.true, .true, .unknown] 0 = .true := by
  refine ⟨by decide, ?_⟩
  rw [hazardFreeExt_eq_true_iff]
  intro y hy
  have h0 : y 0 = true := by
    have := mem_res_iff_infoLE.mp hy 0
    simp only [Matrix.cons_val_zero, Value.true_infoLE_iff] at this
    cases h : y 0 <;> simp [h] at this ⊢
  have h1 : y 1 = true := by
    have := mem_res_iff_infoLE.mp hy 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Value.true_infoLE_iff] at this
    cases h : y 1 <;> simp [h] at this ⊢
  cases y 2 <;> simp [h0, h1]

end Papers.lipics_itcs_2022_32
