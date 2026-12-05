module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQUpperBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic

/-!
# Bit-Level Poly-Time Parsing of Horn-SROIQ Formulas

Syntactic bit-level matcher `parseSROIQFormulaB` inverting `HornSROIQTBox.toTBox` clauses,
with proofs of exact equivalence (`parseSROIQFormulaB_eq`) and polynomial-time computability
(`poly_parseSROIQFormulaB`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private theorem option_eq_of_iff {α : Type*} {x y : Option α}
    (h : ∀ a, x = some a ↔ y = some a) : x = y := by
  cases x <;> cases y
  · rfl
  · rename_i b; exact absurd ((h b).mpr rfl) (by simp)
  · rename_i a; exact absurd ((h a).mp rfl) (by simp)
  · rename_i a b; exact ((h a).mp rfl).symm

/-! ### Bit-Level Atom Matchers -/

/-- Match a serialized concept atom `.atom ⟨⟨c, 1⟩, [.var v]⟩` and return `some c`. -/
@[expose]
def matchConceptAtomB (v : ℕ) (fb : List Bool) : Option ℕ :=
  if fb.take 4 == [false, false, true, false] then
    let body := fb.drop 4
    let predBits := unframe body
    let argsBits := dropFrame body
    if dropFrame predBits == encNat 1 && argsBits == encList encTerm [.var v] then
      some (bitsToNat (unframe predBits))
    else none
  else none

/-- Match a serialized role atom `.atom ⟨⟨r, 2⟩, [.var v₁, .var v₂]⟩`. -/
@[expose]
def matchRoleAtomB (v₁ v₂ : ℕ) (fb : List Bool) : Option ℕ :=
  if fb.take 4 == [false, false, true, false] then
    let body := fb.drop 4
    let predBits := unframe body
    let argsBits := dropFrame body
    if dropFrame predBits == encNat 2 && argsBits == encList encTerm [.var v₁, .var v₂] then
      some (bitsToNat (unframe predBits))
    else none
  else none

/-- Match a serialized ground concept atom `.atom ⟨⟨c, 1⟩, [.const a]⟩`. -/
@[expose]
def matchNomLAtomB (fb : List Bool) : Option (ℕ × ℕ) :=
  if fb.take 4 == [false, false, true, false] then
    let body := fb.drop 4
    let predBits := unframe body
    let argsBits := dropFrame body
    if dropFrame predBits == encNat 1 && !argsBits.isEmpty && dropFrame argsBits == [] then
      let tBits := unframe argsBits
      if tBits.take 1 == [true] then
        some (bitsToNat (tBits.drop 1), bitsToNat (unframe predBits))
      else none
    else none
  else none

/-- Match a serialized equality `.eq (.var 0) (.const a)` and return `some a`. -/
@[expose]
def matchNomREqB (fb : List Bool) : Option ℕ :=
  if fb.take 4 == [false, false, true, true] then
    let body := fb.drop 4
    let t1 := unframe body
    let t2 := dropFrame body
    if t1 == encTerm (.var 0) && t2.take 1 == [true] then
      some (bitsToNat (t2.drop 1))
    else none
  else none

private theorem matchConceptAtomB_eq_some (v : ℕ) (φ : FOFormula) (c : ℕ) :
    matchConceptAtomB v (encFOFormula φ) = some c ↔ φ = .atom ⟨⟨c, 1⟩, [.var v]⟩ := by
  constructor
  · intro h
    cases φ with
    | atom a =>
      rcases a with ⟨⟨c', ar⟩, args⟩
      have henc : encFOFormula (.atom ⟨⟨c', ar⟩, args⟩) =
          false :: false :: true :: false ::
            encPair (encPair encNat encNat) (encList encTerm) ((c', ar), args) := rfl
      rw [henc] at h
      simp only [matchConceptAtomB, List.take_succ_cons, List.take_zero, beq_self_eq_true,
        ↓reduceIte, List.drop_succ_cons, List.drop_zero, encPair_apply, unframe_frame_append,
        dropFrame_frame_append, bitsToNat_encNat, Bool.and_eq_true, beq_iff_eq] at h
      split_ifs at h with hc
      obtain ⟨h1, h2⟩ := hc
      have hc' : c' = c := Option.some.inj h
      have har : ar = 1 := encNat.injective h1
      have hargs : args = [.var v] := (encList encTerm).injective h2
      subst hc' har hargs; rfl
    | _ => simp [matchConceptAtomB, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      serializeFO_eq4, serializeFO_eq5, serializeFO_eq6, serializeFO_eq7,
      serializeFO_eq8, serializeFO_eq9] at h
  · rintro rfl
    have henc : encFOFormula (.atom ⟨⟨c, 1⟩, [.var v]⟩) =
        false :: false :: true :: false ::
          encPair (encPair encNat encNat) (encList encTerm) ((c, 1), [.var v]) := rfl
    rw [henc]
    simp [matchConceptAtomB, bitsToNat_bits]

private theorem matchRoleAtomB_eq_some (v₁ v₂ : ℕ) (φ : FOFormula) (r : ℕ) :
    matchRoleAtomB v₁ v₂ (encFOFormula φ) = some r ↔
      φ = .atom ⟨⟨r, 2⟩, [.var v₁, .var v₂]⟩ := by
  constructor
  · intro h
    cases φ with
    | atom a =>
      rcases a with ⟨⟨r', ar⟩, args⟩
      have henc : encFOFormula (.atom ⟨⟨r', ar⟩, args⟩) =
          false :: false :: true :: false ::
            encPair (encPair encNat encNat) (encList encTerm) ((r', ar), args) := rfl
      rw [henc] at h
      simp only [matchRoleAtomB, List.take_succ_cons, List.take_zero, beq_self_eq_true,
        ↓reduceIte, List.drop_succ_cons, List.drop_zero, encPair_apply, unframe_frame_append,
        dropFrame_frame_append, bitsToNat_encNat, Bool.and_eq_true, beq_iff_eq] at h
      split_ifs at h with hc
      obtain ⟨h1, h2⟩ := hc
      have hr' : r' = r := Option.some.inj h
      have har : ar = 2 := encNat.injective h1
      have hargs : args = [.var v₁, .var v₂] := (encList encTerm).injective h2
      subst hr' har hargs; rfl
    | _ => simp [matchRoleAtomB, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      serializeFO_eq4, serializeFO_eq5, serializeFO_eq6, serializeFO_eq7,
      serializeFO_eq8, serializeFO_eq9] at h
  · rintro rfl
    have henc : encFOFormula (.atom ⟨⟨r, 2⟩, [.var v₁, .var v₂]⟩) =
        false :: false :: true :: false ::
          encPair (encPair encNat encNat) (encList encTerm) ((r, 2), [.var v₁, .var v₂]) := rfl
    rw [henc]
    simp [matchRoleAtomB, bitsToNat_bits]

private theorem matchNomLAtomB_eq_some (φ : FOFormula) (p : ℕ × ℕ) :
    matchNomLAtomB (encFOFormula φ) = some p ↔ φ = .atom ⟨⟨p.2, 1⟩, [.const p.1]⟩ := by
  constructor
  · intro h
    cases φ with
    | atom a =>
      rcases a with ⟨⟨c', ar⟩, args⟩
      have henc : encFOFormula (.atom ⟨⟨c', ar⟩, args⟩) =
          false :: false :: true :: false ::
            encPair (encPair encNat encNat) (encList encTerm) ((c', ar), args) := rfl
      rw [henc] at h
      simp only [matchNomLAtomB, List.take_succ_cons, List.take_zero, beq_self_eq_true,
        ↓reduceIte, List.drop_succ_cons, List.drop_zero, encPair_apply, unframe_frame_append,
        dropFrame_frame_append, bitsToNat_encNat, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at h
      split_ifs at h with hc ht
      obtain ⟨⟨h1, hne⟩, hdrop⟩ := hc
      have har : ar = 1 := encNat.injective h1
      subst har
      cases args with
      | nil => simp [encList_nil] at hne
      | cons t tl =>
        simp only [encList_cons, dropFrame_frame_append, unframe_frame_append] at hdrop ht h
        cases tl with
        | cons t2 tl2 =>
          rw [encList_cons] at hdrop
          have hfr : (frame (encTerm t2) ++ encList encTerm tl2).length > 0 := by
            simp [length_frame]
          rw [hdrop] at hfr
          simp at hfr
        | nil =>
          cases t with
          | var v =>
            have htv : encTerm (.var v) = false :: encNat v := rfl
            rw [htv] at ht; simp at ht
          | const a' =>
            have htc : encTerm (.const a') = true :: encNat a' := rfl
            rw [htc] at h
            simp only [List.drop_succ_cons, List.drop_zero, bitsToNat_encNat,
              Option.some.injEq] at h
            rw [← h]
    | _ => simp [matchNomLAtomB, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      serializeFO_eq4, serializeFO_eq5, serializeFO_eq6, serializeFO_eq7,
      serializeFO_eq8, serializeFO_eq9] at h
  · rintro rfl
    rcases p with ⟨a, c⟩
    have henc : encFOFormula (.atom ⟨⟨c, 1⟩, [.const a]⟩) =
        false :: false :: true :: false ::
          encPair (encPair encNat encNat) (encList encTerm) ((c, 1), [.const a]) := rfl
    rw [henc]
    have hfrne : (frame (encTerm (.const a))).isEmpty = false := by
      cases h : frame (encTerm (.const a)) with
      | nil => have := congrArg List.length h; simp [length_frame] at this
      | cons _ _ => rfl
    have htc : encTerm (.const a) = true :: encNat a := rfl
    simp only [matchNomLAtomB, List.take_succ_cons, List.take_zero, beq_self_eq_true, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero, encPair_apply, unframe_frame_append,
      dropFrame_frame_append, encList_cons, encList_nil, List.append_nil, hfrne, Bool.not_false,
      Bool.and_true]
    rw [← List.append_nil (frame (encTerm (.const a))),
      dropFrame_frame_append, unframe_frame_append, htc]
    simp [bitsToNat_bits]

private theorem matchNomREqB_eq_some (φ : FOFormula) (a : ℕ) :
    matchNomREqB (encFOFormula φ) = some a ↔ φ = .eq (.var 0) (.const a) := by
  constructor
  · intro h
    cases φ with
    | eq t1 t2 =>
      have henc : encFOFormula (.eq t1 t2) =
          false :: false :: true :: true :: encPair encTerm encTerm (t1, t2) := rfl
      rw [henc] at h
      simp only [matchNomREqB, List.take_succ_cons, List.take_zero, beq_self_eq_true,
        ↓reduceIte, List.drop_succ_cons, List.drop_zero, encPair_apply, unframe_frame_append,
        dropFrame_frame_append, Bool.and_eq_true, beq_iff_eq] at h
      split_ifs at h with hc
      obtain ⟨h1, h2⟩ := hc
      have ht1 : t1 = .var 0 := encTerm.injective h1
      subst ht1
      cases t2 with
      | var v =>
        have htv : encTerm (.var v) = false :: encNat v := rfl
        rw [htv] at h2; simp at h2
      | const a' =>
        have htc : encTerm (.const a') = true :: encNat a' := rfl
        rw [htc] at h
        simp only [List.drop_succ_cons, List.drop_zero, bitsToNat_encNat, Option.some.injEq] at h
        rw [h]
    | _ => simp [matchNomREqB, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      serializeFO_eq3, serializeFO_eq5, serializeFO_eq6, serializeFO_eq7,
      serializeFO_eq8, serializeFO_eq9] at h
  · rintro rfl
    have henc : encFOFormula (.eq (.var 0) (.const a)) =
        false :: false :: true :: true :: encPair encTerm encTerm (.var 0, .const a) := rfl
    have htc : encTerm (.const a) = true :: encNat a := rfl
    rw [henc]
    simp [matchNomREqB, htc, bitsToNat_bits]

/-! ### Bit-Level `parseBigAndConceptsB` -/

/-- One step of iteratively parsing a serialized `FOFormula.bigAnd` of concept atoms. -/
@[expose]
def parseBigAndStep (st : Option (List ℕ) × List Bool) : Option (List ℕ) × List Bool :=
  match st.1 with
  | none => (none, [])
  | some acc =>
    if st.2.isEmpty then (some acc, [])
    else if st.2 == [false, false, false, false] then (some acc, [])
    else if st.2.take 4 == [false, true, false, true] then
      let body := st.2.drop 4
      match matchConceptAtomB 0 (unframe body) with
      | some c => (some (c :: acc), dropFrame body)
      | none => (none, [])
    else (none, [])

/-- Bit-level poly-time parser matching `parseBigAndConcepts`. -/
@[expose]
def parseBigAndConceptsB (fb : List Bool) : Option (List ℕ) :=
  ((parseBigAndStep^[fb.length]) (some [], fb)).1.map List.reverse

private theorem parseBigAndStep_nil (r : Option (List ℕ)) (n : ℕ) :
    (parseBigAndStep^[n]) (r, []) = (r, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases r <;> simp [parseBigAndStep, ih]

private theorem parseBigAndStep_spec (φ : FOFormula) (acc : List ℕ) (n : ℕ)
    (hn : (encFOFormula φ).length ≤ n) :
    ((parseBigAndStep^[n]) (some acc, encFOFormula φ)).1 =
      (parseBigAndConcepts φ).map fun cs => cs.reverse ++ acc := by
  induction φ generalizing acc n with
  | top =>
    cases n with
    | zero => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1] at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have htop : encFOFormula .top = [false, false, false, false] := rfl
      rw [htop]
      simp [parseBigAndStep, parseBigAndStep_nil, parseBigAndConcepts_eq1]
  | and a b _ ihb =>
    cases n with
    | zero => simp [encFOFormula_def, mkEnc_def, serializeFO_eq6] at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have hand : encFOFormula (.and a b) =
          false :: true :: false :: true :: (frame (encFOFormula a) ++ encFOFormula b) := rfl
      rw [hand]
      simp only [parseBigAndStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.take_succ_cons, List.take_zero, beq_self_eq_true, List.drop_succ_cons, List.drop_zero,
        unframe_frame_append, dropFrame_frame_append, beq_iff_eq,
        List.cons.injEq, reduceCtorEq, false_and, and_false]
      cases hm : matchConceptAtomB 0 (encFOFormula a) with
      | some c =>
        have ha_eq : a = .atom ⟨⟨c, 1⟩, [.var 0]⟩ := (matchConceptAtomB_eq_some 0 a c).mp hm
        subst ha_eq
        have hblen : (encFOFormula b).length ≤ n := by
          rw [hand] at hn
          simp only [List.length_cons, List.length_append] at hn
          omega
        rw [ihb (c :: acc) n hblen]
        have hp : parseBigAndConcepts (.and (.atom ⟨⟨c, 1⟩, [.var 0]⟩) b) =
            (parseBigAndConcepts b).map (c :: ·) := rfl
        rw [hp]
        cases parseBigAndConcepts b <;> simp
      | none =>
        rw [parseBigAndStep_nil]
        have hne : ∀ c, a ≠ .atom ⟨⟨c, 1⟩, [.var 0]⟩ := fun c heq => by
          have := (matchConceptAtomB_eq_some 0 a c).mpr heq
          rw [hm] at this; cases this
        have hnone : parseBigAndConcepts (.and a b) = none := by
          rw [parseBigAndConcepts_unfold]; split <;> simp_all
        simp [hnone]
  | _ =>
    cases n with
    | zero => simp [encFOFormula_def, mkEnc_def, serializeFO_eq2, serializeFO_eq3,
      serializeFO_eq4, serializeFO_eq5, serializeFO_eq7, serializeFO_eq8,
      serializeFO_eq9] at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      simp [parseBigAndStep, parseBigAndStep_nil,
        parseBigAndConcepts_eq3, encFOFormula_def, mkEnc_def,
        serializeFO_eq2, serializeFO_eq3, serializeFO_eq4, serializeFO_eq5,
          serializeFO_eq7, serializeFO_eq8, serializeFO_eq9]

theorem parseBigAndConceptsB_eq (φ : FOFormula) :
    parseBigAndConceptsB (encFOFormula φ) = parseBigAndConcepts φ := by
  unfold parseBigAndConceptsB
  rw [parseBigAndStep_spec φ [] _ le_rfl]
  cases parseBigAndConcepts φ <;> simp

/-! ### Poly-Time Proofs for Atom Matchers and `parseBigAndConceptsB` -/

private theorem poly_atomTagCheck :
    ComputableInPolyTime (fun bs : List Bool => bs.take 4 == [false, false, true, false])
      encBits encBool :=
  ComputableInPolyTime.beq
    (ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 4)) (ComputableInPolyTime.const [false, false, true, false])

private theorem poly_atomBody :
    ComputableInPolyTime (fun bs : List Bool => bs.drop 4) encBits encBits :=
  ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 4)

private theorem poly_atomPredBits :
    ComputableInPolyTime (fun bs : List Bool => unframe (bs.drop 4)) encBits encBits :=
  ComputableInPolyTime.unframe.comp poly_atomBody

theorem poly_matchConceptAtomB (v : ℕ) :
    ComputableInPolyTime (matchConceptAtomB v) encBits (encOption encNat) := by
  unfold matchConceptAtomB
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp poly_atomPredBits)
      (ComputableInPolyTime.const (encNat 1)))
    (ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp poly_atomBody)
      (ComputableInPolyTime.const (encList encTerm [.var v])))
  have hval := (ComputableInPolyTime.optionSome encNat).comp
    (poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp poly_atomPredBits))
  have hnone := ComputableInPolyTime.const (encIn := encBits) (encOut := encOption encNat) none
  exact ComputableInPolyTime.ite poly_atomTagCheck
    (ComputableInPolyTime.ite hcond hval hnone) hnone

theorem poly_matchRoleAtomB (v₁ v₂ : ℕ) :
    ComputableInPolyTime (matchRoleAtomB v₁ v₂) encBits (encOption encNat) := by
  unfold matchRoleAtomB
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp poly_atomPredBits)
      (ComputableInPolyTime.const (encNat 2)))
    (ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp poly_atomBody)
      (ComputableInPolyTime.const (encList encTerm [.var v₁, .var v₂])))
  have hval := (ComputableInPolyTime.optionSome encNat).comp
    (poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp poly_atomPredBits))
  have hnone := ComputableInPolyTime.const (encIn := encBits) (encOut := encOption encNat) none
  exact ComputableInPolyTime.ite poly_atomTagCheck
    (ComputableInPolyTime.ite hcond hval hnone) hnone

theorem poly_matchNomLAtomB :
    ComputableInPolyTime matchNomLAtomB encBits (encOption (encPair encNat encNat)) := by
  have hhd := poly_atomTagCheck
  have hbody := poly_atomBody
  have hpred := poly_atomPredBits
  have hargs := ComputableInPolyTime.dropFrame.comp hbody
  have hne := ComputableInPolyTime.ite
    (ComputableInPolyTime.beq hargs (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const (encOut := encBool) false)
    (ComputableInPolyTime.const (encOut := encBool) true)
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp hpred)
        (ComputableInPolyTime.const (encNat 1))) hne)
    (ComputableInPolyTime.beq (ComputableInPolyTime.dropFrame.comp hargs)
      (ComputableInPolyTime.const []))
  have ht := ComputableInPolyTime.unframe.comp hargs
  have ht1 := ComputableInPolyTime.beq
    (ComputableInPolyTime.bitsTakeWithInput ht (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const [true])
  have hval := (ComputableInPolyTime.optionSome (encPair encNat encNat)).comp
    ((poly_bitsToNat.comp
      (ComputableInPolyTime.bitsDropWithInput ht (ComputableInPolyTime.const 1))).prod
      (poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp hpred)))
  have hnone := ComputableInPolyTime.const (encIn := encBits)
    (encOut := encOption (encPair encNat encNat)) none
  have hall := ComputableInPolyTime.ite hhd
    (ComputableInPolyTime.ite hcond (ComputableInPolyTime.ite ht1 hval hnone) hnone) hnone
  exact hall.of_enc_eq fun fb => by
    congr 1
    unfold matchNomLAtomB
    dsimp only [Function.comp_apply]
    have hbool : ∀ l : List Bool,
        (!l.isEmpty) = (if (l == []) = true then false else true) := by
      intro l; cases l <;> rfl
    rw [hbool]

theorem poly_matchNomREqB :
    ComputableInPolyTime matchNomREqB encBits (encOption encNat) := by
  unfold matchNomREqB
  have hhd := ComputableInPolyTime.beq
    (ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 4)) (ComputableInPolyTime.const [false, false, true, true])
  have hbody := ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const 4)
  have ht2 := ComputableInPolyTime.dropFrame.comp hbody
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.beq (ComputableInPolyTime.unframe.comp hbody)
      (ComputableInPolyTime.const (encTerm (.var 0))))
    (ComputableInPolyTime.beq
      (ComputableInPolyTime.bitsTakeWithInput ht2 (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const [true]))
  have hval := (ComputableInPolyTime.optionSome encNat).comp
    (poly_bitsToNat.comp
      (ComputableInPolyTime.bitsDropWithInput ht2 (ComputableInPolyTime.const 1)))
  have hnone := ComputableInPolyTime.const (encIn := encBits) (encOut := encOption encNat) none
  exact ComputableInPolyTime.ite hhd (ComputableInPolyTime.ite hcond hval hnone) hnone

private theorem nat_bits_len_le {k n : ℕ} (hn : n < 2 ^ k) : n.bits.length ≤ k := by
  induction k generalizing n with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0; simp
  | succ k ih =>
    cases n using Nat.binaryRec with
    | zero => simp
    | bit b m =>
      by_cases h0 : m = 0 ∧ b = false
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · have hbits : (Nat.bit b m).bits = b :: m.bits := by
          cases b with
          | false => simpa [Nat.bit] using Nat.bit0_bits m (fun h' => h0 ⟨h', rfl⟩)
          | true => simp [Nat.bit]
        have hm : m < 2 ^ k := by rw [pow_succ'] at hn; cases b <;> simp [Nat.bit] at hn <;> omega
        rw [hbits, List.length_cons]; have := ih hm; omega

private theorem bitsToNat_encLen_le (bs : List Bool) :
    (encNat (bitsToNat bs)).length ≤ bs.length := by
  have hlt : bitsToNat bs < 2 ^ bs.length := by
    induction bs with
    | nil => simp [bitsToNat_def]
    | cons b tl ih =>
      have hcons : bitsToNat (b :: tl) = 2 * bitsToNat tl + if b then 1 else 0 := by
        dsimp only [bitsToNat_def]
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]; omega
      rw [hcons, List.length_cons, pow_succ']; cases b <;> simp <;> omega
  simpa [encNat_apply] using nat_bits_len_le hlt

theorem poly_parseBigAndConceptsB :
    ComputableInPolyTime parseBigAndConceptsB encBits (encOption (encList encNat)) := by
  let eSt := encPair (encOption (encList encNat)) encBits
  have hstep : ComputableInPolyTime parseBigAndStep eSt eSt := by
    have h1 := ComputableInPolyTime.fst (encOption (encList encNat)) encBits
    have h2 := ComputableInPolyTime.snd (encOption (encList encNat)) encBits
    have hisSome := ComputableInPolyTime.optionIsSome h1
    have hacc := ComputableInPolyTime.optionGetDWithInput h1 (ComputableInPolyTime.const [])
    have hemp := ComputableInPolyTime.beq h2 (ComputableInPolyTime.const [])
    have htop := ComputableInPolyTime.beq h2
      (ComputableInPolyTime.const [false, false, false, false])
    have hand := ComputableInPolyTime.beq
      (ComputableInPolyTime.bitsTakeWithInput h2 (ComputableInPolyTime.const 4))
      (ComputableInPolyTime.const [false, true, false, true])
    have hbody := ComputableInPolyTime.bitsDropWithInput h2 (ComputableInPolyTime.const 4)
    have hmc := (poly_matchConceptAtomB 0).comp (ComputableInPolyTime.unframe.comp hbody)
    have hmcSome := ComputableInPolyTime.optionIsSome hmc
    have hc := ComputableInPolyTime.optionGetDWithInput hmc
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hcons := (ComputableInPolyTime.optionSome (encList encNat)).comp
      ((ComputableInPolyTime.cons encNat).comp (hc.prod hacc))
    have hrest := ComputableInPolyTime.dropFrame.comp hbody
    have hnone := ComputableInPolyTime.const (encIn := eSt) (encOut := eSt) (none, [])
    have hdone := h1.prod (ComputableInPolyTime.const (encIn := eSt) (encOut := encBits) [])
    have hbranch := ComputableInPolyTime.ite hmcSome (hcons.prod hrest) hnone
    have hall := ComputableInPolyTime.ite hisSome
      (ComputableInPolyTime.ite hemp hdone
        (ComputableInPolyTime.ite htop hdone
          (ComputableInPolyTime.ite hand hbranch hnone))) hnone
    exact hall.of_enc_eq fun st => by
      congr 1; rcases st with ⟨o, rem⟩
      cases o with
      | none => simp [parseBigAndStep]
      | some acc =>
        simp only [parseBigAndStep, Option.isSome_some, ↓reduceIte]
        cases rem with
        | nil => simp
        | cons b tl =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            beq_iff_eq, List.cons_ne_nil, Function.comp_apply]
          split_ifs with h1 h2 h3
          · rfl
          · cases hmc' : matchConceptAtomB 0 (unframe ((b :: tl).drop 4)) with
            | none => rw [hmc'] at h3; simp at h3
            | some c => simp
          · cases hmc' : matchConceptAtomB 0 (unframe ((b :: tl).drop 4)) with
            | none => rfl
            | some c => rw [hmc'] at h3; simp at h3
          · rfl
  have hinit : ComputableInPolyTime
      (fun fb : List Bool => (some ([] : List ℕ), fb)) encBits eSt :=
    (ComputableInPolyTime.const (some ([] : List ℕ))).prod ComputableInPolyTime.id'
  have hiter := ComputableInPolyTime.iterate_spec
    (encIn := encBits) (encState := eSt)
    (count := fun fb => fb.length) (init := fun fb => (some [], fb)) (step := parseBigAndStep)
    ComputableInPolyTime.length_bits hinit hstep
    (invariant := fun fb _ st =>
      match st.1 with
      | none => st.2.length = 0
      | some acc => (encList encNat acc).length + st.2.length ≤ fb.length)
    (fun fb => by simp [encList_nil])
    (fun fb _ st _ hinv => by
      rcases st with ⟨o, rem⟩
      dsimp only at hinv ⊢
      cases o with
      | none => simp [parseBigAndStep]
      | some acc =>
        simp only [parseBigAndStep]
        split_ifs with h1 h2 h3
        · simpa using (Nat.le_add_right _ _).trans hinv
        · simpa using (Nat.le_add_right _ _).trans hinv
        · cases hm : matchConceptAtomB 0 (unframe (rem.drop 4)) with
          | none => simp
          | some c =>
            simp only [encList_cons, List.length_append, length_frame]
            simp only [matchConceptAtomB] at hm
            split_ifs at hm
            injection hm with hc; subst hc
            have h1 := bitsToNat_encLen_le
              (unframe (unframe ((unframe (rem.drop 4)).drop 4)))
            have h2 := unframe_dropFrame_len (unframe ((unframe (rem.drop 4)).drop 4))
            have h3' := unframe_dropFrame_len ((unframe (rem.drop 4)).drop 4)
            have h4 := unframe_dropFrame_len (rem.drop 4)
            have h5 : ((unframe (rem.drop 4)).drop 4).length ≤
                (unframe (rem.drop 4)).length := by simp [List.length_drop]
            have h6 : (rem.drop 4).length + 4 ≤ rem.length := by
              have hrem : 4 ≤ rem.length := by
                have := congrArg List.length (beq_iff_eq.mp h3); simp at this; omega
              simp [List.length_drop]; omega
            omega
        · simp)
    (size := fun fb => 2 * fb.length + 10)
    (by refine ⟨fun N => 2 * N + 10, by fun_prop, fun fb => by simp⟩)
    (fun fb _ st _ hinv => by
      rcases st with ⟨o, rem⟩
      dsimp only at hinv
      simp only [eSt, length_encPair, encBits_apply]
      cases o with
      | none =>
        simp only [encOption_none, List.length_nil]
        omega
      | some acc =>
        simp only [encOption_some, List.length_cons]
        omega)
  have h1 := (ComputableInPolyTime.fst (encOption (encList encNat)) encBits).comp hiter.1
  exact ComputableInPolyTime.optionMapWithInput (f := fun _ l => l.reverse) h1
    ((ComputableInPolyTime.listReverse encNat).comp
      (ComputableInPolyTime.snd encBits (encList encNat)))

/-! ### Modular Bit-Level `parseSROIQFormulaB` -/

/-- Branch `.all 0 (.or lhs rhs)` of `parseSROIQFormulaB`. -/
@[expose]
def parseSROIQBranch2aB (lhs rhs : List Bool) : Option ParsedSROIQItem :=
  if lhs.take 4 == [false, true, false, false] then
    let lbody := lhs.drop 4
    if rhs.take 4 == [false, true, true, true] && unframe (rhs.drop 4) == encNat 1 then
      let exb := dropFrame (rhs.drop 4)
      if exb.take 4 == [false, true, false, true] then
        let exbd := exb.drop 4
        match matchConceptAtomB 0 lbody,
            matchRoleAtomB 0 1 (unframe exbd),
            matchConceptAtomB 1 (dropFrame exbd) with
        | some c, some r, some d => some (.ax (.exR c r d))
        | _, _, _ => none
      else none
    else if rhs.take 4 == [false, false, true, true] then
      match matchConceptAtomB 0 lbody, matchNomREqB rhs with
      | some c, some a => some (.ax (.nomR c a))
      | _, _ => none
    else if rhs == [false, false, false, true] then
      (parseBigAndConceptsB lbody).map fun cs => .ax (.conj cs none)
    else
      match matchConceptAtomB 0 rhs, parseBigAndConceptsB lbody with
      | some d, some cs => some (.ax (.conj cs (some d)))
      | _, _ => none
  else none

/-- Branch `.all 0 (.all 1 (.or lhs rhs))` of `parseSROIQFormulaB`. -/
@[expose]
def parseSROIQBranch2b1B (lhs rhs : List Bool) : Option ParsedSROIQItem :=
  if lhs.take 4 == [false, true, false, false] then
    let lbody := lhs.drop 4
    if lbody.take 4 == [false, true, false, true] then
      let lbd := lbody.drop 4
      match matchRoleAtomB 0 1 (unframe lbd),
          matchConceptAtomB 1 (dropFrame lbd),
          matchConceptAtomB 0 rhs with
      | some r, some c, some d => some (.ax (.exL r c d))
      | _, _, _ => none
    else
      match matchRoleAtomB 0 1 lbody, matchRoleAtomB 0 1 rhs with
      | some r, some s => some (.ax (.roleSub r s))
      | _, _ =>
        match matchRoleAtomB 0 1 lbody, matchRoleAtomB 1 0 rhs with
        | some r, some s => if s == invRole r then some (.inv r) else none
        | _, _ => none
  else none

/-- Branch `.all 0 (.all 1 (.all 2 sub3))` of `parseSROIQFormulaB`. -/
@[expose]
def parseSROIQBranch2b2B (sub3 : List Bool) : Option ParsedSROIQItem :=
  if sub3.take 4 == [false, true, true, false] then
    let s3d := sub3.drop 4
    let lhs3 := unframe s3d
    let rhs3 := dropFrame s3d
    if lhs3.take 4 == [false, true, false, false] then
      let lbody3 := lhs3.drop 4
      if lbody3.take 4 == [false, true, false, true] then
        let l3d := lbody3.drop 4
        let a1 := unframe l3d
        let r1 := dropFrame l3d
        if rhs3 == [false, false, true, true] ++
            encPair encTerm encTerm (.var 1, .var 2) then
          if r1.take 4 == [false, true, false, true] then
            let r1d := r1.drop 4
            let a2 := unframe r1d
            let r2 := dropFrame r1d
            if r2.take 4 == [false, true, false, true] then
              let r2d := r2.drop 4
              let a3 := unframe r2d
              let r3 := dropFrame r2d
              if r3.take 4 == [false, true, false, true] then
                let r3d := r3.drop 4
                let a4 := unframe r3d
                let a5 := dropFrame r3d
                match matchConceptAtomB 0 a1, matchRoleAtomB 0 1 a2,
                    matchConceptAtomB 1 a3, matchRoleAtomB 0 2 a4,
                    matchConceptAtomB 2 a5 with
                | some c, some r, some d, some r', some d' =>
                  if r' == r && d' == d then some (.ax (.func c r d)) else none
                | _, _, _, _, _ => none
              else none
            else none
          else none
        else
          match matchRoleAtomB 0 1 a1, matchRoleAtomB 1 2 r1,
              matchRoleAtomB 0 2 rhs3 with
          | some r₁, some r₂, some s => some (.chain (r₁, r₂, s))
          | _, _, _ => none
      else none
    else none
  else none

/-- Bit-level poly-time parser matching `parseSROIQFormula`. -/
@[expose]
def parseSROIQFormulaB (fb : List Bool) : Option ParsedSROIQItem :=
  let hd4 := fb.take 4
  let body := fb.drop 4
  if hd4 == [false, false, true, false] then
    (matchNomLAtomB fb).map fun p => .ax (.nomL p.1 p.2)
  else if hd4 == [true, false, false, false] && unframe body == encNat 0 then
    let sub := dropFrame body
    let shd := sub.take 4
    let sbody := sub.drop 4
    if shd == [false, true, true, false] then
      parseSROIQBranch2aB (unframe sbody) (dropFrame sbody)
    else if shd == [true, false, false, false] && unframe sbody == encNat 1 then
      let sub2 := dropFrame sbody
      let s2hd := sub2.take 4
      let s2body := sub2.drop 4
      if s2hd == [false, true, true, false] then
        parseSROIQBranch2b1B (unframe s2body) (dropFrame s2body)
      else if s2hd == [true, false, false, false] && unframe s2body == encNat 2 then
        parseSROIQBranch2b2B (dropFrame s2body)
      else none
    else none
  else none

private theorem parseSROIQBranch2aB_not_ex_eq (lbody : FOFormula) (w : ℕ) (exb : FOFormula) :
    parseSROIQBranch2aB (encFOFormula (.not lbody)) (encFOFormula (.ex w exb)) =
      parseSROIQFormula (.all 0 (.or (.not lbody) (.ex w exb))) := by
  have hnot : encFOFormula (.not lbody) =
      false :: true :: false :: false :: encFOFormula lbody := rfl
  have hex : encFOFormula (.ex w exb) =
      false :: true :: true :: true :: (frame (encNat w) ++ encFOFormula exb) := rfl
  simp only [parseSROIQBranch2aB, hnot, hex, List.take_succ_cons, List.take_zero,
    beq_self_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
    unframe_frame_append, dropFrame_frame_append, Bool.true_and]
  by_cases hw : w = 1
  · subst hw
    simp only [beq_self_eq_true, ↓reduceIte]
    cases exb with
    | and e1 e2 =>
      have ha : encFOFormula (.and e1 e2) =
          false :: true :: false :: true ::
            (frame (encFOFormula e1) ++ encFOFormula e2) := rfl
      simp only [ha, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        unframe_frame_append, dropFrame_frame_append, beq_self_eq_true, ↓reduceIte]
      apply option_eq_of_iff; intro it
      constructor
      · intro h
        cases h1 : matchConceptAtomB 0 (encFOFormula lbody) with
        | none => rw [h1] at h; cases h
        | some c =>
          cases h2 : matchRoleAtomB 0 1 (encFOFormula e1) with
          | none => rw [h1, h2] at h; cases h
          | some r =>
            cases h3 : matchConceptAtomB 1 (encFOFormula e2) with
            | none => rw [h1, h2, h3] at h; cases h
            | some d =>
              rw [h1, h2, h3] at h; cases h
              rw [(matchConceptAtomB_eq_some 0 _ _).mp h1, (matchRoleAtomB_eq_some 0 1 _ _).mp h2,
                  (matchConceptAtomB_eq_some 1 _ _).mp h3]
              rfl
      · intro h
        generalize hφ : FOFormula.all 0 (.or (.not lbody) (.ex 1 (.and e1 e2))) = φ at h
        rw [parseSROIQFormula_unfold] at h
        split at h <;> try (exfalso; simp_all; done)
        rename_i c r d
        injection hφ with _ h1; injection h1 with h2 h3
        injection h2 with h2'; injection h3 with _ h3'; injection h3' with h4 h5
        subst h2' h4 h5; cases h
        rw [(matchConceptAtomB_eq_some 0 _ c).mpr rfl, (matchRoleAtomB_eq_some 0 1 _ r).mpr rfl,
            (matchConceptAtomB_eq_some 1 _ d).mpr rfl]
    | _ => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2, serializeFO_eq3,
      serializeFO_eq4, serializeFO_eq5, serializeFO_eq7, serializeFO_eq8,
      serializeFO_eq9,
      parseSROIQFormula_eq11]
  · have hne : (encNat w == encNat 1) = false :=
      beq_false_of_ne fun h => hw (encNat.injective h)
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmc : matchConceptAtomB 0 (encFOFormula (.ex w exb)) = none := by
      cases h : matchConceptAtomB 0 (encFOFormula (.ex w exb)) with
      | none => rfl
      | some c => exact absurd ((matchConceptAtomB_eq_some 0 _ c).mp h) (by simp)
    have hne1 : ([false, true, true, true] == [false, false, true, true]) = false := rfl
    have hne2 : (false :: true :: true :: true :: (frame (encNat w) ++ encFOFormula exb) ==
        [false, false, false, true]) = false := by simp
    simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    rw [← hex, hmc]
    apply option_eq_of_iff; intro it
    constructor
    · intro h; cases h
    · intro h
      generalize hφ : FOFormula.all 0 (.or (.not lbody) (.ex w exb)) = φ at h
      rw [parseSROIQFormula_unfold] at h
      split at h <;> simp_all

private theorem parseSROIQBranch2aB_not_atom_eq (lbody : FOFormula) (a : Atom) :
    parseSROIQBranch2aB (encFOFormula (.not lbody)) (encFOFormula (.atom a)) =
      parseSROIQFormula (.all 0 (.or (.not lbody) (.atom a))) := by
  have hnot : encFOFormula (.not lbody) =
      false :: true :: false :: false :: encFOFormula lbody := rfl
  have hat : encFOFormula (.atom a) =
      false :: false :: true :: false :: encAtom a := rfl
  have hne1 : ([false, false, true, false] == [false, true, true, true]) = false := rfl
  have hne2 : ([false, false, true, false] == [false, false, true, true]) = false := rfl
  have hne3 : (false :: false :: true :: false :: encAtom a ==
      [false, false, false, true]) = false := by simp
  simp only [parseSROIQBranch2aB, hnot, hat, List.take_succ_cons, List.take_zero,
    beq_self_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
    hne1, hne2, hne3, Bool.false_and, Bool.false_eq_true]
  rw [← hat, parseBigAndConceptsB_eq]
  rcases a with ⟨⟨d, ar⟩, args⟩
  by_cases hda : ar = 1 ∧ args = [.var 0]
  · rcases hda with ⟨rfl, rfl⟩
    rw [(matchConceptAtomB_eq_some 0 _ d).mpr rfl]
    cases h : parseBigAndConcepts lbody <;> simp [parseSROIQFormula_eq4, h]
  · have hmc : matchConceptAtomB 0 (encFOFormula (.atom ⟨⟨d, ar⟩, args⟩)) = none := by
      cases h : matchConceptAtomB 0 (encFOFormula (.atom ⟨⟨d, ar⟩, args⟩)) with
      | none => rfl
      | some d' =>
        have heq := (matchConceptAtomB_eq_some 0 _ d').mp h
        injection heq with ha'; injection ha' with hp hargs; injection hp with _ har
        exact absurd ⟨har, hargs⟩ hda
    rw [hmc]
    trans none
    · cases parseBigAndConcepts lbody <;> rfl
    · symm
      clear hat hnot hne1 hne2 hne3 hmc
      generalize hφ : FOFormula.all 0 (.or (.not lbody) (.atom ⟨⟨d, ar⟩, args⟩)) = φ
      rw [parseSROIQFormula_unfold]
      split <;> try rfl
      all_goals exfalso; simp_all

private theorem parseSROIQBranch2aB_eq (lhs rhs : FOFormula) :
    parseSROIQBranch2aB (encFOFormula lhs) (encFOFormula rhs) =
      parseSROIQFormula (.all 0 (.or lhs rhs)) := by
  cases lhs with
  | not lbody =>
    cases rhs with
    | ex w exb => exact parseSROIQBranch2aB_not_ex_eq lbody w exb
    | atom a => exact parseSROIQBranch2aB_not_atom_eq lbody a
    | eq t1 t2 =>
      have hnot : encFOFormula (.not lbody) =
          false :: true :: false :: false :: encFOFormula lbody := rfl
      have heq : encFOFormula (.eq t1 t2) =
          false :: false :: true :: true :: encPair encTerm encTerm (t1, t2) := rfl
      have hne1 : ([false, false, true, true] == [false, true, true, true]) = false := rfl
      simp only [parseSROIQBranch2aB, hnot, heq, List.take_succ_cons, List.take_zero,
        beq_self_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
        hne1, Bool.false_and, Bool.false_eq_true]
      rw [← heq]
      apply option_eq_of_iff; intro it
      constructor
      · intro h
        cases h1 : matchConceptAtomB 0 (encFOFormula lbody) with
        | none => rw [h1] at h; cases h
        | some c =>
          cases h2 : matchNomREqB (encFOFormula (.eq t1 t2)) with
          | none => rw [h1, h2] at h; cases h
          | some a =>
            rw [h1, h2] at h; cases h
            have ht := (matchNomREqB_eq_some (.eq t1 t2) a).mp h2
            injection ht with ht1 ht2; subst ht1 ht2
            rw [(matchConceptAtomB_eq_some 0 _ c).mp h1]; rfl
      · intro h
        clear heq hnot
        generalize hφ : FOFormula.all 0 (.or (.not lbody) (.eq t1 t2)) = φ at h
        rw [parseSROIQFormula_unfold] at h
        split at h <;> try (exfalso; simp_all; done)
        rename_i c a
        injection hφ with _ h1; injection h1 with h2 h3
        injection h2 with h2'; injection h3 with ht1 ht2
        subst h2' ht1 ht2; cases h
        rw [(matchConceptAtomB_eq_some 0 _ c).mpr rfl, (matchNomREqB_eq_some _ a).mpr rfl]
    | bot =>
      have hnot : encFOFormula (.not lbody) =
          false :: true :: false :: false :: encFOFormula lbody := rfl
      have hbot : encFOFormula .bot = [false, false, false, true] := rfl
      have hne1 : ([false, false, false, true] == [false, true, true, true]) = false := rfl
      have hne2 : ([false, false, false, true] == [false, false, true, true]) = false := rfl
      simp only [parseSROIQBranch2aB, hnot, hbot, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, hne1, hne2, Bool.false_and,
        Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, parseBigAndConceptsB_eq]
      simp [parseSROIQFormula_eq5]
    | top | not _ | and _ _ | or _ _ | all _ _ =>
      simp [parseSROIQBranch2aB, encFOFormula_def, mkEnc_def, serializeFO_eq1,
        serializeFO_eq5, serializeFO_eq6, serializeFO_eq7,
        serializeFO_eq9, matchConceptAtomB,
          parseSROIQFormula_eq11]
  | _ =>
    simp [parseSROIQBranch2aB, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      serializeFO_eq3, serializeFO_eq4, serializeFO_eq6, serializeFO_eq7,
      serializeFO_eq8, serializeFO_eq9,
      parseSROIQFormula_eq11]

private theorem parseSROIQBranch2b1B_eq (lhs rhs : FOFormula) :
    parseSROIQBranch2b1B (encFOFormula lhs) (encFOFormula rhs) =
      parseSROIQFormula (.all 0 (.all 1 (.or lhs rhs))) := by
  cases lhs with
  | not lbody =>
    have hnot : encFOFormula (.not lbody) =
        false :: true :: false :: false :: encFOFormula lbody := rfl
    simp only [parseSROIQBranch2b1B, hnot, List.take_succ_cons, List.take_zero, beq_self_eq_true,
      ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    by_cases hand : ∃ e1 e2, lbody = .and e1 e2
    · obtain ⟨e1, e2, rfl⟩ := hand
      have ha : encFOFormula (.and e1 e2) =
          false :: true :: false :: true ::
            (frame (encFOFormula e1) ++ encFOFormula e2) := rfl
      simp only [ha, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        unframe_frame_append, dropFrame_frame_append, beq_self_eq_true, ↓reduceIte]
      apply option_eq_of_iff; intro it
      constructor
      · intro h
        cases h1 : matchRoleAtomB 0 1 (encFOFormula e1) with
        | none => rw [h1] at h; cases h
        | some r =>
          cases h2 : matchConceptAtomB 1 (encFOFormula e2) with
          | none => rw [h1, h2] at h; cases h
          | some c =>
            cases h3 : matchConceptAtomB 0 (encFOFormula rhs) with
            | none => rw [h1, h2, h3] at h; cases h
            | some d =>
              rw [h1, h2, h3] at h; cases h
              rw [(matchRoleAtomB_eq_some 0 1 _ r).mp h1, (matchConceptAtomB_eq_some 1 _ c).mp h2,
                  (matchConceptAtomB_eq_some 0 _ d).mp h3]
              rfl
      · intro h
        clear ha hnot
        generalize hφ : FOFormula.all 0 (.all 1 (.or (.not (.and e1 e2)) rhs)) = φ at h
        rw [parseSROIQFormula_unfold] at h
        split at h <;> try (exfalso; simp_all; done)
        rename_i r c d
        injection hφ with _ h1; injection h1 with _ h2; injection h2 with h3 h4
        injection h3 with h3'; injection h3' with h5 h6
        subst h5 h6 h4; cases h
        rw [(matchRoleAtomB_eq_some 0 1 _ r).mpr rfl, (matchConceptAtomB_eq_some 1 _ c).mpr rfl,
            (matchConceptAtomB_eq_some 0 _ d).mpr rfl]
    · have hne : ((encFOFormula lbody).take 4 == [false, true, false, true]) = false := by
        cases lbody with
        | and e1 e2 => exact absurd ⟨e1, e2, rfl⟩ hand
        | _ => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2, serializeFO_eq3,
          serializeFO_eq4, serializeFO_eq5, serializeFO_eq7, serializeFO_eq8,
          serializeFO_eq9]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply option_eq_of_iff; intro it
      constructor
      · intro h
        cases h1 : matchRoleAtomB 0 1 (encFOFormula lbody) with
        | none => rw [h1] at h; cases h
        | some r =>
          have he1 := (matchRoleAtomB_eq_some 0 1 _ r).mp h1
          cases h2 : matchRoleAtomB 0 1 (encFOFormula rhs) with
          | some s =>
            rw [h1, h2] at h; cases h
            rw [he1, (matchRoleAtomB_eq_some 0 1 _ s).mp h2]; rfl
          | none =>
            cases h3 : matchRoleAtomB 1 0 (encFOFormula rhs) with
            | none => rw [h1, h2, h3] at h; cases h
            | some s =>
              rw [h1, h2, h3] at h
              rw [he1, (matchRoleAtomB_eq_some 1 0 _ s).mp h3]
              exact h
      · intro h
        clear hne hnot
        generalize hφ : FOFormula.all 0 (.all 1 (.or (.not lbody) rhs)) = φ at h
        rw [parseSROIQFormula_unfold] at h
        split at h <;> try (exfalso; simp_all; done)
        · rename_i r s
          injection hφ with _ h1; injection h1 with _ h2; injection h2 with h3 h4
          injection h3 with h3'; subst h3' h4; cases h
          rw [(matchRoleAtomB_eq_some 0 1 _ r).mpr rfl, (matchRoleAtomB_eq_some 0 1 _ s).mpr rfl]
        · rename_i r s
          injection hφ with _ h1; injection h1 with _ h2; injection h2 with h3 h4
          injection h3 with h3'; subst h3' h4
          have h2' : matchRoleAtomB 0 1
              (encFOFormula (.atom ⟨⟨s, 2⟩, [.var 1, .var 0]⟩)) = none := by
            cases hc : matchRoleAtomB 0 1
                (encFOFormula (.atom ⟨⟨s, 2⟩, [.var 1, .var 0]⟩)) with
            | none => rfl
            | some s' => exact absurd ((matchRoleAtomB_eq_some 0 1 _ s').mp hc) (by simp)
          rw [(matchRoleAtomB_eq_some 0 1 _ r).mpr rfl, h2',
              (matchRoleAtomB_eq_some 1 0 _ s).mpr rfl]
          exact h
  | _ =>
    simp [parseSROIQBranch2b1B, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
      serializeFO_eq3, serializeFO_eq4, serializeFO_eq6, serializeFO_eq7,
      serializeFO_eq8, serializeFO_eq9,
      parseSROIQFormula_eq11]

private theorem parseSROIQFormula_all3_eq12_none {b : FOFormula}
    (hb : ∀ c r d r' d', b ≠ .and (.atom ⟨⟨c, 1⟩, [.var 0]⟩)
      (.and (.atom ⟨⟨r, 2⟩, [.var 0, .var 1]⟩)
        (.and (.atom ⟨⟨d, 1⟩, [.var 1]⟩)
          (.and (.atom ⟨⟨r', 2⟩, [.var 0, .var 2]⟩)
            (.atom ⟨⟨d', 1⟩, [.var 2]⟩))))) :
    parseSROIQFormula (.all 0 (.all 1 (.all 2 (.or (.not b) (.eq (.var 1) (.var 2)))))) = none := by
  apply option_eq_of_iff; intro it
  constructor
  · intro h
    generalize hφ : FOFormula.all 0 (.all 1 (.all 2 (.or (.not b) (.eq (.var 1) (.var 2))))) =
      φ at h
    rw [parseSROIQFormula_unfold] at h
    split at h <;> simp_all
  · intro h; cases h

private theorem parseSROIQBranch2b2B_eq (sub3 : FOFormula) :
    parseSROIQBranch2b2B (encFOFormula sub3) =
      parseSROIQFormula (.all 0 (.all 1 (.all 2 sub3))) := by
  cases sub3 with
  | or lhs3 rhs3 =>
    have hor : encFOFormula (.or lhs3 rhs3) =
        false :: true :: true :: false ::
          (frame (encFOFormula lhs3) ++ encFOFormula rhs3) := rfl
    simp only [parseSROIQBranch2b2B, hor, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, unframe_frame_append, dropFrame_frame_append,
      beq_self_eq_true, ↓reduceIte]
    cases lhs3 with
    | not lbody3 =>
      have hnot : encFOFormula (.not lbody3) =
          false :: true :: false :: false :: encFOFormula lbody3 := rfl
      simp only [hnot, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, beq_self_eq_true, ↓reduceIte]
      cases lbody3 with
      | and a1 r1 =>
        have ha1 : encFOFormula (.and a1 r1) =
            false :: true :: false :: true ::
              (frame (encFOFormula a1) ++ encFOFormula r1) := rfl
        simp only [ha1, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, unframe_frame_append, dropFrame_frame_append, beq_self_eq_true,
          ↓reduceIte]
        by_cases heq12 : rhs3 = .eq (.var 1) (.var 2)
        · subst heq12
          have hrhs : encFOFormula (.eq (.var 1) (.var 2)) =
              [false, false, true, true] ++ encPair encTerm encTerm (.var 1, .var 2) := rfl
          simp only [hrhs, beq_self_eq_true, ↓reduceIte]
          cases r1 with
          | and a2 r2 =>
            have ha2 : encFOFormula (.and a2 r2) =
                false :: true :: false :: true ::
                  (frame (encFOFormula a2) ++ encFOFormula r2) := rfl
            simp only [ha2, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
              List.drop_zero, unframe_frame_append, dropFrame_frame_append, beq_self_eq_true,
              ↓reduceIte]
            cases r2 with
            | and a3 r3 =>
              have ha3 : encFOFormula (.and a3 r3) =
                  false :: true :: false :: true ::
                    (frame (encFOFormula a3) ++ encFOFormula r3) := rfl
              simp only [ha3, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                List.drop_zero, unframe_frame_append, dropFrame_frame_append, beq_self_eq_true,
                ↓reduceIte]
              cases r3 with
              | and a4 a5 =>
                have ha4 : encFOFormula (.and a4 a5) =
                    false :: true :: false :: true ::
                      (frame (encFOFormula a4) ++ encFOFormula a5) := rfl
                simp only [ha4, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
                  List.drop_zero, unframe_frame_append, dropFrame_frame_append,
                  beq_self_eq_true, ↓reduceIte]
                apply option_eq_of_iff; intro it
                constructor
                · intro h
                  cases h1 : matchConceptAtomB 0 (encFOFormula a1) with
                  | none => rw [h1] at h; cases h
                  | some c =>
                    cases h2 : matchRoleAtomB 0 1 (encFOFormula a2) with
                    | none => rw [h1, h2] at h; cases h
                    | some r =>
                      cases h3 : matchConceptAtomB 1 (encFOFormula a3) with
                      | none => rw [h1, h2, h3] at h; cases h
                      | some d =>
                        cases h4 : matchRoleAtomB 0 2 (encFOFormula a4) with
                        | none => rw [h1, h2, h3, h4] at h; cases h
                        | some r' =>
                          cases h5 : matchConceptAtomB 2 (encFOFormula a5) with
                          | none => rw [h1, h2, h3, h4, h5] at h; cases h
                          | some d' =>
                            rw [h1, h2, h3, h4, h5] at h
                            rw [(matchConceptAtomB_eq_some 0 _ c).mp h1,
                                (matchRoleAtomB_eq_some 0 1 _ r).mp h2,
                                (matchConceptAtomB_eq_some 1 _ d).mp h3,
                                (matchRoleAtomB_eq_some 0 2 _ r').mp h4,
                                (matchConceptAtomB_eq_some 2 _ d').mp h5]
                            exact h
                · intro h
                  clear ha4 ha3 ha2 hrhs ha1 hnot hor
                  generalize hφ : FOFormula.all 0 (.all 1 (.all 2 (.or (.not (.and a1
                    (.and a2 (.and a3 (.and a4 a5))))) (.eq (.var 1) (.var 2))))) = φ at h
                  rw [parseSROIQFormula_unfold] at h
                  split at h <;> try (exfalso; simp_all; done)
                  rename_i c r d r' d'
                  injection hφ with _ h1; injection h1 with _ h2; injection h2 with _ h3
                  injection h3 with h4 _; injection h4 with h4'
                  injection h4' with p1 p2; injection p2 with p2' p3
                  injection p3 with p3' p4; injection p4 with p4' p5
                  subst p1 p2' p3' p4' p5
                  rw [(matchConceptAtomB_eq_some 0 _ c).mpr rfl,
                      (matchRoleAtomB_eq_some 0 1 _ r).mpr rfl,
                      (matchConceptAtomB_eq_some 1 _ d).mpr rfl,
                      (matchRoleAtomB_eq_some 0 2 _ r').mpr rfl,
                      (matchConceptAtomB_eq_some 2 _ d').mpr rfl]
                  exact h
              | _ =>
                change none = _
                exact (parseSROIQFormula_all3_eq12_none (by simp)).symm
            | _ =>
              change none = _
              exact (parseSROIQFormula_all3_eq12_none (by simp)).symm
          | _ =>
            change none = _
            exact (parseSROIQFormula_all3_eq12_none (by simp)).symm
        · have hne : encFOFormula rhs3 ≠
              [false, false, true, true] ++ encPair encTerm encTerm (.var 1, .var 2) :=
            fun h => heq12 (encFOFormula.injective h)
          simp only [beq_iff_eq, hne, ↓reduceIte]
          apply option_eq_of_iff; intro it
          constructor
          · intro h
            cases h1 : matchRoleAtomB 0 1 (encFOFormula a1) with
            | none => rw [h1] at h; cases h
            | some r₁ =>
              cases h2 : matchRoleAtomB 1 2 (encFOFormula r1) with
              | none => rw [h1, h2] at h; cases h
              | some r₂ =>
                cases h3 : matchRoleAtomB 0 2 (encFOFormula rhs3) with
                | none => rw [h1, h2, h3] at h; cases h
                | some s =>
                  rw [h1, h2, h3] at h; cases h
                  rw [(matchRoleAtomB_eq_some 0 1 _ r₁).mp h1,
                      (matchRoleAtomB_eq_some 1 2 _ r₂).mp h2,
                      (matchRoleAtomB_eq_some 0 2 _ s).mp h3]
                  rfl
          · intro h
            clear ha1 hnot hor hne
            generalize hφ : FOFormula.all 0 (.all 1 (.all 2 (.or (.not (.and a1 r1)) rhs3))) =
              φ at h
            rw [parseSROIQFormula_unfold] at h
            split at h <;> try (exfalso; simp_all; done)
            rename_i r₁ r₂ s
            injection hφ with _ h1; injection h1 with _ h2; injection h2 with _ h3
            injection h3 with h4 h5; injection h4 with h4'; injection h4' with p1 p2
            subst p1 p2 h5; cases h
            rw [(matchRoleAtomB_eq_some 0 1 _ r₁).mpr rfl,
                (matchRoleAtomB_eq_some 1 2 _ r₂).mpr rfl,
                (matchRoleAtomB_eq_some 0 2 _ s).mpr rfl]
      | _ => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2, serializeFO_eq3,
        serializeFO_eq4, serializeFO_eq5, serializeFO_eq7, serializeFO_eq8,
        serializeFO_eq9]; rfl
    | _ => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2, serializeFO_eq3,
      serializeFO_eq4, serializeFO_eq6, serializeFO_eq7, serializeFO_eq8,
      serializeFO_eq9]; rfl
  | _ => simp [parseSROIQBranch2b2B, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
    serializeFO_eq3, serializeFO_eq4, serializeFO_eq5, serializeFO_eq6,
    serializeFO_eq8, serializeFO_eq9]; rfl

theorem parseSROIQFormulaB_eq (φ : FOFormula) :
    parseSROIQFormulaB (encFOFormula φ) = parseSROIQFormula φ := by
  cases φ with
  | atom a =>
    have henc : encFOFormula (.atom a) = false :: false :: true :: false :: encAtom a := rfl
    simp only [parseSROIQFormulaB]
    rw [henc]
    simp only [List.take_succ_cons, List.take_zero, beq_self_eq_true, ↓reduceIte]
    rw [← henc]
    apply option_eq_of_iff; intro it
    constructor
    · intro h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨a', c'⟩, hm, rfl⟩ := h
      have ha := (matchNomLAtomB_eq_some (.atom a) (a', c')).mp hm
      injection ha with ha'; subst ha'; rfl
    · intro h
      rcases a with ⟨⟨c', ar⟩, args⟩
      match ar, args with
      | 1, [.const a'] =>
        simp only [parseSROIQFormula_eq1, Option.some.injEq] at h
        rw [← h, (matchNomLAtomB_eq_some _ (a', c')).mpr rfl]; rfl
      | 0, _ | _ + 2, _ | 1, [] | 1, [.var _] | 1, _ :: _ :: _ =>
        simp [parseSROIQFormula_eq11] at h
  | all v sub =>
    have henc : encFOFormula (.all v sub) =
        true :: false :: false :: false :: (frame (encNat v) ++ encFOFormula sub) := rfl
    have hneAt : ([true, false, false, false] == [false, false, true, false]) = false := rfl
    simp only [parseSROIQFormulaB, henc, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, unframe_frame_append, dropFrame_frame_append,
      hneAt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    match v with
    | k + 1 =>
      have hne : (encNat (k + 1) == encNat 0) = false :=
        beq_false_of_ne fun h => by have := encNat.injective h; omega
      rw [hne]; rfl
    | 0 =>
      simp only [beq_self_eq_true, ↓reduceIte]
      cases sub with
      | or lhs rhs =>
        have hor : encFOFormula (.or lhs rhs) =
            false :: true :: true :: false ::
              (frame (encFOFormula lhs) ++ encFOFormula rhs) := rfl
        simp only [hor, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, unframe_frame_append, dropFrame_frame_append, beq_self_eq_true,
          ↓reduceIte]
        exact parseSROIQBranch2aB_eq lhs rhs
      | all v2 sub2 =>
        have ha2 : encFOFormula (.all v2 sub2) =
            true :: false :: false :: false :: (frame (encNat v2) ++ encFOFormula sub2) := rfl
        have hneOr : ([true, false, false, false] == [false, true, true, false]) = false := rfl
        simp only [ha2, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
          List.drop_zero, unframe_frame_append, dropFrame_frame_append, hneOr,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
        match v2 with
        | 0 =>
          have hne : (encNat 0 == encNat 1) = false :=
            beq_false_of_ne fun h => by have := encNat.injective h; omega
          rw [hne]; rfl
        | k + 2 =>
          have hne : (encNat (k + 2) == encNat 1) = false :=
            beq_false_of_ne fun h => by have := encNat.injective h; omega
          rw [hne]; rfl
        | 1 =>
          simp only [beq_self_eq_true, ↓reduceIte]
          cases sub2 with
          | or lhs2 rhs2 =>
            have hor2 : encFOFormula (.or lhs2 rhs2) =
                false :: true :: true :: false ::
                  (frame (encFOFormula lhs2) ++ encFOFormula rhs2) := rfl
            simp only [hor2, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
              List.drop_zero, unframe_frame_append, dropFrame_frame_append, beq_self_eq_true,
              ↓reduceIte]
            exact parseSROIQBranch2b1B_eq lhs2 rhs2
          | all v3 sub3 =>
            have ha3 : encFOFormula (.all v3 sub3) =
                true :: false :: false :: false ::
                  (frame (encNat v3) ++ encFOFormula sub3) := rfl
            simp only [ha3, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
              List.drop_zero, unframe_frame_append, dropFrame_frame_append, hneOr,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
            match v3 with
            | 0 =>
              have hne : (encNat 0 == encNat 2) = false :=
                beq_false_of_ne fun h => by have := encNat.injective h; omega
              rw [hne]; rfl
            | 1 =>
              have hne : (encNat 1 == encNat 2) = false :=
                beq_false_of_ne fun h => by have := encNat.injective h; omega
              rw [hne]; rfl
            | k + 3 =>
              have hne : (encNat (k + 3) == encNat 2) = false :=
                beq_false_of_ne fun h => by have := encNat.injective h; omega
              rw [hne]; rfl
            | 2 =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact parseSROIQBranch2b2B_eq sub3
          | _ => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
            serializeFO_eq3, serializeFO_eq4, serializeFO_eq5, serializeFO_eq6,
            serializeFO_eq8,
            parseSROIQFormula_eq11]
      | _ => simp [encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2, serializeFO_eq3,
        serializeFO_eq4, serializeFO_eq5, serializeFO_eq6, serializeFO_eq8,
        parseSROIQFormula_eq11]
  | _ => simp [parseSROIQFormulaB, encFOFormula_def, mkEnc_def, serializeFO_eq1, serializeFO_eq2,
    serializeFO_eq4, serializeFO_eq5, serializeFO_eq6, serializeFO_eq7,
    serializeFO_eq8,
    parseSROIQFormula_eq11]

theorem parseSROIQBranch2aB_def (lhs rhs : List Bool) :
    parseSROIQBranch2aB lhs rhs = (
  if lhs.take 4 == [false, true, false, false] then
    let lbody := lhs.drop 4
    if rhs.take 4 == [false, true, true, true] && unframe (rhs.drop 4) == encNat 1 then
      let exb := dropFrame (rhs.drop 4)
      if exb.take 4 == [false, true, false, true] then
        let exbd := exb.drop 4
        match matchConceptAtomB 0 lbody,
            matchRoleAtomB 0 1 (unframe exbd),
            matchConceptAtomB 1 (dropFrame exbd) with
        | some c, some r, some d => some (.ax (.exR c r d))
        | _, _, _ => none
      else none
    else if rhs.take 4 == [false, false, true, true] then
      match matchConceptAtomB 0 lbody, matchNomREqB rhs with
      | some c, some a => some (.ax (.nomR c a))
      | _, _ => none
    else if rhs == [false, false, false, true] then
      (parseBigAndConceptsB lbody).map fun cs => .ax (.conj cs none)
    else
      match matchConceptAtomB 0 rhs, parseBigAndConceptsB lbody with
      | some d, some cs => some (.ax (.conj cs (some d)))
      | _, _ => none
  else none
) := rfl

theorem parseSROIQBranch2b1B_def (lhs rhs : List Bool) :
    parseSROIQBranch2b1B lhs rhs = (
  if lhs.take 4 == [false, true, false, false] then
    let lbody := lhs.drop 4
    if lbody.take 4 == [false, true, false, true] then
      let lbd := lbody.drop 4
      match matchRoleAtomB 0 1 (unframe lbd),
          matchConceptAtomB 1 (dropFrame lbd),
          matchConceptAtomB 0 rhs with
      | some r, some c, some d => some (.ax (.exL r c d))
      | _, _, _ => none
    else
      match matchRoleAtomB 0 1 lbody, matchRoleAtomB 0 1 rhs with
      | some r, some s => some (.ax (.roleSub r s))
      | _, _ =>
        match matchRoleAtomB 0 1 lbody, matchRoleAtomB 1 0 rhs with
        | some r, some s => if s == invRole r then some (.inv r) else none
        | _, _ => none
  else none
) := rfl

theorem parseSROIQBranch2b2B_def (sub3 : List Bool) :
    parseSROIQBranch2b2B sub3 = (
  if sub3.take 4 == [false, true, true, false] then
    let s3d := sub3.drop 4
    let lhs3 := unframe s3d
    let rhs3 := dropFrame s3d
    if lhs3.take 4 == [false, true, false, false] then
      let lbody3 := lhs3.drop 4
      if lbody3.take 4 == [false, true, false, true] then
        let l3d := lbody3.drop 4
        let a1 := unframe l3d
        let r1 := dropFrame l3d
        if rhs3 == [false, false, true, true] ++
            encPair encTerm encTerm (.var 1, .var 2) then
          if r1.take 4 == [false, true, false, true] then
            let r1d := r1.drop 4
            let a2 := unframe r1d
            let r2 := dropFrame r1d
            if r2.take 4 == [false, true, false, true] then
              let r2d := r2.drop 4
              let a3 := unframe r2d
              let r3 := dropFrame r2d
              if r3.take 4 == [false, true, false, true] then
                let r3d := r3.drop 4
                let a4 := unframe r3d
                let a5 := dropFrame r3d
                match matchConceptAtomB 0 a1, matchRoleAtomB 0 1 a2,
                    matchConceptAtomB 1 a3, matchRoleAtomB 0 2 a4,
                    matchConceptAtomB 2 a5 with
                | some c, some r, some d, some r', some d' =>
                  if r' == r && d' == d then some (.ax (.func c r d)) else none
                | _, _, _, _, _ => none
              else none
            else none
          else none
        else
          match matchRoleAtomB 0 1 a1, matchRoleAtomB 1 2 r1,
              matchRoleAtomB 0 2 rhs3 with
          | some r₁, some r₂, some s => some (.chain (r₁, r₂, s))
          | _, _, _ => none
      else none
    else none
  else none
) := rfl

end Papers.arxiv_2203_09361
