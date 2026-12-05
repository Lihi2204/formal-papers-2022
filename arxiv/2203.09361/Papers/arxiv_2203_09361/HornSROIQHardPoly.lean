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

public import Papers.arxiv_2203_09361.HornSROIQHardDef
public import Papers.arxiv_2203_09361.HornSROIQHardDefAPI
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of the Horn-SROIQ ATM Reduction

This module proves polynomial-time computability of the uniform Horn-$\mathcal{SROIQ}$ eKAB
reduction defined in `HornSROIQHardDef.lean` (`poly_mkATMSROIQDomain`, `poly_mkATMSROIQInit`,
`poly_mkATMSROIQTask`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Polynomial-Time Computability Helpers -/

private theorem poly_nat_add_mul (c a : ℕ) :
    ComputableInPolyTime (fun x : ℕ => c + a * x) encUnary encNat := by
  have hmul : ComputableInPolyTime (fun x : ℕ => a * x) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encOut := encUnary) a).prod ComputableInPolyTime.id')
  have hadd : ComputableInPolyTime (fun x : ℕ => c + a * x) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.const (encOut := encUnary) c).prod hmul)
  exact ComputableInPolyTime.unary_to_binary.comp hadd

private theorem poly_list_singleton {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => [x]) e (encList e) :=
  ((ComputableInPolyTime.cons e).comp
    (ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.const (encOut := encList e) []))).of_enc_eq fun _ => rfl

private theorem poly_list_pair {α : Type} (e : α ↪ List Bool)
    {β : Type} {eIn : β ↪ List Bool} {f g : β → α}
    (hf : ComputableInPolyTime f eIn e) (hg : ComputableInPolyTime g eIn e) :
    ComputableInPolyTime (fun x => [f x, g x]) eIn (encList e) :=
  ((ComputableInPolyTime.cons e).comp
    (hf.prod ((poly_list_singleton e).comp hg))).of_enc_eq fun _ => rfl

private theorem poly_listMap {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    {f : α → β} (hf : ComputableInPolyTime f eA eB) :
    ComputableInPolyTime (List.map f) (encList eA) (encList eB) :=
  (ComputableInPolyTime.mapWith (encP := encList eA) (encA := eA) (encB := eB)
    (hf.comp (ComputableInPolyTime.snd (encList eA) eA))
    ComputableInPolyTime.id' ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem poly_listFlatMap {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    {f : α → List β} (hf : ComputableInPolyTime f eA (encList eB)) :
    ComputableInPolyTime (List.flatMap f) (encList eA) (encList eB) :=
  (ComputableInPolyTime.flatMapWith (encP := encList eA) (encA := eA) (encB := eB)
    (hf.comp (ComputableInPolyTime.snd (encList eA) eA))
    ComputableInPolyTime.id' ComputableInPolyTime.id').of_enc_eq fun _ => rfl

private theorem poly_const_list_flatMap {α β γ : Type} {eIn : α ↪ List Bool} {eOut : γ ↪ List Bool}
    (l : List β) (f : β → α → List γ)
    (hf : ∀ b ∈ l, ComputableInPolyTime (f b) eIn (encList eOut)) :
    ComputableInPolyTime (fun a => l.flatMap fun b => f b a) eIn (encList eOut) := by
  induction l with
  | nil => exact ComputableInPolyTime.const (encOut := encList eOut) []
  | cons b tl ih =>
    have hb := hf b List.mem_cons_self
    have htl := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    exact ((ComputableInPolyTime.listAppend eOut).comp (hb.prod htl)).of_enc_eq fun _ => rfl

private theorem poly_mkPredSym (arity : ℕ) :
    ComputableInPolyTime (fun id : ℕ => PredSym.mk id arity) encNat encPredSym :=
  (ComputableInPolyTime.id'.prod
    (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) arity)).of_enc_eq
    fun _ => rfl

private theorem poly_foAtom :
    ComputableInPolyTime (fun p : PredSym × List Term => FOFormula.atom ⟨p.1, p.2⟩)
      (encPair encPredSym (encList encTerm)) encFOFormula := by
  have hat : ComputableInPolyTime (fun p : PredSym × List Term => encAtom ⟨p.1, p.2⟩)
      (encPair encPredSym (encList encTerm)) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [false, false, true, false]) hat).of_enc_eq fun p => by
      change serializeFO (FOFormula.atom ⟨p.1, p.2⟩) =
        [false, false, true, false] ++ encAtom ⟨p.1, p.2⟩
      simp [serializeFO_eq3]

private theorem poly_foNot :
    ComputableInPolyTime FOFormula.not encFOFormula encFOFormula := by
  have hf : ComputableInPolyTime (fun φ : FOFormula => encFOFormula φ) encFOFormula encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [false, true, false, false]) hf).of_enc_eq fun φ => by
      change serializeFO φ.not = [false, true, false, false] ++ serializeFO φ
      simp [serializeFO_eq5]

private theorem poly_foAnd :
    ComputableInPolyTime (fun p : FOFormula × FOFormula => FOFormula.and p.1 p.2)
      (encPair encFOFormula encFOFormula) encFOFormula := by
  have h1 : ComputableInPolyTime (fun p : FOFormula × FOFormula => encFOFormula p.1)
      (encPair encFOFormula encFOFormula) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : FOFormula × FOFormula => encFOFormula p.2)
      (encPair encFOFormula encFOFormula) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [false, true, false, true])
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp h1) h2)).of_enc_eq fun p => by
      change serializeFO (p.1.and p.2) =
        [false, true, false, true] ++ (frame (serializeFO p.1) ++ serializeFO p.2)
      simp [serializeFO_eq6]

private theorem poly_foOr :
    ComputableInPolyTime (fun p : FOFormula × FOFormula => FOFormula.or p.1 p.2)
      (encPair encFOFormula encFOFormula) encFOFormula := by
  have h1 : ComputableInPolyTime (fun p : FOFormula × FOFormula => encFOFormula p.1)
      (encPair encFOFormula encFOFormula) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : FOFormula × FOFormula => encFOFormula p.2)
      (encPair encFOFormula encFOFormula) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [false, true, true, false])
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp h1) h2)).of_enc_eq fun p => by
      change serializeFO (p.1.or p.2) =
        [false, true, true, false] ++ (frame (serializeFO p.1) ++ serializeFO p.2)
      simp [serializeFO_eq7]

private theorem poly_foEx (v : ℕ) :
    ComputableInPolyTime (FOFormula.ex v) encFOFormula encFOFormula := by
  have hf : ComputableInPolyTime (fun φ : FOFormula => encFOFormula φ) encFOFormula encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const ([false, true, true, true] ++ frame (encNat v))) hf).of_enc_eq
    fun φ => by
      change serializeFO (FOFormula.ex v φ) =
        ([false, true, true, true] ++ frame (encNat v)) ++ serializeFO φ
      simp [serializeFO_eq8, List.cons_append]

private theorem poly_foAll (v : ℕ) :
    ComputableInPolyTime (FOFormula.all v) encFOFormula encFOFormula := by
  have hf : ComputableInPolyTime (fun φ : FOFormula => encFOFormula φ) encFOFormula encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const ([true, false, false, false] ++ frame (encNat v))) hf).of_enc_eq
    fun φ => by
      change serializeFO (FOFormula.all v φ) =
        ([true, false, false, false] ++ frame (encNat v)) ++ serializeFO φ
      simp [serializeFO_eq9, List.cons_append]

private theorem poly_foImp :
    ComputableInPolyTime (fun p : FOFormula × FOFormula => FOFormula.imp p.1 p.2)
      (encPair encFOFormula encFOFormula) encFOFormula :=
  poly_foOr.comp ((poly_foNot.comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _))

private theorem poly_conceptAtomFO (v : ℕ) :
    ComputableInPolyTime (fun c : ℕ => FOFormula.atom ⟨conceptPred c, [.var v]⟩)
      encNat encFOFormula :=
  (poly_foAtom.comp ((poly_mkPredSym 1).prod
    (ComputableInPolyTime.const (encIn := encNat) (encOut := encList encTerm) [.var v]))).of_enc_eq
    fun _ => rfl

private theorem poly_roleAtomFO (v₁ v₂ : ℕ) :
    ComputableInPolyTime (fun r : ℕ => FOFormula.atom ⟨rolePred r, [.var v₁, .var v₂]⟩)
      encNat encFOFormula :=
  (poly_foAtom.comp ((poly_mkPredSym 2).prod
    (ComputableInPolyTime.const (encIn := encNat) (encOut := encList encTerm)
      [.var v₁, .var v₂]))).of_enc_eq fun _ => rfl

private theorem xor_one_eq_invRole (r : ℕ) : r ^^^ 1 = invRole r := by
  dsimp only [invRole_def]
  by_cases h : r % 2 = 0
  · simp only [h, ↓reduceIte]
    have hq : r = 2 * (r / 2) := by omega
    rw [hq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero => simp
    | succ k =>
      have h1 : (2 * (r / 2) + 1) / 2 = r / 2 := by omega
      simp [Nat.testBit_succ, h1]
  · simp only [h, ↓reduceIte]
    have hq : r = 2 * (r / 2) + 1 := by omega
    have hsub : r - 1 = 2 * (r / 2) := by omega
    rw [hsub]
    conv_lhs => rw [hq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero => simp
    | succ k =>
      have h1 : (2 * (r / 2) + 1) / 2 = r / 2 := by omega
      simp [Nat.testBit_succ, h1]

private theorem poly_invRole : ComputableInPolyTime invRole encNat encNat :=
  (ComputableInPolyTime.binary_xor' ComputableInPolyTime.id'
    (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1)).of_enc_eq fun r =>
    congrArg encNat (xor_one_eq_invRole r).symm

private theorem poly_invRoleFO :
    ComputableInPolyTime invRoleFO encNat encFOFormula :=
  ((poly_foAll 0).comp ((poly_foAll 1).comp (poly_foImp.comp
    ((poly_roleAtomFO 0 1).prod ((poly_roleAtomFO 1 0).comp poly_invRole))))).of_enc_eq
    fun _ => rfl

private theorem poly_roleChainFO :
    ComputableInPolyTime (fun c : ℕ × ℕ × ℕ => roleChainFO c.1 c.2.1 c.2.2)
      (encPair encNat (encPair encNat encNat)) encFOFormula := by
  have h1 := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have h23 := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have h2 := (ComputableInPolyTime.fst encNat encNat).comp h23
  have h3 := (ComputableInPolyTime.snd encNat encNat).comp h23
  exact ((poly_foAll 0).comp ((poly_foAll 1).comp ((poly_foAll 2).comp (poly_foImp.comp
    ((poly_foAnd.comp (((poly_roleAtomFO 0 1).comp h1).prod ((poly_roleAtomFO 1 2).comp h2))).prod
      ((poly_roleAtomFO 0 2).comp h3)))))).of_enc_eq fun _ => rfl

private theorem poly_exR_FO :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (HornALCHOIQAxiom.exR p.1 p.2.1 p.2.2).toFO)
      (encPair encNat (encPair encNat encNat)) encFOFormula := by
  have h1 := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have h23 := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have h2 := (ComputableInPolyTime.fst encNat encNat).comp h23
  have h3 := (ComputableInPolyTime.snd encNat encNat).comp h23
  exact ((poly_foAll 0).comp (poly_foImp.comp
    (((poly_conceptAtomFO 0).comp h1).prod
      ((poly_foEx 1).comp (poly_foAnd.comp
        (((poly_roleAtomFO 0 1).comp h2).prod ((poly_conceptAtomFO 1).comp h3))))))).of_enc_eq
    fun _ => rfl

private theorem poly_exL_FO :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (HornALCHOIQAxiom.exL p.1 p.2.1 p.2.2).toFO)
      (encPair encNat (encPair encNat encNat)) encFOFormula := by
  have h1 := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have h23 := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have h2 := (ComputableInPolyTime.fst encNat encNat).comp h23
  have h3 := (ComputableInPolyTime.snd encNat encNat).comp h23
  exact ((poly_foAll 0).comp ((poly_foAll 1).comp (poly_foImp.comp
    ((poly_foAnd.comp (((poly_roleAtomFO 0 1).comp h1).prod ((poly_conceptAtomFO 1).comp h2))).prod
      ((poly_conceptAtomFO 0).comp h3))))).of_enc_eq fun _ => rfl

private theorem poly_conj2_FO :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ =>
      (HornALCHOIQAxiom.conj [p.1, p.2.1] (some p.2.2)).toFO)
      (encPair encNat (encPair encNat encNat)) encFOFormula := by
  have h1 := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have h23 := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have h2 := (ComputableInPolyTime.fst encNat encNat).comp h23
  have h3 := (ComputableInPolyTime.snd encNat encNat).comp h23
  have htop := ComputableInPolyTime.const (encIn := encPair encNat (encPair encNat encNat))
    (encOut := encFOFormula) FOFormula.top
  have hbody := poly_foAnd.comp (((poly_conceptAtomFO 0).comp h1).prod
    (poly_foAnd.comp (((poly_conceptAtomFO 0).comp h2).prod htop)))
  exact ((poly_foAll 0).comp (poly_foImp.comp
    (hbody.prod ((poly_conceptAtomFO 0).comp h3)))).of_enc_eq fun _ => rfl

private theorem poly_atmFwdRoles :
    ComputableInPolyTime atmFwdRoles encUnary (encList encNat) := by
  have hc := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encNat)
    [rLeft, rRight, rStep false, rStep true, rNext]
  have hB1 := ComputableInPolyTime.unary_add.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hBm1 := ComputableInPolyTime.unary_sub.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hSame := (poly_listFlatMap encUnary encNat
    (poly_list_pair encNat (poly_nat_add_mul 6 64) (poly_nat_add_mul 38 64))).comp
    (ComputableInPolyTime.range.comp hB1)
  have hMid := (poly_listFlatMap encUnary encNat
    ((ComputableInPolyTime.listAppend encNat).comp
      ((poly_list_pair encNat (poly_nat_add_mul 8 64) (poly_nat_add_mul 40 64)).prod
       (poly_list_pair encNat (poly_nat_add_mul 10 64) (poly_nat_add_mul 42 64))))).comp
    (ComputableInPolyTime.range.comp ComputableInPolyTime.id')
  have hUp := (poly_listFlatMap encUnary encNat
    ((ComputableInPolyTime.listAppend encNat).comp
      ((poly_list_pair encNat (poly_nat_add_mul 44 32) (poly_nat_add_mul 46 32)).prod
       (poly_list_pair encNat (poly_nat_add_mul 48 32) (poly_nat_add_mul 50 32))))).comp
    (ComputableInPolyTime.range.comp hBm1)
  refine ((ComputableInPolyTime.listAppend encNat).comp
    (((ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (hc.prod hSame)).prod hMid)).prod
        hUp)).of_enc_eq fun B => congrArg (encList encNat) ?_
  dsimp only [atmFwdRoles_def]
  congr 1
  · congr 1
    · congr 1
      apply List.flatMap_congr; intro j _
      simp only [rSame_def, rId_def, Bool.false_eq_true, ↓reduceIte]
      refine congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)
    · apply List.flatMap_congr; intro j _
      simp only [rMidL_def, rMidR_def, rId_def, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Function.comp_apply]
      simp only [List.cons_append, List.nil_append]
      refine congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega)
        (congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)))
  · apply List.flatMap_congr; intro k _
    simp only [rGoUpR_def, rGoDownL_def, rBridge1_def, rBridge2_def, rId_def]
    dsimp only [Function.comp_apply]
    simp only [List.cons_append, List.nil_append]
    refine congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega)
      (congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)))

private theorem poly_atmRoles :
    ComputableInPolyTime atmRoles encUnary (encList encNat) := by
  have hpair : ComputableInPolyTime (fun r : ℕ => [r, invRole r]) encNat (encList encNat) :=
    poly_list_pair encNat ComputableInPolyTime.id' poly_invRole
  exact ((poly_listFlatMap encNat encNat hpair).comp poly_atmFwdRoles).of_enc_eq fun _ => rfl

private theorem poly_atmConcepts (tbl : ATMTable) :
    ComputableInPolyTime (fun p : ℕ × ℕ => atmConcepts tbl p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hB := ComputableInPolyTime.snd encUnary encUnary
  have hB1 := ComputableInPolyTime.unary_add.comp
    (hB.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hn2 := ComputableInPolyTime.unary_add.comp
    (hn.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hc0 := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
    (encOut := encList encNat)
    [cInitRoot, cInitNode, cCfg, cHalted, cAcc, cHasAcc false, cHasAcc true]
  have hLev := (poly_listMap encUnary encNat (poly_nat_add_mul 6 64)).comp
    (ComputableInPolyTime.range.comp hB1)
  have hIH := (poly_listMap encUnary encNat (poly_nat_add_mul 71 64)).comp
    (ComputableInPolyTime.range.comp hB)
  have hQ := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
    (encOut := encList encNat)
    ((List.range tbl.numStates).flatMap fun q => [cState q, cUnivHalf q])
  have hOut := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
    (encOut := encList encNat)
    ((List.range 3).flatMap fun s => [cOut s, cCurInSym s])
  have hInOne : ComputableInPolyTime (fun m : ℕ =>
      [cInPos m, cInPosStep false m, cInPosStep true m, cInSym m 0, cInSym m 1, cInSym m 2])
      encUnary (encList encNat) := by
    have a1 := poly_list_pair encNat (poly_nat_add_mul 12 64) (poly_nat_add_mul 14 128)
    have a2 := poly_list_pair encNat (poly_nat_add_mul 78 128) (poly_nat_add_mul 13 192)
    have a3 := poly_list_pair encNat (poly_nat_add_mul 77 192) (poly_nat_add_mul 141 192)
    exact ((ComputableInPolyTime.listAppend encNat).comp
      (((ComputableInPolyTime.listAppend encNat).comp (a1.prod a2)).prod a3)).of_enc_eq fun m =>
      congrArg (encList encNat) (by
        simp only [cInPos_def, cInPosStep_def, cInSym_def, cId_def, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Function.comp_apply]
        simp only [List.cons_append, List.nil_append]
        refine congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega)
          (congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega)
            (congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl))))))
  have hIn := (poly_listFlatMap encUnary encNat hInOne).comp
    (ComputableInPolyTime.range.comp hn2)
  have hTape := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
    (encOut := encList encNat)
    ((List.range tbl.kT).flatMap fun i =>
      [cHead i, cBeforeHead i, cAfterHead i, cNoHead i, cNextHead i false, cNextHead i true] ++
      ((List.range 3).flatMap fun s =>
        [cCell i s, cReadUp i s, cKeepCell i s,
         cWrite i false s, cWrite i true s, cMove i false s, cMove i true s,
         cHeadMove i false s, cHeadMove i true s, cWriteCell i false s, cWriteCell i true s]))
  have hFire := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
    (encOut := encList encNat)
    ((List.range tbl.rows.length).map cFire)
  have app := ComputableInPolyTime.listAppend encNat
  refine (app.comp ((app.comp ((app.comp ((app.comp ((app.comp ((app.comp ((app.comp
    (hc0.prod hLev)).prod hIH)).prod hQ)).prod hOut)).prod hIn)).prod hTape)).prod hFire)).of_enc_eq
    fun p => congrArg (encList encNat) ?_
  dsimp only [atmConcepts_def]
  congr 1; congr 1; congr 1; congr 1; congr 1
  · congr 1
    apply List.map_congr_left; intro j _; dsimp only [cInitHead_def, cId_def]; omega

private theorem poly_atmTreeAxiomsFO (tbl : ATMTable) :
    ComputableInPolyTime (fun B : ℕ => (atmTreeAxioms tbl B).map HornALCHOIQAxiom.toFO)
      encUnary (encList encFOFormula) := by
  have app := ComputableInPolyTime.listAppend encFOFormula
  have h0 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
    ([HornALCHOIQAxiom.conj [cInitRoot] (some cCfg),
      .conj [cInitRoot] (some cInitNode),
      .conj [cInitRoot] (some (cState tbl.initQ)),
      .conj [cInitRoot] (some (cOut 0)),
      .conj [cInitRoot] (some (cInPos 1)),
      .conj [cCfg] (some (cLevel 0)),
      axForall cInitNode rLeft cInitNode,
      axForall cInitNode rRight cInitNode,
      axForall cInitRoot rRight (cInitHead 1)].map HornALCHOIQAxiom.toFO)
  have hLevStep : ComputableInPolyTime (fun j : ℕ =>
      [(HornALCHOIQAxiom.exR (cLevel j) rLeft (cLevel (j + 1))).toFO,
       (HornALCHOIQAxiom.exR (cLevel j) rRight (cLevel (j + 1))).toFO])
      encUnary (encList encFOFormula) := by
    have hL := poly_exR_FO.comp ((poly_nat_add_mul 6 64).prod
      ((ComputableInPolyTime.const (encOut := encNat) rLeft).prod (poly_nat_add_mul 70 64)))
    have hR := poly_exR_FO.comp ((poly_nat_add_mul 6 64).prod
      ((ComputableInPolyTime.const (encOut := encNat) rRight).prod (poly_nat_add_mul 70 64)))
    exact (poly_list_pair encFOFormula hL hR).of_enc_eq fun j =>
      congrArg (encList encFOFormula) (by
        have heq : 6 + 64 * (j + 1) = 70 + 64 * j := by omega
        dsimp only [Function.comp_apply]
        simp only [cLevel_def, cId_def, heq])
  have h1 := (poly_listFlatMap encUnary encFOFormula hLevStep).comp
    (ComputableInPolyTime.range.comp ComputableInPolyTime.id')
  have hBm1 := ComputableInPolyTime.unary_sub.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hIHStep : ComputableInPolyTime (fun j : ℕ =>
      (axForall (cInitHead (j + 1)) rLeft (cInitHead (j + 2))).toFO)
      encUnary encFOFormula :=
    (poly_exL_FO.comp ((ComputableInPolyTime.const (encOut := encNat) (invRole rLeft)).prod
      ((poly_nat_add_mul 71 64).prod (poly_nat_add_mul 135 64)))).of_enc_eq fun j =>
      congrArg encFOFormula (by
        have h1' : 7 + 64 * (j + 1) = 71 + 64 * j := by omega
        have h2' : 7 + 64 * (j + 2) = 135 + 64 * j := by omega
        dsimp only [Function.comp_apply]
        simp only [axForall_def, cInitHead_def, cId_def, h1', h2'])
  have h2 := (poly_listMap encUnary encFOFormula hIHStep).comp
    (ComputableInPolyTime.range.comp hBm1)
  have hTapeOne : ∀ i ∈ List.range tbl.kT,
      ComputableInPolyTime (fun B : ℕ =>
        ([HornALCHOIQAxiom.conj [cInitNode, cLevel B] (some (cCell i 0)),
          .conj [cInitHead B] (some (cHead i)),
          axForall (cHead i) rNext (cAfterHead i),
          axForall (cAfterHead i) rNext (cAfterHead i),
          axForall (cHead i) (invRole rNext) (cBeforeHead i),
          axForall (cBeforeHead i) (invRole rNext) (cBeforeHead i),
          .conj [cAfterHead i] (some (cNoHead i)),
          .conj [cBeforeHead i] (some (cNoHead i))] ++
        ((List.range 3).flatMap fun s =>
          [.conj [cHead i, cCell i s] (some (cReadUp i s)),
           .exL rLeft (cReadUp i s) (cReadUp i s),
           .exL rRight (cReadUp i s) (cReadUp i s),
           .conj [cNoHead i, cCell i s] (some (cKeepCell i s)),
           axForall (cKeepCell i s) (rSame B false) (cCell i s),
           axForall (cKeepCell i s) (rSame B true) (cCell i s),
           axForall (cWrite i false s) rLeft (cWrite i false s),
           axForall (cWrite i false s) rRight (cWrite i false s),
           axForall (cWrite i true s) rLeft (cWrite i true s),
           axForall (cWrite i true s) rRight (cWrite i true s),
           axForall (cMove i false s) rLeft (cMove i false s),
           axForall (cMove i false s) rRight (cMove i false s),
           axForall (cMove i true s) rLeft (cMove i true s),
           axForall (cMove i true s) rRight (cMove i true s),
           .conj [cHead i, cWrite i false s] (some (cWriteCell i false s)),
           .conj [cHead i, cWrite i true s] (some (cWriteCell i true s)),
           axForall (cWriteCell i false s) (rSame B false) (cCell i s),
           axForall (cWriteCell i true s) (rSame B true) (cCell i s),
           .conj [cHead i, cMove i false s] (some (cHeadMove i false s)),
           .conj [cHead i, cMove i true s] (some (cHeadMove i true s))]) ++
        [axForall (cHeadMove i false 1) (rSame B false) (cHead i),
         axForall (cHeadMove i true 1) (rSame B true) (cHead i),
         axForall (cHeadMove i false 2) rNext (cNextHead i false),
         axForall (cHeadMove i true 2) rNext (cNextHead i true),
         axForall (cHeadMove i false 0) (invRole rNext) (cNextHead i false),
         axForall (cHeadMove i true 0) (invRole rNext) (cNextHead i true),
         axForall (cNextHead i false) (rSame B false) (cHead i),
         axForall (cNextHead i true) (rSame B true) (cHead i)]).map HornALCHOIQAxiom.toFO)
        encUnary (encList encFOFormula) := by
    intro i _
    have hInvSameF : ComputableInPolyTime (fun B : ℕ => invRole (rSame B false)) encUnary encNat :=
      (poly_nat_add_mul 7 64).of_enc_eq fun B => congrArg encNat (by
        rw [rSame_def, invRole_rId]; simp only [rId_def, Bool.false_eq_true, ↓reduceIte]; omega)
    have hInvSameT : ComputableInPolyTime (fun B : ℕ => invRole (rSame B true)) encUnary encNat :=
      (poly_nat_add_mul 39 64).of_enc_eq fun B => congrArg encNat (by
        rw [rSame_def, invRole_rId]; simp only [rId_def, ↓reduceIte]; omega)
    have ha1 : ComputableInPolyTime (fun B : ℕ =>
        (HornALCHOIQAxiom.conj [cInitNode, cLevel B] (some (cCell i 0))).toFO)
        encUnary encFOFormula :=
      (poly_conj2_FO.comp ((ComputableInPolyTime.const (encOut := encNat) cInitNode).prod
        ((poly_nat_add_mul 6 64).prod
          (ComputableInPolyTime.const (encOut := encNat) (cCell i 0))))).of_enc_eq fun B =>
        congrArg encFOFormula (by rfl)
    have ha2 : ComputableInPolyTime (fun B : ℕ =>
        (HornALCHOIQAxiom.conj [cInitHead B] (some (cHead i))).toFO) encUnary encFOFormula := by
      have htop := ComputableInPolyTime.const (encIn := encUnary) (encOut := encFOFormula)
        FOFormula.top
      exact ((poly_foAll 0).comp (poly_foImp.comp
        ((poly_foAnd.comp (((poly_conceptAtomFO 0).comp (poly_nat_add_mul 7 64)).prod htop)).prod
          (ComputableInPolyTime.const (encOut := encFOFormula)
            (FOFormula.atom ⟨conceptPred (cHead i), [.var 0]⟩))))).of_enc_eq fun _ => rfl
    have hpart1 := ((ComputableInPolyTime.cons encFOFormula).comp (ha1.prod
      ((ComputableInPolyTime.cons encFOFormula).comp (ha2.prod
        (ComputableInPolyTime.const (encOut := encList encFOFormula)
          ([axForall (cHead i) rNext (cAfterHead i), axForall (cAfterHead i) rNext (cAfterHead i),
            axForall (cHead i) (invRole rNext) (cBeforeHead i),
            axForall (cBeforeHead i) (invRole rNext) (cBeforeHead i),
            .conj [cAfterHead i] (some (cNoHead i)),
            .conj [cBeforeHead i] (some (cNoHead i))].map HornALCHOIQAxiom.toFO)))))).of_enc_eq
      fun _ => rfl
    have hpart2 : ComputableInPolyTime (fun B : ℕ =>
        ((List.range 3).flatMap fun s =>
          ([HornALCHOIQAxiom.conj [cHead i, cCell i s] (some (cReadUp i s)),
            .exL rLeft (cReadUp i s) (cReadUp i s),
            .exL rRight (cReadUp i s) (cReadUp i s),
            .conj [cNoHead i, cCell i s] (some (cKeepCell i s)),
            axForall (cKeepCell i s) (rSame B false) (cCell i s),
            axForall (cKeepCell i s) (rSame B true) (cCell i s),
            axForall (cWrite i false s) rLeft (cWrite i false s),
            axForall (cWrite i false s) rRight (cWrite i false s),
            axForall (cWrite i true s) rLeft (cWrite i true s),
            axForall (cWrite i true s) rRight (cWrite i true s),
            axForall (cMove i false s) rLeft (cMove i false s),
            axForall (cMove i false s) rRight (cMove i false s),
            axForall (cMove i true s) rLeft (cMove i true s),
            axForall (cMove i true s) rRight (cMove i true s),
            .conj [cHead i, cWrite i false s] (some (cWriteCell i false s)),
            .conj [cHead i, cWrite i true s] (some (cWriteCell i true s)),
            axForall (cWriteCell i false s) (rSame B false) (cCell i s),
            axForall (cWriteCell i true s) (rSame B true) (cCell i s),
            .conj [cHead i, cMove i false s] (some (cHeadMove i false s)),
            .conj [cHead i, cMove i true s] (some (cHeadMove i true s))]).map
            HornALCHOIQAxiom.toFO)) encUnary (encList encFOFormula) := by
      refine poly_const_list_flatMap (List.range 3) _ fun s _ => ?_
      have hs1 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
        ([HornALCHOIQAxiom.conj [cHead i, cCell i s] (some (cReadUp i s)),
          .exL rLeft (cReadUp i s) (cReadUp i s),
          .exL rRight (cReadUp i s) (cReadUp i s),
          .conj [cNoHead i, cCell i s] (some (cKeepCell i s))].map HornALCHOIQAxiom.toFO)
      have hs2 := poly_list_pair encFOFormula
        (poly_exL_FO.comp (hInvSameF.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cKeepCell i s)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cCell i s)))))
        (poly_exL_FO.comp (hInvSameT.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cKeepCell i s)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cCell i s)))))
      have hs3 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
        ([axForall (cWrite i false s) rLeft (cWrite i false s),
          axForall (cWrite i false s) rRight (cWrite i false s),
          axForall (cWrite i true s) rLeft (cWrite i true s),
          axForall (cWrite i true s) rRight (cWrite i true s),
          axForall (cMove i false s) rLeft (cMove i false s),
          axForall (cMove i false s) rRight (cMove i false s),
          axForall (cMove i true s) rLeft (cMove i true s),
          axForall (cMove i true s) rRight (cMove i true s),
          .conj [cHead i, cWrite i false s] (some (cWriteCell i false s)),
          .conj [cHead i, cWrite i true s] (some (cWriteCell i true s))].map
          HornALCHOIQAxiom.toFO)
      have hs4 := poly_list_pair encFOFormula
        (poly_exL_FO.comp (hInvSameF.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cWriteCell i false s)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cCell i s)))))
        (poly_exL_FO.comp (hInvSameT.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cWriteCell i true s)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cCell i s)))))
      have hs5 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
        ([HornALCHOIQAxiom.conj [cHead i, cMove i false s] (some (cHeadMove i false s)),
          .conj [cHead i, cMove i true s] (some (cHeadMove i true s))].map HornALCHOIQAxiom.toFO)
      exact (app.comp ((app.comp ((app.comp ((app.comp (hs1.prod hs2)).prod hs3)).prod hs4)).prod
        hs5)).of_enc_eq fun _ => rfl
    have hpart3 := (app.comp ((app.comp
      ((poly_list_pair encFOFormula
        (poly_exL_FO.comp (hInvSameF.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cHeadMove i false 1)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cHead i)))))
        (poly_exL_FO.comp (hInvSameT.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cHeadMove i true 1)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cHead i)))))).prod
       (ComputableInPolyTime.const (encOut := encList encFOFormula)
         ([axForall (cHeadMove i false 2) rNext (cNextHead i false),
           axForall (cHeadMove i true 2) rNext (cNextHead i true),
           axForall (cHeadMove i false 0) (invRole rNext) (cNextHead i false),
           axForall (cHeadMove i true 0) (invRole rNext) (cNextHead i true)].map
           HornALCHOIQAxiom.toFO)))).prod
      (poly_list_pair encFOFormula
        (poly_exL_FO.comp (hInvSameF.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cNextHead i false)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cHead i)))))
        (poly_exL_FO.comp (hInvSameT.prod
          ((ComputableInPolyTime.const (encOut := encNat) (cNextHead i true)).prod
           (ComputableInPolyTime.const (encOut := encNat) (cHead i)))))))).of_enc_eq fun _ => rfl
    exact (app.comp ((app.comp (hpart1.prod hpart2)).prod hpart3)).of_enc_eq fun B =>
      congrArg (encList encFOFormula) (by simp [List.map_append, List.map_flatMap, axForall_def])
  have h3 := poly_const_list_flatMap (List.range tbl.kT) _ hTapeOne
  exact (app.comp ((app.comp ((app.comp (h0.prod h1)).prod h2)).prod h3)).of_enc_eq fun B =>
    congrArg (encList encFOFormula) (by
      simp only [atmTreeAxioms_def, List.map_append, List.map_flatMap, List.map_map]; rfl)

private theorem poly_atmInputAxiomsFO :
    ComputableInPolyTime (fun n : ℕ => (atmInputAxioms n).map HornALCHOIQAxiom.toFO)
      encUnary (encList encFOFormula) := by
  have app := ComputableInPolyTime.listAppend encFOFormula
  have hStep : ComputableInPolyTime (fun m : ℕ =>
      ([axForall (cInPosStep false m) (rStep false) (cInPos m),
        axForall (cInPosStep true m) (rStep true) (cInPos m)] ++
       ((List.range 3).flatMap fun s =>
         [.conj [cInPos m, cInSym m s] (some (cCurInSym s)),
          axForall (cInSym m s) (rStep false) (cInSym m s),
          axForall (cInSym m s) (rStep true) (cInSym m s)])).map HornALCHOIQAxiom.toFO)
      encUnary (encList encFOFormula) := by
    have hp1 := poly_list_pair encFOFormula
      (poly_exL_FO.comp
        ((ComputableInPolyTime.const (encOut := encNat) (invRole (rStep false))).prod
          ((poly_nat_add_mul 14 128).prod (poly_nat_add_mul 12 64))))
      (poly_exL_FO.comp
        ((ComputableInPolyTime.const (encOut := encNat) (invRole (rStep true))).prod
          ((poly_nat_add_mul 78 128).prod (poly_nat_add_mul 12 64))))
    have hp2 : ComputableInPolyTime (fun m : ℕ =>
        (List.range 3).flatMap fun s =>
          ([HornALCHOIQAxiom.conj [cInPos m, cInSym m s] (some (cCurInSym s)),
            axForall (cInSym m s) (rStep false) (cInSym m s),
            axForall (cInSym m s) (rStep true) (cInSym m s)]).map HornALCHOIQAxiom.toFO)
        encUnary (encList encFOFormula) := by
      refine poly_const_list_flatMap (List.range 3) _ fun s _ => ?_
      have hsym : ComputableInPolyTime (fun m : ℕ => cInSym m s) encUnary encNat :=
        (poly_nat_add_mul (13 + 64 * s) 192).of_enc_eq fun m =>
          congrArg encNat (by dsimp only [cInSym_def, cId_def]; omega)
      have ha1 := poly_conj2_FO.comp ((poly_nat_add_mul 12 64).prod
        (hsym.prod (ComputableInPolyTime.const (encOut := encNat) (cCurInSym s))))
      have ha2 := poly_exL_FO.comp
        ((ComputableInPolyTime.const (encOut := encNat) (invRole (rStep false))).prod
          (hsym.prod hsym))
      have ha3 := poly_exL_FO.comp
        ((ComputableInPolyTime.const (encOut := encNat) (invRole (rStep true))).prod
          (hsym.prod hsym))
      exact ((ComputableInPolyTime.cons encFOFormula).comp
        (ha1.prod (poly_list_pair encFOFormula ha2 ha3))).of_enc_eq fun _ => rfl
    exact (app.comp (hp1.prod hp2)).of_enc_eq fun m => congrArg (encList encFOFormula) (by
      have hF : 14 + 64 * (2 * m) = 14 + 128 * m := by omega
      have hT : 14 + 64 * (2 * m + 1) = 78 + 128 * m := by omega
      dsimp only [Function.comp_apply]
      simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
        axForall_def, cInPosStep_def, cInPos_def, cId_def, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, hF, hT])
  have hn2 := ComputableInPolyTime.unary_add.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  exact ((poly_listFlatMap encUnary encFOFormula hStep).comp
    (ComputableInPolyTime.range.comp hn2)).of_enc_eq fun n =>
    congrArg (encList encFOFormula) (by simp [atmInputAxioms_def, List.map_flatMap])

private theorem poly_movePosNat (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => movePosNat p.1 p.2 d)
      (encPair encUnary encUnary) encUnary := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hm := ComputableInPolyTime.snd encUnary encUnary
  have hn1 := ComputableInPolyTime.unary_add.comp
    (hn.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  dsimp only [movePosNat_def]
  by_cases h0 : (d == 0) = true
  · simp only [h0, ↓reduceIte]
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hm (ComputableInPolyTime.const (encOut := encUnary) 0))
      (ComputableInPolyTime.const (encOut := encUnary) 0)
      (ComputableInPolyTime.unary_sub.comp
        (hm.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))).of_enc_eq fun _ => rfl
  · simp only [h0]
    by_cases h1 : (d == 1) = true
    · simp only [h1, ↓reduceIte]; exact hm
    · simp only [h1]
      have hlt := ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hm)
        (ComputableInPolyTime.unary_to_binary.comp hn1)
      exact (ComputableInPolyTime.ite hlt
        (ComputableInPolyTime.unary_add.comp
          (hm.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))
        hn1).of_enc_eq fun p => by
          congr 1
          simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]

private theorem poly_atmRowAxiomsFO (tbl : ATMTable) (row : ATMRow) :
    ComputableInPolyTime (fun n : ℕ => (atmRowAxioms tbl n row).map HornALCHOIQAxiom.toFO)
      encUnary (encList encFOFormula) := by
  have app := ComputableInPolyTime.listAppend encFOFormula
  let fire := cFire row.rowIdx
  let lhs := [cState row.q, cOut row.out, cCurInSym row.inSym] ++
    ((List.range tbl.kT).map fun i => cReadUp i (row.wReads.getD i 0))
  let nextStateAx (b : Bool) : HornALCHOIQAxiom :=
    let nq := row.nextQ b
    axForall fire (rStep b) (if nq < tbl.numStates then cState nq else cHalted)
  have h1 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
    ([HornALCHOIQAxiom.conj lhs (some fire),
      .exR fire (rStep false) cCfg, .exR fire (rStep true) cCfg,
      nextStateAx false, nextStateAx true,
      axForall fire (rStep false) (cOut (row.nextOut false)),
      axForall fire (rStep true) (cOut (row.nextOut true))].map HornALCHOIQAxiom.toFO)
  have hStep : ComputableInPolyTime (fun p : ℕ × ℕ =>
      [(HornALCHOIQAxiom.conj [fire, cInPos p.2]
          (some (cInPosStep false (movePosNat p.1 p.2 (row.inMove false))))).toFO,
       (HornALCHOIQAxiom.conj [fire, cInPos p.2]
          (some (cInPosStep true (movePosNat p.1 p.2 (row.inMove true))))).toFO])
      (encPair encUnary encUnary) (encList encFOFormula) := by
    have hm := ComputableInPolyTime.snd encUnary encUnary
    have hF := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
      (encOut := encNat) fire
    have hcM := (poly_nat_add_mul 12 64).comp hm
    have haF := poly_conj2_FO.comp (hF.prod (hcM.prod
      ((poly_nat_add_mul 14 128).comp (poly_movePosNat (row.inMove false)))))
    have haT := poly_conj2_FO.comp (hF.prod (hcM.prod
      ((poly_nat_add_mul 78 128).comp (poly_movePosNat (row.inMove true)))))
    exact (poly_list_pair encFOFormula haF haT).of_enc_eq fun p =>
      congrArg (encList encFOFormula) (by
        have hF' : 14 + 64 * (2 * movePosNat p.1 p.2 (row.inMove false)) =
            14 + 128 * movePosNat p.1 p.2 (row.inMove false) := by omega
        have hT' : 14 + 64 * (2 * movePosNat p.1 p.2 (row.inMove true) + 1) =
            78 + 128 * movePosNat p.1 p.2 (row.inMove true) := by omega
        dsimp only [Function.comp_apply]
        simp only [cInPosStep_def, cInPos_def, cId_def, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, hF', hT'])
  have hn2 := ComputableInPolyTime.unary_add.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have h2' := ComputableInPolyTime.flatMapWith (encP := encUnary) (encA := encUnary)
    (encB := encFOFormula) hStep ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn2)
  have h3 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
    (((List.range tbl.kT).flatMap fun i =>
      [HornALCHOIQAxiom.conj [fire] (some (cWrite i false ((row.wWrites false).getD i 0))),
       .conj [fire] (some (cWrite i true ((row.wWrites true).getD i 0))),
       .conj [fire] (some (cMove i false ((row.wMoves false).getD i 1))),
       .conj [fire] (some (cMove i true ((row.wMoves true).getD i 1)))]).map
      HornALCHOIQAxiom.toFO)
  exact (app.comp ((app.comp (h1.prod h2')).prod h3)).of_enc_eq fun n =>
    congrArg (encList encFOFormula) (by
      simp only [atmRowAxioms_def, List.map_append, List.map_flatMap]; rfl)

private theorem poly_atmRoleChainsFO :
    ComputableInPolyTime (fun B : ℕ =>
      (atmRoleChains B).map fun c => roleChainFO c.1 c.2.1 c.2.2)
      encUnary (encList encFOFormula) := by
  have app := ComputableInPolyTime.listAppend encFOFormula
  have h0 := ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encFOFormula)
    [roleChainFO (invRole rLeft) rRight rNext]
  have hSameStep : ComputableInPolyTime (fun j : ℕ =>
      [roleChainFO (invRole rLeft) (rSame j false) (rMidL j false),
       roleChainFO (rMidL j false) rLeft (rSame (j + 1) false),
       roleChainFO (invRole rLeft) (rSame j true) (rMidL j true),
       roleChainFO (rMidL j true) rLeft (rSame (j + 1) true),
       roleChainFO (invRole rRight) (rSame j false) (rMidR j false),
       roleChainFO (rMidR j false) rRight (rSame (j + 1) false),
       roleChainFO (invRole rRight) (rSame j true) (rMidR j true),
       roleChainFO (rMidR j true) rRight (rSame (j + 1) true)])
      encUnary (encList encFOFormula) := by
    let mk := fun {a b c : ℕ → ℕ}
      (ha : ComputableInPolyTime a encUnary encNat)
      (hb : ComputableInPolyTime b encUnary encNat)
      (hc : ComputableInPolyTime c encUnary encNat) =>
      poly_roleChainFO.comp (ha.prod (hb.prod hc))
    have p1 := poly_list_pair encFOFormula
      (mk (ComputableInPolyTime.const (invRole rLeft))
        (poly_nat_add_mul 6 64) (poly_nat_add_mul 8 64))
      (mk (poly_nat_add_mul 8 64)
        (ComputableInPolyTime.const rLeft) (poly_nat_add_mul 70 64))
    have p2 := poly_list_pair encFOFormula
      (mk (ComputableInPolyTime.const (invRole rLeft))
        (poly_nat_add_mul 38 64) (poly_nat_add_mul 40 64))
      (mk (poly_nat_add_mul 40 64)
        (ComputableInPolyTime.const rLeft) (poly_nat_add_mul 102 64))
    have p3 := poly_list_pair encFOFormula
      (mk (ComputableInPolyTime.const (invRole rRight))
        (poly_nat_add_mul 6 64) (poly_nat_add_mul 10 64))
      (mk (poly_nat_add_mul 10 64)
        (ComputableInPolyTime.const rRight) (poly_nat_add_mul 70 64))
    have p4 := poly_list_pair encFOFormula
      (mk (ComputableInPolyTime.const (invRole rRight))
        (poly_nat_add_mul 38 64) (poly_nat_add_mul 42 64))
      (mk (poly_nat_add_mul 42 64)
        (ComputableInPolyTime.const rRight) (poly_nat_add_mul 102 64))
    exact (app.comp ((app.comp ((app.comp (p1.prod p2)).prod p3)).prod p4)).of_enc_eq fun j =>
      congrArg (encList encFOFormula) (by
        dsimp only [Function.comp_apply]
        simp only [rSame_def, rMidL_def, rMidR_def, rId_def, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        refine congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega) rfl))))))))
  have h1 := (poly_listFlatMap encUnary encFOFormula hSameStep).comp
    (ComputableInPolyTime.range.comp ComputableInPolyTime.id')
  have hBm2 := ComputableInPolyTime.unary_sub.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hUpStep : ComputableInPolyTime (fun k : ℕ =>
      [roleChainFO (invRole rRight) (rGoUpR (k + 1)) (rGoUpR (k + 2)),
       roleChainFO (rGoDownL (k + 1)) rLeft (rGoDownL (k + 2))])
      encUnary (encList encFOFormula) :=
    (poly_list_pair encFOFormula
      (poly_roleChainFO.comp ((ComputableInPolyTime.const (encOut := encNat) (invRole rRight)).prod
        ((poly_nat_add_mul 44 32).prod (poly_nat_add_mul 76 32))))
      (poly_roleChainFO.comp ((poly_nat_add_mul 46 32).prod
        ((ComputableInPolyTime.const (encOut := encNat) rLeft).prod
          (poly_nat_add_mul 78 32))))).of_enc_eq fun k =>
      congrArg (encList encFOFormula) (by
        dsimp only [Function.comp_apply]
        simp only [rGoUpR_def, rGoDownL_def, rId_def]
        refine congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega) rfl))
  have h2 := (poly_listFlatMap encUnary encFOFormula hUpStep).comp
    (ComputableInPolyTime.range.comp hBm2)
  have hBm1 := ComputableInPolyTime.unary_sub.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hBrStep : ComputableInPolyTime (fun k : ℕ =>
      [roleChainFO (rGoUpR (k + 1)) (invRole rLeft) (rBridge1 (k + 1)),
       roleChainFO (rBridge1 (k + 1)) rRight (rBridge2 (k + 1)),
       roleChainFO (rBridge2 (k + 1)) (rGoDownL (k + 1)) rNext])
      encUnary (encList encFOFormula) :=
    ((ComputableInPolyTime.cons encFOFormula).comp
      ((poly_roleChainFO.comp ((poly_nat_add_mul 44 32).prod
        ((ComputableInPolyTime.const (encOut := encNat) (invRole rLeft)).prod
          (poly_nat_add_mul 48 32)))).prod
       (poly_list_pair encFOFormula
        (poly_roleChainFO.comp ((poly_nat_add_mul 48 32).prod
          ((ComputableInPolyTime.const (encOut := encNat) rRight).prod (poly_nat_add_mul 50 32))))
        (poly_roleChainFO.comp ((poly_nat_add_mul 50 32).prod
          ((poly_nat_add_mul 46 32).prod
            (ComputableInPolyTime.const (encOut := encNat) rNext))))))).of_enc_eq fun k =>
      congrArg (encList encFOFormula) (by
        dsimp only [Function.comp_apply]
        simp only [rGoUpR_def, rGoDownL_def, rBridge1_def, rBridge2_def, rId_def]
        refine congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega)
          (congrArg₂ List.cons (by congr 1 <;> omega) rfl)))
  have h3 := (poly_listFlatMap encUnary encFOFormula hBrStep).comp
    (ComputableInPolyTime.range.comp hBm1)
  exact (app.comp ((app.comp ((app.comp (h0.prod h1)).prod h2)).prod h3)).of_enc_eq fun B =>
    congrArg (encList encFOFormula) (by
      simp only [atmRoleChains_def, List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
      rfl)

/-- Polynomial-time computability of the uniform Horn-$\mathcal{SROIQ}$ domain `Δ_{n, B}`. -/
theorem poly_mkATMSROIQDomain (tbl : ATMTable) :
    ComputableInPolyTime (fun p : ℕ × ℕ => mkATMSROIQDomain tbl p.1 p.2)
      (encPair encUnary encUnary) encEKABDomain := by
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hB := ComputableInPolyTime.snd encUnary encUnary
  have hPreds : ComputableInPolyTime (fun p : ℕ × ℕ => atmDomainPreds tbl p.1 p.2)
      (encPair encUnary encUnary) (encList encPredSym) := by
    have hcP := (poly_listMap encNat encPredSym (poly_mkPredSym 1)).comp
      (poly_atmConcepts tbl)
    have hrP := (poly_listMap encNat encPredSym (poly_mkPredSym 2)).comp
      (poly_atmRoles.comp hB)
    exact ((ComputableInPolyTime.cons encPredSym).comp
      ((ComputableInPolyTime.const (encOut := encPredSym) atmGoalPred).prod
        ((ComputableInPolyTime.listAppend encPredSym).comp (hcP.prod hrP)))).of_enc_eq
      fun _ => rfl
  have hActs := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
    (encOut := encList encEKABAction) [atmAcceptAction]
  have hTBox : ComputableInPolyTime (fun p : ℕ × ℕ => (mkATMSROIQTBox tbl p.1 p.2).toTBox)
      (encPair encUnary encUnary) (encList encFOFormula) := by
    have app := ComputableInPolyTime.listAppend encFOFormula
    have hTree := (poly_atmTreeAxiomsFO tbl).comp hB
    have hIn := poly_atmInputAxiomsFO.comp hn
    have hRows := (poly_const_list_flatMap tbl.rows
      (fun row n => (atmRowAxioms tbl n row).map HornALCHOIQAxiom.toFO)
      fun row _ => poly_atmRowAxiomsFO tbl row).comp hn
    have hAcc := ComputableInPolyTime.const (encIn := encPair encUnary encUnary)
      (encOut := encList encFOFormula) ((atmAcceptAxioms tbl).map HornALCHOIQAxiom.toFO)
    have hSub : ComputableInPolyTime (fun B : ℕ => (atmRoleSubAxioms B).map HornALCHOIQAxiom.toFO)
        encUnary (encList encFOFormula) := by
      have hge := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.binary_lt'
          ComputableInPolyTime.unary_to_binary
          (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 2))
      exact (ComputableInPolyTime.ite hge
        (ComputableInPolyTime.const (encOut := encList encFOFormula)
          (([HornALCHOIQAxiom.roleSub (rStep false) (rSame 0 false),
            .roleSub (rStep true) (rSame 0 true),
            .roleSub (invRole rRight) (rGoUpR 1),
            .roleSub rLeft (rGoDownL 1)]).map HornALCHOIQAxiom.toFO))
        (ComputableInPolyTime.const (encOut := encList encFOFormula)
          (([HornALCHOIQAxiom.roleSub (rStep false) (rSame 0 false),
            .roleSub (rStep true) (rSame 0 true)]).map HornALCHOIQAxiom.toFO))).of_enc_eq fun B =>
        congrArg (encList encFOFormula) (by
          dsimp only [atmRoleSubAxioms_def]
          simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
          split_ifs <;> rfl)
    have hInv := (poly_listMap encNat encFOFormula poly_invRoleFO).comp
      (poly_atmRoles.comp hB)
    have hCh := poly_atmRoleChainsFO.comp hB
    exact (app.comp ((app.comp ((app.comp ((app.comp ((app.comp ((app.comp
      (hTree.prod hIn)).prod hRows)).prod hAcc)).prod
        (hSub.comp hB))).prod hInv)).prod hCh)).of_enc_eq
      fun p => congrArg (encList encFOFormula) (by
        dsimp only [Function.comp_apply]
        simp only [HornSROIQTBox.toTBox_def, HornALCHOIQTBox.toTBox_def, mkATMSROIQTBox_def,
          List.map_append, List.map_flatMap, List.append_assoc])
  exact (hPreds.prod (hActs.prod hTBox)).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of the initial state `mkATMSROIQInit`. -/
theorem poly_mkATMSROIQInit :
    ComputableInPolyTime mkATMSROIQInit encBits encState := by
  have hn := ComputableInPolyTime.length_bits
  have hn2 := ComputableInPolyTime.unary_add.comp
    (hn.prod (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hAtom : ComputableInPolyTime (fun p : List Bool × ℕ =>
      GroundAtom.mk (conceptPred (cInSym p.2 (inputSymAt p.1 p.2))) [0])
      (encPair encBits encUnary) encGroundAtom := by
    have hw := ComputableInPolyTime.fst encBits encUnary
    have hm := ComputableInPolyTime.snd encBits encUnary
    have hlen := hn.comp hw
    have hm0 := ComputableInPolyTime.beq hm (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hmle := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hlen)
        (ComputableInPolyTime.unary_to_binary.comp hm))
    have hm1 := ComputableInPolyTime.unary_sub.comp
      (hm.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
    have hbit := (ComputableInPolyTime.bitsGetD false).comp (hw.prod hm1)
    have hsym := ComputableInPolyTime.ite hm0
      (ComputableInPolyTime.const (encOut := encUnary) 0)
      (ComputableInPolyTime.ite hmle
        (ComputableInPolyTime.ite hbit
          (ComputableInPolyTime.const (encOut := encUnary) 2)
          (ComputableInPolyTime.const (encOut := encUnary) 1))
        (ComputableInPolyTime.const (encOut := encUnary) 0))
    have h3m := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 3).prod hm)
    have hidx := ComputableInPolyTime.unary_add.comp (h3m.prod hsym)
    have hcid := (poly_nat_add_mul 13 64).comp hidx
    have hpred := (poly_mkPredSym 1).comp hcid
    have hmk : ComputableInPolyTime (fun q : PredSym × List ℕ => GroundAtom.mk q.1 q.2)
        (encPair encPredSym (encList encNat)) encGroundAtom :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (hmk.comp
      (hpred.prod (ComputableInPolyTime.const (encOut := encList encNat) [0]))).of_enc_eq
      fun p => congrArg encGroundAtom (by
        dsimp only [Function.comp_apply]
        congr 1; congr 1
        dsimp only [cInSym_def, cId_def, inputSymAt_def]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt])
  have hRest := ComputableInPolyTime.mapWith (encP := encBits) (encA := encUnary)
    (encB := encGroundAtom) hAtom ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hn2)
  exact ((ComputableInPolyTime.cons encGroundAtom).comp
    ((ComputableInPolyTime.const (encOut := encGroundAtom) ⟨conceptPred cInitRoot, [0]⟩).prod
      hRest)).of_enc_eq fun w => congrArg encState (by
        dsimp only [Function.comp_apply]
        rfl)

/-- Polynomial-time computability of `mkATMSROIQTask tbl (B w.length) w` for any polynomial
unary depth function `B : ℕ → ℕ`. -/
theorem poly_mkATMSROIQTask (tbl : ATMTable) {B : ℕ → ℕ}
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (fun w : List Bool => mkATMSROIQTask tbl (B w.length) w)
      encBits encEKABTask := by
  have hn := ComputableInPolyTime.length_bits
  have hDom := (poly_mkATMSROIQDomain tbl).comp (hn.prod (hB.comp hn))
  have hObjs := ComputableInPolyTime.const (encIn := encBits) (encOut := encList encNat) [0]
  have hGoal := ComputableInPolyTime.const (encIn := encBits) (encOut := encGroundAtom)
    ⟨atmGoalPred, []⟩
  exact (hDom.prod (hObjs.prod (poly_mkATMSROIQInit.prod hGoal))).of_enc_eq fun _ => rfl

end Papers.arxiv_2203_09361
