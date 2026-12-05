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

public import Papers.arxiv_2203_09361.HornSROIQUpperChain
public import Papers.arxiv_2203_09361.HornSROIQUpperSat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Polynomial-Time Computability for Automaton Primitives and `reachMSB`

Proves `ComputableInPolyTime` for `powCapP`, `vecGet`, `canonRootsB`, `rootIdxOfInd`, Markov-state
indexing (`numMS`, `msParKind`, `msRMask`, `msYMask`, `msParU`, `msNodeU`), `maskSub`,
`isMaxChildB`, `notBlockedByNamedB`, `notBlockedByParentB`, `mStepB`, `reachMSB`, and the four
NFA edge predicates (`edgeDownB`, `edgeUpB`, `edgeNamedB`, `edgeNamedToAnonB`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Unary `min`, `powCapP`, `vecGet`, and `AutCtx` -/

theorem poly_bool_not' {γ : Type} {e : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f e encBool) :
    ComputableInPolyTime (fun x => !f x) e encBool :=
  (ComputableInPolyTime.ite hf
    (ComputableInPolyTime.const (encOut := encBool) false)
    (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq fun x => by
    congr 1; cases f x <;> rfl

theorem poly_unary_min' {γ : Type} {e : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f e encUnary) (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => min (f x) (g x)) e encUnary :=
  (ComputableInPolyTime.ite (poly_unary_le' hf hg) hf hg).of_enc_eq fun x => by
    congr 1
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, Nat.le_of_not_ge h]

private theorem powCapP_eq_foldl (P b k : ℕ) :
    powCapP P b k = (List.range k).foldl (fun acc _ => min P (acc * b)) (min P 1) := by
  induction k with
  | zero => simp [powCapP_eq1]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    rfl

theorem poly_powCapP :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => powCapP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let eIn := encPair (encPair encUnary encUnary) encUnary
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.1 1) eIn encUnary :=
    poly_unary_min' hP (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => min q.1.1.1.1 (q.1.2 * q.1.1.1.2))
      (encPair (encPair eIn encUnary) encUnary) encUnary := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hPq : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hbq : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hacc : ComputableInPolyTime (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact poly_unary_min' hPq (ComputableInPolyTime.unary_mul' hacc hbq)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := eIn) (encP := eIn) (encA := encUnary) (encB := encUnary)
    (par := id) (list := fun p => List.range p.2) (init := fun p => min p.1.1 1)
    (step := fun p acc _ => min p.1.1 (acc * p.1.2))
    ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hk) hinit hstep
    (invariant := fun p _ acc => acc ≤ p.1.1)
    (fun _ => min_le_left _ _)
    (fun _ _ _ _ _ _ => min_le_left _ _)
    (size := fun p => p.1.1)
    hP.polyBounded
    (fun _ _ _ _ hacc => by simp only [encUnary_apply, List.length_replicate]; exact hacc)
  exact hfold.1.of_enc_eq fun p => by congr 1; exact powCapP_eq_foldl p.1.1 p.1.2 p.2

theorem poly_vecGet :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => vecGet p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let eIn := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hP : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hv : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hpow := poly_powCapP.comp ((hP.prod hb).prod hk)
  exact (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_div' hv hpow) hb).of_enc_eq
    fun _ => rfl

/-- Bundled automaton context `(T', kO, P, invTbl, st, roots)`. -/
abbrev AutCtx := (HornALCHOIQTBox × (ℕ × ℕ)) × (List ℕ × (List Bool × List ℕ))

/-- Bit-string encoding for `AutCtx`. -/
@[expose] def encAutCtx : AutCtx ↪ List Bool :=
  encPair (encPair encHornALCHOIQTBox (encPair encUnary encUnary))
    (encPair (encList encUnary) (encPair encBits (encList encUnary)))

theorem poly_autT : ComputableInPolyTime (fun c : AutCtx => c.1.1) encAutCtx encHornALCHOIQTBox :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)

theorem poly_autKO : ComputableInPolyTime (fun c : AutCtx => c.1.2.1) encAutCtx encUnary :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))

theorem poly_autP : ComputableInPolyTime (fun c : AutCtx => c.1.2.2) encAutCtx encUnary :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))

theorem poly_autInv :
    ComputableInPolyTime (fun c : AutCtx => c.2.1) encAutCtx (encList encUnary) :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)

theorem poly_autSt : ComputableInPolyTime (fun c : AutCtx => c.2.2.1) encAutCtx encBits :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))

theorem poly_autRoots :
    ComputableInPolyTime (fun c : AutCtx => c.2.2.2) encAutCtx (encList encUnary) :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))

theorem poly_autM : ComputableInPolyTime (fun c : AutCtx => c.1.1.concepts.length)
    encAutCtx encUnary :=
  (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_concepts.comp poly_autT)

theorem poly_autN : ComputableInPolyTime (fun c : AutCtx => c.1.1.roles.length)
    encAutCtx encUnary :=
  (ComputableInPolyTime.length_list encNat).comp (poly_alchoiq_roles.comp poly_autT)

theorem poly_autTwoM :
    ComputableInPolyTime (fun c : AutCtx => satTwoM c.1.1.concepts.length c.1.2.2)
      encAutCtx encUnary :=
  (poly_maskTwoPowP.comp (poly_autP.prod poly_autM)).of_enc_eq fun _ => rfl

theorem poly_autTwoN :
    ComputableInPolyTime (fun c : AutCtx => satTwoN c.1.1.roles.length c.1.2.2)
      encAutCtx encUnary :=
  (poly_maskTwoPowP.comp (poly_autP.prod poly_autN)).of_enc_eq fun _ => rfl

theorem poly_autU :
    ComputableInPolyTime (fun c : AutCtx => satU c.1.2.1 c.1.1.concepts.length c.1.2.2)
      encAutCtx encUnary :=
  (ComputableInPolyTime.unary_add' poly_autKO poly_autTwoM).of_enc_eq fun _ => rfl

theorem poly_autNumR :
    ComputableInPolyTime (fun c : AutCtx => c.2.2.2.length) encAutCtx encUnary :=
  (ComputableInPolyTime.length_list encUnary).comp poly_autRoots

theorem poly_numMS {γ : Type} {e : γ ↪ List Bool} {fR fM fN : γ → ℕ}
    (hR : ComputableInPolyTime fR e encUnary) (hM : ComputableInPolyTime fM e encUnary)
    (hN : ComputableInPolyTime fN e encUnary) :
    ComputableInPolyTime (fun x => numMS (fR x) (fM x) (fN x)) e encUnary :=
  (ComputableInPolyTime.unary_add' hR
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hR hM) hN) hM)).of_enc_eq
    fun _ => rfl

theorem poly_autNumMS :
    ComputableInPolyTime
      (fun c : AutCtx =>
        numMS c.2.2.2.length (satTwoM c.1.1.concepts.length c.1.2.2)
          (satTwoN c.1.1.roles.length c.1.2.2))
      encAutCtx encUnary :=
  poly_numMS poly_autNumR poly_autTwoM poly_autTwoN

theorem poly_msParKind {γ : Type} {e : γ ↪ List Bool} {fR fM fN fi : γ → ℕ}
    (hR : ComputableInPolyTime fR e encUnary) (hM : ComputableInPolyTime fM e encUnary)
    (hN : ComputableInPolyTime fN e encUnary) (hi : ComputableInPolyTime fi e encUnary) :
    ComputableInPolyTime (fun x => msParKind (fR x) (fM x) (fN x) (fi x)) e encUnary :=
  (ComputableInPolyTime.unary_div' (ComputableInPolyTime.unary_sub' hi hR)
    (ComputableInPolyTime.unary_mul' hN hM)).of_enc_eq fun _ => rfl

theorem poly_msRMask {γ : Type} {e : γ ↪ List Bool} {fR fM fN fi : γ → ℕ}
    (hR : ComputableInPolyTime fR e encUnary) (hM : ComputableInPolyTime fM e encUnary)
    (hN : ComputableInPolyTime fN e encUnary) (hi : ComputableInPolyTime fi e encUnary) :
    ComputableInPolyTime (fun x => msRMask (fR x) (fM x) (fN x) (fi x)) e encUnary :=
  (ComputableInPolyTime.unary_div'
    (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_sub' hi hR)
      (ComputableInPolyTime.unary_mul' hN hM)) hM).of_enc_eq fun _ => rfl

theorem poly_msYMask {γ : Type} {e : γ ↪ List Bool} {fR fM fi : γ → ℕ}
    (hR : ComputableInPolyTime fR e encUnary) (hM : ComputableInPolyTime fM e encUnary)
    (hi : ComputableInPolyTime fi e encUnary) :
    ComputableInPolyTime (fun x => msYMask (fR x) (fM x) (fi x)) e encUnary :=
  (ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_sub' hi hR) hM).of_enc_eq
    fun _ => rfl

theorem poly_msParU {γ : Type} {e : γ ↪ List Bool} {fkO : γ → ℕ} {fRoots : γ → List ℕ}
    {fpk : γ → ℕ}
    (hkO : ComputableInPolyTime fkO e encUnary)
    (hRoots : ComputableInPolyTime fRoots e (encList encUnary))
    (hpk : ComputableInPolyTime fpk e encUnary) :
    ComputableInPolyTime (fun x => msParU (fkO x) (fRoots x) (fpk x)) e encUnary := by
  have hnumR := (ComputableInPolyTime.length_list encUnary).comp hRoots
  exact (ComputableInPolyTime.ite (poly_unary_lt' hpk hnumR)
    (ComputableInPolyTime.listGetDWithInput hRoots hpk 0)
    (ComputableInPolyTime.unary_add' hkO (ComputableInPolyTime.unary_sub' hpk hnumR))).of_enc_eq
    fun _ => by congr 1; simp only [msParU_def, Function.comp_apply, decide_eq_true_eq]

theorem poly_msNodeU {γ : Type} {e : γ ↪ List Bool} {fkO fM : γ → ℕ} {fRoots : γ → List ℕ}
    {fi : γ → ℕ}
    (hkO : ComputableInPolyTime fkO e encUnary) (hM : ComputableInPolyTime fM e encUnary)
    (hRoots : ComputableInPolyTime fRoots e (encList encUnary))
    (hi : ComputableInPolyTime fi e encUnary) :
    ComputableInPolyTime (fun x => msNodeU (fkO x) (fM x) (fRoots x) (fi x)) e encUnary := by
  have hnumR := (ComputableInPolyTime.length_list encUnary).comp hRoots
  exact (ComputableInPolyTime.ite (poly_unary_lt' hi hnumR)
    (ComputableInPolyTime.listGetDWithInput hRoots hi 0)
    (ComputableInPolyTime.unary_add' hkO (poly_msYMask hnumR hM hi))).of_enc_eq
    fun _ => by congr 1; simp only [msNodeU_def, Function.comp_apply, decide_eq_true_eq]

/-! ### `canonRootsB`, `rootIdxOfInd`, `maskSub` -/

theorem poly_canonRootsB :
    ComputableInPolyTime (fun p : ℕ × List Bool => canonRootsB p.1 p.2)
      (encPair encUnary encBits) (encList encUnary) := by
  let eIn := encPair encUnary encBits
  have hU := ComputableInPolyTime.fst encUnary encBits
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × ℕ) × ℕ =>
        satGetNam q.1.1.1 q.1.1.2 q.2 && satGetEq q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hUq : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hstq : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.1.2) eQ encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hu : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (poly_satGetNam hUq hstq hv) (poly_satGetEq hUq hstq hv hu)
  have hpred : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ =>
        satGetNam q.1.1 q.1.2 q.2 &&
          !(List.range q.2).any fun v => satGetNam q.1.1 q.1.2 v && satGetEq q.1.1 q.1.2 v q.2)
      (encPair eIn encUnary) encBool := by
    let eP := encPair eIn encUnary
    have hUp : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1) eP encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hstp : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2) eP encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hup : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2) eP encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and' (poly_satGetNam hUp hstp hup)
      (poly_bool_not'
        (ComputableInPolyTime.anyWith hinner ComputableInPolyTime.id'
          (ComputableInPolyTime.range.comp hup)))
  exact (ComputableInPolyTime.filterWith hpred ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hU)).of_enc_eq fun _ => rfl

theorem poly_rootIdxOfInd :
    ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ =>
        rootIdxOfInd p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encList encNat) encUnary) (encPair encBits (encList encUnary)))
        encNat) (encOption encUnary) := by
  let eCtx := encPair (encPair (encList encNat) encUnary) (encPair encBits (encList encUnary))
  let eIn := encPair eCtx encNat
  have hO : ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ => p.1.1.1) eIn (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have ha : ComputableInPolyTime
      (fun p : ((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ => p.2) eIn encNat :=
    ComputableInPolyTime.snd _ _
  have hidx := (poly_list_idxOf? encNat).comp (hO.prod ha)
  have hfindTest : ComputableInPolyTime
      (fun q : ((((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ =>
        let r := q.1.1.1.2.2.getD q.2 0
        r == q.1.2 || satGetEq q.1.1.1.1.2 q.1.1.1.2.1 r q.1.2)
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hU : ComputableInPolyTime
        (fun q : ((((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ => q.1.1.1.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hst : ComputableInPolyTime
        (fun q : ((((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ => q.1.1.1.2.1)
        eQ encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hroots : ComputableInPolyTime
        (fun q : ((((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ => q.1.1.1.2.2)
        eQ (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hia : ComputableInPolyTime
        (fun q : ((((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime
        (fun q : ((((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hr := ComputableInPolyTime.listGetDWithInput hroots hi 0
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.unary_beq hr hia)
      (poly_satGetEq hU hst hr hia)
  have hfind : ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ =>
        (List.range q.1.1.2.2.length).find? fun i =>
          let r := q.1.1.2.2.getD i 0
          r == q.2 || satGetEq q.1.1.1.2 q.1.1.2.1 r q.2)
      (encPair eIn encUnary) (encOption encUnary) := by
    let eQ := encPair eIn encUnary
    have hroots : ComputableInPolyTime
        (fun q : (((List ℕ × ℕ) × (List Bool × List ℕ)) × ℕ) × ℕ => q.1.1.2.2)
        eQ (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    exact ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hroots))
      hfindTest
  have hia0 := ComputableInPolyTime.optionGetDWithInput hidx
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hres := ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hidx)
    (hfind.comp (ComputableInPolyTime.id'.prod hia0))
    (ComputableInPolyTime.const (encOut := encOption encUnary) none)
  exact hres.of_enc_eq fun p => by
    congr 1
    dsimp only [rootIdxOfInd_def]
    cases h : p.1.1.1.idxOf? p.2 <;> simp [h]

theorem poly_maskSub :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => maskSub p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encBool := by
  let eIn := encPair (encPair encUnary encUnary) encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => !maskBit q.1.1.2 q.2 || maskBit q.1.2 q.2)
      (encPair eIn encUnary) encBool := by
    let eQ := encPair eIn encUnary
    have ha : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_or'
      (poly_bool_not' (poly_maskBit.comp (ha.prod hi)))
      (poly_maskBit.comp (hb.prod hi))
  exact (ComputableInPolyTime.allWith hbody ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hk)).of_enc_eq fun _ => rfl

/-! ### `isMaxChildB`, `notBlockedByNamedB`, `notBlockedByParentB`, `mStepB`, `reachMSB` -/

theorem poly_isMaxChildB :
    ComputableInPolyTime
      (fun p : AutCtx × (ℕ × (ℕ × ℕ)) =>
        isMaxChildB p.1.1.2.1 p.1.1.1.concepts.length p.1.1.1.roles.length p.1.1.2.2
          p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encAutCtx (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eIn := encPair encAutCtx (encPair encUnary (encPair encUnary encUnary))
  have hc := ComputableInPolyTime.fst encAutCtx (encPair encUnary (encPair encUnary encUnary))
  have hu : ComputableInPolyTime (fun p : AutCtx × (ℕ × (ℕ × ℕ)) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hR : ComputableInPolyTime (fun p : AutCtx × (ℕ × (ℕ × ℕ)) => p.2.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hY : ComputableInPolyTime (fun p : AutCtx × (ℕ × (ℕ × ℕ)) => p.2.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hY'Body : ComputableInPolyTime
      (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.concepts.length; let n := c.1.1.roles.length
        let U := satU c.1.2.1 m c.1.2.2
        if satGetRls U m n c.2.2.1 q.1.2 q.1.1.2.1 (c.1.2.1 + q.2) &&
            maskSub n q.1.1.2.2.1 q.1.2 && maskSub m q.1.1.2.2.2 q.2 then
          (q.1.2 == q.1.1.2.2.1) && (q.2 == q.1.1.2.2.2)
        else true)
      (encPair (encPair eIn encUnary) encUnary) encBool := by
    let eQ := encPair (encPair eIn encUnary) encUnary
    have hcq : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.1) eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hRq : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.2.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hYq : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.1.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _))))
    have hR' : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hY' : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetRls (poly_autU.comp hcq) (poly_autM.comp hcq) (poly_autN.comp hcq)
          (poly_autSt.comp hcq) hR' huq
          (ComputableInPolyTime.unary_add' (poly_autKO.comp hcq) hY'))
        (poly_maskSub.comp (((poly_autN.comp hcq).prod hRq).prod hR')))
      (poly_maskSub.comp (((poly_autM.comp hcq).prod hYq).prod hY'))
    exact ComputableInPolyTime.ite hcond
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hR' hRq)
        (ComputableInPolyTime.unary_beq hY' hYq))
      (ComputableInPolyTime.const (encOut := encBool) true)
  have hR'Body : ComputableInPolyTime
      (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × ℕ =>
        let c := q.1.1; let m := c.1.1.concepts.length; let n := c.1.1.roles.length
        let twoM := satTwoM m c.1.2.2; let U := satU c.1.2.1 m c.1.2.2
        (List.range twoM).all fun Y' =>
          if satGetRls U m n c.2.2.1 q.2 q.1.2.1 (c.1.2.1 + Y') &&
              maskSub n q.1.2.2.1 q.2 && maskSub m q.1.2.2.2 Y' then
            (q.2 == q.1.2.2.1) && (Y' == q.1.2.2.2)
          else true)
      (encPair eIn encUnary) encBool := by
    have hcq : ComputableInPolyTime (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × ℕ => q.1.1)
        (encPair eIn encUnary) encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.allWith hY'Body ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_autTwoM.comp hcq))
  have hkY := ComputableInPolyTime.unary_add' (poly_autKO.comp hc) hY
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (poly_satGetRls (poly_autU.comp hc) (poly_autM.comp hc) (poly_autN.comp hc)
        (poly_autSt.comp hc) hR hu hkY)
      (poly_bool_not' (poly_satGetNam (poly_autU.comp hc) (poly_autSt.comp hc) hkY)))
    (ComputableInPolyTime.allWith hR'Body ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (poly_autTwoN.comp hc)))).of_enc_eq fun _ => rfl

theorem poly_notBlockedByNamedB :
    ComputableInPolyTime
      (fun p : AutCtx × (ℕ × (ℕ × ℕ)) =>
        notBlockedByNamedB p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encAutCtx (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eIn := encPair encAutCtx (encPair encUnary (encPair encUnary encUnary))
  have hc := ComputableInPolyTime.fst encAutCtx (encPair encUnary (encPair encUnary encUnary))
  have hvBody : ComputableInPolyTime
      (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ =>
        let c := q.1.1.1; let m := c.1.1.concepts.length; let U := satU c.1.2.1 m c.1.2.2
        !(satGetRol U m c.2.2.1 q.1.2.1 q.1.1.2.1 q.2 &&
          satGetCon U c.2.2.1 q.1.2.2 q.2 && satGetNam U c.2.2.1 q.2))
      (encPair (encPair eIn (encPair encUnary encUnary)) encUnary) encBool := by
    let eQ := encPair (encPair eIn (encPair encUnary encUnary)) encUnary
    have hcq : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => q.1.1.1) eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have huq : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => q.1.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hjr : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hid : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => q.1.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hv : ComputableInPolyTime
        (fun q : ((AutCtx × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact poly_bool_not'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (poly_satGetRol (poly_autU.comp hcq) (poly_autM.comp hcq) (poly_autSt.comp hcq)
            hjr huq hv)
          (poly_satGetCon (poly_autU.comp hcq) (poly_autSt.comp hcq) hid hv))
        (poly_satGetNam (poly_autU.comp hcq) (poly_autSt.comp hcq) hv))
  have haxBody : ComputableInPolyTime
      (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.concepts.length; let U := satU c.1.2.1 m c.1.2.2
        match q.2 with
        | .func cf r d =>
          match c.1.1.concepts.idxOf? cf, c.1.1.roles.idxOf? r, c.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            if satGetCon U c.2.2.1 ic q.1.2.1 && maskBit q.1.2.2.1 jr &&
                satGetCon U c.2.2.1 id (c.1.2.1 + q.1.2.2.2) then
              (List.range U).all fun v =>
                !(satGetRol U m c.2.2.1 jr q.1.2.1 v &&
                  satGetCon U c.2.2.1 id v && satGetNam U c.2.2.1 v)
            else true
          | _, _, _ => true
        | _ => true)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq : ComputableInPolyTime
        (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.1) eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp hcu
    have huq : ComputableInPolyTime
        (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)
    have hRq : ComputableInPolyTime
        (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.2.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have hYq : ComputableInPolyTime
        (fun q : (AutCtx × (ℕ × (ℕ × ℕ))) × HornALCHOIQAxiom => q.1.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have hcon := poly_alchoiq_concepts.comp (poly_autT.comp hcq)
    have hrol := poly_alchoiq_roles.comp (poly_autT.comp hcq)
    have ho1 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg1.comp hax))
    have ho2 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg2.comp hax))
    have ho3 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg3.comp hax))
    have hic := ComputableInPolyTime.optionGetDWithInput ho1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjr := ComputableInPolyTime.optionGetDWithInput ho2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hid := ComputableInPolyTime.optionGetDWithInput ho3
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hisFunc := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq (poly_axTag.comp hax)
        (ComputableInPolyTime.const (encOut := encUnary) 3))
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho1)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho2)
          (ComputableInPolyTime.optionIsSome ho3)))
    have hguard := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (poly_satGetCon (poly_autU.comp hcq) (poly_autSt.comp hcq) hic huq)
        (poly_maskBit.comp (hRq.prod hjr)))
      (poly_satGetCon (poly_autU.comp hcq) (poly_autSt.comp hcq) hid
        (ComputableInPolyTime.unary_add' (poly_autKO.comp hcq) hYq))
    have hallV := ComputableInPolyTime.allWith hvBody (hcu.prod (hjr.prod hid))
      (ComputableInPolyTime.range.comp (poly_autU.comp hcq))
    have hres := ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and' hisFunc hguard) hallV
      (ComputableInPolyTime.const (encOut := encBool) true)
    exact hres.of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨c, u, R, Y⟩, ax⟩
      cases ax with
      | func cf r d =>
        dsimp only [Function.comp_apply, axTag_eq1, axTag_eq2, axTag_eq3, axTag_eq4, axTag_eq5,
          axTag_eq6, axTag_eq7, axArg1_eq1, axArg1_eq2, axArg1_eq3, axArg1_eq4, axArg1_eq5,
          axArg1_eq6, axArg1_eq7, axArg2_eq1, axArg2_eq2, axArg2_eq3, axArg2_eq4, axArg2_eq5,
          axArg2_eq6, axArg2_eq7, axArg3_eq1, axArg3_eq2, axArg3_eq3]
        rcases Option.eq_none_or_eq_some (c.1.1.concepts.idxOf? cf) with h1 | ⟨ic, h1⟩
        · simp [h1]
        rcases Option.eq_none_or_eq_some (c.1.1.roles.idxOf? r) with h2 | ⟨jr, h2⟩
        · simp [h1, h2]
        rcases Option.eq_none_or_eq_some (c.1.1.concepts.idxOf? d) with h3 | ⟨id, h3⟩
        · simp [h1, h2, h3]
        simp [h1, h2, h3]
      | _ => simp [axTag_eq1, axTag_eq2, axTag_eq3, axTag_eq5, axTag_eq6, axTag_eq7]
  exact (ComputableInPolyTime.allWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_autT.comp hc))).of_enc_eq fun _ => rfl

theorem poly_notBlockedByParentB :
    ComputableInPolyTime
      (fun p : AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) =>
        notBlockedByParentB p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1
          p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encAutCtx
        (encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary))))
      encBool := by
  let eIn := encPair encAutCtx
    (encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary)))
  have hc := ComputableInPolyTime.fst encAutCtx
    (encPair (encPair encUnary encUnary) (encPair encUnary (encPair encUnary encUnary)))
  have haxBody : ComputableInPolyTime
      (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom =>
        let c := q.1.1; let m := c.1.1.concepts.length; let U := satU c.1.2.1 m c.1.2.2
        match q.2 with
        | .func cf r d =>
          match c.1.1.concepts.idxOf? cf, c.1.1.roles.idxOf? r, c.1.1.concepts.idxOf? d with
          | some ic, some jr, some id =>
            let invJr := c.2.1.getD jr 0
            !(satGetCon U c.2.2.1 ic q.1.2.2.1 && maskBit q.1.2.1.2 invJr &&
              satGetCon U c.2.2.1 id q.1.2.1.1 && maskBit q.1.2.2.2.1 jr &&
              satGetCon U c.2.2.1 id (c.1.2.1 + q.1.2.2.2.2))
          | _, _, _ => true
        | _ => true)
      (encPair eIn encHornALCHOIQAxiom) encBool := by
    let eQ := encPair eIn encHornALCHOIQAxiom
    have hcu := ComputableInPolyTime.fst eIn encHornALCHOIQAxiom
    have hcq : ComputableInPolyTime
        (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom => q.1.1)
        eQ encAutCtx := (ComputableInPolyTime.fst _ _).comp hcu
    have hpu : ComputableInPolyTime
        (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom => q.1.2.1.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have hRp : ComputableInPolyTime
        (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom => q.1.2.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have huq : ComputableInPolyTime
        (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom => q.1.2.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hcu))
    have hRq : ComputableInPolyTime
        (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom => q.1.2.2.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)))
    have hYq : ComputableInPolyTime
        (fun q : (AutCtx × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))) × HornALCHOIQAxiom => q.1.2.2.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcu)))
    have hax := ComputableInPolyTime.snd eIn encHornALCHOIQAxiom
    have hcon := poly_alchoiq_concepts.comp (poly_autT.comp hcq)
    have hrol := poly_alchoiq_roles.comp (poly_autT.comp hcq)
    have ho1 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg1.comp hax))
    have ho2 := (poly_list_idxOf? encNat).comp (hrol.prod (poly_axArg2.comp hax))
    have ho3 := (poly_list_idxOf? encNat).comp (hcon.prod (poly_axArg3.comp hax))
    have hic := ComputableInPolyTime.optionGetDWithInput ho1
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hjr := ComputableInPolyTime.optionGetDWithInput ho2
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hid := ComputableInPolyTime.optionGetDWithInput ho3
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hisFunc := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq (poly_axTag.comp hax)
        (ComputableInPolyTime.const (encOut := encUnary) 3))
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho1)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome ho2)
          (ComputableInPolyTime.optionIsSome ho3)))
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_autInv.comp hcq) hjr 0
    have hblk := poly_bool_not'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (poly_satGetCon (poly_autU.comp hcq) (poly_autSt.comp hcq) hic huq)
              (poly_maskBit.comp (hRp.prod hinvJr)))
            (poly_satGetCon (poly_autU.comp hcq) (poly_autSt.comp hcq) hid hpu))
          (poly_maskBit.comp (hRq.prod hjr)))
        (poly_satGetCon (poly_autU.comp hcq) (poly_autSt.comp hcq) hid
          (ComputableInPolyTime.unary_add' (poly_autKO.comp hcq) hYq)))
    have hres := ComputableInPolyTime.ite hisFunc hblk
      (ComputableInPolyTime.const (encOut := encBool) true)
    exact hres.of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨c, ⟨pu, Rp⟩, u, R, Y⟩, ax⟩
      cases ax with
      | func cf r d =>
        dsimp only [Function.comp_apply, axTag_eq1, axTag_eq2, axTag_eq3, axTag_eq4, axTag_eq5,
          axTag_eq6, axTag_eq7, axArg1_eq1, axArg1_eq2, axArg1_eq3, axArg1_eq4, axArg1_eq5,
          axArg1_eq6, axArg1_eq7, axArg2_eq1, axArg2_eq2, axArg2_eq3, axArg2_eq4, axArg2_eq5,
          axArg2_eq6, axArg2_eq7, axArg3_eq1, axArg3_eq2, axArg3_eq3]
        rcases Option.eq_none_or_eq_some (c.1.1.concepts.idxOf? cf) with h1 | ⟨ic, h1⟩
        · simp [h1]
        rcases Option.eq_none_or_eq_some (c.1.1.roles.idxOf? r) with h2 | ⟨jr, h2⟩
        · simp [h1, h2]
        rcases Option.eq_none_or_eq_some (c.1.1.concepts.idxOf? d) with h3 | ⟨id, h3⟩
        · simp [h1, h2, h3]
        simp [h1, h2, h3]
      | _ => simp [axTag_eq1, axTag_eq2, axTag_eq3, axTag_eq5, axTag_eq6, axTag_eq7]
  exact (ComputableInPolyTime.allWith haxBody ComputableInPolyTime.id'
    (poly_alchoiq_axioms.comp (poly_autT.comp hc))).of_enc_eq fun _ => rfl

theorem poly_mStepB :
    ComputableInPolyTime
      (fun p : AutCtx × (ℕ × ℕ) =>
        mStepB p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair encAutCtx (encPair encUnary encUnary)) encBool := by
  let eIn := encPair encAutCtx (encPair encUnary encUnary)
  have hc := ComputableInPolyTime.fst encAutCtx (encPair encUnary encUnary)
  have hi1 : ComputableInPolyTime (fun p : AutCtx × (ℕ × ℕ) => p.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hi2 : ComputableInPolyTime (fun p : AutCtx × (ℕ × ℕ) => p.2.2) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hnumR := poly_autNumR.comp hc
  have htwoM := poly_autTwoM.comp hc
  have htwoN := poly_autTwoN.comp hc
  have hpk2 := poly_msParKind hnumR htwoM htwoN hi2
  have hR2 := poly_msRMask hnumR htwoM htwoN hi2
  have hY2 := poly_msYMask hnumR htwoM hi2
  have hu1Root := ComputableInPolyTime.listGetDWithInput (poly_autRoots.comp hc) hi1 0
  have hbrRoot := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq hpk2 hi1)
      (poly_isMaxChildB.comp (hc.prod (hu1Root.prod (hR2.prod hY2)))))
    (poly_notBlockedByNamedB.comp (hc.prod (hu1Root.prod (hR2.prod hY2))))
  have hpk1 := poly_msParKind hnumR htwoM htwoN hi1
  have hR1 := poly_msRMask hnumR htwoM htwoN hi1
  have hY1 := poly_msYMask hnumR htwoM hi1
  have hu1Anon := ComputableInPolyTime.unary_add' (poly_autKO.comp hc) hY1
  have hpu1 := poly_msParU (poly_autKO.comp hc) (poly_autRoots.comp hc) hpk1
  have hbrAnon := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hpk2 (ComputableInPolyTime.unary_add' hnumR hY1))
        (poly_isMaxChildB.comp (hc.prod (hu1Anon.prod (hR2.prod hY2)))))
      (poly_notBlockedByNamedB.comp (hc.prod (hu1Anon.prod (hR2.prod hY2)))))
    (poly_notBlockedByParentB.comp
      (hc.prod ((hpu1.prod hR1).prod (hu1Anon.prod (hR2.prod hY2)))))
  exact (ComputableInPolyTime.ite (poly_unary_lt' hi2 hnumR)
    (ComputableInPolyTime.const (encOut := encBool) false)
    (ComputableInPolyTime.ite (poly_unary_lt' hi1 hnumR) hbrRoot hbrAnon)).of_enc_eq fun _ => by
      congr 1; simp only [mStepB_def, Function.comp_apply, decide_eq_true_eq]

theorem poly_reachMSB :
    ComputableInPolyTime
      (fun c : AutCtx => reachMSB c.1.1 c.1.2.1 c.1.2.2 c.2.1 c.2.2.1 c.2.2.2)
      encAutCtx encBits := by
  let ePar := encAutCtx
  have hinner : ComputableInPolyTime
      (fun q : ((AutCtx × List Bool) × ℕ) × ℕ =>
        q.1.1.2.getD q.2 false &&
          mStepB q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.1 q.1.1.1.2.2.1
            q.1.1.1.2.2.2 q.2 q.1.2)
      (encPair (encPair (encPair ePar encBits) encUnary) encUnary) encBool := by
    let eQ := encPair (encPair (encPair ePar encBits) encUnary) encUnary
    have hc : ComputableInPolyTime (fun q : ((AutCtx × List Bool) × ℕ) × ℕ => q.1.1.1)
        eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hcur : ComputableInPolyTime (fun q : ((AutCtx × List Bool) × ℕ) × ℕ => q.1.1.2)
        eQ encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hidx : ComputableInPolyTime (fun q : ((AutCtx × List Bool) × ℕ) × ℕ => q.1.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hprev : ComputableInPolyTime (fun q : ((AutCtx × List Bool) × ℕ) × ℕ => q.2)
        eQ encUnary := ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput hcur hprev false)
      (poly_mStepB.comp (hc.prod (hprev.prod hidx)))
  have hcell : ComputableInPolyTime
      (fun q : (AutCtx × List Bool) × ℕ =>
        decide (q.2 < q.1.1.2.2.2.length) ||
        (List.range (numMS q.1.1.2.2.2.length
          (satTwoM q.1.1.1.1.concepts.length q.1.1.1.2.2)
          (satTwoN q.1.1.1.1.roles.length q.1.1.1.2.2))).any fun prev =>
          q.1.2.getD prev false &&
            mStepB q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 prev q.2)
      (encPair (encPair ePar encBits) encUnary) encBool := by
    let eQ := encPair (encPair ePar encBits) encUnary
    have hc : ComputableInPolyTime (fun q : (AutCtx × List Bool) × ℕ => q.1.1) eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hidx : ComputableInPolyTime (fun q : (AutCtx × List Bool) × ℕ => q.2) eQ encUnary :=
      ComputableInPolyTime.snd _ _
    exact ComputableInPolyTime.bool_or' (poly_unary_lt' hidx (poly_autNumR.comp hc))
      (ComputableInPolyTime.anyWith hinner ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (poly_autNumMS.comp hc)))
  have hstep : ComputableInPolyTime
      (fun q : AutCtx × List Bool =>
        (List.range (numMS q.1.2.2.2.length
          (satTwoM q.1.1.1.concepts.length q.1.1.2.2)
          (satTwoN q.1.1.1.roles.length q.1.1.2.2))).map fun idx =>
          decide (idx < q.1.2.2.2.length) ||
          (List.range (numMS q.1.2.2.2.length
            (satTwoM q.1.1.1.concepts.length q.1.1.2.2)
            (satTwoN q.1.1.1.roles.length q.1.1.2.2))).any fun prev =>
            q.2.getD prev false &&
              mStepB q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2.1 q.1.2.2.2 prev idx)
      (encPair ePar encBits) encBits := by
    have toBits := (bits_encList_polyTime encBool).2
    have hrange := ComputableInPolyTime.range.comp
      (poly_autNumMS.comp (ComputableInPolyTime.fst ePar encBits))
    exact toBits.comp (ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id' hrange)
  exact (poly_boolFixpoint ComputableInPolyTime.id' poly_autNumMS hstep).of_enc_eq fun _ => by
    congr 1

/-! ### Four NFA Edge Predicates (`edgeDownB`, `edgeUpB`, `edgeNamedB`, `edgeNamedToAnonB`) -/

private abbrev NFAEdge := ℕ × (Option ℕ × ℕ)
private def encNFAEdge : NFAEdge ↪ List Bool :=
  encPair encUnary (encPair (encOption encNat) encUnary)

theorem poly_edgeDownB :
    ComputableInPolyTime
      (fun p : (HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ)) =>
        edgeDownB p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encHornALCHOIQTBox encRoleNFA)
        (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eIn := encPair (encPair encHornALCHOIQTBox encRoleNFA)
    (encPair encUnary (encPair encUnary encUnary))
  have hA : ComputableInPolyTime
      (fun p : (HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ)) => p.1.2) eIn encRoleNFA :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge =>
        (q.2.1 == q.1.2.2.1) && (q.2.2.2 == q.1.2.2.2) &&
        match q.2.2.1 with
        | none => false
        | some r => match q.1.1.1.roles.idxOf? r with
          | none => false
          | some jr => maskBit q.1.2.1 jr)
      (encPair eIn encNFAEdge) encBool := by
    let eQ := encPair eIn encNFAEdge
    have hT : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.1.1)
        eQ encHornALCHOIQTBox :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hR : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hp1 : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.2.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp2 : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.2.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have he1 : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hel : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.2.2.1)
        eQ (encOption encNat) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have he2 : ComputableInPolyTime
        (fun q : ((HornALCHOIQTBox × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have hr := ComputableInPolyTime.optionGetDWithInput hel
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hojr := (poly_list_idxOf? encNat).comp ((poly_alchoiq_roles.comp hT).prod hr)
    have hjr := ComputableInPolyTime.optionGetDWithInput hojr
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hlbl := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hel)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hojr)
        (poly_maskBit.comp (hR.prod hjr)))
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq he1 hp1)
        (ComputableInPolyTime.unary_beq he2 hp2)) hlbl).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨⟨T', A⟩, R, p1, p2⟩, a, lbl, b⟩
      cases lbl with
      | none => simp
      | some r => cases h : T'.roles.idxOf? r <;> simp [h]
  exact (ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
    (poly_nfa_edges.comp hA)).of_enc_eq fun _ => rfl

theorem poly_edgeUpB :
    ComputableInPolyTime
      (fun p : ((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ)) =>
        edgeUpB p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encHornALCHOIQTBox (encList encUnary)) encRoleNFA)
        (encPair encUnary (encPair encUnary encUnary))) encBool := by
  let eIn := encPair (encPair (encPair encHornALCHOIQTBox (encList encUnary)) encRoleNFA)
    (encPair encUnary (encPair encUnary encUnary))
  have hA : ComputableInPolyTime
      (fun p : ((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ)) => p.1.2) eIn encRoleNFA :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge =>
        (q.2.1 == q.1.2.2.1) && (q.2.2.2 == q.1.2.2.2) &&
        match q.2.2.1 with
        | none => false
        | some r => match q.1.1.1.1.roles.idxOf? r with
          | none => false
          | some jr => maskBit q.1.2.1 (q.1.1.1.2.getD jr 0))
      (encPair eIn encNFAEdge) encBool := by
    let eQ := encPair eIn encNFAEdge
    have hT : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.1.1.1)
        eQ encHornALCHOIQTBox :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hinv : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.1.1.2)
        eQ (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hR : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hp1 : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.2.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp2 : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.1.2.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have he1 : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.2.1)
        eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hel : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.2.2.1)
        eQ (encOption encNat) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have he2 : ComputableInPolyTime
        (fun q : (((HornALCHOIQTBox × List ℕ) × RoleNFA) × (ℕ × (ℕ × ℕ))) × NFAEdge => q.2.2.2)
        eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have hr := ComputableInPolyTime.optionGetDWithInput hel
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hojr := (poly_list_idxOf? encNat).comp ((poly_alchoiq_roles.comp hT).prod hr)
    have hjr := ComputableInPolyTime.optionGetDWithInput hojr
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hlbl := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hel)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hojr)
        (poly_maskBit.comp (hR.prod (ComputableInPolyTime.listGetDWithInput hinv hjr 0))))
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq he1 hp1)
        (ComputableInPolyTime.unary_beq he2 hp2)) hlbl).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨⟨⟨T', inv⟩, A⟩, R, p1, p2⟩, a, lbl, b⟩
      cases lbl with
      | none => simp
      | some r => cases h : T'.roles.idxOf? r <;> simp [h]
  exact (ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
    (poly_nfa_edges.comp hA)).of_enc_eq fun _ => rfl

theorem poly_edgeNamedB :
    ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        edgeNamedB p.1.1.1.1 (satU p.1.1.1.2.1 p.1.1.1.1.concepts.length p.1.1.1.2.2)
          p.1.1.2.2.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encAutCtx encRoleNFA)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) encBool := by
  let eIn := encPair (encPair encAutCtx encRoleNFA)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hA : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ)) => p.1.2) eIn encRoleNFA :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge =>
        let c := q.1.1.1; let m := c.1.1.concepts.length; let U := satU c.1.2.1 m c.1.2.2
        (q.2.1 == q.1.2.2.1) && (q.2.2.2 == q.1.2.2.2) &&
        match q.2.2.1 with
        | none => false
        | some r => match c.1.1.roles.idxOf? r with
          | none => false
          | some jr => satGetRol U m c.2.2.1 jr q.1.2.1.1 q.1.2.1.2)
      (encPair eIn encNFAEdge) encBool := by
    let eQ := encPair eIn encNFAEdge
    have hc : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.1.1) eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hu1 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.1.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hu2 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp1 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp2 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have he1 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hel : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.2.2.1)
        eQ (encOption encNat) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have he2 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have hr := ComputableInPolyTime.optionGetDWithInput hel
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hojr := (poly_list_idxOf? encNat).comp
      ((poly_alchoiq_roles.comp (poly_autT.comp hc)).prod hr)
    have hjr := ComputableInPolyTime.optionGetDWithInput hojr
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hlbl := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hel)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hojr)
        (poly_satGetRol (poly_autU.comp hc) (poly_autM.comp hc) (poly_autSt.comp hc) hjr hu1 hu2))
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq he1 hp1)
        (ComputableInPolyTime.unary_beq he2 hp2)) hlbl).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨⟨c, A⟩, ⟨u1, u2⟩, p1, p2⟩, a, lbl, b⟩
      cases lbl with
      | none => simp
      | some r => cases h : c.1.1.roles.idxOf? r <;> simp [h]
  exact (ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
    (poly_nfa_edges.comp hA)).of_enc_eq fun _ => rfl

theorem poly_edgeNamedToAnonB :
    ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        edgeNamedToAnonB p.1.1.1.1 p.1.1.1.2.1
          (satU p.1.1.1.2.1 p.1.1.1.1.concepts.length p.1.1.1.2.2)
          p.1.1.2.1 p.1.1.2.2.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encPair encAutCtx encRoleNFA)
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) encBool := by
  let eIn := encPair (encPair encAutCtx encRoleNFA)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hA : ComputableInPolyTime
      (fun p : (AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ)) => p.1.2) eIn encRoleNFA :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody : ComputableInPolyTime
      (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge =>
        let c := q.1.1.1; let m := c.1.1.concepts.length; let U := satU c.1.2.1 m c.1.2.2
        (q.2.1 == q.1.2.2.1) && (q.2.2.2 == q.1.2.2.2) &&
        match q.2.2.1 with
        | none => false
        | some r => match c.1.1.roles.idxOf? r with
          | none => false
          | some jr => satGetRol U m c.2.2.1 (c.2.1.getD jr 0) (c.1.2.1 + q.1.2.1.2) q.1.2.1.1)
      (encPair eIn encNFAEdge) encBool := by
    let eQ := encPair eIn encNFAEdge
    have hc : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.1.1) eQ encAutCtx :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))
    have hu1 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.1.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hY : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.1.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp1 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp2 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.1.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have he1 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.2.1) eQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hel : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.2.2.1)
        eQ (encOption encNat) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have he2 : ComputableInPolyTime
        (fun q : ((AutCtx × RoleNFA) × ((ℕ × ℕ) × (ℕ × ℕ))) × NFAEdge => q.2.2.2) eQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _))
    have hr := ComputableInPolyTime.optionGetDWithInput hel
      (ComputableInPolyTime.const (encOut := encNat) 0)
    have hojr := (poly_list_idxOf? encNat).comp
      ((poly_alchoiq_roles.comp (poly_autT.comp hc)).prod hr)
    have hjr := ComputableInPolyTime.optionGetDWithInput hojr
      (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hinvJr := ComputableInPolyTime.listGetDWithInput (poly_autInv.comp hc) hjr 0
    have hkY := ComputableInPolyTime.unary_add' (poly_autKO.comp hc) hY
    have hlbl := ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hel)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.optionIsSome hojr)
        (poly_satGetRol (poly_autU.comp hc) (poly_autM.comp hc) (poly_autSt.comp hc)
          hinvJr hkY hu1))
    exact (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_beq he1 hp1)
        (ComputableInPolyTime.unary_beq he2 hp2)) hlbl).of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨⟨c, A⟩, ⟨u1, Y⟩, p1, p2⟩, a, lbl, b⟩
      cases lbl with
      | none => simp
      | some r => cases h : c.1.1.roles.idxOf? r <;> simp [h]
  exact (ComputableInPolyTime.anyWith hbody ComputableInPolyTime.id'
    (poly_nfa_edges.comp hA)).of_enc_eq fun _ => rfl

end Papers.arxiv_2203_09361
