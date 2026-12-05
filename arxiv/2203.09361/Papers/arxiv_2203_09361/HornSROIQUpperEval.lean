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

public import Papers.arxiv_2203_09361.HornSROIQUpperEvalCQComp
public import Papers.arxiv_2203_09361.HornSROIQUpperEvalCQPoly
public import Papers.arxiv_2203_09361.PDDLEvalBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Level Stack Evaluator for Horn-$\mathcal{SROIQ}$ ECQs

Defines bit-level UCQ decoding (`decodeTermBits`, `decodeCQAtomBits`, `decodeCQBits`,
`decodeUCQBits`) and a bounded-step stack evaluator `evalECQStack` for epistemic conjunctive
queries (`ECQ`) over a precomputed Horn-$\mathcal{SROIQ}$ saturation/automaton context
`EvalCQCtx`, proving exact semantic equivalence `evalECQStack_iff_eval` and polynomial-time
computability `poly_evalECQStack` in the unary step budget `steps` and padding `P`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Bit-Level Decoders for `Term`, `CQAtom`, `CQ`, and `UCQ` -/

/-- Decode a serialized `Term` bitstring. -/
@[expose]
def decodeTermBits (bs : List Bool) : Term :=
  if bs.getD 0 false then .const (bitsToNat (bs.drop 1)) else .var (bitsToNat (bs.drop 1))

theorem decodeTermBits_encTerm (t : Term) : decodeTermBits (encTerm t) = t := by
  cases t with
  | var v =>
    change decodeTermBits (false :: encNat v) = .var v
    simp [decodeTermBits, encNat_apply, bitsToNat_bits]
  | const c =>
    change decodeTermBits (true :: encNat c) = .const c
    simp [decodeTermBits, encNat_apply, bitsToNat_bits]

theorem poly_decodeTermBits : ComputableInPolyTime decodeTermBits encBits encTerm := by
  have hb0 := ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) false
  have hn := poly_bitsToNat.comp
    (ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1))
  have hbits := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.ite hb0
      (ComputableInPolyTime.const (encOut := encBits) [true])
      (ComputableInPolyTime.const (encOut := encBits) [false]))
    ((ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl).comp hn)
  exact hbits.of_enc_eq fun bs => by
    dsimp only [Function.comp_apply, decodeTermBits, encTerm_def, mkEnc_def,
      Function.Embedding.coeFn_mk]
    cases bs.getD 0 false <;> rfl

/-- Decode a serialized `CQAtom` bitstring. -/
@[expose]
def decodeCQAtomBits (bs : List Bool) : CQAtom :=
  let b0 := bs.getD 0 false
  let b1 := bs.getD 1 false
  let body := bs.drop 2
  if !b0 then
    if !b1 then .top (decodeTermBits body) else .bot (decodeTermBits body)
  else
    let pid := bitsToNat (unframe body)
    let rest := dropFrame body
    if !b1 then .concept pid (decodeTermBits rest)
    else .role pid (decodeTermBits (unframe rest)) (decodeTermBits (dropFrame rest))

theorem decodeCQAtomBits_encCQAtom (a : CQAtom) : decodeCQAtomBits (encCQAtom a) = a := by
  cases a with
  | top t =>
    change decodeCQAtomBits (false :: false :: encTerm t) = .top t
    simp [decodeCQAtomBits, decodeTermBits_encTerm]
  | bot t =>
    change decodeCQAtomBits (false :: true :: encTerm t) = .bot t
    simp [decodeCQAtomBits, decodeTermBits_encTerm]
  | concept c t =>
    change decodeCQAtomBits (true :: false :: encPair encNat encTerm (c, t)) = .concept c t
    simp [decodeCQAtomBits, encPair_apply, unframe_frame_append, dropFrame_frame_append,
      encNat_apply, bitsToNat_bits, decodeTermBits_encTerm]
  | role r t₁ t₂ =>
    change decodeCQAtomBits
      (true :: true :: encPair encNat (encPair encTerm encTerm) (r, (t₁, t₂))) = .role r t₁ t₂
    simp [decodeCQAtomBits, encPair_apply, unframe_frame_append, dropFrame_frame_append,
      encNat_apply, bitsToNat_bits, decodeTermBits_encTerm]

theorem poly_decodeCQAtomBits : ComputableInPolyTime decodeCQAtomBits encBits encCQAtom := by
  have hb0 := ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) false
  have hb1 := ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) false
  have hbody := ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
    (ComputableInPolyTime.const 2)
  have htermBits : ComputableInPolyTime (fun t : Term => encTerm t) encTerm encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnatBits : ComputableInPolyTime (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hdtBody := htermBits.comp (poly_decodeTermBits.comp hbody)
  have htop := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, false]) hdtBody
  have hbot := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [false, true]) hdtBody
  have hpid := hnatBits.comp (poly_bitsToNat.comp (ComputableInPolyTime.unframe.comp hbody))
  have hrest := ComputableInPolyTime.dropFrame.comp hbody
  have hcon := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [true, false])
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hpid)
      (htermBits.comp (poly_decodeTermBits.comp hrest)))
  have hrol := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const (encOut := encBits) [true, true])
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hpid)
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.frame.comp
          (htermBits.comp (poly_decodeTermBits.comp (ComputableInPolyTime.unframe.comp hrest))))
        (htermBits.comp (poly_decodeTermBits.comp (ComputableInPolyTime.dropFrame.comp hrest)))))
  have hall := ComputableInPolyTime.ite (poly_bool_not' hb0)
    (ComputableInPolyTime.ite (poly_bool_not' hb1) htop hbot)
    (ComputableInPolyTime.ite (poly_bool_not' hb1) hcon hrol)
  exact hall.of_enc_eq fun bs => by
    dsimp only [Function.comp_apply, decodeCQAtomBits, encCQAtom_def, mkEnc_def,
      Function.Embedding.coeFn_mk]
    cases bs.getD 0 false <;> cases bs.getD 1 false <;> rfl

/-- Decode a serialized `CQ` bitstring. -/
@[expose]
def decodeCQBits (bs : List Bool) : CQ :=
  ⟨(splitFrames (unframe bs)).map bitsToNat,
   (splitFrames (dropFrame bs)).map decodeCQAtomBits⟩

private lemma encList_map_bits {α : Type} (e : α ↪ List Bool) (l : List α) :
    encList e l = encList encBits (l.map e) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [encList_cons, ih]

theorem decodeCQBits_encCQ (q : CQ) : decodeCQBits (encCQ q) = q := by
  cases q with
  | mk exVars atoms =>
    simp only [decodeCQBits, encCQ_def, mkEnc_def, Function.Embedding.coeFn_mk, encPair_apply,
      unframe_frame_append, dropFrame_frame_append,
      encList_map_bits encNat exVars, encList_map_bits encCQAtom atoms,
      splitFrames_encList, List.map_map]
    congr 1
    · exact (List.map_congr_left fun x _ => bitsToNat_encNat x).trans (List.map_id _)
    · exact (List.map_congr_left fun x _ => decodeCQAtomBits_encCQAtom x).trans (List.map_id _)

theorem poly_decodeCQBits : ComputableInPolyTime decodeCQBits encBits encCQ := by
  have hex := (ComputableInPolyTime.map poly_bitsToNat).comp
    (computableInPolyTime_splitFrames.comp ComputableInPolyTime.unframe)
  have hat := (ComputableInPolyTime.map poly_decodeCQAtomBits).comp
    (computableInPolyTime_splitFrames.comp ComputableInPolyTime.dropFrame)
  exact (hex.prod hat).of_enc_eq fun _ => rfl

/-- Decode a serialized `UCQ` bitstring. -/
@[expose]
def decodeUCQBits (bs : List Bool) : UCQ :=
  (splitFrames bs).map decodeCQBits

theorem decodeUCQBits_encUCQ (uq : UCQ) : decodeUCQBits (encUCQ uq) = uq := by
  simp only [decodeUCQBits, encUCQ_def, encList_map_bits encCQ uq, splitFrames_encList,
    List.map_map]
  exact (List.map_congr_left fun x _ => decodeCQBits_encCQ x).trans (List.map_id _)

theorem poly_decodeUCQBits : ComputableInPolyTime decodeUCQBits encBits encUCQ :=
  ((ComputableInPolyTime.map poly_decodeCQBits).comp computableInPolyTime_splitFrames).of_enc_eq
    fun _ => rfl

/-! ### Recursive Boolean Evaluator `evalECQBool` -/

/-- Recursive boolean evaluation of an `ECQ` over finite object domain `D` and precomputed
Horn-$\mathcal{SROIQ}$ saturation/automaton context `ctx`. -/
@[expose]
def evalECQBool (D : List ℕ) (ctx : EvalCQCtx) : List (ℕ × ℕ) → ECQ → Bool
  | env, .atom a => ctx.1.2.2.contains (a.ground (envLookup env))
  | env, .ucq q _ =>
    evalUCQB ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1.1 ctx.2.1.2
      ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2 q env
  | env, .not φ => !evalECQBool D ctx env φ
  | env, .and φ ψ => evalECQBool D ctx env φ && evalECQBool D ctx env ψ
  | env, .ex v φ => D.any fun o => evalECQBool D ctx ((v, o) :: env) φ

theorem evalECQBool_iff_eval
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨ (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {D OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hDO : D.toFinset ⊆ OList.toFinset)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.base.nominals ⊆ OList.toFinset)
    {a₀ : ℕ} (ha₀ : a₀ ∈ OList.toFinset)
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P)
    {φ : ECQ} {env : List (ℕ × ℕ)}
    (henvO : ∀ v, envLookup env v ∈ OList.toFinset)
    (hfreshECQ : ∀ p ∈ φ.ucqs, ∀ cq ∈ p.1, ∀ a ∈ cq.atoms,
      match a with | .concept c _ => c < freshBase | _ => True)
    (hecqC : ∀ p ∈ φ.ucqs, ∀ cq ∈ p.1, ∀ a ∈ cq.atoms, a.consts ⊆ OList.toFinset)
    (hP_ecq : ∀ p ∈ φ.ucqs, ∀ cq ∈ p.1,
      (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤ P ∧
      (numMS (canonRootsB (satU OList.length
        (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
        (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P)) ^
        (8 * cq.atoms.length + 1) ≤ P ∧
      (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤ P ∧
      ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
        (fun acc A => max acc A.numStates) 2) ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤ P ∧
      numMS (canonRootsB (satU OList.length
        (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
        (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P) *
        ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
          (2 * cq.atoms.length) ≤ P) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    let ctx : EvalCQCtx :=
      (((T, T'), (nfaTbl, s)), ((OList, P), (satInvTbl T', (st, (roots, reach)))))
    evalECQBool D ctx env φ = true ↔ φ.eval D.toFinset s T.toTBox (envLookup env) := by
  intro T' U st roots reach ctx
  induction φ generalizing env with
  | atom a =>
    simp [evalECQBool, ECQ.eval_eq1, ctx]
  | ucq q fv =>
    simp only [evalECQBool, ECQ.eval_eq2, ctx]
    exact evalUCQB_iff_entailsUCQ hwf hrankInv hdirInv hregSub hregCh hB hfreshT hnfa hfreshS
      hnodup hsO hnomO ha₀ (hfreshECQ (q, fv) (by simp [ECQ.ucqs_eq2]))
      (hecqC (q, fv) (by simp [ECQ.ucqs_eq2])) (fun _ _ v _ => henvO v) hPm hPn
      (hP_ecq (q, fv) (by simp [ECQ.ucqs_eq2]))
  | not φ ih =>
    simp only [evalECQBool, ECQ.eval_eq3, Bool.not_eq_true']
    rw [← ih henvO hfreshECQ hecqC hP_ecq]
    cases evalECQBool D ctx env φ <;> decide
  | and φ ψ ih1 ih2 =>
    simp only [evalECQBool, ECQ.eval_eq4, Bool.and_eq_true]
    rw [ih1 henvO (fun p hp => hfreshECQ p (by simp [ECQ.ucqs_eq4, hp]))
          (fun p hp => hecqC p (by simp [ECQ.ucqs_eq4, hp]))
          (fun p hp => hP_ecq p (by simp [ECQ.ucqs_eq4, hp])),
        ih2 henvO (fun p hp => hfreshECQ p (by simp [ECQ.ucqs_eq4, hp]))
          (fun p hp => hecqC p (by simp [ECQ.ucqs_eq4, hp]))
          (fun p hp => hP_ecq p (by simp [ECQ.ucqs_eq4, hp]))]
  | ex v φ ih =>
    simp only [evalECQBool, List.any_eq_true, ECQ.eval_eq5, List.mem_toFinset]
    constructor
    · rintro ⟨o, ho, h⟩
      refine ⟨o, ho, ?_⟩
      have henv' : ∀ w, envLookup ((v, o) :: env) w ∈ OList.toFinset := fun w => by
        rw [envLookup_cons]
        by_cases hvw : w = v
        · subst hvw; simp only [Function.update_self]; exact hDO (List.mem_toFinset.mpr ho)
        · simp only [Function.update_of_ne hvw]; exact henvO w
      have h' := (ih henv' hfreshECQ hecqC hP_ecq).mp h
      rwa [show envLookup ((v, o) :: env) = Function.update (envLookup env) v o from
        funext (envLookup_cons v o env)] at h'
    · rintro ⟨o, ho, h⟩
      have henv' : ∀ w, envLookup ((v, o) :: env) w ∈ OList.toFinset := fun w => by
        rw [envLookup_cons]
        by_cases hvw : w = v
        · subst hvw; simp only [Function.update_self]; exact hDO (List.mem_toFinset.mpr ho)
        · simp only [Function.update_of_ne hvw]; exact henvO w
      refine ⟨o, ho, (ih henv' hfreshECQ hecqC hP_ecq).mpr ?_⟩
      rwa [show envLookup ((v, o) :: env) = Function.update (envLookup env) v o from
        funext (envLookup_cons v o env)]

/-! ### Bounded-Step Stack Evaluator `evalECQStack` -/

/-- Stack frame for evaluating a serialized `ECQ`:
`((tag, formulaBits), (env, (var, remDom)))` where `tag` is:
`0 = eval`, `1 = notK`, `2 = andK`, `3 = exK`. -/
abbrev ECQFrame := (ℕ × List Bool) × (List (ℕ × ℕ) × (ℕ × List ℕ))

/-- Encoding of `ECQFrame`. -/
@[expose]
def encECQFrame : ECQFrame ↪ List Bool :=
  encPair (encPair encUnary encBits)
    (encPair (encList (encPair encNat encNat)) (encPair encNat (encList encNat)))

/-- Encoding of `Option Bool × List ECQFrame`. -/
@[expose]
def encECQState : (Option Bool × List ECQFrame) ↪ List Bool :=
  encPair (encOption encBool) (encList encECQFrame)

/-- One step of the bit-level stack evaluator for `ECQ`. -/
@[expose]
def ecqStep (par : List ℕ × EvalCQCtx)
    (st : Option Bool × List ECQFrame) : Option Bool × List ECQFrame :=
  let D := par.1
  let ctx := par.2
  match st.1, st.2 with
  | none, [] => (some false, [])
  | none, ((tag, fb), (env, (_, _))) :: rest =>
    if tag == 0 then
      let hd3 := fb.take 3
      let body := fb.drop 3
      if hd3 == [false, false, false] then
        (some ((ctx.1.2.2.map encGroundAtom).contains (evalAtomBits (encodeEnvBits env) body)),
          rest)
      else if hd3 == [false, false, true] then
        (some (evalUCQB ctx.1.1.1 ctx.1.1.2 ctx.1.2.1 ctx.1.2.2 ctx.2.1.1 ctx.2.1.2
          ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2 (decodeUCQBits (unframe body)) env),
          rest)
      else if hd3 == [false, true, false] then
        (none, ((0, body), (env, (0, []))) :: ((1, []), ([], (0, []))) :: rest)
      else if hd3 == [false, true, true] then
        (none, ((0, unframe body), (env, (0, []))) ::
               ((2, dropFrame body), (env, (0, []))) :: rest)
      else if hd3 == [true, false, false] then
        match D with
        | [] => (some false, rest)
        | o :: os =>
          let v := bitsToNat (unframe body)
          (none, ((0, dropFrame body), ((v, o) :: env, (0, []))) ::
                 ((3, dropFrame body), (env, (v, os))) :: rest)
      else (some false, rest)
    else (some false, rest)
  | some b, [] => (some b, [])
  | some b, ((tag, fb), (env, (v, rem))) :: rest =>
    if tag == 1 then (some (!b), rest)
    else if tag == 2 then
      if b then (none, ((0, fb), (env, (0, []))) :: rest) else (some false, rest)
    else if tag == 3 then
      if b then (some true, rest)
      else match rem with
        | [] => (some false, rest)
        | o :: os =>
          (none, ((0, fb), ((v, o) :: env, (0, []))) ::
                 ((3, fb), (env, (v, os))) :: rest)
    else (some b, rest)

/-- Run the `ECQ` stack evaluator for `steps` steps. -/
@[expose]
def evalECQStack (D : List ℕ) (ctx : EvalCQCtx) (env : List (ℕ × ℕ))
    (φ : ECQ) (steps : ℕ) : Bool :=
  ((ecqStep (D, ctx))^[steps] (none, [((0, encECQ φ), (env, (0, [])))])).1.getD false

/-- AST node count of an `ECQ`. -/
@[expose]
def ecqSize : ECQ → ℕ
  | .atom _ | .ucq _ _ => 1
  | .not φ | .ex _ φ => ecqSize φ + 1
  | .and φ ψ => ecqSize φ + ecqSize ψ + 1

/-- Nesting depth of an `ECQ`. -/
@[expose]
def ecqDepth : ECQ → ℕ
  | .atom _ | .ucq _ _ => 1
  | .not φ | .ex _ φ => ecqDepth φ + 1
  | .and φ ψ => max (ecqDepth φ) (ecqDepth ψ) + 1

/-- Exact step budget for `ecqStep` to evaluate `φ` over a domain of size `d`. -/
@[expose]
def ecqSteps (d : ℕ) : ECQ → ℕ
  | .atom _ | .ucq _ _ => 1
  | .not φ => ecqSteps d φ + 2
  | .and φ ψ => ecqSteps d φ + ecqSteps d ψ + 2
  | .ex _ φ => d * (ecqSteps d φ + 1) + 2

theorem ecqSize_le_encLen (φ : ECQ) : ecqSize φ ≤ (encECQ φ).length := by
  induction φ with
  | atom _ | ucq _ _ => simp [ecqSize, encECQ_def, mkEnc_def, serializeECQ_eq1, serializeECQ_eq2]
  | not φ ih =>
    simp only [ecqSize, encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq3,
      List.length_cons] at ih ⊢
    omega
  | and φ ψ ih1 ih2 =>
    simp only [ecqSize, encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq4,
      List.length_cons, List.length_append, length_frame] at ih1 ih2 ⊢
    omega
  | ex _ φ ih =>
    simp only [ecqSize, encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq5,
      List.length_cons, List.length_append, length_frame] at ih ⊢
    omega

theorem ecqDepth_le_ecqSize (φ : ECQ) : ecqDepth φ ≤ ecqSize φ := by
  induction φ <;> simp [ecqDepth, ecqSize] <;> omega

theorem ecqSteps_le_pow (d : ℕ) (φ : ECQ) :
    ecqSteps d φ ≤ (d + 2) ^ (2 * ecqSize φ) := by
  have hsq : (d + 2) ^ 2 = d * d + 4 * d + 4 := by ring
  induction φ with
  | atom _ | ucq _ _ =>
    simp only [ecqSteps, ecqSize]
    have h1 : 1 ≤ (d + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  | not φ ih =>
    simp only [ecqSteps, ecqSize]
    have hpow : (d + 2) ^ (2 * (ecqSize φ + 1)) = (d + 2) ^ (2 * ecqSize φ) * (d + 2) ^ 2 := by
      rw [show 2 * (ecqSize φ + 1) = 2 * ecqSize φ + 2 by omega, Nat.pow_add]
    have h2 : 4 ≤ (d + 2) ^ 2 := by nlinarith
    have hpos : 1 ≤ (d + 2) ^ (2 * ecqSize φ) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | and φ ψ ih1 ih2 =>
    simp only [ecqSteps, ecqSize]
    have hpos1 : 1 ≤ (d + 2) ^ (2 * ecqSize φ) := Nat.one_le_pow _ _ (by omega)
    have hpos2 : 1 ≤ (d + 2) ^ (2 * ecqSize ψ) := Nat.one_le_pow _ _ (by omega)
    have hprod : (d + 2) ^ (2 * ecqSize φ) + (d + 2) ^ (2 * ecqSize ψ) + 2 ≤
        4 * ((d + 2) ^ (2 * ecqSize φ) * (d + 2) ^ (2 * ecqSize ψ)) := by nlinarith
    have h4 : 4 ≤ (d + 2) ^ 2 := by nlinarith
    have hpow : (d + 2) ^ (2 * (ecqSize φ + ecqSize ψ + 1)) =
        (d + 2) ^ 2 * ((d + 2) ^ (2 * ecqSize φ) * (d + 2) ^ (2 * ecqSize ψ)) := by
      rw [show 2 * (ecqSize φ + ecqSize ψ + 1) = 2 + (2 * ecqSize φ + 2 * ecqSize ψ) by omega,
        Nat.pow_add, Nat.pow_add]
    have hle : 4 * ((d + 2) ^ (2 * ecqSize φ) * (d + 2) ^ (2 * ecqSize ψ)) ≤
        (d + 2) ^ 2 * ((d + 2) ^ (2 * ecqSize φ) * (d + 2) ^ (2 * ecqSize ψ)) :=
      Nat.mul_le_mul_right _ h4
    omega
  | ex _ φ ih =>
    simp only [ecqSteps, ecqSize]
    have hpow : (d + 2) ^ (2 * (ecqSize φ + 1)) = (d + 2) ^ 2 * (d + 2) ^ (2 * ecqSize φ) := by
      rw [show 2 * (ecqSize φ + 1) = 2 + 2 * ecqSize φ by omega, Nat.pow_add]
    have hpos : 1 ≤ (d + 2) ^ (2 * ecqSize φ) := Nat.one_le_pow _ _ (by omega)
    have hmul : d * (ecqSteps d φ + 1) ≤ d * ((d + 2) ^ (2 * ecqSize φ) + 1) :=
      Nat.mul_le_mul_left d (by omega)
    nlinarith

/-! ### Semantic Correctness & Frame Size Bounds for `ecqStep` -/

private theorem contains_map_encGroundAtom' (M : List GroundAtom) (a : GroundAtom) :
    (M.map encGroundAtom).contains (encGroundAtom a) = M.contains a := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨b, hb, h⟩; rwa [encGroundAtom.injective h] at hb
  · intro h; exact ⟨a, h, rfl⟩

private theorem ecqStep_done_iter (par : List ℕ × EvalCQCtx) (b : Bool) (n : ℕ) :
    (ecqStep par)^[n] (some b, []) = (some b, []) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [ecqStep]
    exact ih

private def ECQFrameBounded (B E R : ℕ) (f : ECQFrame) : Prop :=
  f.1.1 ≤ 3 ∧
  f.1.2.length ≤ B ∧
  f.2.1.length ≤ E ∧
  (∀ kv ∈ f.2.1, (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B) ∧
  (encNat f.2.2.1).length ≤ B ∧
  f.2.2.2.length ≤ R ∧
  (∀ x ∈ f.2.2.2, (encNat x).length ≤ B)

private theorem ECQFrameBounded.mono {B B' E E' R R' : ℕ} {f : ECQFrame}
    (hB : B ≤ B') (hE : E ≤ E') (hR : R ≤ R') (hf : ECQFrameBounded B E R f) :
    ECQFrameBounded B' E' R' f :=
  ⟨hf.1, le_trans hf.2.1 hB, le_trans hf.2.2.1 hE,
    fun kv hkv => ⟨le_trans (hf.2.2.2.1 kv hkv).1 hB, le_trans (hf.2.2.2.1 kv hkv).2 hB⟩,
    le_trans hf.2.2.2.2.1 hB, le_trans hf.2.2.2.2.2.1 hR,
    fun x hx => le_trans (hf.2.2.2.2.2.2 x hx) hB⟩

private theorem initECQFrame_bounded {B R : ℕ} (φ : ECQ) (hφB : (encECQ φ).length ≤ B)
    (env : List (ℕ × ℕ))
    (henvB : ∀ kv ∈ env, (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B) :
    ECQFrameBounded B (env.length + ecqDepth φ) R ((0, encECQ φ), (env, (0, []))) := by
  refine ⟨(by decide : 0 ≤ 3), hφB, by dsimp only; omega, henvB, ?_, by simp, by simp⟩
  simp [encNat_apply]

private theorem encECQFrame_length_le {B E R : ℕ} {f : ECQFrame} (hf : ECQFrameBounded B E R f) :
    (encECQFrame f).length ≤ 25 + 4 * B + 2 * E * (6 * B + 3) + R * (2 * B + 1) := by
  rcases hf with ⟨htag, hfb, henvLen, henvEl, hvb, hremLen, hremEl⟩
  have h1 : ∀ l : List (ℕ × ℕ),
      (∀ kv ∈ l, (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B) →
      (encList (encPair encNat encNat) l).length ≤ l.length * (6 * B + 3) := by
    intro l hl
    induction l with
    | nil => simp [encList_nil]
    | cons kv tl ih =>
      simp only [encList_cons, List.length_append, length_frame, length_encPair, List.length_cons]
      have hkv := hl kv List.mem_cons_self
      have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hm : (tl.length + 1) * (6 * B + 3) = tl.length * (6 * B + 3) + (6 * B + 3) := by ring
      omega
  have h2 : ∀ l : List ℕ, (∀ x ∈ l, (encNat x).length ≤ B) →
      (encList encNat l).length ≤ l.length * (2 * B + 1) := by
    intro l hl
    induction l with
    | nil => simp [encList_nil]
    | cons x tl ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have hx := hl x List.mem_cons_self
      have htl := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      have hm : (tl.length + 1) * (2 * B + 1) = tl.length * (2 * B + 1) + (2 * B + 1) := by ring
      omega
  have he1 := h1 f.2.1 henvEl
  have he2 := h2 f.2.2.2 hremEl
  have hmul1 : f.2.1.length * (6 * B + 3) ≤ E * (6 * B + 3) :=
    Nat.mul_le_mul_right (6 * B + 3) henvLen
  have hmul2 : f.2.2.2.length * (2 * B + 1) ≤ R * (2 * B + 1) :=
    Nat.mul_le_mul_right (2 * B + 1) hremLen
  have hmul1' : 2 * (E * (6 * B + 3)) = 2 * E * (6 * B + 3) := by ring
  simp only [encECQFrame, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  omega

private theorem ecqStep_base_trace {par : List ℕ × EvalCQCtx} {B E R d : ℕ}
    {f0 : ECQFrame} {b : Bool} {rest : List ECQFrame}
    (hf0 : ECQFrameBounded B E R f0)
    (hstep : ecqStep par (none, f0 :: rest) = (some b, rest)) :
    ∀ j ≤ 1,
      let st := (ecqStep par)^[j] (none, f0 :: rest)
      st.2.length ≤ rest.length + d + 1 ∧
      ∀ f ∈ st.2, f ∈ rest ∨ ECQFrameBounded B E R f := by
  intro j hj
  interval_cases j
  · refine ⟨by simp, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | h
    · exact Or.inr hf0
    · exact Or.inl h
  · rw [Function.iterate_one, hstep]
    exact ⟨by simp; omega, fun _ hf => Or.inl hf⟩

private theorem ecqStep_eval_spec (D : List ℕ) (ctx : EvalCQCtx) (B : ℕ)
    (hDB : ∀ o ∈ D, (encNat o).length ≤ B) (φ : ECQ) (hφB : (encECQ φ).length ≤ B) :
    ∀ (env : List (ℕ × ℕ)),
      (∀ kv ∈ env, (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B) →
      ∀ (rest : List ECQFrame),
      ∃ k ≤ ecqSteps D.length φ,
        (ecqStep (D, ctx))^[k] (none, ((0, encECQ φ), (env, (0, []))) :: rest) =
          (some (evalECQBool D ctx env φ), rest) ∧
        ∀ j ≤ k,
          let st := (ecqStep (D, ctx))^[j] (none, ((0, encECQ φ), (env, (0, []))) :: rest)
          st.2.length ≤ rest.length + ecqDepth φ + 1 ∧
          ∀ f ∈ st.2, f ∈ rest ∨ ECQFrameBounded B (env.length + ecqDepth φ) D.length f := by
  induction φ with
  | atom a =>
    intro env henvB rest
    have hs : ecqStep (D, ctx) (none, ((0, encECQ (.atom a)), (env, (0, []))) :: rest) =
        (some (evalECQBool D ctx env (.atom a)), rest) := by
      simp only [ecqStep, encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq1,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        beq_self_eq_true, ↓reduceIte, evalECQBool, evalAtomBits_eq, contains_map_encGroundAtom']
    refine ⟨1, by simp [ecqSteps], by simpa using hs, ?_⟩
    exact ecqStep_base_trace (R := D.length) (initECQFrame_bounded (.atom a) hφB env henvB) hs
  | ucq q fv =>
    intro env henvB rest
    have hs : ecqStep (D, ctx) (none, ((0, encECQ (.ucq q fv)), (env, (0, []))) :: rest) =
        (some (evalECQBool D ctx env (.ucq q fv)), rest) := by
      simp only [ecqStep, encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq2,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        beq_self_eq_true, ↓reduceIte, encPair_apply, unframe_frame_append,
        decodeUCQBits_encUCQ, evalECQBool]
      rfl
    refine ⟨1, by simp [ecqSteps], by simpa using hs, ?_⟩
    exact ecqStep_base_trace (R := D.length) (initECQFrame_bounded (.ucq q fv) hφB env henvB) hs
  | not φ ih =>
    intro env henvB rest
    have hφB' : (encECQ φ).length ≤ B := by
      simp only [encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq3,
        List.length_cons] at hφB ⊢
      omega
    let notK : ECQFrame := ((1, []), ([], (0, [])))
    have hstep0 : ecqStep (D, ctx) (none, ((0, encECQ (.not φ)), (env, (0, []))) :: rest) =
        (none, ((0, encECQ φ), (env, (0, []))) :: notK :: rest) := by
      simp [ecqStep, encECQ_def, mkEnc_def, serializeECQ_eq3, notK]
    obtain ⟨k, hk, heq, htr⟩ := ih hφB' env henvB (notK :: rest)
    have hstep1 : ecqStep (D, ctx) (some (evalECQBool D ctx env φ), notK :: rest) =
        (some (!evalECQBool D ctx env φ), rest) := by
      simp [ecqStep, notK]
    refine ⟨k + 2, by simp [ecqSteps]; omega, ?_, ?_⟩
    · rw [show k + 2 = 1 + (k + 1) by omega, Function.iterate_add_apply,
        Function.iterate_one, Function.iterate_succ_apply, hstep0, heq, hstep1]
      rfl
    · intro j hj
      cases j with
      | zero =>
        exact ⟨by simp [ecqDepth], fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact Or.inr (initECQFrame_bounded (R := D.length) (.not φ) hφB env henvB)
          · exact Or.inl h⟩
      | succ j' =>
        by_cases hj' : j' ≤ k
        · rw [Function.iterate_succ_apply, hstep0]
          obtain ⟨hlen, hfr⟩ := htr j' hj'
          refine ⟨by simp [ecqDepth] at hlen ⊢; omega, fun f hf => ?_⟩
          rcases hfr f hf with hrest | hfb
          · rcases List.mem_cons.mp hrest with rfl | hr
            · exact Or.inr ⟨(by decide : 1 ≤ 3), by simp [notK], by simp [notK], by simp [notK],
                by simp [notK, encNat_apply], by simp [notK], by simp [notK]⟩
            · exact Or.inl hr
          · exact Or.inr (hfb.mono le_rfl (by simp [ecqDepth]) le_rfl)
        · have hj2 : j' = k + 1 := by omega
          subst hj2
          rw [show k + 1 + 1 = 1 + (k + 1) by omega, Function.iterate_add_apply,
            Function.iterate_one, Function.iterate_succ_apply, hstep0, heq, hstep1]
          exact ⟨by simp [ecqDepth]; omega, fun _ hf => Or.inl hf⟩
  | and φ ψ ih1 ih2 =>
    intro env henvB rest
    have hφB' : (encECQ φ).length ≤ B := by
      simp only [encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq4,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hψB' : (encECQ ψ).length ≤ B := by
      simp only [encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq4,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    let andK : ECQFrame := ((2, encECQ ψ), (env, (0, [])))
    have hstep0 : ecqStep (D, ctx) (none, ((0, encECQ (.and φ ψ)), (env, (0, []))) :: rest) =
        (none, ((0, encECQ φ), (env, (0, []))) :: andK :: rest) := by
      simp [ecqStep, encECQ_def, mkEnc_def, serializeECQ_eq4, andK]
    obtain ⟨k1, hk1, heq1, htr1⟩ := ih1 hφB' env henvB (andK :: rest)
    have handK_b : ECQFrameBounded B (env.length + ecqDepth (.and φ ψ)) D.length andK :=
      ⟨(by decide : 2 ≤ 3), hψB', by simp [andK], henvB, by simp [andK, encNat_apply],
        by simp [andK], by simp [andK]⟩
    cases hb : evalECQBool D ctx env φ with
    | false =>
      have hstep1 : ecqStep (D, ctx) (some false, andK :: rest) = (some false, rest) := by
        simp [ecqStep, andK]
      refine ⟨k1 + 2, by simp [ecqSteps]; omega, ?_, ?_⟩
      · rw [show k1 + 2 = 1 + (k1 + 1) by omega, Function.iterate_add_apply,
          Function.iterate_one, Function.iterate_succ_apply, hstep0, heq1, hb, hstep1]
        simp [evalECQBool, hb]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [ecqDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initECQFrame_bounded (R := D.length) (.and φ ψ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [ecqDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr handK_b
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [ecqDepth]; omega) le_rfl)
          · have hj2 : j' = k1 + 1 := by omega
            subst hj2
            rw [show k1 + 1 + 1 = 1 + (k1 + 1) by omega, Function.iterate_add_apply,
              Function.iterate_one, Function.iterate_succ_apply, hstep0, heq1, hb, hstep1]
            exact ⟨by simp [ecqDepth]; omega, fun _ hf => Or.inl hf⟩
    | true =>
      have hstep1 : ecqStep (D, ctx) (some true, andK :: rest) =
          (none, ((0, encECQ ψ), (env, (0, []))) :: rest) := by
        simp [ecqStep, andK]
      obtain ⟨k2, hk2, heq2, htr2⟩ := ih2 hψB' env henvB rest
      refine ⟨k1 + k2 + 2, by simp [ecqSteps]; omega, ?_, ?_⟩
      · rw [show k1 + k2 + 2 = k2 + (1 + (k1 + 1)) by omega, Function.iterate_add_apply,
          Function.iterate_add_apply, Function.iterate_one, Function.iterate_succ_apply, hstep0,
          heq1, hb, hstep1, heq2]
        simp [evalECQBool, hb]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [ecqDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initECQFrame_bounded (R := D.length) (.and φ ψ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj1 : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj1
            refine ⟨by simp [ecqDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr handK_b
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [ecqDepth]; omega) le_rfl)
          · have hj2 : j' + 1 = (j' - (k1 + 1)) + (1 + (k1 + 1)) := by omega
            rw [hj2, Function.iterate_add_apply, Function.iterate_add_apply,
              Function.iterate_one, Function.iterate_succ_apply, hstep0, heq1, hb, hstep1]
            obtain ⟨hlen, hfr⟩ := htr2 (j' - (k1 + 1)) (by omega)
            refine ⟨by simp [ecqDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · exact Or.inl hrest
            · exact Or.inr (hfb.mono le_rfl (by simp [ecqDepth]; omega) le_rfl)
  | ex v φ ih =>
    intro env henvB rest
    have hvB : (encNat v).length ≤ B := by
      simp only [encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq5,
        List.length_cons, List.length_append, length_frame] at hφB
      omega
    have hφB' : (encECQ φ).length ≤ B := by
      simp only [encECQ_def, mkEnc_def, Function.Embedding.coeFn_mk, serializeECQ_eq5,
        List.length_cons, List.length_append, length_frame] at hφB ⊢
      omega
    have hloop : ∀ (rem : List ℕ), (∀ x ∈ rem, x ∈ D) → rem.length ≤ D.length →
        ∀ (b : Bool),
        let exK : ECQFrame := ((3, encECQ φ), (env, (v, rem)))
        ∃ k ≤ rem.length * (ecqSteps D.length φ + 1) + 1,
          (ecqStep (D, ctx))^[k] (some b, exK :: rest) =
            (some (b || rem.any fun o => evalECQBool D ctx ((v, o) :: env) φ), rest) ∧
          ∀ j ≤ k,
            let st := (ecqStep (D, ctx))^[j] (some b, exK :: rest)
            st.2.length ≤ rest.length + ecqDepth φ + 2 ∧
            ∀ f ∈ st.2, f ∈ rest ∨
              ECQFrameBounded B (env.length + 1 + ecqDepth φ) D.length f := by
      intro rem
      induction rem with
      | nil =>
        intro _ _ b exK
        have hstep : ecqStep (D, ctx) (some b, exK :: rest) = (some b, rest) := by
          cases b <;> simp [ecqStep, exK]
        refine ⟨1, by omega, by simpa using hstep, fun j hj => ?_⟩
        interval_cases j
        · refine ⟨by simp; omega, fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Or.inr ⟨(by decide : 3 ≤ 3), hφB', by dsimp only [exK]; omega, henvB, hvB,
              by simp [exK], by simp [exK]⟩
          · exact Or.inl h
        · rw [Function.iterate_one, hstep]
          exact ⟨by simp; omega, fun _ hf => Or.inl hf⟩
      | cons o os ihRem =>
        intro hmem hlen b exK
        cases b with
        | true =>
          have hstep : ecqStep (D, ctx) (some true, exK :: rest) = (some true, rest) := by
            simp [ecqStep, exK]
          refine ⟨1, by omega, by simpa using hstep, fun j hj => ?_⟩
          interval_cases j
          · refine ⟨by simp; omega, fun f hf => ?_⟩
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr ⟨(by decide : 3 ≤ 3), hφB', by dsimp only [exK]; omega, henvB, hvB,
                by simpa [exK] using hlen,
                fun x hx => hDB x (hmem x hx)⟩
            · exact Or.inl h
          · rw [Function.iterate_one, hstep]
            exact ⟨by simp; omega, fun _ hf => Or.inl hf⟩
        | false =>
          let exK' : ECQFrame := ((3, encECQ φ), (env, (v, os)))
          have hstep0 : ecqStep (D, ctx) (some false, exK :: rest) =
              (none, ((0, encECQ φ), ((v, o) :: env, (0, []))) :: exK' :: rest) := by
            simp [ecqStep, exK, exK']
          have henvB' : ∀ kv ∈ (v, o) :: env,
              (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B := by
            intro kv hkv
            rcases List.mem_cons.mp hkv with rfl | h
            · exact ⟨hvB, hDB o (hmem o List.mem_cons_self)⟩
            · exact henvB kv h
          obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' ((v, o) :: env) henvB' (exK' :: rest)
          obtain ⟨k2, hk2, heq2, htr2⟩ := ihRem
            (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
            (by simp at hlen; omega) (evalECQBool D ctx ((v, o) :: env) φ)
          refine ⟨1 + k1 + k2, ?_, ?_, ?_⟩
          · simp only [List.length_cons, Nat.succ_mul] at hk1 hk2 ⊢
            omega
          · rw [show 1 + k1 + k2 = k2 + (k1 + 1) by omega, Function.iterate_add_apply,
              Function.iterate_succ_apply, hstep0, heq1, heq2]
            simp
          · intro j hj
            cases j with
            | zero =>
              refine ⟨by simp; omega, fun f hf => ?_⟩
              rcases List.mem_cons.mp hf with rfl | h
              · exact Or.inr ⟨(by decide : 3 ≤ 3), hφB', by dsimp only [exK]; omega, henvB, hvB,
                  by simpa [exK] using hlen,
                  fun x hx => hDB x (hmem x hx)⟩
              · exact Or.inl h
            | succ j' =>
              by_cases hj' : j' ≤ k1
              · rw [Function.iterate_succ_apply, hstep0]
                obtain ⟨hlen1, hfr1⟩ := htr1 j' hj'
                refine ⟨by simp at hlen1 ⊢; omega, fun f hf => ?_⟩
                rcases hfr1 f hf with hrest | hfb
                · rcases List.mem_cons.mp hrest with rfl | hr
                  · exact Or.inr ⟨(by decide : 3 ≤ 3), hφB', by dsimp only [exK']; omega,
                      henvB, hvB, by simp [exK'] at hlen ⊢; omega,
                      fun x hx => hDB x (hmem x (List.mem_cons_of_mem _ hx))⟩
                  · exact Or.inl hr
                · exact Or.inr (hfb.mono le_rfl (by simp) le_rfl)
              · have hj2 : j' + 1 = (j' - k1) + (k1 + 1) := by omega
                rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep0, heq1]
                exact htr2 (j' - k1) (by omega)
    have hDsplit : D = [] ∨ ∃ o os, D = o :: os := by cases D <;> simp
    rcases hDsplit with hD | ⟨o, os, hD⟩
    · have hs : ecqStep (D, ctx) (none, ((0, encECQ (.ex v φ)), (env, (0, []))) :: rest) =
          (some (evalECQBool D ctx env (.ex v φ)), rest) := by
        simp [ecqStep, hD, encECQ_def, mkEnc_def, serializeECQ_eq5, evalECQBool]
      refine ⟨1, by simp [ecqSteps], by simpa using hs, ?_⟩
      exact ecqStep_base_trace (R := D.length) (initECQFrame_bounded (.ex v φ) hφB env henvB) hs
    · let exK' : ECQFrame := ((3, encECQ φ), (env, (v, os)))
      have hstep0 : ecqStep (D, ctx) (none, ((0, encECQ (.ex v φ)), (env, (0, []))) :: rest) =
          (none, ((0, encECQ φ), ((v, o) :: env, (0, []))) :: exK' :: rest) := by
        simp [ecqStep, hD, encECQ_def, mkEnc_def,
          serializeECQ_eq5, exK', encNat_apply, bitsToNat_bits]
      have henvB' : ∀ kv ∈ (v, o) :: env,
          (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B := by
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | h
        · exact ⟨hvB, hDB o (by simp [hD])⟩
        · exact henvB kv h
      obtain ⟨k1, hk1, heq1, htr1⟩ := ih hφB' ((v, o) :: env) henvB' (exK' :: rest)
      obtain ⟨k2, hk2, heq2, htr2⟩ := hloop os (fun y hy => by simp [hD, hy])
        (by simp [hD]) (evalECQBool D ctx ((v, o) :: env) φ)
      refine ⟨1 + k1 + k2, ?_, ?_, ?_⟩
      · simp only [ecqSteps, hD, List.length_cons, Nat.succ_mul] at hk1 hk2 ⊢
        omega
      · rw [show 1 + k1 + k2 = k2 + (k1 + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply, hstep0, heq1, heq2]
        simp [evalECQBool, hD]
      · intro j hj
        cases j with
        | zero =>
          exact ⟨by simp [ecqDepth], fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Or.inr (initECQFrame_bounded (R := D.length) (.ex v φ) hφB env henvB)
            · exact Or.inl h⟩
        | succ j' =>
          by_cases hj' : j' ≤ k1
          · rw [Function.iterate_succ_apply, hstep0]
            obtain ⟨hlen, hfr⟩ := htr1 j' hj'
            refine ⟨by simp [ecqDepth] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · rcases List.mem_cons.mp hrest with rfl | hr
              · exact Or.inr ⟨(by decide : 3 ≤ 3), hφB', by simp [exK', ecqDepth],
                  henvB, hvB, by simp [exK', hD],
                  fun x hx => by simp only [exK'] at hx; exact hDB x (by simp [hD, hx])⟩
              · exact Or.inl hr
            · exact Or.inr (hfb.mono le_rfl (by simp [ecqDepth]; omega) le_rfl)
          · have hj2 : j' + 1 = (j' - k1) + (k1 + 1) := by omega
            rw [hj2, Function.iterate_add_apply, Function.iterate_succ_apply, hstep0, heq1]
            obtain ⟨hlen, hfr⟩ := htr2 (j' - k1) (by omega)
            refine ⟨by simp [ecqDepth, exK'] at hlen ⊢; omega, fun f hf => ?_⟩
            rcases hfr f hf with hrest | hfb
            · exact Or.inl hrest
            · exact Or.inr (hfb.mono le_rfl (by simp [ecqDepth]; omega) le_rfl)

theorem evalECQStack_eq_evalECQBool (D : List ℕ) (ctx : EvalCQCtx) (env : List (ℕ × ℕ))
    (φ : ECQ) {steps : ℕ} (hsteps : ecqSteps D.length φ ≤ steps) :
    evalECQStack D ctx env φ steps = evalECQBool D ctx env φ := by
  let B := (encList encNat D).length + (encECQ φ).length +
    (encList (encPair encNat encNat) env).length
  have hDB : ∀ o ∈ D, (encNat o).length ≤ B := fun o ho => by
    have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) D o ho
    omega
  have henvB : ∀ kv ∈ env, (encNat kv.1).length ≤ B ∧ (encNat kv.2).length ≤ B := by
    intro kv hkv
    have hle := SizedListEncoding.length_elem_le
      (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat)) env kv hkv
    simp only [length_encPair] at hle
    omega
  obtain ⟨k, hk, heq, _⟩ := ecqStep_eval_spec D ctx B hDB φ (by omega) env henvB []
  unfold evalECQStack
  rw [show steps = (steps - k) + k by omega, Function.iterate_add_apply, heq, ecqStep_done_iter]
  rfl

theorem evalECQStack_iff_eval
    {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B freshBase : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregSub : ∀ r s, HornALCHOIQAxiom.roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨ (r₁ = s ∧ r₂ = s) ∨
      (HornALCHOIQAxiom.roleSub (invRole s) s ∉ T.base.axioms ∧
       HornALCHOIQAxiom.roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    (hfreshT : ∀ c ∈ T.base.concepts, c < freshBase)
    {nfaTbl : List RoleNFA}
    (hnfa : ∀ r ∈ T.base.roles, lookupNFA T.base.roles nfaTbl r = buildRoleNFAs T rank dir B r)
    {s : State} (hfreshS : ∀ a ∈ s, a.pred.arity = 1 → a.pred.id < freshBase)
    {D OList : List ℕ} {P : ℕ} (hnodup : OList.Nodup)
    (hDO : D.toFinset ⊆ OList.toFinset)
    (hsO : s.adom ⊆ OList.toFinset) (hnomO : T.base.nominals ⊆ OList.toFinset)
    {a₀ : ℕ} (ha₀ : a₀ ∈ OList.toFinset)
    (hPm : 2 ^ (unfoldSROIQ T rank dir B freshBase).concepts.length ≤ P)
    (hPn : 2 ^ (unfoldSROIQ T rank dir B freshBase).roles.length ≤ P)
    {φ : ECQ} {env : List (ℕ × ℕ)} {steps : ℕ} (hsteps : ecqSteps D.length φ ≤ steps)
    (henvO : ∀ v, envLookup env v ∈ OList.toFinset)
    (hfreshECQ : ∀ p ∈ φ.ucqs, ∀ cq ∈ p.1, ∀ a ∈ cq.atoms,
      match a with | .concept c _ => c < freshBase | _ => True)
    (hecqC : ∀ p ∈ φ.ucqs, ∀ cq ∈ p.1, ∀ a ∈ cq.atoms, a.consts ⊆ OList.toFinset)
    (hP_ecq : ∀ p ∈ φ.ucqs, ∀ cq ∈ p.1,
      (8 * cq.atoms.length + 2) ^ (8 * cq.atoms.length + 1) ≤ P ∧
      (numMS (canonRootsB (satU OList.length
        (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
        (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P)) ^
        (8 * cq.atoms.length + 1) ≤ P ∧
      (8 * cq.atoms.length + 1) ^ (2 * cq.atoms.length) ≤ P ∧
      ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl
        (fun acc A => max acc A.numStates) 2) ^ (cq.atoms.length * (8 * cq.atoms.length + 1)) ≤ P ∧
      numMS (canonRootsB (satU OList.length
        (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satClosureB (unfoldSROIQ T rank dir B freshBase) s OList P)).length
        (satTwoM (unfoldSROIQ T rank dir B freshBase).concepts.length P)
        (satTwoN (unfoldSROIQ T rank dir B freshBase).roles.length P) *
        ((cq.atoms.map (atomRoleNFAB T nfaTbl)).foldl (fun acc A => max acc A.numStates) 2) ^
          (2 * cq.atoms.length) ≤ P) :
    let T' := unfoldSROIQ T rank dir B freshBase
    let U := satU OList.length T'.concepts.length P
    let st := satClosureB T' s OList P
    let roots := canonRootsB U st
    let reach := reachMSB T' OList.length P (satInvTbl T') st roots
    let ctx : EvalCQCtx :=
      (((T, T'), (nfaTbl, s)), ((OList, P), (satInvTbl T', (st, (roots, reach)))))
    evalECQStack D ctx env φ steps = true ↔ φ.eval D.toFinset s T.toTBox (envLookup env) := by
  intro T' U st roots reach ctx
  rw [evalECQStack_eq_evalECQBool D ctx env φ hsteps]
  exact evalECQBool_iff_eval hwf hrankInv hdirInv hregSub hregCh hB hfreshT hnfa hfreshS hnodup
    hDO hsO hnomO ha₀ hPm hPn henvO hfreshECQ hecqC hP_ecq

/-! ### Polynomial-Time Computability of `evalECQStack` -/

private theorem poly_ecqStep :
    ComputableInPolyTime
      (fun q : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => ecqStep q.1 q.2)
      (encPair (encPair (encList encNat) encEvalCQCtx) encECQState) encECQState := by
  let ePar := encPair (encList encNat) encEvalCQCtx
  let eQ := encPair ePar encECQState
  let eEnv := encList (encPair encNat encNat)
  have hD : ComputableInPolyTime
      (fun q : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => q.1.1)
      eQ (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encEvalCQCtx).comp
      (ComputableInPolyTime.fst ePar encECQState)
  have hctx : ComputableInPolyTime
      (fun q : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => q.1.2)
      eQ encEvalCQCtx :=
    (ComputableInPolyTime.snd (encList encNat) encEvalCQCtx).comp
      (ComputableInPolyTime.fst ePar encECQState)
  have hst := ComputableInPolyTime.snd ePar encECQState
  have hopt := (ComputableInPolyTime.fst (encOption encBool) (encList encECQFrame)).comp hst
  have hstk := (ComputableInPolyTime.snd (encOption encBool) (encList encECQFrame)).comp hst
  let f0 : ECQFrame := ((0, []), ([], (0, [])))
  have hstkEmpty := (ComputableInPolyTime.listIsEmpty' encECQFrame).comp hstk
  have hhd := ComputableInPolyTime.listHeadDWithInput hstk (ComputableInPolyTime.const f0)
  have hrest := (ComputableInPolyTime.listTail encECQFrame).comp hstk
  have htag := (ComputableInPolyTime.fst encUnary encBits).comp
    ((ComputableInPolyTime.fst _ _).comp hhd)
  have hfb := (ComputableInPolyTime.snd encUnary encBits).comp
    ((ComputableInPolyTime.fst _ _).comp hhd)
  have henv := (ComputableInPolyTime.fst eEnv _).comp
    ((ComputableInPolyTime.snd _ _).comp hhd)
  have hv := (ComputableInPolyTime.fst encNat (encList encNat)).comp
    ((ComputableInPolyTime.snd eEnv _).comp ((ComputableInPolyTime.snd _ _).comp hhd))
  have hrem := (ComputableInPolyTime.snd encNat (encList encNat)).comp
    ((ComputableInPolyTime.snd eEnv _).comp ((ComputableInPolyTime.snd _ _).comp hhd))
  have hMBits : ComputableInPolyTime (fun l : List GroundAtom => l.map encGroundAtom)
      encState (encList encBits) :=
    ComputableInPolyTime.of_eq fun l => by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [encState_def, encList_cons, ih]
  have hEnvBits : ComputableInPolyTime encodeEnvBits eEnv (encList (encPair encBits encBits)) :=
    ComputableInPolyTime.of_eq fun l => by
      induction l with
      | nil => rfl
      | cons kv xs ih =>
        simp only [encodeEnvBits_def, List.map_cons, encList_cons, eEnv] at ih ⊢
        rw [ih]; rfl
  have hcZero : ComputableInPolyTime
      (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => (0 : ℕ))
      eQ encUnary := ComputableInPolyTime.const 0
  have hcZeroN : ComputableInPolyTime
      (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => (0 : ℕ))
      eQ encNat := ComputableInPolyTime.const 0
  have hcNilN : ComputableInPolyTime
      (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => ([] : List ℕ))
      eQ (encList encNat) := ComputableInPolyTime.const []
  have hcSomeF : ComputableInPolyTime
      (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => (some false : Option Bool))
      eQ (encOption encBool) := ComputableInPolyTime.const (some false)
  have hcSomeT : ComputableInPolyTime
      (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => (some true : Option Bool))
      eQ (encOption encBool) := ComputableInPolyTime.const (some true)
  have hcNone : ComputableInPolyTime
      (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) => (none : Option Bool))
      eQ (encOption encBool) := ComputableInPolyTime.const none
  -- Branch 1: `st.1 = none`
  have hNoneBranch : ComputableInPolyTime
      (fun q : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) =>
        ecqStep q.1 (none, q.2.2)) eQ encECQState := by
    have hhd3 := ComputableInPolyTime.bitsTakeWithInput hfb (ComputableInPolyTime.const 3)
    have hbody := ComputableInPolyTime.bitsDropWithInput hfb (ComputableInPolyTime.const 3)
    have hu := ComputableInPolyTime.unframe.comp hbody
    have hd := ComputableInPolyTime.dropFrame.comp hbody
    have hDemp := (ComputableInPolyTime.listIsEmpty' encNat).comp hD
    have hDhd := ComputableInPolyTime.listHeadDWithInput hD (ComputableInPolyTime.const (0 : ℕ))
    have hDtl := (ComputableInPolyTime.listTail encNat).comp hD
    have hS := ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hctx
    have hAtom := ((ComputableInPolyTime.optionSome encBool).comp
      (poly_list_contains (hMBits.comp hS)
        (poly_evalAtomBits.comp ((hEnvBits.comp henv).prod hbody)))).prod hrest
    have hUCQ := ((ComputableInPolyTime.optionSome encBool).comp
      (poly_evalUCQB.comp (hctx.prod ((poly_decodeUCQBits.comp hu).prod henv)))).prod hrest
    have hcNotF : ComputableInPolyTime
        (fun _ : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) =>
          (((1, []), ([], (0, []))) : ECQFrame)) eQ encECQFrame :=
      ComputableInPolyTime.const (((1, []), ([], (0, []))) : ECQFrame)
    have hNot := hcNone.prod
      ((ComputableInPolyTime.cons encECQFrame).comp
        (((hcZero.prod hbody).prod (henv.prod (hcZeroN.prod hcNilN))).prod
          ((ComputableInPolyTime.cons encECQFrame).comp (hcNotF.prod hrest))))
    have hAnd := hcNone.prod
      ((ComputableInPolyTime.cons encECQFrame).comp
        (((hcZero.prod hu).prod (henv.prod (hcZeroN.prod hcNilN))).prod
          ((ComputableInPolyTime.cons encECQFrame).comp
            ((((ComputableInPolyTime.const (encOut := encUnary) (2 : ℕ)).prod hd).prod
              (henv.prod (hcZeroN.prod hcNilN))).prod hrest))))
    have hvEx := poly_bitsToNat.comp hu
    have henvExt := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hvEx.prod hDhd).prod henv)
    have hEx := ComputableInPolyTime.ite hDemp (hcSomeF.prod hrest)
      (hcNone.prod
        ((ComputableInPolyTime.cons encECQFrame).comp
          (((hcZero.prod hd).prod (henvExt.prod (hcZeroN.prod hcNilN))).prod
            ((ComputableInPolyTime.cons encECQFrame).comp
              ((((ComputableInPolyTime.const (encOut := encUnary) (3 : ℕ)).prod hd).prod
                (henv.prod (hvEx.prod hDtl))).prod hrest)))))
    have hDef := hcSomeF.prod hrest
    have hDis :=
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd3 (ComputableInPolyTime.const
          (encOut := encBits) [false, false, false])) hAtom <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd3 (ComputableInPolyTime.const
          (encOut := encBits) [false, false, true])) hUCQ <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd3 (ComputableInPolyTime.const
          (encOut := encBits) [false, true, false])) hNot <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd3 (ComputableInPolyTime.const
          (encOut := encBits) [false, true, true])) hAnd <|
      ComputableInPolyTime.ite (ComputableInPolyTime.beq hhd3 (ComputableInPolyTime.const
          (encOut := encBits) [true, false, false])) hEx hDef
    have hNonEmpty := ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq htag hcZero)
      hDis hDef
    have hAllNone := ComputableInPolyTime.ite hstkEmpty
      (ComputableInPolyTime.const (encOut := encECQState) (some false, ([] : List ECQFrame)))
      hNonEmpty
    exact hAllNone.of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨D, ctx⟩, ⟨o, stk⟩⟩
      cases stk with
      | nil => rfl
      | cons f rest =>
        rcases f with ⟨⟨tag, fb⟩, ⟨env, ⟨v, rem⟩⟩⟩
        simp only [Function.comp_apply, List.isEmpty_cons, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte]
        by_cases htag0 : (tag == 0) = true
        · simp only [htag0, ↓reduceIte]
          have hteq : tag = 0 := by simpa using htag0
          subst hteq
          dsimp only [ecqStep]
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases h1 : (fb.take 3 == [false, false, false]) = true
          · simp only [h1, ↓reduceIte]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : (fb.take 3 == [false, false, true]) = true
            · simp only [h2, ↓reduceIte]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : (fb.take 3 == [false, true, false]) = true
              · simp only [h3, ↓reduceIte]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : (fb.take 3 == [false, true, true]) = true
                · simp only [h4, ↓reduceIte]
                · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                  by_cases h5 : (fb.take 3 == [true, false, false]) = true
                  · simp only [h5, ↓reduceIte]
                    cases D <;> simp
                  · simp only [h5, Bool.false_eq_true, ↓reduceIte]
        · have hne : (tag == 0) = false := Bool.eq_false_iff.mpr htag0
          simp only [ecqStep, hne, Bool.false_eq_true, ↓reduceIte]
  -- Branch 2: `st.1 = some b`
  have hSomeBranch : ComputableInPolyTime
      (fun q : (List ℕ × EvalCQCtx) × (Option Bool × List ECQFrame) =>
        ecqStep q.1 (some (q.2.1.getD false), q.2.2)) eQ encECQState := by
    have hb := ComputableInPolyTime.optionGetDWithInput hopt (ComputableInPolyTime.const false)
    have hremEmp := (ComputableInPolyTime.listIsEmpty' encNat).comp hrem
    have hremHd := ComputableInPolyTime.listHeadDWithInput hrem (ComputableInPolyTime.const (0 : ℕ))
    have hremTl := (ComputableInPolyTime.listTail encNat).comp hrem
    have hB1 := ((ComputableInPolyTime.optionSome encBool).comp (poly_bool_not' hb)).prod hrest
    have hEvalFb := hcNone.prod
      ((ComputableInPolyTime.cons encECQFrame).comp
        (((hcZero.prod hfb).prod (henv.prod (hcZeroN.prod hcNilN))).prod hrest))
    have hB2 := ComputableInPolyTime.ite hb hEvalFb (hcSomeF.prod hrest)
    have henvNext := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hv.prod hremHd).prod henv)
    have hExNext := ComputableInPolyTime.ite hremEmp (hcSomeF.prod hrest)
      (hcNone.prod
        ((ComputableInPolyTime.cons encECQFrame).comp
          (((hcZero.prod hfb).prod (henvNext.prod (hcZeroN.prod hcNilN))).prod
            ((ComputableInPolyTime.cons encECQFrame).comp
              ((((ComputableInPolyTime.const (encOut := encUnary) (3 : ℕ)).prod hfb).prod
                (henv.prod (hv.prod hremTl))).prod hrest)))))
    have hB3 := ComputableInPolyTime.ite hb (hcSomeT.prod hrest) hExNext
    have hDef := ((ComputableInPolyTime.optionSome encBool).comp hb).prod hrest
    have hNonEmpty :=
      ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq htag
        (ComputableInPolyTime.const 1)) hB1 <|
      ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq htag
        (ComputableInPolyTime.const 2)) hB2 <|
      ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq htag
        (ComputableInPolyTime.const 3)) hB3 hDef
    have hAllSome := ComputableInPolyTime.ite hstkEmpty
      (((ComputableInPolyTime.optionSome encBool).comp hb).prod
        (ComputableInPolyTime.const (encOut := encList encECQFrame) []))
      hNonEmpty
    exact hAllSome.of_enc_eq fun q => by
      congr 1
      rcases q with ⟨⟨D, ctx⟩, ⟨o, stk⟩⟩
      cases stk with
      | nil => rfl
      | cons f rest =>
        rcases f with ⟨⟨tag, fb⟩, ⟨env, ⟨v, rem⟩⟩⟩
        simp only [Function.comp_apply, List.isEmpty_cons, List.headD_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte, ecqStep]
        by_cases h1 : (tag == 1) = true
        · simp only [h1, ↓reduceIte]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (tag == 2) = true
          · simp only [h2, ↓reduceIte]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : (tag == 3) = true
            · simp only [h3, ↓reduceIte]
              cases o with
              | none => cases rem <;> simp
              | some b => cases b <;> cases rem <;> simp
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.optionIsSome hopt)
    hSomeBranch hNoneBranch).of_enc_eq fun q => by
    congr 1
    rcases q with ⟨par, ⟨o, stk⟩⟩
    cases o <;> simp

private theorem ecqStep_iterate_enc_bound
    (q : ((List ℕ × EvalCQCtx) × (List (ℕ × ℕ) × ECQ)) × ℕ) (i : ℕ) :
    let eIn := encPair (encPair (encPair (encList encNat) encEvalCQCtx)
      (encPair (encList (encPair encNat encNat)) encECQ)) encUnary
    (encECQState ((ecqStep q.1.1)^[i]
      (none, [((0, encECQ q.1.2.2), (q.1.2.1, (0, [])))]))).length ≤
      100 * ((eIn q).length + 1) ^ 3 := by
  intro eIn
  set N := (eIn q).length
  have hDlen : (encList encNat q.1.1.1).length ≤ N := by
    simp only [N, eIn, length_encPair]; omega
  have henvLen : (encList (encPair encNat encNat) q.1.2.1).length ≤ N := by
    simp only [N, eIn, length_encPair]; omega
  have hφlen : (encECQ q.1.2.2).length ≤ N := by
    simp only [N, eIn, length_encPair]; omega
  have hDcnt : q.1.1.1.length ≤ N := by
    have : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := by
      intro l; induction l with
      | nil => simp [encList_nil]
      | cons _ _ ih => simp [encList_cons, length_frame]; omega
    exact le_trans (this q.1.1.1) hDlen
  have henvCnt : q.1.2.1.length ≤ N := by
    have : ∀ l : List (ℕ × ℕ), l.length ≤ (encList (encPair encNat encNat) l).length := by
      intro l; induction l with
      | nil => simp [encList_nil]
      | cons _ _ ih => simp [encList_cons, length_frame]; omega
    exact le_trans (this q.1.2.1) henvLen
  have hDB : ∀ o ∈ q.1.1.1, (encNat o).length ≤ N := fun o ho =>
    le_trans (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      q.1.1.1 o ho) hDlen
  have henvB : ∀ kv ∈ q.1.2.1, (encNat kv.1).length ≤ N ∧ (encNat kv.2).length ≤ N := by
    intro kv hkv
    have hle := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
      (encL := encList (encPair encNat encNat)) q.1.2.1 kv hkv
    simp only [length_encPair] at hle
    omega
  obtain ⟨k, _, heq, htr⟩ := ecqStep_eval_spec q.1.1.1 q.1.1.2 N hDB q.1.2.2 hφlen
    q.1.2.1 henvB []
  have hstBound :
      let st := (ecqStep q.1.1)^[i] (none, [((0, encECQ q.1.2.2), (q.1.2.1, (0, [])))])
      st.2.length ≤ N + 1 ∧ ∀ f ∈ st.2, ECQFrameBounded N (2 * N) N f := by
    by_cases hik : i ≤ k
    · obtain ⟨hlen, hfr⟩ := htr i hik
      have hdep : ecqDepth q.1.2.2 ≤ N :=
        le_trans (ecqDepth_le_ecqSize _) (le_trans (ecqSize_le_encLen _) hφlen)
      refine ⟨by simp at hlen; omega, fun f hf => ?_⟩
      rcases hfr f hf with hnil | hfb
      · simp at hnil
      · exact hfb.mono le_rfl (by omega) hDcnt
    · rw [show i = (i - k) + k by omega, Function.iterate_add_apply, heq, ecqStep_done_iter]
      simp
  rcases hstBound with ⟨hstLen, hstFr⟩
  set st := (ecqStep q.1.1)^[i] (none, [((0, encECQ q.1.2.2), (q.1.2.1, (0, [])))])
  have hoptLen : (encOption encBool st.1).length ≤ 2 := by
    cases st.1 with
    | none => decide
    | some b => cases b <;> decide
  have hframeBound : ∀ f ∈ st.2, (encECQFrame f).length ≤ 25 + 17 * N + 26 * N ^ 2 := by
    intro f hf
    have hle := encECQFrame_length_le (hstFr f hf)
    have hsq : N * N = N ^ 2 := (sq N).symm
    nlinarith
  have hstkBits : ∀ l : List ECQFrame,
      (∀ f ∈ l, (encECQFrame f).length ≤ 25 + 17 * N + 26 * N ^ 2) →
      (encList encECQFrame l).length ≤ l.length * (2 * (25 + 17 * N + 26 * N ^ 2) + 1) := by
    intro l hl
    induction l with
    | nil => simp [encList_nil]
    | cons f fs ih =>
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have := hl f List.mem_cons_self
      have := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      have hm : (fs.length + 1) * (2 * (25 + 17 * N + 26 * N ^ 2) + 1) =
          fs.length * (2 * (25 + 17 * N + 26 * N ^ 2) + 1) +
          (2 * (25 + 17 * N + 26 * N ^ 2) + 1) := by ring
      omega
  have hlistLe := le_trans (hstkBits st.2 hframeBound) (Nat.mul_le_mul_right _ hstLen)
  have hrew : 2 * (25 + 17 * N + 26 * N ^ 2) + 1 = 51 + 34 * N + 52 * N ^ 2 := by ring
  rw [hrew] at hlistLe
  simp only [encECQState, length_encPair]
  have hpoly : 5 + (N + 1) * (51 + 34 * N + 52 * N ^ 2) ≤ 100 * (N + 1) ^ 3 := by
    have h1 : (N + 1) ^ 3 = N ^ 3 + 3 * N ^ 2 + 3 * N + 1 := by ring
    have h2 : (N + 1) * (51 + 34 * N + 52 * N ^ 2) =
        52 * N ^ 3 + 86 * N ^ 2 + 85 * N + 51 := by ring
    nlinarith
  omega

theorem poly_evalECQStack :
    ComputableInPolyTime
      (fun q : ((List ℕ × EvalCQCtx) × (List (ℕ × ℕ) × ECQ)) × ℕ =>
        evalECQStack q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair (encList encNat) encEvalCQCtx)
        (encPair (encList (encPair encNat encNat)) encECQ)) encUnary)
      encBool := by
  let ePar := encPair (encList encNat) encEvalCQCtx
  let eEnv := encList (encPair encNat encNat)
  let eEF := encPair eEnv encECQ
  let eIn := encPair (encPair ePar eEF) encUnary
  have hpar := (ComputableInPolyTime.fst ePar eEF).comp
    (ComputableInPolyTime.fst (encPair ePar eEF) encUnary)
  have henv := (ComputableInPolyTime.fst eEnv encECQ).comp
    ((ComputableInPolyTime.snd ePar eEF).comp
      (ComputableInPolyTime.fst (encPair ePar eEF) encUnary))
  have hφ := (ComputableInPolyTime.snd eEnv encECQ).comp
    ((ComputableInPolyTime.snd ePar eEF).comp
      (ComputableInPolyTime.fst (encPair ePar eEF) encUnary))
  have hφBits : ComputableInPolyTime (fun φ : ECQ => encECQ φ) encECQ encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hframe : ComputableInPolyTime
      (fun q : ((List ℕ × EvalCQCtx) × (List (ℕ × ℕ) × ECQ)) × ℕ =>
        (((0, encECQ q.1.2.2), (q.1.2.1, (0, []))) : ECQFrame))
      eIn encECQFrame :=
    (((ComputableInPolyTime.const (encIn := eIn) (encOut := encUnary) (0 : ℕ)).prod
        (hφBits.comp hφ)).prod
      (henv.prod (ComputableInPolyTime.const (encIn := eIn)
        (encOut := encPair encNat (encList encNat)) ((0 : ℕ), ([] : List ℕ))))).of_enc_eq
      fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun q : ((List ℕ × EvalCQCtx) × (List (ℕ × ℕ) × ECQ)) × ℕ =>
        ((none : Option Bool), [((0, encECQ q.1.2.2), (q.1.2.1, (0, [])))]))
      eIn encECQState :=
    ((ComputableInPolyTime.const (encIn := eIn) (encOut := encOption encBool) none).prod
      ((ComputableInPolyTime.cons encECQFrame).comp
        (hframe.prod (ComputableInPolyTime.const (encIn := eIn)
          (encOut := encList encECQFrame) [])))).of_enc_eq fun _ => rfl
  have hiter := ComputableInPolyTime.iterateWith (encIn := eIn) (encPar := ePar)
    (encState := encECQState)
    (par := fun q => q.1.1) (count := fun q => q.2)
    (init := fun q => (none, [((0, encECQ q.1.2.2), (q.1.2.1, (0, [])))]))
    (step := ecqStep) hpar (ComputableInPolyTime.snd _ _) hinit poly_ecqStep
    (bound := fun q => 100 * ((eIn q).length + 1) ^ 3)
    ⟨fun N => 100 * (N + 1) ^ 3, by fun_prop, fun _ => le_rfl⟩
    (fun q i _ => ecqStep_iterate_enc_bound q i)
  exact (ComputableInPolyTime.optionGetDWithInput
    ((ComputableInPolyTime.fst (encOption encBool) (encList encECQFrame)).comp hiter)
    (ComputableInPolyTime.const (encOut := encBool) false)).of_enc_eq fun _ => rfl

theorem ecqSize_eq1 (a : Atom) :
    ecqSize (ECQ.atom a) = 1 := rfl

theorem ecqSize_eq2 (q : UCQ) (freeVars : List ℕ) :
    ecqSize (ECQ.ucq q freeVars) = 1 := rfl

theorem ecqSize_eq3 (φ : ECQ) :
    ecqSize φ.not = ecqSize φ + 1 := rfl

theorem ecqSize_eq4 (v : ℕ) (φ : ECQ) :
    ecqSize (ECQ.ex v φ) = ecqSize φ + 1 := rfl

theorem ecqSize_eq5 (φ ψ : ECQ) :
    ecqSize (φ.and ψ) = ecqSize φ + ecqSize ψ + 1 := rfl

end Papers.arxiv_2203_09361
