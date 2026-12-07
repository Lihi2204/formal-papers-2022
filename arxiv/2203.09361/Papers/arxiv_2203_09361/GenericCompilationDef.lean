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

public import Papers.arxiv_2203_09361.Planning
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Nat.Pairing

/-!
# Generic Compilation Construction (Definition 5)

This module contains the construction of **Definition 5** (`def:compilation`) from Section 3 of
Borgwardt et al. (`arXiv:2203.09361`): disjoint predicate allocation, `compileDomain`,
`compileInit`, `compileGoal`, polynomial-time computability of `f_i` and `f_g`, and
well-formedness / stratification preservation. The simulation proofs and **Theorem 1** are in
`Papers.arxiv_2203_09361.GenericCompilation`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

/-! ### Disjoint Predicate Allocation -/

/-- Nullary flag predicate `S` activated by the initializing action `a_{S,N}`. -/
@[expose]
def predS : PredSym := ⟨0, 0⟩

/-- Unary original-object predicate `Orig(x)` (equivalent to `¬ N(x)` in Def. 5). -/
@[expose]
def predOrig : PredSym := ⟨2, 1⟩

/-- Nullary inconsistency predicate `P_⊥` (derived iff `s ∪ T` is inconsistent). -/
@[expose]
def predPBot : PredSym := ⟨1, 0⟩

/-- Shift an original eKAB predicate into the even base-predicate namespace (`id ≥ 4`). -/
@[expose]
def shiftBase (p : PredSym) : PredSym := ⟨2 * p.id + 4, p.arity⟩

/-- Private domain-guard predicate for rewriting index `k`, tracking `O ∪ rw.prog.consts`.
Always has odd `id ≥ 3` and never collides with `renameRewPred`. -/
@[expose]
def rwDomPred (k : ℕ) : PredSym :=
  ⟨2 * Nat.pair k 0 + 3, 1⟩

/-- Private derived-predicate copy for rewriting index `k`. Always has odd `id ≥ 3`. -/
@[expose]
def renameRewPred (k : ℕ) (p : PredSym) : PredSym :=
  ⟨2 * Nat.pair k (p.id + 1) + 3, p.arity⟩

theorem shiftBase_injective : Function.Injective shiftBase := by
  intro p q h
  cases p with
  | mk id1 ar1 =>
    cases q with
    | mk id2 ar2 =>
      simp only [shiftBase, PredSym.mk.injEq] at h
      have hid : id1 = id2 := by omega
      exact congrArg₂ PredSym.mk hid h.2

theorem renameRewPred_injective (k : ℕ) : Function.Injective (renameRewPred k) := by
  intro p q h
  cases p with
  | mk id1 ar1 =>
    cases q with
    | mk id2 ar2 =>
      simp only [renameRewPred, PredSym.mk.injEq] at h
      have hp : Nat.pair k (id1 + 1) = Nat.pair k (id2 + 1) := by omega
      have hpair := Nat.pair_eq_pair.mp hp
      have hid : id1 = id2 := by omega
      exact congrArg₂ PredSym.mk hid h.2

theorem renameRewPred_ne_of_ne {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) (p q : PredSym) :
    renameRewPred k₁ p ≠ renameRewPred k₂ q := by
  intro h
  simp only [renameRewPred, PredSym.mk.injEq] at h
  have hp : Nat.pair k₁ (p.id + 1) = Nat.pair k₂ (q.id + 1) := by omega
  exact hk (Nat.pair_eq_pair.mp hp).1

theorem rwDomPred_ne_renameRewPred (k₁ k₂ : ℕ) (p : PredSym) :
    rwDomPred k₁ ≠ renameRewPred k₂ p := by
  intro h
  simp only [rwDomPred, renameRewPred, PredSym.mk.injEq] at h
  have hp : Nat.pair k₁ 0 = Nat.pair k₂ (p.id + 1) := by omega
  have hpair := (Nat.pair_eq_pair.mp hp).2
  omega

theorem rwDomPred_ne_of_ne {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    rwDomPred k₁ ≠ rwDomPred k₂ := by
  intro h
  simp only [rwDomPred, PredSym.mk.injEq] at h
  have hp : Nat.pair k₁ 0 = Nat.pair k₂ 0 := by omega
  exact hk (Nat.pair_eq_pair.mp hp).1

theorem shiftBase_ne_predS (p : PredSym) : shiftBase p ≠ predS := by
  cases p; intro h; simp only [shiftBase, predS, PredSym.mk.injEq] at h; omega

theorem shiftBase_ne_predOrig (p : PredSym) : shiftBase p ≠ predOrig := by
  cases p; intro h; simp only [shiftBase, predOrig, PredSym.mk.injEq] at h; omega

theorem shiftBase_ne_predPBot (p : PredSym) : shiftBase p ≠ predPBot := by
  cases p; intro h; simp only [shiftBase, predPBot, PredSym.mk.injEq] at h; omega

theorem shiftBase_ne_renameRewPred (k : ℕ) (p q : PredSym) :
    shiftBase p ≠ renameRewPred k q := by
  intro h; simp only [shiftBase, renameRewPred, PredSym.mk.injEq] at h; omega

theorem shiftBase_ne_rwDomPred (k : ℕ) (p : PredSym) :
    shiftBase p ≠ rwDomPred k := by
  cases p; intro h; simp only [shiftBase, rwDomPred, PredSym.mk.injEq] at h; omega

theorem predS_ne_predOrig : predS ≠ predOrig := by
  intro h; simp [predS, predOrig] at h

theorem predS_ne_predPBot : predS ≠ predPBot := by
  intro h; simp [predS, predPBot] at h

theorem predOrig_ne_predPBot : predOrig ≠ predPBot := by
  intro h; simp [predOrig, predPBot] at h

theorem predS_ne_renameRewPred (k : ℕ) (p : PredSym) : predS ≠ renameRewPred k p := by
  cases p; intro h; simp only [predS, renameRewPred, PredSym.mk.injEq] at h; omega

theorem predOrig_ne_renameRewPred (k : ℕ) (p : PredSym) : predOrig ≠ renameRewPred k p := by
  cases p; intro h; simp only [predOrig, renameRewPred, PredSym.mk.injEq] at h; omega

theorem predPBot_ne_renameRewPred (k : ℕ) (p : PredSym) : predPBot ≠ renameRewPred k p := by
  cases p; intro h; simp only [predPBot, renameRewPred, PredSym.mk.injEq] at h; omega

theorem predS_ne_rwDomPred (k : ℕ) : predS ≠ rwDomPred k := by
  intro h; simp only [predS, rwDomPred, PredSym.mk.injEq] at h; omega

theorem predOrig_ne_rwDomPred (k : ℕ) : predOrig ≠ rwDomPred k := by
  intro h; simp only [predOrig, rwDomPred, PredSym.mk.injEq] at h; omega

theorem predPBot_ne_rwDomPred (k : ℕ) : predPBot ≠ rwDomPred k := by
  intro h; simp only [predPBot, rwDomPred, PredSym.mk.injEq] at h; omega

/-! ### Rewritable eKAB Domains -/

/-- All `(UCQ, freeVars)` pairs occurring in an eKAB domain description. -/
@[expose]
def EKABDomain.allUCQs (Δ : EKABDomain) : List (UCQ × List ℕ) :=
  Δ.actions.flatMap fun a => a.pre.ucqs ++ a.effs.flatMap fun e => e.cond.ucqs

/-- A fresh unary domain predicate disjoint from `Δ.preds`, `Δ.tbox.preds`, and all UCQs in `Δ`,
used to feed `Orig(o)` into each rewriting namespace so that all objects `o ∈ O` lie in the
active domain of the copied state. -/
@[expose]
def EKABDomain.domPred (Δ : EKABDomain) : PredSym :=
  let m1 := Δ.preds.foldr (fun p acc => max p.id acc) 0
  let m2 := Δ.tbox.preds.sup PredSym.id
  let m3 := Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0
  ⟨max m1 (max m2 m3) + 1, 1⟩

/-- The extended predicate list `Δ.domPred :: Δ.preds` copied into each rewriting namespace. -/
@[expose]
def EKABDomain.rewPreds (Δ : EKABDomain) : List PredSym :=
  Δ.domPred :: Δ.preds

/-- The original signature seen by rewritings for `Δ`: `Δ.preds` together with `Δ.domPred`. -/
@[expose]
def EKABDomain.rewSig (Δ : EKABDomain) : Finset PredSym :=
  Δ.rewPreds.toFinset

/-- Source predicate in the compiled PDDL state copied into `p ∈ Δ.rewPreds`. -/
@[expose]
def EKABDomain.srcPred (Δ : EKABDomain) (p : PredSym) : PredSym :=
  if p = Δ.domPred then predOrig else shiftBase p

theorem EKABDomain.domPred_not_mem_preds (Δ : EKABDomain) : Δ.domPred ∉ Δ.preds := by
  intro h
  have hle : Δ.domPred.id ≤ Δ.preds.foldr (fun p acc => max p.id acc) 0 := by
    have : ∀ (ps : List PredSym) (p : PredSym), p ∈ ps →
        p.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
      intro ps p hp
      induction ps with
      | nil => cases hp
      | cons hd tl ih =>
        rcases List.mem_cons.mp hp with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact this Δ.preds Δ.domPred h
  simp only [EKABDomain.domPred] at hle
  omega

theorem EKABDomain.domPred_not_mem_tbox (Δ : EKABDomain) : Δ.domPred ∉ Δ.tbox.preds := by
  intro h
  have hle : Δ.domPred.id ≤ Δ.tbox.preds.sup PredSym.id := Finset.le_sup (f := PredSym.id) h
  simp only [EKABDomain.domPred] at hle
  omega

theorem EKABDomain.domPred_not_mem_ucq (Δ : EKABDomain) {u : UCQ × List ℕ} (hu : u ∈ Δ.allUCQs) :
    Δ.domPred ∉ u.1.preds := by
  intro h
  have hle1 : Δ.domPred.id ≤ u.1.preds.sup PredSym.id := Finset.le_sup (f := PredSym.id) h
  have hle2 : u.1.preds.sup PredSym.id ≤
      Δ.allUCQs.foldr (fun v acc => max (v.1.preds.sup PredSym.id) acc) 0 := by
    have : ∀ (us : List (UCQ × List ℕ)) (v : UCQ × List ℕ), v ∈ us →
        v.1.preds.sup PredSym.id ≤
          us.foldr (fun w acc => max (w.1.preds.sup PredSym.id) acc) 0 := by
      intro us v hv
      induction us with
      | nil => cases hv
      | cons hd tl ih =>
        rcases List.mem_cons.mp hv with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    exact this Δ.allUCQs u hu
  simp only [EKABDomain.domPred] at hle1
  omega

/-- A bundle of Datalog¬ rewritings for `⊥` and every UCQ in an eKAB domain `Δ`. -/
structure DomainRewriting (Δ : EKABDomain) where
  /-- Rewriting for inconsistency `⊥`. -/
  rwBot : DatalogNegRewriting Δ.rewSig Δ.tbox botUCQ []
  /-- Rewriting for each `(q, fv)` occurring in `Δ`. -/
  rwUCQ : ∀ p ∈ Δ.allUCQs, DatalogNegRewriting Δ.rewSig Δ.tbox p.1 p.2

/-- The class of eKAB domains whose TBox admits Datalog¬-rewritings for `⊥` and all UCQs
occurring in the domain. -/
@[expose]
def RewritableEKABDomains : Set EKABDomain :=
  { Δ | Nonempty (DomainRewriting Δ) }

/-- A uniform choice of rewritings on a class `Class` of eKAB domains. -/
abbrev RewritingFamily (Class : Set EKABDomain) :=
  ∀ Δ : EKABDomain, Δ ∈ Class → DomainRewriting Δ

/-! ### Definition 5: Generic Compilation Construction -/

/-- Standard variable list `[0, 1, ..., n - 1]` as terms. -/
@[expose]
def varTerms (n : ℕ) : List Term :=
  (List.range n).map Term.var

/-- Copying rule `renameRewPred k p (x₀..x_{ar-1}) ← Δ.srcPred p (x₀..x_{ar-1})`. -/
@[expose]
def copyRule (Δ : EKABDomain) (k : ℕ) (p : PredSym) : DatalogRule :=
  ⟨⟨renameRewPred k p, varTerms p.arity⟩, [⟨true, ⟨Δ.srcPred p, varTerms p.arity⟩⟩]⟩

/-- Copy rules for all predicates in `Δ.rewPreds` into namespace `k`. -/
@[expose]
def copyRules (Δ : EKABDomain) (k : ℕ) : DatalogProgram :=
  Δ.rewPreds.map (copyRule Δ k)

/-- Clamped stratum index for a rewriting: predicates occurring in `rw.prog` retain their
original stratum `< rw.strat.numStrata`, while unused predicates receive `rw.strat.numStrata`. -/
@[expose]
def clampedStratum {sig : Finset PredSym} {T : TBox} {q : UCQ} {fv : List ℕ}
    (rw : DatalogNegRewriting sig T q fv) (p : PredSym) : ℕ :=
  min (rw.strat.stratum p) rw.strat.numStrata

/-- All constants occurring in `DomainRewriting Δ` (`f_o(Δ)` in Definition 5). -/
@[expose]
noncomputable def DomainRewriting.allConsts {Δ : EKABDomain} (D : DomainRewriting Δ) :
    List ℕ :=
  let cBot := D.rwBot.prog.consts.toList
  let cUCQs := Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ => (D.rwUCQ p hp).prog.consts.toList
  cBot ++ cUCQs

/-- Translate an ECQ into an FO formula over the compiled PDDL signature, replacing each `[q]`
by its renamed answer predicate and guarding `∃ v` with `Orig(v)`. -/
@[expose]
def compileECQ (ansOf : UCQ → List ℕ → PredSym) : ECQ → FOFormula
  | .atom a => .atom (a.mapPred shiftBase)
  | .ucq q fv => .atom ⟨ansOf q fv, fv.map Term.var⟩
  | .not φ => .not (compileECQ ansOf φ)
  | .and φ ψ => .and (compileECQ ansOf φ) (compileECQ ansOf ψ)
  | .ex v φ => .ex v (.and (.atom ⟨predOrig, [.var v]⟩) (compileECQ ansOf φ))

/-- Guard a list of variables with `Orig(v)` (representing `¬ N(v)`). -/
@[expose]
def origGuard (vs : List ℕ) : FOFormula :=
  FOFormula.bigAnd (vs.map fun v => .atom ⟨predOrig, [.var v]⟩)

/-- The initializing action `a_{S,N}` (`generic-compilation.tex:30`):
precondition `¬ S`, unconditional effect adding `S`. -/
@[expose]
def initAction : PDDLAction :=
  ⟨[], .not (.atom ⟨predS, []⟩), [⟨[], .top, [⟨predS, []⟩], []⟩]⟩

/-- Translate an eKAB effect into a PDDL effect with `Orig(y⃗)` guard on effect variables. -/
@[expose]
def compileEffect (ansOf : UCQ → List ℕ → PredSym) (e : EKABEffect) : PDDLEffect :=
  ⟨e.vars, .and (origGuard e.vars) (compileECQ ansOf e.cond), e.add.map (Atom.mapPred shiftBase),
   e.del.map (Atom.mapPred shiftBase)⟩

/-- Translate an eKAB action into a PDDL action (`generic-compilation.tex:46`). -/
@[expose]
def compileAction (ansOf : UCQ → List ℕ → PredSym) (a : EKABAction) : PDDLAction :=
  ⟨a.params, .and (.atom ⟨predS, []⟩)
     (.and (origGuard a.params)
       (.and (.not (.atom ⟨predPBot, []⟩)) (compileECQ ansOf a.pre))),
   a.effs.map (compileEffect ansOf)⟩

/-- Attach indices `1, 2, ...` to `Δ.allUCQs` to assign disjoint namespaces. -/
@[expose]
def indexedUCQs (Δ : EKABDomain) : List (ℕ × (UCQ × List ℕ)) :=
  (Δ.allUCQs.zipIdx 1).map fun ⟨p, idx⟩ => (idx, p)

/-- Look up the namespace index of `(q, fv)` in `Δ.allUCQs`. -/
@[expose]
def ucqIndex (Δ : EKABDomain) (q : UCQ) (fv : List ℕ) : ℕ :=
  match (indexedUCQs Δ).find? (fun entry => entry.2 == (q, fv)) with
  | some (idx, _) => idx
  | none => 0

/-- Extract the rewritten answer predicate for `(q, fv)` from `DomainRewriting Δ`. -/
@[expose]
def ansPredOf {Δ : EKABDomain} (D : DomainRewriting Δ) (q : UCQ) (fv : List ℕ) : PredSym :=
  if h : (q, fv) ∈ Δ.allUCQs then
    renameRewPred (ucqIndex Δ q fv) (D.rwUCQ (q, fv) h).ansPred
  else
    predPBot

/-- Maximum stratum bound across all rewritings in `D`. -/
@[expose]
def maxRewStrata {Δ : EKABDomain} (D : DomainRewriting Δ) : ℕ :=
  Δ.allUCQs.attach.foldr (fun ⟨p, hp⟩ acc => max ((D.rwUCQ p hp).strat.numStrata + 1) acc)
    (D.rwBot.strat.numStrata + 1)

/-- Guard all rule variables of `r` with `rwDomPred k`, restricting grounding to `O ∪ R.consts`. -/
@[expose]
noncomputable def guardRule (k : ℕ) (r : DatalogRule) : DatalogRule :=
  ⟨r.head.mapPred (renameRewPred k),
   r.body.map (Literal.mapPred (renameRewPred k)) ++
     r.vars.toList.map (fun v => ⟨true, ⟨rwDomPred k, [.var v]⟩⟩)⟩

/-- Domain-guard rules populating `rwDomPred k` with `O` (via `predOrig`) and `cs` (`R.consts`). -/
@[expose]
noncomputable def domRules (k : ℕ) (cs : Finset ℕ) : DatalogProgram :=
  ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩ ::
    cs.toList.map (fun c => ⟨⟨rwDomPred k, [.const c]⟩, []⟩)

/-- Build the compiled PDDL domain `f_δ(Δ)` of **Definition 5** (`def:compilation`). -/
@[expose]
noncomputable def compileDomain (Δ : EKABDomain) (D : DomainRewriting Δ) : PDDLDomain :=
  let rwBotProg := D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts
  let copyBot := copyRules Δ 0
  let rwUCQProgs : DatalogProgram :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
        copyRules Δ k
  let maxS := maxRewStrata D
  let pbotRule : DatalogRule :=
    ⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩
  let allRules := rwBotProg ++ copyBot ++ rwUCQProgs ++ [pbotRule]
  let botPredList : List PredSym :=
    D.rwBot.ansPred :: (D.rwBot.prog.preds.toList ++ Δ.rewPreds)
  let botPreds : List PredSym := rwDomPred 0 :: botPredList.map (renameRewPred 0)
  let ucqPreds : List PredSym :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      rwDomPred k ::
        ((D.rwUCQ p hp).ansPred :: ((D.rwUCQ p hp).prog.preds.toList ++ Δ.rewPreds)).map
          (renameRewPred k)
  let allDerPreds : List PredSym := predPBot :: (botPreds ++ ucqPreds)
  let botTable : List (PredSym × ℕ) :=
    (rwDomPred 0, 0) :: botPredList.map fun p => (renameRewPred 0 p, clampedStratum D.rwBot p)
  let ucqTable : List (PredSym × ℕ) :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      (rwDomPred k, 0) ::
        ((D.rwUCQ p hp).ansPred :: ((D.rwUCQ p hp).prog.preds.toList ++ Δ.rewPreds)).map fun q =>
          (renameRewPred k q, clampedStratum (D.rwUCQ p hp) q)
  ⟨predS :: predOrig :: Δ.preds.map shiftBase, allDerPreds,
   initAction :: Δ.actions.map (compileAction (ansPredOf D)), allRules, maxS + 1,
   (predPBot, maxS) :: (botTable ++ ucqTable)⟩

/-- Initial-state translation `f_i(O, I)` of Definition 5: shift original state predicates and
mark every original object `o ∈ O` with `Orig(o)`. -/
@[expose]
def compileInit (p : List ℕ × State) : State :=
  p.2.map (GroundAtom.mapPred shiftBase) ++ p.1.map (fun o => ⟨predOrig, [o]⟩)

/-- Goal translation `f_g(O, g)` of Definition 5: `S ∧ ¬ P_⊥ ∧ shiftBase(g)`. -/
@[expose]
def compileGoal (p : List ℕ × GroundAtom) : FOFormula :=
  .and (.atom ⟨predS, []⟩)
    (.and (.not (.atom ⟨predPBot, []⟩)) (.atom (p.2.mapPred shiftBase).toAtom))

/-! ### Polynomial-Time Computability of `f_i` and `f_g` -/

private theorem computableInPolyTime_shiftBase :
    ComputableInPolyTime shiftBase encPredSym encPredSym := by
  have h1 : ComputableInPolyTime (fun p : PredSym => (p.id, p.arity))
      encPredSym (encPair encNat encNat) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => (2 * q.1 + 4, q.2))
      (encPair encNat encNat) (encPair encNat encNat) := by
    have hmul : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.1)
        (encPair encNat encNat) encNat :=
      ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst encNat encNat))
    have hadd : ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.1 + 4)
        (encPair encNat encNat) encNat :=
      ComputableInPolyTime.binary_add.comp (hmul.prod (ComputableInPolyTime.const 4))
    exact hadd.prod (ComputableInPolyTime.snd encNat encNat)
  exact (h2.comp h1).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mapPred_shiftBase :
    ComputableInPolyTime (GroundAtom.mapPred shiftBase) encGroundAtom encGroundAtom := by
  have h1 : ComputableInPolyTime (fun a : GroundAtom => (a.pred, a.args))
      encGroundAtom (encPair encPredSym (encList encNat)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h2 : ComputableInPolyTime (fun q : PredSym × List ℕ => (shiftBase q.1, q.2))
      (encPair encPredSym (encList encNat)) (encPair encPredSym (encList encNat)) :=
    (computableInPolyTime_shiftBase.comp
      (ComputableInPolyTime.fst encPredSym (encList encNat))).prod
      (ComputableInPolyTime.snd encPredSym (encList encNat))
  exact (h2.comp h1).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mkOrigAtom :
    ComputableInPolyTime (fun o : ℕ => GroundAtom.mk predOrig [o]) encNat encGroundAtom := by
  have hnil : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encNat (encList encNat) :=
    ComputableInPolyTime.const []
  have hsing : ComputableInPolyTime (fun o : ℕ => [o]) encNat (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (ComputableInPolyTime.id'.prod hnil)
  have h1 : ComputableInPolyTime (fun o : ℕ => (predOrig, [o]))
      encNat (encPair encPredSym (encList encNat)) :=
    (ComputableInPolyTime.const predOrig).prod hsing
  exact h1.of_enc_eq fun _ => rfl

/-- `f_i` is polynomial-time computable (Condition (B) of Definition 4). -/
theorem computableInPolyTime_compileInit :
    ComputableInPolyTime compileInit (encPair (encList encNat) encState) encState := by
  have hleft : ComputableInPolyTime
      (fun p : List ℕ × State => p.2.map (GroundAtom.mapPred shiftBase))
      (encPair (encList encNat) encState) encState :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_mapPred_shiftBase.comp (ComputableInPolyTime.snd encBool encGroundAtom))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.snd (encList encNat) encState)
  have hright : ComputableInPolyTime
      (fun p : List ℕ × State => p.1.map (fun o => GroundAtom.mk predOrig [o]))
      (encPair (encList encNat) encState) encState :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_mkOrigAtom.comp (ComputableInPolyTime.snd encBool encNat))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.fst (encList encNat) encState)
  exact (ComputableInPolyTime.listAppend encGroundAtom).comp (hleft.prod hright)

private theorem computableInPolyTime_termConst :
    ComputableInPolyTime Term.const encNat encTerm := by
  have h1 : ComputableInPolyTime (fun n : ℕ => [true] ++ encNat n) encNat encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
      (ComputableInPolyTime.of_eq fun _ => rfl)
  exact h1.of_enc_eq fun _ => by simp only [encTerm_def, List.singleton_append]; rfl

/-- `f_g` is polynomial-time computable (Condition (B) of Definition 4). -/
theorem computableInPolyTime_compileGoal :
    ComputableInPolyTime compileGoal (encPair (encList encNat) encGroundAtom) encFOFormula := by
  have htoAtom : ComputableInPolyTime GroundAtom.toAtom encGroundAtom encAtom := by
    have h1 : ComputableInPolyTime (fun a : GroundAtom => (a.pred, a.args))
        encGroundAtom (encPair encPredSym (encList encNat)) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hmap : ComputableInPolyTime (fun q : PredSym × List ℕ => q.2.map Term.const)
        (encPair encPredSym (encList encNat)) (encList encTerm) :=
      ComputableInPolyTime.mapWith
        (computableInPolyTime_termConst.comp (ComputableInPolyTime.snd encBool encNat))
        (ComputableInPolyTime.const true)
        (ComputableInPolyTime.snd encPredSym (encList encNat))
    have h2 : ComputableInPolyTime
        (fun q : PredSym × List ℕ => (q.1, q.2.map Term.const))
        (encPair encPredSym (encList encNat)) (encPair encPredSym (encList encTerm)) :=
      (ComputableInPolyTime.fst encPredSym (encList encNat)).prod hmap
    exact (h2.comp h1).of_enc_eq fun _ => rfl
  have hAtom : ComputableInPolyTime
      (fun p : List ℕ × GroundAtom => (p.2.mapPred shiftBase).toAtom)
      (encPair (encList encNat) encGroundAtom) encAtom :=
    htoAtom.comp (computableInPolyTime_mapPred_shiftBase.comp
      (ComputableInPolyTime.snd (encList encNat) encGroundAtom))
  let pfx : List Bool :=
    false :: true :: false :: true ::
    (frame (serializeFO (.atom ⟨predS, []⟩)) ++
    false :: true :: false :: true ::
    (frame (serializeFO (.not (.atom ⟨predPBot, []⟩))) ++
    [false, false, true, false]))
  have heq : ∀ p : List ℕ × GroundAtom,
      encFOFormula (compileGoal p) = pfx ++ encAtom ((p.2.mapPred shiftBase).toAtom) := by
    intro p
    simp only [encFOFormula_def, mkEnc_def, Function.Embedding.coeFn_mk, compileGoal,
      serializeFO_eq3, serializeFO_eq5, serializeFO_eq6, pfx,
      List.cons_append, List.nil_append, List.append_assoc]
  have hcomp : ComputableInPolyTime
      (fun p : List ℕ × GroundAtom => pfx ++ encAtom ((p.2.mapPred shiftBase).toAtom))
      (encPair (encList encNat) encGroundAtom) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const pfx)
      (ComputableInPolyTime.encoding_comp hAtom)
  exact hcomp.of_enc_eq fun p => heq p

/-! ### Stratification and Well-Formedness of `compileDomain` -/

theorem ucqIndex_pos {Δ : EKABDomain} {q : UCQ} {fv : List ℕ}
    (h : (q, fv) ∈ Δ.allUCQs) :
    0 < ucqIndex Δ q fv ∧
    ∀ p ∈ Δ.allUCQs, p ≠ (q, fv) → ucqIndex Δ p.1 p.2 ≠ ucqIndex Δ q fv := by
  have hge_all : ∀ (m : List (UCQ × List ℕ)) (b k : ℕ) (z : UCQ × List ℕ),
      (k, z) ∈ (m.zipIdx b).map (fun ⟨p, t⟩ => (t, p)) → b ≤ k := by
    intro m; induction m with
    | nil => intro _ _ _ hm; cases hm
    | cons a t ihm =>
      intro b k z hm
      simp only [List.zipIdx_cons, List.map_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | hm'
      · exact le_rfl
      · exact Nat.le_of_succ_le (ihm (b + 1) k z hm')
  have hmem : ∀ (l : List (UCQ × List ℕ)) (base : ℕ) (x : UCQ × List ℕ),
      x ∈ l → ∃ idx, (idx, x) ∈ (l.zipIdx base).map (fun ⟨p, i⟩ => (i, p)) := by
    intro l
    induction l with
    | nil => intro _ _ hx; cases hx
    | cons hd tl ih =>
      intro base x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨base, List.mem_cons_self⟩
      · obtain ⟨idx, hidx⟩ := ih (base + 1) x htl
        exact ⟨idx, List.mem_cons_of_mem _ hidx⟩
  have huniq : ∀ (l : List (UCQ × List ℕ)) (base : ℕ) (i j : ℕ) (x y : UCQ × List ℕ),
      (i, x) ∈ (l.zipIdx base).map (fun ⟨p, k⟩ => (k, p)) →
      (j, y) ∈ (l.zipIdx base).map (fun ⟨p, k⟩ => (k, p)) →
      i = j → x = y := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ hx; cases hx
    | cons hd tl ih =>
      intro base i j x y hx hy hij
      subst hij
      simp only [List.zipIdx_cons, List.map_cons, List.mem_cons, Prod.mk.injEq] at hx hy
      rcases hx with ⟨hib, rfl⟩ | hx'
      · rcases hy with ⟨_, rfl⟩ | hy'
        · rfl
        · rw [← hib] at hy'; have := hge_all tl (i + 1) i y hy'; omega
      · rcases hy with ⟨hib, _⟩ | hy'
        · rw [← hib] at hx'; have := hge_all tl (i + 1) i x hx'; omega
        · exact ih (base + 1) i i x y hx' hy' rfl
  have hfind : ∀ x ∈ Δ.allUCQs,
      (ucqIndex Δ x.1 x.2, x) ∈ indexedUCQs Δ ∧ 1 ≤ ucqIndex Δ x.1 x.2 := by
    intro x hx
    obtain ⟨idx, hidx⟩ := hmem Δ.allUCQs 1 x hx
    have hsome : ((indexedUCQs Δ).find? (fun entry => entry.2 == x)).isSome := by
      rw [List.find?_isSome]
      exact ⟨(idx, x), hidx, beq_self_eq_true x⟩
    cases hf : (indexedUCQs Δ).find? (fun entry => entry.2 == x) with
    | none => simp [hf] at hsome
    | some entry =>
      have hmem_e := List.mem_of_find?_eq_some hf
      have heq_e := List.find?_some hf
      simp only [beq_iff_eq] at heq_e
      unfold ucqIndex
      rw [hf]
      have h1 : 1 ≤ entry.1 := hge_all Δ.allUCQs 1 entry.1 entry.2 hmem_e
      rw [← heq_e]
      exact ⟨hmem_e, h1⟩
  obtain ⟨hmem_q, hge_q⟩ := hfind (q, fv) h
  refine ⟨hge_q, fun p hp hne heq => ?_⟩
  obtain ⟨hmem_p, _⟩ := hfind p hp
  exact hne (huniq Δ.allUCQs 1 (ucqIndex Δ p.1 p.2) (ucqIndex Δ q fv) p (q, fv) hmem_p hmem_q heq)

private theorem find?_eq_some_of_agree {l : List (PredSym × ℕ)} {k : PredSym} {v : ℕ}
    (hex : (k, v) ∈ l) (hagree : ∀ e ∈ l, e.1 = k → e.2 = v) :
    ∃ e, l.find? (fun entry => entry.1 == k) = some e ∧ e.2 = v := by
  have hsome : (l.find? (fun entry => entry.1 == k)).isSome := by
    rw [List.find?_isSome]
    exact ⟨(k, v), hex, beq_self_eq_true k⟩
  cases hf : l.find? (fun entry => entry.1 == k) with
  | none => simp [hf] at hsome
  | some e =>
    have hmem := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    simp only [beq_iff_eq] at heq
    exact ⟨e, rfl, hagree e hmem heq⟩

theorem compileDomain_stratum_base (Δ : EKABDomain) (D : DomainRewriting Δ)
    (p : PredSym) (hp : p = predS ∨ p = predOrig ∨ ∃ q, p = shiftBase q) :
    (compileDomain Δ D).stratum p = 0 := by
  dsimp only [PDDLDomain.stratum_def]
  have hnone : ((compileDomain Δ D).strataTable.find? (fun entry => entry.1 == p)) = none := by
    rw [List.find?_eq_none]
    intro entry hentry
    simp only [beq_iff_eq]
    intro heq
    subst heq
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists] at hentry
    rcases hentry with rfl | ((rfl | ⟨q, _, rfl⟩) | ⟨u, hu, rfl | ⟨q, _, rfl⟩⟩)
    · rcases hp with h | h | ⟨r, h⟩
      · exact predS_ne_predPBot h.symm
      · exact predOrig_ne_predPBot h.symm
      · exact shiftBase_ne_predPBot r h.symm
    · rcases hp with h | h | ⟨r, h⟩
      · exact predS_ne_rwDomPred 0 h.symm
      · exact predOrig_ne_rwDomPred 0 h.symm
      · exact shiftBase_ne_rwDomPred 0 r h.symm
    · rcases hp with h | h | ⟨r, h⟩
      · exact predS_ne_renameRewPred 0 q h.symm
      · exact predOrig_ne_renameRewPred 0 q h.symm
      · exact shiftBase_ne_renameRewPred 0 r q h.symm
    · rcases hp with h | h | ⟨r, h⟩
      · exact predS_ne_rwDomPred _ h.symm
      · exact predOrig_ne_rwDomPred _ h.symm
      · exact shiftBase_ne_rwDomPred _ r h.symm
    · rcases hp with h | h | ⟨r, h⟩
      · exact predS_ne_renameRewPred _ q h.symm
      · exact predOrig_ne_renameRewPred _ q h.symm
      · exact shiftBase_ne_renameRewPred _ r q h.symm
  rw [hnone]

theorem compileDomain_stratum_pbot (Δ : EKABDomain) (D : DomainRewriting Δ) :
    (compileDomain Δ D).stratum predPBot = maxRewStrata D :=
  (by
    dsimp only [PDDLDomain.stratum_def, compileDomain]
    simp only [List.find?_cons_of_pos, beq_self_eq_true] :
    (compileDomain Δ D).stratum predPBot = maxRewStrata D)

theorem compileDomain_stratum_rwDomPred_bot (Δ : EKABDomain) (D : DomainRewriting Δ) :
    (compileDomain Δ D).stratum (rwDomPred 0) = 0 := by
  dsimp only [PDDLDomain.stratum_def]
  have hmem : (rwDomPred 0, 0) ∈ (compileDomain Δ D).strataTable := by
    simp [compileDomain]
  have hagree : ∀ e ∈ (compileDomain Δ D).strataTable, e.1 = rwDomPred 0 → e.2 = 0 := by
    intro e he h1
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists] at he
    rcases he with rfl | ((rfl | ⟨q, _, rfl⟩) | ⟨u, hu, rfl | ⟨q, _, rfl⟩⟩)
    · exact False.elim (predPBot_ne_rwDomPred 0 h1)
    · rfl
    · exact False.elim ((rwDomPred_ne_renameRewPred 0 0 q).symm h1)
    · have hpos := (ucqIndex_pos hu).1
      exact False.elim (rwDomPred_ne_of_ne (by omega) h1)
    · exact False.elim ((rwDomPred_ne_renameRewPred 0 _ q).symm h1)
  obtain ⟨e, hf, hv⟩ := find?_eq_some_of_agree hmem hagree
  rw [hf]; exact hv

theorem compileDomain_stratum_rwDomPred_ucq (Δ : EKABDomain) (D : DomainRewriting Δ)
    {u : UCQ × List ℕ} (hu : u ∈ Δ.allUCQs) :
    (compileDomain Δ D).stratum (rwDomPred (ucqIndex Δ u.1 u.2)) = 0 := by
  dsimp only [PDDLDomain.stratum_def]
  set k := ucqIndex Δ u.1 u.2
  have hmem : (rwDomPred k, 0) ∈ (compileDomain Δ D).strataTable := by
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach,
      true_and, Subtype.exists]
    exact Or.inr (Or.inr ⟨u, hu, Or.inl rfl⟩)
  have hagree : ∀ e ∈ (compileDomain Δ D).strataTable, e.1 = rwDomPred k → e.2 = 0 := by
    intro e he h1
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists] at he
    rcases he with rfl | ((rfl | ⟨q, _, rfl⟩) | ⟨v, hv, rfl | ⟨q, _, rfl⟩⟩)
    · exact False.elim (predPBot_ne_rwDomPred k h1)
    · have hpos := (ucqIndex_pos hu).1
      exact False.elim (rwDomPred_ne_of_ne (by omega) h1)
    · exact False.elim ((rwDomPred_ne_renameRewPred k 0 q).symm h1)
    · rfl
    · exact False.elim ((rwDomPred_ne_renameRewPred k _ q).symm h1)
  obtain ⟨e, hf, hv⟩ := find?_eq_some_of_agree hmem hagree
  rw [hf]; exact hv

theorem compileDomain_stratum_bot (Δ : EKABDomain) (D : DomainRewriting Δ)
    {p : PredSym} (hp : p = D.rwBot.ansPred ∨ p ∈ D.rwBot.prog.preds ∨ p ∈ Δ.rewPreds) :
    (compileDomain Δ D).stratum (renameRewPred 0 p) = clampedStratum D.rwBot p := by
  dsimp only [PDDLDomain.stratum_def]
  have hmem : (renameRewPred 0 p, clampedStratum D.rwBot p) ∈
      (compileDomain Δ D).strataTable := by
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map]
    refine Or.inr (Or.inl (Or.inr ⟨p, ?_, rfl⟩))
    rcases hp with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Finset.mem_toList.mpr h))
    · exact Or.inr (Or.inr h)
  have hagree : ∀ e ∈ (compileDomain Δ D).strataTable,
      e.1 = renameRewPred 0 p → e.2 = clampedStratum D.rwBot p := by
    intro e he h1
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists] at he
    rcases he with rfl | ((rfl | ⟨q, _, rfl⟩) | ⟨u, hu, rfl | ⟨q, _, rfl⟩⟩)
    · exact False.elim (predPBot_ne_renameRewPred 0 p h1)
    · exact False.elim (rwDomPred_ne_renameRewPred 0 0 p h1)
    · have := renameRewPred_injective 0 h1; subst this; rfl
    · exact False.elim (rwDomPred_ne_renameRewPred _ 0 p h1)
    · have hpos := (ucqIndex_pos hu).1
      exact False.elim (renameRewPred_ne_of_ne (by omega) q p h1)
  obtain ⟨e, hf, hv⟩ := find?_eq_some_of_agree hmem hagree
  rw [hf]; exact hv

theorem compileDomain_stratum_ucq (Δ : EKABDomain) (D : DomainRewriting Δ)
    {u : UCQ × List ℕ} (hu : u ∈ Δ.allUCQs)
    {p : PredSym}
    (hp : p = (D.rwUCQ u hu).ansPred ∨ p ∈ (D.rwUCQ u hu).prog.preds ∨ p ∈ Δ.rewPreds) :
    (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) p) =
      clampedStratum (D.rwUCQ u hu) p := by
  dsimp only [PDDLDomain.stratum_def]
  set k := ucqIndex Δ u.1 u.2
  have hmem : (renameRewPred k p, clampedStratum (D.rwUCQ u hu) p) ∈
      (compileDomain Δ D).strataTable := by
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_attach,
      true_and, Subtype.exists, List.mem_map]
    refine Or.inr (Or.inr ⟨u, hu, Or.inr ⟨p, ?_, rfl⟩⟩)
    rcases hp with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Finset.mem_toList.mpr h))
    · exact Or.inr (Or.inr h)
  have hagree : ∀ e ∈ (compileDomain Δ D).strataTable,
      e.1 = renameRewPred k p → e.2 = clampedStratum (D.rwUCQ u hu) p := by
    intro e he h1
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists] at he
    rcases he with rfl | ((rfl | ⟨q, _, rfl⟩) | ⟨v, hv, rfl | ⟨q, _, rfl⟩⟩)
    · exact False.elim (predPBot_ne_renameRewPred k p h1)
    · exact False.elim (rwDomPred_ne_renameRewPred 0 k p h1)
    · have hpos := (ucqIndex_pos hu).1
      exact False.elim (renameRewPred_ne_of_ne (by omega) q p h1)
    · exact False.elim (rwDomPred_ne_renameRewPred _ k p h1)
    · by_cases heqv : v = u
      · subst heqv
        have := renameRewPred_injective k h1; subst this; rfl
      · have hne := (ucqIndex_pos hu).2 v hv heqv
        exact False.elim (renameRewPred_ne_of_ne hne q p h1)
  obtain ⟨e, hf, hv⟩ := find?_eq_some_of_agree hmem hagree
  rw [hf]; exact hv

private theorem foldr_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldr (fun x acc => max (f x) acc) init := by
  induction l with
  | nil => exact le_rfl
  | cons hd tl ih => exact ih.trans (le_max_right _ _)

private theorem foldr_max_ge_mem {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (init : ℕ) : f x ≤ l.foldr (fun y acc => max (f y) acc) init := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

theorem pred_mem_prog_preds_of_head {R : DatalogProgram} {r : DatalogRule} (hr : r ∈ R) :
    r.head.pred ∈ R.preds := by
  dsimp only [DatalogProgram.preds_def]
  induction R with
  | nil => cases hr
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hr with rfl | htl
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inr (ih htl)

theorem pred_mem_prog_preds_of_body {R : DatalogProgram} {r : DatalogRule} (hr : r ∈ R)
    {l : Literal} (hl : l ∈ r.body) :
    l.atom.pred ∈ R.preds := by
  have h1 : l.atom.pred ∈ r.preds := by
    dsimp only [DatalogRule.preds_def]
    apply Finset.mem_insert_of_mem
    clear hr
    generalize r.body = bs at hl
    induction bs with
    | nil => cases hl
    | cons b bs ih =>
      simp only [List.foldr_cons, Finset.mem_insert]
      rcases List.mem_cons.mp hl with rfl | hbs
      · exact Or.inl rfl
      · exact Or.inr (ih hbs)
  dsimp only [DatalogProgram.preds_def]
  induction R with
  | nil => cases hr
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hr with rfl | htl
    · exact Or.inl h1
    · exact Or.inr (ih htl)

theorem clampedStratum_eq_of_lt {sig : Finset PredSym} {T : TBox} {q : UCQ} {fv : List ℕ}
    (rw : DatalogNegRewriting sig T q fv) {p : PredSym}
    (h : rw.strat.stratum p < rw.strat.numStrata) :
    clampedStratum rw p = rw.strat.stratum p :=
  @Nat.min_eq_left (rw.strat.stratum p) rw.strat.numStrata (Nat.le_of_lt h)

theorem clampedStratum_le {sig : Finset PredSym} {T : TBox} {q : UCQ} {fv : List ℕ}
    (rw : DatalogNegRewriting sig T q fv) (p : PredSym) :
    clampedStratum rw p ≤ rw.strat.numStrata :=
  Nat.min_le_right (rw.strat.stratum p) rw.strat.numStrata

theorem maxRewStrata_ge_bot {Δ : EKABDomain} (D : DomainRewriting Δ) :
    D.rwBot.strat.numStrata + 1 ≤ maxRewStrata D :=
  foldr_max_ge_init _ _ (D.rwBot.strat.numStrata + 1)

theorem maxRewStrata_ge_ucq {Δ : EKABDomain} (D : DomainRewriting Δ)
    {u : UCQ × List ℕ} (hu : u ∈ Δ.allUCQs) :
    (D.rwUCQ u hu).strat.numStrata + 1 ≤ maxRewStrata D :=
  foldr_max_ge_mem (fun x : { p // p ∈ Δ.allUCQs } => (D.rwUCQ x.1 x.2).strat.numStrata + 1)
    (List.mem_attach _ ⟨u, hu⟩) _

private theorem compileDomain_stratum_srcPred (Δ : EKABDomain) (D : DomainRewriting Δ)
    (p : PredSym) : (compileDomain Δ D).stratum (Δ.srcPred p) = 0 := by
  unfold EKABDomain.srcPred
  split_ifs
  · exact compileDomain_stratum_base Δ D _ (Or.inr (Or.inl rfl))
  · exact compileDomain_stratum_base Δ D _ (Or.inr (Or.inr ⟨p, rfl⟩))

/-- `compileDomain Δ D` is a well-formed PDDL domain description. -/
theorem compileDomain_wellFormed (Δ : EKABDomain) (D : DomainRewriting Δ)
    (hwf_effs : ∀ a ∈ Δ.actions, ∀ e ∈ a.effs,
      (∀ at_ ∈ e.add, at_.pred ∈ Δ.preds) ∧ (∀ at_ ∈ e.del, at_.pred ∈ Δ.preds)) :
    (compileDomain Δ D).WellFormed := by
  have hbot_le := maxRewStrata_ge_bot D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hder
    simp only [compileDomain, List.mem_cons, List.mem_map] at hp
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists] at hder
    rcases hp with rfl | rfl | ⟨q, _, rfl⟩
    · rcases hder with h | (h | h) | ⟨_, _, h | ⟨r, _, h⟩⟩
      · exact predS_ne_predPBot h
      · exact predS_ne_rwDomPred 0 h
      · obtain ⟨r, _, hr⟩ := h; exact predS_ne_renameRewPred 0 r hr.symm
      · exact predS_ne_rwDomPred _ h
      · exact predS_ne_renameRewPred _ r h.symm
    · rcases hder with h | (h | h) | ⟨_, _, h | ⟨r, _, h⟩⟩
      · exact predOrig_ne_predPBot h
      · exact predOrig_ne_rwDomPred 0 h
      · obtain ⟨r, _, hr⟩ := h; exact predOrig_ne_renameRewPred 0 r hr.symm
      · exact predOrig_ne_rwDomPred _ h
      · exact predOrig_ne_renameRewPred _ r h.symm
    · rcases hder with h | (h | h) | ⟨_, _, h | ⟨r, _, h⟩⟩
      · exact shiftBase_ne_predPBot q h
      · exact shiftBase_ne_rwDomPred 0 q h
      · obtain ⟨r, _, hr⟩ := h; exact shiftBase_ne_renameRewPred 0 q r hr.symm
      · exact shiftBase_ne_rwDomPred _ q h
      · exact shiftBase_ne_renameRewPred _ q r h.symm
  · intro a ha e he
    simp only [compileDomain, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨act, hact, rfl⟩
    · simp only [initAction, List.mem_singleton] at he
      subst he
      exact ⟨fun at_ hat => by
        simp only [List.mem_singleton] at hat; subst hat
        simp [compileDomain], fun at_ hat => by cases hat⟩
    · simp only [compileAction, List.mem_map] at he
      obtain ⟨eff, heff, rfl⟩ := he
      refine ⟨fun at_ hat => ?_, fun at_ hat => ?_⟩
      · simp only [compileEffect, List.mem_map] at hat
        obtain ⟨at0, hat0, rfl⟩ := hat
        simp only [compileDomain, Atom.mapPred_def, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨at0.pred, (hwf_effs act hact eff heff).1 at0 hat0, rfl⟩)
      · simp only [compileEffect, List.mem_map] at hat
        obtain ⟨at0, hat0, rfl⟩ := hat
        simp only [compileDomain, Atom.mapPred_def, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨at0.pred, (hwf_effs act hact eff heff).2 at0 hat0, rfl⟩)
  · intro r hr
    simp only [compileDomain, List.mem_append, List.mem_map, domRules,
      List.mem_cons, copyRules, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
      List.not_mem_nil, or_false] at hr
    simp only [compileDomain, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_attach, true_and, Subtype.exists]
    rcases hr with (((((⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩) |
        ⟨u, hu, (⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩⟩) | rfl))
    · exact Or.inr (Or.inl (Or.inr ⟨r0.head.pred, Or.inr (Or.inl (Finset.mem_toList.mpr
        (pred_mem_prog_preds_of_head hr0))), rfl⟩))
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inr (Or.inl (Or.inr ⟨p, Or.inr (Or.inr hp), rfl⟩))
    · exact Or.inr (Or.inr ⟨u, hu, Or.inr ⟨r0.head.pred, Or.inr (Or.inl (Finset.mem_toList.mpr
        (pred_mem_prog_preds_of_head hr0))), rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨u, hu, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨u, hu, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨u, hu, Or.inr ⟨p, Or.inr (Or.inr hp), rfl⟩⟩)
    · exact Or.inl rfl
  · intro r hr
    simp only [compileDomain, List.mem_append, List.mem_map, domRules,
      List.mem_cons, copyRules, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
      List.not_mem_nil, or_false] at hr
    rcases hr with (((((⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩) |
        ⟨u, hu, (⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩⟩) | rfl))
    · change (compileDomain Δ D).stratum (renameRewPred 0 r0.head.pred) < maxRewStrata D + 1
      rw [compileDomain_stratum_bot Δ D (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
      have := clampedStratum_le D.rwBot r0.head.pred; omega
    · change (compileDomain Δ D).stratum (rwDomPred 0) < maxRewStrata D + 1
      rw [compileDomain_stratum_rwDomPred_bot]; omega
    · change (compileDomain Δ D).stratum (rwDomPred 0) < maxRewStrata D + 1
      rw [compileDomain_stratum_rwDomPred_bot]; omega
    · change (compileDomain Δ D).stratum (renameRewPred 0 p) < maxRewStrata D + 1
      rw [compileDomain_stratum_bot Δ D (Or.inr (Or.inr hp))]
      have := clampedStratum_le D.rwBot p; omega
    · have hucq_le := maxRewStrata_ge_ucq D hu
      change (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) r0.head.pred) <
        maxRewStrata D + 1
      rw [compileDomain_stratum_ucq Δ D hu (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
      have := clampedStratum_le (D.rwUCQ u hu) r0.head.pred; omega
    · change (compileDomain Δ D).stratum (rwDomPred (ucqIndex Δ u.1 u.2)) < maxRewStrata D + 1
      rw [compileDomain_stratum_rwDomPred_ucq Δ D hu]; omega
    · change (compileDomain Δ D).stratum (rwDomPred (ucqIndex Δ u.1 u.2)) < maxRewStrata D + 1
      rw [compileDomain_stratum_rwDomPred_ucq Δ D hu]; omega
    · have hucq_le := maxRewStrata_ge_ucq D hu
      change (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) p) <
        maxRewStrata D + 1
      rw [compileDomain_stratum_ucq Δ D hu (Or.inr (Or.inr hp))]
      have := clampedStratum_le (D.rwUCQ u hu) p; omega
    · change (compileDomain Δ D).stratum predPBot < maxRewStrata D + 1
      rw [compileDomain_stratum_pbot]; omega
  · intro r hr l hl hpos
    simp only [compileDomain, List.mem_append, List.mem_map, domRules,
      List.mem_cons, copyRules, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
      List.not_mem_nil, or_false] at hr
    rcases hr with (((((⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩) |
        ⟨u, hu, (⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩⟩) | rfl))
    · simp only [guardRule, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, _, rfl⟩
      · change (compileDomain Δ D).stratum (renameRewPred 0 l0.atom.pred) ≤
          (compileDomain Δ D).stratum (renameRewPred 0 r0.head.pred)
        rw [compileDomain_stratum_bot Δ D (Or.inr (Or.inl (pred_mem_prog_preds_of_body hr0 hl0))),
            compileDomain_stratum_bot Δ D (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
        have hhead := D.rwBot.strat.head_lt r0 hr0
        have hle := D.rwBot.strat.pos_le r0 hr0 l0 hl0 hpos
        rw [clampedStratum_eq_of_lt D.rwBot hhead, clampedStratum_eq_of_lt D.rwBot (by omega)]
        exact hle
      · change (compileDomain Δ D).stratum (rwDomPred 0) ≤
          (compileDomain Δ D).stratum (renameRewPred 0 r0.head.pred)
        rw [compileDomain_stratum_rwDomPred_bot]; exact Nat.zero_le _
    · simp only [List.mem_singleton] at hl; subst hl
      change (compileDomain Δ D).stratum predOrig ≤ (compileDomain Δ D).stratum (rwDomPred 0)
      rw [compileDomain_stratum_base Δ D _ (Or.inr (Or.inl rfl))]; exact Nat.zero_le _
    · cases hl
    · simp only [copyRule, List.mem_singleton] at hl; subst hl
      change (compileDomain Δ D).stratum (Δ.srcPred p) ≤
        (compileDomain Δ D).stratum (renameRewPred 0 p)
      rw [compileDomain_stratum_srcPred]; exact Nat.zero_le _
    · simp only [guardRule, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, _, rfl⟩
      · change (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) l0.atom.pred) ≤
          (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) r0.head.pred)
        rw [compileDomain_stratum_ucq Δ D hu
              (Or.inr (Or.inl (pred_mem_prog_preds_of_body hr0 hl0))),
            compileDomain_stratum_ucq Δ D hu
              (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
        have hhead := (D.rwUCQ u hu).strat.head_lt r0 hr0
        have hle := (D.rwUCQ u hu).strat.pos_le r0 hr0 l0 hl0 hpos
        rw [clampedStratum_eq_of_lt _ hhead, clampedStratum_eq_of_lt _ (by omega)]
        exact hle
      · change (compileDomain Δ D).stratum (rwDomPred (ucqIndex Δ u.1 u.2)) ≤
          (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) r0.head.pred)
        rw [compileDomain_stratum_rwDomPred_ucq Δ D hu]; exact Nat.zero_le _
    · simp only [List.mem_singleton] at hl; subst hl
      change (compileDomain Δ D).stratum predOrig ≤
        (compileDomain Δ D).stratum (rwDomPred (ucqIndex Δ u.1 u.2))
      rw [compileDomain_stratum_base Δ D _ (Or.inr (Or.inl rfl))]; exact Nat.zero_le _
    · cases hl
    · simp only [copyRule, List.mem_singleton] at hl; subst hl
      change (compileDomain Δ D).stratum (Δ.srcPred p) ≤
        (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) p)
      rw [compileDomain_stratum_srcPred]; exact Nat.zero_le _
    · simp only [List.mem_singleton] at hl; subst hl
      change (compileDomain Δ D).stratum (renameRewPred 0 D.rwBot.ansPred) ≤
        (compileDomain Δ D).stratum predPBot
      rw [compileDomain_stratum_bot Δ D (Or.inl rfl), compileDomain_stratum_pbot]
      have := clampedStratum_le D.rwBot D.rwBot.ansPred; omega
  · intro r hr l hl hneg
    simp only [compileDomain, List.mem_append, List.mem_map, domRules,
      List.mem_cons, copyRules, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
      List.not_mem_nil, or_false] at hr
    rcases hr with (((((⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩) |
        ⟨u, hu, (⟨r0, hr0, rfl⟩ | (rfl | ⟨c, _, rfl⟩)) | ⟨p, hp, rfl⟩⟩) | rfl))
    · simp only [guardRule, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, _, rfl⟩
      · change (compileDomain Δ D).stratum (renameRewPred 0 l0.atom.pred) <
          (compileDomain Δ D).stratum (renameRewPred 0 r0.head.pred)
        rw [compileDomain_stratum_bot Δ D (Or.inr (Or.inl (pred_mem_prog_preds_of_body hr0 hl0))),
            compileDomain_stratum_bot Δ D (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
        have hhead := D.rwBot.strat.head_lt r0 hr0
        have hlt := D.rwBot.strat.neg_lt r0 hr0 l0 hl0 hneg
        rw [clampedStratum_eq_of_lt D.rwBot hhead, clampedStratum_eq_of_lt D.rwBot (by omega)]
        exact hlt
      · simp at hneg
    · simp only [List.mem_singleton] at hl; subst hl; simp at hneg
    · cases hl
    · simp only [copyRule, List.mem_singleton] at hl; subst hl; simp at hneg
    · simp only [guardRule, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨l0, hl0, rfl⟩ | ⟨v, _, rfl⟩
      · change (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) l0.atom.pred) <
          (compileDomain Δ D).stratum (renameRewPred (ucqIndex Δ u.1 u.2) r0.head.pred)
        rw [compileDomain_stratum_ucq Δ D hu
              (Or.inr (Or.inl (pred_mem_prog_preds_of_body hr0 hl0))),
            compileDomain_stratum_ucq Δ D hu
              (Or.inr (Or.inl (pred_mem_prog_preds_of_head hr0)))]
        have hhead := (D.rwUCQ u hu).strat.head_lt r0 hr0
        have hlt := (D.rwUCQ u hu).strat.neg_lt r0 hr0 l0 hl0 hneg
        rw [clampedStratum_eq_of_lt _ hhead, clampedStratum_eq_of_lt _ (by omega)]
        exact hlt
      · simp at hneg
    · simp only [List.mem_singleton] at hl; subst hl; simp at hneg
    · cases hl
    · simp only [copyRule, List.mem_singleton] at hl; subst hl; simp at hneg
    · simp only [List.mem_singleton] at hl; subst hl; simp at hneg

private theorem consts_mapPred_rule (f : PredSym → PredSym) (r : DatalogRule) :
    (r.mapPred f).consts = r.consts := by
  dsimp only [DatalogRule.consts_def, DatalogRule.mapPred_def, Atom.mapPred_def, Atom.consts_def]
  congr 1
  generalize r.body = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.foldr_cons, Literal.mapPred_def,
    Atom.mapPred_def, ih]

private theorem consts_guardRule (k : ℕ) (r : DatalogRule) :
    (guardRule k r).consts = r.consts := by
  dsimp only [DatalogRule.consts_def, guardRule, Atom.mapPred_def, Atom.consts_def]
  congr 1
  have hvar : ∀ (l : List ℕ), (l.map fun v => Literal.mk true ⟨rwDomPred k, [.var v]⟩).foldr
      (fun l acc =>
        List.foldr (fun (t : Term) acc => t.consts ∪ acc) ∅ l.atom.args ∪ acc) ∅ = ∅ := by
    intro l; induction l with
    | nil => rfl
    | cons v vs ih => simp [Term.consts_eq1, ih]
  have happ : ∀ (bs₁ bs₂ : List Literal),
      (bs₁ ++ bs₂).foldr
        (fun l acc => List.foldr (fun (t : Term) acc => t.consts ∪ acc) ∅ l.atom.args ∪ acc) ∅ =
      bs₁.foldr
        (fun l acc => List.foldr (fun (t : Term) acc => t.consts ∪ acc) ∅ l.atom.args ∪ acc) ∅ ∪
      bs₂.foldr
        (fun l acc => List.foldr (fun (t : Term) acc => t.consts ∪ acc) ∅ l.atom.args ∪ acc) ∅ := by
    intro bs₁ bs₂; induction bs₁ with
    | nil => simp
    | cons b bs ih => simp [ih, Finset.union_assoc]
  rw [happ, hvar, Finset.union_empty]
  generalize r.body = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, List.foldr_cons, Literal.mapPred_def,
    Atom.mapPred_def, ih]

private theorem consts_map_guardRule (k : ℕ) (R : DatalogProgram) :
    DatalogProgram.consts (R.map (guardRule k)) = R.consts := by
  dsimp only [DatalogProgram.consts_def]
  induction R with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.foldr_cons, consts_guardRule, ih]

private theorem consts_domRules (k : ℕ) (cs : Finset ℕ) :
    (domRules k cs).consts ⊆ cs := by
  intro x hx
  simp only [domRules, DatalogProgram.consts_def, List.foldr_cons, Finset.mem_union] at hx
  rcases hx with hx0 | hxrest
  · simp [DatalogRule.consts_def, Atom.consts_def, Term.consts_eq1] at hx0
  · have hlist : ∀ l : List ℕ, (∀ c ∈ l, c ∈ cs) →
        x ∈ (l.map fun c =>
          (⟨⟨rwDomPred k, [.const c]⟩, []⟩ : DatalogRule)).foldr
            (fun r acc => r.consts ∪ acc) ∅ → x ∈ cs := by
      intro l hl hx'
      induction l with
      | nil => simp at hx'
      | cons c cs' ih =>
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at hx'
        rcases hx' with hc | htl
        · simp only [DatalogRule.consts_def, Atom.consts_def, List.foldr_cons, List.foldr_nil,
            Term.consts_eq2, Finset.union_empty, Finset.mem_singleton] at hc
          rw [hc]; exact hl c List.mem_cons_self
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) htl
    exact hlist cs.toList (fun _ hc => Finset.mem_toList.mp hc) hxrest

private theorem consts_copyRule (Δ : EKABDomain) (k : ℕ) (p : PredSym) :
    (copyRule Δ k p).consts = ∅ := by
  have hvt : ∀ (q : PredSym) (n : ℕ), (Atom.mk q (varTerms n)).consts = ∅ := by
    intro q n
    dsimp only [Atom.consts_def, varTerms]
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons, Term.consts_eq1, Finset.empty_union]
      exact ih
  dsimp only [DatalogRule.consts_def, copyRule]
  simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
  rw [hvt (renameRewPred k p) p.arity, hvt (Δ.srcPred p) p.arity, Finset.union_empty]

private theorem consts_append (R₁ R₂ : DatalogProgram) :
    (R₁ ++ R₂).consts = R₁.consts ∪ R₂.consts := by
  dsimp only [DatalogProgram.consts_def]
  induction R₁ with
  | nil => simp
  | cons r rs ih => simp only [List.cons_append, List.foldr_cons, ih, Finset.union_assoc]

private theorem consts_copyRules (Δ : EKABDomain) (k : ℕ) :
    (copyRules Δ k).consts = ∅ := by
  dsimp only [copyRules, DatalogProgram.consts_def]
  generalize Δ.rewPreds = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, consts_copyRule, Finset.empty_union, ih]

private theorem consts_compileDomain_subset (Δ : EKABDomain) (D : DomainRewriting Δ) :
    (compileDomain Δ D).rules.consts ⊆ D.allConsts.toFinset := by
  intro c hc
  simp only [compileDomain, consts_append, consts_copyRules,
    Finset.union_empty, Finset.mem_union] at hc
  simp only [DomainRewriting.allConsts, List.toFinset_append, Finset.mem_union, List.mem_toFinset]
  rcases hc with ((hcBot | hcBotDom) | hcUCQ) | hcPBot
  · rw [consts_map_guardRule] at hcBot
    exact Or.inl (Finset.mem_toList.mpr hcBot)
  · exact Or.inl (Finset.mem_toList.mpr (consts_domRules 0 D.rwBot.prog.consts hcBotDom))
  · right
    have hflat : ∀ (l : List { p // p ∈ Δ.allUCQs }), c ∈ DatalogProgram.consts (l.flatMap fun x =>
          ((D.rwUCQ x.1 x.2).prog.map (guardRule (ucqIndex Δ x.1.1 x.1.2)) ++
            domRules (ucqIndex Δ x.1.1 x.1.2) (D.rwUCQ x.1 x.2).prog.consts) ++
          copyRules Δ (ucqIndex Δ x.1.1 x.1.2)) →
        ∃ x ∈ l, c ∈ (D.rwUCQ x.1 x.2).prog.consts := by
      intro l hl
      induction l with
      | nil => simp [DatalogProgram.consts_def] at hl
      | cons hd tl ih =>
        simp only [List.flatMap_cons, consts_append, consts_copyRules,
          Finset.union_empty, Finset.mem_union] at hl
        rcases hl with (hhd | hdom) | htl
        · rw [consts_map_guardRule] at hhd
          exact ⟨hd, List.mem_cons_self, hhd⟩
        · exact ⟨hd, List.mem_cons_self, consts_domRules _ _ hdom⟩
        · obtain ⟨x, hx, hcx⟩ := ih htl
          exact ⟨x, List.mem_cons_of_mem _ hx, hcx⟩
    obtain ⟨⟨p, hp⟩, hmem, hcp⟩ := hflat Δ.allUCQs.attach hcUCQ
    exact List.mem_flatMap.mpr ⟨⟨p, hp⟩, hmem, Finset.mem_toList.mpr hcp⟩
  · simp [DatalogProgram.consts_def, DatalogRule.consts_def, Atom.consts_def] at hcPBot

/-- The compiled PDDL task is well-formed whenever the input eKAB task is well-formed. -/
theorem compileTask_wellFormed (task : EKABTask) (D : DomainRewriting task.domain)
    (hwf : task.WellFormed) :
    (PDDLTask.mk (compileDomain task.domain D) (task.objs ++ D.allConsts)
      (compileInit (task.objs, task.init)) (compileGoal (task.objs, task.goal))).WellFormed := by
  refine ⟨compileDomain_wellFormed task.domain D (fun a ha e he =>
    ⟨fun at_ hat => ((hwf.2.2.2.2.2.2 a ha).2 e he).2.1 at_ hat |>.1,
     fun at_ hat => ((hwf.2.2.2.2.2.2 a ha).2 e he).2.2 at_ hat |>.1⟩), ?_, ?_, ?_, ?_⟩
  · exact (consts_compileDomain_subset task.domain D).trans (by
      simp only [List.toFinset_append]; exact Finset.subset_union_right)
  · intro c hc
    dsimp only [compileInit] at hc
    rw [List.toFinset_append, Finset.mem_union]
    left
    have h1 : ∀ (l : State), c ∈ State.adom (l.map (GroundAtom.mapPred shiftBase)) →
        c ∈ l.adom := by
      intro l hl
      induction l with
      | nil => simp [State.adom_def] at hl
      | cons a tl ih =>
        simp only [List.map_cons, State.adom_def, List.foldr_cons, GroundAtom.mapPred_def,
          Finset.mem_union] at hl ⊢
        rcases hl with ha | htl
        · exact Or.inl ha
        · exact Or.inr (ih htl)
    have h2 : ∀ (os : List ℕ), c ∈ State.adom (os.map (fun o => GroundAtom.mk predOrig [o])) →
        c ∈ os.toFinset := by
      intro os hos
      induction os with
      | nil => simp [State.adom_def] at hos
      | cons o os ih =>
        simp only [List.map_cons, State.adom_def, List.foldr_cons, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
          or_false] at hos ⊢
        rcases hos with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (ih htl)
    have hadom_app : ∀ (s₁ s₂ : State), (s₁ ++ s₂).adom = s₁.adom ∪ s₂.adom := by
      intro s₁ s₂
      dsimp only [State.adom_def]
      induction s₁ with
      | nil => simp
      | cons a tl ih => simp only [List.cons_append, List.foldr_cons, ih, Finset.union_assoc]
    rw [hadom_app, Finset.mem_union] at hc
    rcases hc with hinit | horig
    · exact hwf.2.1 (h1 task.init hinit)
    · exact h2 task.objs horig
  · intro c hc
    have hnil_consts : ∀ p : PredSym, (Atom.mk p []).consts = ∅ := fun _ => rfl
    simp only [compileGoal, FOFormula.consts_eq3, FOFormula.consts_eq5, FOFormula.consts_eq6,
      hnil_consts, Finset.empty_union] at hc
    rw [Atom.mem_consts_iff] at hc
    simp only [GroundAtom.toAtom_def, GroundAtom.mapPred_def, List.mem_map, Term.const.injEq] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    simp only [List.toFinset_append, Finset.mem_union]
    exact Or.inl (hwf.2.2.1 (List.mem_toFinset.mpr hd))
  · intro a ha
    simp only [compileInit, List.mem_append, List.mem_map] at ha
    simp only [compileDomain, List.mem_cons, List.mem_map]
    rcases ha with ⟨a0, ha0, rfl⟩ | ⟨o, _, rfl⟩
    · exact Or.inr (Or.inr ⟨a0.pred, (hwf.2.2.2.2.2.1 a0 ha0).1, rfl⟩)
    · exact Or.inr (Or.inl rfl)

theorem DomainRewriting.allConsts_def {Δ : EKABDomain} (D : DomainRewriting Δ) :
    DomainRewriting.allConsts D = (
  let cBot := D.rwBot.prog.consts.toList
  let cUCQs := Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ => (D.rwUCQ p hp).prog.consts.toList
  cBot ++ cUCQs
) := rfl

theorem EKABDomain.srcPred_def (Δ : EKABDomain) (p : PredSym) :
    EKABDomain.srcPred Δ p = (
  if p = Δ.domPred then predOrig else shiftBase p
  ) := rfl

theorem ansPredOf_def {Δ : EKABDomain} (D : DomainRewriting Δ) (q : UCQ) (fv : List ℕ) :
    ansPredOf D q fv = (
  if h : (q, fv) ∈ Δ.allUCQs then
    renameRewPred (ucqIndex Δ q fv) (D.rwUCQ (q, fv) h).ansPred
  else
    predPBot
  ) := rfl

theorem compileAction_def (ansOf : UCQ → List ℕ → PredSym) (a : EKABAction) :
    compileAction ansOf a = (
  ⟨a.params, .and (.atom ⟨predS, []⟩)
     (.and (origGuard a.params)
       (.and (.not (.atom ⟨predPBot, []⟩)) (compileECQ ansOf a.pre))),
   a.effs.map (compileEffect ansOf)⟩
  ) := rfl

theorem compileDomain_def (Δ : EKABDomain) (D : DomainRewriting Δ) :
    compileDomain Δ D = (
  let rwBotProg := D.rwBot.prog.map (guardRule 0) ++ domRules 0 D.rwBot.prog.consts
  let copyBot := copyRules Δ 0
  let rwUCQProgs : DatalogProgram :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      ((D.rwUCQ p hp).prog.map (guardRule k) ++ domRules k (D.rwUCQ p hp).prog.consts) ++
        copyRules Δ k
  let maxS := maxRewStrata D
  let pbotRule : DatalogRule :=
    ⟨⟨predPBot, []⟩, [⟨true, ⟨renameRewPred 0 D.rwBot.ansPred, []⟩⟩]⟩
  let allRules := rwBotProg ++ copyBot ++ rwUCQProgs ++ [pbotRule]
  let botPredList : List PredSym :=
    D.rwBot.ansPred :: (D.rwBot.prog.preds.toList ++ Δ.rewPreds)
  let botPreds : List PredSym := rwDomPred 0 :: botPredList.map (renameRewPred 0)
  let ucqPreds : List PredSym :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      rwDomPred k ::
        ((D.rwUCQ p hp).ansPred :: ((D.rwUCQ p hp).prog.preds.toList ++ Δ.rewPreds)).map
          (renameRewPred k)
  let allDerPreds : List PredSym := predPBot :: (botPreds ++ ucqPreds)
  let botTable : List (PredSym × ℕ) :=
    (rwDomPred 0, 0) :: botPredList.map fun p => (renameRewPred 0 p, clampedStratum D.rwBot p)
  let ucqTable : List (PredSym × ℕ) :=
    Δ.allUCQs.attach.flatMap fun ⟨p, hp⟩ =>
      let k := ucqIndex Δ p.1 p.2
      (rwDomPred k, 0) ::
        ((D.rwUCQ p hp).ansPred :: ((D.rwUCQ p hp).prog.preds.toList ++ Δ.rewPreds)).map fun q =>
          (renameRewPred k q, clampedStratum (D.rwUCQ p hp) q)
  ⟨predS :: predOrig :: Δ.preds.map shiftBase, allDerPreds,
   initAction :: Δ.actions.map (compileAction (ansPredOf D)), allRules, maxS + 1,
   (predPBot, maxS) :: (botTable ++ ucqTable)⟩
) := rfl

theorem compileECQ_eq1 (ansOf : UCQ → List ℕ → PredSym) (a : Atom) :
    compileECQ ansOf (ECQ.atom a) = FOFormula.atom (Atom.mapPred shiftBase a) := rfl

theorem compileECQ_eq2 (ansOf : UCQ → List ℕ → PredSym) (q : UCQ) (fv : List ℕ) :
    compileECQ ansOf (ECQ.ucq q fv) =
        FOFormula.atom { pred := ansOf q fv, args := List.map Term.var fv } :=
  rfl

theorem compileECQ_eq3 (ansOf : UCQ → List ℕ → PredSym) (φ : ECQ) :
    compileECQ ansOf φ.not = (compileECQ ansOf φ).not := rfl

theorem compileECQ_eq4 (ansOf : UCQ → List ℕ → PredSym) (φ ψ : ECQ) :
    compileECQ ansOf (φ.and ψ) = (compileECQ ansOf φ).and (compileECQ ansOf ψ) := rfl

theorem compileECQ_eq5 (ansOf : UCQ → List ℕ → PredSym) (v : ℕ) (φ : ECQ) :
    compileECQ ansOf (ECQ.ex v φ) =
        FOFormula.ex v
          ((FOFormula.atom { pred := predOrig, args := [Term.var v] }).and
            (compileECQ ansOf φ)) :=
  rfl

theorem compileEffect_def (ansOf : UCQ → List ℕ → PredSym) (e : EKABEffect) :
    compileEffect ansOf e = (
  ⟨e.vars, .and (origGuard e.vars) (compileECQ ansOf e.cond), e.add.map (Atom.mapPred shiftBase),
   e.del.map (Atom.mapPred shiftBase)⟩
  ) := rfl

theorem compileGoal_def (p : List ℕ × GroundAtom) :
    compileGoal p = (
  .and (.atom ⟨predS, []⟩)
    (.and (.not (.atom ⟨predPBot, []⟩)) (.atom (p.2.mapPred shiftBase).toAtom))
) := rfl

theorem compileInit_def (p : List ℕ × State) :
    compileInit p = (
  p.2.map (GroundAtom.mapPred shiftBase) ++ p.1.map (fun o => ⟨predOrig, [o]⟩)
) := rfl

theorem copyRule_def (Δ : EKABDomain) (k : ℕ) (p : PredSym) :
    copyRule Δ k p = (
  ⟨⟨renameRewPred k p, varTerms p.arity⟩, [⟨true, ⟨Δ.srcPred p, varTerms p.arity⟩⟩]⟩
  ) := rfl

theorem copyRules_def (Δ : EKABDomain) (k : ℕ) :
    copyRules Δ k = Δ.rewPreds.map (copyRule Δ k) := rfl

theorem domRules_def (k : ℕ) (cs : Finset ℕ) :
    domRules k cs = (
  ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩ ::
    cs.toList.map (fun c => ⟨⟨rwDomPred k, [.const c]⟩, []⟩)
) := rfl

theorem guardRule_def (k : ℕ) (r : DatalogRule) :
    guardRule k r = (
  ⟨r.head.mapPred (renameRewPred k),
   r.body.map (Literal.mapPred (renameRewPred k)) ++
     r.vars.toList.map (fun v => ⟨true, ⟨rwDomPred k, [.var v]⟩⟩)⟩
  ) := rfl

theorem initAction_def :
    initAction = ⟨[], .not (.atom ⟨predS, []⟩), [⟨[], .top, [⟨predS, []⟩], []⟩]⟩ := rfl

theorem origGuard_def (vs : List ℕ) :
    origGuard vs = (
  FOFormula.bigAnd (vs.map fun v => .atom ⟨predOrig, [.var v]⟩)
) := rfl

theorem varTerms_def (n : ℕ) : varTerms n = (List.range n).map Term.var := rfl

theorem shiftBase_def (p : PredSym) : shiftBase p = ⟨2 * p.id + 4, p.arity⟩ := rfl

theorem rwDomPred_def (k : ℕ) : rwDomPred k = ⟨2 * Nat.pair k 0 + 3, 1⟩ := rfl

theorem renameRewPred_def (k : ℕ) (p : PredSym) :
    renameRewPred k p = ⟨2 * Nat.pair k (p.id + 1) + 3, p.arity⟩ := rfl

theorem EKABDomain.allUCQs_def (Δ : EKABDomain) :
    Δ.allUCQs = Δ.actions.flatMap fun a => a.pre.ucqs ++ a.effs.flatMap fun e => e.cond.ucqs :=
  rfl

theorem EKABDomain.domPred_def (Δ : EKABDomain) :
    Δ.domPred =
      let m1 := Δ.preds.foldr (fun p acc => max p.id acc) 0
      let m2 := Δ.tbox.preds.sup PredSym.id
      let m3 := Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0
      ⟨max m1 (max m2 m3) + 1, 1⟩ := rfl

theorem EKABDomain.rewPreds_def (Δ : EKABDomain) :
    Δ.rewPreds = Δ.domPred :: Δ.preds := rfl

theorem indexedUCQs_def (Δ : EKABDomain) :
    indexedUCQs Δ = (Δ.allUCQs.zipIdx 1).map fun ⟨p, idx⟩ => (idx, p) := rfl

theorem ucqIndex_def (Δ : EKABDomain) (q : UCQ) (fv : List ℕ) :
    ucqIndex Δ q fv = (match (indexedUCQs Δ).find? (fun entry => entry.2 == (q, fv)) with
      | some (idx, _) => idx
      | none => 0) := rfl

theorem maxRewStrata_def {Δ : EKABDomain} (D : DomainRewriting Δ) :
    maxRewStrata D =
      Δ.allUCQs.attach.foldr (fun ⟨p, hp⟩ acc => max ((D.rwUCQ p hp).strat.numStrata + 1) acc)
        (D.rwBot.strat.numStrata + 1) := rfl

end Papers.arxiv_2203_09361
