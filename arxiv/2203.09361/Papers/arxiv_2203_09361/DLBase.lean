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

public import Papers.arxiv_2203_09361.HornSROIQHard
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# $\mathcal{SH}$ and $\mathcal{ALCI}$ Syntax, Semantics, and Shared ATM Reduction Core

This module defines the syntax, first-order semantics, and eKAB domain classes for the non-Horn
description logics $\mathcal{SH}$ (`SHTBox`, `SHDomains`) and $\mathcal{ALCI}$ (`ALCITBox`,
`ALCIDomains`), together with the shared alternating Turing machine (ATM) binary-tree GCI
construction (`atmDLGCIs`), its abstract soundness theorem (`dlATM_sound_abstract`), and
polynomial encoding-size bounds used by both `SH.lean` and `ALCI.lean` to prove **Theorem 6**
(`thm:sh-alci-no-polynomial-compilation`).
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### $\mathcal{ALC}$ / $\mathcal{SH}$ / $\mathcal{ALCI}$ Concept Syntax and FO Semantics -/

/-- Concept expressions for Boolean description logics ($\mathcal{ALC}$, $\mathcal{SH}$,
$\mathcal{ALCI}$). Roles are indexed by `ℕ`; in $\mathcal{ALCI}$, `invRole r` denotes `r⁻`. -/
inductive DLConcept where
  | top
  | bot
  | atom (c : ℕ)
  | neg (C : DLConcept)
  | and (C D : DLConcept)
  | or (C D : DLConcept)
  | existsR (r : ℕ) (C : DLConcept)
  | forallR (r : ℕ) (C : DLConcept)
  deriving DecidableEq, Repr

/-- Derived concept implication `C → D := ¬C ⊔ D`. -/
@[expose] def DLConcept.imp (C D : DLConcept) : DLConcept := .or (.neg C) D

/-- Right-associated conjunction of a list of concepts. -/
@[expose] def DLConcept.bigAnd : List DLConcept → DLConcept
  | [] => .top
  | C :: rest => .and C (DLConcept.bigAnd rest)

/-- Right-associated disjunction of a list of concepts. -/
@[expose] def DLConcept.bigOr : List DLConcept → DLConcept
  | [] => .bot
  | C :: rest => .or C (DLConcept.bigOr rest)

/-- Standard first-order translation `π_v(C)` of a `DLConcept` with free variable `v`.
Quantifiers introduce `v + 1`, avoiding variable capture by strict monotonicity. -/
@[expose] def DLConcept.toFO (v : ℕ) : DLConcept → FOFormula
  | .top => .top
  | .bot => .bot
  | .atom c => .atom ⟨conceptPred c, [.var v]⟩
  | .neg C => .not (C.toFO v)
  | .and C D => .and (C.toFO v) (D.toFO v)
  | .or C D => .or (C.toFO v) (D.toFO v)
  | .existsR r C =>
      .ex (v + 1) (.and (.atom ⟨rolePred r, [.var v, .var (v + 1)]⟩) (C.toFO (v + 1)))
  | .forallR r C =>
      .all (v + 1) (.imp (.atom ⟨rolePred r, [.var v, .var (v + 1)]⟩) (C.toFO (v + 1)))

/-- Direct description-logic denotation `C^I(x)`. -/
@[expose] def DLConcept.eval {Δ : Type*} (I : Interpretation Δ) : DLConcept → Δ → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom c, x => I.interp (conceptPred c) [x]
  | .neg C, x => ¬ C.eval I x
  | .and C D, x => C.eval I x ∧ D.eval I x
  | .or C D, x => C.eval I x ∨ D.eval I x
  | .existsR r C, x => ∃ y : Δ, I.interp (rolePred r) [x, y] ∧ C.eval I y
  | .forallR r C, x => ∀ y : Δ, I.interp (rolePred r) [x, y] → C.eval I y

theorem DLConcept.eval_imp {Δ : Type*} (I : Interpretation Δ) (C D : DLConcept) (x : Δ) :
    (C.imp D).eval I x ↔ (C.eval I x → D.eval I x) :=
  (by simp only [DLConcept.imp, DLConcept.eval]; tauto :
    (C.imp D).eval I x ↔ (C.eval I x → D.eval I x))

theorem DLConcept.eval_bigAnd {Δ : Type*} (I : Interpretation Δ) (cs : List DLConcept) (x : Δ) :
    (DLConcept.bigAnd cs).eval I x ↔ ∀ C ∈ cs, C.eval I x := by
  induction cs with
  | nil =>
    exact (by simp [DLConcept.bigAnd, DLConcept.eval] :
      (DLConcept.bigAnd []).eval I x ↔ ∀ C ∈ ([] : List DLConcept), C.eval I x)
  | cons C rest ih => simp [DLConcept.bigAnd, DLConcept.eval, ih]

theorem DLConcept.eval_bigOr {Δ : Type*} (I : Interpretation Δ) (cs : List DLConcept) (x : Δ) :
    (DLConcept.bigOr cs).eval I x ↔ ∃ C ∈ cs, C.eval I x := by
  induction cs with
  | nil =>
    exact (by simp [DLConcept.bigOr, DLConcept.eval] :
      (DLConcept.bigOr []).eval I x ↔ ∃ C ∈ ([] : List DLConcept), C.eval I x)
  | cons C rest ih => simp [DLConcept.bigOr, DLConcept.eval, ih]

theorem DLConcept.toFO_evalOW_iff {Δ : Type*} (I : Interpretation Δ) (C : DLConcept) :
    ∀ (v : ℕ) (ν : ℕ → Δ), (C.toFO v).evalOW I ν ↔ C.eval I (ν v) := by
  induction C with
  | top => intro v ν; simp [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq1]
  | bot => intro v ν; simp [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq2]
  | atom c =>
    intro v ν
    simp [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq3, Term.evalOW_eq1]
  | neg C ih =>
    intro v ν
    simp [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq5, ih]
  | and C D ihC ihD =>
    intro v ν
    simp [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq6, ihC, ihD]
  | or C D ihC ihD =>
    intro v ν
    simp [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq7, ihC, ihD]
  | existsR r C ih =>
    intro v ν
    simp only [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq3, FOFormula.evalOW_eq6,
      FOFormula.evalOW_eq8, Term.evalOW_eq1,
      List.map_cons,
      List.map_nil, Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self v))]
    exact exists_congr fun y => and_congr_right fun _ => by
      simpa only [Function.update_self] using ih (v + 1) (Function.update ν (v + 1) y)
  | forallR r C ih =>
    intro v ν
    simp only [DLConcept.toFO, DLConcept.eval, FOFormula.evalOW_eq3, FOFormula.evalOW_eq5,
      FOFormula.evalOW_eq7, FOFormula.evalOW_eq9, FOFormula.imp_def,
      Term.evalOW_eq1,
      List.map_cons, List.map_nil, Function.update_self,
      Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self v))]
    refine forall_congr' fun y => ?_
    rw [show (C.toFO (v + 1)).evalOW I (Function.update ν (v + 1) y) ↔ C.eval I y by
      simpa only [Function.update_self] using ih (v + 1) (Function.update ν (v + 1) y)]
    tauto

/-- Concept names appearing in a `DLConcept`. -/
@[expose] def DLConcept.UsesConcepts (concepts : List ℕ) : DLConcept → Prop
  | .top | .bot => True
  | .atom c => c ∈ concepts
  | .neg C => C.UsesConcepts concepts
  | .and C D | .or C D => C.UsesConcepts concepts ∧ D.UsesConcepts concepts
  | .existsR _ C | .forallR _ C => C.UsesConcepts concepts

/-- Role names appearing in a `DLConcept`. -/
@[expose] def DLConcept.UsesRoles (roles : List ℕ) : DLConcept → Prop
  | .top | .bot | .atom _ => True
  | .neg C => C.UsesRoles roles
  | .and C D | .or C D => C.UsesRoles roles ∧ D.UsesRoles roles
  | .existsR r C | .forallR r C => r ∈ roles ∧ C.UsesRoles roles

theorem DLConcept.usesConcepts_bigAnd {concepts : List ℕ} {cs : List DLConcept}
    (h : ∀ C ∈ cs, C.UsesConcepts concepts) : (DLConcept.bigAnd cs).UsesConcepts concepts := by
  induction cs with
  | nil => trivial
  | cons C rest ih =>
    exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem _ hD)⟩

theorem DLConcept.usesConcepts_bigOr {concepts : List ℕ} {cs : List DLConcept}
    (h : ∀ C ∈ cs, C.UsesConcepts concepts) : (DLConcept.bigOr cs).UsesConcepts concepts := by
  induction cs with
  | nil => trivial
  | cons C rest ih =>
    exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem _ hD)⟩

theorem DLConcept.usesRoles_bigAnd {roles : List ℕ} {cs : List DLConcept}
    (h : ∀ C ∈ cs, C.UsesRoles roles) : (DLConcept.bigAnd cs).UsesRoles roles := by
  induction cs with
  | nil => trivial
  | cons C rest ih =>
    exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem _ hD)⟩

theorem DLConcept.usesRoles_bigOr {roles : List ℕ} {cs : List DLConcept}
    (h : ∀ C ∈ cs, C.UsesRoles roles) : (DLConcept.bigOr cs).UsesRoles roles := by
  induction cs with
  | nil => trivial
  | cons C rest ih =>
    exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem _ hD)⟩

/-- A General Concept Inclusion (GCI) `lhs ⊑ rhs`. -/
abbrev DLGCI := DLConcept × DLConcept

/-- First-order translation of a GCI `C ⊑ D`: `∀ x. π_0(C)(x) → π_0(D)(x)`. -/
@[expose] def DLGCI.toFO (g : DLGCI) : FOFormula :=
  .all 0 (.imp (g.1.toFO 0) (g.2.toFO 0))

theorem DLGCI.toFO_evalOW_iff {Δ : Type*} (I : Interpretation Δ) (g : DLGCI) (ν : ℕ → Δ) :
    g.toFO.evalOW I ν ↔ ∀ x : Δ, g.1.eval I x → g.2.eval I x := by
  simp only [DLGCI.toFO, FOFormula.evalOW_eq5, FOFormula.evalOW_eq7,
    FOFormula.evalOW_eq9, FOFormula.imp_def]
  refine forall_congr' fun x => ?_
  rw [DLConcept.toFO_evalOW_iff I g.1 0 (Function.update ν 0 x),
      DLConcept.toFO_evalOW_iff I g.2 0 (Function.update ν 0 x), Function.update_self]
  tauto

/-- A $\mathcal{SH}$ TBox: GCIs over $\mathcal{ALC}$ concepts, role inclusions `r ⊑ s`,
and role transitivity axioms `trans(r)`. -/
structure SHTBox where
  /-- Concept names. -/
  concepts : List ℕ
  /-- Role names. -/
  roles : List ℕ
  /-- General concept inclusions `C ⊑ D`. -/
  gcis : List DLGCI
  /-- Simple role inclusions `(r, s)` denoting `r ⊑ s`. -/
  roleSubs : List (ℕ × ℕ)
  /-- Transitive roles `r` denoting `r ∘ r ⊑ r`. -/
  transRoles : List ℕ
  deriving DecidableEq, Repr

/-- Well-formedness of a $\mathcal{SH}$ TBox. -/
@[expose] def SHTBox.WellFormed (T : SHTBox) : Prop :=
  (∀ g ∈ T.gcis, g.1.UsesConcepts T.concepts ∧ g.2.UsesConcepts T.concepts ∧
    g.1.UsesRoles T.roles ∧ g.2.UsesRoles T.roles) ∧
  (∀ p ∈ T.roleSubs, p.1 ∈ T.roles ∧ p.2 ∈ T.roles) ∧
  (∀ r ∈ T.transRoles, r ∈ T.roles)

/-- First-order `TBox` of a $\mathcal{SH}$ TBox. -/
@[expose] def SHTBox.toTBox (T : SHTBox) : TBox :=
  T.gcis.map DLGCI.toFO ++
  T.roleSubs.map (fun p => (HornALCHOIQAxiom.roleSub p.1 p.2).toFO) ++
  T.transRoles.map (fun r => roleChainFO r r r)

theorem SHTBox.satisfiesTBox_iff {Δ : Type*} [Nonempty Δ] (I : Interpretation Δ) (T : SHTBox) :
    I.satisfiesTBox T.toTBox ↔
      (∀ g ∈ T.gcis, ∀ x : Δ, g.1.eval I x → g.2.eval I x) ∧
      (∀ p ∈ T.roleSubs, ∀ x y : Δ, I.interp (rolePred p.1) [x, y] →
        I.interp (rolePred p.2) [x, y]) ∧
      (∀ r ∈ T.transRoles, ∀ x y z : Δ, I.interp (rolePred r) [x, y] →
        I.interp (rolePred r) [y, z] → I.interp (rolePred r) [x, z]) := by
  obtain ⟨x₀⟩ := ‹Nonempty Δ›
  dsimp only [Interpretation.satisfiesTBox_def, SHTBox.toTBox]
  simp only [List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun g hg => ?_, fun p hp => ?_, fun r hr => ?_⟩
    · exact (DLGCI.toFO_evalOW_iff I g (fun _ => x₀)).mp
        (h g.toFO (Or.inl (Or.inl ⟨g, hg, rfl⟩)) (fun _ => x₀))
    · have := h (HornALCHOIQAxiom.roleSub p.1 p.2).toFO
        (Or.inl (Or.inr ⟨p, hp, rfl⟩)) (fun _ => x₀)
      simpa only [HornALCHOIQAxiom.toFO_eq1, HornALCHOIQAxiom.toFO_eq2, HornALCHOIQAxiom.toFO_eq3,
        HornALCHOIQAxiom.toFO_eq4, HornALCHOIQAxiom.toFO_eq5, HornALCHOIQAxiom.toFO_eq6,
        HornALCHOIQAxiom.toFO_eq7, HornALCHOIQAxiom.toFO_eq8, FOFormula.evalOW_eq1,
        FOFormula.evalOW_eq2, FOFormula.evalOW_eq3, FOFormula.evalOW_eq4, FOFormula.evalOW_eq5,
        FOFormula.evalOW_eq6, FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9,
        FOFormula.imp_def, Term.evalOW_eq1, Term.evalOW_eq2,
        List.map_cons, List.map_nil, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Classical.not_imp_iff_and_not,
        or_iff_not_imp_left, not_not] using this
    · exact (roleChainFO_evalOW_iff I r r r (fun _ => x₀)).mp
        (h (roleChainFO r r r) (Or.inr ⟨r, hr, rfl⟩) (fun _ => x₀))
  · rintro ⟨hgcis, hsubs, htrans⟩ φ ((⟨g, hg, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨r, hr, rfl⟩) ν
    · exact (DLGCI.toFO_evalOW_iff I g ν).mpr (hgcis g hg)
    · simp only [HornALCHOIQAxiom.toFO_eq7, FOFormula.evalOW_eq3, FOFormula.evalOW_eq5,
        FOFormula.evalOW_eq7, FOFormula.evalOW_eq9,
        FOFormula.imp_def, Term.evalOW_eq1,
        List.map_cons, List.map_nil, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      intro x y
      by_cases hxy : I.interp (rolePred p.1) [x, y]
      · exact Or.inr (hsubs p hp x y hxy)
      · exact Or.inl hxy
    · exact (roleChainFO_evalOW_iff I r r r ν).mpr (htrans r hr)

/-- Class of eKAB domain descriptions whose TBox is a well-formed $\mathcal{SH}$ TBox. -/
@[expose] def SHDomains : Set EKABDomain :=
  { Δ | ∃ T : SHTBox, T.WellFormed ∧ Δ.tbox = T.toTBox }

/-- An $\mathcal{ALCI}$ TBox: GCIs over $\mathcal{ALCI}$ concepts with inverse-role axioms. -/
structure ALCITBox where
  /-- Concept names. -/
  concepts : List ℕ
  /-- Role names (closed under `invRole`). -/
  roles : List ℕ
  /-- General concept inclusions `C ⊑ D`. -/
  gcis : List DLGCI
  deriving DecidableEq, Repr

/-- Well-formedness of an $\mathcal{ALCI}$ TBox. -/
@[expose] def ALCITBox.WellFormed (T : ALCITBox) : Prop :=
  (∀ r ∈ T.roles, invRole r ∈ T.roles) ∧
  (∀ g ∈ T.gcis, g.1.UsesConcepts T.concepts ∧ g.2.UsesConcepts T.concepts ∧
    g.1.UsesRoles T.roles ∧ g.2.UsesRoles T.roles)

/-- First-order `TBox` of an $\mathcal{ALCI}$ TBox. -/
@[expose] def ALCITBox.toTBox (T : ALCITBox) : TBox :=
  T.gcis.map DLGCI.toFO ++ T.roles.map invRoleFO

theorem ALCITBox.satisfiesTBox_iff {Δ : Type*} [Nonempty Δ] (I : Interpretation Δ) (T : ALCITBox) :
    I.satisfiesTBox T.toTBox ↔
      (∀ g ∈ T.gcis, ∀ x : Δ, g.1.eval I x → g.2.eval I x) ∧
      (∀ r ∈ T.roles, ∀ x y : Δ, I.interp (rolePred r) [x, y] →
        I.interp (rolePred (invRole r)) [y, x]) := by
  obtain ⟨x₀⟩ := ‹Nonempty Δ›
  dsimp only [Interpretation.satisfiesTBox_def, ALCITBox.toTBox]
  simp only [List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun g hg => ?_, fun r hr => ?_⟩
    · exact (DLGCI.toFO_evalOW_iff I g (fun _ => x₀)).mp
        (h g.toFO (Or.inl ⟨g, hg, rfl⟩) (fun _ => x₀))
    · have := h (invRoleFO r) (Or.inr ⟨r, hr, rfl⟩) (fun _ => x₀)
      simp only [invRoleFO_def, FOFormula.evalOW_eq3, FOFormula.evalOW_eq5, FOFormula.evalOW_eq7,
        FOFormula.evalOW_eq9, FOFormula.imp_def, Term.evalOW_eq1,
        List.map_cons,
        List.map_nil, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at this
      intro x y hxy
      rcases this x y with hn | hyx
      · exact absurd hxy hn
      · exact hyx
  · rintro ⟨hgcis, hinv⟩ φ (⟨g, hg, rfl⟩ | ⟨r, hr, rfl⟩) ν
    · exact (DLGCI.toFO_evalOW_iff I g ν).mpr (hgcis g hg)
    · simp only [invRoleFO_def, FOFormula.evalOW_eq3, FOFormula.evalOW_eq5, FOFormula.evalOW_eq7,
        FOFormula.evalOW_eq9, FOFormula.imp_def, Term.evalOW_eq1,
        List.map_cons,
        List.map_nil, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      intro x y
      by_cases hxy : I.interp (rolePred r) [x, y]
      · exact Or.inr (hinv r hr x y hxy)
      · exact Or.inl hxy

/-- Class of eKAB domain descriptions whose TBox is a well-formed $\mathcal{ALCI}$ TBox. -/
@[expose] def ALCIDomains : Set EKABDomain :=
  { Δ | ∃ T : ALCITBox, T.WellFormed ∧ Δ.tbox = T.toTBox }

/-! ### Encoding Size Bounds for `DLConcept` and `DLGCI` -/

/-- Structural AST size of a `DLConcept`. -/
@[expose] def DLConcept.astSize : DLConcept → ℕ
  | .top | .bot | .atom _ => 1
  | .neg C | .existsR _ C | .forallR _ C => C.astSize + 1
  | .and C D | .or C D => C.astSize + D.astSize + 1

/-- Maximum numeric ID (concept or role) appearing in a `DLConcept`. -/
@[expose] def DLConcept.maxId : DLConcept → ℕ
  | .top | .bot => 0
  | .atom c => c
  | .neg C => C.maxId
  | .and C D | .or C D => max C.maxId D.maxId
  | .existsR r C | .forallR r C => max r C.maxId

theorem DLConcept.astSize_pos (C : DLConcept) : 1 ≤ C.astSize := by
  cases C <;> simp [DLConcept.astSize]

theorem length_encNat_le_two_mul_add (m : ℕ) : (encNat m).length ≤ 2 * m + 4 := by
  have hbits : ∀ k : ℕ, k.bits.length ≤ k := by
    intro k
    induction k using Nat.binaryRec with
    | zero => simp
    | bit b n ih =>
      by_cases hbn : n = 0 ∧ b = false
      · rcases hbn with ⟨rfl, rfl⟩; simp
      · have hne : n = 0 → b = true := by
          intro h1; cases b
          · exact absurd ⟨h1, rfl⟩ hbn
          · rfl
        rw [Nat.bits_append_bit n b hne]
        simp only [List.length_cons, Nat.bit_val]
        cases b
        · simp at hbn ⊢; omega
        · simp; omega
  have h1 : (encNat m).length = m.bits.length := rfl
  have := hbits m; omega

private theorem length_encRoleAtom (r v₁ v₂ : ℕ) :
    (encFOFormula (.atom ⟨rolePred r, [.var v₁, .var v₂]⟩)).length ≤
      16 * (max r (max v₁ v₂)) + 80 := by
  have h1 : (encFOFormula (.atom ⟨rolePred r, [.var v₁, .var v₂]⟩)).length =
      4 + (encAtom ⟨rolePred r, [.var v₁, .var v₂]⟩).length := by
    simp [encFOFormula_def, mkEnc_def, serializeFO_eq3]; omega
  have h2 : (encAtom ⟨rolePred r, [.var v₁, .var v₂]⟩).length =
      2 * (encPredSym (rolePred r)).length + 1 +
      (encList encTerm [.var v₁, .var v₂]).length := length_encPair _
  have h3 : (encPredSym (rolePred r)).length =
      2 * (encNat r).length + 1 + (encNat 2).length := length_encPair _
  have h4 : (encList encTerm [.var v₁, .var v₂]).length =
      2 * (encTerm (.var v₁)).length + 1 + (2 * (encTerm (.var v₂)).length + 1) := by
    simp [encList_cons, encList_nil, length_frame]
  have h5 : (encTerm (.var v₁)).length = 1 + (encNat v₁).length := by
    simp [encTerm_def, mkEnc_def]; omega
  have h6 : (encTerm (.var v₂)).length = 1 + (encNat v₂).length := by
    simp [encTerm_def, mkEnc_def]; omega
  have hr := length_encNat_le_two_mul_add r
  have hv1 := length_encNat_le_two_mul_add v₁
  have hv2 := length_encNat_le_two_mul_add v₂
  have h2n : (encNat 2).length = 2 := rfl
  omega

/-- Exponential-in-`astSize`, linear-in-`maxId` bound on `(encFOFormula (C.toFO v)).length`.
For any constant-AST-size concept schema, this gives a linear bound in the largest ID. -/
theorem length_encFOFormula_toFO_le (C : DLConcept) :
    ∀ v : ℕ, (encFOFormula (C.toFO v)).length ≤
      4 ^ C.astSize * (40 * (C.maxId + v + C.astSize) + 120) := by
  induction C with
  | top =>
    intro v
    have : (encFOFormula (.top : FOFormula)).length = 4 := rfl
    simp only [DLConcept.toFO, DLConcept.astSize, DLConcept.maxId, this]; omega
  | bot =>
    intro v
    have : (encFOFormula (.bot : FOFormula)).length = 4 := rfl
    simp only [DLConcept.toFO, DLConcept.astSize, DLConcept.maxId, this]; omega
  | atom c =>
    intro v
    have h1 : (encFOFormula (.atom ⟨conceptPred c, [.var v]⟩)).length =
        4 + (encAtom ⟨conceptPred c, [.var v]⟩).length := by
      simp [encFOFormula_def, mkEnc_def, serializeFO_eq3]; omega
    have h2 : (encAtom ⟨conceptPred c, [.var v]⟩).length =
        2 * (encPredSym (conceptPred c)).length + 1 + (encList encTerm [.var v]).length :=
      length_encPair _
    have h3 : (encPredSym (conceptPred c)).length =
        2 * (encNat c).length + 1 + (encNat 1).length := length_encPair _
    have h4 : (encList encTerm [.var v]).length = 2 * (encTerm (.var v)).length + 1 := by
      simp [encList_cons, encList_nil, length_frame]
    have h5 : (encTerm (.var v)).length = 1 + (encNat v).length := by
      simp [encTerm_def, mkEnc_def]; omega
    have hc := length_encNat_le_two_mul_add c
    have hv := length_encNat_le_two_mul_add v
    have h1n : (encNat 1).length = 1 := rfl
    simp only [DLConcept.toFO, DLConcept.astSize, DLConcept.maxId]
    omega
  | neg C ih =>
    intro v
    have h1 : (encFOFormula (.not (C.toFO v))).length = 4 + (encFOFormula (C.toFO v)).length := by
      simp [encFOFormula_def, mkEnc_def, serializeFO_eq5]; omega
    have hC := ih v
    have hpow : 1 ≤ 4 ^ C.astSize := Nat.one_le_pow _ _ (by omega)
    simp only [DLConcept.toFO, DLConcept.astSize, DLConcept.maxId, pow_succ]
    nlinarith
  | and C D ihC ihD =>
    intro v
    have h1 : (encFOFormula (.and (C.toFO v) (D.toFO v))).length =
        4 + (2 * (encFOFormula (C.toFO v)).length + 1) + (encFOFormula (D.toFO v)).length := by
      simp [encFOFormula_def, mkEnc_def, serializeFO_eq6, length_frame]; omega
    have hC := ihC v; have hD := ihD v
    have hM1 : C.maxId + v + C.astSize ≤ max C.maxId D.maxId + v + (C.astSize + D.astSize + 1) := by
      have := le_max_left C.maxId D.maxId; omega
    have hM2 : D.maxId + v + D.astSize ≤ max C.maxId D.maxId + v + (C.astSize + D.astSize + 1) := by
      have := le_max_right C.maxId D.maxId; omega
    have hpC : 4 ^ C.astSize ≤ 4 ^ (C.astSize + D.astSize) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpD : 4 ^ D.astSize ≤ 4 ^ (C.astSize + D.astSize) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : 1 ≤ 4 ^ (C.astSize + D.astSize) := Nat.one_le_pow _ _ (by omega)
    set M := 40 * (max C.maxId D.maxId + v + (C.astSize + D.astSize + 1)) + 120
    have hC' : (encFOFormula (C.toFO v)).length ≤ 4 ^ (C.astSize + D.astSize) * M := by
      calc (encFOFormula (C.toFO v)).length
          ≤ 4 ^ C.astSize * (40 * (C.maxId + v + C.astSize) + 120) := hC
        _ ≤ 4 ^ (C.astSize + D.astSize) * M := Nat.mul_le_mul hpC (by omega)
    have hD' : (encFOFormula (D.toFO v)).length ≤ 4 ^ (C.astSize + D.astSize) * M := by
      calc (encFOFormula (D.toFO v)).length
          ≤ 4 ^ D.astSize * (40 * (D.maxId + v + D.astSize) + 120) := hD
        _ ≤ 4 ^ (C.astSize + D.astSize) * M := Nat.mul_le_mul hpD (by omega)
    simp only [DLConcept.toFO, DLConcept.astSize, DLConcept.maxId, pow_succ]
    have hM120 : 120 ≤ M := by omega
    nlinarith
  | or C D ihC ihD =>
    intro v
    have h1 : (encFOFormula (.or (C.toFO v) (D.toFO v))).length =
        4 + (2 * (encFOFormula (C.toFO v)).length + 1) + (encFOFormula (D.toFO v)).length := by
      simp [encFOFormula_def, mkEnc_def, serializeFO_eq7, length_frame]; omega
    have hC := ihC v; have hD := ihD v
    have hM1 : C.maxId + v + C.astSize ≤ max C.maxId D.maxId + v + (C.astSize + D.astSize + 1) := by
      have := le_max_left C.maxId D.maxId; omega
    have hM2 : D.maxId + v + D.astSize ≤ max C.maxId D.maxId + v + (C.astSize + D.astSize + 1) := by
      have := le_max_right C.maxId D.maxId; omega
    have hpC : 4 ^ C.astSize ≤ 4 ^ (C.astSize + D.astSize) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpD : 4 ^ D.astSize ≤ 4 ^ (C.astSize + D.astSize) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : 1 ≤ 4 ^ (C.astSize + D.astSize) := Nat.one_le_pow _ _ (by omega)
    set M := 40 * (max C.maxId D.maxId + v + (C.astSize + D.astSize + 1)) + 120
    have hC' : (encFOFormula (C.toFO v)).length ≤ 4 ^ (C.astSize + D.astSize) * M := by
      calc (encFOFormula (C.toFO v)).length
          ≤ 4 ^ C.astSize * (40 * (C.maxId + v + C.astSize) + 120) := hC
        _ ≤ 4 ^ (C.astSize + D.astSize) * M := Nat.mul_le_mul hpC (by omega)
    have hD' : (encFOFormula (D.toFO v)).length ≤ 4 ^ (C.astSize + D.astSize) * M := by
      calc (encFOFormula (D.toFO v)).length
          ≤ 4 ^ D.astSize * (40 * (D.maxId + v + D.astSize) + 120) := hD
        _ ≤ 4 ^ (C.astSize + D.astSize) * M := Nat.mul_le_mul hpD (by omega)
    simp only [DLConcept.toFO, DLConcept.astSize, DLConcept.maxId, pow_succ]
    have hM120 : 120 ≤ M := by omega
    nlinarith
  | existsR r C ih =>
    intro v
    have h1 : (encFOFormula (DLConcept.toFO v (.existsR r C))).length =
        4 + (2 * (encNat (v + 1)).length + 1) +
        (4 + (2 * (encFOFormula (.atom ⟨rolePred r, [.var v, .var (v + 1)]⟩)).length + 1) +
          (encFOFormula (C.toFO (v + 1))).length) := by
      simp [DLConcept.toFO, encFOFormula_def, mkEnc_def, serializeFO_eq3, serializeFO_eq6,
        serializeFO_eq8, length_frame]; omega
    have hC := ih (v + 1)
    have hr := length_encRoleAtom r v (v + 1)
    have hv := length_encNat_le_two_mul_add (v + 1)
    have hmax1 : r ≤ max r C.maxId := le_max_left _ _
    have hmax2 : C.maxId ≤ max r C.maxId := le_max_right _ _
    have hpow : 1 ≤ 4 ^ C.astSize := Nat.one_le_pow _ _ (by omega)
    have hr2 : max r (max v (v + 1)) ≤ max r C.maxId + v + (C.astSize + 1) := by omega
    simp only [DLConcept.astSize, DLConcept.maxId, pow_succ]
    have hC' : (encFOFormula (C.toFO (v + 1))).length ≤
        4 ^ C.astSize * (40 * (max r C.maxId + v + (C.astSize + 1)) + 120) :=
      hC.trans (Nat.mul_le_mul_left _ (by omega))
    nlinarith
  | forallR r C ih =>
    intro v
    have h1 : (encFOFormula (DLConcept.toFO v (.forallR r C))).length =
        4 + (2 * (encNat (v + 1)).length + 1) +
        (4 + (2 * (4 + (encFOFormula (.atom ⟨rolePred r, [.var v, .var (v + 1)]⟩)).length) + 1) +
          (encFOFormula (C.toFO (v + 1))).length) := by
      simp [DLConcept.toFO, FOFormula.imp_def, encFOFormula_def, mkEnc_def,
        serializeFO_eq3, serializeFO_eq5,
        serializeFO_eq7, serializeFO_eq9, length_frame]; omega
    have hC := ih (v + 1)
    have hr := length_encRoleAtom r v (v + 1)
    have hv := length_encNat_le_two_mul_add (v + 1)
    have hmax1 : r ≤ max r C.maxId := le_max_left _ _
    have hmax2 : C.maxId ≤ max r C.maxId := le_max_right _ _
    have hpow : 1 ≤ 4 ^ C.astSize := Nat.one_le_pow _ _ (by omega)
    have hr2 : max r (max v (v + 1)) ≤ max r C.maxId + v + (C.astSize + 1) := by omega
    simp only [DLConcept.astSize, DLConcept.maxId, pow_succ]
    have hC' : (encFOFormula (C.toFO (v + 1))).length ≤
        4 ^ C.astSize * (40 * (max r C.maxId + v + (C.astSize + 1)) + 120) :=
      hC.trans (Nat.mul_le_mul_left _ (by omega))
    nlinarith

theorem length_encFOFormula_gci_le (g : DLGCI) :
    (encFOFormula g.toFO).length ≤
      4 ^ (max g.1.astSize g.2.astSize + 2) *
        (40 * (max g.1.maxId g.2.maxId + max g.1.astSize g.2.astSize + 2) + 120) := by
  have h1 : (encFOFormula g.toFO).length =
      4 + (2 * (encNat 0).length + 1) +
      (4 + (2 * (4 + (encFOFormula (g.1.toFO 0)).length) + 1) +
        (encFOFormula (g.2.toFO 0)).length) := by
    simp [DLGCI.toFO, FOFormula.imp_def, encFOFormula_def, mkEnc_def, serializeFO_eq5,
      serializeFO_eq7, serializeFO_eq9, length_frame]; omega
  have h0 : (encNat 0).length = 0 := rfl
  have hg1 := length_encFOFormula_toFO_le g.1 0
  have hg2 := length_encFOFormula_toFO_le g.2 0
  set S := max g.1.astSize g.2.astSize
  set M := 40 * (max g.1.maxId g.2.maxId + S + 2) + 120
  have hp1 : 4 ^ g.1.astSize ≤ 4 ^ S := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hp2 : 4 ^ g.2.astSize ≤ 4 ^ S := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hm1 : 40 * (g.1.maxId + 0 + g.1.astSize) + 120 ≤ M := by
    have := le_max_left g.1.maxId g.2.maxId
    have := le_max_left g.1.astSize g.2.astSize; omega
  have hm2 : 40 * (g.2.maxId + 0 + g.2.astSize) + 120 ≤ M := by
    have := le_max_right g.1.maxId g.2.maxId
    have := le_max_right g.1.astSize g.2.astSize; omega
  have hg1' : (encFOFormula (g.1.toFO 0)).length ≤ 4 ^ S * M := hg1.trans (Nat.mul_le_mul hp1 hm1)
  have hg2' : (encFOFormula (g.2.toFO 0)).length ≤ 4 ^ S * M := hg2.trans (Nat.mul_le_mul hp2 hm2)
  have hpow : 1 ≤ 4 ^ S := Nat.one_le_pow _ _ (by omega)
  have hM : 120 ≤ M := by omega
  have hpow2 : 4 ^ (S + 2) = 16 * 4 ^ S := by rw [pow_add]; ring
  rw [hpow2]; nlinarith

/-! ### Binary Symbol Encoding and Ripple-Carry Head Arithmetic -/

/-- 2-bit encoding of the 3-symbol alphabet `{0 = blank, 1 = some false, 2 = some true}`:
`slot = false` is `sym ≠ 0`, `slot = true` is `sym = 2`. -/
@[expose] def symBit (sym : ℕ) (slot : Bool) : Bool :=
  if slot then decide (sym = 2) else decide (sym = 1 ∨ sym = 2)

theorem symBit_inj {s₁ s₂ : ℕ} (h₁ : s₁ < 3) (h₂ : s₂ < 3)
    (heq : ∀ slot : Bool, symBit s₁ slot = symBit s₂ slot) : s₁ = s₂ := by
  have hf := heq false
  have ht := heq true
  simp only [symBit, Bool.false_eq_true, ↓reduceIte, decide_eq_decide] at hf ht
  omega

/-- Number of bits needed to index `kT` work tapes (`kT < 2 ^ tapeBitsOf kT`). -/
@[expose] def tapeBitsOf (kT : ℕ) : ℕ := Nat.clog 2 (kT + 1) + 1

theorem lt_two_pow_tapeBitsOf (kT : ℕ) : kT < 2 ^ tapeBitsOf kT := by
  unfold tapeBitsOf
  have h1 : kT + 1 ≤ 2 ^ Nat.clog 2 (kT + 1) := Nat.le_pow_clog (by omega) (kT + 1)
  have h2 : 2 ^ Nat.clog 2 (kT + 1) ≤ 2 ^ (Nat.clog 2 (kT + 1) + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  omega

/-- `d`-th MSB-first bit of `p` in width `B` (`p.testBit (B - 1 - d)`). -/
@[expose] def msbBit (B p d : ℕ) : Bool := p.testBit (B - 1 - d)

theorem natPath_getElem {B p d : ℕ} (hd : d < B) :
    (natPath B p)[d]'(by rw [natPath_length]; exact hd) = msbBit B p d := by
  induction B generalizing d with
  | zero => omega
  | succ B ih =>
    cases d with
    | zero => simp [natPath_eq2, msbBit]
    | succ d' =>
      have hrec := ih (d := d') (by omega)
      simp only [natPath_eq2, List.getElem_cons_succ, hrec, msbBit]
      congr 1; omega

/-- Carry into position `d` (from the right, LSB = `B - 1`) when incrementing an MSB-first `B`-bit
number by 1: `incCarry B p B = true` and `incCarry B p d = (msbBit B p d && incCarry B p (d+1))`. -/
@[expose] def incCarry (B p : ℕ) (d : ℕ) : Bool :=
  decide (∀ j, d ≤ j → j < B → msbBit B p j = true)

theorem incCarry_end (B p : ℕ) : incCarry B p B = true := by
  simp only [incCarry, decide_eq_true_eq]
  intro j hj1 hj2; omega

theorem incCarry_step {B p d : ℕ} (hd : d < B) :
    incCarry B p d = (msbBit B p d && incCarry B p (d + 1)) := by
  rw [Bool.eq_iff_iff]
  simp only [incCarry, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h d le_rfl hd, fun j hj1 hj2 => h j (by omega) hj2⟩
  · rintro ⟨hd1, hrest⟩ j hj1 hj2
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · exact hd1
    · exact hrest j (by omega) hj2

/-- Borrow into position `d` when decrementing an MSB-first `B`-bit number by 1. -/
@[expose] def decBorrow (B p : ℕ) (d : ℕ) : Bool :=
  decide (∀ j, d ≤ j → j < B → msbBit B p j = false)

theorem decBorrow_end (B p : ℕ) : decBorrow B p B = true := by
  simp only [decBorrow, decide_eq_true_eq]
  intro j hj1 hj2; omega

theorem decBorrow_step {B p d : ℕ} (hd : d < B) :
    decBorrow B p d = (!msbBit B p d && decBorrow B p (d + 1)) := by
  rw [Bool.eq_iff_iff]
  simp only [decBorrow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h d le_rfl hd, fun j hj1 hj2 => h j (by omega) hj2⟩
  · rintro ⟨hd0, hrest⟩ j hj1 hj2
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · exact hd0
    · exact hrest j (by omega) hj2

private theorem testBit_add_one (p k : ℕ) :
    (p + 1).testBit k = xor (p.testBit k) (decide (∀ i < k, p.testBit i = true)) := by
  induction k generalizing p with
  | zero =>
    rw [decide_eq_true (show ∀ i < 0, p.testBit i = true from fun i hi => by omega)]
    rw [Nat.testBit_zero, Nat.testBit_zero, Bool.xor_true]
    rw [Nat.add_mod]; cases h : p % 2 with
    | zero => simp
    | succ m =>
      have : m = 0 := by omega
      subst this; simp
  | succ k ih =>
    have hdiv : (p + 1) / 2 = if p % 2 = 1 then p / 2 + 1 else p / 2 := by
      split_ifs <;> omega
    rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
    by_cases hmod : p % 2 = 1
    · simp only [hmod, ↓reduceIte, ih]
      congr 1
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      constructor
      · intro h i hi
        cases i with
        | zero => simp [Nat.testBit_zero, hmod]
        | succ i' => rw [Nat.testBit_succ]; exact h i' (by omega)
      · intro h i hi
        have := h (i + 1) (by omega)
        rwa [Nat.testBit_succ] at this
    · simp only [hmod, ↓reduceIte]
      have h0 : p.testBit 0 = false := by
        rw [Nat.testBit_zero]; simp only [decide_eq_false_iff_not]; omega
      rw [decide_eq_false (show ¬ ∀ i < k + 1, p.testBit i = true from fun h => by
        have := h 0 (Nat.succ_pos k); rw [h0] at this; exact Bool.false_ne_true this)]
      simp

theorem msbBit_succ {B p d : ℕ} (hd : d < B) :
    msbBit B (p + 1) d = xor (msbBit B p d) (incCarry B p (d + 1)) := by
  unfold msbBit incCarry
  rw [testBit_add_one]
  congr 1
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor
  · intro h j hj1 hj2; exact h (B - 1 - j) (by omega)
  · intro h i hi
    have h1 := h (B - 1 - i) (by omega) (by omega)
    unfold msbBit at h1
    rwa [show B - 1 - (B - 1 - i) = i by omega] at h1

theorem msbBit_pred {B p d : ℕ} (hp : 0 < p) (hd : d < B) :
    msbBit B (p - 1) d = xor (msbBit B p d) (decBorrow B p (d + 1)) := by
  have hp' : (p - 1) + 1 = p := Nat.sub_add_cancel hp
  have h1 := msbBit_succ (B := B) (p := p - 1) hd
  rw [hp'] at h1
  have hcar : incCarry B (p - 1) (d + 1) = decBorrow B p (d + 1) := by
    rw [Bool.eq_iff_iff]; simp only [incCarry, decBorrow, decide_eq_true_eq]
    constructor
    · intro h j hj1 hj2
      have := msbBit_succ (B := B) (p := p - 1) hj2
      rw [hp'] at this
      have htr : incCarry B (p - 1) (j + 1) = true := by
        simp only [incCarry, decide_eq_true_eq]
        exact fun j' hj'1 hj'2 => h j' (by omega) hj'2
      rw [this, h j hj1 hj2, htr]; rfl
    · intro h j hj1 hj2
      -- Strong reverse induction from `B - 1` down to `j`
      have hrev : ∀ t, t ≤ B - 1 - j → msbBit B (p - 1) (B - 1 - t) = true := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          have hlt : B - 1 - t < B := by omega
          have hge : d + 1 ≤ B - 1 - t := by omega
          have hstep := msbBit_succ (B := B) (p := p - 1) hlt
          rw [hp'] at hstep
          have hzero : msbBit B p (B - 1 - t) = false := h _ hge hlt
          have hcar2 : incCarry B (p - 1) (B - 1 - t + 1) = true := by
            simp only [incCarry, decide_eq_true_eq]
            intro j' hj'1 hj'2
            have h1 := ih (B - 1 - j') (by omega) (by omega)
            rwa [show B - 1 - (B - 1 - j') = j' by omega] at h1
          rw [hzero, hcar2] at hstep
          cases hb : msbBit B (p - 1) (B - 1 - t)
          · rw [hb] at hstep; simp at hstep
          · rfl
      have := hrev (B - 1 - j) le_rfl
      rwa [show B - 1 - (B - 1 - j) = j by omega] at this
  rw [hcar] at h1
  cases ha : msbBit B (p - 1) d <;> cases hb : decBorrow B p (d + 1) <;> simp_all

/-! ### Shared ATM Concept IDs and Abstract Modality Interface -/

/-- Concept ID for ATM configuration nodes in the shared $\mathcal{SH}$ / $\mathcal{ALCI}$
reduction. -/
@[expose] def dCfg : ℕ := cId 1 0
/-- Concept ID for the initial ATM configuration node. -/
@[expose] def dInitNode : ℕ := cId 2 0
/-- Concept ID marking depth `d` in a configuration's tape tree. -/
@[expose] def dLevel (d : ℕ) : ℕ := cId 3 d
/-- Concept ID recording address bit `d` along a tape-tree path. -/
@[expose] def dAddrBit (d : ℕ) : ℕ := cId 4 d
/-- Concept ID storing the current tape bit at a tape-tree leaf. -/
@[expose] def dCurBit : ℕ := cId 5 0
/-- Concept ID storing the expected tape bit propagated from the parent configuration. -/
@[expose] def dExpBit : ℕ := cId 6 0
/-- Concept ID marking a cloning (universal-branching) ATM configuration node. -/
@[expose] def dClone : ℕ := cId 7 0
/-- Concept ID marking execution of branch `b` from a configuration node. -/
@[expose] def dExec (b : Bool) : ℕ := cId 8 (if b then 1 else 0)
/-- Concept ID encoding ATM control state `q`. -/
@[expose] def dState (q : ℕ) : ℕ := cId 9 q
/-- Concept ID encoding ATM output/halting status `o`. -/
@[expose] def dOut (o : ℕ) : ℕ := cId 10 o
/-- Concept ID encoding input-tape head position `m`. -/
@[expose] def dInPos (m : ℕ) : ℕ := cId 11 m
/-- Concept ID encoding the symbol `s` currently read on the input tape. -/
@[expose] def dCurInSym (s : ℕ) : ℕ := cId 12 s
/-- Concept ID encoding bit `j` of work tape `i`'s current head address (`B`-bit). -/
@[expose] def dWorkHead (B i j : ℕ) : ℕ := cId 14 (i * B + j)
/-- Concept ID encoding bit `j` of work tape `i`'s next head address (`B`-bit). -/
@[expose] def dNextWorkHead (B i j : ℕ) : ℕ := cId 15 (i * B + j)
/-- Concept ID encoding increment carry bit `j` for work tape `i`'s head counter. -/
@[expose] def dCarry (B i j : ℕ) : ℕ := cId 16 (i * (B + 1) + j)
/-- Concept ID encoding decrement borrow bit `j` for work tape `i`'s head counter. -/
@[expose] def dBorrow (B i j : ℕ) : ℕ := cId 17 (i * (B + 1) + j)
/-- Concept ID tracking prefix agreement up to bit `j` between leaf address and head `i`. -/
@[expose] def dHeadMatch (B i j : ℕ) : ℕ := cId 18 (i * (B + 1) + j)
/-- Concept ID encoding symbol `s` read at work tape `i`'s head position. -/
@[expose] def dReadSym (i s : ℕ) : ℕ := cId 19 (3 * i + s)
/-- Concept ID encoding symbol `s` to write at work tape `i`'s head position. -/
@[expose] def dWriteSym (i s : ℕ) : ℕ := cId 20 (3 * i + s)
/-- Concept ID encoding head movement `mv` for work tape `i`. -/
@[expose] def dMove (i mv : ℕ) : ℕ := cId 21 (3 * i + mv)
/-- Concept ID encoding head movement `mv` for the input tape. -/
@[expose] def dInMove (mv : ℕ) : ℕ := cId 22 mv
/-- Concept ID firing transition table row `idx`. -/
@[expose] def dRow (idx : ℕ) : ℕ := cId 23 idx
/-- Concept ID marking a freshly initialized work-tape tree. -/
@[expose] def dFresh : ℕ := cId 24 0
/-- Concept ID marking a rejecting configuration in the ATM reduction. -/
@[expose] def dReject : ℕ := cId 26 0

/-- Abstract modal operators separating ATM GCI logic from the $\mathcal{SH}$ vs $\mathcal{ALCI}$
graph-gadget encoding. -/
structure DLMod where
  /-- Existential step from tape-tree level `d` to level `d + 1`. -/
  treeEx : ℕ → DLConcept → DLConcept
  /-- Universal step from tape-tree level `d` to level `d + 1`. -/
  treeAll : ℕ → DLConcept → DLConcept
  /-- Existential step from a configuration node to a child configuration node. -/
  stepEx : DLConcept → DLConcept
  /-- Universal step from a configuration node to all child configuration nodes. -/
  stepAll : DLConcept → DLConcept

/-- Helper: concept literal for bit `b` on concept `c`. -/
@[expose] def dlBitLit (c : ℕ) (b : Bool) : DLConcept :=
  if b then .atom c else .neg (.atom c)

theorem dlBitLit_eval {Δ : Type*} (I : Interpretation Δ) (c : ℕ) (b : Bool) (x : Δ) :
    (dlBitLit c b).eval I x ↔ (I.interp (conceptPred c) [x] ↔ b = true) :=
  (by cases b <;> simp [dlBitLit, DLConcept.eval] :
    (dlBitLit c b).eval I x ↔ (I.interp (conceptPred c) [x] ↔ b = true))

/-- Concept matching the `tapeBits` address bits `(B .. B + tapeBits - 1)` to tape index `i`. -/
@[expose] def dlTapeMatch (B tapeBits i : ℕ) : DLConcept :=
  DLConcept.bigAnd <| (List.range tapeBits).map fun t =>
    dlBitLit (dAddrBit (B + t)) (msbBit tapeBits i t)

/-- Concept matching any work tape `i < kT` whose head is at the current leaf cell. -/
@[expose] def dlAnyHeadCell (kT B tapeBits : ℕ) : DLConcept :=
  DLConcept.bigOr <| (List.range kT).map fun i =>
    .and (dlTapeMatch B tapeBits i) (.atom (dHeadMatch B i B))

/-- All shared concept IDs used by `atmDLGCIs`. -/
@[expose] def atmDLConcepts (tbl : ATMTable) (n B : ℕ) : List ℕ :=
  let D := B + tapeBitsOf tbl.kT + 1
  [cInitRoot, dCfg, dInitNode, dCurBit, dExpBit, dClone, dFresh, dReject,
    dExec false, dExec true] ++
  (List.range (D + 1)).map dLevel ++
  (List.range D).map dAddrBit ++
  (List.range (tbl.numStates + 1)).map dState ++
  (List.range 3).map dOut ++
  (List.range (n + 2)).map dInPos ++
  (List.range 3).map dCurInSym ++
  ((List.range (n + 2)).flatMap fun m => (List.range 3).map fun s => cInSym m s) ++
  ((List.range tbl.kT).flatMap fun i => (List.range B).map fun j => dWorkHead B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range B).map fun j => dNextWorkHead B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range (B + 1)).map fun j => dCarry B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range (B + 1)).map fun j => dBorrow B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range (B + 1)).map fun j => dHeadMatch B i j) ++
  ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun s => dReadSym i s) ++
  ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun s => dWriteSym i s) ++
  ((List.range tbl.kT).flatMap fun i => (List.range 3).map fun mv => dMove i mv) ++
  (List.range 3).map dInMove ++
  (List.range tbl.rows.length).map dRow

/-- 1. Initial configuration GCIs on `dInitNode ⊓ dCfg`. -/
@[expose] def atmInitGCIs (tbl : ATMTable) (B : ℕ) : List DLGCI :=
  [ (.and (.atom dCfg) (.atom dInitNode), .atom (dState tbl.initQ)),
    (.and (.atom dCfg) (.atom dInitNode), .atom (dOut 0)),
    (.and (.atom dCfg) (.atom dInitNode), .atom (dInPos 1)),
    (.and (.atom dCfg) (.atom dInitNode), .atom dFresh),
    (.atom dCfg, .atom (dLevel 0)),
    (.and (.atom (dOut 0)) (.atom (dOut 1)), .bot),
    (.and (.atom (dOut 2)) (.atom (dOut 1)), .bot),
    (.and (.atom dCfg) (.and (.atom (dState tbl.numStates)) (.neg (.atom (dOut 1)))),
      .atom dReject) ] ++
  ((List.range tbl.kT).flatMap fun i =>
    (List.range B).map fun j =>
      (.and (.atom dCfg) (.atom dInitNode), dlBitLit (dWorkHead B i j) (decide (j = 0))))

/-- 2. Input-word propagation `cInSym m s`, input reading, and input-head movement GCIs. -/
@[expose] def atmInputGCIs (n : ℕ) (mod : DLMod) : List DLGCI :=
  ((List.range (n + 2)).flatMap fun m =>
    (List.range 3).flatMap fun s =>
      [ (.and (.atom dCfg) (.atom (cInSym m s)), mod.stepAll (.atom (cInSym m s))),
        (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (cInSym m s))),
          .atom (dCurInSym s)) ]) ++
  ((List.range (n + 2)).flatMap fun m =>
    [ (.and (.atom dCfg) (.and (.atom dClone) (.atom (dInPos m))), mod.stepAll (.atom (dInPos m))),
      (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 0))),
        mod.stepAll (.atom (dInPos (if m = 0 then 0 else m - 1)))),
      (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 1))),
        mod.stepAll (.atom (dInPos m))),
      (.and (.atom dCfg) (.and (.atom (dInPos m)) (.atom (dInMove 2))),
        mod.stepAll (.atom (dInPos (if m + 1 < n + 2 then m + 1 else n + 1)))) ])

/-- 3. Work-tape symbol guesses `dReadSym i s` at every config node. -/
@[expose] def atmReadGuessGCIs (tbl : ATMTable) : List DLGCI :=
  (List.range tbl.kT).map fun i =>
    (.atom dCfg, .or (.atom (dReadSym i 0)) (.or (.atom (dReadSym i 1)) (.atom (dReadSym i 2))))

/-- 4. Binary tape tree generation (depth `D`) and address/metadata propagation. -/
@[expose] def atmTreeGenGCIs (tbl : ATMTable) (B : ℕ) (mod : DLMod) : List DLGCI :=
  let D := B + tapeBitsOf tbl.kT + 1
  (List.range D).flatMap fun d =>
    [ (.atom (dLevel d), mod.treeAll d (.atom (dLevel (d + 1)))),
      (.atom (dLevel d), mod.treeEx d (.neg (.atom (dAddrBit d)))),
      (.atom (dLevel d), mod.treeEx d (.atom (dAddrBit d))),
      (.and (.atom (dLevel d)) (.atom dInitNode), mod.treeAll d (.atom dInitNode)),
      (.and (.atom (dLevel d)) (.atom dClone), mod.treeAll d (.atom dClone)),
      (.and (.atom (dLevel d)) (.atom (dExec false)), mod.treeAll d (.atom (dExec false))),
      (.and (.atom (dLevel d)) (.atom (dExec true)), mod.treeAll d (.atom (dExec true))) ] ++
    ((List.range d).flatMap fun j =>
      [ (.and (.atom (dLevel d)) (.atom (dAddrBit j)), mod.treeAll d (.atom (dAddrBit j))),
        (.and (.atom (dLevel d)) (.neg (.atom (dAddrBit j))),
          mod.treeAll d (.neg (.atom (dAddrBit j)))) ]) ++
    ((List.range tbl.kT).flatMap fun i =>
      ((List.range 3).flatMap fun s =>
        [ (.and (.atom (dLevel d)) (.atom (dReadSym i s)), mod.treeAll d (.atom (dReadSym i s))),
          (.and (.atom (dLevel d)) (.atom (dWriteSym i s)),
            mod.treeAll d (.atom (dWriteSym i s))) ]))

/-- 5. Work-head bit propagation and `dHeadMatch` computation down levels `0..D-1`. -/
@[expose] def atmHeadMatchGCIs (tbl : ATMTable) (B : ℕ) (mod : DLMod) : List DLGCI :=
  let tapeBits := tapeBitsOf tbl.kT
  (List.range tbl.kT).flatMap fun i =>
    [ (.atom dCfg, .atom (dHeadMatch B i 0)) ] ++
    ((List.range B).flatMap fun d =>
      ((List.range B).flatMap fun j =>
        if d < j then
          [ (.and (.atom (dLevel d)) (.atom (dWorkHead B i j)),
              mod.treeAll d (.atom (dWorkHead B i j))),
            (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i j))),
              mod.treeAll d (.neg (.atom (dWorkHead B i j)))) ]
        else []) ++
      [ (.and (.atom (dLevel d)) (.and (.atom (dHeadMatch B i d)) (.atom (dWorkHead B i d))),
          mod.treeAll d (.imp (.atom (dAddrBit d)) (.atom (dHeadMatch B i (d + 1))))),
        (.and (.atom (dLevel d))
          (.and (.atom (dHeadMatch B i d)) (.neg (.atom (dWorkHead B i d)))),
          mod.treeAll d (.imp (.neg (.atom (dAddrBit d))) (.atom (dHeadMatch B i (d + 1))))),
        (.and (.atom (dLevel d)) (.neg (.atom (dHeadMatch B i d))),
          mod.treeAll d (.neg (.atom (dHeadMatch B i (d + 1))))),
        (.and (.atom (dLevel d)) (.atom (dWorkHead B i d)),
          mod.treeAll d (.imp (.neg (.atom (dAddrBit d))) (.neg (.atom (dHeadMatch B i (d + 1)))))),
        (.and (.atom (dLevel d)) (.neg (.atom (dWorkHead B i d))),
          mod.treeAll d (.imp (.atom (dAddrBit d)) (.neg (.atom (dHeadMatch B i (d + 1)))))) ]) ++
    ((List.range (tapeBits + 1)).flatMap fun t =>
      [ (.and (.atom (dLevel (B + t))) (.atom (dHeadMatch B i B)),
          mod.treeAll (B + t) (.atom (dHeadMatch B i B))),
        (.and (.atom (dLevel (B + t))) (.neg (.atom (dHeadMatch B i B))),
          mod.treeAll (B + t) (.neg (.atom (dHeadMatch B i B)))) ])

/-- 6. Leaf rules at `dLevel D`: initial blank, read check, `dExpBit` computation. -/
@[expose] def atmLeafGCIs (tbl : ATMTable) (B : ℕ) : List DLGCI :=
  let tapeBits := tapeBitsOf tbl.kT
  let D := B + tapeBits + 1
  [ (.and (.atom (dLevel D)) (.atom dInitNode), .neg (.atom dCurBit)),
    (.and (.atom (dLevel D)) (.and (.atom dClone) (.atom dCurBit)), .atom dExpBit),
    (.and (.atom (dLevel D)) (.and (.atom dClone) (.neg (.atom dCurBit))), .neg (.atom dExpBit)),
    (.and (.atom (dLevel D)) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
      (.and (.neg (dlAnyHeadCell tbl.kT B tapeBits)) (.atom dCurBit))), .atom dExpBit),
    (.and (.atom (dLevel D)) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
      (.and (.neg (dlAnyHeadCell tbl.kT B tapeBits)) (.neg (.atom dCurBit)))),
      .neg (.atom dExpBit)) ] ++
  ((List.range tbl.kT).flatMap fun i =>
    (List.range 3).flatMap fun s =>
      [ (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dReadSym i s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
          dlBitLit dCurBit (symBit s false)),
        (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dReadSym i s)) (.atom (dAddrBit (B + tapeBits)))))),
          dlBitLit dCurBit (symBit s true)),
        (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dWriteSym i s)) (.neg (.atom (dAddrBit (B + tapeBits))))))),
          dlBitLit dExpBit (symBit s false)),
        (.and (.atom (dLevel D)) (.and (.atom (dHeadMatch B i B))
          (.and (dlTapeMatch B tapeBits i)
            (.and (.atom (dWriteSym i s)) (.atom (dAddrBit (B + tapeBits)))))),
          dlBitLit dExpBit (symBit s true)) ])

/-- 7. Ripple-carry work-head update at `dCfg`. -/
@[expose] def atmHeadUpdGCIs (tbl : ATMTable) (B : ℕ) (mod : DLMod) : List DLGCI :=
  (List.range tbl.kT).flatMap fun i =>
    [ (.atom dCfg, .atom (dCarry B i B)), (.atom dCfg, .atom (dBorrow B i B)) ] ++
    ((List.range B).flatMap fun d =>
      [ (.and (.atom dCfg) (.and (.atom (dWorkHead B i d)) (.atom (dCarry B i (d + 1)))),
          .atom (dCarry B i d)),
        (.and (.atom dCfg) (.neg (.atom (dWorkHead B i d))), .neg (.atom (dCarry B i d))),
        (.and (.atom dCfg) (.neg (.atom (dCarry B i (d + 1)))), .neg (.atom (dCarry B i d))),
        (.and (.atom dCfg) (.and (.neg (.atom (dWorkHead B i d))) (.atom (dBorrow B i (d + 1)))),
          .atom (dBorrow B i d)),
        (.and (.atom dCfg) (.atom (dWorkHead B i d)), .neg (.atom (dBorrow B i d))),
        (.and (.atom dCfg) (.neg (.atom (dBorrow B i (d + 1)))), .neg (.atom (dBorrow B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 1)) (.atom (dWorkHead B i d))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 1)) (.neg (.atom (dWorkHead B i d)))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.atom (dWorkHead B i d)) (.neg (.atom (dCarry B i (d + 1)))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.neg (.atom (dWorkHead B i d))) (.atom (dCarry B i (d + 1))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.atom (dWorkHead B i d)) (.atom (dCarry B i (d + 1))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 2))
          (.and (.neg (.atom (dWorkHead B i d))) (.neg (.atom (dCarry B i (d + 1)))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.atom (dWorkHead B i d)) (.neg (.atom (dBorrow B i (d + 1)))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.neg (.atom (dWorkHead B i d))) (.atom (dBorrow B i (d + 1))))),
          .atom (dNextWorkHead B i d)),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.atom (dWorkHead B i d)) (.atom (dBorrow B i (d + 1))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom (dMove i 0))
          (.and (.neg (.atom (dWorkHead B i d))) (.neg (.atom (dBorrow B i (d + 1)))))),
          .neg (.atom (dNextWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom dClone) (.atom (dWorkHead B i d))),
          mod.stepAll (.atom (dWorkHead B i d))),
        (.and (.atom dCfg) (.and (.atom dClone) (.neg (.atom (dWorkHead B i d)))),
          mod.stepAll (.neg (.atom (dWorkHead B i d)))),
        (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
          (.atom (dNextWorkHead B i d))),
          mod.stepAll (.atom (dWorkHead B i d))),
        (.and (.atom dCfg) (.and (.or (.atom (dExec false)) (.atom (dExec true)))
          (.neg (.atom (dNextWorkHead B i d)))),
          mod.stepAll (.neg (.atom (dWorkHead B i d)))) ])

/-- 8. Universal/Existential branching GCIs. -/
@[expose] def atmModeGCIs (tbl : ATMTable) (mod : DLMod) : List DLGCI :=
  (List.range tbl.numStates).flatMap fun q =>
    if tbl.isUniv.getD q false then
      [ (.and (.atom dCfg) (.and (.atom dFresh) (.atom (dState q))), .atom dClone),
        (.and (.atom dCfg) (.and (.atom dClone) (.atom (dState q))),
          .and (mod.stepEx (.and (.atom dCfg) (.and (.atom (dState q)) (.atom (dExec false)))))
               (mod.stepEx (.and (.atom dCfg) (.and (.atom (dState q)) (.atom (dExec true)))))) ] ++
      ((List.range 3).map fun o =>
        (.and (.atom dCfg) (.and (.atom dClone) (.atom (dOut o))), mod.stepAll (.atom (dOut o))))
    else
      [ (.and (.atom dCfg) (.and (.atom dFresh) (.atom (dState q))),
          .or (.atom (dExec false)) (.atom (dExec true))) ]

/-- 9. Transition-row firing GCIs. -/
@[expose] def atmRowGCIs (tbl : ATMTable) (mod : DLMod) : List DLGCI :=
  tbl.rows.flatMap fun row =>
    let cond := DLConcept.bigAnd <|
      [.atom dCfg, .atom (dState row.q), .atom (dOut row.out), .atom (dCurInSym row.inSym)] ++
      (List.range tbl.kT).map fun i => .atom (dReadSym i (row.wReads.getD i 0))
    let fire := (cond, .atom (dRow row.rowIdx))
    let branch (b : Bool) : List DLGCI :=
      [ (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)), .and (mod.stepEx (.and (.atom dCfg)
              (.and (.atom (dState (row.nextQ b)))
                (.and (.atom (dOut (row.nextOut b))) (.atom dFresh)))))
            (.atom (dInMove (row.inMove b)))) ] ++
      ((List.range tbl.kT).flatMap fun i =>
        [ (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
            .atom (dWriteSym i ((row.wWrites b).getD i 0))),
          (.and (.atom (dRow row.rowIdx)) (.atom (dExec b)),
            .atom (dMove i ((row.wMoves b).getD i 1))) ])
    fire :: branch false ++ branch true

/-- Shared ATM GCIs parameterized by `mod : DLMod`. -/
@[expose] def atmDLGCIs (tbl : ATMTable) (n B : ℕ) (mod : DLMod) : List DLGCI :=
  atmInitGCIs tbl B ++ atmInputGCIs n mod ++ atmReadGuessGCIs tbl ++
  atmTreeGenGCIs tbl B mod ++ atmHeadMatchGCIs tbl B mod ++ atmLeafGCIs tbl B ++
  atmHeadUpdGCIs tbl B mod ++ atmModeGCIs tbl mod ++ atmRowGCIs tbl mod

/-- Satisfaction of all 9 GCI blocks of `atmDLGCIs`, projected for fast proofs. -/
structure ATMGCISat {Δ : Type*} (I : Interpretation Δ) (tbl : ATMTable) (n B : ℕ)
    (mod : DLMod) : Prop where
  init : ∀ g ∈ atmInitGCIs tbl B, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  input : ∀ g ∈ atmInputGCIs n mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  readGuess : ∀ g ∈ atmReadGuessGCIs tbl, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  treeGen : ∀ g ∈ atmTreeGenGCIs tbl B mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  headMatch : ∀ g ∈ atmHeadMatchGCIs tbl B mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  leaf : ∀ g ∈ atmLeafGCIs tbl B, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  headUpd : ∀ g ∈ atmHeadUpdGCIs tbl B mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  mode : ∀ g ∈ atmModeGCIs tbl mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x
  row : ∀ g ∈ atmRowGCIs tbl mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x

theorem ATMGCISat.of_atmDLGCIs {Δ : Type*} {I : Interpretation Δ} {tbl : ATMTable} {n B : ℕ}
    {mod : DLMod}
    (h : ∀ g ∈ atmDLGCIs tbl n B mod, ∀ x : Δ, g.1.eval I x → g.2.eval I x) :
    ATMGCISat I tbl n B mod := by
  unfold atmDLGCIs at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro g hg; apply h g; simp [hg]

/-! ### Abstract Tape Path and Modality Specification -/

/-- Target leaf bit for ATM configuration `c` at `D`-bit binary path `p`. -/
@[expose] def cfgLeafBit {kT : ℕ} {QState : Type} {w : List Bool}
    (c : Cfg kT Bool QState w) (B : ℕ) (p : List Bool) : Bool :=
  let tapeBits := tapeBitsOf kT
  let cell := pathVal (p.take B)
  let tIdx := pathVal ((p.drop B).take tapeBits)
  let slot := p.getD (B + tapeBits) false
  if h : tIdx < kT then
    symBit (optBoolIdx (c.workTapes ⟨tIdx, h⟩ ((cell : ℤ) - (2 ^ (B - 1) : ℕ)))) slot
  else false

/-- A path of length `d` in the binary tape tree starting from configuration node `u` and ending at
`x`, following `TreeStep` along `bits : List Bool`. -/
inductive TapePath {Δ : Type*} (TreeStep : ℕ → Δ → Δ → Prop)
    (I : Interpretation Δ) : ℕ → Δ → List Bool → Δ → Prop
  | nil (u : Δ) : TapePath TreeStep I 0 u [] u
  | snoc {d : ℕ} {u x y : Δ} {p : List Bool} {b : Bool} :
      TapePath TreeStep I d u p x →
      TreeStep d x y →
      (I.interp (conceptPred (dAddrBit d)) [y] ↔ b = true) →
      TapePath TreeStep I (d + 1) u (p ++ [b]) y

theorem TapePath.length_eq {Δ : Type*} {TreeStep : ℕ → Δ → Δ → Prop} {I : Interpretation Δ}
    {d : ℕ} {u x : Δ} {p : List Bool} (h : TapePath TreeStep I d u p x) :
    p.length = d := by
  induction h with
  | nil => rfl
  | snoc _ _ _ ih => simp [ih]

/-- Specification linking `DLMod` to concrete relations `CfgStep` and `TreeStep` in `I`. -/
structure DLModSpec {Δ : Type*} (I : Interpretation Δ) (mod : DLMod)
    (CfgStep : Δ → Δ → Prop) (TreeStep : ℕ → Δ → Δ → Prop) : Prop where
  treeEx_iff : ∀ d C x, (mod.treeEx d C).eval I x ↔ ∃ y, TreeStep d x y ∧ C.eval I y
  treeAll_iff : ∀ d C x, (mod.treeAll d C).eval I x ↔ ∀ y, TreeStep d x y → C.eval I y
  stepEx_iff : ∀ C u, I.interp (conceptPred dCfg) [u] →
    ((mod.stepEx C).eval I u ↔ ∃ v, CfgStep u v ∧ C.eval I v)
  stepAll_iff : ∀ C u, I.interp (conceptPred dCfg) [u] →
    ((mod.stepAll C).eval I u ↔ ∀ v, CfgStep u v → C.eval I v)

/-! ### Well-Formedness and Size Helpers for `DLConcept` and `atmDLGCIs` -/

theorem DLConcept.usesConcepts_mono {cs₁ cs₂ : List ℕ} (hsub : ∀ c ∈ cs₁, c ∈ cs₂)
    {C : DLConcept} (h : C.UsesConcepts cs₁) : C.UsesConcepts cs₂ := by
  induction C with
  | top | bot => trivial
  | atom c => exact hsub c h
  | neg C ih => exact ih h
  | and C D ihC ihD => exact ⟨ihC h.1, ihD h.2⟩
  | or C D ihC ihD => exact ⟨ihC h.1, ihD h.2⟩
  | existsR _ C ih => exact ih h
  | forallR _ C ih => exact ih h

theorem DLConcept.usesRoles_mono {rs₁ rs₂ : List ℕ} (hsub : ∀ r ∈ rs₁, r ∈ rs₂)
    {C : DLConcept} (h : C.UsesRoles rs₁) : C.UsesRoles rs₂ := by
  induction C with
  | top | bot | atom _ => trivial
  | neg C ih => exact ih h
  | and C D ihC ihD => exact ⟨ihC h.1, ihD h.2⟩
  | or C D ihC ihD => exact ⟨ihC h.1, ihD h.2⟩
  | existsR r C ih => exact ⟨hsub r h.1, ih h.2⟩
  | forallR r C ih => exact ⟨hsub r h.1, ih h.2⟩

theorem DLConcept.astSize_bigAnd_le {cs : List DLConcept} {k : ℕ}
    (h : ∀ C ∈ cs, C.astSize ≤ k) :
    (DLConcept.bigAnd cs).astSize ≤ cs.length * (k + 1) + 1 := by
  induction cs with
  | nil => simp [DLConcept.bigAnd, DLConcept.astSize]
  | cons C rest ih =>
    have hC := h C List.mem_cons_self
    have hR := ih fun D hD => h D (List.mem_cons_of_mem _ hD)
    simp only [DLConcept.bigAnd, DLConcept.astSize, List.length_cons]
    nlinarith

theorem DLConcept.astSize_bigOr_le {cs : List DLConcept} {k : ℕ}
    (h : ∀ C ∈ cs, C.astSize ≤ k) :
    (DLConcept.bigOr cs).astSize ≤ cs.length * (k + 1) + 1 := by
  induction cs with
  | nil => simp [DLConcept.bigOr, DLConcept.astSize]
  | cons C rest ih =>
    have hC := h C List.mem_cons_self
    have hR := ih fun D hD => h D (List.mem_cons_of_mem _ hD)
    simp only [DLConcept.bigOr, DLConcept.astSize, List.length_cons]
    nlinarith

theorem DLConcept.maxId_bigAnd_le {cs : List DLConcept} {M : ℕ}
    (h : ∀ C ∈ cs, C.maxId ≤ M) : (DLConcept.bigAnd cs).maxId ≤ M := by
  induction cs with
  | nil => simp [DLConcept.bigAnd, DLConcept.maxId]
  | cons C rest ih =>
    simp only [DLConcept.bigAnd, DLConcept.maxId, Nat.max_le]
    exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem _ hD)⟩

theorem DLConcept.maxId_bigOr_le {cs : List DLConcept} {M : ℕ}
    (h : ∀ C ∈ cs, C.maxId ≤ M) : (DLConcept.bigOr cs).maxId ≤ M := by
  induction cs with
  | nil => simp [DLConcept.bigOr, DLConcept.maxId]
  | cons C rest ih =>
    simp only [DLConcept.bigOr, DLConcept.maxId, Nat.max_le]
    exact ⟨h C List.mem_cons_self, ih fun D hD => h D (List.mem_cons_of_mem _ hD)⟩

theorem DLConcept.usesConcepts_dlBitLit {cs : List ℕ} {c : ℕ} {b : Bool} (hc : c ∈ cs) :
    (dlBitLit c b).UsesConcepts cs := by
  cases b <;> simpa [dlBitLit, DLConcept.UsesConcepts] using hc

theorem DLConcept.usesRoles_dlBitLit {rs : List ℕ} (c : ℕ) (b : Bool) :
    (dlBitLit c b).UsesRoles rs := by
  cases b <;> simp [dlBitLit, DLConcept.UsesRoles]

theorem DLConcept.astSize_dlBitLit_le (c : ℕ) (b : Bool) : (dlBitLit c b).astSize ≤ 2 := by
  cases b <;> simp [dlBitLit, DLConcept.astSize]

theorem DLConcept.maxId_dlBitLit (c : ℕ) (b : Bool) : (dlBitLit c b).maxId = c := by
  cases b <;> simp [dlBitLit, DLConcept.maxId]

end Papers.arxiv_2203_09361

