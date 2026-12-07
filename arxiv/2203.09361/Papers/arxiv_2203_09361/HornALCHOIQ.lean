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

public import Papers.arxiv_2203_09361.Preliminaries
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Horn-ALCHOIQ Syntax, Semantics, Saturation, and Canonical Model

This module formalizes normal-form Horn-$\mathcal{ALCHOIQ}$ TBoxes (Appendix A of Borgwardt et al.,
`arXiv:2203.09361`, axioms (i)–(vii) + inverse roles), together with the semantic saturation
`SatFact`, the 3-colored canonical model `COElem` / `RoleTr`, and the query filtration `Filtration`.

Soundness is proved in `HornALCHOIQSound`, completeness (via forest unravelling) is proved in
`HornALCHOIQComplete`, and the polynomial-size bit-vector Datalog¬ rewriting (**Theorem 2**) is
proved in `HornALCHOIQRewriting`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Normal-Form Horn-ALCHOIQ Syntax and FO Semantics -/

/-- Canonical irreflexive involution `r ↦ r⁻` on role identifiers (`appendix.tex:33`). -/
@[expose]
def invRole (r : ℕ) : ℕ :=
  if r % 2 = 0 then r + 1 else r - 1

theorem invRole_invRole (r : ℕ) : invRole (invRole r) = r := by
  unfold invRole
  split_ifs <;> omega

theorem invRole_ne (r : ℕ) : invRole r ≠ r := by
  unfold invRole
  split_ifs <;> omega

/-- Normal-form Horn-$\mathcal{ALCHOIQ}$ TBox axioms (`appendix.tex:9-17`). -/
inductive HornALCHOIQAxiom where
  /-- (i) `C₁ ⊓ ... ⊓ C_n ⊑ D` (with `rhs = none` denoting `⊥`, `lhs = []` denoting `⊤`). -/
  | conj (lhs : List ℕ) (rhs : Option ℕ)
  /-- (ii) `C ⊑ ∃ r. D`. -/
  | exR (c r d : ℕ)
  /-- (iii) `∃ r. C ⊑ D`. -/
  | exL (r c d : ℕ)
  /-- (iv) `C ⊑ ≤ 1 r. D`. -/
  | func (c r d : ℕ)
  /-- (v) `C ⊑ {a}`. -/
  | nomR (c a : ℕ)
  /-- (vi) `r ⊑ s`. -/
  | roleSub (r s : ℕ)
  /-- (vii) `{a} ⊑ C`. -/
  | nomL (a c : ℕ)
  deriving DecidableEq, Repr

/-- First-order translation of a normal-form Horn-$\mathcal{ALCHOIQ}$ axiom
(`appendix.tex:22-30`). -/
@[expose]
def HornALCHOIQAxiom.toFO : HornALCHOIQAxiom → FOFormula
  | .conj lhs (some d) =>
      .all 0 (.imp (.bigAnd (lhs.map fun c => .atom ⟨conceptPred c, [.var 0]⟩))
        (.atom ⟨conceptPred d, [.var 0]⟩))
  | .conj lhs none =>
      .all 0 (.imp (.bigAnd (lhs.map fun c => .atom ⟨conceptPred c, [.var 0]⟩)) .bot)
  | .exR c r d =>
      .all 0 (.imp (.atom ⟨conceptPred c, [.var 0]⟩)
        (.ex 1 (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
          (.atom ⟨conceptPred d, [.var 1]⟩))))
  | .exL r c d =>
      .all 0 (.all 1 (.imp
        (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩) (.atom ⟨conceptPred c, [.var 1]⟩))
        (.atom ⟨conceptPred d, [.var 0]⟩)))
  | .func c r d =>
      .all 0 (.all 1 (.all 2 (.imp
        (.and (.atom ⟨conceptPred c, [.var 0]⟩)
          (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
            (.and (.atom ⟨conceptPred d, [.var 1]⟩)
              (.and (.atom ⟨rolePred r, [.var 0, .var 2]⟩)
                (.atom ⟨conceptPred d, [.var 2]⟩)))))
        (.eq (.var 1) (.var 2)))))
  | .nomR c a =>
      .all 0 (.imp (.atom ⟨conceptPred c, [.var 0]⟩) (.eq (.var 0) (.const a)))
  | .roleSub r s =>
      .all 0 (.all 1 (.imp (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
        (.atom ⟨rolePred s, [.var 0, .var 1]⟩)))
  | .nomL a c =>
      .atom ⟨conceptPred c, [.const a]⟩

/-- Inverse-role sentence `∀ x, y. r(x, y) → r⁻(y, x)`. -/
@[expose]
def invRoleFO (r : ℕ) : FOFormula :=
  .all 0 (.all 1 (.imp (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
    (.atom ⟨rolePred (invRole r), [.var 1, .var 0]⟩)))

/-- A normal-form Horn-$\mathcal{ALCHOIQ}$ TBox with explicit finite concept/role/individual
signature. -/
structure HornALCHOIQTBox where
  /-- Concept names in the TBox signature. -/
  concepts : List ℕ
  /-- Role names in the TBox signature (closed under `invRole`). -/
  roles : List ℕ
  /-- Individual names occurring in the TBox. -/
  inds : List ℕ
  /-- Normal-form Horn-$\mathcal{ALCHOIQ}$ axioms. -/
  axioms : List HornALCHOIQAxiom
  deriving DecidableEq, Repr

/-- Well-formedness of a `HornALCHOIQTBox`: duplicate-free concept/role lists, closure of roles
under `invRole`, and every symbol mentioned in `axioms` belongs to the signature. -/
@[expose]
def HornALCHOIQTBox.WellFormed (T : HornALCHOIQTBox) : Prop :=
  T.concepts.Nodup ∧
  T.roles.Nodup ∧
  (∀ r ∈ T.roles, invRole r ∈ T.roles) ∧
  ∀ ax ∈ T.axioms, match ax with
    | .conj lhs (some d) => (∀ c ∈ lhs, c ∈ T.concepts) ∧ d ∈ T.concepts
    | .conj lhs none => ∀ c ∈ lhs, c ∈ T.concepts
    | .exR c r d => c ∈ T.concepts ∧ r ∈ T.roles ∧ d ∈ T.concepts
    | .exL r c d => r ∈ T.roles ∧ c ∈ T.concepts ∧ d ∈ T.concepts
    | .func c r d => c ∈ T.concepts ∧ r ∈ T.roles ∧ d ∈ T.concepts
    | .nomR c a => c ∈ T.concepts ∧ a ∈ T.inds
    | .roleSub r s => r ∈ T.roles ∧ s ∈ T.roles
    | .nomL a c => a ∈ T.inds ∧ c ∈ T.concepts

/-- First-order `TBox` corresponding to a `HornALCHOIQTBox`. -/
@[expose]
def HornALCHOIQTBox.toTBox (T : HornALCHOIQTBox) : TBox :=
  T.axioms.map HornALCHOIQAxiom.toFO ++ T.roles.map invRoleFO

/-- A CQ atom is over the signature of `T`. -/
@[expose]
def CQAtom.OverSig (T : HornALCHOIQTBox) : CQAtom → Prop
  | .top _ | .bot _ => True
  | .concept c _ => c ∈ T.concepts
  | .role r _ _ => r ∈ T.roles

/-- A CQ is over the signature of `T`. -/
@[expose]
def CQ.OverSig (T : HornALCHOIQTBox) (cq : CQ) : Prop :=
  ∀ a ∈ cq.atoms, a.OverSig T

/-- A UCQ is over the signature of `T`. -/
@[expose]
def UCQ.OverSig (T : HornALCHOIQTBox) (uq : UCQ) : Prop :=
  ∀ cq ∈ uq, cq.OverSig T

/-! ### Semantic Characterization of `HornALCHOIQTBox.toTBox` -/

theorem evalOW_bigAnd {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (fs : List FOFormula) :
    (FOFormula.bigAnd fs).evalOW I ν ↔ ∀ φ ∈ fs, φ.evalOW I ν := by
  induction fs with
  | nil =>
    exact (by simp [FOFormula.bigAnd_def, FOFormula.evalOW_eq1] :
      (FOFormula.bigAnd []).evalOW I ν ↔ ∀ φ ∈ ([] : List FOFormula), φ.evalOW I ν)
  | cons hd tl ih =>
    simp only [FOFormula.bigAnd_def, List.foldr_cons, FOFormula.evalOW_eq6, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ => ih
theorem evalOW_imp {Δ : Type*} (I : Interpretation Δ) (ν : ℕ → Δ) (φ ψ : FOFormula) :
    (FOFormula.imp φ ψ).evalOW I ν ↔ (φ.evalOW I ν → ψ.evalOW I ν) :=
  (by
    simp only [FOFormula.imp_def, FOFormula.evalOW_eq5, FOFormula.evalOW_eq7]
    tauto : (FOFormula.imp φ ψ).evalOW I ν ↔ (φ.evalOW I ν → ψ.evalOW I ν))

/-- Direct semantic characterization of `I.satisfiesTBox T.toTBox`. -/
theorem satisfies_hornALCHOIQ_iff {Δ : Type*} [Nonempty Δ] (I : Interpretation Δ)
    (T : HornALCHOIQTBox) :
    I.satisfiesTBox T.toTBox ↔
      (∀ r ∈ T.roles, ∀ x y : Δ,
        I.interp (rolePred r) [x, y] → I.interp (rolePred (invRole r)) [y, x]) ∧
      (∀ ax ∈ T.axioms, match ax with
        | .conj lhs (some d) => ∀ x : Δ, (∀ c ∈ lhs, I.interp (conceptPred c) [x]) →
            I.interp (conceptPred d) [x]
        | .conj lhs none => ∀ x : Δ, ¬ (∀ c ∈ lhs, I.interp (conceptPred c) [x])
        | .exR c r d => ∀ x : Δ, I.interp (conceptPred c) [x] →
            ∃ y : Δ, I.interp (rolePred r) [x, y] ∧ I.interp (conceptPred d) [y]
        | .exL r c d => ∀ x y : Δ, I.interp (rolePred r) [x, y] →
            I.interp (conceptPred c) [y] → I.interp (conceptPred d) [x]
        | .func c r d => ∀ x y z : Δ, I.interp (conceptPred c) [x] →
            I.interp (rolePred r) [x, y] → I.interp (conceptPred d) [y] →
            I.interp (rolePred r) [x, z] → I.interp (conceptPred d) [z] → y = z
        | .nomR c a => ∀ x : Δ, I.interp (conceptPred c) [x] → x = I.const a
        | .roleSub r s => ∀ x y : Δ, I.interp (rolePred r) [x, y] →
            I.interp (rolePred s) [x, y]
        | .nomL a c => I.interp (conceptPred c) [I.const a]) := by
  obtain ⟨d0⟩ := ‹Nonempty Δ›
  dsimp only [Interpretation.satisfiesTBox_def, HornALCHOIQTBox.toTBox]
  simp only [List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun r hr x y hxy => ?_, fun ax hax => ?_⟩
    · have h1 := h (invRoleFO r) (Or.inr ⟨r, hr, rfl⟩) (fun _ => d0)
      simp only [invRoleFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1,
        List.map_cons,
        List.map_nil, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at h1
      exact h1 x y hxy
    · have h1 := h ax.toFO (Or.inl ⟨ax, hax, rfl⟩) (fun _ => d0)
      cases ax with
      | conj lhs rhs =>
        cases rhs with
        | none =>
          intro x hx
          simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq2, FOFormula.evalOW_eq9, evalOW_imp,
            evalOW_bigAnd, List.mem_map] at h1
          exact h1 x (fun φ hφ => by
            obtain ⟨c, hc, rfl⟩ := hφ
            simpa only [FOFormula.evalOW_eq1, FOFormula.evalOW_eq2, FOFormula.evalOW_eq3,
              FOFormula.evalOW_eq4, FOFormula.evalOW_eq5, FOFormula.evalOW_eq6,
              FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, Term.evalOW_eq1,
              Term.evalOW_eq2, List.map_cons, List.map_nil, Function.update_self] using hx c hc)
        | some d =>
          intro x hx
          simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq9, evalOW_imp,
            evalOW_bigAnd, List.mem_map, Term.evalOW_eq1, List.map_cons, List.map_nil,
              Function.update_self] at h1
          exact h1 x (fun φ hφ => by
            obtain ⟨c, hc, rfl⟩ := hφ
            simpa only [FOFormula.evalOW_eq1, FOFormula.evalOW_eq2, FOFormula.evalOW_eq3,
              FOFormula.evalOW_eq4, FOFormula.evalOW_eq5, FOFormula.evalOW_eq6,
              FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, Term.evalOW_eq1,
              Term.evalOW_eq2, List.map_cons, List.map_nil, Function.update_self] using hx c hc)
      | exR c r d =>
        intro x hx
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1,
          List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at h1
        exact h1 x hx
      | exL r c d =>
        intro x y hxy hy
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1,
          List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at h1
        exact h1 x y ⟨hxy, hy⟩
      | func c r d =>
        intro x y z hx hxy hy hxz hz
        simp only [HornALCHOIQAxiom.toFO,
          FOFormula.evalOW_eq3, FOFormula.evalOW_eq4, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1,
          List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at h1
        exact h1 x y z ⟨hx, hxy, hy, hxz, hz⟩
      | nomR c a =>
        intro x hx
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq4,
          FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1, Term.evalOW_eq2,
          List.map_cons, List.map_nil, Function.update_self] at h1
        exact h1 x hx
      | roleSub r s =>
        intro x y hxy
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq9, evalOW_imp,
          Term.evalOW_eq1, List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at h1
        exact h1 x y hxy
      | nomL a c =>
        simpa only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq1, FOFormula.evalOW_eq2,
          FOFormula.evalOW_eq3, FOFormula.evalOW_eq4, FOFormula.evalOW_eq5, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, Term.evalOW_eq1,
          Term.evalOW_eq2, List.map_cons, List.map_nil] using h1
  · rintro ⟨hinv, hax⟩ φ hφ ν
    rcases hφ with ⟨ax, haxm, rfl⟩ | ⟨r, hr, rfl⟩
    · have ha := hax ax haxm
      cases ax with
      | conj lhs rhs =>
        cases rhs with
        | none =>
          simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq2, FOFormula.evalOW_eq9, evalOW_imp,
            evalOW_bigAnd, List.mem_map]
          intro x hx
          exact ha x fun c hc => by
            simpa only [FOFormula.evalOW_eq1, FOFormula.evalOW_eq2, FOFormula.evalOW_eq3,
              FOFormula.evalOW_eq4, FOFormula.evalOW_eq5, FOFormula.evalOW_eq6,
              FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, Term.evalOW_eq1,
              Term.evalOW_eq2, List.map_cons, List.map_nil,
              Function.update_self] using hx _ ⟨c, hc, rfl⟩
        | some d =>
          simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq9, evalOW_imp,
            evalOW_bigAnd, List.mem_map, Term.evalOW_eq1, List.map_cons, List.map_nil,
              Function.update_self]
          intro x hx
          exact ha x fun c hc => by
            simpa only [FOFormula.evalOW_eq1, FOFormula.evalOW_eq2, FOFormula.evalOW_eq3,
              FOFormula.evalOW_eq4, FOFormula.evalOW_eq5, FOFormula.evalOW_eq6,
              FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, Term.evalOW_eq1,
              Term.evalOW_eq2, List.map_cons, List.map_nil,
              Function.update_self] using hx _ ⟨c, hc, rfl⟩
      | exR c r d =>
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1,
          List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        exact ha
      | exL r c d =>
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq9, evalOW_imp,
          Term.evalOW_eq1, List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        intro x y ⟨hxy, hy⟩; exact ha x y hxy hy
      | func c r d =>
        simp only [HornALCHOIQAxiom.toFO,
          FOFormula.evalOW_eq3, FOFormula.evalOW_eq4, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq9, evalOW_imp,
          Term.evalOW_eq1, List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
        intro x y z ⟨hx, hxy, hy, hxz, hz⟩; exact ha x y z hx hxy hy hxz hz
      | nomR c a =>
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq4,
          FOFormula.evalOW_eq9, evalOW_imp,
          Term.evalOW_eq1, Term.evalOW_eq2, List.map_cons, List.map_nil, Function.update_self]
        exact ha
      | roleSub r s =>
        simp only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq9, evalOW_imp,
          Term.evalOW_eq1, List.map_cons, List.map_nil, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
        exact ha
      | nomL a c =>
        simpa only [HornALCHOIQAxiom.toFO, FOFormula.evalOW_eq1, FOFormula.evalOW_eq2,
          FOFormula.evalOW_eq3, FOFormula.evalOW_eq4, FOFormula.evalOW_eq5, FOFormula.evalOW_eq6,
          FOFormula.evalOW_eq7, FOFormula.evalOW_eq8, FOFormula.evalOW_eq9, Term.evalOW_eq1,
          Term.evalOW_eq2, List.map_cons, List.map_nil] using ha
    · simp only [invRoleFO, FOFormula.evalOW_eq3, FOFormula.evalOW_eq9, evalOW_imp, Term.evalOW_eq1,
        List.map_cons,
        List.map_nil, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      exact hinv r hr

/-! ### Indexed Signature Helpers and Role-Hierarchy Closure -/

/-- Index lookup in `T.concepts`. -/
@[expose]
def HornALCHOIQTBox.cIdx (T : HornALCHOIQTBox) (c : ℕ) : Option (Fin T.concepts.length) :=
  T.concepts.finIdxOf? c

/-- Index lookup in `T.roles`. -/
@[expose]
def HornALCHOIQTBox.rIdx (T : HornALCHOIQTBox) (r : ℕ) : Option (Fin T.roles.length) :=
  T.roles.finIdxOf? r

/-- Inverse role index on `Fin T.roles.length` (returns `j` if `invRole` is out of signature,
though well-formedness guarantees closure under `invRole`). -/
@[expose]
def HornALCHOIQTBox.invFin (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    Fin T.roles.length :=
  (T.rIdx (invRole (T.roles.get j))).getD j
theorem HornALCHOIQTBox.get_cIdx {T : HornALCHOIQTBox} {c : ℕ} {i : Fin T.concepts.length}
    (h : T.cIdx c = some i) : T.concepts.get i = c := by
  have := List.finIdxOf?_eq_some_iff.mp h
  exact this.1
theorem HornALCHOIQTBox.cIdx_get {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (i : Fin T.concepts.length) : T.cIdx (T.concepts.get i) = some i := by
  rw [HornALCHOIQTBox.cIdx, List.finIdxOf?_eq_some_iff]
  refine ⟨rfl, fun j hj => ?_⟩
  intro heq
  have := hwf.1.get_inj_iff.mp heq
  exact absurd this (Fin.ne_of_lt hj)
theorem HornALCHOIQTBox.get_rIdx {T : HornALCHOIQTBox} {r : ℕ} {j : Fin T.roles.length}
    (h : T.rIdx r = some j) : T.roles.get j = r :=
  (List.finIdxOf?_eq_some_iff.mp h).1
theorem HornALCHOIQTBox.rIdx_get {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (j : Fin T.roles.length) : T.rIdx (T.roles.get j) = some j := by
  rw [HornALCHOIQTBox.rIdx, List.finIdxOf?_eq_some_iff]
  refine ⟨rfl, fun k hk heq => absurd (hwf.2.1.get_inj_iff.mp heq) (Fin.ne_of_lt hk)⟩
theorem HornALCHOIQTBox.cIdx_some_of_mem {T : HornALCHOIQTBox} {c : ℕ} (hc : c ∈ T.concepts) :
    ∃ i, T.cIdx c = some i := by
  cases h : T.cIdx c with
  | none =>
    unfold HornALCHOIQTBox.cIdx at h
    exact False.elim ((List.finIdxOf?_eq_none_iff.mp h) hc)
  | some i => exact ⟨i, rfl⟩
theorem HornALCHOIQTBox.rIdx_some_of_mem {T : HornALCHOIQTBox} {r : ℕ} (hr : r ∈ T.roles) :
    ∃ j, T.rIdx r = some j := by
  cases h : T.rIdx r with
  | none =>
    unfold HornALCHOIQTBox.rIdx at h
    exact False.elim ((List.finIdxOf?_eq_none_iff.mp h) hr)
  | some j => exact ⟨j, rfl⟩
theorem HornALCHOIQTBox.get_invFin {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (j : Fin T.roles.length) :
    T.roles.get (T.invFin j) = invRole (T.roles.get j) := by
  have hmem : invRole (T.roles.get j) ∈ T.roles := hwf.2.2.1 _ (List.get_mem _ _)
  obtain ⟨k, hk⟩ := T.rIdx_some_of_mem hmem
  unfold HornALCHOIQTBox.invFin
  rw [hk, Option.getD_some]
  exact T.get_rIdx hk
theorem HornALCHOIQTBox.invFin_invFin {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (j : Fin T.roles.length) : T.invFin (T.invFin j) = j := by
  apply hwf.2.1.get_inj_iff.mp
  rw [T.get_invFin hwf, T.get_invFin hwf, invRole_invRole]
theorem HornALCHOIQTBox.invFin_ne {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (j : Fin T.roles.length) : T.invFin j ≠ j := by
  intro h
  have := congrArg (T.roles.get) h
  rw [T.get_invFin hwf] at this
  exact invRole_ne _ this

/-- Pointwise inverse of a finite set of role indices. -/
@[expose]
def HornALCHOIQTBox.invFinset (T : HornALCHOIQTBox) (R : Finset (Fin T.roles.length)) :
    Finset (Fin T.roles.length) :=
  R.image T.invFin
theorem HornALCHOIQTBox.mem_invFinset {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    {R : Finset (Fin T.roles.length)} {j : Fin T.roles.length} :
    j ∈ T.invFinset R ↔ T.invFin j ∈ R := by
  unfold HornALCHOIQTBox.invFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rwa [T.invFin_invFin hwf]
  · intro hj
    exact ⟨T.invFin j, hj, T.invFin_invFin hwf j⟩
theorem HornALCHOIQTBox.invFinset_invFinset {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (R : Finset (Fin T.roles.length)) :
    T.invFinset (T.invFinset R) = R := by
  ext j
  rw [T.mem_invFinset hwf, T.mem_invFinset hwf, T.invFin_invFin hwf]

/-- One step of super-role closure along `r ⊑ s` and `r⁻ ⊑ s⁻`. -/
@[expose]
def HornALCHOIQTBox.supStep (T : HornALCHOIQTBox) (R : Finset (Fin T.roles.length)) :
    Finset (Fin T.roles.length) :=
  T.axioms.foldr (fun ax acc =>
    match ax with
    | .roleSub r s =>
      match T.rIdx r, T.rIdx s with
      | some jr, some js =>
        let acc1 := if jr ∈ R then insert js acc else acc
        if T.invFin jr ∈ R then insert (T.invFin js) acc1 else acc1
      | _, _ => acc
    | _ => acc) R

/-- Reflexive-transitive closure of super-roles of `j` under `r ⊑ s` and `r⁻ ⊑ s⁻`. -/
@[expose]
def HornALCHOIQTBox.supClosure (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    Finset (Fin T.roles.length) :=
  (HornALCHOIQTBox.supStep T)^[T.roles.length] {j}

private theorem subset_supStep (T : HornALCHOIQTBox) (R : Finset (Fin T.roles.length)) :
    R ⊆ T.supStep R := by
  unfold HornALCHOIQTBox.supStep
  generalize T.axioms = axs
  induction axs with
  | nil => exact Finset.Subset.rfl
  | cons ax tl ih =>
    simp only [List.foldr_cons]
    cases ax with
    | roleSub r s =>
      dsimp only
      cases T.rIdx r with
      | none => exact ih
      | some jr =>
        cases T.rIdx s with
        | none => exact ih
        | some js =>
          dsimp only
          intro x hx
          have h1 := ih hx
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)
          · exact Finset.mem_insert_of_mem h1
          · exact Finset.mem_insert_of_mem h1
          · exact h1
    | _ => exact ih

private theorem supStep_mono (T : HornALCHOIQTBox) {R₁ R₂ : Finset (Fin T.roles.length)}
    (h : R₁ ⊆ R₂) : T.supStep R₁ ⊆ T.supStep R₂ := by
  unfold HornALCHOIQTBox.supStep
  generalize T.axioms = axs
  induction axs with
  | nil => exact h
  | cons ax tl ih =>
    simp only [List.foldr_cons]
    cases ax with
    | roleSub r s =>
      dsimp only
      cases T.rIdx r with
      | none => exact ih
      | some jr =>
        cases T.rIdx s with
        | none => exact ih
        | some js =>
          dsimp only
          intro x hx
          have hsub1 : ∀ {k a : Fin T.roles.length} {A B : Finset (Fin T.roles.length)}, A ⊆ B →
              (if k ∈ R₁ then insert a A else A) ⊆ (if k ∈ R₂ then insert a B else B) := by
            intro k a A B hAB y hy
            by_cases h1 : k ∈ R₁
            · have h2 : k ∈ R₂ := h h1
              simp only [h1, h2, ↓reduceIte] at hy ⊢
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hAB hy')
            · simp only [h1, ↓reduceIte] at hy
              by_cases h2 : k ∈ R₂
              · simp only [h2, ↓reduceIte]
                exact Finset.mem_insert_of_mem (hAB hy)
              · simp only [h2, ↓reduceIte]
                exact hAB hy
          exact hsub1 (hsub1 ih) hx
    | _ => exact ih

private theorem mem_supStep_of_roleSub (T : HornALCHOIQTBox)
    {R : Finset (Fin T.roles.length)} {r s : ℕ} {jr js : Fin T.roles.length}
    (hax : .roleSub r s ∈ T.axioms) (hr : T.rIdx r = some jr) (hs : T.rIdx s = some js) :
    (jr ∈ R → js ∈ T.supStep R) ∧ (T.invFin jr ∈ R → T.invFin js ∈ T.supStep R) := by
  unfold HornALCHOIQTBox.supStep
  generalize T.axioms = axs at hax
  induction axs with
  | nil => cases hax
  | cons ax tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hax with rfl | htl
    · dsimp only
      rw [hr, hs]
      dsimp only
      constructor
      · intro h1
        simp only [h1, ↓reduceIte]
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_self _ _
      · intro h2
        simp only [h2, ↓reduceIte]
        exact Finset.mem_insert_self _ _
    · have ⟨h1, h2⟩ := ih htl
      let stepFn : HornALCHOIQAxiom → Finset (Fin T.roles.length) → Finset (Fin T.roles.length) :=
        fun ax acc => match ax with
          | .roleSub r s => match T.rIdx r, T.rIdx s with
            | some jr, some js =>
              let acc1 := if jr ∈ R then insert js acc else acc
              if T.invFin jr ∈ R then insert (T.invFin js) acc1 else acc1
            | _, _ => acc
          | _ => acc
      have hpres : ∀ {y}, y ∈ tl.foldr stepFn R → y ∈ stepFn ax (tl.foldr stepFn R) := by
        intro y hy
        dsimp only [stepFn]
        cases ax with
        | roleSub r' s' =>
          dsimp only
          cases T.rIdx r' with
          | none => exact hy
          | some jr' =>
            cases T.rIdx s' with
            | none => exact hy
            | some js' =>
              dsimp only
              split_ifs
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy)
              · exact Finset.mem_insert_of_mem hy
              · exact Finset.mem_insert_of_mem hy
              · exact hy
        | _ => exact hy
      exact ⟨fun h => hpres (h1 h), fun h => hpres (h2 h)⟩

private theorem iterate_mono_subset {α : Type*} {f : Finset α → Finset α}
    (hinc : ∀ s, s ⊆ f s) (s : Finset α) : ∀ k, s ⊆ f^[k] s := by
  intro k
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hinc _)

private theorem iterate_fixpoint_of_card {α : Type*} [Fintype α]
    {f : Finset α → Finset α} (hinc : ∀ s, s ⊆ f s) (s : Finset α) :
    f (f^[Fintype.card α] s) = f^[Fintype.card α] s := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card α, (f^[k] s).card + 1 ≤ (f^[k + 1] s).card ∨
      f (f^[Fintype.card α] s) = f^[Fintype.card α] s := by
    intro k hk
    by_cases heq : f^[k + 1] s = f^[k] s
    · right
      have hfix : ∀ m, f^[k + m] s = f^[k] s := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
          simpa only [Function.iterate_succ_apply'] using heq
      have h1 := hfix (Fintype.card α - k)
      rw [Nat.add_sub_cancel' hk] at h1
      rw [h1]
      simpa only [Function.iterate_succ_apply'] using heq
    · left
      have hsub : f^[k] s ⊆ f^[k + 1] s := by
        rw [Function.iterate_succ_apply']; exact hinc _
      have hssub : f^[k] s ⊂ f^[k + 1] s :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩
      exact Finset.card_lt_card hssub
  have hgrow : ∀ k ≤ Fintype.card α, s.card + k ≤ (f^[k] s).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := ih (Nat.le_of_succ_le hk)
      rcases hstrict k (Nat.le_of_succ_le hk) with hlt | heq
      · omega
      · exact False.elim (hne heq)
  have h1 := hgrow (Fintype.card α) le_rfl
  have h2 := Finset.card_le_univ (f^[Fintype.card α] s)
  have h3 := hstrict (Fintype.card α) le_rfl
  rcases h3 with hlt | heq
  · have h4 := Finset.card_le_univ (f^[Fintype.card α + 1] s)
    omega
  · exact hne heq
theorem HornALCHOIQTBox.mem_supClosure_self (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    j ∈ T.supClosure j :=
  iterate_mono_subset (subset_supStep T) {j} T.roles.length (Finset.mem_singleton_self j)
theorem HornALCHOIQTBox.supClosure_closed (T : HornALCHOIQTBox) (j : Fin T.roles.length)
    {r s : ℕ} {jr js : Fin T.roles.length} (hax : .roleSub r s ∈ T.axioms)
    (hr : T.rIdx r = some jr) (hs : T.rIdx s = some js) :
    (jr ∈ T.supClosure j → js ∈ T.supClosure j) ∧
    (T.invFin jr ∈ T.supClosure j → T.invFin js ∈ T.supClosure j) := by
  have hfix : T.supStep (T.supClosure j) = T.supClosure j := by
    have := iterate_fixpoint_of_card (subset_supStep T) ({j} : Finset (Fin T.roles.length))
    unfold HornALCHOIQTBox.supClosure
    simpa only [Fintype.card_fin] using this
  have hmem := mem_supStep_of_roleSub T (R := T.supClosure j) hax hr hs
  rw [hfix] at hmem
  exact hmem
theorem HornALCHOIQTBox.supClosure_sound {Δ : Type*} [Nonempty Δ] (I : Interpretation Δ)
    (T : HornALCHOIQTBox) (hwf : T.WellFormed) (hI : I.satisfiesTBox T.toTBox)
    (j : Fin T.roles.length) {x y : Δ}
    (hxy : I.interp (rolePred (T.roles.get j)) [x, y]) :
    ∀ k ∈ T.supClosure j, I.interp (rolePred (T.roles.get k)) [x, y] := by
  obtain ⟨hinv, hax⟩ := (satisfies_hornALCHOIQ_iff I T).mp hI
  have hstep : ∀ R : Finset (Fin T.roles.length),
      (∀ k ∈ R, I.interp (rolePred (T.roles.get k)) [x, y]) →
      ∀ k ∈ T.supStep R, I.interp (rolePred (T.roles.get k)) [x, y] := by
    intro R hR
    unfold HornALCHOIQTBox.supStep
    let stepFn : HornALCHOIQAxiom → Finset (Fin T.roles.length) → Finset (Fin T.roles.length) :=
      fun ax acc => match ax with
        | .roleSub r s => match T.rIdx r, T.rIdx s with
          | some jr, some js =>
            let acc1 := if jr ∈ R then insert js acc else acc
            if T.invFin jr ∈ R then insert (T.invFin js) acc1 else acc1
          | _, _ => acc
        | _ => acc
    have hfold : ∀ axs : List HornALCHOIQAxiom, (∀ ax ∈ axs, ax ∈ T.axioms) →
        ∀ k ∈ axs.foldr stepFn R, I.interp (rolePred (T.roles.get k)) [x, y] := by
      intro axs haxs
      induction axs with
      | nil => exact hR
      | cons ax tl ih =>
        intro k hk
        simp only [List.foldr_cons] at hk
        have htl := ih fun a ha => haxs a (List.mem_cons_of_mem _ ha)
        cases ax with
        | roleSub r s =>
          dsimp only [stepFn] at hk
          cases hr : T.rIdx r with
          | none => rw [hr] at hk; exact htl k hk
          | some jr =>
            cases hs : T.rIdx s with
            | none => rw [hr, hs] at hk; exact htl k hk
            | some js =>
              rw [hr, hs] at hk
              dsimp only at hk
              have hrs := hax (.roleSub r s) (haxs _ List.mem_cons_self)
              have hgr := T.get_rIdx hr
              have hgs := T.get_rIdx hs
              have h1 : ∀ {z}, z ∈ (if jr ∈ R then insert js (tl.foldr stepFn R)
                  else tl.foldr stepFn R) →
                  I.interp (rolePred (T.roles.get z)) [x, y] := by
                intro z hz
                split_ifs at hz with hjr
                · rcases Finset.mem_insert.mp hz with rfl | hrest
                  · rw [hgs]; exact hrs x y (by rw [← hgr]; exact hR jr hjr)
                  · exact htl z hrest
                · exact htl z hz
              by_cases hinvr : T.invFin jr ∈ R
              · simp only [hinvr, ↓reduceIte] at hk
                rcases Finset.mem_insert.mp hk with rfl | hrest
                · rw [T.get_invFin hwf, hgs]
                  have hrev := hR (T.invFin jr) hinvr
                  rw [T.get_invFin hwf, hgr] at hrev
                  have hyx : I.interp (rolePred r) [y, x] := by
                    have hmemr : invRole r ∈ T.roles :=
                      hwf.2.2.1 r (hgr ▸ List.get_mem _ _)
                    have := hinv (invRole r) hmemr x y hrev
                    rwa [invRole_invRole] at this
                  exact hinv s (hgs ▸ List.get_mem _ _) y x (hrs y x hyx)
                · exact h1 hrest
              · simp only [hinvr, ↓reduceIte] at hk
                exact h1 hk
        | _ => exact htl k hk
    exact hfold T.axioms fun _ h => h
  have hiter : ∀ m, ∀ k ∈ (HornALCHOIQTBox.supStep T)^[m] {j},
      I.interp (rolePred (T.roles.get k)) [x, y] := by
    intro m
    induction m with
    | zero =>
      intro k hk; simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hk
      subst hk; exact hxy
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  exact hiter T.roles.length

/-! ### Semantic Saturation (`SatFact`) -/

/-- A node in the saturation phase: either a named individual `ind a` or an anonymous concept-set
`anon X`. -/
inductive SatNode (m : ℕ) where
  | ind (a : ℕ)
  | anon (X : Finset (Fin m))
  deriving DecidableEq

/-- Indexed queries of the positive saturation phase (`appendix.tex:83-136`). -/
inductive SatQuery (m n : ℕ) where
  | active (u : SatNode m)
  | named (u : SatNode m)
  | eq (u v : SatNode m)
  | concept (i : Fin m) (u : SatNode m)
  | role (j : Fin n) (u v : SatNode m)
  | roles (R : Finset (Fin n)) (u v : SatNode m)
  | bot

/-- Least Herbrand closure of the positive saturation rules for `(T, s)` over object domain `O'`. -/
inductive SatFact (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    SatQuery T.concepts.length T.roles.length → Prop where
  | active_ind {a : ℕ} (ha : a ∈ O') : SatFact T s O' (.active (.ind a))
  | named_ind {a : ℕ} (ha : a ∈ O') : SatFact T s O' (.named (.ind a))
  | abox_concept {c a : ℕ} {i : Fin T.concepts.length}
      (hm : ⟨conceptPred c, [a]⟩ ∈ s) (hi : T.cIdx c = some i) :
      SatFact T s O' (.concept i (.ind a))
  | abox_role {r a b : ℕ} {j : Fin T.roles.length}
      (hm : ⟨rolePred r, [a, b]⟩ ∈ s) (hj : T.rIdx r = some j) :
      SatFact T s O' (.role j (.ind a) (.ind b))
  | role_of_roles {R u v j} (h : SatFact T s O' (.roles R u v)) (hj : j ∈ R) :
      SatFact T s O' (.role j u v)
  | roles_of_role {j u v} (h : SatFact T s O' (.role j u v)) :
      SatFact T s O' (.roles (T.supClosure j) u v)
  | roles_inv_named {R u v} (h : SatFact T s O' (.roles R u v))
      (hn : SatFact T s O' (.named v)) :
      SatFact T s O' (.roles (T.invFinset R) v u)
  | roles_active_r {R u v} (h : SatFact T s O' (.roles R u v)) :
      SatFact T s O' (.active v)
  | anon_mem_concept {j u X i} (h : SatFact T s O' (.role j u (.anon X))) (hi : i ∈ X) :
      SatFact T s O' (.concept i (.anon X))
  | eq_symm {u v} (h : SatFact T s O' (.eq u v)) : SatFact T s O' (.eq v u)
  | eq_trans {u v w} (h1 : SatFact T s O' (.eq u v)) (h2 : SatFact T s O' (.eq v w)) :
      SatFact T s O' (.eq u w)
  | concept_eq {i u v} (hc : SatFact T s O' (.concept i u)) (heq : SatFact T s O' (.eq u v)) :
      SatFact T s O' (.concept i v)
  | named_eq {u v} (hn : SatFact T s O' (.named u)) (heq : SatFact T s O' (.eq u v)) :
      SatFact T s O' (.named v)
  | roles_eq_l {R u v w} (hr : SatFact T s O' (.roles R u v)) (heq : SatFact T s O' (.eq u w)) :
      SatFact T s O' (.roles R w v)
  | roles_eq_r {R u v w} (hr : SatFact T s O' (.roles R u v)) (heq : SatFact T s O' (.eq v w)) :
      SatFact T s O' (.roles R u w)
  | ax_conj_pos {lhs d} {id : Fin T.concepts.length} {u}
      (hax : .conj lhs (some d) ∈ T.axioms) (hd : T.cIdx d = some id)
      (hact : SatFact T s O' (.active u))
      (hlhs : ∀ c ∈ lhs, ∀ ic, T.cIdx c = some ic → SatFact T s O' (.concept ic u)) :
      SatFact T s O' (.concept id u)
  | ax_conj_bot {lhs} {u}
      (hax : .conj lhs none ∈ T.axioms)
      (hact : SatFact T s O' (.active u))
      (hlhs : ∀ c ∈ lhs, ∀ ic, T.cIdx c = some ic → SatFact T s O' (.concept ic u)) :
      SatFact T s O' .bot
  | ax_exR {c r d} {ic id : Fin T.concepts.length} {jr : Fin T.roles.length} {u}
      (hax : .exR c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hu : SatFact T s O' (.concept ic u)) :
      SatFact T s O' (.role jr u (.anon {id}))
  | ax_exL_fwd {r c d} {jr : Fin T.roles.length} {ic id : Fin T.concepts.length} {u v}
      (hax : .exL r c d ∈ T.axioms)
      (hr : T.rIdx r = some jr) (hc : T.cIdx c = some ic) (hd : T.cIdx d = some id)
      (hrel : SatFact T s O' (.role jr u v)) (hv : SatFact T s O' (.concept ic v)) :
      SatFact T s O' (.concept id u)
  | ax_exL_anon {r c d} {jr : Fin T.roles.length} {ic id : Fin T.concepts.length} {R u Y}
      (hax : .exL r c d ∈ T.axioms)
      (hr : T.rIdx r = some jr) (hc : T.cIdx c = some ic) (hd : T.cIdx d = some id)
      (hu : SatFact T s O' (.concept ic u))
      (hrel : SatFact T s O' (.roles R u (.anon Y)))
      (hmem : T.invFin jr ∈ R) :
      SatFact T s O' (.roles R u (.anon (insert id Y)))
  | ax_func_eq {c r d} {ic id : Fin T.concepts.length} {jr : Fin T.roles.length} {x y z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hdy : SatFact T s O' (.concept id y))
      (hyx : SatFact T s O' (.role (T.invFin jr) y x))
      (hcx : SatFact T s O' (.concept ic x))
      (hxz : SatFact T s O' (.role jr x z))
      (hdz : SatFact T s O' (.concept id z))
      (hnz : SatFact T s O' (.named z)) :
      SatFact T s O' (.eq y z)
  | ax_func_merge {c r d} {ic id : Fin T.concepts.length} {jr : Fin T.roles.length} {x R S Y Z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hcx : SatFact T s O' (.concept ic x))
      (hrR : jr ∈ R) (hR : SatFact T s O' (.roles R x (.anon Y)))
      (hdY : SatFact T s O' (.concept id (.anon Y)))
      (hrS : jr ∈ S) (hS : SatFact T s O' (.roles S x (.anon Z)))
      (hdZ : SatFact T s O' (.concept id (.anon Z))) :
      SatFact T s O' (.roles (R ∪ S) x (.anon (Y ∪ Z)))
  | ax_func_pull_concept {c r d} {ic id ie : Fin T.concepts.length} {jr : Fin T.roles.length}
      {x y R S Z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hcx : SatFact T s O' (.concept ic x))
      (hrR : T.invFin jr ∈ R) (hR : SatFact T s O' (.roles R y x))
      (hdy : SatFact T s O' (.concept id y))
      (hrS : jr ∈ S) (hS : SatFact T s O' (.roles S x (.anon Z)))
      (hdZ : SatFact T s O' (.concept id (.anon Z)))
      (heZ : ie ∈ Z) :
      SatFact T s O' (.concept ie y)
  | ax_func_pull_roles {c r d} {ic id : Fin T.concepts.length} {jr : Fin T.roles.length}
      {x y R S Z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hcx : SatFact T s O' (.concept ic x))
      (hrR : T.invFin jr ∈ R) (hR : SatFact T s O' (.roles R y x))
      (hdy : SatFact T s O' (.concept id y))
      (hrS : jr ∈ S) (hS : SatFact T s O' (.roles S x (.anon Z)))
      (hdZ : SatFact T s O' (.concept id (.anon Z))) :
      SatFact T s O' (.roles (R ∪ T.invFinset S) y x)
  | ax_func_named {c r d} {ic id : Fin T.concepts.length} {jr : Fin T.roles.length} {x y}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hdy : SatFact T s O' (.concept id y))
      (hyx : SatFact T s O' (.role (T.invFin jr) y x))
      (hcx : SatFact T s O' (.concept ic x))
      (hnx : SatFact T s O' (.named x)) :
      SatFact T s O' (.named y)
  | ax_func_named_role {c r d} {ic id : Fin T.concepts.length} {jr js : Fin T.roles.length}
      {x y R Z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hcx : SatFact T s O' (.concept ic x))
      (hrR : jr ∈ R) (hR : SatFact T s O' (.roles R x (.anon Z)))
      (hdZ : SatFact T s O' (.concept id (.anon Z)))
      (hxy : SatFact T s O' (.role jr x y))
      (hdy : SatFact T s O' (.concept id y))
      (hny : SatFact T s O' (.named y))
      (hjs : js ∈ R) :
      SatFact T s O' (.role js x y)
  | ax_func_named_concept {c r d} {ic id ie : Fin T.concepts.length} {jr : Fin T.roles.length}
      {x y R Z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hcx : SatFact T s O' (.concept ic x))
      (hrR : jr ∈ R) (hR : SatFact T s O' (.roles R x (.anon Z)))
      (hdZ : SatFact T s O' (.concept id (.anon Z)))
      (hxy : SatFact T s O' (.role jr x y))
      (hdy : SatFact T s O' (.concept id y))
      (hny : SatFact T s O' (.named y))
      (heZ : ie ∈ Z) :
      SatFact T s O' (.concept ie y)
  | ax_func_parent_eq {c r d} {ic id : Fin T.concepts.length} {jr : Fin T.roles.length}
      {R q x z}
      (hax : .func c r d ∈ T.axioms)
      (hc : T.cIdx c = some ic) (hr : T.rIdx r = some jr) (hd : T.cIdx d = some id)
      (hR : SatFact T s O' (.roles R q x))
      (hrR : T.invFin jr ∈ R)
      (hcx : SatFact T s O' (.concept ic x))
      (hdq : SatFact T s O' (.concept id q))
      (hxz : SatFact T s O' (.role jr x z))
      (hdz : SatFact T s O' (.concept id z))
      (hnz : SatFact T s O' (.named z)) :
      SatFact T s O' (.eq q z)
  | ax_nomR {c a} {ic : Fin T.concepts.length} {u}
      (hax : .nomR c a ∈ T.axioms) (hc : T.cIdx c = some ic)
      (hu : SatFact T s O' (.concept ic u)) :
      SatFact T s O' (.eq (.ind a) u)
  | ax_nomL {a c} {ic : Fin T.concepts.length}
      (hax : .nomL a c ∈ T.axioms) (hc : T.cIdx c = some ic) :
      SatFact T s O' (.concept ic (.ind a))

/-! ### Soundness of `SatFact` in Arbitrary Models -/

/-- Element `x ∈ Δ` realizes saturation node `u` in interpretation `I`. -/
@[expose]
def Realizes {Δ : Type*} (T : HornALCHOIQTBox) (I : Interpretation Δ) :
    SatNode T.concepts.length → Δ → Prop
  | .ind a, x => x = I.const a
  | .anon X, x => ∀ i ∈ X, I.interp (conceptPred (T.concepts.get i)) [x]

/-- Semantic invariant preserved by every constructor of `SatFact` in any model `I` of `s ∪ T`. -/
@[expose]
def SatSound {Δ : Type*} (T : HornALCHOIQTBox) (I : Interpretation Δ) :
    SatQuery T.concepts.length T.roles.length → Prop
  | .active u => ∃ x, Realizes T I u x
  | .named u => ∃ x0, ∀ x, Realizes T I u x ↔ x = x0
  | .eq u v => ∃ x0, (∀ x, Realizes T I u x ↔ x = x0) ∧ (∀ y, Realizes T I v y ↔ y = x0)
  | .concept i u => (∃ x, Realizes T I u x) ∧
      ∀ x, Realizes T I u x → I.interp (conceptPred (T.concepts.get i)) [x]
  | .role j u v => (∃ x, Realizes T I u x) ∧
      ∀ x, Realizes T I u x → ∃ y, Realizes T I v y ∧ I.interp (rolePred (T.roles.get j)) [x, y]
  | .roles R u v => (∃ x, Realizes T I u x) ∧
      ∀ x, Realizes T I u x →
        ∃ y, Realizes T I v y ∧ ∀ j ∈ R, I.interp (rolePred (T.roles.get j)) [x, y]
  | .bot => False

/-- Every fact derived in `SatFact T s O'` is sound in every first-order model `I` of `s ∪ T`. -/
theorem satFact_sound {Δ : Type*} [Nonempty Δ] (T : HornALCHOIQTBox) (hwf : T.WellFormed)
    (s : State) (O' : Finset ℕ) (I : Interpretation Δ)
    (hs : I.satisfiesState s) (hT : I.satisfiesTBox T.toTBox)
    {q : SatQuery T.concepts.length T.roles.length} (hq : SatFact T s O' q) :
    SatSound T I q := by
  obtain ⟨hinv, hax⟩ := (satisfies_hornALCHOIQ_iff I T).mp hT
  have hinv_fin : ∀ (j : Fin T.roles.length) (x y : Δ), I.interp (rolePred (T.roles.get j)) [x, y] →
      I.interp (rolePred (T.roles.get (T.invFin j))) [y, x] := by
    intro j x y hxy
    rw [T.get_invFin hwf]
    exact hinv _ (List.get_mem _ _) x y hxy
  induction hq with
  | active_ind _ => exact ⟨I.const _, rfl⟩
  | named_ind _ => exact ⟨I.const _, fun _ => Iff.rfl⟩
  | abox_concept hm hi =>
    refine ⟨⟨I.const _, rfl⟩, fun x hx => ?_⟩
    rw [Realizes] at hx; subst hx
    rw [T.get_cIdx hi]
    exact hs _ hm
  | abox_role hm hj =>
    refine ⟨⟨I.const _, rfl⟩, fun x hx => ?_⟩
    rw [Realizes] at hx; subst hx
    refine ⟨I.const _, rfl, ?_⟩
    rw [T.get_rIdx hj]
    exact hs _ hm
  | role_of_roles _ hj ih =>
    exact ⟨ih.1, fun x hx => by
      obtain ⟨y, hy, hR⟩ := ih.2 x hx; exact ⟨y, hy, hR _ hj⟩⟩
  | roles_of_role _ ih =>
    exact ⟨ih.1, fun x hx => by
      obtain ⟨y, hy, hr⟩ := ih.2 x hx
      exact ⟨y, hy, T.supClosure_sound I hwf hT _ hr⟩⟩
  | roles_inv_named _ _ ihR ihn =>
    obtain ⟨y0, hy0⟩ := ihn
    obtain ⟨x0, hx0⟩ := ihR.1
    obtain ⟨y1, hy1, hRxy⟩ := ihR.2 x0 hx0
    have hy1_eq : y1 = y0 := (hy0 y1).mp hy1
    subst y1
    refine ⟨⟨y0, (hy0 y0).mpr rfl⟩, fun y hy => ?_⟩
    have hy_eq : y = y0 := (hy0 y).mp hy
    subst y
    refine ⟨x0, hx0, fun j hj => ?_⟩
    have hj' := (T.mem_invFinset hwf).mp hj
    have h1 := hinv_fin (T.invFin j) x0 y0 (hRxy _ hj')
    rwa [T.invFin_invFin hwf] at h1
  | roles_active_r _ ih =>
    obtain ⟨x, hx⟩ := ih.1
    obtain ⟨y, hy, _⟩ := ih.2 x hx
    exact ⟨y, hy⟩
  | anon_mem_concept _ hi ih =>
    obtain ⟨x, hx⟩ := ih.1
    obtain ⟨y, hy, _⟩ := ih.2 x hx
    exact ⟨⟨y, hy⟩, fun z hz => hz _ hi⟩
  | eq_symm _ ih =>
    obtain ⟨x0, h1, h2⟩ := ih; exact ⟨x0, h2, h1⟩
  | eq_trans _ _ ih1 ih2 =>
    obtain ⟨x0, hu, hv⟩ := ih1
    obtain ⟨x1, hv', hw⟩ := ih2
    have hx : x0 = x1 := (hv' x0).mp ((hv x0).mpr rfl)
    subst hx
    exact ⟨x0, hu, hw⟩
  | concept_eq _ _ ihc iheq =>
    obtain ⟨x0, hu, hv⟩ := iheq
    exact ⟨⟨x0, (hv x0).mpr rfl⟩, fun y hy => ihc.2 y ((hu y).mpr ((hv y).mp hy))⟩
  | named_eq _ _ _ iheq =>
    obtain ⟨x0, _, hv⟩ := iheq; exact ⟨x0, hv⟩
  | roles_eq_l _ _ ihr iheq =>
    obtain ⟨x0, hu, hw⟩ := iheq
    exact ⟨⟨x0, (hw x0).mpr rfl⟩, fun z hz => ihr.2 z ((hu z).mpr ((hw z).mp hz))⟩
  | roles_eq_r _ _ ihr iheq =>
    obtain ⟨x0, hv, hw⟩ := iheq
    exact ⟨ihr.1, fun x hx => by
      obtain ⟨y, hy, hR⟩ := ihr.2 x hx
      exact ⟨y, (hw y).mpr ((hv y).mp hy), hR⟩⟩
  | ax_conj_pos haxm hd _ _ ihact ihlhs =>
    have ha := hax _ haxm
    refine ⟨ihact, fun x hx => ?_⟩
    rw [T.get_cIdx hd]
    apply ha x
    intro c hc
    have hcmem : c ∈ T.concepts := (hwf.2.2.2 _ haxm).1 c hc
    obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem hcmem
    rw [← T.get_cIdx hic]
    exact (ihlhs c hc ic hic).2 x hx
  | ax_conj_bot haxm _ _ ihact ihlhs =>
    have ha := hax _ haxm
    obtain ⟨x, hx⟩ := ihact
    apply ha x
    intro c hc
    have hcmem : c ∈ T.concepts := hwf.2.2.2 _ haxm c hc
    obtain ⟨ic, hic⟩ := T.cIdx_some_of_mem hcmem
    rw [← T.get_cIdx hic]
    exact (ihlhs c hc ic hic).2 x hx
  | ax_exR haxm hc hr hd _ ih =>
    have ha := hax _ haxm
    refine ⟨ih.1, fun x hx => ?_⟩
    have hcx := ih.2 x hx
    rw [T.get_cIdx hc] at hcx
    obtain ⟨y, hxy, hdy⟩ := ha x hcx
    refine ⟨y, fun i hi => ?_, by rw [T.get_rIdx hr]; exact hxy⟩
    simp only [Finset.mem_singleton] at hi; subst hi
    rw [T.get_cIdx hd]; exact hdy
  | ax_exL_fwd haxm hr hc hd _ _ ihrel ihv =>
    have ha := hax _ haxm
    refine ⟨ihrel.1, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := ihrel.2 x hx
    rw [T.get_rIdx hr] at hxy
    have hcy := ihv.2 y hy
    rw [T.get_cIdx hc] at hcy
    rw [T.get_cIdx hd]
    exact ha x y hxy hcy
  | ax_exL_anon haxm hr hc hd _ _ hmem ihu ihrel =>
    have ha := hax _ haxm
    refine ⟨ihrel.1, fun x hx => ?_⟩
    obtain ⟨y, hy, hRxy⟩ := ihrel.2 x hx
    refine ⟨y, fun i hi => ?_, hRxy⟩
    rcases Finset.mem_insert.mp hi with rfl | hiY
    · have hyx := hinv_fin _ x y (hRxy _ hmem)
      rw [T.invFin_invFin hwf, T.get_rIdx hr] at hyx
      have hcx := ihu.2 x hx
      rw [T.get_cIdx hc] at hcx
      rw [T.get_cIdx hd]
      exact ha y x hyx hcx
    · exact hy i hiY
  | ax_func_eq haxm hc hr hd _ _ _ _ _ _ ihdy ihyx ihcx ihxz ihdz ihnz =>
    have ha := hax _ haxm
    obtain ⟨z0, hz0⟩ := ihnz
    obtain ⟨y0, hy0⟩ := ihdy.1
    refine ⟨z0, ?_, hz0⟩
    have hall : ∀ y, _ → y = z0 := fun y hy => by
      obtain ⟨x, hx, hyx⟩ := ihyx.2 y hy
      have hxy := hinv_fin _ y x hyx
      rw [T.invFin_invFin hwf, T.get_rIdx hr] at hxy
      obtain ⟨z, hz, hxz⟩ := ihxz.2 x hx
      rw [T.get_rIdx hr] at hxz
      have hz_eq := (hz0 z).mp hz
      subst z
      have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
      have hdy := ihdy.2 y hy; rw [T.get_cIdx hd] at hdy
      have hdz := ihdz.2 z0 hz; rw [T.get_cIdx hd] at hdz
      exact ha x y z0 hcx hxy hdy hxz hdz
    have hy0_eq := hall y0 hy0
    subst y0
    exact fun y => ⟨hall y, fun h => h ▸ hy0⟩
  | ax_func_merge haxm hc hr hd _ hrR _ _ hrS _ _ ihcx ihR ihdY ihS ihdZ =>
    have ha := hax _ haxm
    refine ⟨ihR.1, fun x hx => ?_⟩
    obtain ⟨y, hy, hRxy⟩ := ihR.2 x hx
    obtain ⟨z, hz, hSxz⟩ := ihS.2 x hx
    have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
    have hxy := hRxy _ hrR; rw [T.get_rIdx hr] at hxy
    have hxz := hSxz _ hrS; rw [T.get_rIdx hr] at hxz
    have hdy := ihdY.2 y hy; rw [T.get_cIdx hd] at hdy
    have hdz := ihdZ.2 z hz; rw [T.get_cIdx hd] at hdz
    have hyz : y = z := ha x y z hcx hxy hdy hxz hdz
    subst hyz
    refine ⟨y, fun i hi => ?_, fun j hj => ?_⟩
    · rcases Finset.mem_union.mp hi with hiY | hiZ
      · exact hy i hiY
      · exact hz i hiZ
    · rcases Finset.mem_union.mp hj with hjR | hjS
      · exact hRxy j hjR
      · exact hSxz j hjS
  | ax_func_pull_concept haxm hc hr hd _ hrR _ _ hrS _ _ heZ ihcx ihR ihdy ihS ihdZ =>
    have ha := hax _ haxm
    refine ⟨ihR.1, fun y hy => ?_⟩
    obtain ⟨x, hx, hRyx⟩ := ihR.2 y hy
    obtain ⟨z, hz, hSxz⟩ := ihS.2 x hx
    have hxy := hinv_fin _ y x (hRyx _ hrR)
    rw [T.invFin_invFin hwf, T.get_rIdx hr] at hxy
    have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
    have hdy := ihdy.2 y hy; rw [T.get_cIdx hd] at hdy
    have hxz := hSxz _ hrS; rw [T.get_rIdx hr] at hxz
    have hdz := ihdZ.2 z hz; rw [T.get_cIdx hd] at hdz
    have hyz : y = z := ha x y z hcx hxy hdy hxz hdz
    rw [hyz]; exact hz _ heZ
  | ax_func_pull_roles haxm hc hr hd _ hrR _ _ hrS _ _ ihcx ihR ihdy ihS ihdZ =>
    have ha := hax _ haxm
    refine ⟨ihR.1, fun y hy => ?_⟩
    obtain ⟨x, hx, hRyx⟩ := ihR.2 y hy
    obtain ⟨z, hz, hSxz⟩ := ihS.2 x hx
    have hxy := hinv_fin _ y x (hRyx _ hrR)
    rw [T.invFin_invFin hwf, T.get_rIdx hr] at hxy
    have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
    have hdy := ihdy.2 y hy; rw [T.get_cIdx hd] at hdy
    have hxz := hSxz _ hrS; rw [T.get_rIdx hr] at hxz
    have hdz := ihdZ.2 z hz; rw [T.get_cIdx hd] at hdz
    have hyz : y = z := ha x y z hcx hxy hdy hxz hdz
    subst hyz
    refine ⟨x, hx, fun j hj => ?_⟩
    rcases Finset.mem_union.mp hj with hjR | hjS
    · exact hRyx j hjR
    · have hj' := (T.mem_invFinset hwf).mp hjS
      have h1 := hinv_fin (T.invFin j) x y (hSxz _ hj')
      rwa [T.invFin_invFin hwf] at h1
  | ax_func_named haxm hc hr hd _ _ _ _ ihdy ihyx ihcx ihnx =>
    have ha := hax _ haxm
    obtain ⟨x0, hx0⟩ := ihnx
    obtain ⟨y0, hy0⟩ := ihdy.1
    obtain ⟨x1, hx1, hy0x1⟩ := ihyx.2 y0 hy0
    have hx1_eq := (hx0 x1).mp hx1; subst x1
    have hx0y0 := hinv_fin _ y0 x0 hy0x1; rw [T.invFin_invFin hwf, T.get_rIdx hr] at hx0y0
    have hcx0 := ihcx.2 x0 hx1; rw [T.get_cIdx hc] at hcx0
    have hdy0 := ihdy.2 y0 hy0; rw [T.get_cIdx hd] at hdy0
    refine ⟨y0, fun y => ⟨fun hy => ?_, fun h => h ▸ hy0⟩⟩
    obtain ⟨x2, hx2, hyx2⟩ := ihyx.2 y hy
    have hx2_eq := (hx0 x2).mp hx2; subst x2
    have hx0y := hinv_fin _ y x0 hyx2; rw [T.invFin_invFin hwf, T.get_rIdx hr] at hx0y
    have hdy := ihdy.2 y hy; rw [T.get_cIdx hd] at hdy
    exact ha x0 y y0 hcx0 hx0y hdy hx0y0 hdy0
  | ax_func_named_role haxm hc hr hd _ hrR _ _ _ _ _ hjs ihcx ihR ihdZ ihxy ihdy ihny =>
    have ha := hax _ haxm
    obtain ⟨y0, hy0⟩ := ihny
    refine ⟨ihR.1, fun x hx => ?_⟩
    obtain ⟨z, hz, hRxz⟩ := ihR.2 x hx
    obtain ⟨y, hy, hxy⟩ := ihxy.2 x hx
    have hy_eq := (hy0 y).mp hy; subst y
    have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
    have hxz := hRxz _ hrR; rw [T.get_rIdx hr] at hxz
    rw [T.get_rIdx hr] at hxy
    have hdz := ihdZ.2 z hz; rw [T.get_cIdx hd] at hdz
    have hdy := ihdy.2 y0 hy; rw [T.get_cIdx hd] at hdy
    have hzy : z = y0 := ha x z y0 hcx hxz hdz hxy hdy
    subst z
    exact ⟨y0, hy, hRxz _ hjs⟩
  | ax_func_named_concept haxm hc hr hd _ hrR _ _ _ _ _ heZ ihcx ihR ihdZ ihxy ihdy ihny =>
    have ha := hax _ haxm
    obtain ⟨y0, hy0⟩ := ihny
    obtain ⟨x, hx⟩ := ihR.1
    obtain ⟨z, hz, hRxz⟩ := ihR.2 x hx
    obtain ⟨y, hy, hxy⟩ := ihxy.2 x hx
    have hy_eq := (hy0 y).mp hy; subst y
    have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
    have hxz := hRxz _ hrR; rw [T.get_rIdx hr] at hxz
    rw [T.get_rIdx hr] at hxy
    have hdz := ihdZ.2 z hz; rw [T.get_cIdx hd] at hdz
    have hdy := ihdy.2 y0 hy; rw [T.get_cIdx hd] at hdy
    have hzy : z = y0 := ha x z y0 hcx hxz hdz hxy hdy
    subst z
    refine ⟨⟨y0, hy⟩, fun w hw => ?_⟩
    rw [(hy0 w).mp hw]
    exact hz _ heZ
  | ax_func_parent_eq haxm hc hr hd _ hrR _ _ _ _ _ ihR ihcx ihdq ihxz ihdz ihnz =>
    have ha := hax _ haxm
    obtain ⟨z0, hz0⟩ := ihnz
    obtain ⟨q0, hq0⟩ := ihR.1
    refine ⟨z0, ?_, hz0⟩
    have hall : ∀ q, _ → q = z0 := fun q hq => by
      obtain ⟨x, hx, hRqx⟩ := ihR.2 q hq
      have hxq := hinv_fin _ q x (hRqx _ hrR)
      rw [T.invFin_invFin hwf, T.get_rIdx hr] at hxq
      obtain ⟨z, hz, hxz⟩ := ihxz.2 x hx
      rw [T.get_rIdx hr] at hxz
      have hz_eq := (hz0 z).mp hz; subst z
      have hcx := ihcx.2 x hx; rw [T.get_cIdx hc] at hcx
      have hdq := ihdq.2 q hq; rw [T.get_cIdx hd] at hdq
      have hdz := ihdz.2 z0 hz; rw [T.get_cIdx hd] at hdz
      exact ha x q z0 hcx hxq hdq hxz hdz
    have hq0_eq := hall q0 hq0; subst q0
    exact fun q => ⟨hall q, fun h => h ▸ hq0⟩
  | ax_nomR haxm hc _ ihu =>
    have ha := hax _ haxm
    obtain ⟨x0, hx0⟩ := ihu.1
    refine ⟨I.const _, fun _ => Iff.rfl, ?_⟩
    have hall : ∀ x, _ → x = I.const _ := fun x hx =>
      ha x (by rw [← T.get_cIdx hc]; exact ihu.2 x hx)
    have hx0_eq := hall x0 hx0; rw [hx0_eq] at hx0
    exact fun x => ⟨hall x, fun h => h ▸ hx0⟩
  | ax_nomL haxm hc =>
    have ha := hax _ haxm
    refine ⟨⟨I.const _, rfl⟩, fun x hx => ?_⟩
    rw [Realizes] at hx; subst hx
    rw [T.get_cIdx hc]; exact ha

/-! ### Total Order, 3-Colored Canonical Model `C_O`, and Filtration -/

/-- Lexicographic order on `Finset (Fin k)` (comparing the largest differing element). -/
@[expose]
def finsetLexLe {k : ℕ} (A B : Finset (Fin k)) : Prop :=
  A = B ∨ ∃ i : Fin k, i ∉ A ∧ i ∈ B ∧ ∀ j : Fin k, j < i → (j ∈ A ↔ j ∈ B)

/-- Total lexicographic order `(R₁, X₁) ≼ (R₂, X₂)` used in Stratum 1 (`appendix.tex:159-173`). -/
@[expose]
def anonLe {m n : ℕ} (p₁ p₂ : Finset (Fin n) × Finset (Fin m)) : Prop :=
  (p₁.1 ≠ p₂.1 ∧ finsetLexLe p₁.1 p₂.1) ∨ (p₁.1 = p₂.1 ∧ finsetLexLe p₁.2 p₂.2)
theorem finsetLexLe_refl {k : ℕ} (A : Finset (Fin k)) : finsetLexLe A A :=
  Or.inl rfl
theorem finsetLexLe_total {k : ℕ} (A B : Finset (Fin k)) :
    finsetLexLe A B ∨ finsetLexLe B A := by
  by_cases heq : A = B
  · exact Or.inl (Or.inl heq)
  · have hne : ∃ i : Fin k, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra hall
      push Not at hall
      exact heq (Finset.ext hall)
    classical
    let diffs : Finset (Fin k) := Finset.univ.filter fun i => ¬ (i ∈ A ↔ i ∈ B)
    have hne' : diffs.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := diffs.min' hne'
    have hi0_mem : i0 ∈ diffs := Finset.min'_mem diffs hne'
    have hi0_diff : ¬ (i0 ∈ A ↔ i0 ∈ B) := (Finset.mem_filter.mp hi0_mem).2
    have hlt_eq : ∀ j : Fin k, j < i0 → (j ∈ A ↔ j ∈ B) := by
      intro j hj
      by_contra hjd
      have hjmem : j ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjd⟩
      exact absurd (Finset.min'_le diffs j hjmem) (not_le_of_gt hj)
    by_cases hA : i0 ∈ A
    · have hB : i0 ∉ B := fun h => hi0_diff ⟨fun _ => h, fun _ => hA⟩
      exact Or.inr (Or.inr ⟨i0, hB, hA, fun j hj => (hlt_eq j hj).symm⟩)
    · have hB : i0 ∈ B := by
        by_contra hBn; exact hi0_diff ⟨fun h => absurd h hA, fun h => absurd h hBn⟩
      exact Or.inl (Or.inr ⟨i0, hA, hB, hlt_eq⟩)
theorem finsetLexLe_antisymm {k : ℕ} {A B : Finset (Fin k)}
    (h1 : finsetLexLe A B) (h2 : finsetLexLe B A) : A = B := by
  rcases h1 with rfl | ⟨i1, hi1A, hi1B, hlt1⟩
  · rfl
  · rcases h2 with rfl | ⟨i2, hi2B, hi2A, hlt2⟩
    · rfl
    · exfalso
      rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
      · exact hi1A ((hlt2 i1 hlt).mp hi1B)
      · exact hi1A hi2A
      · exact hi2B ((hlt1 i2 hgt).mp hi2A)

theorem anonLe_total {m n : ℕ} (p₁ p₂ : Finset (Fin n) × Finset (Fin m)) :
    anonLe p₁ p₂ ∨ anonLe p₂ p₁ := by
  by_cases h1 : p₁.1 = p₂.1
  · rcases finsetLexLe_total p₁.2 p₂.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · rcases finsetLexLe_total p₁.1 p₂.1 with h2 | h2
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨Ne.symm h1, h2⟩)

theorem anonLe_antisymm {m n : ℕ} {p₁ p₂ : Finset (Fin n) × Finset (Fin m)}
    (h1 : anonLe p₁ p₂) (h2 : anonLe p₂ p₁) : p₁ = p₂ := by
  rcases p₁ with ⟨R₁, X₁⟩; rcases p₂ with ⟨R₂, X₂⟩
  rcases h1 with ⟨hne, hR1⟩ | ⟨rfl, hX1⟩
  · rcases h2 with ⟨_, hR2⟩ | ⟨heq, _⟩
    · exact False.elim (hne (finsetLexLe_antisymm hR1 hR2))
    · exact False.elim (hne heq.symm)
  · rcases h2 with ⟨hne, _⟩ | ⟨_, hX2⟩
    · exact False.elim (hne rfl)
    · exact congrArg (Prod.mk R₁) (finsetLexLe_antisymm hX1 hX2)

theorem anonLe_refl {m n : ℕ} (p : Finset (Fin n) × Finset (Fin m)) : anonLe p p :=
  Or.inr ⟨rfl, finsetLexLe_refl _⟩

/-- Elements of the 3-colored canonical model `C_O` (`appendix.tex:151-194`). -/
inductive COElem (m n : ℕ) where
  /-- Named element (`n(X)` in `SatFact`). -/
  | named (u : SatNode m)
  /-- 3-colored anonymous element `t^c_{R, X}` (`¬ n(.anon X)`). -/
  | anon (R : Finset (Fin n)) (X : Finset (Fin m)) (color : Fin 3)
  deriving DecidableEq

/-- Underlying `SatNode` of a `COElem`. -/
@[expose]
def COElem.node {m n : ℕ} : COElem m n → SatNode m
  | .named u => u
  | .anon _ X _ => .anon X

/-- Next color `(c + 1) mod 3`. -/
@[expose]
def nextColor (c : Fin 3) : Fin 3 :=
  ⟨(c.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩

theorem nextColor_ne_self (c : Fin 3) : nextColor c ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextColor] at hv
  omega

theorem nextColor_nextColor_ne_self (c : Fin 3) : nextColor (nextColor c) ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextColor] at hv
  omega

/-- Directed dependency relation `role_tr` on `COElem` (`appendix.tex:177-188`). -/
inductive RoleTr (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    Fin T.roles.length → COElem T.concepts.length T.roles.length →
    COElem T.concepts.length T.roles.length → Prop where
  | named_named {j u v}
      (hu : SatFact T s O' (.named u)) (hr : SatFact T s O' (.role j u v))
      (hv : SatFact T s O' (.named v)) :
      RoleTr T s O' j (.named u) (.named v)
  | named_named_inv {j u v}
      (hu : SatFact T s O' (.named u)) (hr : SatFact T s O' (.role j u v))
      (hv : SatFact T s O' (.named v)) :
      RoleTr T s O' (T.invFin j) (.named v) (.named u)
  | named_to_anon {R j u Y}
      (hu : SatFact T s O' (.named u))
      (hR : SatFact T s O' (.roles R u (.anon Y)))
      (hnY : ¬ SatFact T s O' (.named (.anon Y)))
      (hj : j ∈ R) :
      RoleTr T s O' j (.named u) (.anon R Y 0)
  | anon_to_anon_inc {r0 x R Y i S Z j}
      (hprev : RoleTr T s O' r0 x (.anon R Y i))
      (hS : SatFact T s O' (.roles S (.anon Y) (.anon Z)))
      (hnZ : ¬ SatFact T s O' (.named (.anon Z)))
      (hj : j ∈ S)
      (hle : anonLe (R, Y) (S, Z)) :
      RoleTr T s O' j (.anon R Y i) (.anon S Z (nextColor i))
  | anon_to_anon_same {r0 x R Y i S Z j}
      (hprev : RoleTr T s O' r0 x (.anon R Y i))
      (hS : SatFact T s O' (.roles S (.anon Y) (.anon Z)))
      (hnZ : ¬ SatFact T s O' (.named (.anon Z)))
      (hj : j ∈ S)
      (hnle : ¬ anonLe (R, Y) (S, Z)) :
      RoleTr T s O' j (.anon R Y i) (.anon S Z i)
  | anon_to_named {r0 x R Y i j z}
      (hprev : RoleTr T s O' r0 x (.anon R Y i))
      (hr : SatFact T s O' (.role j (.anon Y) z))
      (hnz : SatFact T s O' (.named z)) :
      RoleTr T s O' j (.anon R Y i) (.named z)
  | anon_to_named_inv {r0 x R Y i j z}
      (hprev : RoleTr T s O' r0 x (.anon R Y i))
      (hr : SatFact T s O' (.role j (.anon Y) z))
      (hnz : SatFact T s O' (.named z)) :
      RoleTr T s O' (T.invFin j) (.named z) (.anon R Y i)

private theorem roleTr_anon_cases {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j R₁ X₁ c₁ R₂ X₂ c₂}
    (h : RoleTr T s O' j (.anon R₁ X₁ c₁) (.anon R₂ X₂ c₂)) :
    (anonLe (R₁, X₁) (R₂, X₂) ∧ c₂ = nextColor c₁) ∨
    (¬ anonLe (R₁, X₁) (R₂, X₂) ∧ c₂ = c₁) := by
  generalize he1 : COElem.anon R₁ X₁ c₁ = e1 at h
  generalize he2 : COElem.anon R₂ X₂ c₂ = e2 at h
  cases h with
  | anon_to_anon_inc _ _ _ _ hle =>
    cases he1; cases he2; exact Or.inl ⟨hle, rfl⟩
  | anon_to_anon_same _ _ _ _ hnle =>
    cases he1; cases he2; exact Or.inr ⟨hnle, rfl⟩
  | named_named _ _ _ | named_named_inv _ _ _ | named_to_anon _ _ _ _ | anon_to_named_inv _ _ _ =>
    cases he1
  | anon_to_named _ _ _ => cases he2

/-- Key 3-coloring asymmetry: between any two anonymous elements in `C_O`, `RoleTr` cannot hold
in both directions. -/
theorem roleTr_anon_asymm {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ}
    {j₁ j₂ R₁ X₁ c₁ R₂ X₂ c₂}
    (h1 : RoleTr T s O' j₁ (.anon R₁ X₁ c₁) (.anon R₂ X₂ c₂))
    (h2 : RoleTr T s O' j₂ (.anon R₂ X₂ c₂) (.anon R₁ X₁ c₁)) : False := by
  rcases roleTr_anon_cases h1 with ⟨_, hc1⟩ | ⟨hnle1, hc1⟩
  · rcases roleTr_anon_cases h2 with ⟨_, hc2⟩ | ⟨_, hc2⟩
    · exact nextColor_nextColor_ne_self c₁ (hc1 ▸ hc2.symm)
    · exact nextColor_ne_self c₁ (hc1.symm.trans hc2.symm)
  · rcases roleTr_anon_cases h2 with ⟨_, hc2⟩ | ⟨hnle2, _⟩
    · exact nextColor_ne_self c₁ (hc1 ▸ hc2.symm)
    · rcases anonLe_total (R₁, X₁) (R₂, X₂) with h | h
      · exact hnle1 h
      · exact hnle2 h

/-- Concept membership in `C_O` (`appendix.tex:189-191`, plus isolated `named` elements). -/
@[expose]
def ConceptCO (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (i : Fin T.concepts.length) (x : COElem T.concepts.length T.roles.length) : Prop :=
  match x with
  | .named u => SatFact T s O' (.named u) ∧ SatFact T s O' (.concept i u)
  | .anon R Y c =>
      (∃ r0 y, RoleTr T s O' r0 y (.anon R Y c)) ∧ SatFact T s O' (.concept i (.anon Y))

/-- Symmetric role relation `role'` in `C_O` (`appendix.tex:192`). -/
@[expose]
def RoleCO (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (j : Fin T.roles.length) (x y : COElem T.concepts.length T.roles.length) : Prop :=
  RoleTr T s O' j x y ∨ RoleTr T s O' (T.invFin j) y x

/-- Semantic equivalence of `C_O` elements (equality on anonymous elements, `≈` on named ones). -/
@[expose]
def COEq (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) :
    COElem T.concepts.length T.roles.length → COElem T.concepts.length T.roles.length → Prop
  | .named u, .named v => u = v ∨ SatFact T s O' (.eq u v)
  | .anon R₁ X₁ c₁, .anon R₂ X₂ c₂ => R₁ = R₂ ∧ X₁ = X₂ ∧ c₁ = c₂
  | _, _ => False

/-- All distinct terms occurring in a CQ (in order), used as filtration graph vertices. -/
@[expose]
def CQ.terms (cq : CQ) : List Term :=
  (cq.atoms.flatMap fun
    | .top t | .bot t | .concept _ t => [t]
    | .role _ t₁ t₂ => [t₁, t₂]).dedup

/-- Check whether `V : Fin cq.terms.length → COElem` matches all atoms of `cq` in `C_O` and agrees
with `θ` on free variables and constants. -/
@[expose]
def ValidCOMatch (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (θ : ℕ → ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length) : Prop :=
  (∀ (idx : Fin cq.terms.length), match cq.terms.get idx with
    | .const c => V idx = .named (.ind c)
    | .var v => v ∉ cq.exVars → V idx = .named (.ind (θ v))) ∧
  (∀ (idx : Fin cq.terms.length), match V idx with
    | .named u => SatFact T s O' (.named u)
    | .anon R Y c => ∃ r0 y, RoleTr T s O' r0 y (.anon R Y c)) ∧
  (∀ a ∈ cq.atoms, match a with
    | .top _ => True
    | .bot _ => False
    | .concept c t => ∃ idx ic, cq.terms.get idx = t ∧ T.cIdx c = some ic ∧
        ConceptCO T s O' ic (V idx)
    | .role r t₁ t₂ => ∃ idx₁ idx₂ jr, cq.terms.get idx₁ = t₁ ∧ cq.terms.get idx₂ = t₂ ∧
        T.rIdx r = some jr ∧ RoleCO T s O' jr (V idx₁) (V idx₂))

/-- Directed filtration edge (`appendix.tex:213-214`). -/
@[expose]
def FiltEdge (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length)
    (i j : Fin cq.terms.length) : Prop :=
  ∃ r t₁ t₂ jr, .role r t₁ t₂ ∈ cq.atoms ∧ T.rIdx r = some jr ∧
    ((cq.terms.get i = t₁ ∧ cq.terms.get j = t₂ ∧
      RoleTr T s O' jr (V i) (V j) ∧ ¬ RoleTr T s O' (T.invFin jr) (V j) (V i)) ∨
     (cq.terms.get j = t₁ ∧ cq.terms.get i = t₂ ∧
      RoleTr T s O' (T.invFin jr) (V i) (V j) ∧ ¬ RoleTr T s O' jr (V j) (V i)))

/-- Equivalence relation collapsing shared parents (`appendix.tex:216-218`, closed as an
equivalence relation). -/
inductive FiltEqual (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length) :
    Fin cq.terms.length → Fin cq.terms.length → Prop where
  | refl (i) : FiltEqual T s O' cq V i i
  | symm {i j} (h : FiltEqual T s O' cq V i j) : FiltEqual T s O' cq V j i
  | trans {i j k} (h1 : FiltEqual T s O' cq V i j) (h2 : FiltEqual T s O' cq V j k) :
      FiltEqual T s O' cq V i k
  | share_child {i j m} (h1 : FiltEdge T s O' cq V i j) (h2 : FiltEdge T s O' cq V m j) :
      FiltEqual T s O' cq V i m
  | eq_child {i j m n} (h1 : FiltEdge T s O' cq V i j) (h2 : FiltEdge T s O' cq V m n)
      (heq : FiltEqual T s O' cq V j n) :
      FiltEqual T s O' cq V i m

/-- Reachability modulo `FiltEqual` (`appendix.tex:220-223`). -/
inductive FiltReach (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length) :
    Fin cq.terms.length → Fin cq.terms.length → Prop where
  | base {i j} (h : FiltEdge T s O' cq V i j) : FiltReach T s O' cq V i j
  | eq_r {i j m} (h : FiltReach T s O' cq V i j) (heq : FiltEqual T s O' cq V j m) :
      FiltReach T s O' cq V i m
  | eq_l {i j m} (h : FiltReach T s O' cq V i j) (heq : FiltEqual T s O' cq V i m) :
      FiltReach T s O' cq V m j
  | step {i j m} (h : FiltReach T s O' cq V i j) (he : FiltEdge T s O' cq V j m) :
      FiltReach T s O' cq V i m

/-- A filtration match is `bad` if it has a cycle, identifies non-equivalent `C_O` elements,
or forms a diamond (`appendix.tex:224-227`). -/
@[expose]
def FiltBad (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (cq : CQ)
    (V : Fin cq.terms.length → COElem T.concepts.length T.roles.length) : Prop :=
  (∃ i, FiltReach T s O' cq V i i) ∨
  (∃ i j, FiltEqual T s O' cq V i j ∧ ¬ COEq T s O' (V i) (V j)) ∨
  (∃ i j m n, FiltEdge T s O' cq V i j ∧ FiltEdge T s O' cq V i m ∧
    ¬ FiltEqual T s O' cq V j m ∧ FiltReach T s O' cq V j n ∧ FiltReach T s O' cq V m n)

/-- Semantic filtration answer predicate for a UCQ `uq`. -/
@[expose]
def UCQMatchCO (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (θ : ℕ → ℕ) (uq : UCQ) : Prop :=
  SatFact T s O' .bot ∨
  ∃ cq ∈ uq, ∃ V : Fin cq.terms.length → COElem T.concepts.length T.roles.length,
    ValidCOMatch T s O' θ cq V ∧ ¬ FiltBad T s O' cq V

theorem COEq_eq3 :
    ∀ (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
      (x x_1 : COElem T.concepts.length T.roles.length), (∀ (u v : SatNode T.concepts.length),
          x = COElem.named u → x_1 = COElem.named v → False) →
        (∀ (R₁ : Finset (Fin T.roles.length)) (X₁ : Finset (Fin T.concepts.length))
            (c₁ : Fin 3) (R₂ : Finset (Fin T.roles.length))
            (X₂ : Finset (Fin T.concepts.length)) (c₂ : Fin 3),
            x = COElem.anon R₁ X₁ c₁ → x_1 = COElem.anon R₂ X₂ c₂ → False) →
          COEq T s O' x x_1 = False :=
  fun T => COEq.eq_3 T

end Papers.arxiv_2203_09361
