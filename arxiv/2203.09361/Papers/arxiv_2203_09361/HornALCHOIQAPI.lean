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

public import Papers.arxiv_2203_09361.HornALCHOIQ

/-!
# Definitional API Lemmas for `HornALCHOIQ`

Public equation lemmas for exposed definitions in `HornALCHOIQ` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

theorem COElem.node_eq1 {m n : ℕ} (u : SatNode m) :
    (COElem.named (n := n) u).node = u := rfl

theorem COElem.node_eq2 {m n : ℕ} (R : Finset (Fin n)) (X : Finset (Fin m)) (color : Fin 3) :
    (COElem.anon R X color).node = SatNode.anon X := rfl

theorem COEq_eq1 (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (u v : SatNode T.concepts.length) :
    COEq T s O' (COElem.named u) (COElem.named v) =
        (u = v ∨ SatFact T s O' (SatQuery.eq u v)) :=
  rfl

theorem COEq_eq2 (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (R₁ : Finset (Fin T.roles.length)) (X₁ : Finset (Fin T.concepts.length)) (c₁ : Fin 3)
    (R₂ : Finset (Fin T.roles.length)) (X₂ : Finset (Fin T.concepts.length)) (c₂ : Fin 3) :
    COEq T s O' (COElem.anon R₁ X₁ c₁) (COElem.anon R₂ X₂ c₂) =
        (R₁ = R₂ ∧ X₁ = X₂ ∧ c₁ = c₂) :=
  rfl

theorem CQ.terms_def (cq : CQ) :
    CQ.terms cq = (
  (cq.atoms.flatMap fun
    | .top t | .bot t | .concept _ t => [t]
    | .role _ t₁ t₂ => [t₁, t₂]).dedup
  ) := rfl

theorem HornALCHOIQAxiom.toFO_eq1 (lhs : List ℕ) (d : ℕ) :
    (HornALCHOIQAxiom.conj lhs (some d)).toFO =
        FOFormula.all 0
          ((FOFormula.bigAnd
                (List.map
                  (fun c =>
                    FOFormula.atom { pred := conceptPred c, args := [Term.var 0] })
                  lhs)).imp
            (FOFormula.atom { pred := conceptPred d, args := [Term.var 0] })) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq2 (lhs : List ℕ) :
    (HornALCHOIQAxiom.conj lhs none).toFO =
        FOFormula.all 0
          ((FOFormula.bigAnd
                (List.map
                  (fun c =>
                    FOFormula.atom { pred := conceptPred c, args := [Term.var 0] })
                  lhs)).imp
            FOFormula.bot) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq3 (c r d : ℕ) :
    (HornALCHOIQAxiom.exR c r d).toFO =
        FOFormula.all 0
          ((FOFormula.atom { pred := conceptPred c, args := [Term.var 0] }).imp
            (FOFormula.ex 1
              ((FOFormula.atom
                    { pred := rolePred r, args := [Term.var 0, Term.var 1] }).and
                (FOFormula.atom { pred := conceptPred d, args := [Term.var 1] })))) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq4 (r c d : ℕ) :
    (HornALCHOIQAxiom.exL r c d).toFO =
        FOFormula.all 0
          (FOFormula.all 1
            (((FOFormula.atom
                      { pred := rolePred r, args := [Term.var 0, Term.var 1] }).and
                  (FOFormula.atom { pred := conceptPred c, args := [Term.var 1] })).imp
              (FOFormula.atom { pred := conceptPred d, args := [Term.var 0] }))) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq5 (c r d : ℕ) :
    (HornALCHOIQAxiom.func c r d).toFO =
        FOFormula.all 0
          (FOFormula.all 1
            (FOFormula.all 2
              (((FOFormula.atom { pred := conceptPred c, args := [Term.var 0] }).and
                    ((FOFormula.atom
                          { pred := rolePred r, args := [Term.var 0, Term.var 1] }).and
                      ((FOFormula.atom
                            { pred := conceptPred d, args := [Term.var 1] }).and
                        ((FOFormula.atom
                              { pred := rolePred r,
                                args := [Term.var 0, Term.var 2] }).and
                          (FOFormula.atom
                            { pred := conceptPred d, args := [Term.var 2] }))))).imp
                (FOFormula.eq (Term.var 1) (Term.var 2))))) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq6 (c a : ℕ) :
    (HornALCHOIQAxiom.nomR c a).toFO =
        FOFormula.all 0
          ((FOFormula.atom { pred := conceptPred c, args := [Term.var 0] }).imp
            (FOFormula.eq (Term.var 0) (Term.const a))) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq7 (r s : ℕ) :
    (HornALCHOIQAxiom.roleSub r s).toFO =
        FOFormula.all 0
          (FOFormula.all 1
            ((FOFormula.atom { pred := rolePred r, args := [Term.var 0, Term.var 1] }).imp
              (FOFormula.atom { pred := rolePred s, args := [Term.var 0, Term.var 1] }))) :=
  rfl

theorem HornALCHOIQAxiom.toFO_eq8 (a c : ℕ) :
    (HornALCHOIQAxiom.nomL a c).toFO =
        FOFormula.atom { pred := conceptPred c, args := [Term.const a] } :=
  rfl

theorem HornALCHOIQTBox.cIdx_def (T : HornALCHOIQTBox) (c : ℕ) :
    HornALCHOIQTBox.cIdx T c = T.concepts.finIdxOf? c := rfl

theorem HornALCHOIQTBox.invFin_def (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    HornALCHOIQTBox.invFin T j = (T.rIdx (invRole (T.roles.get j))).getD j := rfl

theorem HornALCHOIQTBox.rIdx_def (T : HornALCHOIQTBox) (r : ℕ) :
    HornALCHOIQTBox.rIdx T r = T.roles.finIdxOf? r := rfl

theorem HornALCHOIQTBox.supClosure_def (T : HornALCHOIQTBox) (j : Fin T.roles.length) :
    HornALCHOIQTBox.supClosure T j = (HornALCHOIQTBox.supStep T)^[T.roles.length] {j} := rfl

theorem HornALCHOIQTBox.supStep_def (T : HornALCHOIQTBox) (R : Finset (Fin T.roles.length)) :
    HornALCHOIQTBox.supStep T R = (
  T.axioms.foldr (fun ax acc =>
    match ax with
    | .roleSub r s =>
      match T.rIdx r, T.rIdx s with
      | some jr, some js =>
        let acc1 := if jr ∈ R then insert js acc else acc
        if T.invFin jr ∈ R then insert (T.invFin js) acc1 else acc1
      | _, _ => acc
    | _ => acc) R
) := rfl

theorem HornALCHOIQTBox.toTBox_def (T : HornALCHOIQTBox) :
    HornALCHOIQTBox.toTBox T = T.axioms.map HornALCHOIQAxiom.toFO ++ T.roles.map invRoleFO := rfl

theorem invRole_def (r : ℕ) :
    invRole r = (
  if r % 2 = 0 then r + 1 else r - 1
) := rfl

theorem invRoleFO_def (r : ℕ) :
    invRoleFO r = (
  .all 0 (.all 1 (.imp (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
    (.atom ⟨rolePred (invRole r), [.var 1, .var 0]⟩)))
) := rfl

theorem nextColor_def (c : Fin 3) :
    nextColor c = (
  ⟨(c.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
) := rfl

end Papers.arxiv_2203_09361
