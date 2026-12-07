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

public import Papers.arxiv_2203_09361.HornALCHOIQComplete

/-!
# Definitional API Lemmas for `HornALCHOIQComplete`

Public equation lemmas for exposed definitions in `HornALCHOIQComplete` so downstream modules
rewrite with explicit API lemmas rather than unfolding imported definitions directly.
-/

public section

namespace Papers.arxiv_2203_09361

theorem CQ.consts_def (cq : CQ) :
    CQ.consts cq = (
  cq.atoms.foldr (fun a acc =>
    match a with
    | .top t | .bot t | .concept _ t => t.consts ∪ acc
    | .role _ t₁ t₂ => t₁.consts ∪ t₂.consts ∪ acc) ∅
  ) := rfl

theorem HornALCHOIQTBox.nominals_def (T : HornALCHOIQTBox) :
    HornALCHOIQTBox.nominals T = (
  T.axioms.foldr (fun ax acc =>
    match ax with
    | .nomR _ a | .nomL a _ => insert a acc
    | _ => acc) ∅
  ) := rfl

theorem IsMaxChild_def (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (u : SatNode T.concepts.length) (R : Finset (Fin T.roles.length))
    (Y : Finset (Fin T.concepts.length)) :
    IsMaxChild T s O' u R Y = (
  SatFact T s O' (.roles R u (.anon Y)) ∧
  ¬ SatFact T s O' (.named (.anon Y)) ∧
  ∀ R' Y', SatFact T s O' (.roles R' u (.anon Y')) → R ⊆ R' → Y ⊆ Y' → R' = R ∧ Y' = Y
  ) := rfl

theorem NotBlockedByNamed_def (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (u : SatNode T.concepts.length) (R : Finset (Fin T.roles.length))
    (Y : Finset (Fin T.concepts.length)) :
    NotBlockedByNamed T s O' u R Y = (
  ∀ c r d ic jr id v,
    .func c r d ∈ T.axioms → T.cIdx c = some ic → T.rIdx r = some jr → T.cIdx d = some id →
    SatFact T s O' (.concept ic u) → jr ∈ R → SatFact T s O' (.concept id (.anon Y)) →
    SatFact T s O' (.role jr u v) → SatFact T s O' (.concept id v) →
    ¬ SatFact T s O' (.named v)
  ) := rfl

theorem NotBlockedByParent_def (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ)
    (p : SatNode T.concepts.length) (R_par : Finset (Fin T.roles.length))
    (u : SatNode T.concepts.length) (R : Finset (Fin T.roles.length))
    (Y : Finset (Fin T.concepts.length)) :
    NotBlockedByParent T s O' p R_par u R Y = (
  ∀ c r d ic jr id,
    .func c r d ∈ T.axioms → T.cIdx c = some ic → T.rIdx r = some jr → T.cIdx d = some id →
    SatFact T s O' (.concept ic u) → T.invFin jr ∈ R_par → SatFact T s O' (.concept id p) →
    jr ∈ R → ¬ SatFact T s O' (.concept id (.anon Y))
  ) := rfl

theorem UCQ.consts_def (uq : UCQ) :
    UCQ.consts uq = (
  uq.foldr (fun cq acc => cq.consts ∪ acc) ∅
) := rfl

theorem UElem.node_def {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} (x : UElem T s O') :
    UElem.node x = rawNode x.1 := rfl

theorem forestInterp_def (T : HornALCHOIQTBox) (s : State) (O' : Finset ℕ) (a₀ : ℕ)
    (ha₀ : a₀ ∈ O') :
    forestInterp T s O' a₀ ha₀ =
      ⟨forestConst T s O' a₀ ha₀, fun p ds =>
        if p.arity = 1 then
          match ds, T.cIdx p.id with
          | [x], some ic => SatFact T s O' (.concept ic x.node)
          | _, _ => ∃ args, ⟨p, args⟩ ∈ s ∧ ds = args.map (forestConst T s O' a₀ ha₀)
        else if p.arity = 2 then
          match ds, T.rIdx p.id with
          | [x, y], some jr => URole T s O' jr x y
          | _, _ => ∃ args, ⟨p, args⟩ ∈ s ∧ ds = args.map (forestConst T s O' a₀ ha₀)
        else
          ∃ args, ⟨p, args⟩ ∈ s ∧ ds = args.map (forestConst T s O' a₀ ha₀)⟩ := rfl

theorem rawNode_eq1 {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} (q : NamedRoot T s O') :
    rawNode (q, []) = q.rep := rfl

theorem rawNode_eq2 {T : HornALCHOIQTBox} {s : State} {O' : Finset ℕ} (fst : NamedRoot T s O')
    (fst_1 : Finset (Fin T.roles.length)) (Y : Finset (Fin T.concepts.length))
    (tail : List (Finset (Fin T.roles.length) × Finset (Fin T.concepts.length))) :
    rawNode (fst, (fst_1, Y) :: tail) = SatNode.anon Y := rfl

end Papers.arxiv_2203_09361
