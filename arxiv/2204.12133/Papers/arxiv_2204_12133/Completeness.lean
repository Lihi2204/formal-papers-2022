module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12133.Computation

/-!
# Completeness of Operational Semantics

Formalization of Section 5.4 (, ,
, and `\eqref{poa-comp}`) of Răzvan Diaconescu, *Non-deterministic
Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`), under standard Lean axioms:
constant-valued premises, no-junk, and no-confusion on premise sorts (`HasConstPremises`,
`IsPremiseSort`, `HasNoJunk`, `HasNoConfusion`), proof that `nfPOA Γ β hCoh` models `Γ`
(`nfPOA_models`, `nfPOA_models_of_noJunk`), abstract completeness (`nfCompletenessHomOfComp`,
`nfCompletenessHom`), concrete completeness (`concreteCompletenessHom`, `concrete_completeness`),
the denotational–operational `POA` isomorphism (`operationalDenotationalPOAIso`), and a concrete
non-degenerate instantiation witness (`compWitnessPOAIso`).

## Main declarations

- `Papers.arxiv_2204_12133.HasConstPremises`, `Papers.arxiv_2204_12133.IsPremiseSort`,
  `Papers.arxiv_2204_12133.HasNoJunk`, `Papers.arxiv_2204_12133.HasNoConfusion`
- `Papers.arxiv_2204_12133.nfPOA_models`, `Papers.arxiv_2204_12133.nfPOA_models_of_noJunk`,
  `Papers.arxiv_2204_12133.nfCompletenessHomOfComp`,
  `Papers.arxiv_2204_12133.nfCompletenessHom`,
  `Papers.arxiv_2204_12133.concreteCompletenessHom`,
  `Papers.arxiv_2204_12133.concrete_completeness`,
  `Papers.arxiv_2204_12133.operationalDenotationalPOAIso`,
  `Papers.arxiv_2204_12133.compWitnessPOAIso`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 5.4:
  - Proposition (, lines 2314–2374): `HasConstPremises`, `IsPremiseSort`,
    `HasNoJunk`, `HasNoConfusion`, `nfPOA_models`, `nfPOA_models_of_noJunk`.
  - Corollary (, lines 2376–2389): `nfCompletenessHomOfComp`,
    `nfCompletenessHom`.
  - Corollary (, lines 2391–2423) & Equation (`\eqref{poa-comp}`,
    lines 1941–1943 & 2425–2426): `concreteCompletenessHom`, `concrete_completeness`,
    `operationalDenotationalPOAIso`, `compWitnessPOAIso`.

## Formalization Notes

See `README.md#formalization-notes` item 6 (counterexamples in
`Papers/arxiv_2204_12133/NormalFormErrata.lean`): `concreteCompletenessHom`,
`concrete_completeness`, and `operationalDenotationalPOAIso` explicitly require
`∀ e ∈ E₀, e.IsUnconditional` and `∀ e ∈ E₁, e.IsUnconditional` so that `eqNFIsoInitial` exists.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂

/-! ### 1. Completeness of Operational Semantics -/

/-- Every conditional transition in `Γ` has no transition premises (`γ.transSet = ∅`) and every
equational premise has the form `t = c` for a constant symbol `c` whose interpretation in `B`
lies in the normal-form subset `N.subset`. -/
def HasConstPremises {sig : POASignature.{u}} {B : MSAlgebra.{u, v} sig.toMS}
    (Γ : Set (CondTrans sig)) (N : NFAlgebra B) : Prop :=
  ∀ γ ∈ Γ, γ.transSet = ∅ ∧
    ∀ a ∈ γ.eqSet, ∃ c : sig.Constants a.sort,
      B.op c .nil ∈ N.subset a.sort ∧ a.rhs = .app (sig.toMS.injOp c) .nil

lemma hasConstPremises_iff {sig : POASignature.{u}} {B : MSAlgebra.{u, v} sig.toMS}
    (Γ : Set (CondTrans sig)) (N : NFAlgebra B) :
    HasConstPremises Γ N ↔
      ∀ γ ∈ Γ, γ.transSet = ∅ ∧
        ∀ a ∈ γ.eqSet, ∃ c : sig.Constants a.sort,
          B.op c .nil ∈ N.subset a.sort ∧ a.rhs = .app (sig.toMS.injOp c) .nil := Iff.rfl

/-- A sort `u` occurs as the sort of an equational premise of some transition in `Γ`. -/
def IsPremiseSort {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (u : sig.DataSorts ⊕ sig.SysSorts) : Prop :=
  ∃ γ ∈ Γ, ∃ a ∈ γ.eqSet, a.sort = u

lemma isPremiseSort_iff {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    (u : sig.DataSorts ⊕ sig.SysSorts) :
    IsPremiseSort Γ u ↔ ∃ γ ∈ Γ, ∃ a ∈ γ.eqSet, a.sort = u := Iff.rfl

/-- No-junk condition on premise sorts: for every premise sort `u` of `Γ`, every element of
`B.carrier u` is the interpretation of a constant `c : sig.Constants u` with `B_c ∈ N`. -/
def HasNoJunk {sig : POASignature.{u}} (B : MSAlgebra.{u, v} sig.toMS)
    (N : NFAlgebra B) (Γ : Set (CondTrans sig)) : Prop :=
  ∀ u, IsPremiseSort Γ u →
    ∀ b : B.carrier u, ∃ c : sig.Constants u, B.op c .nil ∈ N.subset u ∧ b = B.op c .nil

lemma hasNoJunk_iff {sig : POASignature.{u}} (B : MSAlgebra.{u, v} sig.toMS)
    (N : NFAlgebra B) (Γ : Set (CondTrans sig)) :
    HasNoJunk B N Γ ↔
      ∀ u, IsPremiseSort Γ u →
        ∀ b : B.carrier u, ∃ c : sig.Constants u, B.op c .nil ∈ N.subset u ∧ b = B.op c .nil :=
  Iff.rfl

/-- No-confusion condition on premise sorts: distinct constants of any premise sort `u` whose
interpretations lie in `N` have distinct interpretations in `B`. -/
def HasNoConfusion {sig : POASignature.{u}} (B : MSAlgebra.{u, v} sig.toMS)
    (N : NFAlgebra B) (Γ : Set (CondTrans sig)) : Prop :=
  ∀ u, IsPremiseSort Γ u → ∀ c₁ c₂ : sig.Constants u,
    B.op c₁ .nil ∈ N.subset u → B.op c₂ .nil ∈ N.subset u →
      c₁ ≠ c₂ → B.op c₁ .nil ≠ B.op c₂ .nil

lemma hasNoConfusion_iff {sig : POASignature.{u}} (B : MSAlgebra.{u, v} sig.toMS)
    (N : NFAlgebra B) (Γ : Set (CondTrans sig)) :
    HasNoConfusion B N Γ ↔
      ∀ u, IsPremiseSort Γ u → ∀ c₁ c₂ : sig.Constants u,
        B.op c₁ .nil ∈ N.subset u → B.op c₂ .nil ∈ N.subset u →
          c₁ ≠ c₂ → B.op c₁ .nil ≠ B.op c₂ .nil := Iff.rfl

private lemma nfPOA_models_core {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) (hConst : HasConstPremises Γ N) (hNoJunk : HasNoJunk B N Γ)
    (useNoConf : Bool) (hNoConf : if useNoConf then HasNoConfusion B N Γ else True) :
    ∀ γ ∈ Γ, γ.HoldsIn (nfPOA Γ β hCoh) := by
  intro γ hγ θN heqN _
  obtain ⟨htrEmpty, hconstγ⟩ := hConst γ hγ
  let θB : ∀ u, γ.vars u → B.carrier u := fun u x ↦ (θN u x).1
  have hθeq : (fun u x ↦ β.hom u (θB u x)) = θN :=
    funext fun u ↦ funext fun x ↦ β.apply_incl u (θN u x)
  have hpres : ∀ {u} (g : GroundTerm (sig.addConstants γ.vars).toMS u),
      (N.toMS.expandConstants θN).eval g = β.hom u ((B.expandConstants θB).eval g) := by
    intro u g; rw [← hθeq]; exact ((β.hom.expandConstants θB).term_pres g).symm
  have heqB : ∀ a ∈ γ.eqSet,
      ((rewPOA Γ B).expandConstants θB).toMS.eval a.lhs =
        ((rewPOA Γ B).expandConstants θB).toMS.eval a.rhs := by
    intro a ha
    obtain ⟨cᵢ, hcᵢN, haRhs⟩ := hconstγ a ha
    have hsort : IsPremiseSort Γ a.sort := ⟨γ, hγ, a, ha, rfl⟩
    obtain ⟨c, hcN, hBlhs⟩ := hNoJunk a.sort hsort ((B.expandConstants θB).eval a.lhs)
    have hNlhs : (N.toMS.expandConstants θN).eval a.lhs = N.op c .nil := by
      erw [hpres a.lhs, hBlhs]; exact β.map_op c .nil
    have hNrhs : (N.toMS.expandConstants θN).eval a.rhs = N.op cᵢ .nil := by rw [haRhs]; rfl
    have hBeq : B.op c .nil = B.op cᵢ .nil := by
      have hv := congrArg Subtype.val (hNlhs.symm.trans ((heqN a ha).trans hNrhs))
      rw [β.op_const_eq c hcN, β.op_const_eq cᵢ hcᵢN] at hv; exact hv
    have hBrhs : (B.expandConstants θB).eval a.rhs = B.op cᵢ .nil := by rw [haRhs]; rfl
    cases huc : useNoConf
    · exact hBlhs.trans (hBeq.trans hBrhs.symm)
    · rw [huc] at hNoConf
      have hc_eq : c = cᵢ := by_contra fun hne ↦ hNoConf a.sort hsort c cᵢ hcN hcᵢN hne hBeq
      subst hc_eq; exact hBlhs.trans hBrhs.symm
  have htrB : ∀ a ∈ γ.transSet,
      ((rewPOA Γ B).le a.sort).le ((B.expandConstants θB).eval a.lhs)
        ((B.expandConstants θB).eval a.rhs) := fun a ha ↦ by rw [htrEmpty] at ha; cases ha
  have hNstep := (nfHomToPOA Γ β hCoh).monotone γ.sort (rewPOA_models Γ B γ hγ θB heqB htrB)
  change nfRewRel Γ β γ.sort ((N.toMS.expandConstants θN).eval γ.lhs)
    ((N.toMS.expandConstants θN).eval γ.rhs)
  erw [hpres γ.lhs, hpres γ.rhs]; exact hNstep

/-- Under `β`-coherence, constant-valued equational premises, no-junk, and no-confusion on premise
sorts, the abstract operational preordered algebra `nfPOA Γ β hCoh` models every `γ ∈ Γ`. -/
theorem nfPOA_models {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) (hConst : HasConstPremises Γ N)
    (hNoJunk : HasNoJunk B N Γ) (hNoConf : HasNoConfusion B N Γ) :
    ∀ γ ∈ Γ, γ.HoldsIn (nfPOA Γ β hCoh) :=
  nfPOA_models_core hCoh hConst hNoJunk true hNoConf

/-- Remark strengthening `nfPOA_models`: `HasNoJunk` already implies `nfPOA Γ β hCoh ⊨ Γ` without
appealing to `HasNoConfusion`, since `β` fixes elements of `N` directly. -/
theorem nfPOA_models_of_noJunk {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {B : MSAlgebra.{u, v} sig.toMS} {N : NFAlgebra B} {β : NFHom B N}
    (hCoh : IsCoherent Γ β) (hConst : HasConstPremises Γ N) (hNoJunk : HasNoJunk B N Γ) :
    ∀ γ ∈ Γ, γ.HoldsIn (nfPOA Γ β hCoh) :=
  nfPOA_models_core hCoh hConst hNoJunk false trivial

/-- Abstract completeness lifting directly from a factorization `β = h ∘ q` of a normal-form
homomorphism `β : B → N` through `q : B → B'` and `h : B' → N.toMS`. -/
def nfCompletenessHomOfComp {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v₁} sig.toMS} {B' : MSAlgebra.{u, v₂} sig.toMS} {N : NFAlgebra B}
    (q : MSHom B B') (h : MSHom B' N.toMS)
    (hinv : ∀ (u : sig.DataSorts ⊕ sig.SysSorts) (n : N.toMS.carrier u), h u (q u n.1) = n)
    (hCoh : IsCoherent Γ (⟨h.comp q, hinv⟩ : NFHom B N))
    (hConst : HasConstPremises Γ N) (hNoJunk : HasNoJunk B N Γ)
    (hNoConf : HasNoConfusion B N Γ) :
    POAHom (rewPOA Γ B') (nfPOA Γ (⟨h.comp q, hinv⟩ : NFHom B N) hCoh) :=
  rewLiftHom Γ (nfPOA_models hCoh hConst hNoJunk hNoConf) h

/-- Abstract completeness lifting for an `MSA` homomorphism `h : B' → N.toMS` with respect to a
normal-form homomorphism `β : B → N`. -/
def nfCompletenessHom {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v₁} sig.toMS} {B' : MSAlgebra.{u, v₂} sig.toMS} {N : NFAlgebra B}
    (β : NFHom B N) (h : MSHom B' N.toMS)
    (hCoh : IsCoherent Γ β) (hConst : HasConstPremises Γ N)
    (hNoJunk : HasNoJunk B N Γ) (hNoConf : HasNoConfusion B N Γ) :
    POAHom (rewPOA Γ B') (nfPOA Γ β hCoh) :=
  rewLiftHom Γ (nfPOA_models hCoh hConst hNoJunk hNoConf) h

@[simp] lemma nfCompletenessHom_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {B : MSAlgebra.{u, v₁} sig.toMS} {B' : MSAlgebra.{u, v₂} sig.toMS} {N : NFAlgebra B}
    (β : NFHom B N) (h : MSHom B' N.toMS)
    (hCoh : IsCoherent Γ β) (hConst : HasConstPremises Γ N)
    (hNoJunk : HasNoJunk B N Γ) (hNoConf : HasNoConfusion B N Γ) :
    (nfCompletenessHom Γ β h hCoh hConst hNoJunk hNoConf).toMS = h := rfl

/-- Concrete completeness `POA` homomorphism `rewPOA Γ (initialAlgebra (E₀ ∪ E₁)) →
nfPOA Γ (eqNFHom hConf hTerm) hCoh` extending `(eqNFIsoInitial ...).hom`. -/
noncomputable def concreteCompletenessHom {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) (hConst : HasConstPremises Γ (eqNFAlgebra E₁ hTerm))
    (hNoJunk : HasNoJunk (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ)
    (hNoConf : HasNoConfusion (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ) :
    POAHom (rewPOA Γ (initialAlgebra (E₀ ∪ E₁))) (nfPOA Γ (eqNFHom hConf hTerm) hCoh) :=
  nfCompletenessHom Γ (eqNFHom hConf hTerm)
    (eqNFIsoInitial hE₀ hE₁ hConf hTerm).hom hCoh hConst hNoJunk hNoConf

@[simp] lemma concreteCompletenessHom_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) (hConst : HasConstPremises Γ (eqNFAlgebra E₁ hTerm))
    (hNoJunk : HasNoJunk (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ)
    (hNoConf : HasNoConfusion (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ) :
    (concreteCompletenessHom Γ hE₀ hE₁ hConf hTerm hCoh hConst hNoJunk hNoConf).toMS =
      (eqNFIsoInitial hE₀ hE₁ hConf hTerm).hom := rfl

/-- Concrete completeness of the hybrid computational method: under coherence, constant-valued
equational premises, no-junk, and no-confusion on premise sorts, the forward isomorphism
`0_{E₀ ∪ E₁} → N_{E₁ / E₀}` maps denotational transitions into operational transitions. -/
theorem concrete_completeness {sig : POASignature.{u}} {Γ : Set (CondTrans sig)}
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) (hConst : HasConstPremises Γ (eqNFAlgebra E₁ hTerm))
    (hNoJunk : HasNoJunk (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ)
    (hNoConf : HasNoConfusion (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ)
    {s : sig.SysSorts} {x y : (initialAlgebra (E₀ ∪ E₁)).carrier (.inr s)}
    (h : rewRel Γ (initialAlgebra (E₀ ∪ E₁)) s x y) :
    nfRewRel Γ (eqNFHom hConf hTerm) s
      ((eqNFIsoInitial hE₀ hE₁ hConf hTerm).hom (.inr s) x)
      ((eqNFIsoInitial hE₀ hE₁ hConf hTerm).hom (.inr s) y) :=
  (concreteCompletenessHom Γ hE₀ hE₁ hConf hTerm hCoh hConst hNoJunk hNoConf).monotone s h

/-- Isomorphism `(0_{E₀ ∪ E₁}, ⇒*_{Γ/(E₀ ∪ E₁)}) ≅ (N_{E₁ / E₀}, ⇒*_{Γ/⟦_⟧})` equating the
denotational and operational preordered algebra semantics under convergence, coherence, constant
premises, no-junk, and no-confusion. -/
noncomputable def operationalDenotationalPOAIso {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) (hConst : HasConstPremises Γ (eqNFAlgebra E₁ hTerm))
    (hNoJunk : HasNoJunk (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ)
    (hNoConf : HasNoConfusion (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ) :
    POAIso (rewPOA Γ (initialAlgebra (E₀ ∪ E₁))) (nfPOA Γ (eqNFHom hConf hTerm) hCoh) where
  hom := concreteCompletenessHom Γ hE₀ hE₁ hConf hTerm hCoh hConst hNoJunk hNoConf
  inv := concreteSoundnessHom Γ hE₀ hE₁ hConf hTerm hCoh
  hom_inv_id := POAHom.ext (eqNFIsoInitial hE₀ hE₁ hConf hTerm).hom_inv_id
  inv_hom_id := POAHom.ext (eqNFIsoInitial hE₀ hE₁ hConf hTerm).inv_hom_id

@[simp] lemma operationalDenotationalPOAIso_toMS {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {E₀ E₁ : Set (CondEq sig.toMS)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀)) (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hCoh : IsCoherent Γ (eqNFHom hConf hTerm)) (hConst : HasConstPremises Γ (eqNFAlgebra E₁ hTerm))
    (hNoJunk : HasNoJunk (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ)
    (hNoConf : HasNoConfusion (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) Γ) :
    (operationalDenotationalPOAIso Γ hE₀ hE₁ hConf hTerm hCoh hConst hNoJunk hNoConf).toMS =
      eqNFIsoInitial hE₀ hE₁ hConf hTerm := rfl

lemma wf_of_empty {α : Type*} {r : α → α → Prop} (h : ∀ x y, ¬ r x y) :
    WellFounded r := ⟨fun a ↦ ⟨a, fun y hy ↦ False.elim (h y a hy)⟩⟩

/-- Embeds an open term over `msig` into a ground term over `msig.addConstants X`. -/
def closeCompTerm {msig : MSASignature.{0}} {X : msig.Sorts → Type} {s : msig.Sorts}
    (t : MSTerm msig X s) : GroundTerm (msig.addConstants X) s :=
  MSTerm.equivGroundAddConstants msig X s t

@[simp] lemma eval_closeCompTerm {msig : MSASignature.{0}} (A : MSAlgebra.{0, v} msig)
    {X : msig.Sorts → Type} (θ : ∀ s, X s → A.carrier s) {s : msig.Sorts}
    (t : MSTerm msig X s) :
    (A.expandConstants θ).eval (closeCompTerm t) = A.evalTerm θ t :=
  A.expandConstants_eval_equivGroundAddConstants θ t

lemma eqCon_closeRule {msig : MSASignature.{0}} {E : Set (CondEq msig)}
    {X : msig.Sorts → Type} {s : msig.Sorts} {lhs rhs : MSTerm msig X s}
    (he : CondEq.mk X [] s (closeCompTerm lhs) (closeCompTerm rhs) ∈ E)
    (σ : ∀ t, X t → GroundTerm msig t) : EqCon E s (lhs.subst σ) (rhs.subst σ) := by
  have hr := EqCon.rule he σ (fun _ h ↦ List.not_mem_nil.elim h)
  change EqCon E s (((MSTerm.equivGroundAddConstants msig X s).symm
    (MSTerm.equivGroundAddConstants msig X s lhs)).subst σ)
    (((MSTerm.equivGroundAddConstants msig X s).symm
      (MSTerm.equivGroundAddConstants msig X s rhs)).subst σ) at hr
  simpa only [Equiv.symm_apply_apply] using hr

lemma eqStep_closeRule {msig : MSASignature.{0}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{0, 0} msig} {X : msig.Sorts → Type} {s : msig.Sorts}
    {lhs rhs : MSTerm msig X s}
    (he : CondEq.mk X [] s (closeCompTerm lhs) (closeCompTerm rhs) ∈ E₁)
    (θ : ∀ t, X t → B.carrier t) {u : msig.Sorts} (c : AlgContext msig B s u) :
    eqStep E₁ B u (c.eval (B.evalTerm θ lhs)) (c.eval (B.evalTerm θ rhs)) :=
  (eqStep_iff _ _ _ _ _).mpr ⟨⟨X, [], s, closeCompTerm lhs, closeCompTerm rhs⟩, he, θ, c,
    fun _ h ↦ List.not_mem_nil.elim h,
    congrArg c.eval (B.expandConstants_eval_equivGroundAddConstants θ lhs).symm,
    congrArg c.eval (B.expandConstants_eval_equivGroundAddConstants θ rhs).symm⟩

/-! ### 2. Concrete Non-Degenerate Witness for `\eqref{poa-comp}` -/

/-- Operation symbols for the non-degenerate `\eqref{poa-comp}` instantiation witness. -/
inductive CwOp : List (Unit ⊕ Unit) → Unit ⊕ Unit → Type where
  | yes : CwOp [] (.inl ())
  | no : CwOp [] (.inl ())
  | c0 : CwOp [] (.inr ())
  | c1 : CwOp [] (.inr ())
  | d : CwOp [] (.inr ())
  | f : CwOp [.inr ()] (.inr ())

private lemma cwOp_arity : ∀ {w s}, CwOp w s →
    (w = [] ∧ (s = .inl () ∨ s = .inr ())) ∨ (w = [.inr ()] ∧ s = .inr ())
  | _, _, .yes | _, _, .no | _, _, .c0 | _, _, .c1 | _, _, .d => Or.inl ⟨rfl, by simp⟩
  | _, _, .f => Or.inr ⟨rfl, rfl⟩

/-- Two-sort `POA` signature (`flag` data sort, `state` system sort) for `compWitnessPOAIso`. -/
@[reducible] def cwSig : POASignature.{0} := ⟨Unit, Unit, CwOp⟩

/-- Empty variable family over `cwSig`. -/
abbrev CwEmptyVars : Unit ⊕ Unit → Type := fun _ ↦ PEmpty

/-- Structural equation `c₀ = c₁` in `cwE0`. -/
@[reducible] def cwEqC0C1 : CondEq cwSig.toMS where
  vars := CwEmptyVars; premises := []; sort := .inr ()
  lhs := .app (cwSig.toMS.injOp CwOp.c0) .nil
  rhs := .app (cwSig.toMS.injOp CwOp.c1) .nil

/-- Executable equation `f(c₁) = c₁` in `cwE1`. -/
@[reducible] def cwEqFC1 : CondEq cwSig.toMS where
  vars := CwEmptyVars; premises := []; sort := .inr ()
  lhs := .app (cwSig.toMS.injOp CwOp.f) (.cons (.app (cwSig.toMS.injOp CwOp.c1) .nil) .nil)
  rhs := .app (cwSig.toMS.injOp CwOp.c1) .nil

/-- Executable equation `f(d) = d` in `cwE1`. -/
@[reducible] def cwEqFD : CondEq cwSig.toMS where
  vars := CwEmptyVars; premises := []; sort := .inr ()
  lhs := .app (cwSig.toMS.injOp CwOp.f) (.cons (.app (cwSig.toMS.injOp CwOp.d) .nil) .nil)
  rhs := .app (cwSig.toMS.injOp CwOp.d) .nil

/-- Conditional transition `(yes = yes) ⇒ (c₁ → d)` in `cwGamma`. -/
@[reducible] def cwRule : CondTrans cwSig where
  vars := CwEmptyVars
  premises := [.inl ⟨.inl (),
    .app (cwSig.toMS.injOp CwOp.yes) .nil,
    .app (cwSig.toMS.injOp CwOp.yes) .nil⟩]
  sort := ()
  lhs := .app (cwSig.toMS.injOp CwOp.c1) .nil
  rhs := .app (cwSig.toMS.injOp CwOp.d) .nil

/-- Nonempty structural equation set `cwE0 = {c₀ = c₁}`. -/
def cwE0 : Set (CondEq cwSig.toMS) := {cwEqC0C1}
/-- Nonempty executable equation set `cwE1 = {f(c₁) = c₁, f(d) = d}`. -/
def cwE1 : Set (CondEq cwSig.toMS) := {cwEqFC1, cwEqFD}
/-- Nonempty conditional transition set `cwGamma = {(yes = yes) ⇒ (c₁ → d)}`. -/
def cwGamma : Set (CondTrans cwSig) := {cwRule}

@[reducible] private def cwE0Alg : MSAlgebra.{0, 0} cwSig.toMS where
  carrier | .inl () => Bool | .inr () => ℕ × Bool
  op {w s} fn args := match w, s, fn, args with
    | _, _, .yes, .nil => true | _, _, .no, .nil => false
    | _, _, .c0, .nil => (0, false) | _, _, .c1, .nil => (0, false)
    | _, _, .d, .nil => (0, true)
    | _, _, .f, .cons (n, b) .nil => (n + 1, b)

private noncomputable def cwReifyNat : ℕ → Bool → GroundTerm cwSig.toMS (.inr ())
  | 0, false => .app CwOp.c1 .nil
  | 0, true => .app CwOp.d .nil
  | n + 1, b => .app CwOp.f (.cons (cwReifyNat n b) .nil)

private noncomputable def cwReify : ∀ u, cwE0Alg.carrier u → GroundTerm cwSig.toMS u
  | .inl (), true => .app CwOp.yes .nil
  | .inl (), false => .app CwOp.no .nil
  | .inr (), (n, b) => cwReifyNat n b

private lemma cwEval_reifyNat (n : ℕ) (b : Bool) :
    cwE0Alg.eval (cwReifyNat n b) = (n, b) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
      simp only [cwReifyNat, MSAlgebra.eval_app]
      change ((cwE0Alg.eval (cwReifyNat n b)).1 + 1, (cwE0Alg.eval (cwReifyNat n b)).2) =
        (n + 1, b)
      rw [ih]

private lemma cwEqCon_reify : ∀ {u : Unit ⊕ Unit} (t : GroundTerm cwSig.toMS u),
    EqCon cwE0 u t (cwReify u (cwE0Alg.eval t)) := by
  refine MSTerm.recOn_term
    (P := fun u t ↦ EqCon cwE0 u t (cwReify u (cwE0Alg.eval t)))
    (fun e ↦ e.elim) (fun fn args ih ↦ ?_)
  match fn, args, ih with
  | .yes, .nil, .nil | .no, .nil, .nil | .c1, .nil, .nil | .d, .nil, .nil => exact .refl _
  | .c0, .nil, .nil =>
      exact EqCon.rule (Set.mem_singleton cwEqC0C1) (fun _ e ↦ e.elim)
        fun _ h ↦ by cases h
  | .f, .cons t' .nil, .cons h .nil => exact .cong CwOp.f (.cons h .nil)

private noncomputable def cwE0Iso : MSIso (initialAlgebra cwE0) cwE0Alg :=
  msIsoOfBijective (initialAlgebra.lift cwE0 (by rintro e rfl _ _; rfl)) fun u ↦ by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ⟨Quot.mk _ (cwReify u y), ?_⟩⟩
    · obtain ⟨t₁, rfl⟩ := Quot.exists_rep q₁; obtain ⟨t₂, rfl⟩ := Quot.exists_rep q₂
      rw [initialAlgebra.lift_mk, initialAlgebra.lift_mk] at hq
      refine Quot.sound ((cwEqCon_reify t₁).trans ?_)
      rw [hq]; exact (cwEqCon_reify t₂).symm
    · rw [initialAlgebra.lift_mk]
      rcases u with ⟨⟩ | ⟨⟩
      · cases y <;> rfl
      · exact cwEval_reifyNat y.1 y.2

private lemma cwAlgContext_eq : ∀ {hole out : Unit ⊕ Unit}
    (c : AlgContext cwSig.toMS cwE0Alg hole out) (hh : hole = .inr ()),
    ∃ k : ℕ, out = .inr () ∧
      ∀ p : cwE0Alg.carrier hole,
        HEq (c.eval p) ((cast (congrArg cwE0Alg.carrier hh) p).1 + k,
          (cast (congrArg cwE0Alg.carrier hh) p).2)
  | _, _, .hole, hh => ⟨0, hh, fun p ↦ by subst hh; exact HEq.rfl⟩
  | _, _, @AlgContext.step _ _ _ w₁ w₂ _ _ fn left sub right, hh => by
      obtain ⟨k, hmid, hk⟩ := cwAlgContext_eq sub hh
      subst hmid
      rcases cwOp_arity fn with ⟨hw, _⟩ | ⟨hw, hs⟩
      · cases left <;> simp at hw
      · cases left with
        | nil =>
            cases right with
            | nil =>
                cases fn with | f =>
                refine ⟨k + 1, rfl, fun p ↦ ?_⟩
                have hp := eq_of_heq (hk p)
                change HEq (cwE0Alg.op CwOp.f (.cons (sub.eval p) .nil)) _
                rw [hp]; exact HEq.rfl
            | cons _ _ => simp at hw
        | cons _ ll => cases ll <;> simp at hw

private noncomputable def cwFCtx : ℕ → AlgContext cwSig.toMS cwE0Alg (.inr ()) (.inr ())
  | 0 => .hole
  | k + 1 => @AlgContext.step cwSig.toMS cwE0Alg (.inr ()) [] [] (.inr ()) (.inr ())
      CwOp.f .nil (cwFCtx k) .nil

private lemma cwFCtx_eval (k : ℕ) (p : ℕ × Bool) :
    (cwFCtx k).eval p = (p.1 + k, p.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cwFCtx, AlgContext.eval_step]
      change (((cwFCtx k).eval p).1 + 1, ((cwFCtx k).eval p).2) = (p.1 + (k + 1), p.2)
      rw [ih]; rfl

private lemma cw_eqStep_alg_iff {u : Unit ⊕ Unit} {x y : cwE0Alg.carrier u} :
    eqStep cwE1 cwE0Alg u x y ↔
      ∃ h : u = .inr (),
        let xb := cast (congrArg cwE0Alg.carrier h) x
        let yb := cast (congrArg cwE0Alg.carrier h) y
        xb.1 = yb.1 + 1 ∧ xb.2 = yb.2 := by
  constructor
  · rintro ⟨e, he, θ, c, _, hx, hy⟩
    rcases he with rfl | rfl
    · obtain ⟨k, rfl, hc⟩ := cwAlgContext_eq c rfl
      have hl : (cwE0Alg.expandConstants θ).eval cwEqFC1.lhs = (1, false) := rfl
      have hr : (cwE0Alg.expandConstants θ).eval cwEqFC1.rhs = (0, false) := rfl
      rw [hl] at hx; rw [hr] at hy
      have hx' : x = (1 + k, false) := hx.trans (eq_of_heq (hc (1, false)))
      have hy' : y = (0 + k, false) := hy.trans (eq_of_heq (hc (0, false)))
      rw [hx', hy']; refine ⟨rfl, ?_, rfl⟩; dsimp; omega
    · obtain ⟨k, rfl, hc⟩ := cwAlgContext_eq c rfl
      have hl : (cwE0Alg.expandConstants θ).eval cwEqFD.lhs = (1, true) := rfl
      have hr : (cwE0Alg.expandConstants θ).eval cwEqFD.rhs = (0, true) := rfl
      rw [hl] at hx; rw [hr] at hy
      have hx' : x = (1 + k, true) := hx.trans (eq_of_heq (hc (1, true)))
      have hy' : y = (0 + k, true) := hy.trans (eq_of_heq (hc (0, true)))
      rw [hx', hy']; refine ⟨rfl, ?_, rfl⟩; dsimp; omega
  · rintro ⟨rfl, hn, hb⟩
    rcases hx_eq : x with ⟨n, b⟩
    rcases hy_eq : y with ⟨m, b'⟩
    simp only [hx_eq, hy_eq, cast_eq] at hn hb
    subst hn; subst hb
    cases b
    · refine (eqStep_iff _ _ _ _ _).mpr ⟨cwEqFC1, Or.inl rfl, fun _ e ↦ e.elim, cwFCtx m,
        (fun _ h ↦ List.not_mem_nil.elim h), ?_, ?_⟩
      · change (m + 1, false) = (cwFCtx m).eval ((cwE0Alg.expandConstants _).eval cwEqFC1.lhs)
        have hl : (cwE0Alg.expandConstants (fun _ (e : PEmpty) ↦ e.elim)).eval cwEqFC1.lhs =
            (1, false) := rfl
        rw [hl, cwFCtx_eval]; exact Prod.ext (Nat.add_comm m 1) rfl
      · change (m, false) = (cwFCtx m).eval ((cwE0Alg.expandConstants _).eval cwEqFC1.rhs)
        have hr : (cwE0Alg.expandConstants (fun _ (e : PEmpty) ↦ e.elim)).eval cwEqFC1.rhs =
            (0, false) := rfl
        rw [hr, cwFCtx_eval]; exact Prod.ext (Nat.zero_add m).symm rfl
    · refine (eqStep_iff _ _ _ _ _).mpr ⟨cwEqFD, Or.inr rfl, fun _ e ↦ e.elim, cwFCtx m,
        (fun _ h ↦ List.not_mem_nil.elim h), ?_, ?_⟩
      · change (m + 1, true) = (cwFCtx m).eval ((cwE0Alg.expandConstants _).eval cwEqFD.lhs)
        have hl : (cwE0Alg.expandConstants (fun _ (e : PEmpty) ↦ e.elim)).eval cwEqFD.lhs =
            (1, true) := rfl
        rw [hl, cwFCtx_eval]; exact Prod.ext (Nat.add_comm m 1) rfl
      · change (m, true) = (cwFCtx m).eval ((cwE0Alg.expandConstants _).eval cwEqFD.rhs)
        have hr : (cwE0Alg.expandConstants (fun _ (e : PEmpty) ↦ e.elim)).eval cwEqFD.rhs =
            (0, true) := rfl
        rw [hr, cwFCtx_eval]; exact Prod.ext (Nat.zero_add m).symm rfl

private lemma cw_alg_isTerminating : IsTerminating cwE1 cwE0Alg := by
  rintro (⟨⟩ | ⟨⟩)
  · exact wf_of_empty fun _ _ h ↦ by obtain ⟨h', _⟩ := cw_eqStep_alg_iff.mp h; cases h'
  · refine Subrelation.wf (fun {y x} h ↦ ?_) (InvImage.wf Prod.fst Nat.lt_wfRel.wf)
    obtain ⟨_, hn, _⟩ := cw_eqStep_alg_iff.mp h
    change y.1 < x.1; exact by have : x.1 = y.1 + 1 := hn; omega

private lemma cw_alg_isConfluent : IsConfluent cwE1 cwE0Alg :=
  cw_alg_isTerminating.isConfluent_of_isLocallyConfluent fun u x y z hxy hxz ↦ by
    obtain ⟨rfl, hxy₁, hxy₂⟩ := cw_eqStep_alg_iff.mp hxy
    obtain ⟨_, hxz₁, hxz₂⟩ := cw_eqStep_alg_iff.mp hxz
    dsimp at hxy₁ hxy₂ hxz₁ hxz₂
    have hyz : y = z := Prod.ext (by omega) (hxy₂.symm.trans hxz₂)
    rw [hyz]; exact ⟨z, .refl, .refl⟩

private lemma cwSysContext_eval : ∀ {hole out : Unit}
    (c : SysAlgContext cwSig cwE0Alg hole out),
    ∃ k : ℕ, ∀ p : cwE0Alg.carrier (.inr hole), c.eval p = (p.1 + k, p.2)
  | _, _, .hole => ⟨0, fun _ ↦ rfl⟩
  | _, _, .step fn left sub right => by
      obtain ⟨k, hk⟩ := cwSysContext_eval sub
      rcases cwOp_arity fn with ⟨hw, _⟩ | ⟨hw, _⟩
      · cases left <;> simp at hw
      · cases left with
        | nil =>
            cases right with
            | nil => cases fn with | f =>
                refine ⟨k + 1, fun p ↦ ?_⟩
                change ((sub.eval p).1 + 1, (sub.eval p).2) = (p.1 + (k + 1), p.2)
                rw [hk p]; exact Prod.ext (Nat.add_assoc _ _ _) rfl
            | cons _ _ => simp at hw
        | cons _ ll => cases ll <;> simp at hw

private noncomputable def cwSCtx : ℕ → SysAlgContext cwSig cwE0Alg () ()
  | 0 => .hole
  | k + 1 => @SysAlgContext.step cwSig cwE0Alg () [] [] () () CwOp.f .nil (cwSCtx k) .nil

private lemma cwSCtx_eval (k : ℕ) (p : ℕ × Bool) :
    (cwSCtx k).eval p = (p.1 + k, p.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cwSCtx, SysAlgContext.eval_step]
      change (((cwSCtx k).eval p).1 + 1, ((cwSCtx k).eval p).2) = (p.1 + (k + 1), p.2)
      rw [ih]; rfl

private lemma cw_rewStep_alg_iff {x y : ℕ × Bool} :
    rewStep cwGamma cwE0Alg () x y ↔ x.1 = y.1 ∧ x.2 = false ∧ y.2 = true := by
  constructor
  · rintro ⟨_, γ, hγ, θ, c, _, _, hx, hy⟩
    rcases hγ with rfl
    obtain ⟨k, hk⟩ := cwSysContext_eval c
    have hl : (cwE0Alg.expandConstants θ).eval cwRule.lhs = (0, false) := rfl
    have hr : (cwE0Alg.expandConstants θ).eval cwRule.rhs = (0, true) := rfl
    rw [hl] at hx; rw [hr] at hy
    have hx' : x = (k, false) := by simpa using hx.trans (hk (0, false))
    have hy' : y = (k, true) := by simpa using hy.trans (hk (0, true))
    rw [hx', hy']; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hn, hx, hy⟩
    have hxy : x = (cwSCtx x.1).eval (0, false) :=
      Prod.ext (by simp [cwSCtx_eval]) (by simp [cwSCtx_eval, hx])
    have hyy : y = (cwSCtx x.1).eval (0, true) :=
      Prod.ext (by simp [cwSCtx_eval, hn]) (by simp [cwSCtx_eval, hy])
    exact ⟨0, cwRule, rfl, fun _ e ↦ e.elim, cwSCtx x.1,
      (fun a ha ↦ by
        change a ∈ POAAtom.eqSet cwRule.premises at ha
        rw [POAAtom.mem_eqSet_iff] at ha
        rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl; rfl),
      (fun a ha ↦ by
        change a ∈ POAAtom.transSet cwRule.premises at ha
        rw [POAAtom.mem_transSet_iff] at ha; cases List.mem_singleton.mp ha),
      hxy, hyy⟩

/-- Non-degenerate concrete instantiation of `operationalDenotationalPOAIso` (`\eqref{poa-comp}`)
with nonempty `E₀`, nonempty `E₁`, nonempty conditional `Γ`, and nontrivial normal-form map
`⟦_⟧ ≠ id`. -/
theorem compWitnessPOAIso :
    ∃ (_ : ∀ e ∈ cwE0, e.IsUnconditional) (_ : ∀ e ∈ cwE1, e.IsUnconditional)
      (hConf : IsConfluent cwE1 (initialAlgebra cwE0))
      (hTerm : IsTerminating cwE1 (initialAlgebra cwE0))
      (hCoh : IsCoherent cwGamma (eqNFHom hConf hTerm)),
      cwE0.Nonempty ∧ cwE1.Nonempty ∧ cwGamma.Nonempty ∧
        (∃ x : (initialAlgebra cwE0).carrier (.inr ()),
          (eqNFHom hConf hTerm (.inr ()) x).1 ≠ x) ∧
        Nonempty (POAIso (rewPOA cwGamma (initialAlgebra (cwE0 ∪ cwE1)))
          (nfPOA cwGamma (eqNFHom hConf hTerm) hCoh)) := by
  have hE₀ : ∀ e ∈ cwE0, e.IsUnconditional := by rintro e rfl; rfl
  have hE₁ : ∀ e ∈ cwE1, e.IsUnconditional := by rintro e (rfl | rfl) <;> rfl
  have hTerm := (msIso_isTerminating_iff cwE0Iso).mpr cw_alg_isTerminating
  have hConf := (msIso_isConfluent_iff cwE0Iso).mpr cw_alg_isConfluent
  have hnf_alg : ∀ x : ℕ × Bool,
      (eqNFHom cw_alg_isConfluent cw_alg_isTerminating (.inr ()) x).1 = (0, x.2) := by
    intro ⟨n, b⟩
    refine congrArg Subtype.val (normalFormOf_unique cw_alg_isConfluent cw_alg_isTerminating ?_
      fun y hy ↦ by obtain ⟨_, hn, _⟩ := cw_eqStep_alg_iff.mp hy; simp at hn)
    induction n with
    | zero => exact .refl
    | succ n ih =>
        refine Relation.ReflTransGen.head ?_ ih
        exact cw_eqStep_alg_iff.mpr ⟨rfl, rfl, rfl⟩
  have hCohAlg : IsCoherent cwGamma (eqNFHom cw_alg_isConfluent cw_alg_isTerminating) := by
    intro ⟨⟩ b₁ b₂ hstep
    obtain ⟨_, hb₁, hb₂⟩ := cw_rewStep_alg_iff.mp hstep
    have hnf1 : (eqNFHom cw_alg_isConfluent cw_alg_isTerminating (.inr ()) b₁).1 = (0, false) :=
      (hnf_alg b₁).trans (congrArg (0, ·) hb₁)
    have hnf2 : eqNFHom cw_alg_isConfluent cw_alg_isTerminating (.inr ()) (0, true) =
        eqNFHom cw_alg_isConfluent cw_alg_isTerminating (.inr ()) b₂ :=
      Subtype.ext ((hnf_alg (0, true)).trans ((hnf_alg b₂).trans (congrArg (0, ·) hb₂)).symm)
    refine .single ⟨(0, true), ?_, hnf2⟩
    rw [hnf1]; exact cw_rewStep_alg_iff.mpr ⟨rfl, rfl, rfl⟩
  have hCoh := (msIso_isCoherent_eqNFHom_iff cwE0Iso hConf hTerm
    cw_alg_isConfluent cw_alg_isTerminating).mpr hCohAlg
  have hYesNF : (initialAlgebra cwE0).op CwOp.yes .nil ∈
      (eqNFAlgebra cwE1 hTerm).subset (.inl ()) := by
    intro y hy
    obtain ⟨hsort, _⟩ := cw_eqStep_alg_iff.mp ((msIso_eqStep_iff cwE0Iso).mp hy)
    cases hsort
  have hNoNF : (initialAlgebra cwE0).op CwOp.no .nil ∈
      (eqNFAlgebra cwE1 hTerm).subset (.inl ()) := by
    intro y hy
    obtain ⟨hsort, _⟩ := cw_eqStep_alg_iff.mp ((msIso_eqStep_iff cwE0Iso).mp hy)
    cases hsort
  have hConst : HasConstPremises cwGamma (eqNFAlgebra cwE1 hTerm) := by
    rintro γ rfl
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · change a ∈ POAAtom.transSet cwRule.premises at ha
      rw [POAAtom.mem_transSet_iff] at ha; cases List.mem_singleton.mp ha
    · change a ∈ POAAtom.eqSet cwRule.premises at ha
      rw [POAAtom.mem_eqSet_iff] at ha
      rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
      exact ⟨CwOp.yes, hYesNF, rfl⟩
  have hYesIso : cwE0Iso.hom (.inl ()) ((initialAlgebra cwE0).op CwOp.yes .nil) = true := by
    rw [cwE0Iso.hom.map_op]; rfl
  have hNoIso : cwE0Iso.hom (.inl ()) ((initialAlgebra cwE0).op CwOp.no .nil) = false := by
    rw [cwE0Iso.hom.map_op]; rfl
  have hNoJunk : HasNoJunk (initialAlgebra cwE0) (eqNFAlgebra cwE1 hTerm) cwGamma := by
    intro u ⟨γ, hγ, a, ha, hua⟩ q
    rcases hγ with rfl
    change a ∈ POAAtom.eqSet cwRule.premises at ha
    rw [POAAtom.mem_eqSet_iff] at ha
    rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
    cases hua
    have hinj : ∀ {x y : (initialAlgebra cwE0).carrier (.inl ())},
        cwE0Iso.hom (.inl ()) x = cwE0Iso.hom (.inl ()) y → x = y := fun h ↦ by
      have h' := congrArg (cwE0Iso.inv (.inl ())) h
      simpa using h'
    cases hval : cwE0Iso.hom (.inl ()) q
    · exact ⟨CwOp.no, hNoNF, hinj (hval.trans hNoIso.symm)⟩
    · exact ⟨CwOp.yes, hYesNF, hinj (hval.trans hYesIso.symm)⟩
  have hNoConf : HasNoConfusion (initialAlgebra cwE0) (eqNFAlgebra cwE1 hTerm) cwGamma := by
    intro u ⟨γ, hγ, a, ha, hua⟩ c₁ c₂ _ _ hne heq
    rcases hγ with rfl
    change a ∈ POAAtom.eqSet cwRule.premises at ha
    rw [POAAtom.mem_eqSet_iff] at ha
    rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
    cases hua
    have heq' := congrArg (cwE0Iso.hom (.inl ())) heq
    cases c₁ <;> cases c₂
    · exact absurd rfl hne
    · rw [hYesIso, hNoIso] at heq'; cases heq'
    · rw [hNoIso, hYesIso] at heq'; cases heq'
    · exact absurd rfl hne
  have hne : (eqNFHom hConf hTerm (.inr ()) (cwE0Iso.inv (.inr ()) (1, false))).1 ≠
      cwE0Iso.inv (.inr ()) (1, false) := by
    intro h
    have h' := congrArg (cwE0Iso.hom (.inr ())) h
    rw [← msIso_eqNFHom_apply_eq cwE0Iso hConf hTerm cw_alg_isConfluent cw_alg_isTerminating,
      cwE0Iso.inv_hom_apply, hnf_alg] at h'
    cases h'
  exact ⟨hE₀, hE₁, hConf, hTerm, hCoh, ⟨cwEqC0C1, rfl⟩, ⟨cwEqFC1, Or.inl rfl⟩, ⟨cwRule, rfl⟩,
    ⟨cwE0Iso.inv (.inr ()) (1, false), hne⟩,
    ⟨operationalDenotationalPOAIso cwGamma hE₀ hE₁ hConf hTerm hCoh hConst hNoJunk hNoConf⟩⟩

end Papers.arxiv_2204_12133

