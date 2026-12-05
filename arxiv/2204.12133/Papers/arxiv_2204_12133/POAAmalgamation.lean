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

public import Papers.arxiv_2204_12133.MSAmalgamation

/-!
# Preordered Signature Pushouts and Model Amalgamation

Formalization of the preordered algebra pushout and model amalgamation theorem from Section 6 of
Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction*
(`arXiv:2204.12133v1`), under standard Lean axioms: explicit quotient pushouts in `POASignature`
(`poaPushout`, `isPushout_poaPushout`), preservation of pushouts by `poaToMSFunctor`
(`isPushout_toMS_of_isPushout`), sort surjectivity (`surj_union_sysSorts_of_isPushout`), and model
and homomorphism amalgamation for arbitrary pushout squares in `POASignature`
(`poa_isAmalgamationSquare_of_isPushout`).

## Main declarations

- `Papers.arxiv_2204_12133.poaPushout`, `Papers.arxiv_2204_12133.poaPushoutInl`,
  `Papers.arxiv_2204_12133.poaPushoutInr`, `Papers.arxiv_2204_12133.poaToMSFunctor`,
  `Papers.arxiv_2204_12133.isPushout_poaPushout`,
  `Papers.arxiv_2204_12133.isPushout_toMS_of_isPushout`,
  `Papers.arxiv_2204_12133.surj_union_sysSorts_of_isPushout`,
  `Papers.arxiv_2204_12133.poa_isAmalgamationSquare_of_isPushout`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 6 (,
  lines 2541–2556):
  - Proposition 6.1 (, `POA` part, lines 2541–2544): `poaPushout`,
    `isPushout_poaPushout`, `poa_isAmalgamationSquare_of_isPushout`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra CategoryTheory CategoryTheory.Limits

universe u v

/-! ### 3. Explicit Quotient Pushouts and Model Amalgamation for POA Signatures -/

/-- Generating pushout relation on disjoint-union data sorts `sig₁.DataSorts ⊕ sig₂.DataSorts`. -/
inductive POAPushoutDataRel {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    sig₁.DataSorts ⊕ sig₂.DataSorts → sig₁.DataSorts ⊕ sig₂.DataSorts → Prop where
  /-- Identifies `φ₁(d)` in the left summand with `φ₂(d)` in the right summand. -/
  | glue (d : sig.DataSorts) : POAPushoutDataRel φ₁ φ₂ (.inl (φ₁.onData d)) (.inr (φ₂.onData d))

/-- Generating pushout relation on disjoint-union system sorts `sig₁.SysSorts ⊕ sig₂.SysSorts`. -/
inductive POAPushoutSysRel {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    sig₁.SysSorts ⊕ sig₂.SysSorts → sig₁.SysSorts ⊕ sig₂.SysSorts → Prop where
  /-- Identifies `φ₁(s)` in the left summand with `φ₂(s)` in the right summand. -/
  | glue (s : sig.SysSorts) : POAPushoutSysRel φ₁ φ₂ (.inl (φ₁.onSys s)) (.inr (φ₂.onSys s))

/-- Data sorts of the canonical `POA` signature pushout. -/
abbrev POAPushoutData {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : Type u := Quot (POAPushoutDataRel φ₁ φ₂)

/-- System sorts of the canonical `POA` signature pushout. -/
abbrev POAPushoutSys {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : Type u := Quot (POAPushoutSysRel φ₁ φ₂)

/-- Left sort map `sig₁.toMS.Sorts → POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂`. -/
def poaPushoutSortInl {sig sig₁ sig₂ : POASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    sig₁.DataSorts ⊕ sig₁.SysSorts → POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂ :=
  Sum.map (fun d ↦ Quot.mk _ (.inl d)) (fun s ↦ Quot.mk _ (.inl s))

/-- Right sort map `sig₂.toMS.Sorts → POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂`. -/
def poaPushoutSortInr {sig sig₁ sig₂ : POASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    sig₂.DataSorts ⊕ sig₂.SysSorts → POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂ :=
  Sum.map (fun d ↦ Quot.mk _ (.inr d)) (fun s ↦ Quot.mk _ (.inr s))

lemma poaPushoutSort_comm {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) (u : sig.DataSorts ⊕ sig.SysSorts) :
    poaPushoutSortInl φ₁ φ₂ (φ₁.toMS.onSort u) = poaPushoutSortInr φ₁ φ₂ (φ₂.toMS.onSort u) := by
  rcases u with d | s
  · exact congrArg Sum.inl (Quot.sound (.glue d))
  · exact congrArg Sum.inr (Quot.sound (.glue s))

/-- Projects a quotient total operation to its `POA` pushout rank. -/
def poaPushoutOpRank {sig sig₁ sig₂ : POASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    MSAPushoutTotalOp φ₁.toMS φ₂.toMS →
      List (POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂) ×
        (POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂) :=
  Quot.lift
    (Sum.elim (fun p ↦ (p.1.map (poaPushoutSortInl φ₁ φ₂), poaPushoutSortInl φ₁ φ₂ p.2.1))
      (fun p ↦ (p.1.map (poaPushoutSortInr φ₁ φ₂), poaPushoutSortInr φ₁ φ₂ p.2.1)))
    (fun _ _ hab ↦ by
      cases hab with
      | glue _ =>
          simp only [Sum.elim_inl, Sum.elim_inr, List.map_map]
          exact Prod.ext (List.map_congr_left fun u _ ↦ poaPushoutSort_comm φ₁ φ₂ u)
            (poaPushoutSort_comm φ₁ φ₂ _))

/-- Canonical quotient pushout signature of a span `φ₁ : sig ⟶ sig₁`, `φ₂ : sig ⟶ sig₂`. -/
def poaPushout {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : POASignature.{u} where
  DataSorts := POAPushoutData φ₁ φ₂; SysSorts := POAPushoutSys φ₁ φ₂
  op w s := { q : MSAPushoutTotalOp φ₁.toMS φ₂.toMS // poaPushoutOpRank φ₁ φ₂ q = (w, s) }

/-- Left cocone leg `sig₁ ⟶ poaPushout φ₁ φ₂`. -/
def poaPushoutInl {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : sig₁ ⟶ poaPushout φ₁ φ₂ where
  onData d := Quot.mk _ (.inl d); onSys s := Quot.mk _ (.inl s)
  onOp {w s} f := ⟨Quot.mk _ (.inl ⟨w, s, f⟩), rfl⟩

/-- Right cocone leg `sig₂ ⟶ poaPushout φ₁ φ₂`. -/
def poaPushoutInr {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : sig₂ ⟶ poaPushout φ₁ φ₂ where
  onData d := Quot.mk _ (.inr d); onSys s := Quot.mk _ (.inr s)
  onOp {w s} f := ⟨Quot.mk _ (.inr ⟨w, s, f⟩), rfl⟩

lemma poaPushout_comm {sig sig₁ sig₂ : POASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    φ₁ ≫ poaPushoutInl φ₁ φ₂ = φ₂ ≫ poaPushoutInr φ₁ φ₂ := by
  refine POASignatureHom.eq_of_toMS_eq ?_
  rw [poaCat_comp_eq, poaCat_comp_eq, POASignatureHom.comp_toMS, POASignatureHom.comp_toMS]
  exact MSASignatureHom.ext_onOp (funext fun u ↦ poaPushoutSort_comm φ₁ φ₂ u) fun f ↦
    (cast_heq _ _).trans ((subtype_op_heq _ _ (Quot.sound (.glue f))).trans (cast_heq _ _).symm)

/-- Forgetful functor `POASignature ⥤ MSASignature` mapping `sig ↦ sig.toMS`. -/
def poaToMSFunctor : POASignature.{u} ⥤ MSASignature.{u} where
  obj sig := sig.toMS; map φ := φ.toMS
  map_id sig := POASignatureHom.id_toMS sig; map_comp φ ψ := POASignatureHom.comp_toMS ψ φ

private lemma isPushout_poaPushout_toMS {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    IsPushout (poaToMSFunctor.map φ₁) (poaToMSFunctor.map φ₂)
      (poaToMSFunctor.map (poaPushoutInl φ₁ φ₂)) (poaToMSFunctor.map (poaPushoutInr φ₁ φ₂)) := by
  refine IsPushout.mk'
    (by rw [← poaToMSFunctor.map_comp, ← poaToMSFunctor.map_comp, poaPushout_comm])
    (fun T χ₁ χ₂ h₁ h₂ ↦ ?_) fun T ψ₁ ψ₂ hcomm ↦ ?_
  · have hsort : χ₁.onSort = χ₂.onSort := funext fun
      | .inl d => Quot.inductionOn d fun
          | .inl d₁ => congrFun (congrArg MSASignatureHom.onSort h₁) (.inl d₁)
          | .inr d₂ => congrFun (congrArg MSASignatureHom.onSort h₂) (.inl d₂)
      | .inr s => Quot.inductionOn s fun
          | .inl s₁ => congrFun (congrArg MSASignatureHom.onSort h₁) (.inr s₁)
          | .inr s₂ => congrFun (congrArg MSASignatureHom.onSort h₂) (.inr s₂)
    refine MSASignatureHom.ext_onOp hsort fun {_ _} ⟨q, hq⟩ ↦ Quot.inductionOn q (fun
      | .inl ⟨_, _, f₁⟩ => fun hq ↦ by
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          exact (cast_heq _ _).symm.trans
            ((MSASignatureHom.congr_heq_onOp h₁ f₁).trans (cast_heq _ _))
      | .inr ⟨_, _, f₂⟩ => fun hq ↦ by
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
          exact (cast_heq _ _).symm.trans
            ((MSASignatureHom.congr_heq_onOp h₂ f₂).trans (cast_heq _ _))) hq
  · let onSort : POAPushoutData φ₁ φ₂ ⊕ POAPushoutSys φ₁ φ₂ → T.Sorts := Sum.elim
      (Quot.lift (Sum.elim (fun d ↦ ψ₁.onSort (.inl d)) (fun d ↦ ψ₂.onSort (.inl d)))
        fun _ _ hab ↦ by cases hab with | glue d => exact msComm_onSort hcomm (.inl d))
      (Quot.lift (Sum.elim (fun s ↦ ψ₁.onSort (.inr s)) (fun s ↦ ψ₂.onSort (.inr s)))
        fun _ _ hab ↦ by cases hab with | glue s => exact msComm_onSort hcomm (.inr s))
    let onTotal := msaPushoutLiftTotalOp φ₁.toMS φ₂.toMS ψ₁ ψ₂ hcomm
    let l : (poaPushout φ₁ φ₂).toMS ⟶ T :=
      { onSort := onSort
        onOp := fun {w s} ⟨q, hq⟩ ↦
          have hrank : ((onTotal q).1, (onTotal q).2.1) = (w.map onSort, onSort s) := by
            revert hq; refine Quot.inductionOn q fun x hq ↦ ?_
            rcases x with ⟨_, _ | _, _⟩ | ⟨_, _ | _, _⟩ <;>
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;> refine Prod.ext ?_ rfl <;>
              exact (List.map_congr_left fun u _ ↦ by cases u <;> rfl).trans List.map_map.symm
          cast (congrArg₂ T.op (Prod.mk.inj hrank).1 (Prod.mk.inj hrank).2) (onTotal q).2.2 }
    exact ⟨l,
      MSASignatureHom.ext_onOp (funext fun | .inl _ => rfl | .inr _ => rfl) fun f ↦
        (cast_heq _ _).trans (cast_heq _ (ψ₁.onOp f)),
      MSASignatureHom.ext_onOp (funext fun | .inl _ => rfl | .inr _ => rfl) fun f ↦
        (cast_heq _ _).trans (cast_heq _ (ψ₂.onOp f))⟩

private def poaPushoutDesc {sig sig₁ sig₂ T : POASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂)
    (ψ₁ : sig₁ ⟶ T) (ψ₂ : sig₂ ⟶ T) (hcomm : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂) : poaPushout φ₁ φ₂ ⟶ T :=
  let onData : POAPushoutData φ₁ φ₂ → T.DataSorts :=
    Quot.lift (Sum.elim ψ₁.onData ψ₂.onData) fun _ _ hab ↦ by
      cases hab with | glue d => exact congrFun (congrArg POASignatureHom.onData hcomm) d
  let onSys : POAPushoutSys φ₁ φ₂ → T.SysSorts :=
    Quot.lift (Sum.elim ψ₁.onSys ψ₂.onSys) fun _ _ hab ↦ by
      cases hab with | glue s => exact congrFun (congrArg POASignatureHom.onSys hcomm) s
  let onSort := Sum.map onData onSys
  have hcommMS : poaToMSFunctor.map φ₁ ≫ poaToMSFunctor.map ψ₁ =
      poaToMSFunctor.map φ₂ ≫ poaToMSFunctor.map ψ₂ := by
    rw [← poaToMSFunctor.map_comp, ← poaToMSFunctor.map_comp, hcomm]
  let onTotal := msaPushoutLiftTotalOp φ₁.toMS φ₂.toMS ψ₁.toMS ψ₂.toMS hcommMS
  { onData := onData, onSys := onSys
    onOp := fun {w s} ⟨q, hq⟩ ↦
      have hrank : ((onTotal q).1, (onTotal q).2.1) = (w.map onSort, onSort s) := by
        revert hq; refine Quot.inductionOn q fun x hq ↦ ?_
        rcases x with ⟨_, _ | _, _⟩ | ⟨_, _ | _, _⟩ <;> rcases Prod.mk.inj hq with ⟨rfl, rfl⟩ <;>
          refine Prod.ext ?_ rfl <;>
          exact (List.map_congr_left fun u _ ↦ by cases u <;> rfl).trans List.map_map.symm
      cast (congrArg₂ T.op (Prod.mk.inj hrank).1 (Prod.mk.inj hrank).2) (onTotal q).2.2 }

/-- The canonical quotient square `(poaPushout φ₁ φ₂, poaPushoutInl, poaPushoutInr)` is a
categorical `IsPushout` in `POASignature.{u}`. -/
theorem isPushout_poaPushout {sig sig₁ sig₂ : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    IsPushout φ₁ φ₂ (poaPushoutInl φ₁ φ₂) (poaPushoutInr φ₁ φ₂) := by
  refine IsPushout.mk' (poaPushout_comm φ₁ φ₂) (fun T χ₁ χ₂ h₁ h₂ ↦ ?_) fun T ψ₁ ψ₂ hcomm ↦ ?_
  · exact POASignatureHom.eq_of_toMS_eq ((isPushout_poaPushout_toMS φ₁ φ₂).hom_ext
      ((poaToMSFunctor.map_comp _ _).symm.trans
        ((congrArg poaToMSFunctor.map h₁).trans (poaToMSFunctor.map_comp _ _)))
      ((poaToMSFunctor.map_comp _ _).symm.trans
        ((congrArg poaToMSFunctor.map h₂).trans (poaToMSFunctor.map_comp _ _))))
  · refine ⟨poaPushoutDesc φ₁ φ₂ ψ₁ ψ₂ hcomm, POASignatureHom.eq_of_toMS_eq ?_,
      POASignatureHom.eq_of_toMS_eq ?_⟩
    · rw [poaCat_comp_eq, POASignatureHom.comp_toMS]
      exact MSASignatureHom.ext_onOp (funext fun | .inl _ => rfl | .inr _ => rfl) fun f ↦
        (cast_heq _ _).trans (cast_heq _ (ψ₁.onOp f))
    · rw [poaCat_comp_eq, POASignatureHom.comp_toMS]
      exact MSASignatureHom.ext_onOp (funext fun | .inl _ => rfl | .inr _ => rfl) fun f ↦
        (cast_heq _ _).trans (cast_heq _ (ψ₂.onOp f))

/-- The underlying `MSA` square of a `POA` signature pushout is a pushout in `MSASignature.{u}`. -/
theorem isPushout_toMS_of_isPushout {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) :
    IsPushout (poaToMSFunctor.map φ₁) (poaToMSFunctor.map φ₂)
      (poaToMSFunctor.map θ₁) (poaToMSFunctor.map θ₂) :=
  isPushout_map_of_canonical poaToMSFunctor (isPushout_poaPushout φ₁ φ₂)
    (isPushout_poaPushout_toMS φ₁ φ₂) hpo

/-- Every system sort of a `POA` signature pushout lies in the image of `θ₁.onSys` or `θ₂.onSys`. -/
theorem surj_union_sysSorts_of_isPushout {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) (s' : sig'.SysSorts) :
    (∃ s₁ : sig₁.SysSorts, θ₁.onSys s₁ = s') ∨ (∃ s₂ : sig₂.SysSorts, θ₂.onSys s₂ = s') := by
  let hpo₀ := isPushout_poaPushout φ₁ φ₂
  let e : poaPushout φ₁ φ₂ ≅ sig' := hpo₀.isoIsPushout _ _ hpo
  have he1 : ∀ s₁, e.hom.onSys (Quot.mk _ (.inl s₁)) = θ₁.onSys s₁ := fun s₁ ↦
    congrFun (congrArg POASignatureHom.onSys (hpo₀.inl_isoIsPushout_hom _ _ hpo)) s₁
  have he2 : ∀ s₂, e.hom.onSys (Quot.mk _ (.inr s₂)) = θ₂.onSys s₂ := fun s₂ ↦
    congrFun (congrArg POASignatureHom.onSys (hpo₀.inr_isoIsPushout_hom _ _ hpo)) s₂
  have hinv := congrFun (congrArg POASignatureHom.onSys e.inv_hom_id) s'
  obtain ⟨s₁ | s₂, hx⟩ := Quot.exists_rep (e.inv.onSys s')
  · exact Or.inl ⟨s₁, (he1 s₁).symm.trans ((congrArg e.hom.onSys hx).trans hinv)⟩
  · exact Or.inr ⟨s₂, (he2 s₂).symm.trans ((congrArg e.hom.onSys hx).trans hinv)⟩

private lemma pull_pointwiseRel {sig₀ sig' : POASignature.{u}} (θ : sig₀ ⟶ sig')
    {B' : MSAlgebra.{u, v} sig'.toMS}
    {hle : ∀ s' : sig'.SysSorts, Preorder (B'.carrier (.inr s'))} :
    ∀ {l : List (sig₀.DataSorts ⊕ sig₀.SysSorts)} (a b : ArgList (B'.reduct θ.toMS).carrier l),
      PointwiseRel sig' B'.carrier hle
        (a.mapSort θ.toMS.onSort (fun _ x ↦ x)) (b.mapSort θ.toMS.onSort (fun _ x ↦ x)) →
      PointwiseRel sig₀ (B'.reduct θ.toMS).carrier (fun s ↦ hle (θ.onSys s)) a b
  | [], .nil, .nil, _ => .nil
  | u :: _, .cons _ as, .cons _ bs, h => by
      cases h with
      | cons h₀ hrest => exact .cons (by cases u <;> exact h₀) (pull_pointwiseRel θ as bs hrest)

private lemma poa_mono_transport {sig₀ : POASignature.{u}} {M : POAlgebra.{u, v} sig₀}
    {A : MSAlgebra.{u, v} sig₀.toMS} (hA : A = M.toMS)
    {L : ∀ s : sig₀.SysSorts, Preorder (A.carrier (.inr s))} (hL : ∀ s, HEq (L s) (M.le s))
    {w : List (sig₀.DataSorts ⊕ sig₀.SysSorts)} {s₀ : sig₀.SysSorts}
    (f : sig₀.op w (.inr s₀)) {ax ay : ArgList A.carrier w}
    (hrel : PointwiseRel sig₀ A.carrier L ax ay) : (L s₀).le (A.op f ax) (A.op f ay) := by
  subst hA; have hLeq : L = M.le := funext fun s ↦ eq_of_heq (hL s)
  subst hLeq; exact M.monotone f hrel

private lemma poa_le_heq_of_eq {sig₀ : POASignature.{u}} {P Q : POAlgebra.{u, v} sig₀}
    (hPQ : P = Q) (s : sig₀.SysSorts) : HEq (P.le s) (Q.le s) := by subst hPQ; rfl

/-- Any pushout square in `POASignature.{u}` is a `POA` model amalgamation square in every model
universe `v`. -/
theorem poa_isAmalgamationSquare_of_isPushout {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) : IsPOAAmalgamationSquare.{u, v} φ₁ φ₂ θ₁ θ₂ := by
  have hms : IsMSAmalgamationSquare.{u, v} φ₁.toMS φ₂.toMS θ₁.toMS θ₂.toMS :=
    msa_isAmalgamationSquare_of_isPushout (isPushout_toMS_of_isPushout hpo)
  let hpo₀ := isPushout_poaPushout φ₁ φ₂
  let e : poaPushout φ₁ φ₂ ≅ sig' := hpo₀.isoIsPushout _ _ hpo
  have he1 := hpo₀.inl_isoIsPushout_hom _ _ hpo; have he2 := hpo₀.inr_isoIsPushout_hom _ _ hpo
  have he1i := hpo₀.inl_isoIsPushout_inv _ _ hpo; have he2i := hpo₀.inr_isoIsPushout_inv _ _ hpo
  have hhom_inv : e.hom.comp e.inv = POASignatureHom.id sig' := e.inv_hom_id
  refine ⟨hpo.w, fun M₁ M₂ hM ↦ ?_, fun M' N' h₁ h₂ hagree ↦ ?_⟩
  · obtain ⟨B', ⟨hB1, hB2⟩, hB_uniq⟩ :=
      hms.amalgamate_model M₁.toMS M₂.toMS (congrArg POAlgebra.toMS hM)
    let carrierSys : POAPushoutSys φ₁ φ₂ → Type v := fun q ↦ B'.carrier (.inr (e.hom.onSys q))
    let leQ (q : POAPushoutSys φ₁ φ₂) : Preorder (carrierSys q) :=
      Quot.hrecOn q (motive := fun q ↦ Preorder (carrierSys q))
        (fun
          | .inl s₁ => cast (congrArg Preorder (by
              rw [← congrFun (congrArg MSAlgebra.carrier hB1) (.inr s₁)]
              exact congrArg (fun t ↦ B'.carrier (.inr t))
                (congrFun (congrArg POASignatureHom.onSys he1) s₁).symm)) (M₁.le s₁)
          | .inr s₂ => cast (congrArg Preorder (by
              rw [← congrFun (congrArg MSAlgebra.carrier hB2) (.inr s₂)]
              exact congrArg (fun t ↦ B'.carrier (.inr t))
                (congrFun (congrArg POASignatureHom.onSys he2) s₂).symm)) (M₂.le s₂))
        fun _ _ hab ↦ by
          cases hab with
          | glue s => exact (cast_heq _ _).trans ((poa_le_heq_of_eq hM s).trans (cast_heq _ _).symm)
    let hle_rel : ∀ s' : sig'.SysSorts, Preorder (B'.carrier (.inr s')) := fun s' ↦
      cast (congrArg (fun t ↦ Preorder (B'.carrier (.inr t)))
        (congrFun (congrArg POASignatureHom.onSys hhom_inv) s')) (leQ (e.inv.onSys s'))
    have hle1 : ∀ s₁, HEq (hle_rel (θ₁.onSys s₁)) (M₁.le s₁) := fun s₁ ↦ by
      have hs1 : e.inv.onSys (θ₁.onSys s₁) = Quot.mk _ (.inl s₁) :=
        congrFun (congrArg POASignatureHom.onSys he1i) s₁
      have hq : HEq (leQ (e.inv.onSys (θ₁.onSys s₁))) (leQ (Quot.mk _ (.inl s₁))) := by rw [hs1]
      exact (cast_heq _ _).trans (hq.trans (cast_heq _ (M₁.le s₁)))
    have hle2 : ∀ s₂, HEq (hle_rel (θ₂.onSys s₂)) (M₂.le s₂) := fun s₂ ↦ by
      have hs2 : e.inv.onSys (θ₂.onSys s₂) = Quot.mk _ (.inr s₂) :=
        congrFun (congrArg POASignatureHom.onSys he2i) s₂
      have hq : HEq (leQ (e.inv.onSys (θ₂.onSys s₂))) (leQ (Quot.mk _ (.inr s₂))) := by rw [hs2]
      exact (cast_heq _ _).trans (hq.trans (cast_heq _ (M₂.le s₂)))
    have hmono : ∀ {w' : List (sig'.DataSorts ⊕ sig'.SysSorts)} {s' : sig'.SysSorts}
        (f' : sig'.op w' (.inr s')) (xs ys : ArgList B'.carrier w'),
        PointwiseRel sig' B'.carrier hle_rel xs ys →
        (hle_rel s').le (B'.op f' xs) (B'.op f' ys) := by
      intro w' s' f' xs ys hxy
      rcases hinv_f : e.inv.onOp f' with ⟨q, hq⟩; obtain ⟨x, rfl⟩ := Quot.exists_rep q
      have hfeq : HEq (e.hom.onOp (e.inv.onOp f')) f' := by
        have h1 := MSASignatureHom.congr_heq_onOp (congrArg POASignatureHom.toMS hhom_inv) f'
        rw [POASignatureHom.comp_toMS, POASignatureHom.id_toMS] at h1
        exact (cast_heq _ _).symm.trans (h1.trans (cast_heq _ _))
      have hid_sort : e.hom.toMS.onSort ∘ e.inv.toMS.onSort = _root_.id := congrArg
        MSASignatureHom.onSort ((POASignatureHom.comp_toMS e.hom e.inv).symm.trans
          ((congrArg POASignatureHom.toMS hhom_inv).trans (POASignatureHom.id_toMS sig')))
      have hfn_hom : ∀ {l₁ l₂ t₁ t₂} (hl : l₁ = l₂) (ht : t₁ = t₂)
          {g₁ : (poaPushout φ₁ φ₂).op l₁ t₁} {g₂ : (poaPushout φ₁ φ₂).op l₂ t₂},
          HEq g₁ g₂ → HEq (e.hom.onOp g₁) (e.hom.onOp g₂) := by
        intro _ _ _ _ hl ht _ _ hg; subst hl; subst ht; cases eq_of_heq hg; rfl
      have hmono_leg : ∀ {sig₀ : POASignature.{u}} (θ : sig₀ ⟶ sig')
          (ι : sig₀ ⟶ poaPushout φ₁ φ₂) (he₀ : ι ≫ e.hom = θ)
          {M₀ : POAlgebra.{u, v} sig₀} (hB₀ : B'.reduct θ.toMS = M₀.toMS)
          (hle₀ : ∀ s₀, HEq (hle_rel (θ.onSys s₀)) (M₀.le s₀))
          {w₀ : List (sig₀.DataSorts ⊕ sig₀.SysSorts)} {s₀ : sig₀.SysSorts}
          (f₀ : sig₀.op w₀ (.inr s₀)),
          w₀.map ι.toMS.onSort = w'.map e.inv.toMS.onSort →
          Sum.inr (ι.onSys s₀) = e.inv.toMS.onSort (.inr s') →
          HEq (ι.onOp f₀) (e.inv.onOp f') → (hle_rel s').le (B'.op f' xs) (B'.op f' ys) := by
        intro sig₀ θ ι he₀ M₀ hB₀ hle₀ w₀ s₀ f₀ hqw hqs hsub
        have hw₀ : w₀.map θ.toMS.onSort = w' := by
          have h1 := congrArg (List.map e.hom.toMS.onSort) hqw; simp only [List.map_map] at h1
          have hl : List.map (e.hom.toMS.onSort ∘ ι.toMS.onSort) w₀ = w₀.map θ.toMS.onSort :=
            List.map_congr_left fun u _ ↦ congrFun (congrArg MSASignatureHom.onSort
              ((POASignatureHom.comp_toMS e.hom ι).symm.trans
                (congrArg POASignatureHom.toMS he₀))) u
          rw [← hl, h1, hid_sort, List.map_id]
        have hs₀ : θ.onSys s₀ = s' :=
          (congrFun (congrArg POASignatureHom.onSys he₀) s₀).symm.trans
            ((congrArg e.hom.onSys (Sum.inr.inj hqs)).trans
              (congrFun (congrArg POASignatureHom.onSys hhom_inv) s'))
        have hf₀ : HEq (θ.onOp f₀) f' := by
          have h1 := MSASignatureHom.congr_heq_onOp (congrArg POASignatureHom.toMS he₀) f₀
          rw [poaCat_comp_eq, POASignatureHom.comp_toMS] at h1
          exact ((cast_heq _ _).symm.trans h1).symm.trans ((hfn_hom hqw hqs hsub).trans hfeq)
        subst hw₀; subst hs₀; cases eq_of_heq hf₀
        let ix := argList_mapSort_inv θ.toMS.onSort xs
        let iy := argList_mapSort_inv θ.toMS.onSort ys
        rw [← ix.2, ← iy.2] at hxy ⊢
        exact poa_mono_transport hB₀ hle₀ f₀ (pull_pointwiseRel θ ix.1 iy.1 hxy)
      rcases x with ⟨w₁, d₁ | s₁, f₁⟩ | ⟨w₂, d₂ | s₂, f₂⟩
      · cases (Prod.mk.inj hq).2
      · exact hmono_leg θ₁ (poaPushoutInl φ₁ φ₂) he1 hB1 hle1 f₁ (Prod.mk.inj hq).1
          (Prod.mk.inj hq).2 (by rw [hinv_f]; exact subtype_op_heq _ _ rfl)
      · cases (Prod.mk.inj hq).2
      · exact hmono_leg θ₂ (poaPushoutInr φ₁ φ₂) he2 hB2 hle2 f₂ (Prod.mk.inj hq).1
          (Prod.mk.inj hq).2 (by rw [hinv_f]; exact subtype_op_heq _ _ rfl)
    let M' : POAlgebra.{u, v} sig' := ⟨B', hle_rel, fun f xs ys h ↦ hmono f xs ys h⟩
    have hiff_pre : ∀ {α β : Type v} (hαβ : α = β) {p : Preorder α} {q : Preorder β},
        HEq p q → ∀ (a b : α), p.le a b ↔ q.le (cast hαβ a) (cast hαβ b) := by
      intro α β hαβ p q hpq a b; subst hαβ; cases eq_of_heq hpq; exact Iff.rfl
    have hM'1 : M'.reduct θ₁ = M₁ := POAlgebra.ext' hB1 fun s₁ ↦
      hiff_pre (congrArg (fun M : MSAlgebra.{u, v} sig₁.toMS ↦ M.carrier (.inr s₁)) hB1) (hle1 s₁)
    have hM'2 : M'.reduct θ₂ = M₂ := POAlgebra.ext' hB2 fun s₂ ↦
      hiff_pre (congrArg (fun M : MSAlgebra.{u, v} sig₂.toMS ↦ M.carrier (.inr s₂)) hB2) (hle2 s₂)
    refine ⟨M', ⟨hM'1, hM'2⟩, fun N' ⟨hN1, hN2⟩ ↦ ?_⟩
    have hNms := hB_uniq N'.toMS ⟨congrArg POAlgebra.toMS hN1, congrArg POAlgebra.toMS hN2⟩
    refine POAlgebra.ext' hNms fun s' x y ↦ ?_
    rcases surj_union_sysSorts_of_isPushout hpo s' with ⟨s₁, rfl⟩ | ⟨s₂, rfl⟩
    · exact hiff_pre (congrArg (fun P : POAlgebra.{u, v} sig₁ ↦ P.toMS.carrier (.inr s₁))
        (hN1.trans hM'1.symm)) (poa_le_heq_of_eq (hN1.trans hM'1.symm) s₁) x y
    · exact hiff_pre (congrArg (fun P : POAlgebra.{u, v} sig₂ ↦ P.toMS.carrier (.inr s₂))
        (hN2.trans hM'2.symm)) (poa_le_heq_of_eq (hN2.trans hM'2.symm) s₂) x y
  · obtain ⟨hMS, ⟨hh1, hh2⟩, hMS_uniq⟩ :=
      hms.amalgamate_hom M'.toMS N'.toMS h₁.toMS h₂.toMS hagree
    let h' : POAHom M' N' :=
      { toMS := hMS
        monotone' := fun s' {x y} hxy ↦ by
          rcases surj_union_sysSorts_of_isPushout hpo s' with ⟨s₁, rfl⟩ | ⟨s₂, rfl⟩
          · have hx := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun (Sum.inr s₁)) hh1)
            change (N'.le (θ₁.onSys s₁)).le ((hMS.reduct θ₁.toMS).toFun (Sum.inr s₁) x)
              ((hMS.reduct θ₁.toMS).toFun (Sum.inr s₁) y)
            rw [hx x, hx y]; exact h₁.monotone s₁ hxy
          · have hx := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun (Sum.inr s₂)) hh2)
            change (N'.le (θ₂.onSys s₂)).le ((hMS.reduct θ₂.toMS).toFun (Sum.inr s₂) x)
              ((hMS.reduct θ₂.toMS).toFun (Sum.inr s₂) y)
            rw [hx x, hx y]; exact h₂.monotone s₂ hxy }
    exact ⟨h', ⟨POAHom.ext hh1, POAHom.ext hh2⟩, fun k ⟨hk1, hk2⟩ ↦
      POAHom.ext (hMS_uniq k.toMS ⟨congrArg POAHom.toMS hk1, congrArg POAHom.toMS hk2⟩)⟩


end Papers.arxiv_2204_12133
