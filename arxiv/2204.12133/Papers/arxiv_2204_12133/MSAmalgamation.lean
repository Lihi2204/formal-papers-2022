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

public import Papers.arxiv_2204_12133.Rewriting
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Many-Sorted Signature Pushouts and Model Amalgamation Squares

Formalization of the many-sorted algebra amalgamation foundation for Section 6
of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`),
under standard Lean axioms: model and homomorphism amalgamation squares (`IsMSAmalgamationSquare`,
`IsPOAAmalgamationSquare`), explicit quotient pushouts of `MSASignature` (`msaPushout`), and
model amalgamation for arbitrary pushout squares in `MSASignature`
(`msa_isAmalgamationSquare_of_isPushout`).

## Main declarations

- `Papers.arxiv_2204_12133.msComm_onSort`, `Papers.arxiv_2204_12133.poaComm_onSort`,
  `Papers.arxiv_2204_12133.IsMSAmalgamationSquare`,
  `Papers.arxiv_2204_12133.IsPOAAmalgamationSquare`
- `Papers.arxiv_2204_12133.msaPushout`, `Papers.arxiv_2204_12133.msaPushoutInl`,
  `Papers.arxiv_2204_12133.msaPushoutInr`, `Papers.arxiv_2204_12133.isPushout_msaPushout`,
  `Papers.arxiv_2204_12133.msa_isAmalgamationSquare_of_isPushout`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 6 (,
  lines 2494–2556):
  - Model amalgamation squares (lines 2515–2534): `IsMSAmalgamationSquare`,
    `IsPOAAmalgamationSquare`.
  - Proposition 6.1 (, `MSA` part, lines 2541–2544): `msaPushout`,
    `isPushout_msaPushout`, `msa_isAmalgamationSquare_of_isPushout`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra CategoryTheory CategoryTheory.Limits

universe u v

/-! ### 1. Model Amalgamation Squares -/

/-- Pointwise sort equality `θ₁(φ₁(s)) = θ₂(φ₂(s))` extracted from `φ₁ ≫ θ₁ = φ₂ ≫ θ₂`. -/
lemma msComm_onSort {sig sig₁ sig₂ sig' : MSASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hcomm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂) (s : sig.Sorts) :
    θ₁.onSort (φ₁.onSort s) = θ₂.onSort (φ₂.onSort s) :=
  congrFun (congrArg MSASignatureHom.onSort hcomm) s

/-- Pointwise sort equality `θ₁.toMS(φ₁.toMS(u)) = θ₂.toMS(φ₂.toMS(u))` from `φ₁ ≫ θ₁ = φ₂ ≫ θ₂`. -/
lemma poaComm_onSort {sig sig₁ sig₂ sig' : POASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hcomm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂) (u : sig.DataSorts ⊕ sig.SysSorts) :
    θ₁.toMS.onSort (φ₁.toMS.onSort u) = θ₂.toMS.onSort (φ₂.toMS.onSort u) := by
  have hms : θ₁.toMS.comp φ₁.toMS = θ₂.toMS.comp φ₂.toMS := by
    rw [← POASignatureHom.comp_toMS, ← POASignatureHom.comp_toMS]
    exact congrArg POASignatureHom.toMS hcomm
  exact congrFun (congrArg MSASignatureHom.onSort hms) u

/-- A commutative square of `MSA` signature morphisms is a model amalgamation square in model
universe `v` when compatible models `M₁, M₂` amalgamate uniquely to `M'` with literal reduct
equalities, and compatible homomorphisms `h₁, h₂` between reducts amalgamate uniquely to `h'`. -/
structure IsMSAmalgamationSquare {sig sig₁ sig₂ sig' : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) (θ₁ : sig₁ ⟶ sig') (θ₂ : sig₂ ⟶ sig') : Prop where
  /-- Commutativity of the signature square `θ₁ ∘ φ₁ = θ₂ ∘ φ₂`. -/
  comm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂
  /-- Unique amalgamation of mutually consistent `MSA` algebras. -/
  amalgamate_model : ∀ (M₁ : MSAlgebra.{u, v} sig₁) (M₂ : MSAlgebra.{u, v} sig₂),
    M₁.reduct φ₁ = M₂.reduct φ₂ →
      ∃! M' : MSAlgebra.{u, v} sig', M'.reduct θ₁ = M₁ ∧ M'.reduct θ₂ = M₂
  /-- Unique amalgamation of mutually consistent `MSA` homomorphisms. -/
  amalgamate_hom : ∀ (M' N' : MSAlgebra.{u, v} sig')
    (h₁ : MSHom (M'.reduct θ₁) (N'.reduct θ₁)) (h₂ : MSHom (M'.reduct θ₂) (N'.reduct θ₂)),
    (∀ (s : sig.Sorts) (x : M'.carrier (θ₁.onSort (φ₁.onSort s))),
      cast (congrArg N'.carrier (msComm_onSort comm s)) (h₁ (φ₁.onSort s) x) =
        h₂ (φ₂.onSort s) (cast (congrArg M'.carrier (msComm_onSort comm s)) x)) →
      ∃! h' : MSHom M' N', h'.reduct θ₁ = h₁ ∧ h'.reduct θ₂ = h₂

/-- A commutative square of `POA` signature morphisms is a model amalgamation square in model
universe `v` when compatible preordered algebras `M₁, M₂` amalgamate uniquely to `M'`, and
compatible `POA` homomorphisms `h₁, h₂` between reducts amalgamate uniquely to `h'`. -/
structure IsPOAAmalgamationSquare {sig sig₁ sig₂ sig' : POASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) (θ₁ : sig₁ ⟶ sig') (θ₂ : sig₂ ⟶ sig') : Prop where
  /-- Commutativity of the `POA` signature square `θ₁ ∘ φ₁ = θ₂ ∘ φ₂`. -/
  comm : φ₁ ≫ θ₁ = φ₂ ≫ θ₂
  /-- Unique amalgamation of mutually consistent `POA` algebras. -/
  amalgamate_model : ∀ (M₁ : POAlgebra.{u, v} sig₁) (M₂ : POAlgebra.{u, v} sig₂),
    M₁.reduct φ₁ = M₂.reduct φ₂ →
      ∃! M' : POAlgebra.{u, v} sig', M'.reduct θ₁ = M₁ ∧ M'.reduct θ₂ = M₂
  /-- Unique amalgamation of mutually consistent `POA` homomorphisms. -/
  amalgamate_hom : ∀ (M' N' : POAlgebra.{u, v} sig')
    (h₁ : POAHom (M'.reduct θ₁) (N'.reduct θ₁)) (h₂ : POAHom (M'.reduct θ₂) (N'.reduct θ₂)),
    (∀ (s : sig.DataSorts ⊕ sig.SysSorts)
        (x : M'.toMS.carrier (θ₁.toMS.onSort (φ₁.toMS.onSort s))),
      cast (congrArg N'.toMS.carrier (poaComm_onSort comm s)) (h₁ (φ₁.toMS.onSort s) x) =
        h₂ (φ₂.toMS.onSort s) (cast (congrArg M'.toMS.carrier (poaComm_onSort comm s)) x)) →
      ∃! h' : POAHom M' N', h'.reduct θ₁ = h₁ ∧ h'.reduct θ₂ = h₂

/-! ### 2. Explicit Quotient Pushouts and Model Amalgamation for MSA Signatures -/

lemma msaCat_comp_eq {sig₁ sig₂ sig₃ : MSASignature.{u}}
    (φ : sig₁ ⟶ sig₂) (ψ : sig₂ ⟶ sig₃) : φ ≫ ψ = ψ.comp φ := rfl
lemma msaCat_id_eq (sig : MSASignature.{u}) :
    (𝟙 sig : sig ⟶ sig) = MSASignatureHom.id sig := rfl
lemma poaCat_comp_eq {sig₁ sig₂ sig₃ : POASignature.{u}}
    (φ : sig₁ ⟶ sig₂) (ψ : sig₂ ⟶ sig₃) : φ ≫ ψ = ψ.comp φ := rfl
lemma poaCat_id_eq (sig : POASignature.{u}) :
    (𝟙 sig : sig ⟶ sig) = POASignatureHom.id sig := rfl

lemma isPushout_map_of_canonical {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) {X A B P₀ P : C} {f : X ⟶ A} {g : X ⟶ B}
    {i₁ : A ⟶ P₀} {i₂ : B ⟶ P₀} {j₁ : A ⟶ P} {j₂ : B ⟶ P}
    (hpo₀ : IsPushout f g i₁ i₂) (hpoF : IsPushout (F.map f) (F.map g) (F.map i₁) (F.map i₂))
    (hpo : IsPushout f g j₁ j₂) : IsPushout (F.map f) (F.map g) (F.map j₁) (F.map j₂) := by
  let e : P₀ ≅ P := hpo₀.isoIsPushout _ _ hpo
  let eF := F.mapIso e
  have he1 : F.map i₁ ≫ eF.hom = F.map j₁ := by
    rw [Functor.mapIso_hom, ← F.map_comp, hpo₀.inl_isoIsPushout_hom _ _ hpo]
  have he2 : F.map i₂ ≫ eF.hom = F.map j₂ := by
    rw [Functor.mapIso_hom, ← F.map_comp, hpo₀.inr_isoIsPushout_hom _ _ hpo]
  refine IsPushout.mk' (by rw [← F.map_comp, ← F.map_comp, hpo.w]) (fun W χ₁ χ₂ h₁ h₂ ↦ ?_) ?_
  · refine (Iso.cancel_iso_hom_left eF χ₁ χ₂).mp ?_
    exact hpoF.hom_ext (by rw [← Category.assoc, he1, h₁, ← he1, Category.assoc])
      (by rw [← Category.assoc, he2, h₂, ← he2, Category.assoc])
  · intro W ψ₁ ψ₂ hcomm
    obtain ⟨l, hl1, hl2⟩ := hpoF.exists_desc ψ₁ ψ₂ hcomm
    have he1i : F.map j₁ ≫ eF.inv = F.map i₁ := by
      rw [← he1, Category.assoc, eF.hom_inv_id, Category.comp_id]
    have he2i : F.map j₂ ≫ eF.inv = F.map i₂ := by
      rw [← he2, Category.assoc, eF.hom_inv_id, Category.comp_id]
    exact ⟨eF.inv ≫ l, by rw [← Category.assoc, he1i, hl1], by rw [← Category.assoc, he2i, hl2]⟩

/-- Generating pushout relation on disjoint-union sorts `sig₁.Sorts ⊕ sig₂.Sorts`. -/
inductive MSAPushoutSortRel {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    sig₁.Sorts ⊕ sig₂.Sorts → sig₁.Sorts ⊕ sig₂.Sorts → Prop where
  /-- Identifies `φ₁(s)` in the left summand with `φ₂(s)` in the right summand. -/
  | glue (s : sig.Sorts) : MSAPushoutSortRel φ₁ φ₂ (.inl (φ₁.onSort s)) (.inr (φ₂.onSort s))

/-- Sort type of the canonical pushout of `φ₁ : sig ⟶ sig₁` and `φ₂ : sig ⟶ sig₂`. -/
abbrev MSAPushoutSorts {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : Type u := Quot (MSAPushoutSortRel φ₁ φ₂)

/-- Left sort injection into `MSAPushoutSorts φ₁ φ₂`. -/
def msaPushoutSortInl {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) (s₁ : sig₁.Sorts) : MSAPushoutSorts φ₁ φ₂ :=
  Quot.mk _ (.inl s₁)

/-- Right sort injection into `MSAPushoutSorts φ₁ φ₂`. -/
def msaPushoutSortInr {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) (s₂ : sig₂.Sorts) : MSAPushoutSorts φ₁ φ₂ :=
  Quot.mk _ (.inr s₂)

lemma msaPushoutSort_comm {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) (s : sig.Sorts) :
    msaPushoutSortInl φ₁ φ₂ (φ₁.onSort s) = msaPushoutSortInr φ₁ φ₂ (φ₂.onSort s) :=
  Quot.sound (.glue s)

/-- Generating pushout relation on total operation symbols `sig₁.TotalOp ⊕ sig₂.TotalOp`. -/
inductive MSAPushoutOpRel {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    sig₁.TotalOp ⊕ sig₂.TotalOp → sig₁.TotalOp ⊕ sig₂.TotalOp → Prop where
  /-- Identifies `φ₁(f)` in the left summand with `φ₂(f)` in the right summand. -/
  | glue {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op w s) :
      MSAPushoutOpRel φ₁ φ₂ (.inl ⟨w.map φ₁.onSort, φ₁.onSort s, φ₁.onOp f⟩)
        (.inr ⟨w.map φ₂.onSort, φ₂.onSort s, φ₂.onOp f⟩)

/-- Quotient of total operation symbols for the canonical `MSA` signature pushout. -/
abbrev MSAPushoutTotalOp {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : Type u := Quot (MSAPushoutOpRel φ₁ φ₂)

/-- Projects a quotient operation symbol to its `(inputSorts, outputSort)` rank. -/
def msaPushoutOpRank {sig sig₁ sig₂ : MSASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    MSAPushoutTotalOp φ₁ φ₂ → List (MSAPushoutSorts φ₁ φ₂) × MSAPushoutSorts φ₁ φ₂ :=
  Quot.lift
    (Sum.elim (fun p ↦ (p.1.map (msaPushoutSortInl φ₁ φ₂), msaPushoutSortInl φ₁ φ₂ p.2.1))
      (fun p ↦ (p.1.map (msaPushoutSortInr φ₁ φ₂), msaPushoutSortInr φ₁ φ₂ p.2.1)))
    (fun _ _ hab ↦ by
      cases hab with
      | glue _ =>
          simp only [Sum.elim_inl, Sum.elim_inr, List.map_map]
          exact Prod.ext (List.map_congr_left fun s _ ↦ msaPushoutSort_comm φ₁ φ₂ s)
            (msaPushoutSort_comm φ₁ φ₂ _))

/-- Canonical quotient pushout signature of a span `φ₁ : sig ⟶ sig₁`, `φ₂ : sig ⟶ sig₂`. -/
def msaPushout {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : MSASignature.{u} where
  Sorts := MSAPushoutSorts φ₁ φ₂
  op w s := { q : MSAPushoutTotalOp φ₁ φ₂ // msaPushoutOpRank φ₁ φ₂ q = (w, s) }

/-- Left cocone leg `sig₁ ⟶ msaPushout φ₁ φ₂`. -/
def msaPushoutInl {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : sig₁ ⟶ msaPushout φ₁ φ₂ where
  onSort := msaPushoutSortInl φ₁ φ₂; onOp {w s} f := ⟨Quot.mk _ (.inl ⟨w, s, f⟩), rfl⟩

/-- Right cocone leg `sig₂ ⟶ msaPushout φ₁ φ₂`. -/
def msaPushoutInr {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) : sig₂ ⟶ msaPushout φ₁ φ₂ where
  onSort := msaPushoutSortInr φ₁ φ₂; onOp {w s} f := ⟨Quot.mk _ (.inr ⟨w, s, f⟩), rfl⟩

lemma subtype_op_heq {S Q : Type u} {rank : Q → List S × S}
    {w₁ w₂ : List S} {s₁ s₂ : S} {q₁ q₂ : Q}
    (h₁ : rank q₁ = (w₁, s₁)) (h₂ : rank q₂ = (w₂, s₂)) (hq : q₁ = q₂) :
    HEq (⟨q₁, h₁⟩ : { q // rank q = (w₁, s₁) }) (⟨q₂, h₂⟩ : { q // rank q = (w₂, s₂) }) := by
  subst hq; rcases Prod.mk.inj (h₁.symm.trans h₂) with ⟨rfl, rfl⟩; rfl

lemma msaPushout_comm {sig sig₁ sig₂ : MSASignature.{u}} (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    φ₁ ≫ msaPushoutInl φ₁ φ₂ = φ₂ ≫ msaPushoutInr φ₁ φ₂ :=
  MSASignatureHom.ext_onOp (funext fun s ↦ msaPushoutSort_comm φ₁ φ₂ s) fun f ↦
    (cast_heq _ _).trans ((subtype_op_heq _ _ (Quot.sound (.glue f))).trans (cast_heq _ _).symm)

private lemma totalOp_ext {T : MSASignature.{u}} {w₁ w₂ : List T.Sorts} {s₁ s₂ : T.Sorts}
    {f₁ : T.op w₁ s₁} {f₂ : T.op w₂ s₂} (hw : w₁ = w₂) (hs : s₁ = s₂) (hf : HEq f₁ f₂) :
    (⟨w₁, s₁, f₁⟩ : T.TotalOp) = ⟨w₂, s₂, f₂⟩ := by
  subst hw; subst hs; cases eq_of_heq hf; rfl

/-- Lifts a commutative cocone `(ψ₁, ψ₂)` on `(φ₁, φ₂)` to `MSAPushoutTotalOp φ₁ φ₂ → T.TotalOp`. -/
abbrev msaPushoutLiftTotalOp {sig sig₁ sig₂ T : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂)
    (ψ₁ : sig₁ ⟶ T) (ψ₂ : sig₂ ⟶ T) (hcomm : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂) :
    MSAPushoutTotalOp φ₁ φ₂ → T.TotalOp :=
  Quot.lift
    (Sum.elim
      (fun p ↦ ⟨p.1.map ψ₁.onSort, ψ₁.onSort p.2.1, ψ₁.onOp p.2.2⟩)
      (fun p ↦ ⟨p.1.map ψ₂.onSort, ψ₂.onSort p.2.1, ψ₂.onOp p.2.2⟩))
    fun _ _ hab ↦ by
      cases hab with
      | @glue w s f =>
          have hs := msComm_onSort hcomm
          have hw : (w.map φ₁.onSort).map ψ₁.onSort = (w.map φ₂.onSort).map ψ₂.onSort := by
            rw [List.map_map, List.map_map]; exact List.map_congr_left fun u _ ↦ hs u
          exact totalOp_ext hw (hs s) ((cast_heq _ _).symm.trans
            ((MSASignatureHom.congr_heq_onOp hcomm f).trans (cast_heq _ _)))

private def msaPushoutDesc {sig sig₁ sig₂ T : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂)
    (ψ₁ : sig₁ ⟶ T) (ψ₂ : sig₂ ⟶ T) (hcomm : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂) :
    msaPushout φ₁ φ₂ ⟶ T :=
  let onSort : MSAPushoutSorts φ₁ φ₂ → T.Sorts :=
    Quot.lift (Sum.elim ψ₁.onSort ψ₂.onSort) fun _ _ hab ↦ by
      cases hab with | glue s => exact msComm_onSort hcomm s
  let onTotal := msaPushoutLiftTotalOp φ₁ φ₂ ψ₁ ψ₂ hcomm
  { onSort := onSort
    onOp := fun {w s} ⟨q, hq⟩ ↦
      have hrank : ((onTotal q).1, (onTotal q).2.1) = (w.map onSort, onSort s) :=
        Quot.inductionOn q (fun
          | .inl _ => fun hq ↦ by
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
              refine Prod.ext ?_ rfl; rw [List.map_map]; rfl
          | .inr _ => fun hq ↦ by
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
              refine Prod.ext ?_ rfl; rw [List.map_map]; rfl) hq
      cast (congrArg₂ T.op (Prod.mk.inj hrank).1 (Prod.mk.inj hrank).2) (onTotal q).2.2 }

/-- The canonical quotient square `(msaPushout φ₁ φ₂, msaPushoutInl, msaPushoutInr)` is a
categorical `IsPushout` in `MSASignature.{u}`. -/
theorem isPushout_msaPushout {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    IsPushout φ₁ φ₂ (msaPushoutInl φ₁ φ₂) (msaPushoutInr φ₁ φ₂) := by
  refine IsPushout.mk' (msaPushout_comm φ₁ φ₂) (fun T χ₁ χ₂ h₁ h₂ ↦ ?_) fun T ψ₁ ψ₂ hcomm ↦
    ⟨msaPushoutDesc φ₁ φ₂ ψ₁ ψ₂ hcomm,
      MSASignatureHom.ext_onOp rfl fun f ↦ (cast_heq _ _).trans (cast_heq _ (ψ₁.onOp f)),
      MSASignatureHom.ext_onOp rfl fun f ↦ (cast_heq _ _).trans (cast_heq _ (ψ₂.onOp f))⟩
  have hsort : χ₁.onSort = χ₂.onSort := funext fun q ↦ Quot.inductionOn q fun
    | .inl s₁ => congrFun (congrArg MSASignatureHom.onSort h₁) s₁
    | .inr s₂ => congrFun (congrArg MSASignatureHom.onSort h₂) s₂
  refine MSASignatureHom.ext_onOp hsort fun {_ _} ⟨q, hq⟩ ↦ Quot.inductionOn q (fun
    | .inl ⟨_, _, f₁⟩ => fun hq ↦ by
        rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        exact (cast_heq _ _).symm.trans
          ((MSASignatureHom.congr_heq_onOp h₁ f₁).trans (cast_heq _ _))
    | .inr ⟨_, _, f₂⟩ => fun hq ↦ by
        rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        exact (cast_heq _ _).symm.trans
          ((MSASignatureHom.congr_heq_onOp h₂ f₂).trans (cast_heq _ _))) hq

private lemma argList_cons_heq_inv {S : Type u} {C : S → Type v}
    {s₁ s₂ : S} {l₁ l₂ : List S} (hs : s₁ = s₂) (hl : l₁ = l₂)
    {p₁ : C s₁} {p₂ : C s₂} {q₁ : ArgList C l₁} {q₂ : ArgList C l₂}
    (h : HEq (ArgList.cons p₁ q₁) (ArgList.cons p₂ q₂)) : HEq p₁ p₂ ∧ HEq q₁ q₂ := by
  subst hs; subst hl; cases eq_of_heq h; exact ⟨HEq.rfl, HEq.rfl⟩

private lemma argList_mapSort_inj {S₁ S₂ : Type u} (ρ : S₁ → S₂) {M : S₂ → Type v} :
    ∀ {w : List S₁} (xs ys : ArgList (fun s ↦ M (ρ s)) w),
      xs.mapSort ρ (fun _ x ↦ x) = ys.mapSort ρ (fun _ x ↦ x) → xs = ys
  | _, .nil, .nil, _ => rfl
  | _, .cons _ xs, .cons _ ys, h =>
      let ⟨hx, hxs⟩ := argList_cons_heq_inv rfl rfl (heq_of_eq h)
      congrArg₂ ArgList.cons (eq_of_heq hx) (argList_mapSort_inj ρ xs ys (eq_of_heq hxs))

/-- Pulls back an `ArgList` along a mapped sort list `w.map ρ`. -/
def argList_mapSort_inv {S₁ S₂ : Type u} (ρ : S₁ → S₂) {M : S₂ → Type v} :
    ∀ {w : List S₁} (ys : ArgList M (w.map ρ)),
      { xs : ArgList (fun s ↦ M (ρ s)) w // xs.mapSort ρ (fun _ x ↦ x) = ys }
  | [], .nil => ⟨.nil, rfl⟩
  | _ :: _, .cons y ys => let ⟨xs, hxs⟩ := argList_mapSort_inv ρ ys
      ⟨.cons y xs, congrArg (ArgList.cons y) hxs⟩

private lemma msaOp_heq_of_alg_eq {sig : MSASignature.{u}} {A B : MSAlgebra.{u, v} sig}
    (hAB : A = B) {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op w s)
    {xA : ArgList A.carrier w} {xB : ArgList B.carrier w} (hx : HEq xA xB) :
    HEq (A.op f xA) (B.op f xB) := by subst hAB; cases eq_of_heq hx; rfl

private lemma msaHom_apply_heq {sig : MSASignature.{u}} {M N : MSAlgebra.{u, v} sig}
    (k : MSHom M N) {a b : sig.Sorts} (hab : a = b)
    {xa : M.carrier a} {xb : M.carrier b} (hxx : HEq xa xb) :
    HEq (k a xa) (k b xb) := by subst hab; cases eq_of_heq hxx; rfl

lemma msHom_cast_apply {sig₀ : MSASignature.{u}} {P Q : MSAlgebra.{u, v} sig₀}
    (m : MSHom P Q) {a b : sig₀.Sorts} (hab : a = b) (x : P.carrier a) :
    cast (congrArg Q.carrier hab) (m a x) = m b (cast (congrArg P.carrier hab) x) := by
  subst hab; rfl

private lemma argList_heq_of_mapSort₂ {S S₁ S₂ S' : Type u}
    (ρ₁ : S → S₁) (ρ₂ : S → S₂) (ι₁ : S₁ → S') (ι₂ : S₂ → S') (hcomm : ∀ s, ι₁ (ρ₁ s) = ι₂ (ρ₂ s))
    {C' : S' → Type v} {C₁ C₂ : S → Type v} (hC : C₁ = C₂)
    (f₁ : ∀ s, C₁ s → C' (ι₁ (ρ₁ s))) (f₂ : ∀ s, C₂ s → C' (ι₂ (ρ₂ s)))
    (hf₁ : ∀ s x, HEq (f₁ s x) x) (hf₂ : ∀ s x, HEq (f₂ s x) x) :
    ∀ {w₀ : List S} (x₁ : ArgList C₁ w₀) (x₂ : ArgList C₂ w₀),
      HEq ((x₁.mapSort ρ₁ (M₂ := fun t ↦ C' (ι₁ t)) (fun s x ↦ f₁ s x)).mapSort
            ι₁ (M₂ := C') (fun _ x ↦ x))
          ((x₂.mapSort ρ₂ (M₂ := fun t ↦ C' (ι₂ t)) (fun s x ↦ f₂ s x)).mapSort
            ι₂ (M₂ := C') (fun _ x ↦ x)) → HEq x₁ x₂
  | [], .nil, .nil, _ => by subst hC; rfl
  | u :: ws, .cons u₁ us₁, .cons u₂ us₂, h => by
      subst hC
      have hws : (ws.map ρ₁).map ι₁ = (ws.map ρ₂).map ι₂ := by
        rw [List.map_map, List.map_map]; exact List.map_congr_left fun t _ ↦ hcomm t
      obtain ⟨hh, ht⟩ := argList_cons_heq_inv (hcomm u) hws h
      cases eq_of_heq ((hf₁ u u₁).symm.trans (hh.trans (hf₂ u u₂)))
      cases eq_of_heq (argList_heq_of_mapSort₂ ρ₁ ρ₂ ι₁ ι₂ hcomm rfl f₁ f₂ hf₁ hf₂ us₁ us₂ ht)
      rfl

private lemma argList_heq_of_mapSort_eq {S₁ S₂ : Type u} (ρ : S₁ → S₂)
    {M N : S₂ → Type v} (hMN : M = N) {w : List S₁}
    {xs : ArgList (fun s ↦ M (ρ s)) w} {ys : ArgList (fun s ↦ N (ρ s)) w}
    (h : HEq (xs.mapSort ρ (fun _ x ↦ x)) (ys.mapSort ρ (fun _ x ↦ x))) : HEq xs ys := by
  subst hMN; exact heq_of_eq (argList_mapSort_inj ρ xs ys (eq_of_heq h))

private lemma msaPushout_amalgamate_canonical {sig sig₁ sig₂ : MSASignature.{u}}
    (φ₁ : sig ⟶ sig₁) (φ₂ : sig ⟶ sig₂) :
    IsMSAmalgamationSquare.{u, v} φ₁ φ₂ (msaPushoutInl φ₁ φ₂) (msaPushoutInr φ₁ φ₂) where
  comm := msaPushout_comm φ₁ φ₂
  amalgamate_model M₁ M₂ hM := by
    let carrier' : MSAPushoutSorts φ₁ φ₂ → Type v :=
      Quot.lift (Sum.elim M₁.carrier M₂.carrier) fun _ _ hab ↦ by
        cases hab with | glue s => exact congrFun (congrArg MSAlgebra.carrier hM) s
    let opTotal (q : MSAPushoutTotalOp φ₁ φ₂) :
        ArgList carrier' (msaPushoutOpRank φ₁ φ₂ q).1 →
          carrier' (msaPushoutOpRank φ₁ φ₂ q).2 :=
      Quot.hrecOn q (motive := fun q ↦
          ArgList carrier' (msaPushoutOpRank φ₁ φ₂ q).1 →
            carrier' (msaPushoutOpRank φ₁ φ₂ q).2)
        (fun
          | .inl ⟨_, _, f₁⟩ => fun args ↦
              M₁.op f₁ (argList_mapSort_inv (msaPushoutSortInl φ₁ φ₂) (M := carrier') args).1
          | .inr ⟨_, _, f₂⟩ => fun args ↦
              M₂.op f₂ (argList_mapSort_inv (msaPushoutSortInr φ₁ φ₂) (M := carrier') args).1)
        (fun _ _ hab ↦ by
          cases hab with
          | @glue w s f =>
              have hrank := congrArg (msaPushoutOpRank φ₁ φ₂) (Quot.sound (.glue f))
              refine Function.hfunext (congrArg (ArgList carrier') (Prod.mk.inj hrank).1)
                fun args₁ args₂ hargs ↦ ?_
              let h1 := argList_mapSort_inv (msaPushoutSortInl φ₁ φ₂) (M := carrier') args₁
              let h2 := argList_mapSort_inv (msaPushoutSortInr φ₁ φ₂) (M := carrier') args₂
              let i₁ := argList_mapSort_inv φ₁.onSort (M := M₁.carrier) h1.1
              let i₂ := argList_mapSort_inv φ₂.onSort (M := M₂.carrier) h2.1
              have hl1 : (i₁.1.mapSort φ₁.onSort (M₂ := M₁.carrier) (fun _ x ↦ x)).mapSort
                  (msaPushoutSortInl φ₁ φ₂) (M₂ := carrier') (fun _ x ↦ x) = args₁ :=
                (congrArg (ArgList.mapSort (msaPushoutSortInl φ₁ φ₂) (M₂ := carrier')
                  (fun _ x ↦ x)) i₁.2).trans h1.2
              have hr2 : (i₂.1.mapSort φ₂.onSort (M₂ := M₂.carrier) (fun _ x ↦ x)).mapSort
                  (msaPushoutSortInr φ₁ φ₂) (M₂ := carrier') (fun _ x ↦ x) = args₂ :=
                (congrArg (ArgList.mapSort (msaPushoutSortInr φ₁ φ₂) (M₂ := carrier')
                  (fun _ x ↦ x)) i₂.2).trans h2.2
              have ha12 : HEq i₁.1 i₂.1 :=
                argList_heq_of_mapSort₂ φ₁.onSort φ₂.onSort (msaPushoutSortInl φ₁ φ₂)
                  (msaPushoutSortInr φ₁ φ₂) (msaPushoutSort_comm φ₁ φ₂)
                  (C' := carrier') (C₁ := fun s ↦ M₁.carrier (φ₁.onSort s))
                  (C₂ := fun s ↦ M₂.carrier (φ₂.onSort s)) (congrArg MSAlgebra.carrier hM)
                  (fun _ x ↦ x) (fun _ x ↦ x) (fun _ _ ↦ HEq.rfl) (fun _ _ ↦ HEq.rfl) i₁.1 i₂.1
                  ((heq_of_eq hl1).trans (hargs.trans (heq_of_eq hr2.symm)))
              have hop1 : M₁.op (φ₁.onOp f) h1.1 = (M₁.reduct φ₁).op f i₁.1 :=
                (congrArg (M₁.op (φ₁.onOp f)) i₁.2.symm).trans
                  (MSAlgebra.reduct_op φ₁ M₁ f i₁.1).symm
              have hop2 : M₂.op (φ₂.onOp f) h2.1 = (M₂.reduct φ₂).op f i₂.1 :=
                (congrArg (M₂.op (φ₂.onOp f)) i₂.2.symm).trans
                  (MSAlgebra.reduct_op φ₂ M₂ f i₂.1).symm
              exact (heq_of_eq hop1).trans
                ((msaOp_heq_of_alg_eq hM f ha12).trans (heq_of_eq hop2.symm)))
    let M' : MSAlgebra.{u, v} (msaPushout φ₁ φ₂) :=
      { carrier := carrier'
        op := fun {_ _} ⟨q, hq⟩ args ↦
          cast (congrArg carrier' (Prod.mk.inj hq).2)
            (opTotal q (cast (congrArg (ArgList carrier') (Prod.mk.inj hq).1.symm) args)) }
    have hM1 : M'.reduct (msaPushoutInl φ₁ φ₂) = M₁ := by
      refine MSAlgebra.ext rfl (heq_of_eq (funext fun _ ↦ funext fun _ ↦ funext fun f₁ ↦
        funext fun args₁ ↦ (MSAlgebra.reduct_op (msaPushoutInl φ₁ φ₂) M' f₁ args₁).trans ?_))
      dsimp only [M', opTotal]
      refine (cast_eq _ _).trans (congrArg (M₁.op f₁)
        (argList_mapSort_inj (msaPushoutSortInl φ₁ φ₂) (M := carrier') _ args₁ ?_))
      exact ((argList_mapSort_inv (msaPushoutSortInl φ₁ φ₂) (M := carrier') _).2).trans
        (cast_eq _ _)
    have hM2 : M'.reduct (msaPushoutInr φ₁ φ₂) = M₂ := by
      refine MSAlgebra.ext rfl (heq_of_eq (funext fun _ ↦ funext fun _ ↦ funext fun f₂ ↦
        funext fun args₂ ↦ (MSAlgebra.reduct_op (msaPushoutInr φ₁ φ₂) M' f₂ args₂).trans ?_))
      dsimp only [M', opTotal]
      refine (cast_eq _ _).trans (congrArg (M₂.op f₂)
        (argList_mapSort_inj (msaPushoutSortInr φ₁ φ₂) (M := carrier') _ args₂ ?_))
      exact ((argList_mapSort_inv (msaPushoutSortInr φ₁ φ₂) (M := carrier') _).2).trans
        (cast_eq _ _)
    refine ⟨M', ⟨hM1, hM2⟩, fun N' ⟨hN1, hN2⟩ ↦ ?_⟩
    have hcN : N'.carrier = M'.carrier := funext fun q ↦ Quot.inductionOn q fun
      | .inl s₁ => congrFun (congrArg MSAlgebra.carrier hN1) s₁
      | .inr s₂ => congrFun (congrArg MSAlgebra.carrier hN2) s₂
    have hop_leg : ∀ {sig₀ : MSASignature.{u}} (ι : sig₀ ⟶ msaPushout φ₁ φ₂)
        {M₀ : MSAlgebra.{u, v} sig₀} (hN₀ : N'.reduct ι = M₀) (hM₀ : M'.reduct ι = M₀)
        {w₀ : List sig₀.Sorts} {s₀ : sig₀.Sorts} (f₀ : sig₀.op w₀ s₀)
        {argsN : ArgList N'.carrier (w₀.map ι.onSort)}
        {argsM : ArgList M'.carrier (w₀.map ι.onSort)},
        HEq argsN argsM → HEq (N'.op (ι.onOp f₀) argsN) (M'.op (ι.onOp f₀) argsM) := by
      intro sig₀ ι M₀ hN₀ hM₀ w₀ s₀ f₀ argsN argsM hargs
      let iN := argList_mapSort_inv ι.onSort argsN; let iM := argList_mapSort_inv ι.onSort argsM
      have haNM : HEq iN.1 iM.1 := argList_heq_of_mapSort_eq ι.onSort hcN
        ((heq_of_eq iN.2).trans (hargs.trans (heq_of_eq iM.2.symm)))
      have hNop : N'.op (ι.onOp f₀) argsN = (N'.reduct ι).op f₀ iN.1 :=
        (congrArg (N'.op (ι.onOp f₀)) iN.2.symm).trans (MSAlgebra.reduct_op ι N' f₀ iN.1).symm
      have hMop : M'.op (ι.onOp f₀) argsM = (M'.reduct ι).op f₀ iM.1 :=
        (congrArg (M'.op (ι.onOp f₀)) iM.2.symm).trans (MSAlgebra.reduct_op ι M' f₀ iM.1).symm
      exact (heq_of_eq hNop).trans
        ((msaOp_heq_of_alg_eq (hN₀.trans hM₀.symm) f₀ haNM).trans (heq_of_eq hMop.symm))
    refine MSAlgebra.ext hcN ?_
    refine Function.hfunext rfl fun w _ hw ↦ ?_; cases eq_of_heq hw
    refine Function.hfunext rfl fun s _ hs ↦ ?_; cases eq_of_heq hs
    refine Function.hfunext rfl fun ⟨q, hq⟩ _ hop ↦ ?_; cases eq_of_heq hop
    refine Quot.inductionOn q (fun
      | .inl ⟨_, _, f₁⟩ => fun hq ↦ by
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; cases Subsingleton.elim hq rfl
          exact Function.hfunext (congrArg (fun C ↦ ArgList C _) hcN) fun _ _ hargs ↦
            hop_leg (msaPushoutInl φ₁ φ₂) hN1 hM1 f₁ hargs
      | .inr ⟨_, _, f₂⟩ => fun hq ↦ by
          rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; cases Subsingleton.elim hq rfl
          exact Function.hfunext (congrArg (fun C ↦ ArgList C _) hcN) fun _ _ hargs ↦
            hop_leg (msaPushoutInr φ₁ φ₂) hN2 hM2 f₂ hargs) hq
  amalgamate_hom M' N' h₁ h₂ hagree := by
    let fn (q : MSAPushoutSorts φ₁ φ₂) : M'.carrier q → N'.carrier q :=
      Quot.hrecOn q (motive := fun q ↦ M'.carrier q → N'.carrier q)
        (fun | .inl s₁ => h₁ s₁ | .inr s₂ => h₂ s₂)
        (fun _ _ hab ↦ by
          cases hab with
          | glue s =>
              refine Function.hfunext (congrArg M'.carrier (msaPushoutSort_comm φ₁ φ₂ s))
                fun x y hxy ↦ ?_
              have hs := msComm_onSort (msaPushout_comm φ₁ φ₂) s
              have hy : y = cast (congrArg M'.carrier hs) x :=
                eq_of_heq (hxy.symm.trans (cast_heq (congrArg M'.carrier hs) x).symm)
              exact (cast_heq (congrArg N'.carrier hs) (h₁ (φ₁.onSort s) x)).symm.trans
                (heq_of_eq ((hagree s x).trans (congrArg (h₂ (φ₂.onSort s)) hy.symm))))
    have hmap_leg : ∀ {sig₀ : MSASignature.{u}} (ι : sig₀ ⟶ msaPushout φ₁ φ₂)
        (h₀ : MSHom (M'.reduct ι) (N'.reduct ι)) (hfn : ∀ s₀ x, fn (ι.onSort s₀) x = h₀ s₀ x)
        {w₀ : List sig₀.Sorts} {s₀ : sig₀.Sorts} (f₀ : sig₀.op w₀ s₀)
        (args : ArgList M'.carrier (w₀.map ι.onSort)),
        fn (ι.onSort s₀) (M'.op (ι.onOp f₀) args) = N'.op (ι.onOp f₀) (args.map fn) := by
      intro sig₀ ι h₀ hfn w₀ s₀ f₀ args
      let i := argList_mapSort_inv ι.onSort args
      have hl : fn (ι.onSort s₀) (M'.op (ι.onOp f₀) args) = h₀ s₀ ((M'.reduct ι).op f₀ i.1) :=
        (hfn s₀ _).trans (congrArg (h₀ s₀)
          ((congrArg (M'.op (ι.onOp f₀)) i.2.symm).trans (MSAlgebra.reduct_op ι M' f₀ i.1).symm))
      have hfun : (fun s x ↦ h₀ s x) = (fun s x ↦ fn (ι.onSort s) x) :=
        funext fun s ↦ funext fun x ↦ (hfn s x).symm
      have harg : (i.1.map h₀).mapSort ι.onSort (fun _ x ↦ x) = args.map fn :=
        (ArgList.mapSort_map ι.onSort (fun _ x ↦ x) h₀ i.1).trans
          ((congrArg (fun g ↦ i.1.mapSort ι.onSort g) hfun).trans
            ((ArgList.map_mapSort ι.onSort fn (fun _ x ↦ x) i.1).symm.trans
              (congrArg (ArgList.map fn) i.2)))
      exact hl.trans ((h₀.map_op f₀ i.1).trans
        ((MSAlgebra.reduct_op ι N' f₀ (i.1.map h₀)).trans (congrArg (N'.op (ι.onOp f₀)) harg)))
    let h' : MSHom M' N' :=
      { toFun := fn
        map_op' := fun {_ _} ⟨q, hq⟩ args ↦ Quot.inductionOn q (fun
          | .inl ⟨_, _, f₁⟩ => fun hq args ↦ by
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; cases Subsingleton.elim hq rfl
              exact hmap_leg (msaPushoutInl φ₁ φ₂) h₁ (fun _ _ ↦ rfl) f₁ args
          | .inr ⟨_, _, f₂⟩ => fun hq args ↦ by
              rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; cases Subsingleton.elim hq rfl
              exact hmap_leg (msaPushoutInr φ₁ φ₂) h₂ (fun _ _ ↦ rfl) f₂ args) hq args }
    refine ⟨h', ⟨MSHom.ext (funext fun _ ↦ funext fun _ ↦ rfl),
      MSHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)⟩, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
    ext q x; refine Quot.inductionOn q (fun
      | .inl s₁ => congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun s₁) hk1)
      | .inr s₂ => congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun s₂) hk2)) x

private def castMSHom {sig : MSASignature.{u}} {M₁ M₂ N₁ N₂ : MSAlgebra.{u, v} sig}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (h : MSHom M₂ N₂) : MSHom M₁ N₁ where
  toFun s x := cast (congrArg (fun A : MSAlgebra.{u, v} sig ↦ A.carrier s) hN.symm)
    (h s (cast (congrArg (fun A : MSAlgebra.{u, v} sig ↦ A.carrier s) hM) x))
  map_op' f args := by subst hM; subst hN; exact h.map_op f args

/-- Any pushout square in `MSASignature.{u}` is a model amalgamation square in every model
universe `v`. -/
theorem msa_isAmalgamationSquare_of_isPushout {sig sig₁ sig₂ sig' : MSASignature.{u}}
    {φ₁ : sig ⟶ sig₁} {φ₂ : sig ⟶ sig₂} {θ₁ : sig₁ ⟶ sig'} {θ₂ : sig₂ ⟶ sig'}
    (hpo : IsPushout φ₁ φ₂ θ₁ θ₂) : IsMSAmalgamationSquare.{u, v} φ₁ φ₂ θ₁ θ₂ := by
  have hcan := msaPushout_amalgamate_canonical.{u, v} φ₁ φ₂
  let hpo₀ := isPushout_msaPushout φ₁ φ₂
  let e : msaPushout φ₁ φ₂ ≅ sig' := hpo₀.isoIsPushout _ _ hpo
  have he1 := hpo₀.inl_isoIsPushout_hom _ _ hpo; have he2 := hpo₀.inr_isoIsPushout_hom _ _ hpo
  have he1i := hpo₀.inl_isoIsPushout_inv _ _ hpo; have he2i := hpo₀.inr_isoIsPushout_inv _ _ hpo
  have hhom_inv : e.hom.comp e.inv = MSASignatureHom.id sig' := e.inv_hom_id
  refine ⟨hpo.w, fun M₁ M₂ hM ↦ ?_, fun M' N' h₁ h₂ hagree ↦ ?_⟩
  · obtain ⟨Mc, ⟨hMc1, hMc2⟩, hMc_uniq⟩ := hcan.amalgamate_model M₁ M₂ hM
    refine ⟨Mc.reduct e.inv, ⟨?_, ?_⟩, fun N' ⟨hN1, hN2⟩ ↦ ?_⟩
    · rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he1i, hMc1]
    · rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he2i, hMc2]
    · have hNc : N'.reduct e.hom = Mc := hMc_uniq (N'.reduct e.hom)
        ⟨by rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he1, hN1],
         by rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he2, hN2]⟩
      rw [← hNc, MSAlgebra.reduct_comp, hhom_inv, MSAlgebra.reduct_id]
  · let M₀ := M'.reduct e.hom; let N₀ := N'.reduct e.hom
    have hM1 : M₀.reduct (msaPushoutInl φ₁ φ₂) = M'.reduct θ₁ := by
      rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he1]
    have hN1 : N₀.reduct (msaPushoutInl φ₁ φ₂) = N'.reduct θ₁ := by
      rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he1]
    have hM2 : M₀.reduct (msaPushoutInr φ₁ φ₂) = M'.reduct θ₂ := by
      rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he2]
    have hN2 : N₀.reduct (msaPushoutInr φ₁ φ₂) = N'.reduct θ₂ := by
      rw [MSAlgebra.reduct_comp, ← msaCat_comp_eq, he2]
    let h₁' := castMSHom hM1 hN1 h₁; let h₂' := castMSHom hM2 hN2 h₂
    have hagree' : ∀ (s : sig.Sorts)
        (x : M₀.carrier ((msaPushoutInl φ₁ φ₂).onSort (φ₁.onSort s))),
        cast (congrArg N₀.carrier (msComm_onSort (msaPushout_comm φ₁ φ₂) s))
            (h₁' (φ₁.onSort s) x) =
          h₂' (φ₂.onSort s)
            (cast (congrArg M₀.carrier (msComm_onSort (msaPushout_comm φ₁ φ₂) s)) x) := by
      intro s x
      let x₁ : M'.carrier (θ₁.onSort (φ₁.onSort s)) :=
        cast (congrArg (fun A : MSAlgebra.{u, v} sig₁ ↦ A.carrier (φ₁.onSort s)) hM1) x
      let x₂ : M'.carrier (θ₂.onSort (φ₂.onSort s)) :=
        cast (congrArg (fun A : MSAlgebra.{u, v} sig₂ ↦ A.carrier (φ₂.onSort s)) hM2)
          (cast (congrArg M₀.carrier (msComm_onSort (msaPushout_comm φ₁ φ₂) s)) x)
      have hx12 : cast (congrArg M'.carrier (msComm_onSort hpo.w s)) x₁ = x₂ :=
        eq_of_heq ((cast_heq _ x₁).trans
          ((cast_heq _ x).trans ((cast_heq _ x).symm.trans (cast_heq _ _).symm)))
      have hl : HEq (cast (congrArg N₀.carrier (msComm_onSort (msaPushout_comm φ₁ φ₂) s))
          (h₁' (φ₁.onSort s) x)) (h₁ (φ₁.onSort s) x₁) := (cast_heq _ _).trans (cast_heq _ _)
      have hm : HEq (h₁ (φ₁.onSort s) x₁) (h₂ (φ₂.onSort s) x₂) :=
        (cast_heq (congrArg N'.carrier (msComm_onSort hpo.w s)) _).symm.trans
          (heq_of_eq ((hagree s x₁).trans (congrArg (h₂ (φ₂.onSort s)) hx12)))
      exact eq_of_heq (hl.trans (hm.trans (cast_heq _ _).symm))
    obtain ⟨hc, ⟨hhc1, hhc2⟩, hhc_uniq⟩ := hcan.amalgamate_hom M₀ N₀ h₁' h₂' hagree'
    have hM' : M'.reduct (e.hom.comp e.inv) = M' := by rw [hhom_inv, MSAlgebra.reduct_id]
    have hN' : N'.reduct (e.hom.comp e.inv) = N' := by rw [hhom_inv, MSAlgebra.reduct_id]
    let hMP := MSAlgebra.reduct_comp e.hom e.inv M' ▸ hM'
    let hNP := MSAlgebra.reduct_comp e.hom e.inv N' ▸ hN'
    let h' := castMSHom hMP.symm hNP.symm (hc.reduct e.inv)
    have hred_leg : ∀ {sig₀ : MSASignature.{u}} (θ : sig₀ ⟶ sig')
        (ι : sig₀ ⟶ msaPushout φ₁ φ₂) (hei : θ ≫ e.inv = ι)
        (hM₀ : M₀.reduct ι = M'.reduct θ) (hN₀ : N₀.reduct ι = N'.reduct θ)
        (h₀ : MSHom (M'.reduct θ) (N'.reduct θ)),
        hc.reduct ι = castMSHom hM₀ hN₀ h₀ → h'.reduct θ = h₀ := by
      intro sig₀ θ ι hei hM₀ hN₀ h₀ hhc₀; ext s₀ x
      have hx := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun s₀) hhc₀)
        (cast (congrArg (fun A : MSAlgebra.{u, v} sig₀ ↦ A.carrier s₀) hM₀.symm) x)
      have hs : e.inv.onSort (θ.onSort s₀) = ι.onSort s₀ :=
        congrFun (congrArg MSASignatureHom.onSort hei) s₀
      have hcc : cast (congrArg (fun A : MSAlgebra.{u, v} sig₀ ↦ A.carrier s₀) hM₀)
          (cast (congrArg (fun A : MSAlgebra.{u, v} sig₀ ↦ A.carrier s₀) hM₀.symm) x) = x :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ x))
      refine eq_of_heq ((cast_heq _ _).trans ((msaHom_apply_heq hc hs
        ((cast_heq _ x).trans (cast_heq _ x).symm)).trans ((heq_of_eq hx).trans ?_)))
      exact (cast_heq _ _).trans (heq_of_eq (congrArg (h₀ s₀) hcc))
    refine ⟨h', ⟨hred_leg θ₁ _ he1i hM1 hN1 h₁ hhc1, hred_leg θ₂ _ he2i hM2 hN2 h₂ hhc2⟩,
      fun k ⟨hk1, hk2⟩ ↦ ?_⟩
    have hke_leg : ∀ {sig₀ : MSASignature.{u}} (θ : sig₀ ⟶ sig')
        (ι : sig₀ ⟶ msaPushout φ₁ φ₂) (he₀ : ι ≫ e.hom = θ)
        (hM₀ : M₀.reduct ι = M'.reduct θ) (hN₀ : N₀.reduct ι = N'.reduct θ)
        (h₀ : MSHom (M'.reduct θ) (N'.reduct θ)),
        k.reduct θ = h₀ → (k.reduct e.hom).reduct ι = castMSHom hM₀ hN₀ h₀ := by
      intro sig₀ θ ι he₀ hM₀ hN₀ h₀ hk₀; ext s₀ x
      have hs := congrFun (congrArg MSASignatureHom.onSort he₀) s₀
      have h2 := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun s₀) hk₀)
        (cast (congrArg (fun A : MSAlgebra.{u, v} sig₀ ↦ A.carrier s₀) hM₀) x)
      exact eq_of_heq ((msaHom_apply_heq k hs (cast_heq _ x).symm).trans
        ((heq_of_eq h2).trans (cast_heq _ _).symm))
    have hke : k.reduct e.hom = hc := hhc_uniq (k.reduct e.hom)
      ⟨hke_leg θ₁ _ he1 hM1 hN1 h₁ hk1, hke_leg θ₂ _ he2 hM2 hN2 h₂ hk2⟩
    ext s' x
    have hs := congrFun (congrArg MSASignatureHom.onSort hhom_inv) s'
    have h2 := congrFun (congrArg (fun m : MSHom _ _ ↦ m.toFun (e.inv.onSort s')) hke)
      (cast (congrArg (fun A : MSAlgebra.{u, v} sig' ↦ A.carrier s') hMP.symm) x)
    exact eq_of_heq ((msaHom_apply_heq k hs.symm (cast_heq _ x).symm).trans
      ((heq_of_eq h2).trans (cast_heq _ _).symm))


end Papers.arxiv_2204_12133
