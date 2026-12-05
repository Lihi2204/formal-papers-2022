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

public import PaperLib.ModelTheory.ManySorted.Algebra.Morphism
public import Papers.arxiv_2204_12133.PreorderedAlgebra

/-!
# POA Satisfaction, Signature Morphisms, Reducts, and the Satisfaction Lemma

Formalization of `POA` satisfaction (Section 3.1, lines 936–948) and Section 3.2 of Răzvan
Diaconescu, *Non-deterministic Algebraic Rewriting as
Adjunction* (`arXiv:2204.12133v1`), under standard Lean axioms: Tarski satisfaction of `POA`
sentences, Horn sentences, and conditional transitions (`POASentence.Realize`,
`HornSentence.HoldsIn`, `CondTrans.HoldsIn`), embedding of `MSA` sentences (`msToPOASentence`),
`POA` signature morphisms (`POASignatureHom`) preserving data and system sorts, category structure
(`instCategoryPOASignature`), sentence and transition translations (`mapTransAtom`, `mapPOAAtom`,
`mapCondTrans`, `mapHornSentence`, `mapPOASentence`), contravariant model and homomorphism reducts
(`POAlgebra.reduct`, `POAHom.reduct`) with identity and composition laws (`reduct_id`,
`reduct_comp`), and the `POA` Satisfaction Lemma (`poaSentence_realize_map`,
`condTrans_holdsIn_map`).

## Main declarations

- `Papers.arxiv_2204_12133.msToPOASentence`, `Papers.arxiv_2204_12133.condEqToPOASentence`,
  `Papers.arxiv_2204_12133.POASentence.Realize`,
  `Papers.arxiv_2204_12133.HornSentence.HoldsIn`,
  `Papers.arxiv_2204_12133.CondTrans.HoldsIn`
- `Papers.arxiv_2204_12133.POASignatureHom`,
  `Papers.arxiv_2204_12133.instCategoryPOASignature`
- `Papers.arxiv_2204_12133.POASignatureHom.addConstants`,
  `Papers.arxiv_2204_12133.POASignatureHom.mapTransAtom`,
  `Papers.arxiv_2204_12133.POASignatureHom.mapPOAAtom`,
  `Papers.arxiv_2204_12133.POASignatureHom.mapCondTrans`,
  `Papers.arxiv_2204_12133.POASignatureHom.mapHornSentence`,
  `Papers.arxiv_2204_12133.POASignatureHom.mapPOASentence`
- `Papers.arxiv_2204_12133.POAlgebra.reduct`,
  `Papers.arxiv_2204_12133.POAlgebra.reduct_id`,
  `Papers.arxiv_2204_12133.POAlgebra.reduct_comp`,
  `Papers.arxiv_2204_12133.POAHom.reduct`
- `Papers.arxiv_2204_12133.poaSentence_realize_map`,
  `Papers.arxiv_2204_12133.condTrans_holdsIn_map`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`):
  - Section 3.1, Definition (POA satisfaction, lines 936–948): `POASentence.Realize`,
    `HornSentence.realize_toPOASentence_iff`, `CondTrans.realize_toPOASentence_iff`.
  - Section 3.2, Definition (POA signature morphisms, translations,
    and reducts, lines 1125–1147): `POASignatureHom`, `POASignatureHom.mapPOASentence`,
    `POAlgebra.reduct`, `POAHom.reduct`.
  - Section 3.2, Theorem (POA Satisfaction Lemma, lines 1152–1161): `poaSentence_realize_map`,
    `condTrans_holdsIn_map`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂

/-! ### 1. POA Satisfaction and Horn Sentence Satisfaction -/

/-- Equation-generalized translation of a many-sorted sentence into a `POASentence`. -/
def msSentenceToPOA : ∀ {msig : MSASignature.{u}}, MSSentence msig →
    ∀ (sig : POASignature.{u}), sig.toMS = msig → POASentence sig
  | _, .top, _, _ => .top
  | _, .bot, _, _ => .bot
  | _, .eq a, _, h => .eq (cast (congrArg EqAtom h.symm) a)
  | _, .conj ρ₁ ρ₂, sig, h =>
      .conj (msSentenceToPOA ρ₁ sig h) (msSentenceToPOA ρ₂ sig h)
  | _, .disj ρ₁ ρ₂, sig, h =>
      .disj (msSentenceToPOA ρ₁ sig h) (msSentenceToPOA ρ₂ sig h)
  | _, .imp ρ₁ ρ₂, sig, h =>
      .imp (msSentenceToPOA ρ₁ sig h) (msSentenceToPOA ρ₂ sig h)
  | _, .neg ρ, sig, h => .neg (msSentenceToPOA ρ sig h)
  | _, .all X ρ, sig, h =>
      let X' : sig.DataSorts ⊕ sig.SysSorts → Type u :=
        cast (congrArg (fun m : MSASignature.{u} ↦ m.Sorts → Type u) h.symm) X
      .all X' (msSentenceToPOA ρ (sig.addConstants X') (by cases h; rfl))
  | _, .ex X ρ, sig, h =>
      let X' : sig.DataSorts ⊕ sig.SysSorts → Type u :=
        cast (congrArg (fun m : MSASignature.{u} ↦ m.Sorts → Type u) h.symm) X
      .ex X' (msSentenceToPOA ρ (sig.addConstants X') (by cases h; rfl))

/-- Translates a many-sorted sentence over `sig.toMS` into a `POASentence sig`. -/
def msToPOASentence {sig : POASignature.{u}} (ρ : MSSentence sig.toMS) : POASentence sig :=
  msSentenceToPOA ρ sig rfl

@[simp] lemma msToPOASentence_top {sig : POASignature.{u}} :
    msToPOASentence (MSSentence.top : MSSentence sig.toMS) = .top := rfl
@[simp] lemma msToPOASentence_bot {sig : POASignature.{u}} :
    msToPOASentence (MSSentence.bot : MSSentence sig.toMS) = .bot := rfl
@[simp] lemma msToPOASentence_eq {sig : POASignature.{u}} (a : EqAtom sig.toMS) :
    msToPOASentence (MSSentence.eq a) = .eq a := rfl
@[simp] lemma msToPOASentence_conj {sig : POASignature.{u}} (ρ₁ ρ₂ : MSSentence sig.toMS) :
    msToPOASentence (MSSentence.conj ρ₁ ρ₂) =
      .conj (msToPOASentence ρ₁) (msToPOASentence ρ₂) := rfl
@[simp] lemma msToPOASentence_disj {sig : POASignature.{u}} (ρ₁ ρ₂ : MSSentence sig.toMS) :
    msToPOASentence (MSSentence.disj ρ₁ ρ₂) =
      .disj (msToPOASentence ρ₁) (msToPOASentence ρ₂) := rfl
@[simp] lemma msToPOASentence_imp {sig : POASignature.{u}} (ρ₁ ρ₂ : MSSentence sig.toMS) :
    msToPOASentence (MSSentence.imp ρ₁ ρ₂) =
      .imp (msToPOASentence ρ₁) (msToPOASentence ρ₂) := rfl
@[simp] lemma msToPOASentence_neg {sig : POASignature.{u}} (ρ : MSSentence sig.toMS) :
    msToPOASentence (MSSentence.neg ρ) = .neg (msToPOASentence ρ) := rfl
@[simp] lemma msToPOASentence_all {sig : POASignature.{u}}
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) (ρ : MSSentence (sig.addConstants X).toMS) :
    msToPOASentence (MSSentence.all (sig := sig.toMS) X ρ) = .all X (msToPOASentence ρ) := rfl
@[simp] lemma msToPOASentence_ex {sig : POASignature.{u}}
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) (ρ : MSSentence (sig.addConstants X).toMS) :
    msToPOASentence (MSSentence.ex (sig := sig.toMS) X ρ) = .ex X (msToPOASentence ρ) := rfl

/-- Translates a conditional equation over `sig.toMS` into a `POASentence sig`. -/
def condEqToPOASentence {sig : POASignature.{u}} (c : CondEq sig.toMS) : POASentence sig :=
  msToPOASentence c.toMSSentence

lemma condEqToPOASentence_def {sig : POASignature.{u}} (c : CondEq sig.toMS) :
    condEqToPOASentence c = msToPOASentence c.toMSSentence := rfl

namespace POASentence

/-- Tarski satisfaction of a `POA` sentence `ρ : POASentence sig` in `A : POAlgebra sig`. -/
def Realize : ∀ {sig : POASignature.{u}}, POAlgebra.{u, v} sig → POASentence sig → Prop
  | _, _, .top => True
  | _, _, .bot => False
  | _, A, .eq a => A.toMS.eval a.lhs = A.toMS.eval a.rhs
  | _, A, .trans a => (A.le a.sort).le (A.toMS.eval a.lhs) (A.toMS.eval a.rhs)
  | _, A, .conj ρ₁ ρ₂ => ρ₁.Realize A ∧ ρ₂.Realize A
  | _, A, .disj ρ₁ ρ₂ => ρ₁.Realize A ∨ ρ₂.Realize A
  | _, A, .imp ρ₁ ρ₂ => ρ₁.Realize A → ρ₂.Realize A
  | _, A, .neg ρ => ¬ ρ.Realize A
  | _, A, .all X ρ =>
      ∀ θ : (∀ u, X u → A.toMS.carrier u), ρ.Realize (A.expandConstants θ)
  | _, A, .ex X ρ =>
      ∃ θ : (∀ u, X u → A.toMS.carrier u), ρ.Realize (A.expandConstants θ)

@[simp] lemma realize_top {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) :
    (POASentence.top : POASentence sig).Realize A ↔ True := Iff.rfl
@[simp] lemma realize_bot {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) :
    (POASentence.bot : POASentence sig).Realize A ↔ False := Iff.rfl
@[simp] lemma realize_eq {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (a : EqAtom sig.toMS) :
    (POASentence.eq a).Realize A ↔ A.toMS.eval a.lhs = A.toMS.eval a.rhs := Iff.rfl
@[simp] lemma realize_trans {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (a : TransAtom sig) :
    (POASentence.trans a).Realize A ↔
      (A.le a.sort).le (A.toMS.eval a.lhs) (A.toMS.eval a.rhs) := Iff.rfl
@[simp] lemma realize_conj {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : POASentence sig) :
    (POASentence.conj ρ₁ ρ₂).Realize A ↔ ρ₁.Realize A ∧ ρ₂.Realize A := Iff.rfl
@[simp] lemma realize_disj {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : POASentence sig) :
    (POASentence.disj ρ₁ ρ₂).Realize A ↔ ρ₁.Realize A ∨ ρ₂.Realize A := Iff.rfl
@[simp] lemma realize_imp {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : POASentence sig) :
    (POASentence.imp ρ₁ ρ₂).Realize A ↔ (ρ₁.Realize A → ρ₂.Realize A) := Iff.rfl
@[simp] lemma realize_neg {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (ρ : POASentence sig) : (POASentence.neg ρ).Realize A ↔ ¬ ρ.Realize A := Iff.rfl
@[simp] lemma realize_all {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) (ρ : POASentence (sig.addConstants X)) :
    (POASentence.all X ρ).Realize A ↔
      ∀ θ : (∀ u, X u → A.toMS.carrier u), ρ.Realize (A.expandConstants θ) := Iff.rfl
@[simp] lemma realize_ex {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (X : sig.DataSorts ⊕ sig.SysSorts → Type u) (ρ : POASentence (sig.addConstants X)) :
    (POASentence.ex X ρ).Realize A ↔
      ∃ θ : (∀ u, X u → A.toMS.carrier u), ρ.Realize (A.expandConstants θ) := Iff.rfl

end POASentence

/-- Satisfaction of an atomic `POA` sentence `a` in `A : POAlgebra sig`. -/
def POAAtom.Realize {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) : POAAtom sig → Prop
  | .inl a => A.toMS.eval a.lhs = A.toMS.eval a.rhs
  | .inr a => (A.le a.sort).le (A.toMS.eval a.lhs) (A.toMS.eval a.rhs)

@[simp] lemma POAAtom.realize_inl {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (a : EqAtom sig.toMS) : POAAtom.Realize A (.inl a) ↔ A.toMS.eval a.lhs = A.toMS.eval a.rhs :=
  Iff.rfl

@[simp] lemma POAAtom.realize_inr {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (a : TransAtom sig) :
    POAAtom.Realize A (.inr a) ↔ (A.le a.sort).le (A.toMS.eval a.lhs) (A.toMS.eval a.rhs) :=
  Iff.rfl

@[simp] lemma POAAtom.realize_toSentence {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (a : POAAtom sig) : (POAAtom.toSentence a).Realize A ↔ POAAtom.Realize A a := by
  cases a <;> rfl

/-- A `POA` algebra `A` models a set `T` of `POA` sentences iff `A` realizes every `ρ ∈ T`. -/
def POATheoryModels {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (T : Set (POASentence sig)) : Prop :=
  ∀ ρ ∈ T, ρ.Realize A

@[simp, grind =] lemma poaTheoryModels_iff {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (T : Set (POASentence sig)) : POATheoryModels A T ↔ ∀ ρ ∈ T, ρ.Realize A := Iff.rfl

private lemma realize_msSentenceToPOA {msig : MSASignature.{u}} (ρ : MSSentence msig) :
    ∀ {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) (h : sig.toMS = msig),
      (msSentenceToPOA ρ sig h).Realize A ↔ ρ.Realize (h ▸ A.toMS) := by
  induction ρ with
  | top => intro sig A h; simp [msSentenceToPOA]
  | bot => intro sig A h; simp [msSentenceToPOA]
  | eq a => intro sig A h; subst h; simp [msSentenceToPOA]
  | conj ρ₁ ρ₂ ih₁ ih₂ => intro sig A h; simp [msSentenceToPOA, ih₁ A h, ih₂ A h]
  | disj ρ₁ ρ₂ ih₁ ih₂ => intro sig A h; simp [msSentenceToPOA, ih₁ A h, ih₂ A h]
  | imp ρ₁ ρ₂ ih₁ ih₂ => intro sig A h; simp [msSentenceToPOA, ih₁ A h, ih₂ A h]
  | neg ρ ih => intro sig A h; simp [msSentenceToPOA, ih A h]
  | all X ρ ih =>
      intro sig A h; subst h
      simp only [msSentenceToPOA, POASentence.realize_all, MSSentence.realize_all]
      exact forall_congr' fun θ ↦ ih (A.expandConstants θ) rfl
  | ex X ρ ih =>
      intro sig A h; subst h
      simp only [msSentenceToPOA, POASentence.realize_ex, MSSentence.realize_ex]
      exact exists_congr fun θ ↦ ih (A.expandConstants θ) rfl

/-- Satisfaction of an `MSA` sentence translated into `POASentence` coincides with `MSA`
satisfaction in `A.toMS`. -/
@[simp] theorem realize_msToPOASentence_iff {sig : POASignature.{u}}
    (A : POAlgebra.{u, v} sig) (ρ : MSSentence sig.toMS) :
    (msToPOASentence ρ).Realize A ↔ ρ.Realize A.toMS :=
  realize_msSentenceToPOA ρ A rfl

/-- Satisfaction of `condEqToPOASentence c` in `A` coincides with `c.HoldsIn A.toMS`. -/
@[simp] theorem realize_condEqToPOASentence_iff {sig : POASignature.{u}}
    (A : POAlgebra.{u, v} sig) (c : CondEq sig.toMS) :
    (condEqToPOASentence c).Realize A ↔ c.HoldsIn A.toMS := by
  rw [condEqToPOASentence_def, realize_msToPOASentence_iff, CondEq.realize_toMSSentence_iff]

private lemma realize_foldr_atoms {sig : POASignature.{u}} (B : POAlgebra.{u, v} sig)
    (ps : List (POAAtom sig)) (concl : POASentence sig) :
    (ps.foldr (fun a acc ↦ .imp (POAAtom.toSentence a) acc) concl).Realize B ↔
      ((∀ a ∈ POAAtom.eqSet ps, B.toMS.eval a.lhs = B.toMS.eval a.rhs) ∧
       (∀ a ∈ POAAtom.transSet ps, (B.le a.sort).le (B.toMS.eval a.lhs) (B.toMS.eval a.rhs)) →
        concl.Realize B) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldr_cons, POASentence.realize_imp, POAAtom.realize_toSentence, ih]
      rcases p with a | a
      · simp only [POAAtom.realize_inl, POAAtom.mem_eqSet_iff, POAAtom.mem_transSet_iff,
          List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
        constructor
        · intro h ⟨heq, htr⟩
          exact (h (heq a (Or.inl rfl))) ⟨fun b hb ↦ heq b (Or.inr hb), htr⟩
        · intro h ha ⟨heq, htr⟩
          exact h ⟨fun b hb ↦ hb.elim (fun hba ↦ hba ▸ ha) (heq b), htr⟩
      · simp only [POAAtom.realize_inr, POAAtom.mem_eqSet_iff, POAAtom.mem_transSet_iff,
          List.mem_cons, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h ⟨heq, htr⟩
          exact (h (htr a (Or.inl rfl))) ⟨heq, fun b hb ↦ htr b (Or.inr hb)⟩
        · intro h ha ⟨heq, htr⟩
          exact h ⟨heq, fun b hb ↦ hb.elim (fun hba ↦ hba ▸ ha) (htr b)⟩

namespace HornSentence

/-- A `HornSentence h` holds in `A : POAlgebra sig` iff every valuation satisfying `H_=` and `H_→`
satisfies the conclusion atom `h.concl`. -/
def HoldsIn {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) (h : HornSentence sig) : Prop :=
  ∀ θ : (∀ u, h.vars u → A.toMS.carrier u),
    (∀ a ∈ POAAtom.eqSet h.premises,
      (A.expandConstants θ).toMS.eval a.lhs = (A.expandConstants θ).toMS.eval a.rhs) →
    (∀ a ∈ POAAtom.transSet h.premises,
      (A.le a.sort).le ((A.expandConstants θ).toMS.eval a.lhs)
        ((A.expandConstants θ).toMS.eval a.rhs)) →
    POAAtom.Realize (A.expandConstants θ) h.concl

@[simp, grind =] lemma holdsIn_iff {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (h : HornSentence sig) :
    h.HoldsIn A ↔
      ∀ θ : (∀ u, h.vars u → A.toMS.carrier u),
        (∀ a ∈ POAAtom.eqSet h.premises,
          (A.expandConstants θ).toMS.eval a.lhs = (A.expandConstants θ).toMS.eval a.rhs) →
        (∀ a ∈ POAAtom.transSet h.premises,
          (A.le a.sort).le ((A.expandConstants θ).toMS.eval a.lhs)
            ((A.expandConstants θ).toMS.eval a.rhs)) →
        POAAtom.Realize (A.expandConstants θ) h.concl := Iff.rfl

/-- Satisfaction of `h.toPOASentence` in `A` is equivalent to `h.HoldsIn A`. -/
@[simp] theorem realize_toPOASentence_iff {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (h : HornSentence sig) : h.toPOASentence.Realize A ↔ h.HoldsIn A := by
  rw [toPOASentence_def, POASentence.realize_all, holdsIn_iff]
  refine forall_congr' fun θ ↦ ?_
  rw [realize_foldr_atoms, POAAtom.realize_toSentence, and_imp]
  rfl

end HornSentence

namespace CondTrans

/-- A conditional transition `γ` holds in `A` iff every variable valuation satisfying `γ.eqSet`
and `γ.transSet` satisfies the conclusion transition `γ.lhs ≤ γ.rhs`. -/
def HoldsIn {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) (γ : CondTrans sig) : Prop :=
  ∀ θ : (∀ u, γ.vars u → A.toMS.carrier u),
    (∀ a ∈ γ.eqSet,
      (A.expandConstants θ).toMS.eval a.lhs = (A.expandConstants θ).toMS.eval a.rhs) →
    (∀ a ∈ γ.transSet,
      (A.le a.sort).le ((A.expandConstants θ).toMS.eval a.lhs)
        ((A.expandConstants θ).toMS.eval a.rhs)) →
    (A.le γ.sort).le ((A.expandConstants θ).toMS.eval γ.lhs)
      ((A.expandConstants θ).toMS.eval γ.rhs)

@[simp, grind =] lemma holdsIn_iff {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (γ : CondTrans sig) :
    γ.HoldsIn A ↔
      ∀ θ : (∀ u, γ.vars u → A.toMS.carrier u),
        (∀ a ∈ γ.eqSet,
          (A.expandConstants θ).toMS.eval a.lhs = (A.expandConstants θ).toMS.eval a.rhs) →
        (∀ a ∈ γ.transSet,
          (A.le a.sort).le ((A.expandConstants θ).toMS.eval a.lhs)
            ((A.expandConstants θ).toMS.eval a.rhs)) →
        (A.le γ.sort).le ((A.expandConstants θ).toMS.eval γ.lhs)
          ((A.expandConstants θ).toMS.eval γ.rhs) := Iff.rfl

lemma toHornSentence_holdsIn_iff {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (γ : CondTrans sig) : γ.toHornSentence.HoldsIn A ↔ γ.HoldsIn A := Iff.rfl

/-- Satisfaction of `γ.toPOASentence` in `A` is equivalent to `γ.HoldsIn A`. -/
@[simp] theorem realize_toPOASentence_iff {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig)
    (γ : CondTrans sig) : γ.toPOASentence.Realize A ↔ γ.HoldsIn A :=
  HornSentence.realize_toPOASentence_iff A γ.toHornSentence

end CondTrans

/-! ### 2. POA Signature Morphisms, Translations, Reducts, and Satisfaction Lemma -/

/-- Morphism of `POA` signatures `sig₁ → sig₂`: maps data sorts to data sorts, system sorts to
system sorts, and operation symbols equivariantly. -/
@[ext] structure POASignatureHom (sig₁ sig₂ : POASignature.{u}) : Type u where
  /-- Map on data sorts. -/
  onData : sig₁.DataSorts → sig₂.DataSorts
  /-- Map on system sorts. -/
  onSys : sig₁.SysSorts → sig₂.SysSorts
  /-- Map on operation symbols respecting `Sum.map onData onSys`. -/
  onOp : ∀ {w : List (sig₁.DataSorts ⊕ sig₁.SysSorts)} {s : sig₁.DataSorts ⊕ sig₁.SysSorts},
    sig₁.op w s → sig₂.op (w.map (Sum.map onData onSys)) (Sum.map onData onSys s)

namespace POASignatureHom

/-- Underlying `MSA` signature morphism `sig₁.toMS → sig₂.toMS`. -/
@[reducible] def toMS {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    MSASignatureHom sig₁.toMS sig₂.toMS where
  onSort := Sum.map φ.onData φ.onSys
  onOp := φ.onOp

lemma toMS_onSort {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    φ.toMS.onSort = Sum.map φ.onData φ.onSys := rfl
lemma toMS_onOp {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    {w : List (sig₁.DataSorts ⊕ sig₁.SysSorts)} {s : sig₁.DataSorts ⊕ sig₁.SysSorts}
    (f : sig₁.op w s) : φ.toMS.onOp f = φ.onOp f := rfl

/-- Identity `POA` signature morphism on `sig`. -/
protected def id (sig : POASignature.{u}) : POASignatureHom sig sig where
  onData := _root_.id
  onSys := _root_.id
  onOp {w s} f :=
    cast (by
      have h1 : Sum.map (_root_.id : sig.DataSorts → sig.DataSorts)
          (_root_.id : sig.SysSorts → sig.SysSorts) = _root_.id :=
        funext fun x ↦ by cases x <;> rfl
      rw [h1, List.map_id]; rfl) f

@[simp] lemma id_onData (sig : POASignature.{u}) :
    (POASignatureHom.id sig).onData = _root_.id := rfl
@[simp] lemma id_onSys (sig : POASignature.{u}) :
    (POASignatureHom.id sig).onSys = _root_.id := rfl
@[simp] lemma id_toMS (sig : POASignature.{u}) :
    (POASignatureHom.id sig).toMS = MSASignatureHom.id sig.toMS := by
  refine MSASignatureHom.ext_onOp (funext fun x ↦ by cases x <;> rfl) fun {w s} f ↦ ?_
  simp only [POASignatureHom.id, MSASignatureHom.id_onOp]
  exact (cast_heq _ f).trans (cast_heq _ f).symm

/-- Composition of `POA` signature morphisms `ψ ∘ φ`. -/
def comp {sig₁ sig₂ sig₃ : POASignature.{u}}
    (ψ : POASignatureHom sig₂ sig₃) (φ : POASignatureHom sig₁ sig₂) :
    POASignatureHom sig₁ sig₃ where
  onData := ψ.onData ∘ φ.onData
  onSys := ψ.onSys ∘ φ.onSys
  onOp {w s} f :=
    cast (congrArg (fun ρ : sig₁.DataSorts ⊕ sig₁.SysSorts → sig₃.DataSorts ⊕ sig₃.SysSorts ↦
      sig₃.op (w.map ρ) (ρ s)) (Sum.map_comp_map ψ.onData ψ.onSys φ.onData φ.onSys))
      (cast (congrArg
        (fun w' ↦ sig₃.op w' (Sum.map ψ.onData ψ.onSys (Sum.map φ.onData φ.onSys s)))
        (List.map_map (g := Sum.map ψ.onData ψ.onSys)
          (f := Sum.map φ.onData φ.onSys) (l := w))) (ψ.onOp (φ.onOp f)))

@[simp] lemma comp_onData {sig₁ sig₂ sig₃ : POASignature.{u}}
    (ψ : POASignatureHom sig₂ sig₃) (φ : POASignatureHom sig₁ sig₂) :
    (ψ.comp φ).onData = ψ.onData ∘ φ.onData := rfl
@[simp] lemma comp_onSys {sig₁ sig₂ sig₃ : POASignature.{u}}
    (ψ : POASignatureHom sig₂ sig₃) (φ : POASignatureHom sig₁ sig₂) :
    (ψ.comp φ).onSys = ψ.onSys ∘ φ.onSys := rfl
@[simp] lemma comp_toMS {sig₁ sig₂ sig₃ : POASignature.{u}}
    (ψ : POASignatureHom sig₂ sig₃) (φ : POASignatureHom sig₁ sig₂) :
    (ψ.comp φ).toMS = ψ.toMS.comp φ.toMS := by
  refine MSASignatureHom.ext_onOp (funext fun x ↦ by cases x <;> rfl) fun {w s} f ↦ ?_
  simp only [comp, MSASignatureHom.comp_onOp]
  exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)

/-- Equality of `POA` signature morphisms from equality of underlying `MSA` signature morphisms. -/
lemma eq_of_toMS_eq {sig₁ sig₂ : POASignature.{u}} {φ ψ : POASignatureHom sig₁ sig₂}
    (h : φ.toMS = ψ.toMS) : φ = ψ := by
  have hs : Sum.map φ.onData φ.onSys = Sum.map ψ.onData ψ.onSys :=
    congrArg MSASignatureHom.onSort h
  have hd : φ.onData = ψ.onData := funext fun d ↦ Sum.inl.inj (congrFun hs (.inl d))
  have hsys : φ.onSys = ψ.onSys := funext fun s ↦ Sum.inr.inj (congrFun hs (.inr s))
  cases φ; cases ψ; dsimp at hd hsys; subst hd hsys
  congr 1; funext w s f
  exact eq_of_heq (MSASignatureHom.congr_heq_onOp h f)

@[simp] lemma id_comp {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    (POASignatureHom.id sig₂).comp φ = φ :=
  eq_of_toMS_eq (by simp)

@[simp] lemma comp_id {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    φ.comp (POASignatureHom.id sig₁) = φ :=
  eq_of_toMS_eq (by simp)

@[simp] lemma comp_assoc {sig₁ sig₂ sig₃ sig₄ : POASignature.{u}}
    (χ : POASignatureHom sig₃ sig₄) (ψ : POASignatureHom sig₂ sig₃)
    (φ : POASignatureHom sig₁ sig₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  eq_of_toMS_eq (by simp)

end POASignatureHom

/-- Category structure on `POASignature.{u}`. -/
instance instCategoryPOASignature :
    CategoryTheory.Category.{u, u + 1} POASignature.{u} where
  Hom := POASignatureHom; id := POASignatureHom.id; comp φ ψ := POASignatureHom.comp ψ φ
  id_comp _ := POASignatureHom.comp_id _; comp_id _ := POASignatureHom.id_comp _
  assoc _ _ _ := (POASignatureHom.comp_assoc _ _ _).symm

namespace POASignatureHom

/-- Extends `φ : POASignatureHom sig₁ sig₂` to `sig₁.addConstants X →
sig₂.addConstants (PushVar φ.toMS.onSort X)`. -/
def addConstants {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u) :
    POASignatureHom (sig₁.addConstants X) (sig₂.addConstants (PushVar φ.toMS.onSort X)) where
  onData := φ.onData
  onSys := φ.onSys
  onOp {w s} f := match w, s, f with
    | [], _, Sum.inl f => Sum.inl (φ.onOp f)
    | [], _, Sum.inr x => Sum.inr (.mk x)
    | _ :: _, _, f => φ.onOp f

@[simp] lemma addConstants_onData {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u) : (φ.addConstants X).onData = φ.onData := rfl
@[simp] lemma addConstants_onSys {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u) : (φ.addConstants X).onSys = φ.onSys := rfl
@[simp] lemma addConstants_toMS {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u) :
    (φ.addConstants X).toMS = φ.toMS.addConstants X := by
  refine MSASignatureHom.ext_onOp rfl fun {w s} f ↦ ?_
  cases w with
  | nil =>
      change sig₁.op [] s ⊕ X s at f
      rcases s with s | s <;> rcases f with f | x <;> rfl
  | cons _ _ => rfl

/-- Translates an atomic transition `TransAtom sig₁` along `φ : POASignatureHom sig₁ sig₂`. -/
def mapTransAtom {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : TransAtom sig₁) : TransAtom sig₂ where
  sort := φ.onSys a.sort
  lhs := φ.toMS.mapGroundTerm a.lhs
  rhs := φ.toMS.mapGroundTerm a.rhs

@[simp] lemma mapTransAtom_sort {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : TransAtom sig₁) : (φ.mapTransAtom a).sort = φ.onSys a.sort := rfl
@[simp] lemma mapTransAtom_lhs {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : TransAtom sig₁) : (φ.mapTransAtom a).lhs = φ.toMS.mapGroundTerm a.lhs := rfl
@[simp] lemma mapTransAtom_rhs {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : TransAtom sig₁) : (φ.mapTransAtom a).rhs = φ.toMS.mapGroundTerm a.rhs := rfl

/-- Translates an atomic `POA` sentence along `φ : POASignatureHom sig₁ sig₂`. -/
def mapPOAAtom {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    POAAtom sig₁ → POAAtom sig₂
  | .inl a => .inl (φ.toMS.mapEqAtom a)
  | .inr a => .inr (φ.mapTransAtom a)

@[simp] lemma mapPOAAtom_inl {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁.toMS) : φ.mapPOAAtom (.inl a) = .inl (φ.toMS.mapEqAtom a) := rfl
@[simp] lemma mapPOAAtom_inr {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : TransAtom sig₁) : φ.mapPOAAtom (.inr a) = .inr (φ.mapTransAtom a) := rfl

/-- Translates a conditional transition `CondTrans sig₁` along `φ : POASignatureHom sig₁ sig₂`. -/
def mapCondTrans {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (γ : CondTrans sig₁) : CondTrans sig₂ where
  vars := PushVar φ.toMS.onSort γ.vars
  premises := γ.premises.map (φ.addConstants γ.vars).mapPOAAtom
  sort := φ.onSys γ.sort
  lhs := (φ.addConstants γ.vars).toMS.mapGroundTerm γ.lhs
  rhs := (φ.addConstants γ.vars).toMS.mapGroundTerm γ.rhs

@[simp] lemma mapCondTrans_vars {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (γ : CondTrans sig₁) : (φ.mapCondTrans γ).vars = PushVar φ.toMS.onSort γ.vars := rfl
@[simp] lemma mapCondTrans_premises {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (γ : CondTrans sig₁) :
    (φ.mapCondTrans γ).premises = γ.premises.map (φ.addConstants γ.vars).mapPOAAtom := rfl
@[simp] lemma mapCondTrans_sort {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (γ : CondTrans sig₁) : (φ.mapCondTrans γ).sort = φ.onSys γ.sort := rfl
@[simp] lemma mapCondTrans_lhs {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (γ : CondTrans sig₁) :
    (φ.mapCondTrans γ).lhs = (φ.addConstants γ.vars).toMS.mapGroundTerm γ.lhs := rfl
@[simp] lemma mapCondTrans_rhs {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (γ : CondTrans sig₁) :
    (φ.mapCondTrans γ).rhs = (φ.addConstants γ.vars).toMS.mapGroundTerm γ.rhs := rfl

/-- Translates a `HornSentence sig₁` along `φ : POASignatureHom sig₁ sig₂`. -/
def mapHornSentence {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (h : HornSentence sig₁) : HornSentence sig₂ where
  vars := PushVar φ.toMS.onSort h.vars
  premises := h.premises.map (φ.addConstants h.vars).mapPOAAtom
  concl := (φ.addConstants h.vars).mapPOAAtom h.concl

/-- Translates a `POASentence sig₁` along `φ : POASignatureHom sig₁ sig₂`. -/
def mapPOASentence : ∀ {sig₁ sig₂ : POASignature.{u}}, POASignatureHom sig₁ sig₂ →
    POASentence sig₁ → POASentence sig₂
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, φ, .eq a => .eq (φ.toMS.mapEqAtom a)
  | _, _, φ, .trans a => .trans (φ.mapTransAtom a)
  | _, _, φ, .conj ρ₁ ρ₂ => .conj (φ.mapPOASentence ρ₁) (φ.mapPOASentence ρ₂)
  | _, _, φ, .disj ρ₁ ρ₂ => .disj (φ.mapPOASentence ρ₁) (φ.mapPOASentence ρ₂)
  | _, _, φ, .imp ρ₁ ρ₂ => .imp (φ.mapPOASentence ρ₁) (φ.mapPOASentence ρ₂)
  | _, _, φ, .neg ρ => .neg (φ.mapPOASentence ρ)
  | _, _, φ, .all X ρ => .all (PushVar φ.toMS.onSort X) ((φ.addConstants X).mapPOASentence ρ)
  | _, _, φ, .ex X ρ => .ex (PushVar φ.toMS.onSort X) ((φ.addConstants X).mapPOASentence ρ)

@[simp] lemma mapPOASentence_top {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    φ.mapPOASentence .top = .top := rfl
@[simp] lemma mapPOASentence_bot {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂) :
    φ.mapPOASentence .bot = .bot := rfl
@[simp] lemma mapPOASentence_eq {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁.toMS) : φ.mapPOASentence (.eq a) = .eq (φ.toMS.mapEqAtom a) := rfl
@[simp] lemma mapPOASentence_trans {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (a : TransAtom sig₁) : φ.mapPOASentence (.trans a) = .trans (φ.mapTransAtom a) := rfl
@[simp] lemma mapPOASentence_conj {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (ρ₁ ρ₂ : POASentence sig₁) :
    φ.mapPOASentence (.conj ρ₁ ρ₂) = .conj (φ.mapPOASentence ρ₁) (φ.mapPOASentence ρ₂) := rfl
@[simp] lemma mapPOASentence_disj {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (ρ₁ ρ₂ : POASentence sig₁) :
    φ.mapPOASentence (.disj ρ₁ ρ₂) = .disj (φ.mapPOASentence ρ₁) (φ.mapPOASentence ρ₂) := rfl
@[simp] lemma mapPOASentence_imp {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (ρ₁ ρ₂ : POASentence sig₁) :
    φ.mapPOASentence (.imp ρ₁ ρ₂) = .imp (φ.mapPOASentence ρ₁) (φ.mapPOASentence ρ₂) := rfl
@[simp] lemma mapPOASentence_neg {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (ρ : POASentence sig₁) : φ.mapPOASentence (.neg ρ) = .neg (φ.mapPOASentence ρ) := rfl
@[simp] lemma mapPOASentence_all {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u) (ρ : POASentence (sig₁.addConstants X)) :
    φ.mapPOASentence (.all X ρ) =
      .all (PushVar φ.toMS.onSort X) ((φ.addConstants X).mapPOASentence ρ) := rfl
@[simp] lemma mapPOASentence_ex {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u) (ρ : POASentence (sig₁.addConstants X)) :
    φ.mapPOASentence (.ex X ρ) =
      .ex (PushVar φ.toMS.onSort X) ((φ.addConstants X).mapPOASentence ρ) := rfl

@[simp] lemma mapPOASentence_toSentence {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (a : POAAtom sig₁) :
    φ.mapPOASentence (POAAtom.toSentence a) = POAAtom.toSentence (φ.mapPOAAtom a) := by
  cases a <;> rfl

private lemma mapPOASentence_foldr_atoms {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (ps : List (POAAtom sig₁)) (concl : POASentence sig₁) :
    φ.mapPOASentence (ps.foldr (fun a acc ↦ .imp (POAAtom.toSentence a) acc) concl) =
      (ps.map φ.mapPOAAtom).foldr (fun a acc ↦ .imp (POAAtom.toSentence a) acc)
        (φ.mapPOASentence concl) := by
  induction ps with | nil => rfl | cons a ps ih => simp [ih]

@[simp] lemma mapPOASentence_condTrans {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (γ : CondTrans sig₁) :
    φ.mapPOASentence γ.toPOASentence = (φ.mapCondTrans γ).toPOASentence := by
  rw [CondTrans.toPOASentence_def, CondTrans.toPOASentence_def]
  simp only [mapPOASentence_all, mapPOASentence_foldr_atoms, mapPOASentence_trans,
    mapCondTrans_vars, mapCondTrans_premises, mapCondTrans_sort, mapCondTrans_lhs,
    mapCondTrans_rhs]
  rfl

end POASignatureHom

lemma pointwiseRel_mapSort {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (A' : POAlgebra.{u, v} sig₂) :
    ∀ {w : List (sig₁.DataSorts ⊕ sig₁.SysSorts)}
      (xs ys : ArgList (fun u ↦ A'.toMS.carrier (φ.toMS.onSort u)) w),
      PointwiseRel sig₁ (fun u ↦ A'.toMS.carrier (φ.toMS.onSort u))
        (fun s ↦ A'.le (φ.onSys s)) xs ys →
      PointwiseRel sig₂ A'.toMS.carrier A'.le
        (xs.mapSort φ.toMS.onSort (fun _ x ↦ x)) (ys.mapSort φ.toMS.onSort (fun _ x ↦ x))
  | [], .nil, .nil, _ => .nil
  | u :: _, .cons x xs, .cons y ys, .cons hxy hrest => by
      have h1 : SortPreorder sig₂ A'.toMS.carrier A'.le (φ.toMS.onSort u) x y := by
        cases u <;> exact hxy
      exact .cons h1 (pointwiseRel_mapSort φ A' xs ys hrest)

/-- Contravariant reduct `A'|_φ` of a `POA` algebra `A'` along `φ : POASignatureHom sig₁ sig₂`. -/
def POAlgebra.reduct {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    (A' : POAlgebra.{u, v} sig₂) : POAlgebra.{u, v} sig₁ where
  toMS := A'.toMS.reduct φ.toMS
  le s := A'.le (φ.onSys s)
  monotone' f xs ys h :=
    A'.monotone (φ.onOp f) (pointwiseRel_mapSort φ A' xs ys h)

@[simp] lemma POAlgebra.reduct_toMS {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (A' : POAlgebra.{u, v} sig₂) :
    (A'.reduct φ).toMS = A'.toMS.reduct φ.toMS := rfl
@[simp] lemma POAlgebra.reduct_le {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (A' : POAlgebra.{u, v} sig₂) (s : sig₁.SysSorts) :
    (A'.reduct φ).le s = A'.le (φ.onSys s) := rfl

/-- Reduct along the identity `POA` signature morphism is the identity on `POAlgebra`. -/
@[simp] theorem POAlgebra.reduct_id {sig : POASignature.{u}} (A : POAlgebra.{u, v} sig) :
    A.reduct (POASignatureHom.id sig) = A :=
  POAlgebra.ext' (by simp) (fun _ _ _ ↦ Iff.rfl)

/-- Reduct along a composite `POA` signature morphism `ψ ∘ φ` equals iterated reduct. -/
@[simp] theorem POAlgebra.reduct_comp {sig₁ sig₂ sig₃ : POASignature.{u}}
    (ψ : POASignatureHom sig₂ sig₃) (φ : POASignatureHom sig₁ sig₂)
    (A : POAlgebra.{u, v} sig₃) :
    (A.reduct ψ).reduct φ = A.reduct (ψ.comp φ) :=
  POAlgebra.ext' (by simp) (fun _ _ _ ↦ Iff.rfl)

/-- Reduct of a `POA` homomorphism along `φ : POASignatureHom sig₁ sig₂`. -/
def POAHom.reduct {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    {A' : POAlgebra.{u, v₁} sig₂} {B' : POAlgebra.{u, v₂} sig₂} (h : POAHom A' B') :
    POAHom (A'.reduct φ) (B'.reduct φ) where
  toMS := h.toMS.reduct φ.toMS
  monotone' s _ _ hxy := h.monotone (φ.onSys s) hxy

@[simp] lemma POAHom.reduct_toMS {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    {A' : POAlgebra.{u, v₁} sig₂} {B' : POAlgebra.{u, v₂} sig₂} (h : POAHom A' B') :
    (h.reduct φ).toMS = h.toMS.reduct φ.toMS := rfl
@[simp] lemma POAHom.reduct_apply {sig₁ sig₂ : POASignature.{u}} (φ : POASignatureHom sig₁ sig₂)
    {A' : POAlgebra.{u, v₁} sig₂} {B' : POAlgebra.{u, v₂} sig₂} (h : POAHom A' B')
    (u : sig₁.DataSorts ⊕ sig₁.SysSorts) (x : A'.toMS.carrier (φ.toMS.onSort u)) :
    h.reduct φ u x = h (φ.toMS.onSort u) x := rfl

lemma poa_expandConstants_reduct_addConstants {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (X : sig₁.DataSorts ⊕ sig₁.SysSorts → Type u)
    (A' : POAlgebra.{u, v} sig₂)
    (θ : ∀ t, PushVar φ.toMS.onSort X t → A'.toMS.carrier t) :
    (A'.expandConstants θ).reduct (φ.addConstants X) =
      (A'.reduct φ).expandConstants
        (PushVar.equivVal φ.toMS.onSort X A'.toMS.carrier θ) := by
  refine POAlgebra.ext' ?_ (fun _ _ _ ↦ Iff.rfl)
  rw [POAlgebra.reduct_toMS, POAlgebra.expandConstants_toMS, POASignatureHom.addConstants_toMS]
  exact expandConstants_reduct_addConstants φ.toMS X A'.toMS θ

/-- Satisfaction Lemma for `POA` sentences along `POA` signature morphisms. -/
theorem poaSentence_realize_map {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (A' : POAlgebra.{u, v} sig₂) :
    ∀ (ρ : POASentence sig₁), (φ.mapPOASentence ρ).Realize A' ↔ ρ.Realize (A'.reduct φ)
  | .top => by simp
  | .bot => by simp
  | .eq a => by
      simp only [POASignatureHom.mapPOASentence_eq, POASentence.realize_eq,
        MSASignatureHom.mapEqAtom_sort, MSASignatureHom.mapEqAtom_lhs,
        MSASignatureHom.mapEqAtom_rhs, POAlgebra.reduct_toMS]
      rw [eval_mapGroundTerm, eval_mapGroundTerm]; exact Iff.rfl
  | .trans a => by
      simp only [POASignatureHom.mapPOASentence_trans, POASentence.realize_trans,
        POASignatureHom.mapTransAtom_sort, POASignatureHom.mapTransAtom_lhs,
        POASignatureHom.mapTransAtom_rhs, POAlgebra.reduct_toMS]
      have hl : A'.toMS.eval (φ.toMS.mapGroundTerm a.lhs) =
          (A'.toMS.reduct φ.toMS).eval a.lhs := eval_mapGroundTerm φ.toMS A'.toMS a.lhs
      have hr : A'.toMS.eval (φ.toMS.mapGroundTerm a.rhs) =
          (A'.toMS.reduct φ.toMS).eval a.rhs := eval_mapGroundTerm φ.toMS A'.toMS a.rhs
      exact iff_of_eq (congrArg₂ (A'.le (φ.onSys a.sort)).le hl hr)
  | .conj ρ₁ ρ₂ => by
      simp [poaSentence_realize_map φ A' ρ₁, poaSentence_realize_map φ A' ρ₂]
  | .disj ρ₁ ρ₂ => by
      simp [poaSentence_realize_map φ A' ρ₁, poaSentence_realize_map φ A' ρ₂]
  | .imp ρ₁ ρ₂ => by
      simp [poaSentence_realize_map φ A' ρ₁, poaSentence_realize_map φ A' ρ₂]
  | .neg ρ => by simp [poaSentence_realize_map φ A' ρ]
  | .all X ρ => by
      simp only [POASignatureHom.mapPOASentence_all, POASentence.realize_all]
      refine (PushVar.equivVal φ.toMS.onSort X A'.toMS.carrier).forall_congr fun θ ↦ ?_
      rw [poaSentence_realize_map (φ.addConstants X) (A'.expandConstants θ) ρ,
        poa_expandConstants_reduct_addConstants]
  | .ex X ρ => by
      simp only [POASignatureHom.mapPOASentence_ex, POASentence.realize_ex]
      refine (PushVar.equivVal φ.toMS.onSort X A'.toMS.carrier).exists_congr fun θ ↦ ?_
      rw [poaSentence_realize_map (φ.addConstants X) (A'.expandConstants θ) ρ,
        poa_expandConstants_reduct_addConstants]

/-- Satisfaction Lemma for conditional transitions along `POA` signature morphisms. -/
theorem condTrans_holdsIn_map {sig₁ sig₂ : POASignature.{u}}
    (φ : POASignatureHom sig₁ sig₂) (A' : POAlgebra.{u, v} sig₂) (γ : CondTrans sig₁) :
    (φ.mapCondTrans γ).HoldsIn A' ↔ γ.HoldsIn (A'.reduct φ) := by
  rw [← CondTrans.realize_toPOASentence_iff, ← CondTrans.realize_toPOASentence_iff,
    ← POASignatureHom.mapPOASentence_condTrans]
  exact poaSentence_realize_map φ A' γ.toPOASentence

end Papers.arxiv_2204_12133
