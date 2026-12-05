module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "Strong Equivalence of
   Logic Programs with Counting", arXiv:2205.07783, https://arxiv.org/abs/2205.07783. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic

/-!
# Infinitary Propositional Logic of Here-and-There (`HT∞`)

This module formalizes infinitary propositional formulas, their classical satisfaction, the
Ferraris--Truszczynski reduct, stable models, strong equivalence, HT-interpretations, and the
infinitary deductive system `HT∞` of Harrison, Lifschitz, Pearce, and Valverde (2017) as
reviewed in Section 8 of Lifschitz (`arXiv:2205.07783`).

## Main definitions

* `Papers.arxiv_2205_07783.InfFormula`: infinitary propositional formulas over an atom type
  `Atom : Type u` with small-indexed conjunctions and disjunctions.
* `Papers.arxiv_2205_07783.ClassicalSat`, `reduct`, `StableModel`, `StronglyEquivFormula`:
  classical satisfaction, the Truszczynski (2012) reduct, stable models, and strong equivalence.
* `Papers.arxiv_2205_07783.HTSat`: satisfaction in an HT-interpretation `⟨H, T⟩` with `H ⊆ T`.
* `Papers.arxiv_2205_07783.ProvableHTInf`, `EquivHTInf`: derivability and equivalence in `HT∞`
  extended by an arbitrary set of extra axioms `Ax`.

## Main results

* `Papers.arxiv_2205_07783.classicalSat_reduct_iff_htSat`: correspondence between models of
  the reduct `F^T` and HT-models `⟨H, T⟩`.
* `Papers.arxiv_2205_07783.stronglyEquivFormula_iff_htSat`: two infinitary formulas are
  strongly equivalent iff they have the same HT-models.
* `Papers.arxiv_2205_07783.provableHTInf_iff_htValid`: soundness and completeness of `HT∞`
  with respect to HT-interpretations.
* `Papers.arxiv_2205_07783.stronglyEquivFormula_iff_equivHTInf`: Harrison--Lifschitz--
  Pearce--Valverde (2017, Corollary 2): strong equivalence iff equivalence in `HT∞`.
-/

public section

namespace Papers.arxiv_2205_07783

universe u

/-- Infinitary propositional formulas over an atom type `Atom : Type u`.
Conjunctions and disjunctions are indexed by arbitrary types `ι : Type u`, which is closed under
dependent products (needed for the infinitary distributivity axiom) and powersets `Set Atom`. -/
inductive InfFormula (Atom : Type u) : Type (u + 1)
  | atom : Atom → InfFormula Atom
  | conj : {ι : Type u} → (ι → InfFormula Atom) → InfFormula Atom
  | disj : {ι : Type u} → (ι → InfFormula Atom) → InfFormula Atom
  | imp : InfFormula Atom → InfFormula Atom → InfFormula Atom

namespace InfFormula

variable {Atom Atom' : Type u}

/-- Falsity `⊥`, defined as the empty disjunction `∅^∨`. -/
@[expose] def bot : InfFormula Atom :=
  .disj (ι := PEmpty) PEmpty.elim

/-- Truth `⊤`, defined as the empty conjunction `∅^∧`. -/
@[expose] def top : InfFormula Atom :=
  .conj (ι := PEmpty) PEmpty.elim

/-- Negation `¬F`, defined as `F → ⊥`. -/
@[expose] def neg (F : InfFormula Atom) : InfFormula Atom :=
  .imp F bot

/-- Binary conjunction `F ∧ G`. -/
@[expose] def binAnd (F G : InfFormula Atom) : InfFormula Atom :=
  .conj (ι := ULift Bool) (fun b ↦ if b.down then G else F)

/-- Binary disjunction `F ∨ G`. -/
@[expose] def binOr (F G : InfFormula Atom) : InfFormula Atom :=
  .disj (ι := ULift Bool) (fun b ↦ if b.down then G else F)

/-- Biconditional `F ↔ G`, defined as `(F → G) ∧ (G → F)`. -/
@[expose] def iff (F G : InfFormula Atom) : InfFormula Atom :=
  binAnd (.imp F G) (.imp G F)

/-- Simultaneous substitution of formulas for atoms in an infinitary formula. -/
def substAtom (σ : Atom → InfFormula Atom') : InfFormula Atom → InfFormula Atom'
  | .atom a => σ a
  | .conj f => .conj (fun i ↦ substAtom σ (f i))
  | .disj f => .disj (fun i ↦ substAtom σ (f i))
  | .imp F G => .imp (substAtom σ F) (substAtom σ G)

/-- Embedding of infinitary formulas along a map on atoms. -/
def mapAtom (g : Atom → Atom') : InfFormula Atom → InfFormula Atom' :=
  substAtom (fun a ↦ .atom (g a))

@[simp]
theorem substAtom_atom (σ : Atom → InfFormula Atom') (a : Atom) :
    substAtom σ (.atom a) = σ a := by rfl

@[simp]
theorem substAtom_conj (σ : Atom → InfFormula Atom') {ι : Type u} (f : ι → InfFormula Atom) :
    substAtom σ (.conj f) = .conj (fun i ↦ substAtom σ (f i)) := by rfl

@[simp]
theorem substAtom_disj (σ : Atom → InfFormula Atom') {ι : Type u} (f : ι → InfFormula Atom) :
    substAtom σ (.disj f) = .disj (fun i ↦ substAtom σ (f i)) := by rfl

@[simp]
theorem substAtom_imp (σ : Atom → InfFormula Atom') (F G : InfFormula Atom) :
    substAtom σ (.imp F G) = .imp (substAtom σ F) (substAtom σ G) := by rfl

@[simp]
theorem substAtom_bot (σ : Atom → InfFormula Atom') :
    substAtom σ (bot : InfFormula Atom) = bot := by
  change InfFormula.disj (fun i : PEmpty ↦ substAtom σ (PEmpty.elim i)) = bot
  congr 1
  funext i
  exact PEmpty.elim i

@[simp]
theorem substAtom_top (σ : Atom → InfFormula Atom') :
    substAtom σ (top : InfFormula Atom) = top := by
  change InfFormula.conj (fun i : PEmpty ↦ substAtom σ (PEmpty.elim i)) = top
  congr 1
  funext i
  exact PEmpty.elim i

@[simp]
theorem substAtom_neg (σ : Atom → InfFormula Atom') (F : InfFormula Atom) :
    substAtom σ (neg F) = neg (substAtom σ F) := by
  simp only [neg, substAtom_imp, substAtom_bot]

@[simp]
theorem substAtom_binAnd (σ : Atom → InfFormula Atom') (F G : InfFormula Atom) :
    substAtom σ (binAnd F G) = binAnd (substAtom σ F) (substAtom σ G) := by
  change InfFormula.conj (fun b : ULift Bool ↦ substAtom σ (if b.down then G else F)) = _
  congr 1
  funext ⟨b⟩
  cases b <;> rfl

@[simp]
theorem substAtom_binOr (σ : Atom → InfFormula Atom') (F G : InfFormula Atom) :
    substAtom σ (binOr F G) = binOr (substAtom σ F) (substAtom σ G) := by
  change InfFormula.disj (fun b : ULift Bool ↦ substAtom σ (if b.down then G else F)) = _
  congr 1
  funext ⟨b⟩
  cases b <;> rfl

@[simp]
theorem substAtom_iff (σ : Atom → InfFormula Atom') (F G : InfFormula Atom) :
    substAtom σ (iff F G) = iff (substAtom σ F) (substAtom σ G) := by
  simp only [iff, substAtom_binAnd, substAtom_imp]

@[simp]
theorem mapAtom_atom (g : Atom → Atom') (a : Atom) :
    mapAtom g (.atom a) = .atom (g a) := by rfl

@[simp]
theorem mapAtom_conj (g : Atom → Atom') {ι : Type u} (f : ι → InfFormula Atom) :
    mapAtom g (.conj f) = .conj (fun i ↦ mapAtom g (f i)) := by rfl

@[simp]
theorem mapAtom_disj (g : Atom → Atom') {ι : Type u} (f : ι → InfFormula Atom) :
    mapAtom g (.disj f) = .disj (fun i ↦ mapAtom g (f i)) := by rfl

@[simp]
theorem mapAtom_imp (g : Atom → Atom') (F G : InfFormula Atom) :
    mapAtom g (.imp F G) = .imp (mapAtom g F) (mapAtom g G) := by rfl

@[simp]
theorem mapAtom_bot (g : Atom → Atom') :
    mapAtom g (bot : InfFormula Atom) = bot :=
  substAtom_bot _

@[simp]
theorem mapAtom_top (g : Atom → Atom') :
    mapAtom g (top : InfFormula Atom) = top :=
  substAtom_top _

@[simp]
theorem mapAtom_neg (g : Atom → Atom') (F : InfFormula Atom) :
    mapAtom g (neg F) = neg (mapAtom g F) :=
  substAtom_neg _ F

@[simp]
theorem mapAtom_binAnd (g : Atom → Atom') (F G : InfFormula Atom) :
    mapAtom g (binAnd F G) = binAnd (mapAtom g F) (mapAtom g G) :=
  substAtom_binAnd _ F G

@[simp]
theorem mapAtom_binOr (g : Atom → Atom') (F G : InfFormula Atom) :
    mapAtom g (binOr F G) = binOr (mapAtom g F) (mapAtom g G) :=
  substAtom_binOr _ F G

@[simp]
theorem mapAtom_iff (g : Atom → Atom') (F G : InfFormula Atom) :
    mapAtom g (iff F G) = iff (mapAtom g F) (mapAtom g G) :=
  substAtom_iff _ F G

theorem substAtom_id (F : InfFormula Atom) : substAtom .atom F = F := by
  induction F with
  | atom a => rfl
  | conj f ih =>
    simp only [substAtom_conj]
    congr 1
    funext i
    exact ih i
  | disj f ih =>
    simp only [substAtom_disj]
    congr 1
    funext i
    exact ih i
  | imp F G ihF ihG =>
    simp only [substAtom_imp, ihF, ihG]

theorem substAtom_mapAtom {Atom'' : Type u} (σ : Atom' → InfFormula Atom'')
    (g : Atom → Atom') (F : InfFormula Atom) :
    substAtom σ (mapAtom g F) = substAtom (fun a ↦ σ (g a)) F := by
  unfold mapAtom
  induction F with
  | atom a => rfl
  | conj f ih =>
    simp only [substAtom_conj]
    congr 1
    funext i
    exact ih i
  | disj f ih =>
    simp only [substAtom_disj]
    congr 1
    funext i
    exact ih i
  | imp F G ihF ihG =>
    simp only [substAtom_imp, ihF, ihG]

end InfFormula

/-! ### Classical Semantics, Reduct, Stable Models, and HT-Interpretations -/

section Semantics

variable {Atom : Type u}

/-- Classical satisfaction of an infinitary propositional formula by a set of atoms `I`. -/
def ClassicalSat (I : Set Atom) : InfFormula Atom → Prop
  | .atom a => a ∈ I
  | .conj f => ∀ i, ClassicalSat I (f i)
  | .disj f => ∃ i, ClassicalSat I (f i)
  | .imp F G => ClassicalSat I F → ClassicalSat I G

@[simp]
theorem classicalSat_atom (I : Set Atom) (a : Atom) :
    ClassicalSat I (.atom a) ↔ a ∈ I := Iff.rfl

@[simp]
theorem classicalSat_conj (I : Set Atom) {ι : Type u} (f : ι → InfFormula Atom) :
    ClassicalSat I (.conj f) ↔ ∀ i, ClassicalSat I (f i) := Iff.rfl

@[simp]
theorem classicalSat_disj (I : Set Atom) {ι : Type u} (f : ι → InfFormula Atom) :
    ClassicalSat I (.disj f) ↔ ∃ i, ClassicalSat I (f i) := Iff.rfl

@[simp]
theorem classicalSat_imp (I : Set Atom) (F G : InfFormula Atom) :
    ClassicalSat I (.imp F G) ↔ (ClassicalSat I F → ClassicalSat I G) := Iff.rfl

@[simp]
theorem classicalSat_bot (I : Set Atom) : ¬ ClassicalSat I (.bot : InfFormula Atom) := by
  rintro ⟨⟨⟩, _⟩

@[simp]
theorem classicalSat_top (I : Set Atom) : ClassicalSat I (.top : InfFormula Atom) := by
  rintro ⟨⟩

@[simp]
theorem classicalSat_neg (I : Set Atom) (F : InfFormula Atom) :
    ClassicalSat I (.neg F) ↔ ¬ ClassicalSat I F := by
  simp only [InfFormula.neg, classicalSat_imp, classicalSat_bot, imp_false]

@[simp]
theorem classicalSat_binAnd (I : Set Atom) (F G : InfFormula Atom) :
    ClassicalSat I (.binAnd F G) ↔ ClassicalSat I F ∧ ClassicalSat I G := by
  constructor
  · intro h
    exact ⟨h ⟨false⟩, h ⟨true⟩⟩
  · rintro ⟨hF, hG⟩ ⟨b⟩
    cases b <;> assumption

@[simp]
theorem classicalSat_binOr (I : Set Atom) (F G : InfFormula Atom) :
    ClassicalSat I (.binOr F G) ↔ ClassicalSat I F ∨ ClassicalSat I G := by
  constructor
  · rintro ⟨⟨b⟩, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (hF | hG)
    · exact ⟨⟨false⟩, hF⟩
    · exact ⟨⟨true⟩, hG⟩

@[simp]
theorem classicalSat_iff (I : Set Atom) (F G : InfFormula Atom) :
    ClassicalSat I (.iff F G) ↔ (ClassicalSat I F ↔ ClassicalSat I G) := by
  simp only [InfFormula.iff, classicalSat_binAnd, classicalSat_imp, iff_iff_implies_and_implies]

/-- The Ferraris--Truszczynski reduct `F^I` of an infinitary propositional formula `F`
relative to an interpretation `I` (Truszczynski 2012, Section 2). -/
noncomputable def reduct (I : Set Atom) : InfFormula Atom → InfFormula Atom
  | .atom a => by
    classical
    exact if a ∈ I then .atom a else .bot
  | .conj f => by
    classical
    exact if ClassicalSat I (.conj f) then .conj (fun i ↦ reduct I (f i)) else .bot
  | .disj f => by
    classical
    exact if ClassicalSat I (.disj f) then .disj (fun i ↦ reduct I (f i)) else .bot
  | .imp F G => by
    classical
    exact if ClassicalSat I (.imp F G) then .imp (reduct I F) (reduct I G) else .bot

/-- A set of atoms `I` is a stable model of an infinitary formula `F` iff `I` is a
`⊆`-minimal classical model of the reduct `F^I`. -/
def StableModel (I : Set Atom) (F : InfFormula Atom) : Prop :=
  ClassicalSat I (reduct I F) ∧ ∀ H : Set Atom, H ⊂ I → ¬ ClassicalSat H (reduct I F)

/-- Two infinitary propositional formulas `F₁` and `F₂` are strongly equivalent iff `F₁ ∧ G`
and `F₂ ∧ G` have the same stable models for every infinitary formula `G`. -/
def StronglyEquivFormula (F₁ F₂ : InfFormula Atom) : Prop :=
  ∀ G : InfFormula Atom, ∀ I : Set Atom,
    StableModel I (.binAnd F₁ G) ↔ StableModel I (.binAnd F₂ G)

theorem StronglyEquivFormula.stableModel_binAnd_iff {F₁ F₂ : InfFormula Atom}
    (h : StronglyEquivFormula F₁ F₂) (G : InfFormula Atom) (I : Set Atom) :
    StableModel I (.binAnd F₁ G) ↔ StableModel I (.binAnd F₂ G) :=
  h G I

/-- Satisfaction of an infinitary propositional formula in an HT-interpretation `⟨H, T⟩`
(used with `H ⊆ T`). -/
def HTSat (H T : Set Atom) : InfFormula Atom → Prop
  | .atom a => a ∈ H
  | .conj f => ∀ i, HTSat H T (f i)
  | .disj f => ∃ i, HTSat H T (f i)
  | .imp F G => (HTSat H T F → HTSat H T G) ∧ (ClassicalSat T F → ClassicalSat T G)

@[simp]
theorem htSat_atom (H T : Set Atom) (a : Atom) :
    HTSat H T (.atom a) ↔ a ∈ H := Iff.rfl

@[simp]
theorem htSat_conj (H T : Set Atom) {ι : Type u} (f : ι → InfFormula Atom) :
    HTSat H T (.conj f) ↔ ∀ i, HTSat H T (f i) := Iff.rfl

@[simp]
theorem htSat_disj (H T : Set Atom) {ι : Type u} (f : ι → InfFormula Atom) :
    HTSat H T (.disj f) ↔ ∃ i, HTSat H T (f i) := Iff.rfl

@[simp]
theorem htSat_imp (H T : Set Atom) (F G : InfFormula Atom) :
    HTSat H T (.imp F G) ↔
      (HTSat H T F → HTSat H T G) ∧ (ClassicalSat T F → ClassicalSat T G) := Iff.rfl

@[simp]
theorem htSat_bot (H T : Set Atom) : ¬ HTSat H T (.bot : InfFormula Atom) := by
  rintro ⟨⟨⟩, _⟩

@[simp]
theorem htSat_top (H T : Set Atom) : HTSat H T (.top : InfFormula Atom) := by
  rintro ⟨⟩

@[simp]
theorem htSat_binAnd (H T : Set Atom) (F G : InfFormula Atom) :
    HTSat H T (.binAnd F G) ↔ HTSat H T F ∧ HTSat H T G := by
  constructor
  · intro h
    exact ⟨h ⟨false⟩, h ⟨true⟩⟩
  · rintro ⟨hF, hG⟩ ⟨b⟩
    cases b <;> assumption

@[simp]
theorem htSat_binOr (H T : Set Atom) (F G : InfFormula Atom) :
    HTSat H T (.binOr F G) ↔ HTSat H T F ∨ HTSat H T G := by
  constructor
  · rintro ⟨⟨b⟩, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (hF | hG)
    · exact ⟨⟨false⟩, hF⟩
    · exact ⟨⟨true⟩, hG⟩

/-- Persistence of HT-satisfaction: if `⟨H, T⟩ ⊨ F` and `H ⊆ T`, then `T ⊨ F`. -/
theorem htSat_imp_classicalSat {H T : Set Atom} (hHT : H ⊆ T) :
    ∀ F : InfFormula Atom, HTSat H T F → ClassicalSat T F
  | .atom _, ha => hHT ha
  | .conj f, hf => fun i ↦ htSat_imp_classicalSat hHT (f i) (hf i)
  | .disj f, ⟨i, hi⟩ => ⟨i, htSat_imp_classicalSat hHT (f i) hi⟩
  | .imp _ _, h => h.2

/-- Total HT-interpretations `⟨T, T⟩` coincide with classical satisfaction at `T`. -/
theorem htSat_self_iff_classicalSat (T : Set Atom) :
    ∀ F : InfFormula Atom, HTSat T T F ↔ ClassicalSat T F
  | .atom _ => Iff.rfl
  | .conj f => by
    simp only [htSat_conj, classicalSat_conj]
    exact forall_congr' (fun i ↦ htSat_self_iff_classicalSat T (f i))
  | .disj f => by
    simp only [htSat_disj, classicalSat_disj]
    exact exists_congr (fun i ↦ htSat_self_iff_classicalSat T (f i))
  | .imp F G => by
    simp only [htSat_imp, classicalSat_imp, htSat_self_iff_classicalSat T F,
      htSat_self_iff_classicalSat T G, and_self]

theorem htSat_neg_iff {H T : Set Atom} (hHT : H ⊆ T) (F : InfFormula Atom) :
    HTSat H T (.neg F) ↔ ¬ ClassicalSat T F := by
  simp only [InfFormula.neg, htSat_imp, htSat_bot, classicalSat_bot, imp_false]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hF ↦ h (htSat_imp_classicalSat hHT F hF), h⟩⟩

theorem htSat_neg_neg_iff {H T : Set Atom} (hHT : H ⊆ T) (F : InfFormula Atom) :
    HTSat H T (.neg (.neg F)) ↔ ClassicalSat T F := by
  rw [htSat_neg_iff hHT, classicalSat_neg]
  classical
  exact not_not

theorem htSat_iff_iff {H T : Set Atom} (F G : InfFormula Atom) :
    HTSat H T (.iff F G) ↔
      (HTSat H T F ↔ HTSat H T G) ∧ (ClassicalSat T F ↔ ClassicalSat T G) := by
  simp only [InfFormula.iff, htSat_binAnd, htSat_imp, iff_iff_implies_and_implies]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
    fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

theorem classicalSat_mapAtom {Atom' : Type u} (g : Atom → Atom') (I : Set Atom') :
    ∀ F : InfFormula Atom, ClassicalSat I (F.mapAtom g) ↔ ClassicalSat (g ⁻¹' I) F
  | .atom _ => Iff.rfl
  | .conj f => by
    simp only [InfFormula.mapAtom_conj, classicalSat_conj]
    exact forall_congr' (fun i ↦ classicalSat_mapAtom g I (f i))
  | .disj f => by
    simp only [InfFormula.mapAtom_disj, classicalSat_disj]
    exact exists_congr (fun i ↦ classicalSat_mapAtom g I (f i))
  | .imp F G => by
    simp only [InfFormula.mapAtom_imp, classicalSat_imp, classicalSat_mapAtom g I F,
      classicalSat_mapAtom g I G]

theorem htSat_mapAtom {Atom' : Type u} (g : Atom → Atom') (H T : Set Atom') :
    ∀ F : InfFormula Atom, HTSat H T (F.mapAtom g) ↔ HTSat (g ⁻¹' H) (g ⁻¹' T) F
  | .atom _ => Iff.rfl
  | .conj f => by
    simp only [InfFormula.mapAtom_conj, htSat_conj]
    exact forall_congr' (fun i ↦ htSat_mapAtom g H T (f i))
  | .disj f => by
    simp only [InfFormula.mapAtom_disj, htSat_disj]
    exact exists_congr (fun i ↦ htSat_mapAtom g H T (f i))
  | .imp F G => by
    simp only [InfFormula.mapAtom_imp, htSat_imp, htSat_mapAtom g H T F, htSat_mapAtom g H T G,
      classicalSat_mapAtom g T F, classicalSat_mapAtom g T G]

/-- Fundamental reduct--HT correspondence: for `H ⊆ T`, `H` classically satisfies the reduct
`F^T` iff `⟨H, T⟩` satisfies `F` in the logic of here-and-there. -/
theorem classicalSat_reduct_iff_htSat {H T : Set Atom} (hHT : H ⊆ T) :
    ∀ F : InfFormula Atom, ClassicalSat H (reduct T F) ↔ HTSat H T F
  | .atom a => by
    classical
    simp only [reduct]
    by_cases ha : a ∈ T
    · simp only [ha, ↓reduceIte, classicalSat_atom, htSat_atom]
    · simp only [ha, ↓reduceIte, classicalSat_bot, htSat_atom, false_iff]
      exact fun hH ↦ ha (hHT hH)
  | .conj f => by
    classical
    simp only [reduct]
    by_cases hT : ClassicalSat T (.conj f)
    · simp only [hT, ↓reduceIte, classicalSat_conj, htSat_conj]
      exact forall_congr' (fun i ↦ classicalSat_reduct_iff_htSat hHT (f i))
    · simp only [hT, ↓reduceIte, classicalSat_bot, false_iff]
      exact fun hH ↦ hT (htSat_imp_classicalSat hHT (.conj f) hH)
  | .disj f => by
    classical
    simp only [reduct]
    by_cases hT : ClassicalSat T (.disj f)
    · simp only [hT, ↓reduceIte, classicalSat_disj, htSat_disj]
      exact exists_congr (fun i ↦ classicalSat_reduct_iff_htSat hHT (f i))
    · simp only [hT, ↓reduceIte, classicalSat_bot, false_iff]
      exact fun hH ↦ hT (htSat_imp_classicalSat hHT (.disj f) hH)
  | .imp F G => by
    classical
    simp only [reduct]
    by_cases hT : ClassicalSat T (.imp F G)
    · simp only [hT, ↓reduceIte, classicalSat_imp, htSat_imp,
        classicalSat_reduct_iff_htSat hHT F, classicalSat_reduct_iff_htSat hHT G]
      exact ⟨fun h ↦ ⟨h, hT⟩, fun h ↦ h.1⟩
    · simp only [hT, ↓reduceIte, classicalSat_bot, htSat_imp, false_iff]
      exact fun h ↦ hT h.2

/-- Equilibrium characterization of stable models: `T` is a stable model of `F` iff `T ⊨ F`
and no proper subset `H ⊂ T` satisfies `⟨H, T⟩ ⊨ F`. -/
theorem stableModel_iff_equilibrium (T : Set Atom) (F : InfFormula Atom) :
    StableModel T F ↔ ClassicalSat T F ∧ ∀ H : Set Atom, H ⊂ T → ¬ HTSat H T F := by
  unfold StableModel
  rw [classicalSat_reduct_iff_htSat Set.Subset.rfl, htSat_self_iff_classicalSat]
  refine and_congr_right fun _ ↦ forall_congr' fun H ↦ imp_congr_right fun hHT ↦ ?_
  rw [classicalSat_reduct_iff_htSat hHT.subset]

/-- Semantic characterization of strong equivalence: two infinitary formulas are strongly
equivalent iff they have the same HT-models. -/
theorem stronglyEquivFormula_iff_htSat (F₁ F₂ : InfFormula Atom) :
    StronglyEquivFormula F₁ F₂ ↔
      ∀ H T : Set Atom, H ⊆ T → (HTSat H T F₁ ↔ HTSat H T F₂) := by
  constructor
  · intro hSE H T hHT
    suffices hdir : ∀ A B : InfFormula Atom, StronglyEquivFormula A B →
        HTSat H T A → HTSat H T B by
      exact ⟨hdir F₁ F₂ hSE, hdir F₂ F₁ (fun G I ↦ (hSE G I).symm)⟩
    intro A B hAB hA
    classical
    by_contra hnotB
    have hTA : ClassicalSat T A := htSat_imp_classicalSat hHT A hA
    by_cases hTB : ClassicalSat T B
    · -- Case 2: `T ⊨ B`, so `H ⊂ T`; separate `A` and `B` using rules on `H` and `T \ H`.
      have hHssT : H ⊂ T := by
        refine lt_of_le_of_ne hHT ?_
        intro heq
        subst heq
        exact hnotB ((htSat_self_iff_classicalSat H B).2 hTB)
      let G₁ : InfFormula Atom := .conj (fun a : {x : Atom // x ∈ H} ↦ .atom a.1)
      let G₂ : InfFormula Atom :=
        .conj (fun p : {x : Atom // x ∈ T \ H} × {y : Atom // y ∈ T \ H} ↦
          .imp (.atom p.1.1) (.atom p.2.1))
      let G : InfFormula Atom := .binAnd G₁ G₂
      have hTG : ClassicalSat T G := by
        refine (classicalSat_binAnd T G₁ G₂).2 ⟨?_, ?_⟩
        · intro a
          exact hHT a.2
        · intro p _
          exact p.2.2.1
      have hHTG : HTSat H T G := by
        refine (htSat_binAnd H T G₁ G₂).2 ⟨?_, ?_⟩
        · intro a
          exact a.2
        · intro p
          exact ⟨fun ha ↦ False.elim (p.1.2.2 ha), fun _ ↦ p.2.2.1⟩
      have hsmB : StableModel T (.binAnd B G) := by
        rw [stableModel_iff_equilibrium]
        refine ⟨(classicalSat_binAnd T B G).2 ⟨hTB, hTG⟩, ?_⟩
        intro H' hH'T hH'BG
        have hH'B : HTSat H' T B := ((htSat_binAnd H' T B G).1 hH'BG).1
        have hH'G : HTSat H' T G := ((htSat_binAnd H' T B G).1 hH'BG).2
        have hHH' : H ⊆ H' := fun a ha ↦ ((htSat_binAnd H' T G₁ G₂).1 hH'G).1 ⟨a, ha⟩
        have hH'eqH : H' = H := by
          apply Set.Subset.antisymm _ hHH'
          intro a haH'
          by_contra haH
          have haTH : a ∈ T \ H := ⟨hH'T.subset haH', haH⟩
          have hTsubH' : T ⊆ H' := by
            intro b hbT
            by_cases hbH : b ∈ H
            · exact hHH' hbH
            · exact (((htSat_binAnd H' T G₁ G₂).1 hH'G).2 (⟨a, haTH⟩, ⟨b, ⟨hbT, hbH⟩⟩)).1 haH'
          exact hH'T.not_subset hTsubH'
        rw [hH'eqH] at hH'B
        exact hnotB hH'B
      have hsmA : StableModel T (.binAnd A G) := (hAB G T).2 hsmB
      rw [stableModel_iff_equilibrium] at hsmA
      exact hsmA.2 H hHssT ((htSat_binAnd H T A G).2 ⟨hA, hHTG⟩)
    · -- Case 1: `T ⊭ B`; take `G` to be the conjunction of all atoms in `T`.
      let G : InfFormula Atom := .conj (fun a : {x : Atom // x ∈ T} ↦ .atom a.1)
      have hsmA : StableModel T (.binAnd A G) := by
        rw [stableModel_iff_equilibrium]
        refine ⟨(classicalSat_binAnd T A G).2 ⟨hTA, fun a ↦ a.2⟩, ?_⟩
        intro H' hH'T hH'AG
        have hTsubH' : T ⊆ H' := fun a haT ↦ ((htSat_binAnd H' T A G).1 hH'AG).2 ⟨a, haT⟩
        exact hH'T.not_subset hTsubH'
      have hsmB : StableModel T (.binAnd B G) := (hAB G T).1 hsmA
      rw [stableModel_iff_equilibrium] at hsmB
      exact hTB ((classicalSat_binAnd T B G).1 hsmB.1).1
  · intro hHT G I
    simp only [stableModel_iff_equilibrium, classicalSat_binAnd, htSat_binAnd]
    have hI : ClassicalSat I F₁ ↔ ClassicalSat I F₂ := by
      rw [← htSat_self_iff_classicalSat, ← htSat_self_iff_classicalSat]
      exact hHT I I Set.Subset.rfl
    refine and_congr (and_congr_left fun _ ↦ hI) ?_
    refine forall_congr' fun H ↦ imp_congr_right fun hHI ↦ not_congr ?_
    exact and_congr_left fun _ ↦ hHT H I hHI.subset

end Semantics

/-! ### Deductive System `HT∞` (Section 8 of `arXiv:2205.07783`) -/

section DeductiveSystem

variable {Atom : Type u}

/-- Sequent derivability `Γ ⇒ F` in the infinitary logic of here-and-there `HT∞` extended by
a set of additional axioms `Ax` (Lifschitz `arXiv:2205.07783`, Section 8; Harrison et al. 2017).
The finite antecedent set `Γ` is represented as a list with full subset weakening `(W)`. -/
inductive ProvableHTInf (Ax : Set (InfFormula Atom)) :
    List (InfFormula Atom) → InfFormula Atom → Prop
  | ax (F : InfFormula Atom) :
      ProvableHTInf Ax [F] F
  | extra {F : InfFormula Atom} :
      F ∈ Ax → ProvableHTInf Ax [] F
  | hosoi (F G : InfFormula Atom) :
      ProvableHTInf Ax [] (.binOr F (.binOr (.imp F G) (.neg G)))
  | distCod {α : Type u} [Nonempty α] {β : α → Type u}
      (H : (a : α) → β a → InfFormula Atom) :
      ProvableHTInf Ax []
        (.imp (.conj (fun a ↦ .disj (fun b ↦ H a b)))
          (.disj (fun g : (a : α) → β a ↦ .conj (fun a ↦ H a (g a)))))
  | conjI {Γ : List (InfFormula Atom)} {ι : Type u} {f : ι → InfFormula Atom} :
      (∀ i, ProvableHTInf Ax Γ (f i)) → ProvableHTInf Ax Γ (.conj f)
  | conjE {Γ : List (InfFormula Atom)} {ι : Type u} {f : ι → InfFormula Atom} (i : ι) :
      ProvableHTInf Ax Γ (.conj f) → ProvableHTInf Ax Γ (f i)
  | disjI {Γ : List (InfFormula Atom)} {ι : Type u} {f : ι → InfFormula Atom} (i : ι) :
      ProvableHTInf Ax Γ (f i) → ProvableHTInf Ax Γ (.disj f)
  | disjE {Γ Δ : List (InfFormula Atom)} {ι : Type u} {f : ι → InfFormula Atom}
      {G : InfFormula Atom} :
      ProvableHTInf Ax Γ (.disj f) →
      (∀ i, ProvableHTInf Ax (f i :: Δ) G) →
      ProvableHTInf Ax (Γ ++ Δ) G
  | impI {Γ : List (InfFormula Atom)} {F G : InfFormula Atom} :
      ProvableHTInf Ax (F :: Γ) G → ProvableHTInf Ax Γ (.imp F G)
  | impE {Γ Δ : List (InfFormula Atom)} {F G : InfFormula Atom} :
      ProvableHTInf Ax Γ F → ProvableHTInf Ax Δ (.imp F G) → ProvableHTInf Ax (Γ ++ Δ) G
  | weaken {Γ Δ : List (InfFormula Atom)} {F : InfFormula Atom} :
      ProvableHTInf Ax Γ F → (∀ G ∈ Γ, G ∈ Δ) → ProvableHTInf Ax Δ F

/-- Equivalence of infinitary propositional formulas in `HT∞ + Ax`: `F ↔ G` is derivable
from the empty antecedent. -/
def EquivHTInf (Ax : Set (InfFormula Atom)) (F G : InfFormula Atom) : Prop :=
  ProvableHTInf Ax [] (.iff F G)

theorem EquivHTInf.of_provable {Ax : Set (InfFormula Atom)} {F G : InfFormula Atom}
    (h : ProvableHTInf Ax [] (.iff F G)) : EquivHTInf Ax F G := h

theorem EquivHTInf.to_provable {Ax : Set (InfFormula Atom)} {F G : InfFormula Atom}
    (h : EquivHTInf Ax F G) : ProvableHTInf Ax [] (.iff F G) := h

namespace ProvableHTInf

variable {Ax Ax' : Set (InfFormula Atom)}

/-- Monotonicity of `HT∞` derivability with respect to extra axioms. -/
theorem mono_ax (hAx : Ax ⊆ Ax') {Γ : List (InfFormula Atom)} {F : InfFormula Atom}
    (h : ProvableHTInf Ax Γ F) : ProvableHTInf Ax' Γ F := by
  induction h with
  | ax F => exact .ax F
  | extra hmem => exact .extra (hAx hmem)
  | hosoi F G => exact .hosoi F G
  | distCod H => exact .distCod H
  | conjI _ ih => exact .conjI ih
  | conjE i _ ih => exact .conjE i ih
  | disjI i _ ih => exact .disjI i ih
  | disjE _ _ ih1 ih2 => exact .disjE ih1 ih2
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | weaken _ hsub ih => exact .weaken ih hsub

/-- Assumption rule: if `F ∈ Γ`, then `Γ ⇒ F`. -/
theorem mem {Γ : List (InfFormula Atom)} {F : InfFormula Atom} (hF : F ∈ Γ) :
    ProvableHTInf Ax Γ F :=
  (ax F).weaken (fun _ hx ↦ List.mem_singleton.1 hx ▸ hF)

/-- Modus ponens sharing the same context `Γ`. -/
theorem mp {Γ : List (InfFormula Atom)} {F G : InfFormula Atom}
    (hFG : ProvableHTInf Ax Γ (.imp F G)) (hF : ProvableHTInf Ax Γ F) :
    ProvableHTInf Ax Γ G :=
  (hF.impE hFG).weaken (fun _ hx ↦ by
    simp only [List.mem_append] at hx
    exact hx.elim id id)

/-- Cut rule: if `Γ ⇒ F` and `F :: Γ ⇒ G`, then `Γ ⇒ G`. -/
theorem cut {Γ : List (InfFormula Atom)} {F G : InfFormula Atom}
    (hF : ProvableHTInf Ax Γ F) (hG : ProvableHTInf Ax (F :: Γ) G) :
    ProvableHTInf Ax Γ G :=
  mp (impI hG) hF

/-- Truth introduction `Γ ⇒ ⊤`. -/
theorem topI (Γ : List (InfFormula Atom)) : ProvableHTInf Ax Γ .top :=
  .conjI (fun i : PEmpty ↦ PEmpty.elim i)

/-- Ex falso quodlibet: from `Γ ⇒ ⊥` derive any `F`. -/
theorem botE {Γ : List (InfFormula Atom)} (F : InfFormula Atom)
    (hbot : ProvableHTInf Ax Γ .bot) : ProvableHTInf Ax Γ F :=
  (hbot.disjE (Δ := []) (fun i : PEmpty ↦ PEmpty.elim i)).weaken (fun _ hx ↦ by
    simpa only [List.append_nil] using hx)

/-- Binary conjunction introduction. -/
theorem binAndI {Γ : List (InfFormula Atom)} {F G : InfFormula Atom}
    (hF : ProvableHTInf Ax Γ F) (hG : ProvableHTInf Ax Γ G) :
    ProvableHTInf Ax Γ (.binAnd F G) :=
  .conjI fun ⟨b⟩ ↦ by cases b <;> assumption

/-- Binary conjunction left elimination. -/
theorem binAndEL {Γ : List (InfFormula Atom)} {F G : InfFormula Atom}
    (h : ProvableHTInf Ax Γ (.binAnd F G)) : ProvableHTInf Ax Γ F :=
  .conjE (⟨false⟩ : ULift Bool) h

/-- Binary conjunction right elimination. -/
theorem binAndER {Γ : List (InfFormula Atom)} {F G : InfFormula Atom}
    (h : ProvableHTInf Ax Γ (.binAnd F G)) : ProvableHTInf Ax Γ G :=
  .conjE (⟨true⟩ : ULift Bool) h

/-- Binary disjunction left introduction. -/
theorem binOrIL {Γ : List (InfFormula Atom)} {F : InfFormula Atom} (G : InfFormula Atom)
    (hF : ProvableHTInf Ax Γ F) : ProvableHTInf Ax Γ (.binOr F G) :=
  .disjI (⟨false⟩ : ULift Bool) hF

/-- Binary disjunction right introduction. -/
theorem binOrIR {Γ : List (InfFormula Atom)} (F : InfFormula Atom) {G : InfFormula Atom}
    (hG : ProvableHTInf Ax Γ G) : ProvableHTInf Ax Γ (.binOr F G) :=
  .disjI (⟨true⟩ : ULift Bool) hG

/-- Binary disjunction elimination in a shared context `Γ`. -/
theorem binOrE {Γ : List (InfFormula Atom)} {F G H : InfFormula Atom}
    (hFG : ProvableHTInf Ax Γ (.binOr F G))
    (hFH : ProvableHTInf Ax (F :: Γ) H)
    (hGH : ProvableHTInf Ax (G :: Γ) H) :
    ProvableHTInf Ax Γ H :=
  (hFG.disjE fun ⟨b⟩ ↦ by cases b <;> assumption).weaken fun _ hx ↦ by
    simp only [List.mem_append] at hx
    exact hx.elim id id

/-- Infinitary disjunction elimination in a shared context `Γ`. -/
theorem disjE' {Γ : List (InfFormula Atom)} {ι : Type u} {f : ι → InfFormula Atom}
    {H : InfFormula Atom}
    (hf : ProvableHTInf Ax Γ (.disj f))
    (hH : ∀ i, ProvableHTInf Ax (f i :: Γ) H) :
    ProvableHTInf Ax Γ H :=
  (hf.disjE hH).weaken fun _ hx ↦ by
    simp only [List.mem_append] at hx
    exact hx.elim id id

/-- Weakening from empty antecedent to any context `Γ`. -/
theorem weakenNil {Γ : List (InfFormula Atom)} {F : InfFormula Atom}
    (h : ProvableHTInf Ax [] F) : ProvableHTInf Ax Γ F :=
  h.weaken (fun _ hx ↦ False.elim (List.not_mem_nil hx))

/-- Uniform atom substitution on derivations in `HT∞`. -/
theorem substAtom {Atom' : Type u} {Ax' : Set (InfFormula Atom')}
    (σ : Atom → InfFormula Atom')
    (hAx : ∀ F ∈ Ax, ProvableHTInf Ax' [] (F.substAtom σ))
    {Γ : List (InfFormula Atom)} {F : InfFormula Atom}
    (h : ProvableHTInf Ax Γ F) :
    ProvableHTInf Ax' (Γ.map (InfFormula.substAtom σ)) (F.substAtom σ) := by
  induction h with
  | ax F => exact .ax (F.substAtom σ)
  | extra hmem => exact hAx _ hmem
  | hosoi F G =>
    simp only [List.map_nil, InfFormula.substAtom_binOr, InfFormula.substAtom_imp,
      InfFormula.substAtom_neg]
    exact .hosoi (F.substAtom σ) (G.substAtom σ)
  | distCod H =>
    simp only [List.map_nil, InfFormula.substAtom_imp, InfFormula.substAtom_conj,
      InfFormula.substAtom_disj]
    exact .distCod (fun a b ↦ (H a b).substAtom σ)
  | conjI _ ih =>
    simp only [InfFormula.substAtom_conj]
    exact .conjI ih
  | conjE i _ ih =>
    simp only [InfFormula.substAtom_conj] at ih
    exact .conjE i ih
  | disjI i _ ih =>
    simp only [InfFormula.substAtom_disj]
    exact .disjI i ih
  | disjE _ _ ih1 ih2 =>
    simp only [List.map_append]
    simp only [InfFormula.substAtom_disj] at ih1
    exact .disjE ih1 ih2
  | impI _ ih =>
    simp only [InfFormula.substAtom_imp]
    exact .impI ih
  | impE _ _ ih1 ih2 =>
    simp only [List.map_append]
    simp only [InfFormula.substAtom_imp] at ih2
    exact .impE ih1 ih2
  | weaken _ hsub ih =>
    refine ih.weaken fun G hG ↦ ?_
    obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.1 hG
    exact List.mem_map_of_mem (hsub G₀ hG₀)

end ProvableHTInf

namespace EquivHTInf

variable {Ax Ax' : Set (InfFormula Atom)}

theorem mono_ax (hAx : Ax ⊆ Ax') {F G : InfFormula Atom}
    (h : EquivHTInf Ax F G) : EquivHTInf Ax' F G :=
  ProvableHTInf.mono_ax hAx h

theorem refl (F : InfFormula Atom) : EquivHTInf Ax F F :=
  ProvableHTInf.binAndI (.impI (.ax F)) (.impI (.ax F))

theorem symm {F G : InfFormula Atom} (h : EquivHTInf Ax F G) : EquivHTInf Ax G F :=
  ProvableHTInf.binAndI (ProvableHTInf.binAndER h) (ProvableHTInf.binAndEL h)

theorem trans {F G H : InfFormula Atom}
    (h1 : EquivHTInf Ax F G) (h2 : EquivHTInf Ax G H) : EquivHTInf Ax F H := by
  refine ProvableHTInf.binAndI ?_ ?_
  · refine .impI ?_
    have hFG : ProvableHTInf Ax [F] (.imp F G) := (ProvableHTInf.binAndEL h1).weakenNil
    have hGH : ProvableHTInf Ax [F] (.imp G H) := (ProvableHTInf.binAndEL h2).weakenNil
    exact hGH.mp (hFG.mp (.ax F))
  · refine .impI ?_
    have hHG : ProvableHTInf Ax [H] (.imp H G) := (ProvableHTInf.binAndER h2).weakenNil
    have hGF : ProvableHTInf Ax [H] (.imp G F) := (ProvableHTInf.binAndER h1).weakenNil
    exact hGF.mp (hHG.mp (.ax H))

theorem mp {F G : InfFormula Atom} (h : EquivHTInf Ax F G) :
    ProvableHTInf Ax [] (.imp F G) :=
  ProvableHTInf.binAndEL h

theorem mpr {F G : InfFormula Atom} (h : EquivHTInf Ax F G) :
    ProvableHTInf Ax [] (.imp G F) :=
  ProvableHTInf.binAndER h

theorem conj_congr {ι : Type u} {f g : ι → InfFormula Atom}
    (h : ∀ i, EquivHTInf Ax (f i) (g i)) : EquivHTInf Ax (.conj f) (.conj g) := by
  refine ProvableHTInf.binAndI ?_ ?_
  · exact .impI (.conjI fun i ↦ ((h i).mp.weakenNil).mp (.conjE i (.ax _)))
  · exact .impI (.conjI fun i ↦ ((h i).mpr.weakenNil).mp (.conjE i (.ax _)))

theorem disj_congr {ι : Type u} {f g : ι → InfFormula Atom}
    (h : ∀ i, EquivHTInf Ax (f i) (g i)) : EquivHTInf Ax (.disj f) (.disj g) := by
  refine ProvableHTInf.binAndI ?_ ?_
  · refine .impI (ProvableHTInf.disjE' (.ax _) fun i ↦ ?_)
    exact .disjI i (((h i).mp.weakenNil).mp (.mem (by simp)))
  · refine .impI (ProvableHTInf.disjE' (.ax _) fun i ↦ ?_)
    exact .disjI i (((h i).mpr.weakenNil).mp (.mem (by simp)))

theorem imp_congr {F₁ F₂ G₁ G₂ : InfFormula Atom}
    (hF : EquivHTInf Ax F₁ F₂) (hG : EquivHTInf Ax G₁ G₂) :
    EquivHTInf Ax (.imp F₁ G₁) (.imp F₂ G₂) := by
  refine ProvableHTInf.binAndI ?_ ?_
  · refine .impI (.impI ?_)
    have h1 : ProvableHTInf Ax [F₂, .imp F₁ G₁] F₁ :=
      (hF.mpr.weakenNil).mp (.mem (by simp))
    have h2 : ProvableHTInf Ax [F₂, .imp F₁ G₁] G₁ :=
      ProvableHTInf.mp (.mem (by simp)) h1
    exact (hG.mp.weakenNil).mp h2
  · refine .impI (.impI ?_)
    have h1 : ProvableHTInf Ax [F₁, .imp F₂ G₂] F₂ :=
      (hF.mp.weakenNil).mp (.mem (by simp))
    have h2 : ProvableHTInf Ax [F₁, .imp F₂ G₂] G₂ :=
      ProvableHTInf.mp (.mem (by simp)) h1
    exact (hG.mpr.weakenNil).mp h2

theorem neg_congr {F G : InfFormula Atom} (h : EquivHTInf Ax F G) :
    EquivHTInf Ax (.neg F) (.neg G) :=
  imp_congr h (refl .bot)

theorem binAnd_congr {F₁ F₂ G₁ G₂ : InfFormula Atom}
    (hF : EquivHTInf Ax F₁ F₂) (hG : EquivHTInf Ax G₁ G₂) :
    EquivHTInf Ax (.binAnd F₁ G₁) (.binAnd F₂ G₂) :=
  conj_congr fun ⟨b⟩ ↦ by cases b <;> assumption

theorem binOr_congr {F₁ F₂ G₁ G₂ : InfFormula Atom}
    (hF : EquivHTInf Ax F₁ F₂) (hG : EquivHTInf Ax G₁ G₂) :
    EquivHTInf Ax (.binOr F₁ G₁) (.binOr F₂ G₂) :=
  disj_congr fun ⟨b⟩ ↦ by cases b <;> assumption

theorem iff_congr {F₁ F₂ G₁ G₂ : InfFormula Atom}
    (hF : EquivHTInf Ax F₁ F₂) (hG : EquivHTInf Ax G₁ G₂) :
    EquivHTInf Ax (.iff F₁ G₁) (.iff F₂ G₂) :=
  binAnd_congr (imp_congr hF hG) (imp_congr hG hF)

theorem mapAtom {Atom' : Type u} (g : Atom → Atom') {F G : InfFormula Atom}
    (h : EquivHTInf (∅ : Set (InfFormula Atom)) F G) :
    EquivHTInf (∅ : Set (InfFormula Atom')) (F.mapAtom g) (G.mapAtom g) := by
  have hsub := ProvableHTInf.substAtom (Ax' := (∅ : Set (InfFormula Atom')))
    (fun a ↦ InfFormula.atom (g a)) (fun _ hA ↦ False.elim hA) h
  simpa only [InfFormula.mapAtom, EquivHTInf, InfFormula.substAtom_iff, List.map_nil] using hsub

end EquivHTInf

/-! ### Soundness and Completeness of `HT∞` (Harrison et al. 2017) -/

/-- Soundness of `HT∞ + Ax` with respect to HT-interpretations validating `Ax`. -/
theorem provableHTInf_sound {Ax : Set (InfFormula Atom)}
    {Γ : List (InfFormula Atom)} {F : InfFormula Atom}
    (h : ProvableHTInf Ax Γ F) :
    ∀ H T : Set Atom, H ⊆ T →
      (∀ A ∈ Ax, HTSat H T A) →
      (∀ G ∈ Γ, HTSat H T G) → HTSat H T F := by
  induction h with
  | ax F =>
    intro H T _ _ hΓ
    exact hΓ F (by simp)
  | extra hmem =>
    intro H T _ hAx _
    exact hAx _ hmem
  | hosoi F G =>
    intro H T hHT _ _
    classical
    simp only [htSat_binOr, htSat_imp, htSat_neg_iff hHT]
    by_cases hF : HTSat H T F
    · exact Or.inl hF
    · by_cases hTG : ClassicalSat T G
      · exact Or.inr (Or.inl ⟨fun h ↦ False.elim (hF h), fun _ ↦ hTG⟩)
      · exact Or.inr (Or.inr hTG)
  | distCod H =>
    intro H' T hHT _ _
    simp only [htSat_imp, htSat_conj, htSat_disj, classicalSat_conj, classicalSat_disj]
    constructor
    · intro h
      choose g hg using h
      exact ⟨g, hg⟩
    · intro h
      choose g hg using h
      exact ⟨g, hg⟩
  | conjI _ ih =>
    intro H T hHT hAx hΓ i
    exact ih i H T hHT hAx hΓ
  | conjE i _ ih =>
    intro H T hHT hAx hΓ
    exact ih H T hHT hAx hΓ i
  | disjI i _ ih =>
    intro H T hHT hAx hΓ
    exact ⟨i, ih H T hHT hAx hΓ⟩
  | disjE _ _ ih1 ih2 =>
    intro H T hHT hAx hΓΔ
    obtain ⟨i, hi⟩ := ih1 H T hHT hAx (fun G hG ↦ hΓΔ G (List.mem_append_left _ hG))
    exact ih2 i H T hHT hAx (fun G hG ↦ by
      simp only [List.mem_cons] at hG
      rcases hG with rfl | hG
      · exact hi
      · exact hΓΔ G (List.mem_append_right _ hG))
  | impI _ ih =>
    intro H T hHT hAx hΓ
    constructor
    · intro hF
      exact ih H T hHT hAx (fun G hG ↦ by
        simp only [List.mem_cons] at hG
        rcases hG with rfl | hG
        · exact hF
        · exact hΓ G hG)
    · intro hTF
      have hT := ih T T Set.Subset.rfl
        (fun A hA ↦ (htSat_self_iff_classicalSat T A).2
          (htSat_imp_classicalSat hHT A (hAx A hA)))
        (fun G hG ↦ by
          simp only [List.mem_cons] at hG
          rcases hG with rfl | hG
          · exact (htSat_self_iff_classicalSat T _).2 hTF
          · exact (htSat_self_iff_classicalSat T G).2 (htSat_imp_classicalSat hHT G (hΓ G hG)))
      exact (htSat_self_iff_classicalSat T _).1 hT
  | impE _ _ ih1 ih2 =>
    intro H T hHT hAx hΓΔ
    have hF := ih1 H T hHT hAx (fun G hG ↦ hΓΔ G (List.mem_append_left _ hG))
    have hFG := ih2 H T hHT hAx (fun G hG ↦ hΓΔ G (List.mem_append_right _ hG))
    exact hFG.1 hF
  | weaken _ hsub ih =>
    intro H T hHT hAx hΔ
    exact ih H T hHT hAx (fun G hG ↦ hΔ G (hsub G hG))

/-! #### Completeness helpers -/

private def stateT (T : Set Atom) : InfFormula Atom :=
  .binAnd
    (.conj (fun a : {x : Atom // x ∈ T} ↦ .neg (.neg (.atom a.1))))
    (.conj (fun a : {x : Atom // x ∉ T} ↦ .neg (.atom a.1)))

private def stateHT (H T : Set Atom) : InfFormula Atom :=
  .binAnd (stateT T)
    (.binAnd
      (.conj (fun a : {x : Atom // x ∈ H} ↦ .atom a.1))
      (.conj (fun p : {x : Atom // x ∈ T \ H} × {y : Atom // y ∈ T \ H} ↦
        .imp (.atom p.1.1) (.atom p.2.1))))

private theorem weakenCons {Γ : List (InfFormula Atom)} {F G : InfFormula Atom}
    (h : ProvableHTInf (∅ : Set (InfFormula Atom)) Γ G) :
    ProvableHTInf (∅ : Set (InfFormula Atom)) (F :: Γ) G :=
  h.weaken (fun _ hx ↦ List.mem_cons_of_mem F hx)

private theorem provable_neg_or_dneg (a : Atom) :
    ProvableHTInf (∅ : Set (InfFormula Atom)) []
      (.binOr (.neg (.atom a)) (.neg (.neg (.atom a)))) := by
  have hhosoi := ProvableHTInf.hosoi (Ax := (∅ : Set (InfFormula Atom)))
    (.atom a) (.neg (.atom a))
  refine ProvableHTInf.binOrE hhosoi ?_ ?_
  · -- `a ⊢ ¬a ∨ ¬¬a`
    refine ProvableHTInf.binOrIR _ (.impI ?_)
    exact ProvableHTInf.mp (F := .atom a)
      (.mem (F := .imp (.atom a) .bot) (by simp [InfFormula.neg]))
      (.mem (by simp))
  · refine ProvableHTInf.binOrE
      (F := .imp (.atom a) (.neg (.atom a))) (G := .neg (.neg (.atom a)))
      (.mem (by simp)) ?_ ?_
    · -- `(a → ¬a) ⊢ ¬a ∨ ¬¬a`
      refine ProvableHTInf.binOrIL _ (.impI ?_)
      have hna : ProvableHTInf ∅ [.atom a, .imp (.atom a) (.neg (.atom a)),
          .binOr (.imp (.atom a) (.neg (.atom a))) (.neg (.neg (.atom a)))]
          (.neg (.atom a)) :=
        ProvableHTInf.mp (F := .atom a) (.mem (by simp)) (.mem (by simp))
      exact ProvableHTInf.mp hna (.mem (by simp))
    · -- `¬¬a ⊢ ¬a ∨ ¬¬a`
      exact ProvableHTInf.binOrIR _ (.mem (by simp))

private theorem provable_atom_or_imp_of_stateT {T : Set Atom} (a b : Atom) (hb : b ∈ T) :
    ProvableHTInf (∅ : Set (InfFormula Atom)) [stateT T]
      (.binOr (.atom a) (.imp (.atom a) (.atom b))) := by
  have hhosoi : ProvableHTInf (∅ : Set (InfFormula Atom)) [stateT T]
      (.binOr (.atom a) (.binOr (.imp (.atom a) (.atom b)) (.neg (.atom b)))) :=
    (ProvableHTInf.hosoi (.atom a) (.atom b)).weakenNil
  have hdneg : ProvableHTInf (∅ : Set (InfFormula Atom)) [stateT T] (.neg (.neg (.atom b))) :=
    .conjE (⟨b, hb⟩ : {x : Atom // x ∈ T}) (ProvableHTInf.binAndEL (.ax (stateT T)))
  refine ProvableHTInf.binOrE hhosoi (ProvableHTInf.binOrIL _ (.mem (by simp))) ?_
  refine ProvableHTInf.binOrE
    (F := .imp (.atom a) (.atom b)) (G := .neg (.atom b))
    (.mem (by simp)) (ProvableHTInf.binOrIR _ (.mem (by simp))) ?_
  have hbot : ProvableHTInf (∅ : Set (InfFormula Atom))
      [.neg (.atom b), .binOr (.imp (.atom a) (.atom b)) (.neg (.atom b)), stateT T] .bot :=
    ProvableHTInf.mp (weakenCons (weakenCons hdneg)) (.mem (by simp))
  exact ProvableHTInf.botE _ hbot

/-- Two-valued syntactic evaluation under `stateHT T T` (when `H = T`). -/
private theorem eval_twoVal (T : Set Atom) :
    ∀ G : InfFormula Atom,
      (ClassicalSat T G → ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT T T] G) ∧
      (¬ ClassicalSat T G → ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT T T] (.neg G))
  | .atom a => by
    refine ⟨fun ha ↦ ?_, fun hna ↦ ?_⟩
    · exact .conjE (⟨a, ha⟩ : {x : Atom // x ∈ T})
        (ProvableHTInf.binAndEL (ProvableHTInf.binAndER (.ax (stateHT T T))))
    · exact .conjE (⟨a, hna⟩ : {x : Atom // x ∉ T})
        (ProvableHTInf.binAndER (ProvableHTInf.binAndEL (.ax (stateHT T T))))
  | .conj f => by
    classical
    refine ⟨fun hf ↦ .conjI fun i ↦ (eval_twoVal T (f i)).1 (hf i), fun hnf ↦ ?_⟩
    rw [classicalSat_conj, not_forall] at hnf
    obtain ⟨i, hi⟩ := hnf
    refine .impI ?_
    exact ProvableHTInf.mp (weakenCons ((eval_twoVal T (f i)).2 hi))
      (.conjE i (.mem (F := .conj f) (by simp)))
  | .disj f => by
    classical
    refine ⟨fun ⟨i, hi⟩ ↦ .disjI i ((eval_twoVal T (f i)).1 hi), fun hnf ↦ ?_⟩
    rw [classicalSat_disj, not_exists] at hnf
    refine .impI (ProvableHTInf.disjE' (.mem (F := .disj f) (by simp)) fun i ↦ ?_)
    exact ProvableHTInf.mp (weakenCons (weakenCons ((eval_twoVal T (f i)).2 (hnf i))))
      (.mem (F := f i) (by simp))
  | .imp F G => by
    classical
    refine ⟨fun hFG ↦ ?_, fun hnFG ↦ ?_⟩
    · by_cases hF : ClassicalSat T F
      · exact .impI (weakenCons ((eval_twoVal T G).1 (hFG hF)))
      · refine .impI (ProvableHTInf.botE G ?_)
        exact ProvableHTInf.mp (weakenCons ((eval_twoVal T F).2 hF)) (.mem (F := F) (by simp))
    · rw [classicalSat_imp, not_imp] at hnFG
      refine .impI ?_
      have hF := weakenCons (F := .imp F G) ((eval_twoVal T F).1 hnFG.1)
      have hnG := weakenCons (F := .imp F G) ((eval_twoVal T G).2 hnFG.2)
      exact ProvableHTInf.mp hnG (ProvableHTInf.mp (.mem (F := .imp F G) (by simp)) hF)

/-- Three-valued syntactic evaluation under `stateHT H T` with a fixed witness `p ∈ T \ H`.
Every formula `G` is syntactically equivalent under `stateHT H T` to `⊤` (value 2),
`p` (value 1), or `⊥` (value 0). -/
private theorem eval_threeVal {H T : Set Atom} (hHT : H ⊆ T) (p : Atom) (hp : p ∈ T \ H) :
    ∀ G : InfFormula Atom,
      (HTSat H T G → ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT H T] G) ∧
      (ClassicalSat T G → ¬ HTSat H T G →
        ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT H T] (.imp (.atom p) G) ∧
        ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT H T] (.imp G (.atom p))) ∧
      (¬ ClassicalSat T G → ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT H T] (.neg G))
  | .atom a => by
    refine ⟨fun haH ↦ ?_, fun haT haNotH ↦ ⟨?_, ?_⟩, fun haNotT ↦ ?_⟩
    · exact .conjE (⟨a, haH⟩ : {x : Atom // x ∈ H})
        (ProvableHTInf.binAndEL (ProvableHTInf.binAndER (.ax (stateHT H T))))
    · exact .conjE ((⟨p, hp⟩, ⟨a, ⟨haT, haNotH⟩⟩) :
          {x : Atom // x ∈ T \ H} × {y : Atom // y ∈ T \ H})
        (ProvableHTInf.binAndER (ProvableHTInf.binAndER (.ax (stateHT H T))))
    · exact .conjE ((⟨a, ⟨haT, haNotH⟩⟩, ⟨p, hp⟩) :
          {x : Atom // x ∈ T \ H} × {y : Atom // y ∈ T \ H})
        (ProvableHTInf.binAndER (ProvableHTInf.binAndER (.ax (stateHT H T))))
    · exact .conjE (⟨a, haNotT⟩ : {x : Atom // x ∉ T})
        (ProvableHTInf.binAndER (ProvableHTInf.binAndEL (.ax (stateHT H T))))
  | .conj f => by
    classical
    refine ⟨fun hf ↦ .conjI fun i ↦ (eval_threeVal hHT p hp (f i)).1 (hf i),
      fun hTf hnHf ↦ ⟨?_, ?_⟩, fun hnTf ↦ ?_⟩
    · refine .impI (.conjI fun i ↦ ?_)
      by_cases hi : HTSat H T (f i)
      · exact weakenCons ((eval_threeVal hHT p hp (f i)).1 hi)
      · exact ProvableHTInf.mp (weakenCons ((eval_threeVal hHT p hp (f i)).2.1 (hTf i) hi).1)
          (.mem (F := .atom p) (by simp))
    · rw [htSat_conj, not_forall] at hnHf
      obtain ⟨i, hi⟩ := hnHf
      refine .impI ?_
      exact ProvableHTInf.mp (weakenCons ((eval_threeVal hHT p hp (f i)).2.1 (hTf i) hi).2)
        (.conjE i (.mem (F := .conj f) (by simp)))
    · rw [classicalSat_conj, not_forall] at hnTf
      obtain ⟨i, hi⟩ := hnTf
      refine .impI ?_
      exact ProvableHTInf.mp (weakenCons ((eval_threeVal hHT p hp (f i)).2.2 hi))
        (.conjE i (.mem (F := .conj f) (by simp)))
  | .disj f => by
    classical
    refine ⟨fun ⟨i, hi⟩ ↦ .disjI i ((eval_threeVal hHT p hp (f i)).1 hi),
      fun ⟨i, hiT⟩ hnHf ↦ ⟨?_, ?_⟩, fun hnTf ↦ ?_⟩
    · have hniH : ¬ HTSat H T (f i) := fun h ↦ hnHf ⟨i, h⟩
      refine .impI (.disjI i ?_)
      exact ProvableHTInf.mp (weakenCons ((eval_threeVal hHT p hp (f i)).2.1 hiT hniH).1)
        (.mem (F := .atom p) (by simp))
    · refine .impI (ProvableHTInf.disjE' (.mem (F := .disj f) (by simp)) fun j ↦ ?_)
      by_cases hjT : ClassicalSat T (f j)
      · have hnjH : ¬ HTSat H T (f j) := fun h ↦ hnHf ⟨j, h⟩
        exact ProvableHTInf.mp
          (weakenCons (weakenCons ((eval_threeVal hHT p hp (f j)).2.1 hjT hnjH).2))
          (.mem (F := f j) (by simp))
      · exact ProvableHTInf.botE _
          (ProvableHTInf.mp (weakenCons (weakenCons ((eval_threeVal hHT p hp (f j)).2.2 hjT)))
            (.mem (F := f j) (by simp)))
    · rw [classicalSat_disj, not_exists] at hnTf
      refine .impI (ProvableHTInf.disjE' (.mem (F := .disj f) (by simp)) fun i ↦ ?_)
      exact ProvableHTInf.mp (weakenCons (weakenCons ((eval_threeVal hHT p hp (f i)).2.2 (hnTf i))))
        (.mem (F := f i) (by simp))
  | .imp F G => by
    classical
    have hdnegp : ProvableHTInf (∅ : Set (InfFormula Atom)) [stateHT H T]
        (.neg (.neg (.atom p))) :=
      .conjE (⟨p, hp.1⟩ : {x : Atom // x ∈ T})
        (ProvableHTInf.binAndEL (ProvableHTInf.binAndEL (.ax (stateHT H T))))
    refine ⟨fun hFG ↦ ?_, fun hTFG hnHFG ↦ ⟨?_, ?_⟩, fun hnTFG ↦ ?_⟩
    · by_cases hTF : ClassicalSat T F
      · by_cases hHG : HTSat H T G
        · exact .impI (weakenCons ((eval_threeVal hHT p hp G).1 hHG))
        · have hTG : ClassicalSat T G := hFG.2 hTF
          have hnHF : ¬ HTSat H T F := fun hHF ↦ hHG (hFG.1 hHF)
          have hFp := weakenCons (F := F) ((eval_threeVal hHT p hp F).2.1 hTF hnHF).2
          have hpG := weakenCons (F := F) ((eval_threeVal hHT p hp G).2.1 hTG hHG).1
          exact .impI (ProvableHTInf.mp hpG (ProvableHTInf.mp hFp (.mem (F := F) (by simp))))
      · refine .impI (ProvableHTInf.botE G ?_)
        exact ProvableHTInf.mp (weakenCons ((eval_threeVal hHT p hp F).2.2 hTF))
          (.mem (F := F) (by simp))
    · have hHF : HTSat H T F := by
        by_contra hnHF
        exact hnHFG ⟨fun h ↦ False.elim (hnHF h), hTFG⟩
      have hnHG : ¬ HTSat H T G := fun hHG ↦ hnHFG ⟨fun _ ↦ hHG, hTFG⟩
      have hTG : ClassicalSat T G := hTFG (htSat_imp_classicalSat hHT F hHF)
      have hpG := weakenCons (F := F) (weakenCons (F := .atom p)
        ((eval_threeVal hHT p hp G).2.1 hTG hnHG).1)
      exact .impI (.impI (ProvableHTInf.mp hpG (.mem (F := .atom p) (by simp))))
    · have hHF : HTSat H T F := by
        by_contra hnHF
        exact hnHFG ⟨fun h ↦ False.elim (hnHF h), hTFG⟩
      have hnHG : ¬ HTSat H T G := fun hHG ↦ hnHFG ⟨fun _ ↦ hHG, hTFG⟩
      have hTG : ClassicalSat T G := hTFG (htSat_imp_classicalSat hHT F hHF)
      have hF := weakenCons (F := .imp F G) ((eval_threeVal hHT p hp F).1 hHF)
      have hGp := weakenCons (F := .imp F G) ((eval_threeVal hHT p hp G).2.1 hTG hnHG).2
      exact .impI (ProvableHTInf.mp hGp (ProvableHTInf.mp (.mem (F := .imp F G) (by simp)) hF))
    · rw [classicalSat_imp, not_imp] at hnTFG
      refine .impI ?_
      have hnG := weakenCons (F := .imp F G) ((eval_threeVal hHT p hp G).2.2 hnTFG.2)
      by_cases hHF : HTSat H T F
      · have hF := weakenCons (F := .imp F G) ((eval_threeVal hHT p hp F).1 hHF)
        exact ProvableHTInf.mp hnG (ProvableHTInf.mp (.mem (F := .imp F G) (by simp)) hF)
      · have hpF := weakenCons (F := .atom p) (weakenCons (F := .imp F G)
          ((eval_threeVal hHT p hp F).2.1 hnTFG.1 hHF).1)
        have hnp : ProvableHTInf ∅ [.imp F G, stateHT H T] (.neg (.atom p)) := by
          refine .impI ?_
          have hF : ProvableHTInf ∅ [.atom p, .imp F G, stateHT H T] F :=
            ProvableHTInf.mp hpF (.mem (F := .atom p) (by simp))
          have hG : ProvableHTInf ∅ [.atom p, .imp F G, stateHT H T] G :=
            ProvableHTInf.mp (.mem (F := .imp F G) (by simp)) hF
          exact ProvableHTInf.mp (weakenCons hnG) hG
        exact ProvableHTInf.mp (weakenCons hdnegp) hnp

/-- Completeness of `HT∞`: every HT-valid infinitary propositional formula is provable in `HT∞`. -/
theorem provableHTInf_complete (F : InfFormula Atom)
    (hvalid : ∀ H T : Set Atom, H ⊆ T → HTSat H T F) :
    ProvableHTInf (∅ : Set (InfFormula Atom)) [] F := by
  classical
  have hFromStateT : ∀ T : Set Atom,
      ProvableHTInf (∅ : Set (InfFormula Atom)) [stateT T] F := by
    intro T
    by_cases hTne : Nonempty {x : Atom // x ∈ T}
    · have hpairne : Nonempty ({x : Atom // x ∈ T} × {x : Atom // x ∈ T}) :=
        ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩
      let fam : ({x : Atom // x ∈ T} × {x : Atom // x ∈ T}) → ULift Bool → InfFormula Atom :=
        fun ab b ↦ if b.down then .imp (.atom ab.1.1) (.atom ab.2.1) else .atom ab.1.1
      have hconj : ProvableHTInf ∅ [stateT T] (.conj fun ab ↦ .disj (fam ab)) :=
        .conjI fun ab ↦ provable_atom_or_imp_of_stateT ab.1.1 ab.2.1 ab.2.2
      have hdist : ProvableHTInf ∅ [stateT T]
          (.disj fun g : ({x : Atom // x ∈ T} × {x : Atom // x ∈ T}) → ULift Bool ↦
            .conj fun ab ↦ fam ab (g ab)) :=
        ProvableHTInf.mp (ProvableHTInf.distCod fam).weakenNil hconj
      refine ProvableHTInf.disjE' hdist fun g ↦ ?_
      let H : Set Atom :=
        { a | ∃ ha : a ∈ T, ∃ b : {x : Atom // x ∈ T}, (g (⟨a, ha⟩, b)).down = false }
      have hHT : H ⊆ T := fun _ ⟨ha, _⟩ ↦ ha
      have hstateHT : ProvableHTInf ∅
          [.conj (fun ab ↦ fam ab (g ab)), stateT T] (stateHT H T) := by
        refine ProvableHTInf.binAndI (.mem (by simp)) (ProvableHTInf.binAndI ?_ ?_)
        · refine .conjI fun a ↦ ?_
          obtain ⟨haT, b, hgb⟩ := a.2
          have hproj : ProvableHTInf ∅ [.conj (fun ab ↦ fam ab (g ab)), stateT T]
              (fam (⟨a.1, haT⟩, b) (g (⟨a.1, haT⟩, b))) :=
            .conjE ((⟨a.1, haT⟩, b) : {x : Atom // x ∈ T} × {x : Atom // x ∈ T})
              (.mem (F := .conj fun ab ↦ fam ab (g ab)) (by simp))
          simpa only [fam, hgb, Bool.false_eq_true, ↓reduceIte] using hproj
        · refine .conjI fun p ↦ ?_
          have hgt : (g (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩)).down = true := by
            cases hval : (g (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩)).down
            · exact False.elim (p.1.2.2 ⟨p.1.2.1, ⟨p.2.1, p.2.2.1⟩, hval⟩)
            · rfl
          have hproj : ProvableHTInf ∅ [.conj (fun ab ↦ fam ab (g ab)), stateT T]
              (fam (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩)
                (g (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩))) :=
            .conjE ((⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩) :
                {x : Atom // x ∈ T} × {x : Atom // x ∈ T})
              (.mem (F := .conj fun ab ↦ fam ab (g ab)) (by simp))
          simpa only [fam, hgt, ↓reduceIte] using hproj
      by_cases hHeqT : H = T
      · have hF : ProvableHTInf ∅ [stateHT T T] F :=
          (eval_twoVal T F).1 ((htSat_self_iff_classicalSat T F).1 (hvalid T T Set.Subset.rfl))
        rw [hHeqT] at hstateHT
        exact ProvableHTInf.cut hstateHT (hF.weaken (fun _ hx ↦ by
          simp [List.mem_singleton.1 hx]))
      · have hdiff : (T \ H).Nonempty := by
          by_contra hempty
          apply hHeqT
          apply Set.Subset.antisymm hHT
          intro a haT
          by_contra haH
          exact hempty ⟨a, haT, haH⟩
        obtain ⟨p, hp⟩ := hdiff
        have hF : ProvableHTInf ∅ [stateHT H T] F :=
          (eval_threeVal hHT p hp F).1 (hvalid H T hHT)
        exact ProvableHTInf.cut hstateHT (hF.weaken (fun _ hx ↦ by
          simp [List.mem_singleton.1 hx]))
    · have hTempty : T = ∅ := by
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        exact hTne ⟨⟨a, ha⟩⟩
      subst hTempty
      have hstate : ProvableHTInf ∅ [stateT (∅ : Set Atom)] (stateHT ∅ ∅) := by
        refine ProvableHTInf.binAndI (.ax _) (ProvableHTInf.binAndI ?_ ?_)
        · exact .conjI fun a ↦ False.elim a.2
        · exact .conjI fun p ↦ False.elim p.1.2.1
      have hF : ProvableHTInf ∅ [stateHT (∅ : Set Atom) ∅] F :=
        (eval_twoVal ∅ F).1 ((htSat_self_iff_classicalSat ∅ F).1 (hvalid ∅ ∅ Set.Subset.rfl))
      exact ProvableHTInf.cut hstate (hF.weaken (fun _ hx ↦ by simp [List.mem_singleton.1 hx]))
  by_cases hAne : Nonempty Atom
  · let fam : Atom → ULift Bool → InfFormula Atom :=
      fun a b ↦ if b.down then .neg (.neg (.atom a)) else .neg (.atom a)
    have hconj : ProvableHTInf ∅ [] (.conj fun a ↦ .disj (fam a)) :=
      .conjI fun a ↦ provable_neg_or_dneg a
    have hdist : ProvableHTInf ∅ []
        (.disj fun g : Atom → ULift Bool ↦ .conj fun a ↦ fam a (g a)) :=
      ProvableHTInf.mp (ProvableHTInf.distCod fam) hconj
    refine ProvableHTInf.disjE' hdist fun g ↦ ?_
    let T : Set Atom := { a | (g a).down = true }
    have hstateT : ProvableHTInf ∅ [.conj fun a ↦ fam a (g a)] (stateT T) := by
      refine ProvableHTInf.binAndI ?_ ?_
      · refine .conjI fun a ↦ ?_
        have hproj : ProvableHTInf ∅ [.conj fun x ↦ fam x (g x)] (fam a.1 (g a.1)) :=
          .conjE a.1 (.ax _)
        have hga : (g a.1).down = true := a.2
        simpa only [fam, hga, ↓reduceIte] using hproj
      · refine .conjI fun a ↦ ?_
        have hproj : ProvableHTInf ∅ [.conj fun x ↦ fam x (g x)] (fam a.1 (g a.1)) :=
          .conjE a.1 (.ax _)
        have hga : (g a.1).down = false := by
          cases hval : (g a.1).down
          · rfl
          · exact False.elim (a.2 hval)
        simpa only [fam, hga, Bool.false_eq_true, ↓reduceIte] using hproj
    exact ProvableHTInf.cut hstateT ((hFromStateT T).weaken (fun _ hx ↦ by
      simp [List.mem_singleton.1 hx]))
  · have hstateT : ProvableHTInf ∅ [] (stateT (∅ : Set Atom)) := by
      refine ProvableHTInf.binAndI ?_ ?_
      · exact .conjI fun a ↦ False.elim a.2
      · exact .conjI fun a ↦ False.elim (hAne ⟨a.1⟩)
    exact ProvableHTInf.cut hstateT ((hFromStateT ∅).weaken (fun _ hx ↦ by
      simp [List.mem_singleton.1 hx]))

/-- Soundness and completeness of `HT∞`: `F` is a theorem of `HT∞` iff `F` holds in every
HT-interpretation. -/
theorem provableHTInf_iff_htValid (F : InfFormula Atom) :
    ProvableHTInf (∅ : Set (InfFormula Atom)) [] F ↔
      ∀ H T : Set Atom, H ⊆ T → HTSat H T F :=
  ⟨fun h H T hHT ↦ provableHTInf_sound h H T hHT (fun _ hA ↦ False.elim hA)
      (fun _ hG ↦ False.elim (List.not_mem_nil hG)),
    provableHTInf_complete F⟩

/-- Equivalence in `HT∞` coincides with having the same HT-models. -/
theorem equivHTInf_iff_htSat (F₁ F₂ : InfFormula Atom) :
    EquivHTInf (∅ : Set (InfFormula Atom)) F₁ F₂ ↔
      ∀ H T : Set Atom, H ⊆ T → (HTSat H T F₁ ↔ HTSat H T F₂) := by
  unfold EquivHTInf
  rw [provableHTInf_iff_htValid]
  constructor
  · intro h H T hHT
    exact ((htSat_iff_iff F₁ F₂).1 (h H T hHT)).1
  · intro h H T hHT
    rw [htSat_iff_iff]
    refine ⟨h H T hHT, ?_⟩
    rw [← htSat_self_iff_classicalSat, ← htSat_self_iff_classicalSat]
    exact h T T Set.Subset.rfl

/-- Harrison, Lifschitz, Pearce, and Valverde (2017, Corollary 2): two infinitary propositional
formulas are strongly equivalent if and only if they are equivalent in `HT∞`. -/
theorem stronglyEquivFormula_iff_equivHTInf (F₁ F₂ : InfFormula Atom) :
    StronglyEquivFormula F₁ F₂ ↔ EquivHTInf (∅ : Set (InfFormula Atom)) F₁ F₂ := by
  rw [stronglyEquivFormula_iff_htSat, equivHTInf_iff_htSat]

end DeductiveSystem

end Papers.arxiv_2205_07783

end
