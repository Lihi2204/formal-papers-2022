module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Syntax
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Fin.Basic

/-!
# Semantics of Standpoint Logic, Simplifications, and Running Colour Model

Formalizes the precisification semantics of propositional standpoint logic ($\mathcal{L}_{\preceq}$
and $\mathcal{L}_{\mathcal{V}}$), validity across standpoint models, equivalence transport and
universe restriction, without-loss-of-generality simplifications of sharpening antecedents
(removing $s \preceq \star$, collapsing $\star \preceq s$, and collapsing cycles), and the
concrete four-precisification colour knowledge-integration model and valid entailment.

## Main declarations

- `Papers.arxiv_2205_02749.StandpointModel`: standpoint models $\langle \Pi, \sigma, \delta
  \rangle$ with non-empty standpoints and universal standpoint $\sigma(\star) = \Pi$.
- `Papers.arxiv_2205_02749.Formula.Satisfies`, `Sharpening.Satisfies`,
  `StandpointModel.SatisfiesAntecedent`: semantic satisfaction relations.
- `Papers.arxiv_2205_02749.StandpointImplication.SatisfiesAt`,
  `StandpointImplication.ValidInModel`, `StandpointImplication.ValidUniv`,
  `Papers.arxiv_2205_02749.StandpointImplication.Valid`, `standpointLogic`: validity and the
  standpoint logic $\mathrm{SL}_{\mathcal{V}}$.
- `Papers.arxiv_2205_02749.StandpointModel.ofEquiv`, `Formula.satisfies_ofEquiv`,
  `StandpointImplication.validInModel_ofEquiv`, `StandpointImplication.validUniv_of_le`:
  precisification transport and universe restriction.
- `Papers.arxiv_2205_02749.ReachInGamma`,
  `StandpointImplication.validUniv_iff_filter_rhs_ne_star`,
  `StandpointImplication.validUniv_iff_collapse_star_le`,
  `StandpointImplication.validUniv_iff_collapse_cycle`: without-loss-of-generality
  simplifications on sharpening antecedents.
- `Papers.arxiv_2205_02749.colourFigureModel`, `colourFigureModel_satisfies_spec`,
  `colourFigureModel_not_box_C_green`, `colour_example_entailment`: concrete model and entailment
  for the three-standpoint colour specification.

## Source correspondence

- `stpoint-logic.tex` (Definition 3, lines 117--119):
  `StandpointModel` and `StandpointModel.nonempty_precisification`.
- `stpoint-logic.tex` (Definition 4, lines 121--154):
  `Formula.Satisfies`, `Sharpening.Satisfies`, `StandpointImplication.Valid`, `standpointLogic`.
- `stpoint-logic.tex` (line 87):
  `validUniv_iff_filter_rhs_ne_star`, `validUniv_iff_collapse_star_le`, `ReachInGamma`,
  `validUniv_iff_collapse_cycle`.
- `introduction.tex` (Example 1, lines 61--65) and `ExampleFigure.tex` (Figure 1, lines 1--99):
  `colourFigureModel`, `colourFigureModel_satisfies_spec`, `colourFigureModel_not_box_C_green`,
  `colour_example_entailment`.

-/

public section

namespace Papers.arxiv_2205_02749

universe u v w w₁ w₂

/-! ### Standpoint Models -/

/-- A standpoint model $\langle \Pi, \sigma, \delta \rangle$ over propositional variables `P`,
standpoint symbols `S` with universal standpoint `star`, and precisifications `Ω`. -/
@[ext]
structure StandpointModel (P : Type u) (S : Type v) (star : S) (Ω : Type w) where
  /-- Admissible precisifications $\sigma(s) \subseteq \Pi$ for each standpoint
  $s \in \mathcal{S}$. -/
  standpoints : S → Set Ω
  /-- Propositional valuation $\delta(p) \subseteq \Pi$ for each atom $p \in \mathcal{P}$. -/
  val : P → Set Ω
  /-- Every standpoint admits at least one precisification ($\sigma(s) \neq \emptyset$). -/
  standpoints_nonempty : ∀ s : S, (standpoints s).Nonempty
  /-- The universal standpoint coincides with all precisifications ($\sigma(\star) = \Pi$). -/
  universal_eq_univ : standpoints star = Set.univ

namespace StandpointModel

/-- Every standpoint model has a non-empty set of precisifications $\Pi$. -/
lemma nonempty_precisification {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) : Nonempty Ω := by
  obtain ⟨π, hπ⟩ := M.standpoints_nonempty star
  rw [M.universal_eq_univ] at hπ
  exact ⟨π⟩

@[simp]
lemma mem_universal {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (π : Ω) : π ∈ M.standpoints star := by
  rw [M.universal_eq_univ]
  exact Set.mem_univ π

/-- Pulls back a standpoint model along a standpoint renaming `f : S → S'` mapping `star` to a
standpoint whose interpretation in `M` is `Set.univ`. -/
def comap {P : Type u} {S : Type v} {S' : Type*} {star : S} {star' : S'} {Ω : Type w}
    (M : StandpointModel P S' star' Ω) (f : S → S')
    (hf : M.standpoints (f star) = Set.univ) : StandpointModel P S star Ω where
  standpoints s := M.standpoints (f s)
  val := M.val
  standpoints_nonempty s := M.standpoints_nonempty (f s)
  universal_eq_univ := hf

@[simp, grind =]
lemma comap_standpoints {P : Type u} {S : Type v} {S' : Type*} {star : S} {star' : S'}
    {Ω : Type w} (M : StandpointModel P S' star' Ω) (f : S → S')
    (hf : M.standpoints (f star) = Set.univ) (s : S) :
    (M.comap f hf).standpoints s = M.standpoints (f s) := by rfl

@[simp, grind =]
lemma comap_val {P : Type u} {S : Type v} {S' : Type*} {star : S} {star' : S'}
    {Ω : Type w} (M : StandpointModel P S' star' Ω) (f : S → S')
    (hf : M.standpoints (f star) = Set.univ) (p : P) :
    (M.comap f hf).val p = M.val p := by rfl

end StandpointModel

/-! ### Semantic Satisfaction Clauses -/

namespace Formula

section Semantics
variable {P : Type u} {S : Type v} {star : S} {Ω : Type w}

/-- Semantic satisfaction $\mathcal{M}, \pi \models \varphi$ of a formula `φ` in model `M` at
precisification `π`. -/
@[expose] def Satisfies : Formula P S → StandpointModel P S star Ω → Ω → Prop
  | atom p, M, π => π ∈ M.val p
  | negAtom p, M, π => π ∉ M.val p
  | or φ ψ, M, π => φ.Satisfies M π ∨ ψ.Satisfies M π
  | and φ ψ, M, π => φ.Satisfies M π ∧ ψ.Satisfies M π
  | box s φ, M, _ => ∀ π' ∈ M.standpoints s, φ.Satisfies M π'
  | dia s φ, M, _ => ∃ π' ∈ M.standpoints s, φ.Satisfies M π'

lemma satisfies_def (φ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    φ.Satisfies M π = match φ with
      | atom p => π ∈ M.val p
      | negAtom p => π ∉ M.val p
      | or a b => a.Satisfies M π ∨ b.Satisfies M π
      | and a b => a.Satisfies M π ∧ b.Satisfies M π
      | box s a => ∀ π' ∈ M.standpoints s, a.Satisfies M π'
      | dia s a => ∃ π' ∈ M.standpoints s, a.Satisfies M π' := by
  cases M; cases φ <;> rfl

@[simp, grind =]
lemma satisfies_atom (p : P) (M : StandpointModel P S star Ω) (π : Ω) :
    (atom p : Formula P S).Satisfies M π ↔ π ∈ M.val p := by rfl

@[simp, grind =]
lemma satisfies_negAtom (p : P) (M : StandpointModel P S star Ω) (π : Ω) :
    (negAtom p : Formula P S).Satisfies M π ↔ π ∉ M.val p := by rfl

@[simp, grind =]
lemma satisfies_or (φ ψ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (or φ ψ).Satisfies M π ↔ φ.Satisfies M π ∨ ψ.Satisfies M π := by rfl

@[simp, grind =]
lemma satisfies_and (φ ψ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (and φ ψ).Satisfies M π ↔ φ.Satisfies M π ∧ ψ.Satisfies M π := by rfl

@[simp, grind =]
lemma satisfies_box (s : S) (φ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (box s φ).Satisfies M π ↔ ∀ π' ∈ M.standpoints s, φ.Satisfies M π' := by rfl

@[simp, grind =]
lemma satisfies_dia (s : S) (φ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (dia s φ).Satisfies M π ↔ ∃ π' ∈ M.standpoints s, φ.Satisfies M π' := by rfl

@[simp, grind =]
lemma satisfies_neg (φ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    φ.neg.Satisfies M π ↔ ¬ φ.Satisfies M π := by
  induction φ generalizing π with
  | atom p => simp [satisfies_atom p M]
  | negAtom p => simp [satisfies_negAtom p M]
  | or a b iha ihb => simp [iha, ihb, not_or]
  | and a b iha ihb =>
    simp only [neg_and, satisfies_or, satisfies_and, iha, ihb, not_and_or]
  | box s a ih => simp [ih]
  | dia s a ih => simp [ih]

@[simp, grind =]
lemma satisfies_imp (φ ψ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (φ.imp ψ).Satisfies M π ↔ (φ.Satisfies M π → ψ.Satisfies M π) := by
  rw [imp_def, satisfies_or _ _ M, satisfies_neg _ M, imp_iff_not_or]

@[simp, grind =]
lemma satisfies_topOf (p : P) (M : StandpointModel P S star Ω) (π : Ω) :
    (topOf p : Formula P S).Satisfies M π ↔ True := by
  simp [topOf_def, satisfies_or _ _ M, Classical.em]

@[simp, grind =]
lemma satisfies_botOf (p : P) (M : StandpointModel P S star Ω) (π : Ω) :
    (botOf p : Formula P S).Satisfies M π ↔ False := by
  simp [botOf_def, satisfies_and _ _ M]

@[simp, grind =]
lemma satisfies_top [Nonempty P] (M : StandpointModel P S star Ω) (π : Ω) :
    (top : Formula P S).Satisfies M π ↔ True := by
  rw [top_def, satisfies_topOf _ M]

@[simp, grind =]
lemma satisfies_bot [Nonempty P] (M : StandpointModel P S star Ω) (π : Ω) :
    (bot : Formula P S).Satisfies M π ↔ False := by
  rw [bot_def, satisfies_botOf _ M]

@[simp, grind =]
lemma satisfies_indet (s : S) (φ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (indet s φ).Satisfies M π ↔
      (∃ π' ∈ M.standpoints s, φ.Satisfies M π') ∧
      (∃ π' ∈ M.standpoints s, ¬ φ.Satisfies M π') := by
  simp [indet_def, satisfies_and _ _ M]

@[simp, grind =]
lemma satisfies_det (s : S) (φ : Formula P S) (M : StandpointModel P S star Ω) (π : Ω) :
    (det s φ).Satisfies M π ↔
      (∀ π' ∈ M.standpoints s, φ.Satisfies M π') ∨
      (∀ π' ∈ M.standpoints s, ¬ φ.Satisfies M π') := by
  simp [det_def, satisfies_or _ _ M]

@[simp, grind =]
lemma satisfies_disjListOf (p₀ : P) (L : List (Formula P S))
    (M : StandpointModel P S star Ω) (π : Ω) :
    (disjListOf p₀ L).Satisfies M π ↔ ∃ φ ∈ L, φ.Satisfies M π := by
  induction L with
  | nil => simp [satisfies_botOf p₀ M]
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ tail =>
      rw [disjListOf_cons_cons, satisfies_or, ih]
      simp

@[simp, grind =]
lemma satisfies_disjList [Nonempty P] (L : List (Formula P S))
    (M : StandpointModel P S star Ω) (π : Ω) :
    (disjList L).Satisfies M π ↔ ∃ φ ∈ L, φ.Satisfies M π := by
  rw [disjList_def, satisfies_disjListOf _ _ M]

@[simp, grind =]
lemma satisfies_conjListOf (p₀ : P) (L : List (Formula P S))
    (M : StandpointModel P S star Ω) (π : Ω) :
    (conjListOf p₀ L).Satisfies M π ↔ ∀ φ ∈ L, φ.Satisfies M π := by
  induction L with
  | nil => simp [satisfies_topOf p₀ M]
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ tail =>
      rw [conjListOf_cons_cons, satisfies_and, ih]
      simp

lemma satisfies_mapStandpoints_comap {S' : Type*} {star' : S'}
    (φ : Formula P S) (f : S → S') (M : StandpointModel P S' star' Ω)
    (hf : M.standpoints (f star) = Set.univ) (π : Ω) :
    (φ.mapStandpoints f).Satisfies M π ↔ φ.Satisfies (M.comap f hf) π := by
  induction φ generalizing π with
  | atom p =>
    simp only [Formula.mapStandpoints_atom, satisfies_atom _ M, satisfies_atom _ (M.comap f hf),
      StandpointModel.comap_val]
  | negAtom p =>
    simp only [Formula.mapStandpoints_negAtom, satisfies_negAtom _ M,
      satisfies_negAtom _ (M.comap f hf), StandpointModel.comap_val]
  | or a b iha ihb => simp [iha, ihb]
  | and a b iha ihb => simp [iha, ihb]
  | box s a ih => simp [ih]
  | dia s a ih => simp [ih]

@[simp, grind =]
lemma satisfies_mapStandpoints (φ : Formula P S) (f : S → S)
    (M : StandpointModel P S star Ω) (hf : M.standpoints (f star) = Set.univ) (π : Ω) :
    (φ.mapStandpoints f).Satisfies M π ↔ φ.Satisfies (M.comap f hf) π :=
  satisfies_mapStandpoints_comap φ f M hf π

end Semantics

end Formula

namespace Sharpening

/-- Satisfaction of a sharpening statement $s \preceq s'$ in `M`, asserting
$\sigma(s) \subseteq \sigma(s')$. -/
@[expose] def Satisfies {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (γ : Sharpening S) (M : StandpointModel P S star Ω) : Prop :=
  M.standpoints γ.lhs ⊆ M.standpoints γ.rhs

lemma satisfies_def {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (γ : Sharpening S) (M : StandpointModel P S star Ω) :
    γ.Satisfies M = (M.standpoints γ.lhs ⊆ M.standpoints γ.rhs) := by rfl

@[simp, grind =]
lemma satisfies_iff {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (γ : Sharpening S) (M : StandpointModel P S star Ω) :
    γ.Satisfies M ↔ M.standpoints γ.lhs ⊆ M.standpoints γ.rhs := by rfl

lemma satisfies_map_comap {P : Type u} {S : Type v} {S' : Type*} {star : S} {star' : S'}
    {Ω : Type w} (γ : Sharpening S) (f : S → S') (M : StandpointModel P S' star' Ω)
    (hf : M.standpoints (f star) = Set.univ) :
    (γ.map f).Satisfies M ↔ γ.Satisfies (M.comap f hf) := by
  simp only [satisfies_iff _ M, satisfies_iff _ (M.comap f hf), Sharpening.map_lhs,
    Sharpening.map_rhs, StandpointModel.comap_standpoints]

end Sharpening

namespace StandpointModel

/-- Satisfaction of a finite antecedent set $\Gamma \subseteq \mathcal{L}_{\preceq}$ in `M`. -/
@[expose] def SatisfiesAntecedent {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (Γ : Finset (Sharpening S)) : Prop :=
  ∀ γ ∈ Γ, γ.Satisfies M

lemma satisfiesAntecedent_def {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (Γ : Finset (Sharpening S)) :
    M.SatisfiesAntecedent Γ = ∀ γ ∈ Γ, γ.Satisfies M := by rfl

@[simp, grind =]
lemma satisfiesAntecedent_iff {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (M : StandpointModel P S star Ω) (Γ : Finset (Sharpening S)) :
    M.SatisfiesAntecedent Γ ↔ ∀ γ ∈ Γ, γ.Satisfies M := by rfl

end StandpointModel

namespace StandpointImplication

/-- Local satisfaction $\mathcal{M}, \pi \models \bigwedge \Gamma \to \varphi$ of a standpoint
implication at precisification `π` in model `M`. -/
@[expose] def SatisfiesAt {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (I : StandpointImplication P S) (M : StandpointModel P S star Ω) (π : Ω) : Prop :=
  M.SatisfiesAntecedent I.antecedent → I.succedent.Satisfies M π

lemma satisfiesAt_def {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (I : StandpointImplication P S) (M : StandpointModel P S star Ω) (π : Ω) :
    I.SatisfiesAt M π =
      (M.SatisfiesAntecedent I.antecedent → I.succedent.Satisfies M π) := by rfl

@[simp, grind =]
lemma satisfiesAt_iff {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (I : StandpointImplication P S) (M : StandpointModel P S star Ω) (π : Ω) :
    I.SatisfiesAt M π ↔
      (M.SatisfiesAntecedent I.antecedent → I.succedent.Satisfies M π) := by rfl

/-- Validity $\mathcal{M} \models \bigwedge \Gamma \to \varphi$ in a model `M`. -/
@[expose] def ValidInModel {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (I : StandpointImplication P S) (M : StandpointModel P S star Ω) : Prop :=
  ∀ π : Ω, I.SatisfiesAt M π

lemma validInModel_def {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (I : StandpointImplication P S) (M : StandpointModel P S star Ω) :
    I.ValidInModel M = ∀ π : Ω, I.SatisfiesAt M π := by rfl

@[simp, grind =]
lemma validInModel_iff {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    (I : StandpointImplication P S) (M : StandpointModel P S star Ω) :
    I.ValidInModel M ↔ ∀ π : Ω, I.SatisfiesAt M π := by rfl

/-- Universal validity across all standpoint models with precisifications in `Type w`. -/
@[expose] def ValidUniv {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) : Prop :=
  ∀ (Ω : Type w) (M : StandpointModel P S star Ω), I.ValidInModel M

lemma validUniv_def {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) :
    I.ValidUniv.{u, v, w} star =
      ∀ (Ω : Type w) (M : StandpointModel P S star Ω), I.ValidInModel M := by rfl

@[simp, grind =]
lemma validUniv_iff {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) :
    I.ValidUniv.{u, v, w} star ↔
      ∀ (Ω : Type w) (M : StandpointModel P S star Ω), I.ValidInModel M := by rfl

/-- Validity of a standpoint implication over small precisification sets (`Type 0`). -/
@[expose] def Valid {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) : Prop :=
  I.ValidUniv.{u, v, 0} star

lemma valid_def {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) :
    I.Valid star = I.ValidUniv.{u, v, 0} star := by rfl

@[simp, grind =]
lemma valid_iff {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) :
    I.Valid star ↔ I.ValidUniv.{u, v, 0} star := by rfl

end StandpointImplication

/-- The standpoint logic $\mathrm{SL}_{\mathcal{V}}$: the set of all valid standpoint implications
for vocabulary `(P, S)` with universal standpoint `star`. -/
def standpointLogic (P : Type u) {S : Type v} (star : S) : Set (StandpointImplication P S) :=
  {I | I.Valid star}

lemma standpointLogic_def (P : Type u) {S : Type v} (star : S) :
    standpointLogic P star = {I | I.Valid star} := by rfl

@[simp, grind =]
lemma mem_standpointLogic_iff {P : Type u} {S : Type v} (star : S)
    (I : StandpointImplication P S) :
    I ∈ standpointLogic P star ↔ I.Valid star := by rfl

/-! ### Equivalence Transport and Universe Restriction -/

namespace StandpointModel

/-- Transports a standpoint model along an equivalence `e : Ω₁ ≃ Ω₂` of precisifications. -/
def ofEquiv {P : Type u} {S : Type v} {star : S} {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) : StandpointModel P S star Ω₂ where
  standpoints s := e.symm ⁻¹' M.standpoints s
  val p := e.symm ⁻¹' M.val p
  standpoints_nonempty s := by
    obtain ⟨π, hπ⟩ := M.standpoints_nonempty s
    exact ⟨e π, by simpa using hπ⟩
  universal_eq_univ := by
    ext π₂
    simp [M.universal_eq_univ]

@[simp, grind =]
lemma ofEquiv_standpoints {P : Type u} {S : Type v} {star : S} {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) (s : S) :
    (M.ofEquiv e).standpoints s = e.symm ⁻¹' M.standpoints s := by rfl

@[simp, grind =]
lemma ofEquiv_val {P : Type u} {S : Type v} {star : S} {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) (p : P) :
    (M.ofEquiv e).val p = e.symm ⁻¹' M.val p := by rfl

end StandpointModel

namespace Formula

/-- Satisfaction is invariant under equivalences of precisifications. -/
@[simp, grind =]
theorem satisfies_ofEquiv {P : Type u} {S : Type v} {star : S} {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (φ : Formula P S) (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) (π₂ : Ω₂) :
    φ.Satisfies (M.ofEquiv e) π₂ ↔ φ.Satisfies M (e.symm π₂) := by
  induction φ generalizing π₂ with
  | atom p => simp
  | negAtom p => simp
  | or a b iha ihb => simp [iha, ihb]
  | and a b iha ihb => simp [iha, ihb]
  | box s a ih =>
    simp only [satisfies_box, StandpointModel.ofEquiv_standpoints, Set.mem_preimage]
    constructor
    · intro h π₁ hπ₁
      have h' := h (e π₁) (by simpa using hπ₁)
      simpa [ih] using h'
    · intro h π₂' hπ₂'
      exact (ih π₂').mpr (h (e.symm π₂') hπ₂')
  | dia s a ih =>
    simp only [satisfies_dia, StandpointModel.ofEquiv_standpoints, Set.mem_preimage]
    constructor
    · rintro ⟨π₂', hπ₂', hsat⟩
      exact ⟨e.symm π₂', hπ₂', (ih π₂').mp hsat⟩
    · rintro ⟨π₁, hπ₁, hsat⟩
      exact ⟨e π₁, by simpa using hπ₁, (ih (e π₁)).mpr (by simpa using hsat)⟩

end Formula

namespace Sharpening

theorem satisfies_ofEquiv {P : Type u} {S : Type v} {star : S} {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (γ : Sharpening S) (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) :
    γ.Satisfies (M.ofEquiv e) ↔ γ.Satisfies M := by
  simp only [satisfies_iff, StandpointModel.ofEquiv_standpoints]
  constructor
  · intro h π₁ hπ₁
    have h' := h (by simpa using hπ₁ : e π₁ ∈ e.symm ⁻¹' M.standpoints γ.lhs)
    simpa using h'
  · intro h π₂ hπ₂
    exact h hπ₂

end Sharpening

namespace StandpointModel

theorem satisfiesAntecedent_ofEquiv {P : Type u} {S : Type v} {star : S}
    {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) (Γ : Finset (Sharpening S)) :
    (M.ofEquiv e).SatisfiesAntecedent Γ ↔ M.SatisfiesAntecedent Γ := by
  simp only [satisfiesAntecedent_iff (M.ofEquiv e), satisfiesAntecedent_iff M,
    Sharpening.satisfies_ofEquiv]

end StandpointModel

namespace StandpointImplication

/-- Model validity is invariant under equivalences of precisifications. -/
theorem validInModel_ofEquiv {P : Type u} {S : Type v} {star : S} {Ω₁ : Type w₁} {Ω₂ : Type w₂}
    (I : StandpointImplication P S) (e : Ω₁ ≃ Ω₂) (M : StandpointModel P S star Ω₁) :
    I.ValidInModel (M.ofEquiv e) ↔ I.ValidInModel M := by
  simp only [validInModel_iff I, satisfiesAt_iff I, StandpointModel.satisfiesAntecedent_ofEquiv,
    Formula.satisfies_ofEquiv]
  constructor
  · intro h π₁ hAnt
    simpa using h (e π₁) hAnt
  · intro h π₂ hAnt
    exact h (e.symm π₂) hAnt

/-- Universal validity in universe `max w₁ w₂` restricts to universe `w₁` via `ULift`. -/
theorem validUniv_of_le {P : Type u} {S : Type v} {star : S}
    {I : StandpointImplication P S}
    (h : ValidUniv.{u, v, max w₁ w₂} star I) : ValidUniv.{u, v, w₁} star I := by
  intro Ω M
  let e : Ω ≃ ULift.{w₂, w₁} Ω := Equiv.ulift.symm
  exact (I.validInModel_ofEquiv e M).mp (h (ULift.{w₂, w₁} Ω) (M.ofEquiv e))

/-- Universal validity in any universe `w` implies validity in `Type 0`. -/
theorem valid_of_validUniv {P : Type u} {S : Type v} {star : S}
    {I : StandpointImplication P S}
    (h : ValidUniv.{u, v, w} star I) : I.Valid star :=
  validUniv_of_le.{u, v, 0, w} h

end StandpointImplication

/-! ### Without-Loss-of-Generality Antecedent Simplifications -/

section AntecedentSimplifications

/-- Reachability along sharpening statements `Γ` (`s ⪯* s'`). -/
inductive ReachInGamma {S : Type v} (Γ : Finset (Sharpening S)) : S → S → Prop where
  | refl (s : S) : ReachInGamma Γ s s
  | step {γ : Sharpening S} : γ ∈ Γ → ReachInGamma Γ γ.lhs γ.rhs
  | trans {a b c : S} : ReachInGamma Γ a b → ReachInGamma Γ b c → ReachInGamma Γ a c

lemma ReachInGamma.sound {P : Type u} {S : Type v} {star : S} {Ω : Type w}
    {Γ : Finset (Sharpening S)} {a b : S}
    (M : StandpointModel P S star Ω) (hAnt : M.SatisfiesAntecedent Γ)
    (h : ReachInGamma Γ a b) : M.standpoints a ⊆ M.standpoints b := by
  induction h with
  | refl _ => exact Set.Subset.rfl
  | step hγ => exact (Sharpening.satisfies_iff _ M).mp (hAnt _ hγ)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

namespace StandpointImplication

/-- Deleting trivial sharpening statements of the form `s ⪯ star` from the antecedent preserves
universal validity. -/
theorem validUniv_iff_filter_rhs_ne_star {P : Type u} {S : Type v} [DecidableEq S]
    (star : S) (I : StandpointImplication P S) :
    I.ValidUniv.{u, v, w} star ↔
      (⟨I.antecedent.filter (fun γ ↦ γ.rhs ≠ star), I.succedent⟩ :
        StandpointImplication P S).ValidUniv.{u, v, w} star := by
  have hAntIff :
      ∀ {Ω : Type w} (M : StandpointModel P S star Ω),
        M.SatisfiesAntecedent I.antecedent ↔
          M.SatisfiesAntecedent (I.antecedent.filter (fun γ ↦ γ.rhs ≠ star)) := by
    intro Ω M
    constructor
    · intro h γ hγ
      exact h γ (Finset.mem_filter.mp hγ).1
    · intro h γ hγ
      by_cases hrhs : γ.rhs = star
      · intro π _
        rw [hrhs, M.universal_eq_univ]
        exact Set.mem_univ _
      · exact h γ (Finset.mem_filter.mpr ⟨hγ, hrhs⟩)
  constructor <;> intro h Ω M π hAnt
  · exact h Ω M π ((hAntIff M).mpr hAnt)
  · exact h Ω M π ((hAntIff M).mp hAnt)

private lemma validUniv_mapStandpoints_of_fix_star {P : Type u} {S : Type v}
    [DecidableEq S] (star : S) (I : StandpointImplication P S) (f : S → S) (hf : f star = star)
    (hI : I.ValidUniv.{u, v, w} star) :
    (I.mapStandpoints f).ValidUniv.{u, v, w} star := by
  intro Ω M π hAnt
  have hstar : M.standpoints (f star) = Set.univ := by rw [hf, M.universal_eq_univ]
  let M' : StandpointModel P S star Ω := M.comap f hstar
  have hAnt' : M'.SatisfiesAntecedent I.antecedent := by
    intro γ hγ
    rw [← Sharpening.satisfies_map_comap]
    exact hAnt (γ.map f)
      (by rw [StandpointImplication.mapStandpoints_antecedent]; exact Finset.mem_image_of_mem _ hγ)
  rw [StandpointImplication.mapStandpoints_succedent]
  exact (Formula.satisfies_mapStandpoints I.succedent f M hstar π).mpr (hI Ω M' π hAnt')

private lemma validUniv_of_mapStandpoints_of_pointwise {P : Type u} {S : Type v}
    [DecidableEq S] (star : S) (I : StandpointImplication P S) (f : S → S) (hf : f star = star)
    (hMap : (I.mapStandpoints f).ValidUniv.{u, v, w} star)
    (hModel : ∀ {Ω : Type w} (M : StandpointModel P S star Ω),
      M.SatisfiesAntecedent I.antecedent → ∀ x : S, M.standpoints (f x) = M.standpoints x) :
    I.ValidUniv.{u, v, w} star := by
  intro Ω M π hAnt
  have hstar : M.standpoints (f star) = Set.univ := by rw [hf, M.universal_eq_univ]
  have hEq : M.comap f hstar = M := by
    ext x π'
    · simp [StandpointModel.comap_standpoints, hModel M hAnt x]
    · rfl
  have hAntMap : M.SatisfiesAntecedent (I.mapStandpoints f).antecedent := by
    intro γ' hγ'
    rw [mapStandpoints_antecedent, Finset.mem_image] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := hγ'
    rw [Sharpening.satisfies_map_comap γ f M hstar, hEq]
    exact hAnt γ hγ
  have hSucc := hMap Ω M π hAntMap
  rw [mapStandpoints_succedent, Formula.satisfies_mapStandpoints I.succedent f M hstar π, hEq]
    at hSucc
  exact hSucc

/-- When `star ⪯ s` lies in the antecedent, systematically replacing `s` by `star` preserves
universal validity. -/
theorem validUniv_iff_collapse_star_le {P : Type u} {S : Type v} [DecidableEq S]
    (star : S) (I : StandpointImplication P S) (s : S)
    (hmem : (⟨star, s⟩ : Sharpening S) ∈ I.antecedent) :
    I.ValidUniv.{u, v, w} star ↔
      (I.mapStandpoints (fun x ↦ if x = s then star else x)).ValidUniv.{u, v, w} star := by
  let f : S → S := fun x ↦ if x = s then star else x
  have hf : f star = star := by
    change (if star = s then star else star) = star
    split_ifs <;> rfl
  constructor
  · exact validUniv_mapStandpoints_of_fix_star star I f hf
  · intro hMap
    refine validUniv_of_mapStandpoints_of_pointwise star I f hf hMap ?_
    intro Ω M hAnt x
    have hsub : M.standpoints star ⊆ M.standpoints s := hAnt ⟨star, s⟩ hmem
    have hs : M.standpoints s = Set.univ := by
      apply Set.eq_univ_of_forall
      intro π
      exact hsub (M.mem_universal π)
    change M.standpoints (if x = s then star else x) = M.standpoints x
    split_ifs with hx
    · rw [hx, hs, M.universal_eq_univ]
    · rfl

/-- Collapsing two mutually reachable standpoints `a` and `b` (`a ≠ star`) by replacing `a` with
`b` preserves universal validity. -/
theorem validUniv_iff_collapse_cycle {P : Type u} {S : Type v} [DecidableEq S]
    (star : S) (I : StandpointImplication P S) (a b : S)
    (hab : ReachInGamma I.antecedent a b) (hba : ReachInGamma I.antecedent b a)
    (ha : a ≠ star) :
    I.ValidUniv.{u, v, w} star ↔
      (I.mapStandpoints (fun x ↦ if x = a then b else x)).ValidUniv.{u, v, w} star := by
  let f : S → S := fun x ↦ if x = a then b else x
  have hf : f star = star := by
    change (if star = a then b else star) = star
    split_ifs with h
    · exact False.elim (ha h.symm)
    · rfl
  constructor
  · exact validUniv_mapStandpoints_of_fix_star star I f hf
  · intro hMap
    refine validUniv_of_mapStandpoints_of_pointwise star I f hf hMap ?_
    intro Ω M hAnt x
    have hEqab : M.standpoints a = M.standpoints b :=
      Set.Subset.antisymm (hab.sound M hAnt) (hba.sound M hAnt)
    change M.standpoints (if x = a then b else x) = M.standpoints x
    split_ifs with hx
    · rw [hx, hEqab]
    · rfl

/-- Eliminate all occurrences of `star` from `I.antecedent` by collapsing every standpoint
reachable from `star` in `I.antecedent` to `star` and deleting trivial `s ⪯ star` edges. -/
@[expose] noncomputable def normalizeStar {P : Type u} {S : Type v}
    (star : S) (I : StandpointImplication P S) : StandpointImplication P S := by
  classical
  let f : S → S := fun x ↦ if ReachInGamma I.antecedent star x then star else x
  exact ⟨(I.antecedent.image (Sharpening.map f)).filter (fun γ ↦ γ.rhs ≠ star),
    I.succedent.mapStandpoints f⟩

lemma normalizeStar_def {P : Type u} {S : Type v}
    (star : S) (I : StandpointImplication P S) :
    I.normalizeStar star = by
      classical
      let f : S → S := fun x ↦ if ReachInGamma I.antecedent star x then star else x
      exact ⟨(I.antecedent.image (Sharpening.map f)).filter (fun γ ↦ γ.rhs ≠ star),
        I.succedent.mapStandpoints f⟩ := by rfl

/-- No sharpening statement in `(I.normalizeStar star).antecedent` mentions `star`. -/
theorem mem_normalizeStar_antecedent_ne_star {P : Type u} {S : Type v}
    (star : S) (I : StandpointImplication P S) {γ : Sharpening S}
    (hγ : γ ∈ (I.normalizeStar star).antecedent) :
    γ.lhs ≠ star ∧ γ.rhs ≠ star := by
  classical
  rw [normalizeStar_def] at hγ
  dsimp only at hγ
  obtain ⟨himg, hrhs⟩ := Finset.mem_filter.mp hγ
  obtain ⟨γ₀, hγ₀, rfl⟩ := Finset.mem_image.mp himg
  refine ⟨?_, hrhs⟩
  intro hlhs
  apply hrhs
  rw [Sharpening.map_lhs] at hlhs
  have hreach_lhs : ReachInGamma I.antecedent star γ₀.lhs := by
    split_ifs at hlhs with h
    · exact h
    · rw [← hlhs]; exact ReachInGamma.refl _
  have hreach_rhs : ReachInGamma I.antecedent star γ₀.rhs :=
    hreach_lhs.trans (.step hγ₀)
  rw [Sharpening.map_rhs]
  split_ifs
  rfl

/-- Universal validity of `I.normalizeStar star` is equivalent to universal validity of `I`. -/
theorem validUniv_normalizeStar_iff {P : Type u} {S : Type v}
    (star : S) (I : StandpointImplication P S) :
    (I.normalizeStar star).ValidUniv.{u, v, w} star ↔ I.ValidUniv.{u, v, w} star := by
  classical
  let f : S → S := fun x ↦ if ReachInGamma I.antecedent star x then star else x
  have hf : f star = star := by
    dsimp only [f]
    split_ifs with h
    · rfl
    · exact absurd (ReachInGamma.refl star) h
  have hfilter :=
    (validUniv_iff_filter_rhs_ne_star.{u, v, w} star (I.mapStandpoints f)).symm
  rw [normalizeStar_def]
  dsimp only
  rw [← StandpointImplication.mapStandpoints_antecedent f I,
    ← StandpointImplication.mapStandpoints_succedent f I, hfilter]
  constructor
  · intro hMap
    refine validUniv_of_mapStandpoints_of_pointwise star I f hf hMap ?_
    intro Ω M hAnt x
    dsimp only [f]
    split_ifs with hx
    · exact Set.Subset.antisymm (hx.sound M hAnt)
        (by rw [M.universal_eq_univ]; exact Set.subset_univ _)
    · rfl
  · exact validUniv_mapStandpoints_of_fix_star star I f hf

/-- Small-model validity of `I.normalizeStar star` is equivalent to validity of `I`. -/
theorem valid_normalizeStar_iff {P : Type u} {S : Type v}
    (star : S) (I : StandpointImplication P S) :
    (I.normalizeStar star).Valid star ↔ I.Valid star := by
  rw [valid_def _ (I.normalizeStar star), valid_def _ I, validUniv_normalizeStar_iff star I]

/-- `normalizeStar` preserves `astSize` of the succedent. -/
@[simp, grind =]
theorem astSize_normalizeStar {P : Type u} {S : Type v}
    (star : S) (I : StandpointImplication P S) :
    (I.normalizeStar star).succedent.astSize = I.succedent.astSize := by
  classical
  change (I.succedent.mapStandpoints _).astSize = I.succedent.astSize
  exact Formula.astSize_mapStandpoints _ I.succedent

/-- `normalizeStar` never increases `sufoCard` of the succedent. -/
theorem sufoCard_normalizeStar_le {P : Type u} {S : Type v} [DecidableEq P] [DecidableEq S]
    (star : S) (I : StandpointImplication P S) :
    (I.normalizeStar star).succedent.sufoCard ≤ I.succedent.sufoCard := by
  classical
  change (I.succedent.mapStandpoints _).sufoCard ≤ I.succedent.sufoCard
  exact Formula.sufoCard_mapStandpoints_le _ I.succedent

end StandpointImplication

end AntecedentSimplifications

/-! ### Running Example: Concrete Colour Model and Valid Entailment -/

/-- Four-precisification standpoint model matching Figure 1 of the running colour example:
`0`: `Blue`, `¬Green`, `¬Teal`; `1`: `¬Blue`, `Green`, `Teal`; `2`: `Blue`, `Green`, `Teal`;
`3`: `¬Blue`, `¬Green`, `¬Teal`; with $\sigma(C) = \{0, 1\}$, $\sigma(H) = \{1\}$,
$\sigma(R) = \{2, 3\}$, and $\sigma(\star) = \mathrm{Fin}\ 4$. -/
def colourFigureModel : StandpointModel ColourProp ColourStandpoint .star (Fin 4) where
  standpoints
    | .star => Set.univ
    | .C => {0, 1}
    | .H => {1}
    | .R => {2, 3}
  val
    | .blue => {0, 2}
    | .green => {1, 2}
    | .teal => {1, 2}
  standpoints_nonempty s := by
    cases s with
    | star => exact ⟨0, Set.mem_univ _⟩
    | C => exact ⟨0, by simp⟩
    | H => exact ⟨1, by simp⟩
    | R => exact ⟨2, by simp⟩
  universal_eq_univ := rfl

/-- The concrete colour model `colourFigureModel` satisfies `(F1)`–`(F5)`. -/
theorem colourFigureModel_satisfies_spec (π : Fin 4) :
    colourF1.Satisfies colourFigureModel π ∧
    colourF2.Satisfies colourFigureModel ∧
    colourF3.Satisfies colourFigureModel π ∧
    colourF4.Satisfies colourFigureModel π ∧
    colourF5.Satisfies colourFigureModel π := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [colourF1_def]
    simp only [Formula.satisfies_and, Formula.satisfies_box, Formula.satisfies_neg,
      Formula.satisfies_imp, Formula.satisfies_atom]
    constructor
    · intro π' hπ' ⟨hb, hg⟩
      simp only [colourFigureModel, Set.mem_insert_iff, Set.mem_singleton_iff] at hπ' hb hg
      rcases hπ' with rfl | rfl <;> simp_all
    · intro π' hπ' ht
      simp only [colourFigureModel, Set.mem_insert_iff, Set.mem_singleton_iff] at hπ' ht ⊢
      rcases hπ' with rfl | rfl <;> simp_all
  · rw [colourF2_def, Sharpening.satisfies_iff]
    intro π' hπ'
    simp only [colourFigureModel, Set.mem_insert_iff, Set.mem_singleton_iff] at hπ' ⊢
    exact Or.inr hπ'
  · rw [colourF3_def]
    simp only [Formula.satisfies_box, Formula.satisfies_imp, Formula.satisfies_atom]
    intro π' hπ' _
    simp only [colourFigureModel, Set.mem_singleton_iff] at hπ'
    subst hπ'
    simp [colourFigureModel]
  · rw [colourF4_def]
    simp only [Formula.satisfies_dia, Formula.satisfies_atom]
    exact ⟨0, Set.mem_univ _, by simp [colourFigureModel]⟩
  · rw [colourF5_def]
    simp only [Formula.satisfies_imp, Formula.satisfies_box, Formula.satisfies_and,
      Formula.satisfies_atom]
    intro hR
    exfalso
    have h3 : (3 : Fin 4) ∈ colourFigureModel.standpoints .R := by simp [colourFigureModel]
    have ht3 := hR 3 h3
    simp [colourFigureModel] at ht3

/-- `colourFigureModel` shows that `(F1)`–`(F5)` do not entail $\Box_C \mathrm{Green}$. -/
theorem colourFigureModel_not_box_C_green (π : Fin 4) :
    ¬ (Formula.box ColourStandpoint.C (Formula.atom ColourProp.green)).Satisfies
      colourFigureModel π := by
  intro h
  have h0 : (0 : Fin 4) ∈ colourFigureModel.standpoints .C := by simp [colourFigureModel]
  have hg0 := h 0 h0
  simp [colourFigureModel] at hg0

/-- The standpoint implication of the running colour reasoning example: under `(F2)`
($H \preceq C$), `(F1) ∧ (F3) ∧ (F5) ∧ □_* Teal` entails
`□_C Green ∧ □_H Green ∧ □_R Green ∧ I_* Blue`. -/
def colourExampleImplication : StandpointImplication ColourProp ColourStandpoint :=
  ⟨{colourF2},
    .imp
      (.and colourF1 (.and colourF3 (.and colourF5 (.box .star (.atom .teal)))))
      (.and (.box .C (.atom .green))
        (.and (.box .H (.atom .green))
          (.and (.box .R (.atom .green))
            (.indet .star (.atom .blue)))))⟩

lemma colourExampleImplication_def :
    colourExampleImplication =
      ⟨{colourF2},
        .imp
          (.and colourF1 (.and colourF3 (.and colourF5 (.box .star (.atom .teal)))))
          (.and (.box .C (.atom .green))
            (.and (.box .H (.atom .green))
              (.and (.box .R (.atom .green))
                (.indet .star (.atom .blue)))))⟩ := by rfl

/-- Universal validity of the colour knowledge-integration entailment across all models. -/
theorem colour_example_entailment :
    colourExampleImplication.ValidUniv.{0, 0, w} .star := by
  intro Ω M π _
  rw [colourExampleImplication_def]
  simp only [Formula.satisfies_imp, Formula.satisfies_and,
    Formula.satisfies_box, Formula.satisfies_atom]
  rintro ⟨hF1, hF3, hF5, hTeal⟩
  have hTealAll : ∀ π' : Ω, π' ∈ M.val .teal := fun π' ↦ hTeal π' (M.mem_universal π')
  rw [colourF5_def] at hF5
  simp only [Formula.satisfies_imp, Formula.satisfies_box, Formula.satisfies_and,
    Formula.satisfies_atom] at hF5
  have hGreenCR := hF5 (fun π' _ ↦ hTealAll π')
  rw [colourF3_def] at hF3
  simp only [Formula.satisfies_box, Formula.satisfies_imp, Formula.satisfies_atom] at hF3
  have hGreenH : ∀ π' ∈ M.standpoints .H, π' ∈ M.val .green :=
    fun π' hπ' ↦ hF3 π' hπ' (hTealAll π')
  refine ⟨hGreenCR.1, hGreenH, hGreenCR.2, ?_⟩
  simp only [Formula.satisfies_indet, Formula.satisfies_atom]
  rw [colourF1_def] at hF1
  simp only [Formula.satisfies_and, Formula.satisfies_box, Formula.satisfies_neg,
    Formula.satisfies_imp, Formula.satisfies_atom] at hF1
  constructor
  · obtain ⟨πR, hπR⟩ := M.standpoints_nonempty .R
    exact ⟨πR, M.mem_universal πR, (hF1.2 πR hπR (hTealAll πR)).1⟩
  · obtain ⟨πC, hπC⟩ := M.standpoints_nonempty .C
    have hgC := hGreenCR.1 πC hπC
    exact ⟨πC, M.mem_universal πC, fun hbC ↦ hF1.1 πC hπC ⟨hbC, hgC⟩⟩

/-! ### Non-Vacuity and Non-Tautology Sanity Checks -/

/-- Empty-antecedent $\top$ is universally valid whenever `P` is non-empty. -/
theorem top_validUniv {P : Type u} {S : Type v} [Nonempty P] (star : S) :
    (⟨∅, Formula.top⟩ : StandpointImplication P S).ValidUniv.{u, v, w} star := by
  intro Ω M π _
  simp

/-- Empty-antecedent $\bot$ is not valid when `P` is non-empty. -/
theorem bot_not_valid {P : Type u} {S : Type v} [Nonempty P] (star : S) :
    ¬ (⟨∅, Formula.bot⟩ : StandpointImplication P S).Valid star := by
  intro h
  let M : StandpointModel P S star PUnit :=
    { standpoints := fun _ ↦ Set.univ
      val := fun _ ↦ Set.univ
      standpoints_nonempty := fun _ ↦ ⟨PUnit.unit, Set.mem_univ _⟩
      universal_eq_univ := rfl }
  have hbot := h PUnit M PUnit.unit (fun _ hγ ↦ by simp at hγ)
  simp at hbot

/-- The standpoint logic $\mathrm{SL}_{\mathcal{V}}$ is non-empty whenever `P` is non-empty. -/
theorem standpointLogic_nonempty (P : Type u) {S : Type v} [Nonempty P] (star : S) :
    (standpointLogic P star).Nonempty :=
  ⟨⟨∅, Formula.top⟩,
    StandpointImplication.valid_of_validUniv.{u, v, 0} (top_validUniv.{u, v, 0} star)⟩

/-- The standpoint logic $\mathrm{SL}_{\mathcal{V}}$ is a proper subset of all standpoint
implications whenever `P` is non-empty. -/
theorem standpointLogic_ne_univ (P : Type u) {S : Type v} [Nonempty P] (star : S) :
    standpointLogic P star ≠ Set.univ := by
  intro hEq
  have hmem : (⟨∅, Formula.bot⟩ : StandpointImplication P S) ∈ standpointLogic P star := by
    rw [hEq]
    exact Set.mem_univ _
  exact bot_not_valid star hmem

end Papers.arxiv_2205_02749
