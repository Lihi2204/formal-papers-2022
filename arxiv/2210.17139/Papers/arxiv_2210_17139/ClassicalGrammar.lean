module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.SequentDefs

/-!
# Classical Grammar Logics, Refined Labeled Calculi, and Double-Negation Translation

This module formalizes the classical part of Section 6.2 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms: the negation-normal-form language $\mathcal{L}^\mathrm{C}(\Sigma)$, the Hilbert
system $\mathsf{K_m}(\Sigma, \mathcal{A})$ with sound classical Kripke semantics, the refined
labeled calculus $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ with soundness, weakening, and
generalized identity, and the modal double-negation translation $A^{\mathrm{N}}$ with
derivability of $\vdash w : \neg A^{\mathrm{N}}, w : A$. Cut admissibility and completeness of
$\mathsf{K_m}(\Sigma, \mathcal{A})$ and $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ are
established in `ClassicalCompleteness.lean`, and undecidability in `Undecidability.lean`.

## Source correspondence

* Section 6.2 syntax (`body-6.tex:98-122`) -> `ClassicalFormula`, `ClassicalFormula.neg`,
  `ClassicalFormula.bot`, `ClassicalFormula.imp`, `ClassicalFormula.toFormula`,
  `Formula.toClassical`
* Classical Grammar Logic (`body-6.tex:123-140`) -> `KmThm`, `KmBaseThm`, `ClassicalModel`,
  `ClassicalForces`, `ClassicalValid`, `kmThm_sound`
* `fig:classical-calculus` (`body-6.tex:144-223`) -> `ClassicalLabeledFormula`,
  `ClassicalSequent`, `CCalcDerivAt`, `CCalcDeriv`, `ccalcDeriv_sound`, `ccalc_wkR`,
  `ccalc_gen_id`
* Double-Negation Translation (`body-6.tex:227-249`) -> `Formula.ddn`, `ClassicalFormula.ddn`,
  `ClassicalFormula.ddnClassical`
* `lem:dn-implies-formula` (`body-6.tex:381-387`) -> `ccalcDeriv_neg_ddnClassical`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

universe u v

/-! ### Classical Negation-Normal-Form Syntax $\mathcal{L}^\mathrm{C}(\Sigma)$ -/

/-- Classical formulas in negation normal form $\mathcal{L}^\mathrm{C}(\Sigma)$. -/
inductive ClassicalFormula (P α : Type*) : Type _
  | posAtom (p : P) | negAtom (p : P)
  | or (A B : ClassicalFormula P α) | and (A B : ClassicalFormula P α)
  | dia (x : ModalChar α) (A : ClassicalFormula P α)
  | box (x : ModalChar α) (A : ClassicalFormula P α)
  deriving DecidableEq, Repr

/-- Recursive De Morgan negation $\neg A$ on $\mathcal{L}^\mathrm{C}(\Sigma)$. -/
def ClassicalFormula.neg {P α : Type*} : ClassicalFormula P α → ClassicalFormula P α
  | .posAtom p => .negAtom p | .negAtom p => .posAtom p
  | .or A B => .and A.neg B.neg | .and A B => .or A.neg B.neg
  | .dia x A => .box x A.neg | .box x A => .dia x A.neg

/-- Connective complexity $|A|$ of a classical NNF formula. -/
def ClassicalFormula.complexity {P α : Type*} : ClassicalFormula P α → ℕ
  | .posAtom _ | .negAtom _ => 0
  | .or A B | .and A B => A.complexity + B.complexity + 1
  | .dia _ A | .box _ A => A.complexity + 1

/-- De Morgan negation on $\mathcal{L}^\mathrm{C}(\Sigma)$ is an involution. -/
@[simp] theorem ClassicalFormula.neg_neg {P α : Type*} (A : ClassicalFormula P α) :
    A.neg.neg = A := by
  induction A with
  | posAtom _ | negAtom _ => rfl | or _ _ h₁ h₂ | and _ _ h₁ h₂ => simp [neg, h₁, h₂]
  | dia _ _ h | box _ _ h => simp [neg, h]

/-- De Morgan negation preserves formula complexity. -/
@[simp] theorem ClassicalFormula.complexity_neg {P α : Type*} (A : ClassicalFormula P α) :
    A.neg.complexity = A.complexity := by
  induction A with
  | posAtom _ | negAtom _ => rfl | or _ _ h₁ h₂ | and _ _ h₁ h₂ => simp [neg, complexity, h₁, h₂]
  | dia _ _ h | box _ _ h => simp [neg, complexity, h]

/-- Defined falsum $\bot := p_0 \land \neg p_0$ in $\mathcal{L}^\mathrm{C}(\Sigma)$. -/
def ClassicalFormula.bot {P α : Type*} (p₀ : P) : ClassicalFormula P α :=
  .and (.posAtom p₀) (.negAtom p₀)

/-- Defined classical implication $A \supset B := \neg A \lor B$. -/
def ClassicalFormula.imp {P α : Type*} (A B : ClassicalFormula P α) : ClassicalFormula P α :=
  .or A.neg B

/-- Iterated classical diamond modality $\langle s \rangle A$ along $s \in \Sigma^*$. -/
def ClassicalFormula.diaStr {P α : Type*} :
    List (ModalChar α) → ClassicalFormula P α → ClassicalFormula P α
  | [], A => A | x :: s, A => .dia x (diaStr s A)

/-- Iterated classical box modality $[s]A$ along $s \in \Sigma^*$. -/
def ClassicalFormula.boxStr {P α : Type*} :
    List (ModalChar α) → ClassicalFormula P α → ClassicalFormula P α
  | [], A => A | x :: s, A => .box x (boxStr s A)

/-- Iterated diamond along string concatenation composes sequentially. -/
@[simp] theorem ClassicalFormula.diaStr_append {P α : Type*} (s t : List (ModalChar α))
    (A : ClassicalFormula P α) : diaStr (s ++ t) A = diaStr s (diaStr t A) := by
  induction s with | nil => rfl | cons x s ih => simp [diaStr, ih]

/-- De Morgan negation converts an iterated diamond into an iterated box. -/
@[simp] theorem ClassicalFormula.neg_diaStr {P α : Type*} (s : List (ModalChar α))
    (A : ClassicalFormula P α) : (diaStr s A).neg = boxStr s A.neg := by
  induction s with | nil => rfl | cons x s ih => simp [diaStr, neg, boxStr, ih]

/-- Structural embedding of $\mathcal{L}^\mathrm{C}(\Sigma)$ into $\mathcal{L}(\Sigma)$. -/
def ClassicalFormula.toFormula {P α : Type*} : ClassicalFormula P α → Formula P α
  | .posAtom p => .atom p | .negAtom p => (Formula.atom p).neg
  | .or A B => .or A.toFormula B.toFormula | .and A B => .and A.toFormula B.toFormula
  | .dia x A => .dia x A.toFormula | .box x A => .box x A.toFormula

/-- Translation from $\mathcal{L}(\Sigma)$ to $\mathcal{L}^\mathrm{C}(\Sigma)$ interpreting
$\bot$ as $p_0 \land \neg p_0$. -/
def Formula.toClassical {P α : Type*} (p₀ : P) : Formula P α → ClassicalFormula P α
  | .atom p => .posAtom p | .bot => .bot p₀
  | .or A B => .or (A.toClassical p₀) (B.toClassical p₀)
  | .and A B => .and (A.toClassical p₀) (B.toClassical p₀)
  | .imp A B => .imp (A.toClassical p₀) (B.toClassical p₀)
  | .dia x A => .dia x (A.toClassical p₀) | .box x A => .box x (A.toClassical p₀)

/-! ### Classical Grammar Logic $\mathsf{K_m}(\Sigma, \mathcal{A})$ and Kripke Semantics -/

/-- Classical instantiation of an extension axiom schema in $\mathcal{L}^\mathrm{C}(\Sigma)$. -/
def AxiomSchema.instantiateClassical {P α : Type*} :
    AxiomSchema α → ClassicalFormula P α → ClassicalFormula P α
  | .ser x, A => (A.box x).imp (A.dia x)
  | .ipa s x, A => (ClassicalFormula.diaStr s A).imp (A.dia x)

/-- Hilbert theoremhood $\vdash A$ in $\mathsf{K_m}(\Sigma, \mathcal{A})$. -/
inductive KmThm {P α : Type*} (𝒜 : Set (AxiomSchema α)) : ClassicalFormula P α → Prop
  | axK (A B : ClassicalFormula P α) : KmThm 𝒜 (A.imp (B.imp A))
  | axS (A B C : ClassicalFormula P α) :
      KmThm 𝒜 ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axContra (A B : ClassicalFormula P α) : KmThm 𝒜 ((A.neg.imp B.neg).imp (B.imp A))
  | axA1 (x : ModalChar α) (A B : ClassicalFormula P α) :
      KmThm 𝒜 (((A.imp B).box x).imp ((A.box x).imp (B.box x)))
  | axA2 (x : ModalChar α) (A : ClassicalFormula P α) : KmThm 𝒜 (A.imp ((A.dia x.conv).box x))
  | axExt {ax : AxiomSchema α} (hax : ax ∈ 𝒜) (A : ClassicalFormula P α) :
      KmThm 𝒜 (ax.instantiateClassical A)
  | mp {A B : ClassicalFormula P α} : KmThm 𝒜 A → KmThm 𝒜 (A.imp B) → KmThm 𝒜 B
  | nec (x : ModalChar α) {A : ClassicalFormula P α} : KmThm 𝒜 A → KmThm 𝒜 (A.box x)

/-- Theoremhood in the base classical grammar logic $\mathsf{K_m}(\Sigma)$. -/
def KmBaseThm {P α : Type*} (A : ClassicalFormula P α) : Prop :=
  KmThm (∅ : Set (AxiomSchema α)) A

/-- Classical Kripke $\Sigma$-model $M = (W, \{R_x\}, V)$ with $R_{\overline{x}} = R_x^{-1}$. -/
structure ClassicalModel (W P α : Type*) where
  /-- Nonempty carrier of worlds. -/
  nonempty : Nonempty W
  /-- Accessibility relation $R_x \subseteq W \times W$. -/
  rel : ModalChar α → W → W → Prop
  /-- Propositional valuation $V : W \to 2^{\mathrm{Prop}}$. -/
  val : W → Set P
  /-- Converse symmetry: $w R_x u \iff u R_{\overline{x}} w$. -/
  f3 : ∀ x w u, rel x w u ↔ rel x.conv u w

/-- Generalized string accessibility $R_s$ in a classical Kripke model. -/
def ClassicalModel.relStr {W P α : Type*} (M : ClassicalModel W P α) :
    List (ModalChar α) → W → W → Prop
  | [], w, u => w = u | x :: s, w, u => ∃ v, M.rel x w v ∧ M.relStr s v u

/-- String accessibility along a concatenation splits at an intermediate world. -/
theorem ClassicalModel.relStr_append {W P α : Type*} (M : ClassicalModel W P α)
    (s t : List (ModalChar α)) (w u : W) :
    M.relStr (s ++ t) w u ↔ ∃ v, M.relStr s w v ∧ M.relStr t v u := by
  induction s generalizing w with
  | nil => simp [relStr]
  | cons x s ih =>
    simp only [List.cons_append, relStr, ih]
    exact ⟨fun ⟨v, h1, z, h2, h3⟩ => ⟨z, ⟨v, h1, h2⟩, h3⟩,
      fun ⟨z, ⟨v, h1, h2⟩, h3⟩ => ⟨v, h1, z, h2, h3⟩⟩

/-- Converse symmetry lifts from characters to strings $R_s \iff R_{\overline{s}}^{-1}$. -/
theorem ClassicalModel.relStr_f3 {W P α : Type*} (M : ClassicalModel W P α)
    (s : List (ModalChar α)) (w u : W) : M.relStr s w u ↔ M.relStr (strConv s) u w := by
  induction s generalizing w u with
  | nil => simp [relStr, eq_comm]
  | cons x s ih =>
    simp only [relStr, strConv_cons, relStr_append]
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, (ih v u).mp h2, w, (M.f3 x w v).mp h1, rfl⟩,
      fun ⟨v, h1, z, h2, h3⟩ => ⟨v, h3 ▸ (M.f3 x z v).mpr h2, (ih v u).mpr h1⟩⟩

/-- Classical Kripke satisfaction $M, w \Vdash^{\mathrm{C}} A$. -/
def ClassicalForces {W P α : Type*} (M : ClassicalModel W P α) :
    W → ClassicalFormula P α → Prop
  | w, .posAtom p => p ∈ M.val w | w, .negAtom p => p ∉ M.val w
  | w, .or A B => ClassicalForces M w A ∨ ClassicalForces M w B
  | w, .and A B => ClassicalForces M w A ∧ ClassicalForces M w B
  | w, .dia x A => ∃ u, M.rel x w u ∧ ClassicalForces M u A
  | w, .box x A => ∀ u, M.rel x w u → ClassicalForces M u A

/-- Classical Kripke satisfaction respects De Morgan negation. -/
@[simp] theorem classicalForces_neg {W P α : Type*} (M : ClassicalModel W P α) (w : W)
    (A : ClassicalFormula P α) : ClassicalForces M w A.neg ↔ ¬ ClassicalForces M w A := by
  induction A generalizing w with
  | posAtom _ => rfl | negAtom _ => simp [ClassicalFormula.neg, ClassicalForces]
  | or _ _ h₁ h₂ => simp [ClassicalFormula.neg, ClassicalForces, h₁, h₂, not_or]
  | and _ _ h₁ h₂ => simp only [ClassicalFormula.neg, ClassicalForces, h₁, h₂]; tauto
  | dia _ _ h => simp only [ClassicalFormula.neg, ClassicalForces, h, not_exists, not_and]
  | box _ _ h => simp only [ClassicalFormula.neg, ClassicalForces, h, not_forall]; tauto

/-- Classical Kripke satisfaction interprets defined implication materially. -/
@[simp] theorem classicalForces_imp {W P α : Type*} (M : ClassicalModel W P α) (w : W)
    (A B : ClassicalFormula P α) :
    ClassicalForces M w (A.imp B) ↔ (ClassicalForces M w A → ClassicalForces M w B) := by
  simp [ClassicalFormula.imp, ClassicalForces, imp_iff_not_or]

/-- Classical Kripke satisfaction of an iterated diamond matches string accessibility. -/
@[simp] theorem classicalForces_diaStr_iff {W P α : Type*} (M : ClassicalModel W P α) (w : W)
    (s : List (ModalChar α)) (A : ClassicalFormula P α) :
    ClassicalForces M w (ClassicalFormula.diaStr s A) ↔
      ∃ u, M.relStr s w u ∧ ClassicalForces M u A := by
  induction s generalizing w with
  | nil => simp [ClassicalFormula.diaStr, ClassicalModel.relStr]
  | cons x s ih =>
    simp only [ClassicalFormula.diaStr, ClassicalForces, ih, ClassicalModel.relStr]
    exact ⟨fun ⟨v, h1, u, h2, h3⟩ => ⟨u, ⟨v, h1, h2⟩, h3⟩,
      fun ⟨u, ⟨v, h1, h2⟩, h3⟩ => ⟨v, h1, u, h2, h3⟩⟩

/-- Classical first-order frame condition associated with an extension axiom schema. -/
def AxiomSchema.ClassicalFrameCond {W P α : Type*} (M : ClassicalModel W P α) :
    AxiomSchema α → Prop
  | .ser x => ∀ w, ∃ u, M.rel x w u | .ipa s x => ∀ w u, M.relStr s w u → M.rel x w u

/-- A classical $(\Sigma, \mathcal{A})$-model satisfies every frame condition in $\mathcal{A}$. -/
def IsClassicalExtModel {W P α : Type*} (𝒜 : Set (AxiomSchema α))
    (M : ClassicalModel W P α) : Prop :=
  ∀ ax ∈ 𝒜, ax.ClassicalFrameCond M

/-- Semantic soundness of grammar derivations on classical $(\Sigma, \mathcal{A})$-models. -/
theorem relStr_of_grammarDerives_classical {W P α : Type*} {M : ClassicalModel W P α}
    {𝒜 : Set (AxiomSchema α)} (hM : IsClassicalExtModel 𝒜 M)
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) {w u : W}
    (hrel : M.relStr t w u) : M.relStr s w u := by
  induction h generalizing w u with
  | refl => exact hrel
  | tail _ hstep ih =>
    apply ih; rcases hstep with ⟨s', t', x, r, hrule, rfl, rfl⟩
    rcases (M.relStr_append (s' ++ r) t' w u).mp hrel with ⟨v₂, h₁, h₂⟩
    rcases (M.relStr_append s' r w v₂).mp h₁ with ⟨v₁, hs', hr⟩
    have hx : M.rel x v₁ v₂ := hrule.elim (fun ha => hM (.ipa r x) ha v₁ v₂ hr) fun hb =>
      (M.f3 x v₁ v₂).mpr (hM (.ipa (strConv r) x.conv) hb v₂ v₁ ((M.relStr_f3 r v₁ v₂).mp hr))
    exact (M.relStr_append (s' ++ [x]) t' w u).mpr
      ⟨v₂, (M.relStr_append s' [x] w v₂).mpr ⟨v₁, hs', ⟨v₂, hx, rfl⟩⟩, h₂⟩

/-- Global truth of a classical formula in a classical Kripke model. -/
def ClassicalGloballyTrue {W P α : Type*} (M : ClassicalModel W P α)
    (A : ClassicalFormula P α) : Prop :=
  ∀ w : W, ClassicalForces M w A

/-- Classical $(\Sigma, \mathcal{A})$-validity across all classical $(\Sigma, \mathcal{A})$-models
at the canonical universe level. -/
def ClassicalValid {P : Type u} {α : Type v} (𝒜 : Set (AxiomSchema α))
    (A : ClassicalFormula P α) : Prop :=
  ∀ (W : Type (max u v)) (M : ClassicalModel W P α),
    IsClassicalExtModel 𝒜 M → ClassicalGloballyTrue M A

/-- Soundness of $\mathsf{K_m}(\Sigma, \mathcal{A})$ with respect to classical Kripke
$(\Sigma, \mathcal{A})$-models. -/
theorem kmThm_sound {W P α : Type*} {𝒜 : Set (AxiomSchema α)} {A : ClassicalFormula P α}
    (h : KmThm 𝒜 A) (M : ClassicalModel W P α) (hM : IsClassicalExtModel 𝒜 M) :
    ClassicalGloballyTrue M A := by
  induction h with
  | axK _ _ | axS _ _ _ | axContra _ _ => intro w; simp; tauto
  | axA1 _ _ _ =>
    intro w; simp only [classicalForces_imp, ClassicalForces]
    exact fun h1 h2 u hu => h1 u hu (h2 u hu)
  | axA2 x _ =>
    intro w; simp only [classicalForces_imp, ClassicalForces]
    exact fun hA u hu => ⟨w, (M.f3 x w u).mp hu, hA⟩
  | @axExt ax hax _ =>
    cases ax with
    | ser x =>
      intro w; simp only [AxiomSchema.instantiateClassical, classicalForces_imp, ClassicalForces]
      intro hb; rcases hM (.ser x) hax w with ⟨u, hu⟩; exact ⟨u, hu, hb u hu⟩
    | ipa s x =>
      intro w; simp only [AxiomSchema.instantiateClassical, classicalForces_imp,
        classicalForces_diaStr_iff, ClassicalForces]
      rintro ⟨u, hsu, hu⟩; exact ⟨u, hM (.ipa s x) hax w u hsu, hu⟩
  | mp _ _ ih₁ ih₂ => intro w; exact (classicalForces_imp M w _ _).mp (ih₂ w) (ih₁ w)
  | nec _ _ ih => intro w u _; exact ih u

/-! ### Classical Refined Labeled Calculus $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ -/

/-- A classical labeled formula $w : A$ pairing a label $w$ with $A$. -/
structure ClassicalLabeledFormula (L P α : Type*) where
  /-- World label $w \in \mathrm{Lab}$. -/
  label : L
  /-- Classical formula $A \in \mathcal{L}^\mathrm{C}(\Sigma)$. -/
  form : ClassicalFormula P α
  deriving DecidableEq, Repr

/-- Apply a label renaming $f : L \to L'$ to a classical labeled formula. -/
def ClassicalLabeledFormula.mapLabel {L L' P α : Type*} (f : L → L')
    (lf : ClassicalLabeledFormula L P α) : ClassicalLabeledFormula L' P α :=
  ⟨f lf.label, lf.form⟩

/-- Negate the formula inside a classical labeled formula: $\neg(w : A) := w : \neg A$. -/
def ClassicalLabeledFormula.neg {L P α : Type*}
    (lf : ClassicalLabeledFormula L P α) : ClassicalLabeledFormula L P α :=
  ⟨lf.label, lf.form.neg⟩

/-- One-sided classical labeled sequent $\mathcal{R} \vdash \Gamma$. -/
structure ClassicalSequent (L P α : Type*) where
  /-- Multiset $\mathcal{R}$ of relational atoms. -/
  rels : Multiset (RelAtom L α)
  /-- Multiset $\Gamma$ of classical labeled formulas. -/
  ctx : Multiset (ClassicalLabeledFormula L P α)

/-- Apply a label renaming $f : L \to L'$ across a classical labeled sequent. -/
def ClassicalSequent.mapLabel {L L' P α : Type*} (f : L → L')
    (Λ : ClassicalSequent L P α) : ClassicalSequent L' P α :=
  ⟨Λ.rels.map (RelAtom.mapLabel f), Λ.ctx.map (ClassicalLabeledFormula.mapLabel f)⟩

/-- Set of labels occurring in a multiset of classical labeled formulas. -/
def labelsClassicalCtx {L P α : Type*} (Γ : Multiset (ClassicalLabeledFormula L P α)) : Set L :=
  {z | ∃ lf ∈ Γ, z = lf.label}

/-- Set of labels occurring in a classical labeled sequent. -/
def ClassicalSequent.labels {L P α : Type*} (Λ : ClassicalSequent L P α) : Set L :=
  labelsRel Λ.rels ∪ labelsClassicalCtx Λ.ctx

/-- The set of labels occurring in a classical labeled sequent is finite. -/
theorem ClassicalSequent.labels_finite {L P α : Type*} (Λ : ClassicalSequent L P α) :
    Λ.labels.Finite := by
  refine (labelsRel_finite Λ.rels).union ?_
  induction Λ.ctx using Multiset.induction_on with
  | empty => convert Set.finite_empty; ext z; simp [labelsClassicalCtx]
  | cons lf Γ ih =>
    have : labelsClassicalCtx (lf ::ₘ Γ) = {lf.label} ∪ labelsClassicalCtx Γ := by
      ext z; simp [labelsClassicalCtx]
    rw [this]; exact (Set.finite_singleton _).union ih

/-- Height-indexed derivability in $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
inductive CCalcDerivAt {L P α : Type*} (𝒜 : Set (AxiomSchema α)) :
    ℕ → ClassicalSequent L P α → Prop
  | id (R : Multiset (RelAtom L α)) (Γ : Multiset (ClassicalLabeledFormula L P α))
      (w : L) (p : P) : CCalcDerivAt 𝒜 0 ⟨R, ⟨w, .posAtom p⟩ ::ₘ ⟨w, .negAtom p⟩ ::ₘ Γ⟩
  | orR {h R Γ w A B} : CCalcDerivAt 𝒜 h ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ⟩ →
      CCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.or B⟩ ::ₘ Γ⟩
  | andR {h₁ h₂ R Γ w A B} : CCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A⟩ ::ₘ Γ⟩ →
      CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ Γ⟩ →
      CCalcDerivAt 𝒜 (max h₁ h₂ + 1) ⟨R, ⟨w, A.and B⟩ ::ₘ Γ⟩
  | boxR {h R Γ w u x A}
      (hfresh : u ∉ (ClassicalSequent.mk R (⟨w, A.box x⟩ ::ₘ Γ)).labels) :
      CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ Γ⟩ →
      CCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.box x⟩ ::ₘ Γ⟩
  | serD {h R Γ w u x} (hser : AxiomSchema.ser x ∈ 𝒜)
      (hfresh : u ∉ (ClassicalSequent.mk R Γ).labels) (hne : u ≠ w) :
      CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R, Γ⟩ → CCalcDerivAt 𝒜 (h + 1) ⟨R, Γ⟩
  | diaR {h R Γ w u x A} (hpath : HasPropPath 𝒜 R x w u) :
      CCalcDerivAt 𝒜 h ⟨R, ⟨w, A.dia x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ⟩ →
      CCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w, A.dia x⟩ ::ₘ Γ⟩

/-- Derivability in $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ with height at most $h$. -/
def CCalcDerivLe {L P α : Type*} (𝒜 : Set (AxiomSchema α)) (h : ℕ)
    (Λ : ClassicalSequent L P α) : Prop :=
  ∃ h' ≤ h, CCalcDerivAt 𝒜 h' Λ

/-- Derivability in $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
def CCalcDeriv {L P α : Type*} (𝒜 : Set (AxiomSchema α)) (Λ : ClassicalSequent L P α) : Prop :=
  ∃ h, CCalcDerivAt 𝒜 h Λ

private theorem relStr_of_propPath {W L P α : Type*} (M : ClassicalModel W P α) (I : L → W)
    {R : Multiset (RelAtom L α)} (hR : ∀ r ∈ R, M.rel r.char (I r.src) (I r.tgt))
    {w u : L} (π : PropPath L α w u) (hIn : π.InGraph (propGraph R)) :
    M.relStr π.toStr (I w) (I u) := by
  induction π with
  | emp _ => rfl
  | step _ _ ih =>
    rcases hIn with ⟨⟨r, hrR, heq | heq⟩, hIn'⟩
    · cases heq; exact ⟨_, hR r hrR, ih hIn'⟩
    · cases heq; exact ⟨_, (M.f3 _ _ _).mp (hR r hrR), ih hIn'⟩

/-- Semantic soundness of $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ in classical Kripke
$(\Sigma, \mathcal{A})$-models. -/
theorem ccalcDeriv_sound {W L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (M : ClassicalModel W P α) (hM : IsClassicalExtModel 𝒜 M)
    {Λ : ClassicalSequent L P α} (hd : CCalcDeriv 𝒜 Λ) :
    ∀ I : L → W, (∀ r ∈ Λ.rels, M.rel r.char (I r.src) (I r.tgt)) →
      ∃ lf ∈ Λ.ctx, ClassicalForces M (I lf.label) lf.form := by
  classical
  have updRel : ∀ (I : L → W) (R : Multiset (RelAtom L α)) (w u : L) (x : ModalChar α) (v : W),
      u ∉ labelsRel R → u ≠ w → (∀ r ∈ R, M.rel r.char (I r.src) (I r.tgt)) → M.rel x (I w) v →
      ∀ r ∈ (⟨w, x, u⟩ ::ₘ R), M.rel r.char (Function.update I u v r.src)
        (Function.update I u v r.tgt) := fun I R w u x v hu hne hR hrel r hr => by
    rcases Multiset.mem_cons.mp hr with rfl | hrR
    · simpa [hne.symm] using hrel
    · have h1 : r.src ≠ u := fun h => hu ⟨r, hrR, Or.inl h.symm⟩
      have h2 : r.tgt ≠ u := fun h => hu ⟨r, hrR, Or.inr h.symm⟩
      simpa [h1, h2] using hR r hrR
  rcases hd with ⟨h, hd⟩; induction hd with
  | id _ _ w p =>
    intro I _; by_cases hp : p ∈ M.val (I w)
    · exact ⟨⟨w, .posAtom p⟩, by simp, hp⟩
    · exact ⟨⟨w, .negAtom p⟩, by simp, hp⟩
  | @orR _ _ _ w A B _ ih =>
    intro I hR; rcases ih I hR with ⟨lf, hm, hf⟩
    rcases Multiset.mem_cons.mp hm with rfl | hm
    · exact ⟨⟨w, A.or B⟩, by simp, Or.inl hf⟩
    · rcases Multiset.mem_cons.mp hm with rfl | hΓ
      · exact ⟨⟨w, A.or B⟩, by simp, Or.inr hf⟩
      · exact ⟨lf, Multiset.mem_cons_of_mem hΓ, hf⟩
  | @andR _ _ _ _ w A B _ _ ih₁ ih₂ =>
    intro I hR; rcases ih₁ I hR with ⟨lf₁, hm₁, hf₁⟩
    rcases Multiset.mem_cons.mp hm₁ with rfl | hΓ₁
    · rcases ih₂ I hR with ⟨lf₂, hm₂, hf₂⟩
      rcases Multiset.mem_cons.mp hm₂ with rfl | hΓ₂
      · exact ⟨⟨w, A.and B⟩, by simp, ⟨hf₁, hf₂⟩⟩
      · exact ⟨lf₂, Multiset.mem_cons_of_mem hΓ₂, hf₂⟩
    · exact ⟨lf₁, Multiset.mem_cons_of_mem hΓ₁, hf₁⟩
  | @boxR _ R Γ w u x A hfresh _ ih =>
    intro I hR; by_cases hbox : ∀ v, M.rel x (I w) v → ClassicalForces M v A
    · exact ⟨⟨w, A.box x⟩, by simp, hbox⟩
    · push Not at hbox; rcases hbox with ⟨v, hrel, hnotA⟩
      have huw : u ≠ w := fun heq => hfresh (Or.inr ⟨⟨w, A.box x⟩, by simp, heq⟩)
      rcases ih (Function.update I u v)
        (updRel I R w u x v (fun h => hfresh (Or.inl h)) huw hR hrel) with ⟨lf, hm, hf⟩
      rcases Multiset.mem_cons.mp hm with rfl | hΓ
      · exact False.elim (hnotA (by simpa using hf))
      · have hnl : lf.label ≠ u := fun h =>
          hfresh (Or.inr ⟨lf, Multiset.mem_cons_of_mem hΓ, h.symm⟩)
        exact ⟨lf, Multiset.mem_cons_of_mem hΓ, by simpa [hnl] using hf⟩
  | @serD _ R Γ w u x hser hfresh hne _ ih =>
    intro I hR; rcases hM (.ser x) hser (I w) with ⟨v, hrel⟩
    rcases ih (Function.update I u v)
      (updRel I R w u x v (fun h => hfresh (Or.inl h)) hne hR hrel) with ⟨lf, hm, hf⟩
    have hnl : lf.label ≠ u := fun h => hfresh (Or.inr ⟨lf, hm, h.symm⟩)
    exact ⟨lf, hm, by simpa [hnl] using hf⟩
  | @diaR _ _ _ w u x A hpath _ ih =>
    intro I hR; rcases ih I hR with ⟨lf, hm, hf⟩
    rcases Multiset.mem_cons.mp hm with rfl | hm
    · exact ⟨⟨w, A.dia x⟩, by simp, hf⟩
    · rcases Multiset.mem_cons.mp hm with rfl | hΓ
      · rcases hpath with ⟨π, hIn, hLang⟩
        rcases relStr_of_grammarDerives_classical hM hLang
          (relStr_of_propPath M I hR π hIn) with ⟨_, hx, rfl⟩
        exact ⟨⟨w, A.dia x⟩, by simp, ⟨I u, hx, hf⟩⟩
      · exact ⟨lf, Multiset.mem_cons_of_mem hΓ, hf⟩

/-! ### Weakening, Generalized Identity, and Double-Negation Translation -/

private def PropPath.mapLabel {L L' α : Type*} (f : L → L') :
    ∀ {w u : L}, PropPath L α w u → PropPath L' α (f w) (f u)
  | _, _, .emp w => .emp (f w) | _, _, .step x π => .step x (π.mapLabel f)

private theorem hasPropPath_mapLabel {L L' α : Type*} {𝒜 : Set (AxiomSchema α)}
    (f : L → L') {R : Multiset (RelAtom L α)} {x : ModalChar α} {w u : L}
    (h : HasPropPath 𝒜 R x w u) : HasPropPath 𝒜 (R.map (RelAtom.mapLabel f)) x (f w) (f u) := by
  have hstr : ∀ {a b : L} (π : PropPath L α a b), (π.mapLabel f).toStr = π.toStr := by
    intro a b π; induction π with | emp _ => rfl | step _ _ ih => simp [PropPath.mapLabel, ih]
  rcases h with ⟨π, hIn, hLang⟩; refine ⟨π.mapLabel f, ?_, by rw [hstr]; exact hLang⟩
  clear hLang; induction π with
  | emp _ => trivial
  | step _ _ ih =>
    refine ⟨?_, ih hIn.2⟩; rcases hIn.1 with ⟨r, hrR, heq | heq⟩
    · cases heq; exact ⟨r.mapLabel f, Multiset.mem_map_of_mem _ hrR, Or.inl rfl⟩
    · cases heq; exact ⟨r.mapLabel f, Multiset.mem_map_of_mem _ hrR, Or.inr rfl⟩

/-- Propagation paths are preserved when enlarging the multiset of relational atoms. -/
theorem hasPropPath_mono {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R R' : Multiset (RelAtom L α)} (hsub : ∀ r ∈ R, r ∈ R')
    {x : ModalChar α} {w u : L} (h : HasPropPath 𝒜 R x w u) : HasPropPath 𝒜 R' x w u := by
  rcases h with ⟨π, hIn, hLang⟩; refine ⟨π, ?_, hLang⟩
  clear hLang; induction π with
  | emp _ => trivial
  | step _ _ ih => rcases hIn with ⟨⟨r, hrR, he⟩, hIn'⟩; exact ⟨⟨r, hsub r hrR, he⟩, ih hIn'⟩

/-- Height-preserving label substitution and weakening in $\mathbf{L}^\mathrm{C}_\Sigma$. -/
theorem ccalc_mapLabel_and_wk {L L' P α : Type*} [Infinite L'] {𝒜 : Set (AxiomSchema α)} :
    ∀ h {Λ : ClassicalSequent L P α} (f : L → L')
      (R' : Multiset (RelAtom L' α)) (Δ : Multiset (ClassicalLabeledFormula L' P α)),
      CCalcDerivAt 𝒜 h Λ →
      CCalcDerivLe 𝒜 h ⟨R' + Λ.rels.map (RelAtom.mapLabel f),
        Δ + Λ.ctx.map (ClassicalLabeledFormula.mapLabel f)⟩ := by
  classical
  have mapRelMk : ∀ (g : L → L') (s : L) (x : ModalChar α) (t : L),
      RelAtom.mapLabel g ⟨s, x, t⟩ = ⟨g s, x, g t⟩ := fun _ _ _ _ => rfl
  have updSkip : ∀ (f : L → L') (u : L) (v : L') (R : Multiset (RelAtom L α))
      (Γ : Multiset (ClassicalLabeledFormula L P α)), u ∉ labelsRel R → u ∉ labelsClassicalCtx Γ →
      R.map (RelAtom.mapLabel (Function.update f u v)) = R.map (RelAtom.mapLabel f) ∧
        Γ.map (ClassicalLabeledFormula.mapLabel (Function.update f u v)) =
          Γ.map (ClassicalLabeledFormula.mapLabel f) := fun f u v R Γ huR huΓ =>
    ⟨Multiset.map_congr rfl fun r hr => by
      have h1 : r.src ≠ u := fun h => huR ⟨r, hr, Or.inl h.symm⟩
      have h2 : r.tgt ≠ u := fun h => huR ⟨r, hr, Or.inr h.symm⟩
      cases r; simp [mapRelMk, h1, h2],
     Multiset.map_congr rfl fun lf hlf => by
      have h1 : lf.label ≠ u := fun h => huΓ ⟨lf, hlf, h.symm⟩
      simp [ClassicalLabeledFormula.mapLabel, h1]⟩
  intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro Λ f R' Δ hd; cases hd with
    | id R Γ w p =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel, Multiset.add_cons,
        Multiset.cons_swap] using CCalcDerivAt.id (𝒜 := 𝒜) (R' + R.map (RelAtom.mapLabel f))
          (Δ + Γ.map (ClassicalLabeledFormula.mapLabel f)) (f w) p
    | @orR h₀ _ _ _ _ _ hd₀ =>
      rcases ih h₀ (Nat.lt_succ_self _) f R' Δ hd₀ with ⟨h', hh', d'⟩
      refine ⟨h' + 1, Nat.succ_le_succ hh', ?_⟩
      simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel, Multiset.add_cons] using
        CCalcDerivAt.orR (by simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel,
          Multiset.add_cons, Multiset.cons_swap] using d')
    | @andR h₁ h₂ _ _ _ _ _ hd₁ hd₂ =>
      rcases ih h₁ (Nat.lt_succ_of_le (le_max_left _ _)) f R' Δ hd₁ with ⟨a, ha, da⟩
      rcases ih h₂ (Nat.lt_succ_of_le (le_max_right _ _)) f R' Δ hd₂ with ⟨b, hb, db⟩
      refine ⟨max a b + 1, Nat.succ_le_succ (max_le_max ha hb), ?_⟩
      simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel, Multiset.add_cons] using
        CCalcDerivAt.andR (by simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel,
          Multiset.add_cons] using da) (by simpa [Multiset.map_cons,
            ClassicalLabeledFormula.mapLabel, Multiset.add_cons] using db)
    | @boxR h₀ R Γ w u x A hfresh hd₀ =>
      let concl : ClassicalSequent L' P α := ⟨R' + R.map (RelAtom.mapLabel f),
        ⟨f w, A.box x⟩ ::ₘ (Δ + Γ.map (ClassicalLabeledFormula.mapLabel f))⟩
      rcases Infinite.exists_notMem_finset concl.labels_finite.toFinset with ⟨v, hv⟩
      have heqs := updSkip f u v R Γ (fun h => hfresh (Or.inl h))
        (fun ⟨lf, hlf, h⟩ => hfresh (Or.inr ⟨lf, Multiset.mem_cons_of_mem hlf, h⟩))
      have hwu : w ≠ u := fun h => hfresh (Or.inr ⟨⟨w, A.box x⟩, by simp, h.symm⟩)
      rcases ih h₀ (Nat.lt_succ_self _) (Function.update f u v) R' Δ hd₀ with ⟨h', hh', d'⟩
      rw [Multiset.map_cons, heqs.1, Multiset.map_cons, heqs.2] at d'
      refine ⟨h' + 1, Nat.succ_le_succ hh', ?_⟩
      simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel, Multiset.add_cons] using
        CCalcDerivAt.boxR (by simpa using hv) (by simpa [mapRelMk,
          ClassicalLabeledFormula.mapLabel, Multiset.add_cons, hwu] using d')
    | @serD h₀ R Γ w u x hser hfresh hne hd₀ =>
      let concl : ClassicalSequent L' P α :=
        ⟨R' + R.map (RelAtom.mapLabel f), Δ + Γ.map (ClassicalLabeledFormula.mapLabel f)⟩
      rcases Infinite.exists_notMem_finset (concl.labels_finite.insert (f w)).toFinset with ⟨v, hv⟩
      have hv' : v ∉ insert (f w) concl.labels := by simpa using hv
      have heqs := updSkip f u v R Γ (fun h => hfresh (Or.inl h)) (fun h => hfresh (Or.inr h))
      rcases ih h₀ (Nat.lt_succ_self _) (Function.update f u v) R' Δ hd₀ with ⟨h', hh', d'⟩
      rw [Multiset.map_cons, heqs.1, heqs.2] at d'
      exact ⟨h' + 1, Nat.succ_le_succ hh', CCalcDerivAt.serD hser
        (fun h => hv' (Set.mem_insert_of_mem _ h))
        (fun h => hv' (Set.mem_insert_iff.mpr (Or.inl h)))
        (by simpa [mapRelMk, Multiset.add_cons, hne.symm] using d')⟩
    | @diaR h₀ _ _ _ _ _ _ hpath hd₀ =>
      rcases ih h₀ (Nat.lt_succ_self _) f R' Δ hd₀ with ⟨h', hh', d'⟩
      refine ⟨h' + 1, Nat.succ_le_succ hh', ?_⟩
      simpa [Multiset.map_cons, ClassicalLabeledFormula.mapLabel, Multiset.add_cons] using
        CCalcDerivAt.diaR (hasPropPath_mono (fun _ hr => Multiset.mem_add.mpr (Or.inr hr))
          (hasPropPath_mapLabel f hpath)) (by simpa [Multiset.map_cons,
            ClassicalLabeledFormula.mapLabel, Multiset.add_cons, Multiset.cons_swap] using d')

/-- Monotonicity of $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$ derivability under multiset
inclusion of relational atoms and labeled formulas. -/
theorem ccalc_of_le {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R R' : Multiset (RelAtom L α)} {Γ Γ' : Multiset (ClassicalLabeledFormula L P α)}
    (hR : R ≤ R') (hΓ : Γ ≤ Γ') (hd : CCalcDeriv 𝒜 ⟨R, Γ⟩) : CCalcDeriv 𝒜 ⟨R', Γ'⟩ := by
  rcases hd with ⟨h, hd⟩; rcases Multiset.le_iff_exists_add.mp hR with ⟨R₁, rfl⟩
  rcases Multiset.le_iff_exists_add.mp hΓ with ⟨Γ₁, rfl⟩
  have h1 : RelAtom.mapLabel (L := L) (α := α) id = id := by ext r; cases r; rfl
  have h2 : ClassicalLabeledFormula.mapLabel (L := L) (P := P) (α := α) id = id := by
    ext l; cases l; rfl
  rcases ccalc_mapLabel_and_wk h id R₁ Γ₁ hd with ⟨h', _, hd'⟩
  exact ⟨h', by simpa [h1, h2, add_comm] using hd'⟩

/-- Admissibility of right weakening $(\mathrm{wk}_r)$ in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalc_wkR {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (ClassicalLabeledFormula L P α)}
    (w : L) (A : ClassicalFormula P α) (hd : CCalcDeriv 𝒜 ⟨R, Γ⟩) :
    CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ⟩ :=
  ccalc_of_le le_rfl (Multiset.le_cons_self _ _) hd

/-- Generalized identity $\mathcal{R} \vdash \Gamma, w : A, w : \neg A$ in
$\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$. -/
theorem ccalc_gen_id {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (R : Multiset (RelAtom L α)) (Γ : Multiset (ClassicalLabeledFormula L P α))
    (w : L) (A : ClassicalFormula P α) :
    CCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ ⟨w, A.neg⟩ ::ₘ Γ⟩ := by
  induction A generalizing R Γ w with
  | posAtom p => exact ⟨0, .id R Γ w p⟩
  | negAtom p =>
    exact ⟨0, by simpa [ClassicalFormula.neg, Multiset.cons_swap] using CCalcDerivAt.id R Γ w p⟩
  | or A B ihA ihB =>
    rcases ihA R (⟨w, B⟩ ::ₘ Γ) w with ⟨h₁, d₁⟩; rcases ihB R (⟨w, A⟩ ::ₘ Γ) w with ⟨h₂, d₂⟩
    have d₁' : CCalcDerivAt 𝒜 (h₁ + 1) ⟨R, ⟨w, A.neg⟩ ::ₘ ⟨w, A.or B⟩ ::ₘ Γ⟩ := by
      have h' : CCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ ⟨w, A.neg⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using d₁
      simpa [Multiset.cons_swap] using CCalcDerivAt.orR h'
    have d₂' : CCalcDerivAt 𝒜 (h₂ + 1) ⟨R, ⟨w, B.neg⟩ ::ₘ ⟨w, A.or B⟩ ::ₘ Γ⟩ := by
      have h' : CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, A⟩ ::ₘ ⟨w, B⟩ ::ₘ ⟨w, B.neg⟩ ::ₘ Γ⟩ := by
        have h1 : CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B⟩ ::ₘ ⟨w, A⟩ ::ₘ ⟨w, B.neg⟩ ::ₘ Γ⟩ := by
          simpa [Multiset.cons_swap] using d₂
        simpa [Multiset.cons_swap] using h1
      simpa [Multiset.cons_swap] using CCalcDerivAt.orR h'
    exact ⟨max (h₁ + 1) (h₂ + 1) + 1, by
      simpa [ClassicalFormula.neg, Multiset.cons_swap] using CCalcDerivAt.andR d₁' d₂'⟩
  | and A B ihA ihB =>
    rcases ihA R (⟨w, B.neg⟩ ::ₘ Γ) w with ⟨h₁, d₁⟩; rcases ihB R (⟨w, A.neg⟩ ::ₘ Γ) w with ⟨h₂, d₂⟩
    have d₁' : CCalcDerivAt 𝒜 (h₁ + 1) ⟨R, ⟨w, A⟩ ::ₘ ⟨w, A.neg.or B.neg⟩ ::ₘ Γ⟩ := by
      have h' : CCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A.neg⟩ ::ₘ ⟨w, B.neg⟩ ::ₘ ⟨w, A⟩ ::ₘ Γ⟩ := by
        have h1 : CCalcDerivAt 𝒜 h₁ ⟨R, ⟨w, A.neg⟩ ::ₘ ⟨w, A⟩ ::ₘ ⟨w, B.neg⟩ ::ₘ Γ⟩ := by
          simpa [Multiset.cons_swap] using d₁
        simpa [Multiset.cons_swap] using h1
      simpa [Multiset.cons_swap] using CCalcDerivAt.orR h'
    have d₂' : CCalcDerivAt 𝒜 (h₂ + 1) ⟨R, ⟨w, B⟩ ::ₘ ⟨w, A.neg.or B.neg⟩ ::ₘ Γ⟩ := by
      have h' : CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, A.neg⟩ ::ₘ ⟨w, B.neg⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ⟩ := by
        have h1 : CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B.neg⟩ ::ₘ ⟨w, A.neg⟩ ::ₘ ⟨w, B⟩ ::ₘ Γ⟩ := by
          have h0 : CCalcDerivAt 𝒜 h₂ ⟨R, ⟨w, B.neg⟩ ::ₘ ⟨w, B⟩ ::ₘ ⟨w, A.neg⟩ ::ₘ Γ⟩ := by
            simpa [Multiset.cons_swap] using d₂
          simpa [Multiset.cons_swap] using h0
        simpa [Multiset.cons_swap] using h1
      simpa [Multiset.cons_swap] using CCalcDerivAt.orR h'
    exact ⟨max (h₁ + 1) (h₂ + 1) + 1, by
      simpa [ClassicalFormula.neg] using CCalcDerivAt.andR d₁' d₂'⟩
  | dia x A ih =>
    let S : ClassicalSequent L P α := ⟨R, ⟨w, A.neg.box x⟩ ::ₘ ⟨w, A.dia x⟩ ::ₘ Γ⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    rcases ih (⟨w, x, u⟩ ::ₘ R) (⟨w, A.dia x⟩ ::ₘ Γ) u with ⟨h, d⟩
    have d1 : CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R,
        ⟨w, A.dia x⟩ ::ₘ ⟨u, A⟩ ::ₘ ⟨u, A.neg⟩ ::ₘ Γ⟩ := by
      have h1 : CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R,
          ⟨u, A⟩ ::ₘ ⟨w, A.dia x⟩ ::ₘ ⟨u, A.neg⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using d
      simpa [Multiset.cons_swap] using h1
    have d2 : CCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A.neg⟩ ::ₘ ⟨w, A.dia x⟩ ::ₘ Γ⟩ := by
      simpa [Multiset.cons_swap] using
        CCalcDerivAt.diaR (hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)) d1
    exact ⟨h + 2, by
      simpa [ClassicalFormula.neg, Multiset.cons_swap] using
        CCalcDerivAt.boxR (by simpa using hu) d2⟩
  | box x A ih =>
    let S : ClassicalSequent L P α := ⟨R, ⟨w, A.box x⟩ ::ₘ ⟨w, A.neg.dia x⟩ ::ₘ Γ⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    rcases ih (⟨w, x, u⟩ ::ₘ R) (⟨w, A.neg.dia x⟩ ::ₘ Γ) u with ⟨h, d⟩
    have d1 : CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R,
        ⟨w, A.neg.dia x⟩ ::ₘ ⟨u, A.neg⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ⟩ := by
      have h1 : CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R,
          ⟨u, A.neg⟩ ::ₘ ⟨w, A.neg.dia x⟩ ::ₘ ⟨u, A⟩ ::ₘ Γ⟩ := by
        have h0 : CCalcDerivAt 𝒜 h ⟨⟨w, x, u⟩ ::ₘ R,
            ⟨u, A.neg⟩ ::ₘ ⟨u, A⟩ ::ₘ ⟨w, A.neg.dia x⟩ ::ₘ Γ⟩ := by
          simpa [Multiset.cons_swap] using d
        simpa [Multiset.cons_swap] using h0
      simpa [Multiset.cons_swap] using h1
    have d2 : CCalcDerivAt 𝒜 (h + 1) ⟨⟨w, x, u⟩ ::ₘ R, ⟨u, A⟩ ::ₘ ⟨w, A.neg.dia x⟩ ::ₘ Γ⟩ := by
      simpa [Multiset.cons_swap] using
        CCalcDerivAt.diaR (hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)) d1
    exact ⟨h + 2, by simpa [ClassicalFormula.neg] using CCalcDerivAt.boxR (by simpa using hu) d2⟩

/-! ### Modal Double-Negation Translation -/

/-- Modal double-negation translation $A^{\mathrm{N}}$ on intuitionistic formulas
$\mathcal{L}(\Sigma)$. -/
def Formula.ddn {P α : Type*} : Formula P α → Formula P α
  | .atom p => (Formula.atom p).neg.neg | .bot => Formula.bot.neg.neg
  | .or A B => (A.ddn.neg.and B.ddn.neg).neg | .and A B => A.ddn.and B.ddn
  | .imp A B => A.ddn.imp B.ddn | .dia x A => (A.ddn.neg.box x).neg | .box x A => A.ddn.box x

/-- Modal double-negation translation $A^{\mathrm{N}}$ from classical NNF formulas
$\mathcal{L}^\mathrm{C}(\Sigma)$ into intuitionistic formulas $\mathcal{L}(\Sigma)$. -/
def ClassicalFormula.ddn {P α : Type*} : ClassicalFormula P α → Formula P α
  | .posAtom p => (Formula.atom p).neg.neg | .negAtom p => (Formula.atom p).neg.neg.neg
  | .or A B => (A.ddn.neg.and B.ddn.neg).neg | .and A B => A.ddn.and B.ddn
  | .dia x A => (A.ddn.neg.box x).neg | .box x A => A.ddn.box x

/-- Classical-language rendering of $A^{\mathrm{N}}$ in $\mathcal{L}^\mathrm{C}(\Sigma)$
with $\bot := p_0 \land \neg p_0$. -/
def ClassicalFormula.ddnClassical {P α : Type*} (p₀ : P) (A : ClassicalFormula P α) :
    ClassicalFormula P α :=
  A.ddn.toClassical p₀

/-- In $\mathbf{L}^\mathrm{C}_\Sigma(\mathcal{A})$, the sequent
$\vdash w : \neg A^{\mathrm{N}}, w : A$ is derivable for every $A$. -/
theorem ccalcDeriv_neg_ddnClassical {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    (p₀ : P) (w : L) (A : ClassicalFormula P α) :
    CCalcDeriv 𝒜 ⟨0, {⟨w, (A.ddnClassical p₀).neg⟩, ⟨w, A⟩}⟩ := by
  have botId : ∀ (R : Multiset (RelAtom L α)) (Γ : Multiset (ClassicalLabeledFormula L P α))
      (z : L), CCalcDeriv 𝒜 ⟨R, ⟨z, (ClassicalFormula.bot p₀).neg⟩ ::ₘ Γ⟩ := fun R Γ z =>
    ⟨1, .orR (by simpa [ClassicalFormula.bot, ClassicalFormula.neg, Multiset.cons_swap] using
      CCalcDerivAt.id R Γ z p₀)⟩
  have dOr : ∀ {R : Multiset (RelAtom L α)} {Γ : Multiset (ClassicalLabeledFormula L P α)}
      {z : L} {B C : ClassicalFormula P α},
      CCalcDeriv 𝒜 ⟨R, ⟨z, B⟩ ::ₘ ⟨z, C⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, ⟨z, B.or C⟩ ::ₘ Γ⟩ :=
    fun ⟨k, dk⟩ => ⟨k + 1, .orR dk⟩
  have dAnd : ∀ {R : Multiset (RelAtom L α)} {Γ : Multiset (ClassicalLabeledFormula L P α)}
      {z : L} {B C : ClassicalFormula P α},
      CCalcDeriv 𝒜 ⟨R, ⟨z, B⟩ ::ₘ Γ⟩ → CCalcDeriv 𝒜 ⟨R, ⟨z, C⟩ ::ₘ Γ⟩ →
      CCalcDeriv 𝒜 ⟨R, ⟨z, B.and C⟩ ::ₘ Γ⟩ := fun ⟨a, da⟩ ⟨b, db⟩ => ⟨max a b + 1, .andR da db⟩
  have dNeg : ∀ {R : Multiset (RelAtom L α)} {Γ : Multiset (ClassicalLabeledFormula L P α)}
      {z : L} {B : Formula P α},
      CCalcDeriv 𝒜 ⟨R, ⟨z, (B.toClassical p₀).neg⟩ ::ₘ Γ⟩ →
      CCalcDeriv 𝒜 ⟨R, ⟨z, B.neg.toClassical p₀⟩ ::ₘ Γ⟩ := fun {R Γ z B} hd => by
    change CCalcDeriv 𝒜 ⟨R, ⟨z, (B.toClassical p₀).neg.or (ClassicalFormula.bot p₀)⟩ ::ₘ Γ⟩
    exact dOr (by simpa [Multiset.cons_swap] using ccalc_wkR z (ClassicalFormula.bot p₀) hd)
  have dNegNegNeg : ∀ {R : Multiset (RelAtom L α)} {Γ : Multiset (ClassicalLabeledFormula L P α)}
      {z : L} {B : Formula P α},
      CCalcDeriv 𝒜 ⟨R, ⟨z, (B.toClassical p₀).neg⟩ ::ₘ Γ⟩ →
      CCalcDeriv 𝒜 ⟨R, ⟨z, (B.neg.neg.toClassical p₀).neg⟩ ::ₘ Γ⟩ := fun {R Γ z B} hd => by
    change CCalcDeriv 𝒜 ⟨R, ⟨z, (B.neg.toClassical p₀).neg.neg.and
      (ClassicalFormula.bot p₀).neg⟩ ::ₘ Γ⟩
    exact dAnd (by simpa using dNeg hd) (botId R Γ z)
  suffices aux : ∀ (A : ClassicalFormula P α) (R : Multiset (RelAtom L α))
      (Γ : Multiset (ClassicalLabeledFormula L P α)) (z : L),
      CCalcDeriv 𝒜 ⟨R, ⟨z, (A.ddnClassical p₀).neg⟩ ::ₘ ⟨z, A⟩ ::ₘ Γ⟩ by
    simpa [Multiset.insert_eq_cons] using aux A 0 0 w
  intro A; induction A with
  | posAtom p =>
    intro R Γ z; exact dNegNegNeg (B := .atom p) ⟨0, by simpa [Formula.toClassical,
      ClassicalFormula.neg, Multiset.cons_swap] using CCalcDerivAt.id R Γ z p⟩
  | negAtom p =>
    intro R Γ z
    have h1 : CCalcDeriv 𝒜 ⟨R, ⟨z, ((Formula.atom p).neg.toClassical p₀).neg⟩ ::ₘ
        ⟨z, .negAtom p⟩ ::ₘ Γ⟩ := by
      change CCalcDeriv 𝒜 ⟨R, ⟨z, ((ClassicalFormula.posAtom p).neg.neg).and
        (ClassicalFormula.bot p₀).neg⟩ ::ₘ ⟨z, .negAtom p⟩ ::ₘ Γ⟩
      exact dAnd ⟨0, by simpa [ClassicalFormula.neg] using CCalcDerivAt.id R Γ z p⟩
        (botId R (⟨z, .negAtom p⟩ ::ₘ Γ) z)
    exact dNegNegNeg (B := (Formula.atom p).neg) h1
  | or B C ihB ihC =>
    intro R Γ z
    have hB : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨z, B.or C⟩ ::ₘ Γ⟩ := by
      have h2 : CCalcDeriv 𝒜 ⟨R, ⟨z, B⟩ ::ₘ ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨z, C⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using ihB R (⟨z, C⟩ ::ₘ Γ) z
      rw [Multiset.cons_swap]; exact dOr (by simpa [Multiset.cons_swap] using h2)
    have hC : CCalcDeriv 𝒜 ⟨R, ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ ⟨z, B.or C⟩ ::ₘ Γ⟩ := by
      have h2 : CCalcDeriv 𝒜 ⟨R, ⟨z, C⟩ ::ₘ ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ ⟨z, B⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using ihC R (⟨z, B⟩ ::ₘ Γ) z
      have h3 : CCalcDeriv 𝒜 ⟨R, ⟨z, C⟩ ::ₘ ⟨z, B⟩ ::ₘ ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using h2
      rw [Multiset.cons_swap]; exact dOr (by simpa [Multiset.cons_swap] using h3)
    exact dAnd (by simpa [Formula.toClassical, ClassicalFormula.neg] using dAnd (dNeg hB) (dNeg hC))
      (botId R (⟨z, B.or C⟩ ::ₘ Γ) z)
  | and B C ihB ihC =>
    intro R Γ z
    have h1 : CCalcDeriv 𝒜 ⟨R, ⟨z, B⟩ ::ₘ ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ
        ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ Γ⟩ := by
      have ha : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ
          ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ ⟨z, B⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using ccalc_wkR z (C.ddnClassical p₀).neg (ihB R Γ z)
      have hb : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨z, B⟩ ::ₘ
          ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ Γ⟩ := by simpa [Multiset.cons_swap] using ha
      simpa [Multiset.cons_swap] using hb
    have h2 : CCalcDeriv 𝒜 ⟨R, ⟨z, C⟩ ::ₘ ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ
        ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ Γ⟩ := by
      have ha : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨z, C⟩ ::ₘ
          ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using ccalc_wkR z (B.ddnClassical p₀).neg (ihC R Γ z)
      simpa [Multiset.cons_swap] using ha
    have h3 : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ
        ⟨z, B.and C⟩ ::ₘ Γ⟩ := by
      have h' : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨z, B.and C⟩ ::ₘ
          ⟨z, (C.ddnClassical p₀).neg⟩ ::ₘ Γ⟩ := by simpa [Multiset.cons_swap] using dAnd h1 h2
      simpa [Multiset.cons_swap] using h'
    simpa [ClassicalFormula.ddnClassical, ClassicalFormula.ddn, Formula.toClassical,
      ClassicalFormula.neg] using dOr h3
  | dia x B ih =>
    intro R Γ z
    let S : ClassicalSequent L P α :=
      ⟨R, ⟨z, (B.ddn.neg.toClassical p₀).box x⟩ ::ₘ ⟨z, B.dia x⟩ ::ₘ Γ⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    have h1 : CCalcDeriv 𝒜 ⟨⟨z, x, u⟩ ::ₘ R,
        ⟨z, B.dia x⟩ ::ₘ ⟨u, B⟩ ::ₘ ⟨u, B.ddn.neg.toClassical p₀⟩ ::ₘ Γ⟩ := by
      have ha : CCalcDeriv 𝒜 ⟨⟨z, x, u⟩ ::ₘ R,
          ⟨u, B⟩ ::ₘ ⟨u, B.ddn.neg.toClassical p₀⟩ ::ₘ ⟨z, B.dia x⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using dNeg (ih (⟨z, x, u⟩ ::ₘ R) (⟨z, B.dia x⟩ ::ₘ Γ) u)
      have hb : CCalcDeriv 𝒜 ⟨⟨z, x, u⟩ ::ₘ R,
          ⟨u, B⟩ ::ₘ ⟨z, B.dia x⟩ ::ₘ ⟨u, B.ddn.neg.toClassical p₀⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using ha
      simpa [Multiset.cons_swap] using hb
    rcases h1 with ⟨k, dk⟩
    have hstep : CCalcDerivAt 𝒜 (k + 1) ⟨⟨z, x, u⟩ ::ₘ R,
        ⟨u, B.ddn.neg.toClassical p₀⟩ ::ₘ ⟨z, B.dia x⟩ ::ₘ Γ⟩ := by
      simpa [Multiset.cons_swap] using
        CCalcDerivAt.diaR (hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)) dk
    have hbox : CCalcDeriv 𝒜 ⟨R, ⟨z, (B.ddn.neg.box x).toClassical p₀⟩ ::ₘ ⟨z, B.dia x⟩ ::ₘ Γ⟩ :=
      ⟨k + 2, CCalcDerivAt.boxR (by simpa using hu) hstep⟩
    exact dAnd (by simpa [ClassicalFormula.neg] using hbox) (botId R (⟨z, B.dia x⟩ ::ₘ Γ) z)
  | box x B ih =>
    intro R Γ z
    let S : ClassicalSequent L P α :=
      ⟨R, ⟨z, B.box x⟩ ::ₘ ⟨z, (B.ddnClassical p₀).neg.dia x⟩ ::ₘ Γ⟩
    rcases Infinite.exists_notMem_finset S.labels_finite.toFinset with ⟨u, hu⟩
    rcases ih (⟨z, x, u⟩ ::ₘ R) (⟨z, (B.ddnClassical p₀).neg.dia x⟩ ::ₘ Γ) u with ⟨k, dk⟩
    have dk1 : CCalcDerivAt 𝒜 k ⟨⟨z, x, u⟩ ::ₘ R,
        ⟨z, (B.ddnClassical p₀).neg.dia x⟩ ::ₘ ⟨u, (B.ddnClassical p₀).neg⟩ ::ₘ ⟨u, B⟩ ::ₘ Γ⟩ := by
      have ha : CCalcDerivAt 𝒜 k ⟨⟨z, x, u⟩ ::ₘ R, ⟨u, (B.ddnClassical p₀).neg⟩ ::ₘ
          ⟨z, (B.ddnClassical p₀).neg.dia x⟩ ::ₘ ⟨u, B⟩ ::ₘ Γ⟩ := by
        simpa [Multiset.cons_swap] using dk
      simpa [Multiset.cons_swap] using ha
    have dk2 : CCalcDerivAt 𝒜 (k + 1) ⟨⟨z, x, u⟩ ::ₘ R,
        ⟨u, B⟩ ::ₘ ⟨z, (B.ddnClassical p₀).neg.dia x⟩ ::ₘ Γ⟩ := by
      simpa [Multiset.cons_swap] using
        CCalcDerivAt.diaR (hasPropPath_of_mem_rels (Multiset.mem_cons_self _ _)) dk1
    exact ⟨k + 2, by simpa [ClassicalFormula.ddnClassical, ClassicalFormula.ddn,
      Formula.toClassical, ClassicalFormula.neg, Multiset.cons_swap] using
      CCalcDerivAt.boxR (by simpa using hu) dk2⟩

end Papers.arxiv_2210_17139
