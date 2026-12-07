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

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2210_17139.ForestCompleteness

/-!
# Simple Intuitionistic Grammar Logics, Modal Depth, and Relational Extensions

This module formalizes Section 6.3 (simple intuitionistic grammar logics and their Figure 8
propagation rules) and the foundational definitions of Appendix A (modal depth, subformulae,
$\mathcal{R}$-extensions, and well-defined label depth) from Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms. Bounded restrictions, pseudo-derivations, and Appendix Lemma 1 are developed in
`Papers.arxiv_2210_17139.DecidabilityBounded`.

## Main declarations

* `Papers.arxiv_2210_17139.IsSimpleAxiom`, `Papers.arxiv_2210_17139.IsSimpleGrammarLogic`:
  Simple intuitionistic grammar logics extending $\mathsf{IK_m}(\Sigma)$ with seriality $(D_x)$,
  reflexivity $(I^\varepsilon_x)$, and 1-step path axioms $(I^y_x)$.
* `Papers.arxiv_2210_17139.charLang_simple_length_le_one`,
  `Papers.arxiv_2210_17139.hasPropPath_simple_iff`,
  `Papers.arxiv_2210_17139.rcalc_reflDia`, `Papers.arxiv_2210_17139.rcalc_reflBox`,
  `Papers.arxiv_2210_17139.rcalc_propDia₁`, `Papers.arxiv_2210_17139.rcalc_propDia₂`,
  `Papers.arxiv_2210_17139.rcalc_propBox₁`, `Papers.arxiv_2210_17139.rcalc_propBox₂`:
  Characterization of simple propagation paths and Figure 8 propagation rules.
* `Papers.arxiv_2210_17139.Formula.modalDepth`, `Papers.arxiv_2210_17139.Formula.subformulae`,
  `Papers.arxiv_2210_17139.modalDepthCtx`, `Papers.arxiv_2210_17139.subformulaeCtx`,
  `Papers.arxiv_2210_17139.modalDepthSeq`, `Papers.arxiv_2210_17139.subformulaeSeq`:
  Modal depth $\mathrm{md}(\cdot)$ and subformula sets $\mathrm{sufo}(\cdot)$.
* `Papers.arxiv_2210_17139.RelExt`, `Papers.arxiv_2210_17139.RelExt.depth`,
  `Papers.arxiv_2210_17139.RelExt.edge_depth_dichotomy`,
  `Papers.arxiv_2210_17139.RelExt.depth_eq_of_rels_eq`: $\mathcal{R}$-extensions and
  well-definedness of label depth.

## Source correspondence

* Simple grammar logics & `fig:propagation-rules-simple` (`body-6.tex:497-558`,
  `app-decid-proof.tex:2-6`) -> `IsSimpleAxiom`, `IsSimpleGrammarLogic`,
  `charLang_simple_length_le_one`, `hasPropPath_simple_iff`, `rcalc_reflDia`, `rcalc_reflBox`,
  `rcalc_propDia₁`, `rcalc_propDia₂`, `rcalc_propBox₁`, `rcalc_propBox₂`
* Modal depth & subformulae (`app-decid-proof.tex:11-14`) -> `Formula.modalDepth`,
  `Formula.subformulaList`, `Formula.subformulae`, `modalDepthCtx`, `subformulaeCtx`,
  `modalDepthSeq`, `subformulaeSeq`
* $\mathcal{R}$-extensions & label depth (`app-decid-proof.tex:15`) -> `RelExt`, `RelExt.depth`,
  `RelExt.edge_depth_dichotomy`, `RelExt.depth_eq_of_rels_eq`

## Formalization Notes

In `app-decid-proof.tex:11`, the recursive clause $\mathrm{sufo}(\bot) = \bot$ is a minor set-brace
typo for $\mathrm{sufo}(\bot) = \{\bot\}$, formalized here as `Formula.subformulae .bot = {.bot}` so
that $B \in \mathrm{sufo}(B)$ holds for all formulas including $\bot$.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Section 6.3: Simple Intuitionistic Grammar Logics and Figure 8 Propagation Rules -/

/-- An extension axiom schema is *simple* if it is either a seriality axiom $(D_x)$ or an
intuitionistic path axiom $(I^s_x)$ whose string $s$ has length $0$ or $1$. -/
def IsSimpleAxiom {α : Type*} : AxiomSchema α → Prop
  | .ser _ => True
  | .ipa s _ => s.length ≤ 1

/-- Explicit 3-way characterization of simple axiom schemas: $(D_x)$, $(I^\varepsilon_x)$, or
$(I^y_x)$. -/
theorem isSimpleAxiom_iff {α : Type*} {ax : AxiomSchema α} :
    IsSimpleAxiom ax ↔
      (∃ x, ax = .ser x) ∨ (∃ x, ax = .ipa [] x) ∨ (∃ x y, ax = .ipa [y] x) := by
  cases ax with
  | ser x => simp [IsSimpleAxiom]
  | ipa s x =>
    cases s with
    | nil => simp [IsSimpleAxiom]
    | cons y rest =>
      cases rest with
      | nil => simp [IsSimpleAxiom]
      | cons z rest' => simp [IsSimpleAxiom]

/-- A set $\mathcal{A}$ of extension axiom schemas defines a *simple* intuitionistic grammar logic
if every axiom schema in $\mathcal{A}$ is simple. -/
def IsSimpleGrammarLogic {α : Type*} (𝒜 : Set (AxiomSchema α)) : Prop :=
  ∀ ax ∈ 𝒜, IsSimpleAxiom ax

/-- The empty axiom set defines a simple intuitionistic grammar logic. -/
@[simp] theorem isSimpleGrammarLogic_empty {α : Type*} :
    IsSimpleGrammarLogic (∅ : Set (AxiomSchema α)) :=
  fun _ h => False.elim h

/-- Seriality $(D_x)$ is a simple axiom schema. -/
theorem isSimpleAxiom_ser {α : Type*} (x : ModalChar α) : IsSimpleAxiom (.ser x) := trivial

/-- Reflexivity $(T_x)$ is a simple axiom schema. -/
theorem isSimpleAxiom_axiomT {α : Type*} (x : ModalChar α) : IsSimpleAxiom (axiomT x) :=
  Nat.zero_le 1

/-- Symmetry $(B_x)$ is a simple axiom schema. -/
theorem isSimpleAxiom_axiomB {α : Type*} (x : ModalChar α) : IsSimpleAxiom (axiomB x) :=
  le_rfl

/-- Every production rule $x \longrightarrow r$ in the grammar $g(\mathcal{A})$ of a simple
intuitionistic grammar logic satisfies $|r| \leq 1$. -/
theorem grammar_rhs_length_le_one {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hS : IsSimpleGrammarLogic 𝒜) {x : ModalChar α} {r : List (ModalChar α)}
    (hr : (x, r) ∈ grammar 𝒜) : r.length ≤ 1 := by
  rcases mem_grammar_iff.mp hr with h₁ | h₂
  · exact hS _ h₁
  · have hlen := hS _ h₂; simpa [IsSimpleAxiom] using hlen

/-- One-step grammar derivations in a simple grammar logic never increase string length. -/
theorem oneStepDerives_simple_length_le {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hS : IsSimpleGrammarLogic 𝒜) {s t : List (ModalChar α)}
    (h : OneStepDerives 𝒜 s t) : t.length ≤ s.length := by
  rcases h with ⟨s', t', x, r, hrule, rfl, rfl⟩
  have hr := grammar_rhs_length_le_one hS hrule
  simp only [List.length_append, List.length_singleton]; omega

/-- Multi-step grammar derivations in a simple grammar logic never increase string length. -/
theorem grammarDerives_simple_length_le {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hS : IsSimpleGrammarLogic 𝒜) {s t : List (ModalChar α)}
    (h : GrammarDerives 𝒜 s t) : t.length ≤ s.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (oneStepDerives_simple_length_le hS hstep) ih

/-- In any simple intuitionistic grammar logic, every string $s \in L_{g(\mathcal{A})}(x)$ is either
the empty string $\varepsilon$ or a singleton character $[y]$. -/
theorem charLang_simple_length_le_one {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hS : IsSimpleGrammarLogic 𝒜) {x : ModalChar α} {s : List (ModalChar α)}
    (hs : s ∈ charLang 𝒜 x) : s = [] ∨ ∃ y, s = [y] := by
  have hlen : s.length ≤ 1 := by simpa using grammarDerives_simple_length_le hS hs
  cases s with
  | nil => exact Or.inl rfl
  | cons y rest =>
    cases rest with
    | nil => exact Or.inr ⟨y, rfl⟩
    | cons _ _ => simp at hlen

/-- Propagation paths are functorial under arbitrary label renamings $f : L \to L'$. -/
def PropPath.mapLabel {L L' α : Type*} (f : L → L') :
    ∀ {w₀ u₀ : L}, PropPath L α w₀ u₀ → PropPath L' α (f w₀) (f u₀)
  | _, _, .emp z => .emp (f z)
  | _, _, .step c π => .step c (π.mapLabel f)

@[simp] theorem PropPath.toStr_mapLabel {L L' α : Type*} (f : L → L')
    {w₀ u₀ : L} (π : PropPath L α w₀ u₀) : (π.mapLabel f).toStr = π.toStr := by
  induction π with
  | emp _ => rfl
  | step c π ih => simp [PropPath.mapLabel, ih]

/-- Any relational-atom map preserving membership in $\mathcal{R}_2$ transports propagation paths
from $\mathcal{R}_1$ to $\mathcal{R}_2$. -/
theorem HasPropPath.mapLabel_of_mem {L L' α : Type*} {𝒜 : Set (AxiomSchema α)}
    {R₁ : Multiset (RelAtom L α)} {R₂ : Multiset (RelAtom L' α)} (f : L → L')
    (hf : ∀ r ∈ R₁, RelAtom.mk (f r.src) r.char (f r.tgt) ∈ R₂)
    {x : ModalChar α} {w₀ u₀ : L} (hp : HasPropPath 𝒜 R₁ x w₀ u₀) :
    HasPropPath 𝒜 R₂ x (f w₀) (f u₀) := by
  rcases hp with ⟨π, hπG, hπL⟩
  have haux : ∀ {a b : L} (p : PropPath L α a b),
      p.InGraph (propGraph R₁) → (p.mapLabel f).InGraph (propGraph R₂) := by
    intro a b p hpG
    induction p with
    | emp _ => trivial
    | step c p ih =>
      rcases hpG with ⟨⟨r, hr, h1 | h2⟩, hp'⟩
      · cases h1; exact ⟨⟨_, hf r hr, Or.inl rfl⟩, ih hp'⟩
      · cases h2; exact ⟨⟨_, hf r hr, Or.inr rfl⟩, ih hp'⟩
  exact ⟨π.mapLabel f, haux π hπG, by simpa using hπL⟩

/-- Characterization of `HasPropPath` in simple intuitionistic grammar logics: a propagation path
from `w₀` to `u₀` for `x` exists if and only if either `w₀ = u₀` with `[] ∈ charLang 𝒜 x` (rules
$r_{\langle x \rangle}, r_{[x]}$) or some 1-character string `[y]` in `charLang 𝒜 x` is witnessed
directly by `w₀ R_y u₀ ∈ R` (rules $p^1_{\langle x \rangle}, p^1_{[x]}$) or conversely by
`u₀ R_{\overline{y}} w₀ ∈ R` (rules $p^2_{\langle x \rangle}, p^2_{[x]}$). -/
theorem hasPropPath_simple_iff {L α : Type*} {𝒜 : Set (AxiomSchema α)}
    (hS : IsSimpleGrammarLogic 𝒜) {R : Multiset (RelAtom L α)}
    {x : ModalChar α} {w₀ u₀ : L} :
    HasPropPath 𝒜 R x w₀ u₀ ↔
      (w₀ = u₀ ∧ [] ∈ charLang 𝒜 x) ∨
      ∃ y, [y] ∈ charLang 𝒜 x ∧
        (RelAtom.mk w₀ y u₀ ∈ R ∨ RelAtom.mk u₀ y.conv w₀ ∈ R) := by
  constructor
  · rintro ⟨π, hπG, hπL⟩
    rcases charLang_simple_length_le_one hS hπL with hnil | ⟨y, hy⟩
    · cases π with
      | emp _ => exact Or.inl ⟨rfl, hπL⟩
      | step _ _ => simp at hnil
    · cases π with
      | emp _ => simp at hy
      | @step _ m _ c π' =>
        cases π' with
        | emp _ =>
          simp only [PropPath.toStr_step, PropPath.toStr_emp, List.cons.injEq, and_true] at hy
          subst hy
          rcases hπG.1 with ⟨⟨src, ch, tgt⟩, hr, h1 | h2⟩
          · dsimp only at h1
            rcases Prod.mk.inj h1 with ⟨rfl, hcm⟩; rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
            exact Or.inr ⟨c, hπL, Or.inl hr⟩
          · dsimp only at h2
            rcases Prod.mk.inj h2 with ⟨rfl, hcm⟩; rcases Prod.mk.inj hcm with ⟨rfl, rfl⟩
            exact Or.inr ⟨ch.conv, hπL, Or.inr (by simpa using hr)⟩
        | step _ _ => simp at hy
  · rintro (⟨rfl, hnil⟩ | ⟨y, hy, hfwd | hbwd⟩)
    · exact ⟨.emp w₀, trivial, hnil⟩
    · exact ⟨.step y (.emp u₀), ⟨⟨⟨w₀, y, u₀⟩, hfwd, Or.inl rfl⟩, trivial⟩, hy⟩
    · exact ⟨.step y (.emp u₀),
        ⟨⟨⟨u₀, y.conv, w₀⟩, hbwd, Or.inr (by simp)⟩, trivial⟩, hy⟩

/-- An axiom $(I^\varepsilon_x) \in \mathcal{A}$ places $\varepsilon$ in $L_{g(\mathcal{A})}(x)$. -/
theorem nil_mem_charLang_of_ipa {α : Type*} {𝒜 : Set (AxiomSchema α)} {x : ModalChar α}
    (h : AxiomSchema.ipa [] x ∈ 𝒜) : [] ∈ charLang 𝒜 x :=
  .single (OneStepDerives.of_rule (Or.inl h))

/-- An axiom $(I^y_x) \in \mathcal{A}$ places $[y]$ in $L_{g(\mathcal{A})}(x)$. -/
theorem singleton_mem_charLang_of_ipa {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x y : ModalChar α} (h : AxiomSchema.ipa [y] x ∈ 𝒜) : [y] ∈ charLang 𝒜 x :=
  .single (OneStepDerives.of_rule (Or.inl h))

/-- Reflexive diamond propagation rule $(r_{\langle x \rangle})$. -/
theorem rcalc_reflDia {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ : L} {x : ModalChar α} {A : Formula P α}
    (hx : [] ∈ charLang 𝒜 x) (hd : RCalcDerivAt 𝒜 h ⟨R, Γ, w₀, A⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w₀, A.dia x⟩ :=
  .propDia ⟨.emp w₀, trivial, hx⟩ hd

/-- Reflexive box propagation rule $(r_{[x]})$. -/
theorem rcalc_reflBox {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
    (hx : [] ∈ charLang 𝒜 x)
    (hd : RCalcDerivAt 𝒜 h ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨w₀, A⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩ :=
  .propBox ⟨.emp w₀, trivial, hx⟩ hd

/-- Forward 1-step diamond propagation rule $(p^1_{\langle x \rangle})$. -/
theorem rcalc_propDia₁ {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ : L} {x y : ModalChar α} {A : Formula P α}
    (hxy : [y] ∈ charLang 𝒜 x) (hmem : RelAtom.mk w₀ y u₀ ∈ R)
    (hd : RCalcDerivAt 𝒜 h ⟨R, Γ, u₀, A⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w₀, A.dia x⟩ :=
  .propDia ⟨.step y (.emp u₀), show (w₀, y, u₀) ∈ (propGraph R).edges ∧ True from
    ⟨⟨⟨w₀, y, u₀⟩, hmem, Or.inl rfl⟩, trivial⟩, hxy⟩ hd

/-- Converse 1-step diamond propagation rule $(p^2_{\langle x \rangle})$. -/
theorem rcalc_propDia₂ {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ : L} {x y : ModalChar α} {A : Formula P α}
    (hxy : [y] ∈ charLang 𝒜 x) (hmem : RelAtom.mk u₀ y.conv w₀ ∈ R)
    (hd : RCalcDerivAt 𝒜 h ⟨R, Γ, u₀, A⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, Γ, w₀, A.dia x⟩ :=
  .propDia ⟨.step y (.emp u₀), show (w₀, y, u₀) ∈ (propGraph R).edges ∧ True from
    ⟨⟨⟨u₀, y.conv, w₀⟩, hmem, Or.inr (by simp)⟩, trivial⟩, hxy⟩ hd

/-- Forward 1-step box propagation rule $(p^1_{[x]})$. -/
theorem rcalc_propBox₁ {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ v₀ : L} {x y : ModalChar α} {A B : Formula P α}
    (hxy : [y] ∈ charLang 𝒜 x) (hmem : RelAtom.mk w₀ y u₀ ∈ R)
    (hd : RCalcDerivAt 𝒜 h ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩ :=
  .propBox ⟨.step y (.emp u₀), show (w₀, y, u₀) ∈ (propGraph R).edges ∧ True from
    ⟨⟨⟨w₀, y, u₀⟩, hmem, Or.inl rfl⟩, trivial⟩, hxy⟩ hd

/-- Converse 1-step box propagation rule $(p^2_{[x]})$. -/
theorem rcalc_propBox₂ {L P α : Type*} {𝒜 : Set (AxiomSchema α)} {h : ℕ}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w₀ u₀ v₀ : L} {x y : ModalChar α} {A B : Formula P α}
    (hxy : [y] ∈ charLang 𝒜 x) (hmem : RelAtom.mk u₀ y.conv w₀ ∈ R)
    (hd : RCalcDerivAt 𝒜 h ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩) :
    RCalcDerivAt 𝒜 (h + 1) ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩ :=
  .propBox ⟨.step y (.emp u₀), show (w₀, y, u₀) ∈ (propGraph R).edges ∧ True from
    ⟨⟨⟨u₀, y.conv, w₀⟩, hmem, Or.inr (by simp)⟩, trivial⟩, hxy⟩ hd

/-! ### Modal Depth and Subformulae -/

/-- Modal depth $\mathrm{md}(A)$ of a formula $A \in \mathcal{L}(\Sigma)$. -/
def Formula.modalDepth {P α : Type*} : Formula P α → ℕ
  | .atom _ => 0
  | .bot => 0
  | .or B C => max B.modalDepth C.modalDepth
  | .and B C => max B.modalDepth C.modalDepth
  | .imp B C => max B.modalDepth C.modalDepth
  | .dia _ B => B.modalDepth + 1
  | .box _ B => B.modalDepth + 1

@[simp] theorem Formula.modalDepth_atom {P α : Type*} (p : P) :
    (Formula.atom p : Formula P α).modalDepth = 0 := rfl
@[simp] theorem Formula.modalDepth_bot {P α : Type*} :
    (Formula.bot : Formula P α).modalDepth = 0 := rfl
@[simp] theorem Formula.modalDepth_or {P α : Type*} (B C : Formula P α) :
    (B.or C).modalDepth = max B.modalDepth C.modalDepth := rfl
@[simp] theorem Formula.modalDepth_and {P α : Type*} (B C : Formula P α) :
    (B.and C).modalDepth = max B.modalDepth C.modalDepth := rfl
@[simp] theorem Formula.modalDepth_imp {P α : Type*} (B C : Formula P α) :
    (B.imp C).modalDepth = max B.modalDepth C.modalDepth := rfl
@[simp] theorem Formula.modalDepth_dia {P α : Type*} (x : ModalChar α) (B : Formula P α) :
    (B.dia x).modalDepth = B.modalDepth + 1 := rfl
@[simp] theorem Formula.modalDepth_box {P α : Type*} (x : ModalChar α) (B : Formula P α) :
    (B.box x).modalDepth = B.modalDepth + 1 := rfl

/-- Computable list of subformulae of $A$ (with `(.bot).subformulaList = [.bot]`). -/
def Formula.subformulaList {P α : Type*} : Formula P α → List (Formula P α)
  | .atom p => [.atom p]
  | .bot => [.bot]
  | .or B C => (B.or C) :: (B.subformulaList ++ C.subformulaList)
  | .and B C => (B.and C) :: (B.subformulaList ++ C.subformulaList)
  | .imp B C => (B.imp C) :: (B.subformulaList ++ C.subformulaList)
  | .dia x B => (B.dia x) :: B.subformulaList
  | .box x B => (B.box x) :: B.subformulaList

@[simp] theorem Formula.subformulaList_atom {P α : Type*} (p : P) :
    (Formula.atom p : Formula P α).subformulaList = [.atom p] := rfl
@[simp] theorem Formula.subformulaList_bot {P α : Type*} :
    (Formula.bot : Formula P α).subformulaList = [.bot] := rfl
@[simp] theorem Formula.subformulaList_or {P α : Type*} (B C : Formula P α) :
    (B.or C).subformulaList = (B.or C) :: (B.subformulaList ++ C.subformulaList) := rfl
@[simp] theorem Formula.subformulaList_and {P α : Type*} (B C : Formula P α) :
    (B.and C).subformulaList = (B.and C) :: (B.subformulaList ++ C.subformulaList) := rfl
@[simp] theorem Formula.subformulaList_imp {P α : Type*} (B C : Formula P α) :
    (B.imp C).subformulaList = (B.imp C) :: (B.subformulaList ++ C.subformulaList) := rfl
@[simp] theorem Formula.subformulaList_dia {P α : Type*} (x : ModalChar α) (B : Formula P α) :
    (B.dia x).subformulaList = (B.dia x) :: B.subformulaList := rfl
@[simp] theorem Formula.subformulaList_box {P α : Type*} (x : ModalChar α) (B : Formula P α) :
    (B.box x).subformulaList = (B.box x) :: B.subformulaList := rfl

/-- Every formula belongs to its own subformula list. -/
theorem Formula.self_mem_subformulaList {P α : Type*} (A : Formula P α) :
    A ∈ A.subformulaList := by cases A <;> simp [Formula.subformulaList]

/-- Subformula membership is transitive. -/
theorem Formula.subformulaList_trans {P α : Type*} {A B C : Formula P α}
    (hAB : A ∈ B.subformulaList) (hBC : B ∈ C.subformulaList) :
    A ∈ C.subformulaList := by
  induction C with
  | atom _ | bot =>
    simp only [Formula.subformulaList, List.mem_singleton] at hBC; subst hBC; exact hAB
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subformulaList, List.mem_cons, List.mem_append] at hBC ⊢
    rcases hBC with rfl | h₁ | h₂
    · simp only [Formula.subformulaList, List.mem_cons, List.mem_append] at hAB; exact hAB
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | dia _ _ ih | box _ _ ih =>
    simp only [Formula.subformulaList, List.mem_cons] at hBC ⊢
    rcases hBC with rfl | h₁
    · simp only [Formula.subformulaList, List.mem_cons] at hAB; exact hAB
    · exact Or.inr (ih h₁)

/-- Finite set $\mathrm{sufo}(A)$ of subformulae of a formula $A$ (with
$\mathrm{sufo}(\bot) = \{\bot\}$). -/
def Formula.subformulae {P α : Type*} [DecidableEq P] [DecidableEq α] :
    Formula P α → Finset (Formula P α)
  | .atom p => {.atom p}
  | .bot => {.bot}
  | .or B C => insert (B.or C) (B.subformulae ∪ C.subformulae)
  | .and B C => insert (B.and C) (B.subformulae ∪ C.subformulae)
  | .imp B C => insert (B.imp C) (B.subformulae ∪ C.subformulae)
  | .dia x B => insert (B.dia x) B.subformulae
  | .box x B => insert (B.box x) B.subformulae

@[simp] theorem Formula.mem_subformulae_iff {P α : Type*} [DecidableEq P] [DecidableEq α]
    {A B : Formula P α} : B ∈ A.subformulae ↔ B ∈ A.subformulaList := by
  induction A <;> simp [Formula.subformulae, Formula.subformulaList, *]

/-- List-level helper computing the maximum modal depth of a list of labeled formulas. -/
def modalDepthList {L P α : Type*} : List (LabeledFormula L P α) → ℕ
  | [] => 0
  | lf :: l => max lf.form.modalDepth (modalDepthList l)

theorem modalDepthList_perm {L P α : Type*}
    {l₁ l₂ : List (LabeledFormula L P α)} (h : List.Perm l₁ l₂) :
    modalDepthList l₁ = modalDepthList l₂ := by
  induction h with
  | nil => rfl
  | cons lf _ ih => exact congrArg (max lf.form.modalDepth) ih
  | swap a b l =>
    change max b.form.modalDepth (max a.form.modalDepth (modalDepthList l)) =
      max a.form.modalDepth (max b.form.modalDepth (modalDepthList l))
    rw [← Nat.max_assoc, Nat.max_comm b.form.modalDepth, Nat.max_assoc]
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- Modal depth $\mathrm{md}(\Gamma) := \max\{\mathrm{md}(A) \mid w : A \in \Gamma\}$ of a multiset
of labeled formulas. -/
def modalDepthCtx {L P α : Type*} (Γ : Multiset (LabeledFormula L P α)) : ℕ :=
  Quot.liftOn Γ modalDepthList fun _ _ h => modalDepthList_perm h

@[simp] theorem modalDepthCtx_zero {L P α : Type*} :
    modalDepthCtx (0 : Multiset (LabeledFormula L P α)) = 0 := rfl

@[simp] theorem modalDepthCtx_cons {L P α : Type*} (lf : LabeledFormula L P α)
    (Γ : Multiset (LabeledFormula L P α)) :
    modalDepthCtx (lf ::ₘ Γ) = max lf.form.modalDepth (modalDepthCtx Γ) := by
  rcases Quotient.exists_rep Γ with ⟨l, rfl⟩; rfl

theorem le_modalDepthCtx_of_mem {L P α : Type*} {Γ : Multiset (LabeledFormula L P α)}
    {lf : LabeledFormula L P α} (h : lf ∈ Γ) : lf.form.modalDepth ≤ modalDepthCtx Γ := by
  classical
  rcases Multiset.exists_cons_of_mem h with ⟨Γ', rfl⟩; simp

/-- Modal depth $\mathrm{md}(\Gamma, w : A)$ of a labeled sequent. -/
def modalDepthSeq {L P α : Type*} (Λ : LabeledSequent L P α) : ℕ :=
  max Λ.conclForm.modalDepth (modalDepthCtx Λ.ctx)

/-- Set of subformulae $\mathrm{sufo}(\Gamma)$ of a multiset of labeled formulas. -/
def subformulaSetCtx {L P α : Type*} (Γ : Multiset (LabeledFormula L P α)) :
    Set (Formula P α) :=
  {B | ∃ lf ∈ Γ, B ∈ lf.form.subformulaList}

theorem mem_subformulaSetCtx_iff {L P α : Type*} {Γ : Multiset (LabeledFormula L P α)}
    {B : Formula P α} : B ∈ subformulaSetCtx Γ ↔ ∃ lf ∈ Γ, B ∈ lf.form.subformulaList := Iff.rfl

/-- Set of subformulae $\mathrm{sufo}(\Gamma, w : A)$ of a labeled sequent. -/
def subformulaSetSeq {L P α : Type*} (Λ : LabeledSequent L P α) : Set (Formula P α) :=
  {B | B ∈ Λ.conclForm.subformulaList ∨ B ∈ subformulaSetCtx Λ.ctx}

theorem mem_subformulaSetSeq_iff {L P α : Type*} {Λ : LabeledSequent L P α} {B : Formula P α} :
    B ∈ subformulaSetSeq Λ ↔ B ∈ Λ.conclForm.subformulaList ∨ B ∈ subformulaSetCtx Λ.ctx := Iff.rfl

/-- List-level helper computing the finite set of subformulae of a list of labeled formulas. -/
def subformulaeListCtx {L P α : Type*} [DecidableEq P] [DecidableEq α] :
    List (LabeledFormula L P α) → Finset (Formula P α)
  | [] => ∅
  | lf :: l => lf.form.subformulae ∪ subformulaeListCtx l

theorem subformulaeListCtx_perm {L P α : Type*} [DecidableEq P] [DecidableEq α]
    {l₁ l₂ : List (LabeledFormula L P α)} (h : List.Perm l₁ l₂) :
    subformulaeListCtx l₁ = subformulaeListCtx l₂ := by
  induction h with
  | nil => rfl
  | cons lf _ ih => exact congrArg (lf.form.subformulae ∪ ·) ih
  | swap a b l =>
    change b.form.subformulae ∪ (a.form.subformulae ∪ subformulaeListCtx l) =
      a.form.subformulae ∪ (b.form.subformulae ∪ subformulaeListCtx l)
    rw [← Finset.union_assoc, Finset.union_comm b.form.subformulae, Finset.union_assoc]
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- Finite set $\mathrm{sufo}(\Gamma)$ of subformulae of a multiset of labeled formulas. -/
def subformulaeCtx {L P α : Type*} [DecidableEq P] [DecidableEq α]
    (Γ : Multiset (LabeledFormula L P α)) : Finset (Formula P α) :=
  Quot.liftOn Γ subformulaeListCtx fun _ _ h => subformulaeListCtx_perm h

/-- Finite set $\mathrm{sufo}(\Gamma, w : A)$ of subformulae of a labeled sequent. -/
def subformulaeSeq {L P α : Type*} [DecidableEq P] [DecidableEq α]
    (Λ : LabeledSequent L P α) : Finset (Formula P α) :=
  Λ.conclForm.subformulae ∪ subformulaeCtx Λ.ctx

@[simp] theorem mem_subformulaeCtx_iff {L P α : Type*} [DecidableEq P] [DecidableEq α]
    {Γ : Multiset (LabeledFormula L P α)} {B : Formula P α} :
    B ∈ subformulaeCtx Γ ↔ B ∈ subformulaSetCtx Γ := by
  induction Γ using Multiset.induction_on with
  | empty =>
    simp only [subformulaeCtx, subformulaSetCtx, Set.mem_ofPred_eq]
    exact ⟨fun h => False.elim (Finset.notMem_empty B h),
      fun ⟨_, h, _⟩ => False.elim (Multiset.notMem_zero _ h)⟩
  | cons lf Γ ih =>
    have hcons : subformulaeCtx (lf ::ₘ Γ) = lf.form.subformulae ∪ subformulaeCtx Γ := by
      rcases Quotient.exists_rep Γ with ⟨l, rfl⟩; rfl
    rw [hcons, Finset.mem_union, Formula.mem_subformulae_iff, ih]
    simp only [subformulaSetCtx, Set.mem_ofPred_eq, Multiset.mem_cons, exists_eq_or_imp]

@[simp] theorem mem_subformulaeSeq_iff {L P α : Type*} [DecidableEq P] [DecidableEq α]
    {Λ : LabeledSequent L P α} {B : Formula P α} :
    B ∈ subformulaeSeq Λ ↔ B ∈ subformulaSetSeq Λ := by
  simp [subformulaeSeq, subformulaSetSeq]

/-! ### Relational Extensions, Label Depth, Bounded Restrictions, and Bounded Sequents -/

/-- Active label set built along an extension trace over a base sequent $\Lambda_0$. -/
def extLabels {L P α : Type*} (Λ₀ : LabeledSequent L P α) : List (RelAtom L α) → Set L
  | [] => Λ₀.labels
  | r :: steps => insert r.tgt (extLabels Λ₀ steps)

@[simp] theorem extLabels_nil {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    extLabels Λ₀ [] = Λ₀.labels := rfl

@[simp] theorem extLabels_cons {L P α : Type*} (Λ₀ : LabeledSequent L P α) (r : RelAtom L α)
    (steps : List (RelAtom L α)) :
    extLabels Λ₀ (r :: steps) = insert r.tgt (extLabels Λ₀ steps) := rfl

/-- Multiset of relational atoms built along an extension trace over $\Lambda_0$. -/
def extRels {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    List (RelAtom L α) → Multiset (RelAtom L α)
  | [] => Λ₀.rels
  | r :: steps => r ::ₘ extRels Λ₀ steps

@[simp] theorem extRels_nil {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    extRels Λ₀ [] = Λ₀.rels := rfl

@[simp] theorem extRels_cons {L P α : Type*} (Λ₀ : LabeledSequent L P α) (r : RelAtom L α)
    (steps : List (RelAtom L α)) :
    extRels Λ₀ (r :: steps) = r ::ₘ extRels Λ₀ steps := rfl

/-- Validity of an extension step trace over $\Lambda_0$: each added edge $w_1 R_x u_1$ connects an
already-active label $w_1$ to a fresh label $u_1$. -/
inductive IsValidExtSteps {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    List (RelAtom L α) → Prop
  | nil : IsValidExtSteps Λ₀ []
  | cons {r : RelAtom L α} {steps : List (RelAtom L α)} :
      IsValidExtSteps Λ₀ steps → r.src ∈ extLabels Λ₀ steps → r.tgt ∉ extLabels Λ₀ steps →
      IsValidExtSteps Λ₀ (r :: steps)

/-- Computable label depth along an extension step trace over $\Lambda_0$. -/
def extDepth {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α) :
    List (RelAtom L α) → L → ℕ
  | [], _ => 0
  | r :: steps, z => if z = r.tgt then extDepth Λ₀ steps r.src + 1 else extDepth Λ₀ steps z

@[simp] theorem extDepth_nil {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α) (z : L) :
    extDepth Λ₀ [] z = 0 := rfl

@[simp] theorem extDepth_cons {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α)
    (r : RelAtom L α) (steps : List (RelAtom L α)) (z : L) :
    extDepth Λ₀ (r :: steps) z =
      if z = r.tgt then extDepth Λ₀ steps r.src + 1 else extDepth Λ₀ steps z := rfl

/-- An $\mathcal{R}$-extension trace relative to a base labeled sequent $\Lambda_0$. -/
structure RelExt {L P α : Type*} (Λ₀ : LabeledSequent L P α) where
  /-- Newest-first list of adjoined relational atoms. -/
  steps : List (RelAtom L α)
  /-- Proof that each step adjoins a fresh target from an active source. -/
  valid : IsValidExtSteps Λ₀ steps

/-- Trivial $\mathcal{R}$-extension equal to $\Lambda_0.\mathrm{rels}$ at depth $0$. -/
def RelExt.base {L P α : Type*} (Λ₀ : LabeledSequent L P α) : RelExt Λ₀ := ⟨[], .nil⟩

/-- Adjoin a fresh relational atom $w_1 R_x u_1$ to an $\mathcal{R}$-extension. -/
def RelExt.snoc {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀)
    (w₁ : L) (x : ModalChar α) (u₁ : L)
    (hw₁ : w₁ ∈ extLabels Λ₀ E.steps) (hu₁ : u₁ ∉ extLabels Λ₀ E.steps) : RelExt Λ₀ :=
  ⟨⟨w₁, x, u₁⟩ :: E.steps, .cons E.valid hw₁ hu₁⟩

/-- Active label set of an $\mathcal{R}$-extension. -/
def RelExt.labels {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) : Set L :=
  extLabels Λ₀ E.steps

/-- Relational atom multiset of an $\mathcal{R}$-extension. -/
def RelExt.rels {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) :
    Multiset (RelAtom L α) :=
  extRels Λ₀ E.steps

/-- Depth of a label in an $\mathcal{R}$-extension. -/
def RelExt.depth {L P α : Type*} [DecidableEq L] {Λ₀ : LabeledSequent L P α}
    (E : RelExt Λ₀) (z : L) : ℕ :=
  extDepth Λ₀ E.steps z

@[simp] theorem RelExt.base_steps {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    (RelExt.base Λ₀).steps = [] := rfl
@[simp] theorem RelExt.base_labels {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    (RelExt.base Λ₀).labels = Λ₀.labels := rfl
@[simp] theorem RelExt.base_rels {L P α : Type*} (Λ₀ : LabeledSequent L P α) :
    (RelExt.base Λ₀).rels = Λ₀.rels := rfl
@[simp] theorem RelExt.base_depth {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α)
    (z : L) : (RelExt.base Λ₀).depth z = 0 := rfl
@[simp] theorem RelExt.snoc_steps {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀)
    (w₁ : L) (x : ModalChar α) (u₁ : L) (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) :
    (E.snoc w₁ x u₁ hw₁ hu₁).steps = ⟨w₁, x, u₁⟩ :: E.steps := rfl
@[simp] theorem RelExt.snoc_rels {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀)
    (w₁ : L) (x : ModalChar α) (u₁ : L) (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) :
    (E.snoc w₁ x u₁ hw₁ hu₁).rels = ⟨w₁, x, u₁⟩ ::ₘ E.rels := rfl
@[simp] theorem RelExt.snoc_labels {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀)
    (w₁ : L) (x : ModalChar α) (u₁ : L) (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) :
    (E.snoc w₁ x u₁ hw₁ hu₁).labels = insert u₁ E.labels := rfl
theorem RelExt.labels_def {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) :
    E.labels = extLabels Λ₀ E.steps := rfl
theorem RelExt.rels_def {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) :
    E.rels = extRels Λ₀ E.steps := rfl
theorem RelExt.depth_def {L P α : Type*} [DecidableEq L] {Λ₀ : LabeledSequent L P α}
    (E : RelExt Λ₀) (z : L) : E.depth z = extDepth Λ₀ E.steps z := rfl

theorem RelExt.base_labels_subset {L P α : Type*} {Λ₀ : LabeledSequent L P α}
    (E : RelExt Λ₀) : Λ₀.labels ⊆ E.labels := by
  rcases E with ⟨steps, hv⟩
  dsimp only [RelExt.labels]
  induction hv with
  | nil => exact Set.Subset.rfl
  | cons _ _ _ ih => exact Set.Subset.trans ih (Set.subset_insert _ _)

theorem RelExt.labels_finite {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) :
    E.labels.Finite := by
  rcases E with ⟨steps, hv⟩
  dsimp only [RelExt.labels]
  induction hv with
  | nil => exact Λ₀.labels_finite
  | cons _ _ _ ih => exact ih.insert _

theorem RelExt.labels_eq {L P α : Type*} {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) :
    E.labels = Λ₀.labels ∪ labelsRel E.rels := by
  rcases E with ⟨steps, hval⟩
  dsimp only [RelExt.labels, RelExt.rels]
  induction hval with
  | nil =>
    ext z; simp only [extLabels, extRels, Set.mem_union]
    exact ⟨Or.inl, fun h => h.elim id (fun hr => Or.inl (Or.inl hr))⟩
  | @cons r steps _ hsrc _ ih =>
    ext z
    simp only [extLabels, extRels, Set.mem_insert_iff, labelsRel_cons, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hz)
      · exact Or.inr (Or.inl (Or.inr rfl))
      · rcases (ih ▸ hz : z ∈ Λ₀.labels ∪ labelsRel (extRels Λ₀ steps)) with h₀ | hr'
        · exact Or.inl h₀
        · exact Or.inr (Or.inr hr')
    · rintro (h₀ | (rfl | rfl) | hr')
      · exact Or.inr (ih.symm ▸ Or.inl h₀)
      · exact Or.inr hsrc
      · exact Or.inl rfl
      · exact Or.inr (ih.symm ▸ Or.inr hr')

theorem RelExt.depth_eq_zero_of_notMem {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) {z : L} (hz : z ∉ E.labels) :
    E.depth z = 0 := by
  rcases E with ⟨steps, hv⟩
  dsimp only [RelExt.labels, RelExt.depth] at hz ⊢
  induction hv with
  | nil => rfl
  | @cons r steps _ _ _ ih =>
    have hne : z ≠ r.tgt := fun h => hz (Set.mem_insert_iff.mpr (Or.inl h))
    have hz' : z ∉ extLabels Λ₀ steps := fun h => hz (Set.mem_insert_of_mem _ h)
    simp [extDepth, hne, ih hz']

theorem RelExt.depth_eq_zero_of_mem_base {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) {z : L} (hz : z ∈ Λ₀.labels) :
    E.depth z = 0 := by
  rcases E with ⟨steps, hval⟩
  dsimp only [RelExt.depth]
  induction hval with
  | nil => rfl
  | @cons r steps hv _ htgt ih =>
    have hsub : Λ₀.labels ⊆ extLabels Λ₀ steps := RelExt.base_labels_subset ⟨steps, hv⟩
    have hne : z ≠ r.tgt := fun h => htgt (h ▸ hsub hz)
    simp [extDepth, hne, ih]

@[simp] theorem RelExt.depth_snoc_self {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (w₁ : L) (x : ModalChar α) (u₁ : L)
    (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) :
    (E.snoc w₁ x u₁ hw₁ hu₁).depth u₁ = E.depth w₁ + 1 := by
  simp [RelExt.snoc, RelExt.depth]

@[simp] theorem RelExt.depth_snoc_of_ne {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (w₁ : L) (x : ModalChar α) (u₁ : L)
    (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) {z : L} (hz : z ≠ u₁) :
    (E.snoc w₁ x u₁ hw₁ hu₁).depth z = E.depth z := by
  simp [RelExt.snoc, RelExt.depth, hz]

/-- Every relational atom in `E.rels` either lies in `Λ₀.rels` (both endpoints in `Λ₀.labels` at
depth `0`) or is an extension step in `E.steps` with `r.tgt ∉ Λ₀.labels` and
`E.depth r.tgt = E.depth r.src + 1`. -/
theorem RelExt.edge_depth_dichotomy {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) {r : RelAtom L α} (hr : r ∈ E.rels) :
    (r ∈ Λ₀.rels ∧ r.src ∈ Λ₀.labels ∧ r.tgt ∈ Λ₀.labels ∧
      E.depth r.src = 0 ∧ E.depth r.tgt = 0) ∨
    (r ∈ E.steps ∧ r.tgt ∉ Λ₀.labels ∧ r.src ∈ E.labels ∧ r.tgt ∈ E.labels ∧
      E.depth r.tgt = E.depth r.src + 1) := by
  rcases E with ⟨steps, hval⟩
  induction hval with
  | nil =>
    have hsrc : r.src ∈ Λ₀.labels := Or.inl (Or.inl ⟨r, hr, Or.inl rfl⟩)
    have htgt : r.tgt ∈ Λ₀.labels := Or.inl (Or.inl ⟨r, hr, Or.inr rfl⟩)
    exact Or.inl ⟨hr, hsrc, htgt, rfl, rfl⟩
  | @cons r₀ steps hv hsrc₀ htgt₀ ih =>
    rcases Multiset.mem_cons.mp hr with heq | hr'
    · subst heq
      refine Or.inr ⟨List.mem_cons_self, ?_, Set.mem_insert_of_mem _ hsrc₀,
        Set.mem_insert r.tgt _, ?_⟩
      · exact fun h₀ => htgt₀ (RelExt.base_labels_subset ⟨steps, hv⟩ h₀)
      · have hne : r.src ≠ r.tgt := fun h => htgt₀ (h ▸ hsrc₀)
        simp [RelExt.depth, extDepth, hne]
    · rcases ih hr' with ⟨h₀, hs₀, ht₀, _, _⟩ | ⟨hst, hnot₀, hsE, htE, hdep⟩
      · exact Or.inl ⟨h₀, hs₀, ht₀,
          RelExt.depth_eq_zero_of_mem_base ⟨r₀ :: steps, .cons hv hsrc₀ htgt₀⟩ hs₀,
          RelExt.depth_eq_zero_of_mem_base ⟨r₀ :: steps, .cons hv hsrc₀ htgt₀⟩ ht₀⟩
      · have hne_s : r.src ≠ r₀.tgt := fun h => htgt₀ (h ▸ hsE)
        have hne_t : r.tgt ≠ r₀.tgt := fun h => htgt₀ (h ▸ htE)
        refine Or.inr ⟨List.mem_cons_of_mem _ hst, hnot₀, Set.mem_insert_of_mem _ hsE,
          Set.mem_insert_of_mem _ htE, ?_⟩
        simpa [RelExt.depth, extDepth, hne_s, hne_t] using hdep

/-- Well-definedness of label depth: any two $\mathcal{R}$-extensions with the same multiset of
relational atoms assign identical active labels and identical depths to every label. -/
theorem RelExt.depth_eq_of_rels_eq {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E₁ E₂ : RelExt Λ₀) (hrels : E₁.rels = E₂.rels) :
    E₁.labels = E₂.labels ∧ ∀ z, E₁.depth z = E₂.depth z := by
  have hlbl : E₁.labels = E₂.labels := by rw [E₁.labels_eq, E₂.labels_eq, hrels]
  have haux : ∀ (steps : List (RelAtom L α)) (hv : IsValidExtSteps Λ₀ steps),
      (∀ r ∈ steps, r ∈ E₂.rels) → ∀ z ∈ extLabels Λ₀ steps, extDepth Λ₀ steps z = E₂.depth z := by
    intro steps hv
    induction hv with
    | nil => intro _ z hz; exact (E₂.depth_eq_zero_of_mem_base hz).symm
    | @cons r steps hv' hsrc htgt ih =>
      intro hsub z hz
      have hsub' : ∀ r' ∈ steps, r' ∈ E₂.rels := fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')
      by_cases hzt : z = r.tgt
      · subst hzt
        have hr_in_E₂ : r ∈ E₂.rels := hsub r List.mem_cons_self
        have hnot₀ : r.tgt ∉ Λ₀.labels :=
          fun h₀ => htgt (RelExt.base_labels_subset ⟨steps, hv'⟩ h₀)
        rcases E₂.edge_depth_dichotomy hr_in_E₂ with ⟨_, _, ht₀, _, _⟩ | ⟨_, _, _, _, hdep₂⟩
        · exact False.elim (hnot₀ ht₀)
        · simp [extDepth, ih hsub' r.src hsrc, hdep₂]
      · have hz' : z ∈ extLabels Λ₀ steps := (Set.mem_insert_iff.mp hz).resolve_left hzt
        simp [extDepth, hzt, ih hsub' z hz']
  have hstep_mem : ∀ (steps : List (RelAtom L α)) {r : RelAtom L α},
      r ∈ steps → r ∈ extRels Λ₀ steps := by
    intro steps r hr
    induction steps with
    | nil => cases hr
    | cons r₀ steps ihs =>
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Multiset.mem_cons_self _ _
      · exact Multiset.mem_cons_of_mem (ihs hr')
  refine ⟨hlbl, fun z => ?_⟩
  by_cases hz : z ∈ E₁.labels
  · exact haux E₁.steps E₁.valid (fun r hr => hrels ▸ hstep_mem E₁.steps hr) z hz
  · rw [E₁.depth_eq_zero_of_notMem hz, E₂.depth_eq_zero_of_notMem (hlbl ▸ hz)]

end Papers.arxiv_2210_17139
