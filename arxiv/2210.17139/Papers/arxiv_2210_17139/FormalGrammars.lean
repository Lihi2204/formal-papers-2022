module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Relation
public import Papers.arxiv_2210_17139.SyntaxSemantics

/-!
# Formal Grammars and Generated Languages

This module formalizes Section 2.2 ($\mathcal{A}$-grammars, Semi-Thue derivations, minimal
derivation lengths, and generated languages) of Tim S. Lyon, *"Nested Sequents for Intuitionistic
Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.ProdRule`, `Papers.arxiv_2210_17139.grammar`: Production rules
  $x \longrightarrow s$ and the $\mathcal{A}$-grammar $g(\mathcal{A})$.
* `Papers.arxiv_2210_17139.OneStepDerives`, `Papers.arxiv_2210_17139.GrammarDerives`,
  `Papers.arxiv_2210_17139.GrammarDerivesIn`, `Papers.arxiv_2210_17139.derivationLength`:
  One-step, reflexive-transitive, step-indexed, and minimal-length Semi-Thue derivations.
* `Papers.arxiv_2210_17139.grammarLang`, `Papers.arxiv_2210_17139.charLang`: Generated string
  languages $L_{g(\mathcal{A})}(s)$ and $L_{g(\mathcal{A})}(x)$.
* `Papers.arxiv_2210_17139.relStr_of_grammarDerives`: Semantic soundness of grammar derivations
  in bi-relational $(\Sigma, \mathcal{A})$-models.

## Source correspondence

* `def:grammar` (`body-2.tex:66`) -> `ProdRule`, `grammar`, `mem_grammar_iff_and_conv`
* `def:derivation-language` (`body-2.tex:101`) -> `OneStepDerives`, `GrammarDerives`,
  `GrammarDerivesIn`, `derivationLength`, `grammarLang`, `charLang`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Section 2.2: Formal Grammars and Languages -/

/-- A production rule $x \longrightarrow s$ in an $\mathcal{A}$-grammar, consisting of a left-hand
modal character $x \in \Sigma$ and a right-hand string $s \in \Sigma^*$. -/
abbrev ProdRule (α : Type*) := ModalChar α × List (ModalChar α)

/-- The $\mathcal{A}$-grammar $g(\mathcal{A})$ associated with a set $\mathcal{A}$ of axiom
schemas. -/
def grammar {α : Type*} (𝒜 : Set (AxiomSchema α)) : Set (ProdRule α) :=
  {p | AxiomSchema.ipa p.2 p.1 ∈ 𝒜 ∨ AxiomSchema.ipa (strConv p.2) p.1.conv ∈ 𝒜}

/-- Membership of a production rule $x \longrightarrow s$ in $g(\mathcal{A})$. -/
@[simp] theorem mem_grammar_iff {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {s : List (ModalChar α)} :
    (x, s) ∈ grammar 𝒜 ↔
      AxiomSchema.ipa s x ∈ 𝒜 ∨ AxiomSchema.ipa (strConv s) x.conv ∈ 𝒜 :=
  Iff.rfl

/-- An $\mathcal{A}$-grammar is closed under taking the converse of a production rule:
$x \longrightarrow s \in g(\mathcal{A})$ if and only if
$\overline{x} \longrightarrow \overline{s} \in g(\mathcal{A})$. -/
theorem mem_grammar_conv_iff {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {s : List (ModalChar α)} :
    (x.conv, strConv s) ∈ grammar 𝒜 ↔ (x, s) ∈ grammar 𝒜 := by
  simp [grammar, or_comm]

/-- Both $(x \longrightarrow s)$ and $(\overline{x} \longrightarrow \overline{s})$ belong to
$g(\mathcal{A})$ if and only if the corresponding intuitionistic path axiom schema (or its
converse) belongs to $\mathcal{A}$. -/
theorem mem_grammar_iff_and_conv {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {s : List (ModalChar α)} :
    (x, s) ∈ grammar 𝒜 ∧ (x.conv, strConv s) ∈ grammar 𝒜 ↔
      AxiomSchema.ipa s x ∈ 𝒜 ∨ AxiomSchema.ipa (strConv s) x.conv ∈ 𝒜 := by
  rw [mem_grammar_conv_iff, and_self, mem_grammar_iff]

/-- One-step Semi-Thue derivation relation $s \longrightarrow_{g(\mathcal{A})} t$ in the
$\mathcal{A}$-grammar $g(\mathcal{A})$. -/
def OneStepDerives {α : Type*} (𝒜 : Set (AxiomSchema α))
    (s t : List (ModalChar α)) : Prop :=
  ∃ s' t' x r, (x, r) ∈ grammar 𝒜 ∧ s = s' ++ [x] ++ t' ∧ t = s' ++ r ++ t'

/-- Multi-step derivation relation $s \longrightarrow_{g(\mathcal{A})}^* t$, defined as the
reflexive-transitive closure of `OneStepDerives 𝒜`. -/
def GrammarDerives {α : Type*} (𝒜 : Set (AxiomSchema α)) :
    List (ModalChar α) → List (ModalChar α) → Prop :=
  Relation.ReflTransGen (OneStepDerives 𝒜)

/-- Step-indexed grammar derivation relation $s \longrightarrow_{g(\mathcal{A})}^n t$. -/
inductive GrammarDerivesIn {α : Type*} (𝒜 : Set (AxiomSchema α)) :
    ℕ → List (ModalChar α) → List (ModalChar α) → Prop
  | zero (s : List (ModalChar α)) : GrammarDerivesIn 𝒜 0 s s
  | succ {n : ℕ} {s u t : List (ModalChar α)} :
      GrammarDerivesIn 𝒜 n s u → OneStepDerives 𝒜 u t → GrammarDerivesIn 𝒜 (n + 1) s t

/-- Multi-step grammar derivability holds if and only if there exists a step-indexed derivation of
some length $n$. -/
theorem grammarDerives_iff_exists_grammarDerivesIn {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} :
    GrammarDerives 𝒜 s t ↔ ∃ n, GrammarDerivesIn 𝒜 n s t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero s⟩
    | tail _ hstep ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .succ hn hstep⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact .refl
    | succ _ hstep ih => exact .tail ih hstep

/-- Minimal number of one-step derivations needed to derive $t$ from $s$ in $g(\mathcal{A})$. -/
noncomputable def derivationLength {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) : ℕ := by
  classical
  exact Nat.find (grammarDerives_iff_exists_grammarDerivesIn.mp h)

/-- A derivation of $t$ from $s$ is realized in `derivationLength h` steps. -/
theorem grammarDerivesIn_derivationLength {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) :
    GrammarDerivesIn 𝒜 (derivationLength h) s t := by
  classical
  exact Nat.find_spec (grammarDerives_iff_exists_grammarDerivesIn.mp h)

/-- The derivation length is minimal among all step counts deriving $t$ from $s$. -/
theorem derivationLength_le {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) {n : ℕ}
    (hn : GrammarDerivesIn 𝒜 n s t) : derivationLength h ≤ n := by
  classical
  exact Nat.find_le hn

/-- The language
$L_{g(\mathcal{A})}(s) := \{t \in \Sigma^* \mid s \longrightarrow_{g(\mathcal{A})}^* t\}$
of a string $s$ relative to $g(\mathcal{A})$. -/
def grammarLang {α : Type*} (𝒜 : Set (AxiomSchema α))
    (s : List (ModalChar α)) : Set (List (ModalChar α)) :=
  {t | GrammarDerives 𝒜 s t}

/-- The language $L_{g(\mathcal{A})}(x)$ of a single modal character $x \in \Sigma$ relative to
$g(\mathcal{A})$. -/
def charLang {α : Type*} (𝒜 : Set (AxiomSchema α))
    (x : ModalChar α) : Set (List (ModalChar α)) :=
  grammarLang 𝒜 [x]

@[simp] theorem mem_grammarLang_iff {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} : t ∈ grammarLang 𝒜 s ↔ GrammarDerives 𝒜 s t := Iff.rfl

@[simp] theorem mem_charLang_iff {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {t : List (ModalChar α)} :
    t ∈ charLang 𝒜 x ↔ GrammarDerives 𝒜 [x] t := Iff.rfl

/-- Every string belongs to its own grammar language. -/
theorem self_mem_grammarLang {α : Type*} (𝒜 : Set (AxiomSchema α))
    (s : List (ModalChar α)) : s ∈ grammarLang 𝒜 s := .refl

/-- Every singleton character string `[x]` belongs to `charLang 𝒜 x`. -/
theorem singleton_mem_charLang {α : Type*} (𝒜 : Set (AxiomSchema α))
    (x : ModalChar α) : [x] ∈ charLang 𝒜 x := .refl

/-- A production rule $(x, r) \in g(\mathcal{A})$ yields a one-step derivation $[x] \to r$. -/
theorem OneStepDerives.of_rule {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {r : List (ModalChar α)} (h : (x, r) ∈ grammar 𝒜) :
    OneStepDerives 𝒜 [x] r :=
  ⟨[], [], x, r, h, by simp, by simp⟩

/-- One-step grammar derivation is preserved under left concatenation. -/
theorem OneStepDerives.append_left {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (p : List (ModalChar α)) {s t : List (ModalChar α)} (h : OneStepDerives 𝒜 s t) :
    OneStepDerives 𝒜 (p ++ s) (p ++ t) := by
  rcases h with ⟨s', t', x, r, hrule, rfl, rfl⟩
  exact ⟨p ++ s', t', x, r, hrule, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- One-step grammar derivation is preserved under right concatenation. -/
theorem OneStepDerives.append_right {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : OneStepDerives 𝒜 s t) (q : List (ModalChar α)) :
    OneStepDerives 𝒜 (s ++ q) (t ++ q) := by
  rcases h with ⟨s', t', x, r, hrule, rfl, rfl⟩
  exact ⟨s', t' ++ q, x, r, hrule, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- One-step grammar derivation is preserved under string converse. -/
theorem OneStepDerives.strConv {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : OneStepDerives 𝒜 s t) :
    OneStepDerives 𝒜 (Papers.arxiv_2210_17139.strConv s)
      (Papers.arxiv_2210_17139.strConv t) := by
  rcases h with ⟨s', t', x, r, hrule, rfl, rfl⟩
  exact ⟨Papers.arxiv_2210_17139.strConv t', Papers.arxiv_2210_17139.strConv s',
    x.conv, Papers.arxiv_2210_17139.strConv r, mem_grammar_conv_iff.mpr hrule,
    by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Multi-step grammar derivation is preserved under left concatenation. -/
theorem GrammarDerives.append_left {α : Type*} {𝒜 : Set (AxiomSchema α)}
    (p : List (ModalChar α)) {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) :
    GrammarDerives 𝒜 (p ++ s) (p ++ t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (hstep.append_left p)

/-- Multi-step grammar derivation is preserved under right concatenation. -/
theorem GrammarDerives.append_right {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) (q : List (ModalChar α)) :
    GrammarDerives 𝒜 (s ++ q) (t ++ q) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (hstep.append_right q)

/-- Multi-step grammar derivation is compatible with string concatenation on both sides. -/
theorem GrammarDerives.append {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s₁ t₁ s₂ t₂ : List (ModalChar α)}
    (h₁ : GrammarDerives 𝒜 s₁ t₁) (h₂ : GrammarDerives 𝒜 s₂ t₂) :
    GrammarDerives 𝒜 (s₁ ++ s₂) (t₁ ++ t₂) :=
  .trans (h₁.append_right s₂) (h₂.append_left t₁)

/-- Multi-step grammar derivation is preserved under string converse. -/
theorem GrammarDerives.strConv {α : Type*} {𝒜 : Set (AxiomSchema α)}
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t) :
    GrammarDerives 𝒜 (Papers.arxiv_2210_17139.strConv s)
      (Papers.arxiv_2210_17139.strConv t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih hstep.strConv

/-- Semantic soundness of a production rule $(x \longrightarrow r) \in g(\mathcal{A})$ in any
bi-relational $(\Sigma, \mathcal{A})$-model: if $(w, u) \in R_r$, then $(w, u) \in R_x$. -/
theorem relStr_of_prodRule {W P α : Type*} [Preorder W]
    {M : BiRelModel W P α} {𝒜 : Set (AxiomSchema α)} (hM : IsExtModel 𝒜 M)
    {x : ModalChar α} {r : List (ModalChar α)} (hr : (x, r) ∈ grammar 𝒜)
    {w u : W} (hrel : M.relStr r w u) : M.rel x w u := by
  rcases hr with hipa | hipaConv
  · exact hM (.ipa r x) hipa w u hrel
  · have hrelConv : M.relStr (strConv r) u w := (M.relStr_f3 r w u).mp hrel
    exact (M.f3 x w u).mpr (hM (.ipa (strConv r) x.conv) hipaConv u w hrelConv)

/-- Semantic soundness of one-step grammar derivation: if $s \longrightarrow_{g(\mathcal{A})} t$
and $(w, u) \in R_t$, then $(w, u) \in R_s$. -/
theorem relStr_of_oneStepDerives {W P α : Type*} [Preorder W]
    {M : BiRelModel W P α} {𝒜 : Set (AxiomSchema α)} (hM : IsExtModel 𝒜 M)
    {s t : List (ModalChar α)} (h : OneStepDerives 𝒜 s t)
    {w u : W} (hrel : M.relStr t w u) : M.relStr s w u := by
  rcases h with ⟨s', t', x, r, hrule, rfl, rfl⟩
  rcases (M.relStr_append (s' ++ r) t' w u).mp hrel with ⟨v₂, h₁, h₂⟩
  rcases (M.relStr_append s' r w v₂).mp h₁ with ⟨v₁, hs', hr⟩
  have hx : M.relStr [x] v₁ v₂ :=
    (M.relStr_singleton x v₁ v₂).mpr (relStr_of_prodRule hM hrule hr)
  exact (M.relStr_append (s' ++ [x]) t' w u).mpr
    ⟨v₂, (M.relStr_append s' [x] w v₂).mpr ⟨v₁, hs', hx⟩, h₂⟩

/-- Semantic soundness of multi-step grammar derivation: if
$s \longrightarrow_{g(\mathcal{A})}^* t$ and $(w, u) \in R_t$, then $(w, u) \in R_s$. -/
theorem relStr_of_grammarDerives {W P α : Type*} [Preorder W]
    {M : BiRelModel W P α} {𝒜 : Set (AxiomSchema α)} (hM : IsExtModel 𝒜 M)
    {s t : List (ModalChar α)} (h : GrammarDerives 𝒜 s t)
    {w u : W} (hrel : M.relStr t w u) : M.relStr s w u := by
  induction h generalizing w u with
  | refl => exact hrel
  | tail _ hstep ih => exact ih (relStr_of_oneStepDerives hM hstep hrel)

end Papers.arxiv_2210_17139
