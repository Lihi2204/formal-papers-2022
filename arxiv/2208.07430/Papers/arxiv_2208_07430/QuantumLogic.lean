module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Katalin Bimbó,
   "Topological duality for orthomodular lattices", arXiv:2208.07430v2,
   https://arxiv.org/abs/2208.07430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07430.Representation

/-!
# Algebraic and Topological Semantics for Quantum Logic

This module formalizes Section 5 of Joseph McDonald and Katalin Bimbó, *"Topological duality for
orthomodular lattices"* (`arXiv:2208.07430v2`), under standard Lean axioms.

Subsection 5.1 introduces the propositional language $\mathcal{L}_{\mathcal{Q}}$ over a countable
set of propositional variables $\mathit{Var}$ with grammar
$\alpha ::= F \mid p_i \mid \neg\alpha \mid \alpha \wedge \beta$ and presents the binary quantum
logic $\mathcal{Q}$. Subsection 5.2 defines recursive algebraic valuations
$\widehat{v_{\mathfrak{A}}} \colon \mathcal{L}_{\mathcal{Q}} \to \mathfrak{A}$ and semantic
consequence $\models_{\mathbb{OML}_0}$ across the class of all orthomodular lattices, constructs
the Lindenbaum algebra
$\mathfrak{A}_{\mathcal{Q}} = \mathcal{L}_{\mathcal{Q}} / {\equiv_{\mathcal{Q}}}$, and establishes
algebraic soundness and completeness. Subsection 5.3 defines recursive topological valuations
$\widehat{v_{\mathcal{X}}} \colon \mathcal{L}_{\mathcal{Q}} \to \mathcal{CO}(\mathcal{X})^\dagger$
and semantic consequence $\models_{\mathbb{OMS}_0}$ across the class of all orthomodular spaces,
and applies the topological representation and duality results from Section 3 to prove equivalence
of the algebraic and topological consequence relations together with topological soundness and
completeness for $\mathcal{Q}$.

## Main declarations

- `Papers.arxiv_2208_07430.PropVar`, `Papers.arxiv_2208_07430.QFormula`,
  `Papers.arxiv_2208_07430.QFormula.verum`, `Papers.arxiv_2208_07430.QFormula.disj`:
  propositional variables and formulas of $\mathcal{L}_{\mathcal{Q}}$, together with derived
  verum $\neg F$ and De Morgan disjunction $\neg(\neg\alpha \wedge \neg\beta)$.
- `Papers.arxiv_2208_07430.QDerivesRaw`, `Papers.arxiv_2208_07430.QDerives`: the verbatim
  10-clause binary provability relation of Definition 5.2 and the repaired binary provability
  relation adjoining the non-contradiction axiom $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$.
- `Papers.arxiv_2208_07430.evalAlg`, `Papers.arxiv_2208_07430.AlgEntails`: recursive algebraic
  valuations and algebraic semantic consequence $\alpha \models_{\mathbb{OML}_0} \beta$.
- `Papers.arxiv_2208_07430.KleeneChain3`,
  `Papers.arxiv_2208_07430.algEntails_var_conj_neg_falsum`,
  `Papers.arxiv_2208_07430.topEntails_var_conj_neg_falsum`,
  `Papers.arxiv_2208_07430.not_qDerivesRaw_var_conj_neg_falsum`,
  `Papers.arxiv_2208_07430.not_forall_algEntails_imp_qDerivesRaw`,
  `Papers.arxiv_2208_07430.not_forall_topEntails_imp_qDerivesRaw`: the 3-element Kleene chain
  witnessing that $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$ is unprovable in `QDerivesRaw`.
- `Papers.arxiv_2208_07430.QEquiv`, `Papers.arxiv_2208_07430.qEquivSetoid`,
  `Papers.arxiv_2208_07430.LindenbaumQ`,
  `Papers.arxiv_2208_07430.instComplOrthomodularLatticeLindenbaumQ`: the Lindenbaum orthomodular
  lattice $\mathfrak{A}_{\mathcal{Q}}$ of $\mathcal{Q}$.
- `Papers.arxiv_2208_07430.qDerives_iff_algEntails`: algebraic soundness and completeness
  $\alpha \vdash_{\mathcal{Q}} \beta \Leftrightarrow \alpha \models_{\mathbb{OML}_0} \beta$ across
  every universe level.
- `Papers.arxiv_2208_07430.evalTop`, `Papers.arxiv_2208_07430.TopEntails`: recursive
  topological valuations into $\mathcal{CO}(\mathcal{X})^\dagger$ and topological semantic
  consequence $\alpha \models_{\mathbb{OMS}_0} \beta$.
- `Papers.arxiv_2208_07430.algEntails_iff_topEntails`,
  `Papers.arxiv_2208_07430.qDerives_iff_topEntails`: unconditional equivalence
  $\alpha \models_{\mathbb{OML}_0} \beta \Leftrightarrow \alpha \models_{\mathbb{OMS}_0} \beta$
  and topological soundness and completeness
  $\alpha \vdash_{\mathcal{Q}} \beta \Leftrightarrow \alpha \models_{\mathbb{OMS}_0} \beta$.
- `Papers.arxiv_2208_07430.not_qDerives_distrib`,
  `Papers.arxiv_2208_07430.exists_hilbertLp_valuation_not_distrib`: failure of the distributive
  entailment $p_0 \wedge (p_1 \vee p_2) \vdash_{\mathcal{Q}} (p_0 \wedge p_1) \vee (p_0 \wedge p_2)$
  in $\mathcal{Q}$, witnessed both in $\mathrm{OML}_6$ and in the closed-subspace lattice of
  $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

- Definition 5.1: `PropVar`, `QFormula`, `QFormula.verum`, `QFormula.disj`, `QFormula.complexity`.
- Definition 5.2: `QDerivesRaw`, `QDerives`, `QDerivesRaw.toQDerives`, `QDerives.orthomodular`.
- Definition 5.3: `evalAlg`, `evalAlg_falsum`, `evalAlg_var`, `evalAlg_neg`, `evalAlg_conj`.
- Definition 5.4: `AlgEntails`, `algEntails_iff_forall_reducedOrthomodularLattice`.
- Theorem 5.5: `QDerivesRaw.sound_algEntails`, `KleeneChain3`,
  `not_forall_algEntails_imp_qDerivesRaw`, `QEquiv`, `qEquivSetoid`, `LindenbaumQ`,
  `LindenbaumQ.mk_le_mk_iff`, `instComplOrthomodularLatticeLindenbaumQ`,
  `LindenbaumQ.evalAlg_canonicalVal`, `qDerives_iff_algEntails`.
- Definition 5.6: `evalTop`, `evalTop_falsum_coe`, `evalTop_var`, `evalTop_neg_coe`,
  `evalTop_conj_coe`, `evalTop_eq_evalAlg`.
- Definition 5.7: `TopEntails`, `topEntails_iff_forall_isClopenOrthoStable`.
- Theorem 5.8: `QDerivesRaw.sound_topEntails`, `not_forall_topEntails_imp_qDerivesRaw`,
  `algEntails_iff_topEntails`, `qDerives_iff_topEntails`.
-/

public section

namespace Papers.arxiv_2208_07430

universe u v

/-! ### Subsection 5.1: The language $\mathcal{L}_{\mathcal{Q}}$ and quantum logic $\mathcal{Q}$ -/

/-- Countable type of propositional variables $\mathit{Var} = \{p_0, p_1, \dots\}$ for the quantum
propositional language $\mathcal{L}_{\mathcal{Q}}$. -/
abbrev PropVar : Type := ℕ

/-- Formulas of the quantum propositional language $\mathcal{L}_{\mathcal{Q}}$, generated from the
falsum constant $F$ and countable propositional variables $p_i$ by orthonegation $\neg\alpha$ and
binary conjunction $\alpha \wedge \beta$. -/
inductive QFormula : Type
  /-- Falsum constant $F$. -/
  | falsum : QFormula
  /-- Propositional variable $p_i \in \mathit{Var}$. -/
  | var (i : ℕ) : QFormula
  /-- Orthonegation $\neg\alpha$. -/
  | neg (α : QFormula) : QFormula
  /-- Binary conjunction $\alpha \wedge \beta$. -/
  | conj (α β : QFormula) : QFormula
  deriving DecidableEq

namespace QFormula

/-- Default inhabitant `falsum` of `QFormula`. -/
instance instInhabited : Inhabited QFormula := ⟨.falsum⟩

/-- Verum constant $T := \neg F$ in $\mathcal{L}_{\mathcal{Q}}$. -/
@[expose] def verum : QFormula := .neg .falsum
/-- Definitional unfolding of `QFormula.verum`. -/
lemma verum_def : verum = .neg .falsum := rfl

/-- De Morgan disjunction $\alpha \vee \beta := \neg(\neg\alpha \wedge \neg\beta)$ in
$\mathcal{L}_{\mathcal{Q}}$. -/
@[expose] def disj (α β : QFormula) : QFormula := .neg (.conj (.neg α) (.neg β))
/-- Definitional unfolding of `QFormula.disj`. -/
lemma disj_def (α β : QFormula) : α.disj β = .neg (.conj (.neg α) (.neg β)) := rfl

/-- Connective complexity (number of unary and binary connectives) of an
$\mathcal{L}_{\mathcal{Q}}$-formula. -/
@[expose] def complexity : QFormula → ℕ
  | .falsum => 0
  | .var _ => 0
  | .neg α => α.complexity + 1
  | .conj α β => α.complexity + β.complexity + 1

/-- Complexity of `falsum` is `0`. -/
@[simp, grind =] lemma complexity_falsum : complexity .falsum = 0 := rfl
/-- Complexity of any propositional variable `var i` is `0`. -/
@[simp, grind =] lemma complexity_var (i : ℕ) : complexity (.var i) = 0 := rfl
/-- Complexity of `neg α` is `α.complexity + 1`. -/
@[simp, grind =] lemma complexity_neg (α : QFormula) : complexity (.neg α) = α.complexity + 1 := rfl
/-- Complexity of `conj α β` is `α.complexity + β.complexity + 1`. -/
@[simp, grind =] lemma complexity_conj (α β : QFormula) :
    complexity (.conj α β) = α.complexity + β.complexity + 1 := rfl

/-- Syntactic predicate holding for formulas of $\mathcal{L}_{\mathcal{Q}}$ in which `falsum` does
not occur. -/
@[expose] def IsFalsumFree : QFormula → Prop
  | .falsum => False
  | .var _ => True
  | .neg α => α.IsFalsumFree
  | .conj α β => α.IsFalsumFree ∧ β.IsFalsumFree

/-- `falsum` is not falsum-free. -/
@[simp, grind =] lemma isFalsumFree_falsum : IsFalsumFree .falsum ↔ False := Iff.rfl
/-- Every propositional variable `var i` is falsum-free. -/
@[simp, grind =] lemma isFalsumFree_var (i : ℕ) : IsFalsumFree (.var i) ↔ True := Iff.rfl
/-- `neg α` is falsum-free iff `α` is falsum-free. -/
@[simp, grind =] lemma isFalsumFree_neg (α : QFormula) :
    IsFalsumFree (.neg α) ↔ α.IsFalsumFree := Iff.rfl
/-- `conj α β` is falsum-free iff both `α` and `β` are falsum-free. -/
@[simp, grind =] lemma isFalsumFree_conj (α β : QFormula) :
    IsFalsumFree (.conj α β) ↔ α.IsFalsumFree ∧ β.IsFalsumFree := Iff.rfl

end QFormula

/-- Verbatim 10-clause binary provability relation $\alpha \vdash_{\mathcal{Q}} \beta$ generated by
identity, ex falso quodlibet, conjunction eliminations, double-negation introduction and
elimination, contraposition, cut, conjunction introduction, and orthomodular cancellation, prior to
adjoining the non-contradiction axiom $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$. -/
inductive QDerivesRaw : QFormula → QFormula → Prop
  /-- Identity axiom: $\alpha \vdash_{\mathcal{Q}} \alpha$. -/
  | refl (α : QFormula) : QDerivesRaw α α
  /-- Ex falso quodlibet: $F \vdash_{\mathcal{Q}} \beta$. -/
  | falsum_left (β : QFormula) : QDerivesRaw .falsum β
  /-- Left conjunction elimination: $\alpha \wedge \beta \vdash_{\mathcal{Q}} \alpha$. -/
  | conj_elim_left (α β : QFormula) : QDerivesRaw (.conj α β) α
  /-- Right conjunction elimination: $\alpha \wedge \beta \vdash_{\mathcal{Q}} \beta$. -/
  | conj_elim_right (α β : QFormula) : QDerivesRaw (.conj α β) β
  /-- Double negation introduction: $\alpha \vdash_{\mathcal{Q}} \neg\neg\alpha$. -/
  | double_neg_intro (α : QFormula) : QDerivesRaw α (.neg (.neg α))
  /-- Double negation elimination: $\neg\neg\alpha \vdash_{\mathcal{Q}} \alpha$. -/
  | double_neg_elim (α : QFormula) : QDerivesRaw (.neg (.neg α)) α
  /-- Contraposition rule: $\alpha \vdash_{\mathcal{Q}} \beta /
  \neg\beta \vdash_{\mathcal{Q}} \neg\alpha$. -/
  | contrapose {α β : QFormula} : QDerivesRaw α β → QDerivesRaw (.neg β) (.neg α)
  /-- Cut rule: $\alpha \vdash_{\mathcal{Q}} \beta, \beta \vdash_{\mathcal{Q}} \gamma /
  \alpha \vdash_{\mathcal{Q}} \gamma$. -/
  | cut {α β γ : QFormula} : QDerivesRaw α β → QDerivesRaw β γ → QDerivesRaw α γ
  /-- Conjunction introduction: $\alpha \vdash_{\mathcal{Q}} \beta,
  \alpha \vdash_{\mathcal{Q}} \gamma / \alpha \vdash_{\mathcal{Q}} \beta \wedge \gamma$. -/
  | conj_intro {α β γ : QFormula} :
      QDerivesRaw α β → QDerivesRaw α γ → QDerivesRaw α (.conj β γ)
  /-- Orthomodular cancellation rule: $\alpha \vdash_{\mathcal{Q}} \beta,
  \neg\alpha \wedge \beta \vdash_{\mathcal{Q}} F / \beta \vdash_{\mathcal{Q}} \alpha$. -/
  | orthomodular_rule {α β : QFormula} :
      QDerivesRaw α β → QDerivesRaw (.conj (.neg α) β) .falsum → QDerivesRaw β α

/-- Binary provability relation $\alpha \vdash_{\mathcal{Q}} \beta$ of the quantum logic
$\mathcal{Q}$, generated by identity, ex falso quodlibet, conjunction eliminations, double-negation
introduction and elimination, non-contradiction $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$,
contraposition, cut, conjunction introduction, and orthomodular cancellation. -/
inductive QDerives : QFormula → QFormula → Prop
  /-- Identity axiom: $\alpha \vdash_{\mathcal{Q}} \alpha$. -/
  | refl (α : QFormula) : QDerives α α
  /-- Ex falso quodlibet: $F \vdash_{\mathcal{Q}} \beta$. -/
  | falsum_left (β : QFormula) : QDerives .falsum β
  /-- Left conjunction elimination: $\alpha \wedge \beta \vdash_{\mathcal{Q}} \alpha$. -/
  | conj_elim_left (α β : QFormula) : QDerives (.conj α β) α
  /-- Right conjunction elimination: $\alpha \wedge \beta \vdash_{\mathcal{Q}} \beta$. -/
  | conj_elim_right (α β : QFormula) : QDerives (.conj α β) β
  /-- Double negation introduction: $\alpha \vdash_{\mathcal{Q}} \neg\neg\alpha$. -/
  | double_neg_intro (α : QFormula) : QDerives α (.neg (.neg α))
  /-- Double negation elimination: $\neg\neg\alpha \vdash_{\mathcal{Q}} \alpha$. -/
  | double_neg_elim (α : QFormula) : QDerives (.neg (.neg α)) α
  /-- Non-contradiction axiom: $\alpha \wedge \neg\alpha \vdash_{\mathcal{Q}} F$. -/
  | conj_neg_falsum (α : QFormula) : QDerives (.conj α (.neg α)) .falsum
  /-- Contraposition rule: $\alpha \vdash_{\mathcal{Q}} \beta /
  \neg\beta \vdash_{\mathcal{Q}} \neg\alpha$. -/
  | contrapose {α β : QFormula} : QDerives α β → QDerives (.neg β) (.neg α)
  /-- Cut rule: $\alpha \vdash_{\mathcal{Q}} \beta, \beta \vdash_{\mathcal{Q}} \gamma /
  \alpha \vdash_{\mathcal{Q}} \gamma$. -/
  | cut {α β γ : QFormula} : QDerives α β → QDerives β γ → QDerives α γ
  /-- Conjunction introduction: $\alpha \vdash_{\mathcal{Q}} \beta,
  \alpha \vdash_{\mathcal{Q}} \gamma / \alpha \vdash_{\mathcal{Q}} \beta \wedge \gamma$. -/
  | conj_intro {α β γ : QFormula} : QDerives α β → QDerives α γ → QDerives α (.conj β γ)
  /-- Orthomodular cancellation rule: $\alpha \vdash_{\mathcal{Q}} \beta,
  \neg\alpha \wedge \beta \vdash_{\mathcal{Q}} F / \beta \vdash_{\mathcal{Q}} \alpha$. -/
  | orthomodular_rule {α β : QFormula} :
      QDerives α β → QDerives (.conj (.neg α) β) .falsum → QDerives β α

/-- Every derivation in `QDerivesRaw` is a derivation in `QDerives`. -/
theorem QDerivesRaw.toQDerives {α β : QFormula} (h : QDerivesRaw α β) : QDerives α β := by
  induction h with
  | refl α => exact .refl α
  | falsum_left β => exact .falsum_left β
  | conj_elim_left α β => exact .conj_elim_left α β
  | conj_elim_right α β => exact .conj_elim_right α β
  | double_neg_intro α => exact .double_neg_intro α
  | double_neg_elim α => exact .double_neg_elim α
  | contrapose _ ih => exact .contrapose ih
  | cut _ _ ih₁ ih₂ => exact .cut ih₁ ih₂
  | conj_intro _ _ ih₁ ih₂ => exact .conj_intro ih₁ ih₂
  | orthomodular_rule _ _ ih₁ ih₂ => exact .orthomodular_rule ih₁ ih₂

namespace QDerives

/-- Every formula entails verum: $\alpha \vdash_{\mathcal{Q}} \neg F$. -/
theorem right_verum (α : QFormula) : QDerives α .verum :=
  .cut (.double_neg_intro α) (.contrapose (.falsum_left (.neg α)))
/-- Commutativity of conjunction: $\alpha \wedge \beta \vdash_{\mathcal{Q}} \beta \wedge \alpha$. -/
theorem conj_comm (α β : QFormula) : QDerives (.conj α β) (.conj β α) :=
  .conj_intro (.conj_elim_right α β) (.conj_elim_left α β)
/-- Left non-contradiction law: $\neg\alpha \wedge \alpha \vdash_{\mathcal{Q}} F$. -/
theorem neg_conj_falsum (α : QFormula) : QDerives (.conj (.neg α) α) .falsum :=
  .cut (conj_comm (.neg α) α) (.conj_neg_falsum α)

/-- Monotonicity of conjunction in both arguments. -/
theorem conj_mono {α₁ α₂ β₁ β₂ : QFormula} (hα : QDerives α₁ α₂) (hβ : QDerives β₁ β₂) :
    QDerives (.conj α₁ β₁) (.conj α₂ β₂) :=
  .conj_intro (.cut (.conj_elim_left α₁ β₁) hα) (.cut (.conj_elim_right α₁ β₁) hβ)

/-- Left disjunction introduction: $\alpha \vdash_{\mathcal{Q}} \alpha \vee \beta$. -/
theorem disj_intro_left (α β : QFormula) : QDerives α (α.disj β) :=
  .cut (.double_neg_intro α) (.contrapose (.conj_elim_left (.neg α) (.neg β)))
/-- Right disjunction introduction: $\beta \vdash_{\mathcal{Q}} \alpha \vee \beta$. -/
theorem disj_intro_right (α β : QFormula) : QDerives β (α.disj β) :=
  .cut (.double_neg_intro β) (.contrapose (.conj_elim_right (.neg α) (.neg β)))

/-- Disjunction elimination (case analysis) in $\mathcal{Q}$. -/
theorem disj_elim {α β γ : QFormula} (hα : QDerives α γ) (hβ : QDerives β γ) :
    QDerives (α.disj β) γ :=
  .cut (.contrapose (.conj_intro (.contrapose hα) (.contrapose hβ))) (.double_neg_elim γ)

/-- Law of excluded middle in $\mathcal{Q}$: $\neg F \vdash_{\mathcal{Q}} \alpha \vee \neg\alpha$.
-/
theorem excluded_middle (α : QFormula) : QDerives .verum (α.disj (.neg α)) :=
  .contrapose (.conj_neg_falsum (.neg α))

/-- Syntactic Husimi orthomodular rule in $\mathcal{Q}$: whenever
$\alpha \vdash_{\mathcal{Q}} \beta$, one has
$\beta \vdash_{\mathcal{Q}} \alpha \vee (\neg\alpha \wedge \beta)$. -/
theorem orthomodular {α β : QFormula} (h : QDerives α β) :
    QDerives β (α.disj (.conj (.neg α) β)) := by
  let δ : QFormula := α.disj (.conj (.neg α) β)
  have hδβ : QDerives δ β := disj_elim h (.conj_elim_right (.neg α) β)
  have hbody : QDerives (.conj (.neg δ) β) (.conj (.neg α) (.neg (.conj (.neg α) β))) :=
    .cut (.conj_elim_left (.neg δ) β) (.double_neg_elim _)
  have hnegα : QDerives (.conj (.neg δ) β) (.neg α) :=
    .cut hbody (.conj_elim_left (.neg α) (.neg (.conj (.neg α) β)))
  have hneg_rem : QDerives (.conj (.neg δ) β) (.neg (.conj (.neg α) β)) :=
    .cut hbody (.conj_elim_right (.neg α) (.neg (.conj (.neg α) β)))
  have hrem : QDerives (.conj (.neg δ) β) (.conj (.neg α) β) :=
    .conj_intro hnegα (.conj_elim_right (.neg δ) β)
  have hbot : QDerives (.conj (.neg δ) β) .falsum :=
    .cut (.conj_intro hrem hneg_rem) (.conj_neg_falsum (.conj (.neg α) β))
  exact .orthomodular_rule hδβ hbot

/-- One-way lattice sub-distributivity
$(\alpha \wedge \beta) \vee (\alpha \wedge \gamma) \vdash_{\mathcal{Q}}
\alpha \wedge (\beta \vee \gamma)$, valid in all ortholattices and derivable in $\mathcal{Q}$. -/
theorem disj_conj_derives_conj_disj (α β γ : QFormula) :
    QDerives ((QFormula.conj α β).disj (.conj α γ)) (.conj α (β.disj γ)) :=
  .conj_intro
    (disj_elim (.conj_elim_left α β) (.conj_elim_left α γ))
    (disj_elim
      (.cut (.conj_elim_right α β) (disj_intro_left β γ))
      (.cut (.conj_elim_right α γ) (disj_intro_right β γ)))

end QDerives

/-! ### Subsection 5.2: Algebraic semantics and Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$ -/

/-- Recursive extension
$\widehat{v_{\mathfrak{A}}} \colon \mathcal{L}_{\mathcal{Q}} \to \mathfrak{A}$ of an atomic
valuation $v \colon \mathit{Var} \to A$ into an orthomodular lattice $A$. -/
@[expose] def evalAlg {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A) : QFormula → A
  | .falsum => ⊥
  | .var i => v i
  | .neg α => (evalAlg v α)ᶜ
  | .conj α β => evalAlg v α ⊓ evalAlg v β

/-- Algebraic valuation of `falsum` is `⊥`. -/
@[simp, grind =] lemma evalAlg_falsum {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A) :
    evalAlg v .falsum = ⊥ := rfl
/-- Algebraic valuation of `var i` is `v i`. -/
@[simp, grind =] lemma evalAlg_var {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A) (i : ℕ) :
    evalAlg v (.var i) = v i := rfl
/-- Algebraic valuation of `neg α` is `(evalAlg v α)ᶜ`. -/
@[simp, grind =] lemma evalAlg_neg {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A)
    (α : QFormula) : evalAlg v (.neg α) = (evalAlg v α)ᶜ := rfl
/-- Algebraic valuation of `conj α β` is `evalAlg v α ⊓ evalAlg v β`. -/
@[simp, grind =] lemma evalAlg_conj {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A)
    (α β : QFormula) : evalAlg v (.conj α β) = evalAlg v α ⊓ evalAlg v β := rfl

/-- Algebraic valuation of `verum` is `⊤`. -/
@[simp] theorem evalAlg_verum {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A) :
    evalAlg v .verum = ⊤ := by
  rw [QFormula.verum_def, evalAlg_neg, evalAlg_falsum, Ortholattice.compl_bot]

/-- Algebraic valuation of De Morgan disjunction `α.disj β` is `evalAlg v α ⊔ evalAlg v β`. -/
@[simp] theorem evalAlg_disj {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A)
    (α β : QFormula) : evalAlg v (α.disj β) = evalAlg v α ⊔ evalAlg v β := by
  rw [QFormula.disj_def, evalAlg_neg, evalAlg_conj, evalAlg_neg, evalAlg_neg,
    ← sup_eq_compl_inf_compl_of_ortholattice]

/-- Algebraic semantic consequence $\alpha \models_{\mathbb{OML}_0} \beta$: for every orthomodular
lattice $A$ (in universe `u`) and every atomic valuation $v \colon \mathit{Var} \to A$,
$\widehat{v}(\alpha) \leq \widehat{v}(\beta)$. -/
@[expose] def AlgEntails (α β : QFormula) : Prop :=
  ∀ (A : Type u) [ComplOrthomodularLattice A] (v : ℕ → A), evalAlg v α ≤ evalAlg v β

/-- Definitional unfolding of `AlgEntails`. -/
lemma algEntails_def (α β : QFormula) :
    AlgEntails.{u} α β =
      ∀ (A : Type u) [ComplOrthomodularLattice A] (v : ℕ → A), evalAlg v α ≤ evalAlg v β := rfl

/-- Equivalence unpacking `AlgEntails.{u} α β`. -/
lemma algEntails_iff {α β : QFormula} :
    AlgEntails.{u} α β ↔
      ∀ (A : Type u) [ComplOrthomodularLattice A] (v : ℕ → A), evalAlg v α ≤ evalAlg v β :=
  Iff.rfl

/-- Equivalence between `AlgEntails` and semantic consequence quantified over reduced-signature
orthomodular lattices $\langle A; \cdot, -, 0 \rangle$. -/
theorem algEntails_iff_forall_reducedOrthomodularLattice {α β : QFormula} :
    AlgEntails.{u} α β ↔
      ∀ (A : Type u) [inst : ReducedOrthomodularLattice A] (v : ℕ → A),
        @evalAlg A (@ReducedOrthomodularLattice.toComplOrthomodularLattice A inst) v α ≤
          @evalAlg A (@ReducedOrthomodularLattice.toComplOrthomodularLattice A inst) v β := by
  constructor
  · intro h A inst v
    exact @h A (@ReducedOrthomodularLattice.toComplOrthomodularLattice A inst) v
  · intro h A inst v
    have h' := @h A (@ReducedOrthomodularLattice.ofComplOrthomodularLattice A inst) v
    rwa [ReducedOrthomodularLattice.toComplOrthomodularLattice_ofComplOrthomodularLattice] at h'

/-- Soundness of `QDerives` with respect to every orthomodular lattice valuation. -/
theorem QDerives.evalAlg_le {A : Type u} [ComplOrthomodularLattice A] (v : ℕ → A)
    {α β : QFormula} (h : QDerives α β) : evalAlg v α ≤ evalAlg v β := by
  induction h with
  | refl _ => exact le_rfl
  | falsum_left _ => exact bot_le
  | conj_elim_left _ _ => exact inf_le_left
  | conj_elim_right _ _ => exact inf_le_right
  | double_neg_intro α => exact (Ortholattice.compl_compl (evalAlg v α)).ge
  | double_neg_elim α => exact (Ortholattice.compl_compl (evalAlg v α)).le
  | conj_neg_falsum α => exact (Ortholattice.inf_compl_eq_bot (evalAlg v α)).le
  | contrapose _ ih => exact Ortholattice.compl_anti ih
  | cut _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | conj_intro _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | orthomodular_rule _ _ ih₁ ih₂ =>
      have hbot : (evalAlg v _)ᶜ ⊓ evalAlg v _ = ⊥ := le_bot_iff.mp ih₂
      have heq : evalAlg v _ = evalAlg v _ :=
        (orthomodular_iff_eq_of_le_of_compl_inf_eq_bot.mp fun x y hxy ↦ by
          rw [inf_comm]; exact ComplOrthomodularLattice.orthomodular hxy) _ _ ih₁ hbot
      exact heq.ge

/-- Algebraic soundness of `QDerives`: $\alpha \vdash_{\mathcal{Q}} \beta$ implies
$\alpha \models_{\mathbb{OML}_0} \beta$. -/
theorem QDerives.sound_algEntails {α β : QFormula} (h : QDerives α β) : AlgEntails.{u} α β :=
  fun _ _ v ↦ h.evalAlg_le v

/-- Algebraic soundness of the verbatim system `QDerivesRaw`. -/
theorem QDerivesRaw.sound_algEntails {α β : QFormula} (h : QDerivesRaw α β) :
    AlgEntails.{u} α β :=
  h.toQDerives.sound_algEntails

/-- Non-contradiction holds semantically in every orthomodular lattice:
$\alpha \wedge \neg\alpha \models_{\mathbb{OML}_0} F$. -/
theorem algEntails_conj_neg_falsum (α : QFormula) :
    AlgEntails.{u} (.conj α (.neg α)) .falsum :=
  (QDerives.conj_neg_falsum α).sound_algEntails

/-- Concrete variable instance $p_0 \wedge \neg p_0 \models_{\mathbb{OML}_0} F$. -/
theorem algEntails_var_conj_neg_falsum :
    AlgEntails.{u} (.conj (.var 0) (.neg (.var 0))) .falsum :=
  algEntails_conj_neg_falsum (.var 0)

/-! #### Counterexample to completeness of the verbatim 10-clause system `QDerivesRaw` -/

/-- The 3-element Kleene chain $K_3 = \{0 < m < 1\}$ equipped with binary meet $\min$ and
order-reversing involution $\neg 0 = 1$, $\neg m = m$, $\neg 1 = 0$. -/
inductive KleeneChain3 : Type
  /-- Least element $0$. -/
  | zero : KleeneChain3
  /-- Self-conjugate middle element $m = \neg m$. -/
  | mid : KleeneChain3
  /-- Greatest element $1$. -/
  | one : KleeneChain3
  deriving DecidableEq

namespace KleeneChain3

/-- Explicit three-element `Fintype` enumeration of `KleeneChain3`. -/
instance instFintype : Fintype KleeneChain3 where
  elems := ⟨([zero, mid, one] : List KleeneChain3), by decide⟩
  complete x := by cases x <;> decide

/-- `KleeneChain3` has exactly three elements. -/
@[simp] theorem card_eq_three : Fintype.card KleeneChain3 = 3 := rfl

/-- Rank embedding `KleeneChain3 → Fin 3` determining the chain order $0 < m < 1$. -/
@[expose] def toFin3 : KleeneChain3 → Fin 3
  | .zero => 0
  | .mid => 1
  | .one => 2

/-- De Morgan / Kleene involution on `KleeneChain3` fixing `mid` and swapping `zero` and `one`. -/
@[expose] def inv : KleeneChain3 → KleeneChain3
  | .zero => .one
  | .mid => .mid
  | .one => .zero

/-- Bounded distributive lattice and involution structure on `KleeneChain3`. -/
instance instDistribLattice : DistribLattice KleeneChain3 where
  le x y := toFin3 x ≤ toFin3 y
  lt x y := toFin3 x < toFin3 y
  sup x y := if toFin3 x ≤ toFin3 y then y else x
  inf x y := if toFin3 x ≤ toFin3 y then x else y
  le_refl x := le_refl (toFin3 x)
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Bounded order on `KleeneChain3` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder KleeneChain3 where
  bot := .zero
  top := .one
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- Decidability of `≤` on `KleeneChain3`. -/
instance instDecidableLE : DecidableLE KleeneChain3 :=
  fun x y ↦ inferInstanceAs (Decidable (toFin3 x ≤ toFin3 y))

/-- Recursive evaluation of $\mathcal{L}_{\mathcal{Q}}$-formulas in `KleeneChain3`. -/
@[expose] def eval (v : ℕ → KleeneChain3) : QFormula → KleeneChain3
  | .falsum => .zero
  | .var i => v i
  | .neg α => inv (eval v α)
  | .conj α β => eval v α ⊓ eval v β

/-- Evaluation of `falsum` in `KleeneChain3` is `zero`. -/
@[simp, grind =] lemma eval_falsum (v : ℕ → KleeneChain3) : eval v .falsum = .zero := rfl
/-- Evaluation of `var i` in `KleeneChain3` is `v i`. -/
@[simp, grind =] lemma eval_var (v : ℕ → KleeneChain3) (i : ℕ) : eval v (.var i) = v i := rfl
/-- Evaluation of `neg α` in `KleeneChain3` is `inv (eval v α)`. -/
@[simp, grind =] lemma eval_neg (v : ℕ → KleeneChain3) (α : QFormula) :
    eval v (.neg α) = inv (eval v α) := rfl
/-- Evaluation of `conj α β` in `KleeneChain3` is `eval v α ⊓ eval v β`. -/
@[simp, grind =] lemma eval_conj (v : ℕ → KleeneChain3) (α β : QFormula) :
    eval v (.conj α β) = eval v α ⊓ eval v β := rfl

/-- Involution on `KleeneChain3` is involutive: `inv (inv x) = x`. -/
@[simp] theorem inv_inv (x : KleeneChain3) : inv (inv x) = x := by cases x <;> rfl

/-- Involution on `KleeneChain3` reverses the chain order. -/
theorem inv_anti {x y : KleeneChain3} (h : x ≤ y) : inv y ≤ inv x := by
  revert h; cases x <;> cases y <;> decide

/-- `KleeneChain3` satisfies the orthomodular cancellation quasi-inequation
$x \leq y \wedge \min(\neg x, y) \leq 0 \Rightarrow y \leq x$. -/
theorem orthomodular_cancel {x y : KleeneChain3} (h₁ : x ≤ y) (h₂ : inv x ⊓ y ≤ .zero) :
    y ≤ x := by
  revert h₁ h₂; cases x <;> cases y <;> decide

/-- Under the constant valuation assigning `mid` to every variable, every falsum-free formula
evaluates to `mid`. -/
theorem eval_const_mid_of_isFalsumFree {α : QFormula} (hα : α.IsFalsumFree) :
    eval (fun _ ↦ .mid) α = .mid := by
  induction α with
  | falsum => exact False.elim hα
  | var _ => rfl
  | neg α ih =>
      rw [eval_neg, ih hα]
      rfl
  | conj α β ihα ihβ =>
      rw [eval_conj, ihα hα.1, ihβ hα.2]
      decide

end KleeneChain3

/-- Every derivation in `QDerivesRaw` preserves `≤` on `KleeneChain3` under all valuations. -/
theorem QDerivesRaw.kleeneChain3_eval_le {α β : QFormula} (h : QDerivesRaw α β)
    (v : ℕ → KleeneChain3) : KleeneChain3.eval v α ≤ KleeneChain3.eval v β := by
  induction h with
  | refl _ => exact le_rfl
  | falsum_left _ => exact bot_le
  | conj_elim_left _ _ => exact inf_le_left
  | conj_elim_right _ _ => exact inf_le_right
  | double_neg_intro α => exact (KleeneChain3.inv_inv (KleeneChain3.eval v α)).ge
  | double_neg_elim α => exact (KleeneChain3.inv_inv (KleeneChain3.eval v α)).le
  | contrapose _ ih => exact KleeneChain3.inv_anti ih
  | cut _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | conj_intro _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | orthomodular_rule _ _ ih₁ ih₂ => exact KleeneChain3.orthomodular_cancel ih₁ ih₂

/-- No falsum-free formula derives `falsum` in the verbatim 10-clause system `QDerivesRaw`. -/
theorem not_qDerivesRaw_falsum_of_isFalsumFree {α : QFormula} (hα : α.IsFalsumFree) :
    ¬ QDerivesRaw α .falsum := by
  intro h
  have hle := h.kleeneChain3_eval_le (fun _ ↦ .mid)
  rw [KleeneChain3.eval_const_mid_of_isFalsumFree hα, KleeneChain3.eval_falsum] at hle
  exact absurd hle (by decide)

/-- For every propositional variable $p_i$, the contradiction $p_i \wedge \neg p_i$ does not
derive $F$ in `QDerivesRaw`. -/
theorem not_qDerivesRaw_var_conj_neg_falsum_of_index (i : ℕ) :
    ¬ QDerivesRaw (.conj (.var i) (.neg (.var i))) .falsum :=
  not_qDerivesRaw_falsum_of_isFalsumFree ⟨trivial, trivial⟩

/-- Concrete unprovability witness $p_0 \wedge \neg p_0 \not\vdash F$ in `QDerivesRaw`. -/
theorem not_qDerivesRaw_var_conj_neg_falsum :
    ¬ QDerivesRaw (.conj (.var 0) (.neg (.var 0))) .falsum :=
  not_qDerivesRaw_var_conj_neg_falsum_of_index 0

/-- Neither excluded middle $\neg F \vdash p_0 \vee \neg p_0$ nor Husimi's orthomodular law
$p_0 \vdash (p_0 \wedge p_1) \vee (\neg(p_0 \wedge p_1) \wedge p_0)$ is derivable in
`QDerivesRaw`. -/
theorem not_qDerivesRaw_excluded_middle_and_orthomodular :
    ¬ QDerivesRaw .verum ((QFormula.var 0).disj (.neg (.var 0))) ∧
      ¬ QDerivesRaw (.var 0)
        ((QFormula.conj (.var 0) (.var 1)).disj
          (.conj (.neg (.conj (.var 0) (.var 1))) (.var 0))) := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · have hle := h₁.kleeneChain3_eval_le (fun _ ↦ .mid)
    exact absurd hle (by decide)
  · have hle := h₂.kleeneChain3_eval_le (fun i ↦ if i = 0 then .one else .mid)
    exact absurd hle (by decide)

/-- Incompleteness of the verbatim 10-clause system `QDerivesRaw` with respect to algebraic
semantics $\models_{\mathbb{OML}_0}$. -/
theorem not_forall_algEntails_imp_qDerivesRaw :
    ¬ ∀ α β : QFormula, AlgEntails.{u} α β → QDerivesRaw α β := fun h ↦
  not_qDerivesRaw_var_conj_neg_falsum (h _ _ algEntails_var_conj_neg_falsum)

/-! #### Construction of the Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$ and completeness -/

/-- Provable equivalence relation $\alpha \equiv_{\mathcal{Q}} \beta$ on
$\mathcal{L}_{\mathcal{Q}}$-formulas, holding iff $\alpha \vdash_{\mathcal{Q}} \beta$ and
$\beta \vdash_{\mathcal{Q}} \alpha$. -/
@[expose] def QEquiv (α β : QFormula) : Prop := QDerives α β ∧ QDerives β α

/-- Definitional unfolding of `QEquiv`. -/
lemma qEquiv_def (α β : QFormula) : QEquiv α β = (QDerives α β ∧ QDerives β α) := rfl
/-- Equivalence unpacking `QEquiv α β`. -/
@[grind =] lemma qEquiv_iff {α β : QFormula} :
    QEquiv α β ↔ QDerives α β ∧ QDerives β α := Iff.rfl

namespace QEquiv

/-- Reflexivity of provable equivalence $\equiv_{\mathcal{Q}}$. -/
theorem refl (α : QFormula) : QEquiv α α := ⟨.refl α, .refl α⟩

/-- Symmetry of provable equivalence $\equiv_{\mathcal{Q}}$. -/
theorem symm {α β : QFormula} (h : QEquiv α β) : QEquiv β α := ⟨h.2, h.1⟩

/-- Transitivity of provable equivalence $\equiv_{\mathcal{Q}}$. -/
theorem trans {α β γ : QFormula} (h₁ : QEquiv α β) (h₂ : QEquiv β γ) : QEquiv α γ :=
  ⟨.cut h₁.1 h₂.1, .cut h₂.2 h₁.2⟩

/-- Congruence of $\equiv_{\mathcal{Q}}$ under orthonegation $\neg$. -/
theorem neg {α β : QFormula} (h : QEquiv α β) : QEquiv (.neg α) (.neg β) :=
  ⟨.contrapose h.2, .contrapose h.1⟩

/-- Congruence of $\equiv_{\mathcal{Q}}$ under binary conjunction $\wedge$. -/
theorem conj {α₁ α₂ β₁ β₂ : QFormula} (hα : QEquiv α₁ α₂) (hβ : QEquiv β₁ β₂) :
    QEquiv (.conj α₁ β₁) (.conj α₂ β₂) :=
  ⟨QDerives.conj_mono hα.1 hβ.1, QDerives.conj_mono hα.2 hβ.2⟩

end QEquiv

/-- Setoid packaging provable equivalence $\equiv_{\mathcal{Q}}$ on `QFormula`. -/
@[expose] def qEquivSetoid : Setoid QFormula where
  r := QEquiv
  iseqv := ⟨QEquiv.refl, QEquiv.symm, QEquiv.trans⟩

/-- Carrier of the Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}} =
\mathcal{L}_{\mathcal{Q}} / {\equiv_{\mathcal{Q}}}$ of the quantum logic $\mathcal{Q}$. -/
@[expose] def LindenbaumQ : Type := Quotient qEquivSetoid

namespace LindenbaumQ

/-- Equivalence class $[\alpha] \in \mathfrak{A}_{\mathcal{Q}}$ of a formula
$\alpha \in \mathcal{L}_{\mathcal{Q}}$. -/
@[expose] def mk (α : QFormula) : LindenbaumQ := Quotient.mk qEquivSetoid α

/-- Equality of equivalence classes in `LindenbaumQ` reduces to `QEquiv`. -/
@[simp] theorem mk_eq_mk_iff {α β : QFormula} : mk α = mk β ↔ QEquiv α β :=
  Quotient.eq (r := qEquivSetoid)

/-- Quotient induction principle for `LindenbaumQ`. -/
@[elab_as_elim]
protected theorem ind {motive : LindenbaumQ → Prop} (h : ∀ α : QFormula, motive (mk α))
    (x : LindenbaumQ) : motive x :=
  Quotient.ind h x

/-- Binary quotient induction principle for `LindenbaumQ`. -/
@[elab_as_elim]
protected theorem ind₂ {motive : LindenbaumQ → LindenbaumQ → Prop}
    (h : ∀ α β : QFormula, motive (mk α) (mk β)) (x y : LindenbaumQ) : motive x y :=
  Quotient.ind₂ h x y

/-- Partial order $[\alpha] \leq [\beta] \Leftrightarrow \alpha \vdash_{\mathcal{Q}} \beta$ on
`LindenbaumQ`. -/
instance instPartialOrder : PartialOrder LindenbaumQ where
  le := Quotient.lift₂ QDerives fun _ _ _ _ hα hβ ↦
    propext ⟨fun h ↦ .cut hα.2 (.cut h hβ.1), fun h ↦ .cut hα.1 (.cut h hβ.2)⟩
  le_refl := LindenbaumQ.ind fun α ↦ QDerives.refl α
  le_trans x y z := by
    induction x, y using LindenbaumQ.ind₂ with | h α β =>
    induction z using LindenbaumQ.ind with | h γ =>
    exact QDerives.cut
  le_antisymm x y := by
    induction x, y using LindenbaumQ.ind₂ with | h α β =>
    exact fun h₁ h₂ ↦ mk_eq_mk_iff.mpr ⟨h₁, h₂⟩

/-- Order characterization $[\alpha] \leq [\beta] \Leftrightarrow \alpha \vdash_{\mathcal{Q}} \beta$
in the Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$. -/
@[simp, grind =] theorem mk_le_mk_iff {α β : QFormula} : mk α ≤ mk β ↔ QDerives α β := Iff.rfl

/-- Meet-semilattice structure $[\alpha] \cdot [\beta] := [\alpha \wedge \beta]$ on `LindenbaumQ`.
-/
instance instSemilatticeInf : SemilatticeInf LindenbaumQ where
  __ := instPartialOrder
  inf := Quotient.map₂ QFormula.conj fun _ _ hα _ _ hβ ↦ QEquiv.conj hα hβ
  inf_le_left := LindenbaumQ.ind₂ fun α β ↦ QDerives.conj_elim_left α β
  inf_le_right := LindenbaumQ.ind₂ fun α β ↦ QDerives.conj_elim_right α β
  le_inf x y z := by
    induction x, y using LindenbaumQ.ind₂ with | h α β =>
    induction z using LindenbaumQ.ind with | h γ =>
    exact QDerives.conj_intro

/-- Binary meet of equivalence classes: $[\alpha] \sqcap [\beta] = [\alpha \wedge \beta]$. -/
@[simp, grind =] theorem mk_inf_mk (α β : QFormula) : mk α ⊓ mk β = mk (.conj α β) := rfl

/-- Least element $0 := [F]$ of `LindenbaumQ`. -/
instance instOrderBot : OrderBot LindenbaumQ where
  bot := mk .falsum
  bot_le := LindenbaumQ.ind fun β ↦ QDerives.falsum_left β

/-- Bottom element of `LindenbaumQ` is `mk .falsum`. -/
lemma bot_eq_mk_falsum : (⊥ : LindenbaumQ) = mk .falsum := rfl

/-- Orthocomplementation $-[\alpha] := [\neg\alpha]$ on `LindenbaumQ`. -/
instance instCompl : Compl LindenbaumQ where
  compl := Quotient.map QFormula.neg fun _ _ h ↦ QEquiv.neg h

/-- Orthocomplement of an equivalence class: $[\alpha]^c = [\neg\alpha]$. -/
@[simp, grind =] theorem compl_mk (α : QFormula) : (mk α)ᶜ = mk (.neg α) := rfl

/-- Non-contradiction identity $[\alpha] \cdot -[\alpha] = 0$ in `LindenbaumQ`. -/
theorem inf_compl_eq_bot (x : LindenbaumQ) : x ⊓ xᶜ = ⊥ := by
  induction x using LindenbaumQ.ind with | h α =>
  exact mk_eq_mk_iff.mpr ⟨.conj_neg_falsum α, .falsum_left _⟩

/-- Double-orthocomplement identity $[\alpha] = --[\alpha]$ in `LindenbaumQ`. -/
theorem eq_compl_compl (x : LindenbaumQ) : x = xᶜᶜ := by
  induction x using LindenbaumQ.ind with | h α =>
  exact mk_eq_mk_iff.mpr ⟨.double_neg_intro α, .double_neg_elim α⟩

/-- Antitonicity $[\alpha] \leq [\beta] \Rightarrow -[\beta] \leq -[\alpha]$ in `LindenbaumQ`. -/
theorem compl_anti {x y : LindenbaumQ} (h : x ≤ y) : yᶜ ≤ xᶜ := by
  induction x, y using LindenbaumQ.ind₂ with | h α β =>
  exact QDerives.contrapose h

/-- Orthomodular cancellation $[\alpha] \leq [\beta] \wedge -[\alpha] \cdot [\beta] = 0
\Rightarrow [\alpha] = [\beta]$ in `LindenbaumQ`. -/
theorem eq_of_le_of_compl_inf_eq_bot (x y : LindenbaumQ) (hle : x ≤ y) (hbot : xᶜ ⊓ y = ⊥) :
    x = y := by
  induction x, y using LindenbaumQ.ind₂ with | h α β =>
  have hbot' : QDerives (.conj (.neg α) β) .falsum := (mk_eq_mk_iff.mp hbot).1
  exact mk_eq_mk_iff.mpr ⟨hle, .orthomodular_rule hle hbot'⟩

/-- Canonical atomic valuation $v_{\mathfrak{A}_{\mathcal{Q}}}(p_i) := [p_i]$ into `LindenbaumQ`. -/
@[expose] def canonicalVal (i : ℕ) : LindenbaumQ := mk (.var i)

/-- Definitional unfolding of `LindenbaumQ.canonicalVal`. -/
@[simp, grind =] lemma canonicalVal_apply (i : ℕ) : canonicalVal i = mk (.var i) := rfl

end LindenbaumQ

/-- `ReducedOrtholattice` structure on the Lindenbaum algebra `LindenbaumQ`. -/
instance instReducedOrtholatticeLindenbaumQ : ReducedOrtholattice LindenbaumQ where
  inf_compl_eq_bot := LindenbaumQ.inf_compl_eq_bot
  compl_anti := LindenbaumQ.compl_anti
  eq_compl_compl := LindenbaumQ.eq_compl_compl

/-- The Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$ of $\mathcal{Q}$ is an orthomodular lattice
(`ComplOrthomodularLattice`). -/
instance instComplOrthomodularLatticeLindenbaumQ : ComplOrthomodularLattice LindenbaumQ :=
  ReducedOrtholattice.toComplOrthomodularLatticeOfEqOfLeOfComplInfEqBot
    LindenbaumQ.eq_of_le_of_compl_inf_eq_bot

/-- Reduced-signature orthomodular lattice instance on `LindenbaumQ`. -/
instance instReducedOrthomodularLatticeLindenbaumQ : ReducedOrthomodularLattice LindenbaumQ :=
  ReducedOrthomodularLattice.ofComplOrthomodularLattice

/-- Binary join in `LindenbaumQ` coincides with `[α.disj β]`. -/
@[simp] theorem LindenbaumQ.mk_sup_mk (α β : QFormula) :
    LindenbaumQ.mk α ⊔ LindenbaumQ.mk β = LindenbaumQ.mk (α.disj β) := rfl

/-- Greatest element `⊤` of `LindenbaumQ` coincides with `mk .verum`. -/
lemma LindenbaumQ.top_eq_mk_verum : (⊤ : LindenbaumQ) = LindenbaumQ.mk .verum := rfl

/-- Truth lemma for the Lindenbaum algebra $\mathfrak{A}_{\mathcal{Q}}$: extending the canonical
atomic valuation $p_i \mapsto [p_i]$ maps every formula $\alpha \in \mathcal{L}_{\mathcal{Q}}$ to
its equivalence class $[\alpha]$. -/
@[simp] theorem LindenbaumQ.evalAlg_canonicalVal (α : QFormula) :
    evalAlg LindenbaumQ.canonicalVal α = LindenbaumQ.mk α := by
  induction α with
  | falsum => rfl
  | var _ => rfl
  | neg _ ih => rw [evalAlg_neg, ih, LindenbaumQ.compl_mk]
  | conj _ _ ih₁ ih₂ => rw [evalAlg_conj, ih₁, ih₂, LindenbaumQ.mk_inf_mk]

/-- Paper-private universe-lifting wrapper transferring a `Type 0` orthomodular lattice into any
target universe `Type u`. -/
private structure LiftedOML (A : Type) : Type u where
  /-- Unwrap an element from `LiftedOML.{u} A` back to `A`. -/
  down : A

private instance instComplOrthomodularLatticeLiftedOML {A : Type} [ComplOrthomodularLattice A] :
    ComplOrthomodularLattice (LiftedOML.{u} A) where
  le x y := x.down ≤ y.down
  lt x y := x.down < y.down
  sup x y := ⟨x.down ⊔ y.down⟩
  inf x y := ⟨x.down ⊓ y.down⟩
  top := ⟨⊤⟩
  bot := ⟨⊥⟩
  compl x := ⟨x.downᶜ⟩
  le_refl x := le_refl x.down
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := congrArg LiftedOML.mk (le_antisymm h₁ h₂)
  le_sup_left x y := (le_sup_left : x.down ≤ x.down ⊔ y.down)
  le_sup_right x y := (le_sup_right : y.down ≤ x.down ⊔ y.down)
  sup_le _ _ _ := sup_le
  inf_le_left x y := (inf_le_left : x.down ⊓ y.down ≤ x.down)
  inf_le_right x y := (inf_le_right : x.down ⊓ y.down ≤ y.down)
  le_inf _ _ _ := le_inf
  le_top x := (le_top : x.down ≤ ⊤)
  bot_le x := (bot_le : ⊥ ≤ x.down)
  compl_compl x := congrArg LiftedOML.mk (Ortholattice.compl_compl x.down)
  compl_anti := Ortholattice.compl_anti
  inf_compl_eq_bot x := congrArg LiftedOML.mk (Ortholattice.inf_compl_eq_bot x.down)
  sup_compl_eq_top x := congrArg LiftedOML.mk (Ortholattice.sup_compl_eq_top x.down)
  orthomodular h := congrArg LiftedOML.mk (ComplOrthomodularLattice.orthomodular h)

private lemma evalAlg_liftedOML_down {A : Type} [ComplOrthomodularLattice A] (v : ℕ → A)
    (α : QFormula) :
    (evalAlg (fun i ↦ (⟨v i⟩ : LiftedOML.{u} A)) α).down = evalAlg v α := by
  induction α with
  | falsum => rfl
  | var _ => rfl
  | neg _ ih => exact congrArg Compl.compl ih
  | conj _ _ ih₁ ih₂ => exact congrArg₂ (· ⊓ ·) ih₁ ih₂

/-- Algebraic completeness of $\mathcal{Q}$: $\alpha \models_{\mathbb{OML}_0} \beta$ implies
$\alpha \vdash_{\mathcal{Q}} \beta$. -/
theorem algEntails_complete_qDerives {α β : QFormula} (h : AlgEntails.{u} α β) :
    QDerives α β := by
  have hle :
      (evalAlg (fun i ↦ (⟨LindenbaumQ.canonicalVal i⟩ : LiftedOML.{u} LindenbaumQ)) α).down ≤
        (evalAlg (fun i ↦ (⟨LindenbaumQ.canonicalVal i⟩ : LiftedOML.{u} LindenbaumQ)) β).down :=
    h (LiftedOML.{u} LindenbaumQ) _
  rwa [evalAlg_liftedOML_down, evalAlg_liftedOML_down, LindenbaumQ.evalAlg_canonicalVal,
    LindenbaumQ.evalAlg_canonicalVal, LindenbaumQ.mk_le_mk_iff] at hle

/-- Contrapositive completeness statement: whenever $\alpha \not\vdash_{\mathcal{Q}} \beta$, the
canonical valuation on the lifted Lindenbaum algebra refutes
$\alpha \models_{\mathbb{OML}_0} \beta$. -/
theorem not_algEntails_of_not_qDerives {α β : QFormula} (h : ¬ QDerives α β) :
    ¬ AlgEntails.{u} α β :=
  fun halg ↦ h (algEntails_complete_qDerives halg)

/-- Algebraic soundness and completeness of the quantum logic $\mathcal{Q}$: for all formulas
$\alpha, \beta \in \mathcal{L}_{\mathcal{Q}}$ and every universe `u`,
$\alpha \vdash_{\mathcal{Q}} \beta \Leftrightarrow \alpha \models_{\mathbb{OML}_0} \beta$. -/
theorem qDerives_iff_algEntails {α β : QFormula} : QDerives α β ↔ AlgEntails.{u} α β :=
  ⟨QDerives.sound_algEntails, algEntails_complete_qDerives⟩

/-- Universe invariance of algebraic semantic consequence $\models_{\mathbb{OML}_0}$. -/
theorem algEntails_univ_iff {α β : QFormula} : AlgEntails.{u} α β ↔ AlgEntails.{v} α β :=
  qDerives_iff_algEntails.symm.trans qDerives_iff_algEntails

/-! ### Subsection 5.3: Topological semantics and completeness via duality -/

/-- Recursive extension
$\widehat{v_{\mathcal{X}}} \colon \mathcal{L}_{\mathcal{Q}} \to \mathcal{CO}(\mathcal{X})^\dagger$
of a topological atomic valuation $v \colon \mathit{Var} \to \mathrm{ClopenOrthoStable}\ X$ on an
orthomodular space $X$. -/
@[expose] def evalTop {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) : QFormula → ClopenOrthoStable X
  | .falsum => ⟨{⊤}, isClopenOrthoStable_singleton_top⟩
  | .var i => v i
  | .neg α =>
      ⟨orthoCompl (evalTop v α : Set X),
        OrthomodularSpace.orthoCompl_clopenOrthoStable (evalTop v α).isClopenOrthoStable⟩
  | .conj α β =>
      ⟨(evalTop v α : Set X) ∩ (evalTop v β : Set X),
        OrthomodularSpace.inter_clopenOrthoStable (evalTop v α).isClopenOrthoStable
          (evalTop v β).isClopenOrthoStable⟩

/-- Underlying set of `evalTop v .falsum` is `{⊤}`. -/
theorem evalTop_falsum_coe {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) : (evalTop v .falsum : Set X) = {⊤} := rfl

/-- Topological valuation of `var i` is `v i`. -/
@[simp, grind =] theorem evalTop_var {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (i : ℕ) : evalTop v (.var i) = v i := rfl

/-- Underlying set of `evalTop v (.neg α)` is `orthoCompl (evalTop v α : Set X)`. -/
theorem evalTop_neg_coe {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (α : QFormula) :
    (evalTop v (.neg α) : Set X) = orthoCompl (evalTop v α : Set X) := rfl

/-- Underlying set of `evalTop v (.conj α β)` is `(evalTop v α : Set X) ∩ (evalTop v β : Set X)`.
-/
theorem evalTop_conj_coe {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (α β : QFormula) :
    (evalTop v (.conj α β) : Set X) = (evalTop v α : Set X) ∩ (evalTop v β : Set X) := rfl

/-- Topological valuation of `falsum` in `ClopenOrthoStable X` equals `⊥`. -/
@[simp, grind =] theorem evalTop_falsum {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) : evalTop v .falsum = ⊥ :=
  SetLike.coe_injective ClopenOrthoStable.coe_bot.symm

/-- Topological valuation of `neg α` in `ClopenOrthoStable X` equals `(evalTop v α)ᶜ`. -/
@[simp, grind =] theorem evalTop_neg {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (α : QFormula) : evalTop v (.neg α) = (evalTop v α)ᶜ :=
  SetLike.coe_injective (ClopenOrthoStable.coe_compl (evalTop v α)).symm

/-- Topological valuation of `conj α β` in `ClopenOrthoStable X` equals
`evalTop v α ⊓ evalTop v β`. -/
@[simp, grind =] theorem evalTop_conj {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (α β : QFormula) :
    evalTop v (.conj α β) = evalTop v α ⊓ evalTop v β :=
  SetLike.coe_injective (ClopenOrthoStable.coe_inf (evalTop v α) (evalTop v β)).symm

/-- Coincidence of `evalTop` on an orthomodular space `X` with `evalAlg` in the dual orthomodular
lattice `ClopenOrthoStable X`. -/
theorem evalTop_eq_evalAlg {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (α : QFormula) : evalTop v α = evalAlg v α := by
  induction α with
  | falsum => rw [evalTop_falsum, evalAlg_falsum]
  | var _ => rfl
  | neg _ ih => rw [evalTop_neg, evalAlg_neg, ih]
  | conj _ _ ih₁ ih₂ => rw [evalTop_conj, evalAlg_conj, ih₁, ih₂]

/-- Topological valuation of `verum` has underlying set `Set.univ`. -/
@[simp] theorem evalTop_verum {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) : evalTop v .verum = ⊤ := by
  rw [evalTop_eq_evalAlg, evalAlg_verum]

/-- Topological valuation of De Morgan disjunction `α.disj β` equals `evalTop v α ⊔ evalTop v β`. -/
@[simp] theorem evalTop_disj {X : Type*} [TopologicalSpace X] [OrthomodularSpace X]
    (v : ℕ → ClopenOrthoStable X) (α β : QFormula) :
    evalTop v (α.disj β) = evalTop v α ⊔ evalTop v β := by
  rw [evalTop_eq_evalAlg, evalTop_eq_evalAlg, evalTop_eq_evalAlg, evalAlg_disj]

/-- Representation intertwining lemma: pushing an algebraic valuation `v : ℕ → A` along the
canonical representation map `repClopen` into `FilterSpectrum A` commutes with formula evaluation.
-/
theorem evalTop_repClopen_comp {A : Type*} [ComplOrthomodularLattice A] (v : ℕ → A)
    (α : QFormula) : evalTop (fun i ↦ repClopen (v i)) α = repClopen (evalAlg v α) := by
  induction α with
  | falsum => rw [evalTop_falsum, evalAlg_falsum, repClopen_bot]
  | var _ => rfl
  | neg _ ih => rw [evalTop_neg, ih, evalAlg_neg, repClopen_compl]
  | conj _ _ ih₁ ih₂ => rw [evalTop_conj, ih₁, ih₂, evalAlg_conj, repClopen_inf]

/-- Topological semantic consequence $\alpha \models_{\mathbb{OMS}_0} \beta$: for every
orthomodular space $X$ (in universe `u`) and every atomic valuation
$v \colon \mathit{Var} \to \mathrm{ClopenOrthoStable}\ X$,
$\widehat{v}(\alpha) \subseteq \widehat{v}(\beta)$. -/
@[expose] def TopEntails (α β : QFormula) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [OrthomodularSpace X] (v : ℕ → ClopenOrthoStable X),
    (evalTop v α : Set X) ⊆ (evalTop v β : Set X)

/-- Definitional unfolding of `TopEntails`. -/
lemma topEntails_def (α β : QFormula) :
    TopEntails.{u} α β =
      ∀ (X : Type u) [TopologicalSpace X] [OrthomodularSpace X] (v : ℕ → ClopenOrthoStable X),
        (evalTop v α : Set X) ⊆ (evalTop v β : Set X) := rfl

/-- Equivalence unpacking `TopEntails.{u} α β`. -/
lemma topEntails_iff {α β : QFormula} :
    TopEntails.{u} α β ↔
      ∀ (X : Type u) [TopologicalSpace X] [OrthomodularSpace X] (v : ℕ → ClopenOrthoStable X),
        (evalTop v α : Set X) ⊆ (evalTop v β : Set X) := Iff.rfl

/-- Unbundled set-level characterization of `TopEntails` over atomic maps `v : ℕ → Set X` taking
clopen `⊥`-stable values. -/
theorem topEntails_iff_forall_isClopenOrthoStable {α β : QFormula} :
    TopEntails.{u} α β ↔
      ∀ (X : Type u) [TopologicalSpace X] [OrthomodularSpace X] (v : ℕ → Set X)
        (hv : ∀ i : ℕ, IsClopenOrthoStable (v i)),
        (evalTop (fun i ↦ ⟨v i, hv i⟩) α : Set X) ⊆
          (evalTop (fun i ↦ ⟨v i, hv i⟩) β : Set X) := by
  constructor
  · intro h X _ _ v hv
    exact h X (fun i ↦ ⟨v i, hv i⟩)
  · intro h X _ _ v
    exact h X (fun i ↦ (v i : Set X)) fun i ↦ (v i).isClopenOrthoStable

/-- Unconditional equivalence of algebraic and topological semantic consequence across every
universe level: $\alpha \models_{\mathbb{OML}_0} \beta \Leftrightarrow
\alpha \models_{\mathbb{OMS}_0} \beta$. -/
theorem algEntails_iff_topEntails {α β : QFormula} : AlgEntails.{u} α β ↔ TopEntails.{u} α β := by
  constructor
  · intro halg X _ _ v
    rw [← ClopenOrthoStable.le_def, evalTop_eq_evalAlg, evalTop_eq_evalAlg]
    exact halg (ClopenOrthoStable X) v
  · intro htop A _ v
    have hsub :
        (evalTop (fun i ↦ repClopen (v i)) α : Set (FilterSpectrum A)) ⊆
          (evalTop (fun i ↦ repClopen (v i)) β : Set (FilterSpectrum A)) :=
      htop (FilterSpectrum A) (fun i ↦ repClopen (v i))
    rw [← ClopenOrthoStable.le_def, evalTop_repClopen_comp, evalTop_repClopen_comp,
      repClopen_le_iff] at hsub
    exact hsub

/-- Topological soundness and completeness of the quantum logic $\mathcal{Q}$: for all formulas
$\alpha, \beta \in \mathcal{L}_{\mathcal{Q}}$ and every universe `u`,
$\alpha \vdash_{\mathcal{Q}} \beta \Leftrightarrow \alpha \models_{\mathbb{OMS}_0} \beta$. -/
theorem qDerives_iff_topEntails {α β : QFormula} : QDerives α β ↔ TopEntails.{u} α β :=
  qDerives_iff_algEntails.trans algEntails_iff_topEntails

/-- Topological soundness of `QDerives`: $\alpha \vdash_{\mathcal{Q}} \beta$ implies
$\alpha \models_{\mathbb{OMS}_0} \beta$. -/
theorem QDerives.sound_topEntails {α β : QFormula} (h : QDerives α β) : TopEntails.{u} α β :=
  qDerives_iff_topEntails.mp h

/-- Topological completeness of `QDerives`: $\alpha \models_{\mathbb{OMS}_0} \beta$ implies
$\alpha \vdash_{\mathcal{Q}} \beta$. -/
theorem topEntails_complete_qDerives {α β : QFormula} (h : TopEntails.{u} α β) : QDerives α β :=
  qDerives_iff_topEntails.mpr h

/-- Topological soundness of the verbatim system `QDerivesRaw`. -/
theorem QDerivesRaw.sound_topEntails {α β : QFormula} (h : QDerivesRaw α β) :
    TopEntails.{u} α β :=
  algEntails_iff_topEntails.mp h.sound_algEntails

/-- Non-contradiction holds semantically in every orthomodular space:
$\alpha \wedge \neg\alpha \models_{\mathbb{OMS}_0} F$. -/
theorem topEntails_conj_neg_falsum (α : QFormula) :
    TopEntails.{u} (.conj α (.neg α)) .falsum :=
  algEntails_iff_topEntails.mp (algEntails_conj_neg_falsum α)

/-- Concrete variable instance $p_0 \wedge \neg p_0 \models_{\mathbb{OMS}_0} F$. -/
theorem topEntails_var_conj_neg_falsum :
    TopEntails.{u} (.conj (.var 0) (.neg (.var 0))) .falsum :=
  topEntails_conj_neg_falsum (.var 0)

/-- Incompleteness of the verbatim 10-clause system `QDerivesRaw` with respect to topological
semantics $\models_{\mathbb{OMS}_0}$. -/
theorem not_forall_topEntails_imp_qDerivesRaw :
    ¬ ∀ α β : QFormula, TopEntails.{u} α β → QDerivesRaw α β := fun h ↦
  not_qDerivesRaw_var_conj_neg_falsum (h _ _ topEntails_var_conj_neg_falsum)

/-- Universe invariance of topological semantic consequence $\models_{\mathbb{OMS}_0}$. -/
theorem topEntails_univ_iff {α β : QFormula} : TopEntails.{u} α β ↔ TopEntails.{v} α β :=
  qDerives_iff_topEntails.symm.trans qDerives_iff_topEntails

/-! ### Non-distributivity witnesses in $\mathcal{Q}$, $\mathrm{OML}_6$, and Hilbert space -/

/-- Atomic valuation on `LatticeOML6` refuting the distributive entailment
$p_0 \wedge (p_1 \vee p_2) \vdash_{\mathcal{Q}} (p_0 \wedge p_1) \vee (p_0 \wedge p_2)$. -/
@[expose] def oml6NonDistribVal : ℕ → LatticeOML6
  | 0 => .a
  | 1 => .b
  | _ => .negB

/-- On `LatticeOML6`, `oml6NonDistribVal` evaluates $p_0 \wedge (p_1 \vee p_2)$ to `a` and
$(p_0 \wedge p_1) \vee (p_0 \wedge p_2)$ to `bot`, refuting `≤`. -/
theorem not_evalAlg_distrib_oml6 :
    ¬ evalAlg oml6NonDistribVal (.conj (.var 0) ((QFormula.var 1).disj (.var 2))) ≤
      evalAlg oml6NonDistribVal
        ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) := by
  rw [evalAlg_conj, evalAlg_disj, evalAlg_disj, evalAlg_conj, evalAlg_conj]
  decide

/-- On the dual orthomodular space `FilterSpectrum LatticeOML6`, the topological valuation pushed
forward from `oml6NonDistribVal` refutes the distributive inclusion. -/
theorem not_evalTop_distrib_filterSpectrum_oml6 :
    ¬ (evalTop (fun i ↦ repClopen (oml6NonDistribVal i))
        (.conj (.var 0) ((QFormula.var 1).disj (.var 2))) : Set (FilterSpectrum LatticeOML6)) ⊆
      (evalTop (fun i ↦ repClopen (oml6NonDistribVal i))
        ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) :
          Set (FilterSpectrum LatticeOML6)) := by
  rw [← ClopenOrthoStable.le_def, evalTop_repClopen_comp, evalTop_repClopen_comp, repClopen_le_iff]
  exact not_evalAlg_distrib_oml6

/-- The distributive law
$p_0 \wedge (p_1 \vee p_2) \vdash_{\mathcal{Q}} (p_0 \wedge p_1) \vee (p_0 \wedge p_2)$ is not
derivable in the quantum logic $\mathcal{Q}$. -/
theorem not_qDerives_distrib :
    ¬ QDerives (.conj (.var 0) ((QFormula.var 1).disj (.var 2)))
      ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) :=
  fun h ↦ not_evalAlg_distrib_oml6 (h.evalAlg_le oml6NonDistribVal)

/-- The distributive law fails both algebraically ($\not\models_{\mathbb{OML}_0}$) and
topologically ($\not\models_{\mathbb{OMS}_0}$) in every universe `u`. -/
theorem not_algEntails_and_not_topEntails_distrib :
    ¬ AlgEntails.{u} (.conj (.var 0) ((QFormula.var 1).disj (.var 2)))
        ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) ∧
      ¬ TopEntails.{u} (.conj (.var 0) ((QFormula.var 1).disj (.var 2)))
        ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) :=
  ⟨fun h ↦ not_qDerives_distrib (qDerives_iff_algEntails.mpr h),
   fun h ↦ not_qDerives_distrib (qDerives_iff_topEntails.mpr h)⟩

/-- Concrete quantum-mechanical witness in the projection lattice of the infinite-dimensional
separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ and its dual orthomodular space:
there exist closed-subspace valuations refuting the distributive entailment both algebraically and
topologically. -/
theorem exists_hilbertLp_valuation_not_distrib :
    (∃ v : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      ¬ evalAlg v (.conj (.var 0) ((QFormula.var 1).disj (.var 2))) ≤
        evalAlg v ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2)))) ∧
    (∃ v : ℕ → ClopenOrthoStable (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))),
      ¬ (evalTop v (.conj (.var 0) ((QFormula.var 1).disj (.var 2))) :
          Set (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))) ⊆
        (evalTop v ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) :
          Set (FilterSpectrum (ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2))))) := by
  rcases not_distrib_closedSubmodule_lp_nat_complex with ⟨X, Y, Z, hne⟩
  let v : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    | 0 => X
    | 1 => Y
    | _ => Z
  have hnle : ¬ evalAlg v (.conj (.var 0) ((QFormula.var 1).disj (.var 2))) ≤
      evalAlg v ((QFormula.conj (.var 0) (.var 1)).disj (.conj (.var 0) (.var 2))) := by
    intro hle
    have hge : (X ⊓ Y) ⊔ (X ⊓ Z) ≤ X ⊓ (Y ⊔ Z) :=
      sup_le (inf_le_inf_left X le_sup_left) (inf_le_inf_left X le_sup_right)
    simp only [evalAlg_conj, evalAlg_disj, evalAlg_var, v] at hle
    exact hne (le_antisymm hle hge)
  refine ⟨⟨v, hnle⟩, ⟨fun i ↦ repClopen (v i), ?_⟩⟩
  rw [← ClopenOrthoStable.le_def, evalTop_repClopen_comp, evalTop_repClopen_comp, repClopen_le_iff]
  exact hnle

end Papers.arxiv_2208_07430
