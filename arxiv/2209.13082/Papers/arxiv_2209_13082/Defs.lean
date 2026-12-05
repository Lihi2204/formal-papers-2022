module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, Momoka Fujieda, "Static
   Knowledge vs. Dynamic Argumentation: A Dual Theory Based on Kripke Semantics",
   arXiv:2209.13082 (v1), https://arxiv.org/abs/2209.13082v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel

/-!
# Epistemic and Argument Syntax, Kripke Models, and Semantics

Formalization of the epistemic and argumentation modal languages, epistemic and argument Kripke
models, Tarskian satisfaction semantics, the atom-literal modal fragment, and the defeat
(overruling) formula characterization for the dual theory of static knowledge and dynamic
argumentation.

## Main declarations

- `EpistemicFormula`, `ArgumentFormula`: mutually dual modal languages for static epistemic
  reasoning ($\varphi ::= p \mid \neg \varphi \mid \varphi \land \psi \mid \mathcal{K}_i \varphi$)
  and dynamic argumentation ($\xi ::= i \mid \neg \xi \mid \xi \land \zeta \mid
  \mathcal{A}_p \xi$), together with derived Boolean and dual modal connectives (`or`, `imp`,
  `iff`, `dualKnow`, `dualAttack`) and structural `depth`.
- `EpistemicFormula.IsAtomLiteralModal`: fragment of epistemic formulas in which every epistemic
  modality $\mathcal{K}_i$ acts only upon an atomic proposition $p$ or its negation $\neg p$.
- `EpistemicKripkeModel`, `EpistemicKripkeModel.IsS5`, `EpistemicKripkeModel.equivClass`:
  epistemic Kripke models $(S, E, F)$ over proposition type $P$, agent type $I$, and world type
  $S$, with the $\mathbf{S5}$ equivalence-relation predicate and epistemic equivalence classes.
- `ArgumentKripkeModel`, `ArgumentKripkeModel.IsIrrefl`: argument Kripke models
  $(\mathbb{W}, A, G)$ where $(U, V) \in A(p)$ encodes that argument $V$ attacks argument $U$
  with respect to proposition $p$, with the irreflexivity predicate on attack relations.
- `EpistemicKripkeModel.Satisfies`, `ArgumentKripkeModel.Satisfies`: Tarskian satisfaction
  relations $\mathfrak{M}, s \models \varphi$ and $\mathfrak{N}, U \models \xi$, with `@[simp]`
  characterizations for primitive and derived connectives.
- `ArgumentKripkeModel.satisfies_defeat_iff`: semantic characterization of the defeat formula
  $\mathcal{A}_p \neg i$, expressing that every $p$-attacker of the current argument is
  unavailable to agent $i$.

## Source correspondence

- `main.tex`:
  `EpistemicFormula`, `ArgumentFormula`, derived connectives, `depth`, and
  `EpistemicFormula.IsAtomLiteralModal` (fragment for `\label{the.dua}`).
- `main.tex`:
  `EpistemicKripkeModel`, `EpistemicKripkeModel.IsS5`, and `EpistemicKripkeModel.equivClass`.
- `main.tex`:
  `ArgumentKripkeModel` and `ArgumentKripkeModel.IsIrrefl`.
- `main.tex`:
  `EpistemicKripkeModel.Satisfies`, `ArgumentKripkeModel.Satisfies`, and satisfaction clauses.
- `main.tex`:
  `ArgumentKripkeModel.satisfies_defeat_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_13082

universe u v w

/-! ### Dual Modal Languages -/

/-- Epistemic modal formulas $\varphi ::= p \mid \neg \varphi \mid (\varphi \land \psi) \mid
\mathcal{K}_i \varphi$ over a proposition type $P$ and an agent type $I$. -/
inductive EpistemicFormula (P : Type u) (I : Type v) : Type (max u v)
  /-- Atomic proposition $p \in P$. -/
  | atom (p : P) : EpistemicFormula P I
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : EpistemicFormula P I) : EpistemicFormula P I
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : EpistemicFormula P I) : EpistemicFormula P I
  /-- Epistemic necessity $\mathcal{K}_i \varphi$ ("agent $i$ knows $\varphi$"). -/
  | know (i : I) (φ : EpistemicFormula P I) : EpistemicFormula P I
  deriving DecidableEq

/-- Argumentation modal formulas $\xi ::= i \mid \neg \xi \mid (\xi \land \zeta) \mid
\mathcal{A}_p \xi$ over a proposition type $P$ and an agent type $I$. -/
inductive ArgumentFormula (P : Type u) (I : Type v) : Type (max u v)
  /-- Availability atom $i \in I$ ("the current argument is available to agent $i$"). -/
  | avail (i : I) : ArgumentFormula P I
  /-- Classical negation $\neg \xi$. -/
  | neg (ξ : ArgumentFormula P I) : ArgumentFormula P I
  /-- Conjunction $\xi \land \zeta$. -/
  | and (ξ ζ : ArgumentFormula P I) : ArgumentFormula P I
  /-- Attack modality $\mathcal{A}_p \xi$ ("every argument attacking the current argument with
  respect to $p$ satisfies $\xi$"). -/
  | attack (p : P) (ξ : ArgumentFormula P I) : ArgumentFormula P I
  deriving DecidableEq

namespace EpistemicFormula

variable {P : Type u} {I : Type v}

/-- Derived disjunction $\varphi \lor \psi := \neg (\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : EpistemicFormula P I) : EpistemicFormula P I :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `EpistemicFormula.or`. -/
lemma or_def (φ ψ : EpistemicFormula P I) :
    φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Derived material implication $\varphi \to \psi := \neg (\varphi \land \neg \psi)$. -/
def imp (φ ψ : EpistemicFormula P I) : EpistemicFormula P I :=
  .neg (.and φ (.neg ψ))

/-- Definitional expansion of `EpistemicFormula.imp`. -/
lemma imp_def (φ ψ : EpistemicFormula P I) :
    φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : EpistemicFormula P I) : EpistemicFormula P I :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `EpistemicFormula.iff`. -/
lemma iff_def (φ ψ : EpistemicFormula P I) :
    φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Dual epistemic possibility modality $\widehat{\mathcal{K}}_i \varphi :=
\neg \mathcal{K}_i \neg \varphi$ ("agent $i$ considers $\varphi$ possible"). -/
def dualKnow (i : I) (φ : EpistemicFormula P I) : EpistemicFormula P I :=
  .neg (.know i (.neg φ))

/-- Definitional expansion of `EpistemicFormula.dualKnow`. -/
lemma dualKnow_def (i : I) (φ : EpistemicFormula P I) :
    dualKnow i φ = .neg (.know i (.neg φ)) := rfl

/-- Structural AST depth of an epistemic formula. -/
def depth : EpistemicFormula P I → ℕ
  | .atom _ => 0
  | .neg φ => φ.depth + 1
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .know _ φ => φ.depth + 1

/-- Structural match expansion of `EpistemicFormula.depth`. -/
lemma depth_def (φ : EpistemicFormula P I) :
    φ.depth = match φ with
      | .atom _ => 0
      | .neg ψ => ψ.depth + 1
      | .and ψ χ => max ψ.depth χ.depth + 1
      | .know _ ψ => ψ.depth + 1 := by
  cases φ <;> rfl

/-- Structural depth of an atomic epistemic formula is `0`. -/
@[simp, grind =]
theorem depth_atom (p : P) : (atom p : EpistemicFormula P I).depth = 0 := rfl

/-- Structural depth of a negated epistemic formula $\neg \varphi$. -/
@[simp, grind =]
theorem depth_neg (φ : EpistemicFormula P I) : φ.neg.depth = φ.depth + 1 := rfl

/-- Structural depth of a conjunction $\varphi \land \psi$. -/
@[simp, grind =]
theorem depth_and (φ ψ : EpistemicFormula P I) :
    (φ.and ψ).depth = max φ.depth ψ.depth + 1 := rfl

/-- Structural depth of an epistemic modal formula $\mathcal{K}_i \varphi$. -/
@[simp, grind =]
theorem depth_know (i : I) (φ : EpistemicFormula P I) :
    (know i φ).depth = φ.depth + 1 := rfl

/-- Fragment of epistemic formulas in which every epistemic modality $\mathcal{K}_i$ acts only
upon an atomic proposition $p$ or its negation $\neg p$. -/
def IsAtomLiteralModal {P : Type u} {I : Type v} : EpistemicFormula P I → Prop
  | .atom _ => True
  | .neg φ => IsAtomLiteralModal φ
  | .and φ ψ => IsAtomLiteralModal φ ∧ IsAtomLiteralModal ψ
  | .know _ ψ => (∃ p : P, ψ = .atom p) ∨ (∃ p : P, ψ = .neg (.atom p))

/-- Structural match expansion of `EpistemicFormula.IsAtomLiteralModal`. -/
lemma isAtomLiteralModal_def (φ : EpistemicFormula P I) :
    φ.IsAtomLiteralModal =
      match φ with
      | .atom _ => True
      | .neg ψ => ψ.IsAtomLiteralModal
      | .and ψ χ => ψ.IsAtomLiteralModal ∧ χ.IsAtomLiteralModal
      | .know _ ψ => (∃ p : P, ψ = .atom p) ∨ (∃ p : P, ψ = .neg (.atom p)) := by
  cases φ <;> rfl

/-- Every atomic formula belongs to `EpistemicFormula.IsAtomLiteralModal`. -/
@[simp, grind =]
theorem isAtomLiteralModal_atom (p : P) :
    (atom p : EpistemicFormula P I).IsAtomLiteralModal ↔ True := Iff.rfl

/-- Negation preserves and reflects `EpistemicFormula.IsAtomLiteralModal`. -/
@[simp, grind =]
theorem isAtomLiteralModal_neg (φ : EpistemicFormula P I) :
    φ.neg.IsAtomLiteralModal ↔ φ.IsAtomLiteralModal := Iff.rfl

/-- Conjunction preserves and reflects `EpistemicFormula.IsAtomLiteralModal`. -/
@[simp, grind =]
theorem isAtomLiteralModal_and (φ ψ : EpistemicFormula P I) :
    (φ.and ψ).IsAtomLiteralModal ↔ φ.IsAtomLiteralModal ∧ ψ.IsAtomLiteralModal := Iff.rfl

/-- An epistemic modal formula $\mathcal{K}_i \psi$ lies in `IsAtomLiteralModal` iff $\psi$ is an
atom $p$ or a negated atom $\neg p$. -/
@[simp, grind =]
theorem isAtomLiteralModal_know (i : I) (ψ : EpistemicFormula P I) :
    (know i ψ).IsAtomLiteralModal ↔
      (∃ p : P, ψ = .atom p) ∨ (∃ p : P, ψ = .neg (.atom p)) := Iff.rfl

/-- Epistemic knowledge of an atomic proposition $\mathcal{K}_i p$ lies in
`EpistemicFormula.IsAtomLiteralModal`. -/
theorem isAtomLiteralModal_know_atom (i : I) (p : P) :
    (know i (.atom p) : EpistemicFormula P I).IsAtomLiteralModal :=
  Or.inl ⟨p, rfl⟩

/-- Epistemic knowledge of a negated atomic proposition $\mathcal{K}_i \neg p$ lies in
`EpistemicFormula.IsAtomLiteralModal`. -/
theorem isAtomLiteralModal_know_neg_atom (i : I) (p : P) :
    (know i (.neg (.atom p)) : EpistemicFormula P I).IsAtomLiteralModal :=
  Or.inr ⟨p, rfl⟩

/-- Disjunction preserves and reflects `EpistemicFormula.IsAtomLiteralModal`. -/
theorem isAtomLiteralModal_or (φ ψ : EpistemicFormula P I) :
    (φ.or ψ).IsAtomLiteralModal ↔ φ.IsAtomLiteralModal ∧ ψ.IsAtomLiteralModal := by
  simp [or_def]

/-- Material implication preserves and reflects `EpistemicFormula.IsAtomLiteralModal`. -/
theorem isAtomLiteralModal_imp (φ ψ : EpistemicFormula P I) :
    (φ.imp ψ).IsAtomLiteralModal ↔ φ.IsAtomLiteralModal ∧ ψ.IsAtomLiteralModal := by
  simp [imp_def]

/-- Biconditional preserves and reflects `EpistemicFormula.IsAtomLiteralModal`. -/
theorem isAtomLiteralModal_iff (φ ψ : EpistemicFormula P I) :
    (φ.iff ψ).IsAtomLiteralModal ↔ φ.IsAtomLiteralModal ∧ ψ.IsAtomLiteralModal := by
  simp only [iff_def, isAtomLiteralModal_and, isAtomLiteralModal_imp]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

end EpistemicFormula

namespace ArgumentFormula

variable {P : Type u} {I : Type v}

/-- Derived disjunction $\xi \lor \zeta := \neg (\neg \xi \land \neg \zeta)$. -/
def or (ξ ζ : ArgumentFormula P I) : ArgumentFormula P I :=
  .neg (.and (.neg ξ) (.neg ζ))

/-- Definitional expansion of `ArgumentFormula.or`. -/
lemma or_def (ξ ζ : ArgumentFormula P I) :
    ξ.or ζ = .neg (.and (.neg ξ) (.neg ζ)) := rfl

/-- Derived material implication $\xi \to \zeta := \neg (\xi \land \neg \zeta)$. -/
def imp (ξ ζ : ArgumentFormula P I) : ArgumentFormula P I :=
  .neg (.and ξ (.neg ζ))

/-- Definitional expansion of `ArgumentFormula.imp`. -/
lemma imp_def (ξ ζ : ArgumentFormula P I) :
    ξ.imp ζ = .neg (.and ξ (.neg ζ)) := rfl

/-- Derived biconditional $\xi \leftrightarrow \zeta := (\xi \to \zeta) \land
(\zeta \to \xi)$. -/
def iff (ξ ζ : ArgumentFormula P I) : ArgumentFormula P I :=
  (ξ.imp ζ).and (ζ.imp ξ)

/-- Definitional expansion of `ArgumentFormula.iff`. -/
lemma iff_def (ξ ζ : ArgumentFormula P I) :
    ξ.iff ζ = (ξ.imp ζ).and (ζ.imp ξ) := rfl

/-- Dual attack modality $\widehat{\mathcal{A}}_p \xi := \neg \mathcal{A}_p \neg \xi$
("some argument attacking the current argument with respect to $p$ satisfies $\xi$"). -/
def dualAttack (p : P) (ξ : ArgumentFormula P I) : ArgumentFormula P I :=
  .neg (.attack p (.neg ξ))

/-- Definitional expansion of `ArgumentFormula.dualAttack`. -/
lemma dualAttack_def (p : P) (ξ : ArgumentFormula P I) :
    dualAttack p ξ = .neg (.attack p (.neg ξ)) := rfl

/-- Structural AST depth of an argument formula. -/
def depth : ArgumentFormula P I → ℕ
  | .avail _ => 0
  | .neg ξ => ξ.depth + 1
  | .and ξ ζ => max ξ.depth ζ.depth + 1
  | .attack _ ξ => ξ.depth + 1

/-- Structural match expansion of `ArgumentFormula.depth`. -/
lemma depth_def (ξ : ArgumentFormula P I) :
    ξ.depth = match ξ with
      | .avail _ => 0
      | .neg ζ => ζ.depth + 1
      | .and ζ η => max ζ.depth η.depth + 1
      | .attack _ ζ => ζ.depth + 1 := by
  cases ξ <;> rfl

/-- Structural depth of an availability atom is `0`. -/
@[simp, grind =]
theorem depth_avail (i : I) : (avail i : ArgumentFormula P I).depth = 0 := rfl

/-- Structural depth of a negated argument formula $\neg \xi$. -/
@[simp, grind =]
theorem depth_neg (ξ : ArgumentFormula P I) : ξ.neg.depth = ξ.depth + 1 := rfl

/-- Structural depth of a conjunction $\xi \land \zeta$. -/
@[simp, grind =]
theorem depth_and (ξ ζ : ArgumentFormula P I) :
    (ξ.and ζ).depth = max ξ.depth ζ.depth + 1 := rfl

/-- Structural depth of an attack modal formula $\mathcal{A}_p \xi$. -/
@[simp, grind =]
theorem depth_attack (p : P) (ξ : ArgumentFormula P I) :
    (attack p ξ).depth = ξ.depth + 1 := rfl

end ArgumentFormula

/-! ### Epistemic and Argument Kripke Models -/

/-- Epistemic Kripke model $\mathfrak{M} = (S, E, F)$ over proposition type $P$, agent type $I$,
and possible-world type $S$, pairing an epistemic accessibility family `rel` with an atomic
valuation `val`. The $\mathbf{S5}$ equivalence-relation condition is expressed separately by
`EpistemicKripkeModel.IsS5`. -/
@[ext]
structure EpistemicKripkeModel (P : Type u) (I : Type v) (S : Type w) :
    Type (max u v w) where
  /-- Epistemic accessibility relation $E(i) \subseteq S \times S$ for each agent $i \in I$. -/
  rel : I → SetRel S S
  /-- Atomic valuation $F(p) \subseteq S$ for each proposition $p \in P$. -/
  val : P → Set S

namespace EpistemicKripkeModel

variable {P : Type u} {I : Type v} {S : Type w}

/-- Predicate asserting that an epistemic Kripke model is an $\mathbf{S5}$ model, i.e.,
`M.rel i` is an equivalence relation on $S$ for every agent $i \in I$. -/
def IsS5 (M : EpistemicKripkeModel P I S) : Prop :=
  ∀ i : I, Equivalence (fun s t ↦ (s, t) ∈ M.rel i)

/-- Definitional expansion of `EpistemicKripkeModel.IsS5`. -/
lemma isS5_def (M : EpistemicKripkeModel P I S) :
    M.IsS5 = ∀ i : I, Equivalence (fun s t ↦ (s, t) ∈ M.rel i) := rfl

/-- Unfolding characterization of `EpistemicKripkeModel.IsS5`. -/
@[simp, grind =]
theorem isS5_iff {M : EpistemicKripkeModel P I S} :
    M.IsS5 ↔ ∀ i : I, Equivalence (fun s t ↦ (s, t) ∈ M.rel i) := Iff.rfl

/-- Reflexivity of epistemic accessibility in an $\mathbf{S5}$ epistemic Kripke model. -/
theorem IsS5.refl {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s : S) :
    (s, s) ∈ M.rel i :=
  (hM i).refl s

/-- Symmetry of epistemic accessibility in an $\mathbf{S5}$ epistemic Kripke model. -/
theorem IsS5.symm {M : EpistemicKripkeModel P I S} (hM : M.IsS5) {i : I} {s t : S}
    (hst : (s, t) ∈ M.rel i) : (t, s) ∈ M.rel i :=
  (hM i).symm hst

/-- Transitivity of epistemic accessibility in an $\mathbf{S5}$ epistemic Kripke model. -/
theorem IsS5.trans {M : EpistemicKripkeModel P I S} (hM : M.IsS5) {i : I} {s t u : S}
    (hst : (s, t) ∈ M.rel i) (htu : (t, u) ∈ M.rel i) : (s, u) ∈ M.rel i :=
  (hM i).trans hst htu

/-- Epistemic equivalence class $[s]_i = \{t \in S \mid (s, t) \in E(i)\}$ of a world $s$ for
agent $i$. -/
def equivClass (M : EpistemicKripkeModel P I S) (i : I) (s : S) : Set S :=
  {t : S | (s, t) ∈ M.rel i}

/-- Definitional expansion of `EpistemicKripkeModel.equivClass`. -/
lemma equivClass_def (M : EpistemicKripkeModel P I S) (i : I) (s : S) :
    M.equivClass i s = {t : S | (s, t) ∈ M.rel i} := rfl

/-- Membership characterization for `EpistemicKripkeModel.equivClass`. -/
@[simp, grind =]
theorem mem_equivClass_iff {M : EpistemicKripkeModel P I S} {i : I} {s t : S} :
    t ∈ M.equivClass i s ↔ (s, t) ∈ M.rel i := Iff.rfl

/-- Every world $s$ belongs to its own epistemic equivalence class `[s]_i` in an $\mathbf{S5}$
model. -/
theorem mem_equivClass_self {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s : S) :
    s ∈ M.equivClass i s :=
  hM.refl i s

/-- Every epistemic equivalence class `[s]_i` in an $\mathbf{S5}$ model is nonempty. -/
theorem equivClass_nonempty {M : EpistemicKripkeModel P I S} (hM : M.IsS5) (i : I) (s : S) :
    (M.equivClass i s).Nonempty :=
  ⟨s, mem_equivClass_self hM i s⟩

/-- Accessible worlds in an $\mathbf{S5}$ epistemic Kripke model have identical epistemic
equivalence classes. -/
theorem IsS5.equivClass_eq_of_rel {M : EpistemicKripkeModel P I S} (hM : M.IsS5) {i : I}
    {s t : S} (hst : (s, t) ∈ M.rel i) : M.equivClass i s = M.equivClass i t := by
  ext u
  exact ⟨fun hsu ↦ hM.trans (hM.symm hst) hsu, fun htu ↦ hM.trans hst htu⟩

end EpistemicKripkeModel

/-- Argument Kripke model $\mathfrak{N} = (\mathbb{W}, A, G)$ over proposition type $P$, agent
type $I$, and possible-argument type $W$. By convention, `(U, V) ∈ N.attack p` means that
argument $V$ attacks argument $U$ with respect to proposition $p$ (so outgoing edges point to
attackers of $U$), and `U ∈ N.avail i` means that argument $U$ is available to agent $i$. The
irreflexivity requirement on each attack relation `N.attack p` is expressed by
`ArgumentKripkeModel.IsIrrefl`. -/
@[ext]
structure ArgumentKripkeModel (P : Type u) (I : Type v) (W : Type w) :
    Type (max u v w) where
  /-- Attack relation $A(p) \subseteq W \times W$: `(U, V) ∈ attack p` means argument $V$ attacks
  argument $U$ with respect to proposition $p$. -/
  attack : P → SetRel W W
  /-- Availability function $G(i) \subseteq W$: `U ∈ avail i` means argument $U$ is available to
  agent $i$. -/
  avail : I → Set W

namespace ArgumentKripkeModel

variable {P : Type u} {I : Type v} {W : Type w}

/-- Predicate asserting that every attack relation `N.attack p` in an argument Kripke model is
irreflexive (no argument attacks itself with respect to any proposition). -/
def IsIrrefl (N : ArgumentKripkeModel P I W) : Prop :=
  ∀ p : P, (N.attack p).IsIrrefl

/-- Definitional expansion of `ArgumentKripkeModel.IsIrrefl`. -/
lemma isIrrefl_def (N : ArgumentKripkeModel P I W) :
    N.IsIrrefl = ∀ p : P, (N.attack p).IsIrrefl := rfl

/-- Unfolding characterization of `ArgumentKripkeModel.IsIrrefl`. -/
@[simp, grind =]
theorem isIrrefl_iff {N : ArgumentKripkeModel P I W} :
    N.IsIrrefl ↔ ∀ p : P, (N.attack p).IsIrrefl := Iff.rfl

/-- In an irreflexive argument Kripke model, no argument $U$ attacks itself:
`(U, U) ∉ N.attack p`. -/
theorem IsIrrefl.not_mem_self {N : ArgumentKripkeModel P I W} (hN : N.IsIrrefl) (p : P) (U : W) :
    (U, U) ∉ N.attack p :=
  (hN p).irrefl U

end ArgumentKripkeModel

/-! ### Tarskian Satisfaction Semantics and Defeat Formula -/

namespace EpistemicKripkeModel

variable {P : Type u} {I : Type v} {S : Type w}

/-- Tarskian satisfaction relation $\mathfrak{M}, s \models \varphi$ for an epistemic Kripke
model $\mathfrak{M} = (S, E, F)$, world $s \in S$, and epistemic formula $\varphi$. -/
def Satisfies (M : EpistemicKripkeModel P I S) (s : S) : EpistemicFormula P I → Prop
  | .atom p => s ∈ M.val p
  | .neg φ => ¬ M.Satisfies s φ
  | .and φ ψ => M.Satisfies s φ ∧ M.Satisfies s ψ
  | .know i φ => ∀ t : S, (s, t) ∈ M.rel i → M.Satisfies t φ

/-- Structural match expansion of `EpistemicKripkeModel.Satisfies`. -/
lemma satisfies_def (M : EpistemicKripkeModel P I S) (s : S) (φ : EpistemicFormula P I) :
    M.Satisfies s φ =
      match φ with
      | .atom p => s ∈ M.val p
      | .neg ψ => ¬ M.Satisfies s ψ
      | .and ψ χ => M.Satisfies s ψ ∧ M.Satisfies s χ
      | .know i ψ => ∀ t : S, (s, t) ∈ M.rel i → M.Satisfies t ψ := by
  cases φ <;> rfl

/-- Atomic satisfaction clause: $\mathfrak{M}, s \models p \iff s \in F(p)$. -/
@[simp, grind =]
theorem satisfies_atom {M : EpistemicKripkeModel P I S} {s : S} {p : P} :
    M.Satisfies s (.atom p) ↔ s ∈ M.val p := Iff.rfl

/-- Negation satisfaction clause: $\mathfrak{M}, s \models \neg \varphi \iff
\mathfrak{M}, s \not\models \varphi$. -/
@[simp, grind =]
theorem satisfies_neg {M : EpistemicKripkeModel P I S} {s : S} {φ : EpistemicFormula P I} :
    M.Satisfies s (.neg φ) ↔ ¬ M.Satisfies s φ := Iff.rfl

/-- Conjunction satisfaction clause: $\mathfrak{M}, s \models \varphi \land \psi \iff
\mathfrak{M}, s \models \varphi \text{ and } \mathfrak{M}, s \models \psi$. -/
@[simp, grind =]
theorem satisfies_and {M : EpistemicKripkeModel P I S} {s : S}
    {φ ψ : EpistemicFormula P I} :
    M.Satisfies s (.and φ ψ) ↔ M.Satisfies s φ ∧ M.Satisfies s ψ := Iff.rfl

/-- Epistemic necessity satisfaction clause: $\mathfrak{M}, s \models \mathcal{K}_i \varphi$
iff every $E(i)$-accessible world $t$ satisfies $\varphi$. -/
@[simp, grind =]
theorem satisfies_know {M : EpistemicKripkeModel P I S} {s : S} {i : I}
    {φ : EpistemicFormula P I} :
    M.Satisfies s (.know i φ) ↔ ∀ t : S, (s, t) ∈ M.rel i → M.Satisfies t φ := Iff.rfl

/-- Disjunction satisfaction clause for `EpistemicFormula.or`. -/
@[simp, grind =]
theorem satisfies_or {M : EpistemicKripkeModel P I S} {s : S}
    {φ ψ : EpistemicFormula P I} :
    M.Satisfies s (φ.or ψ) ↔ M.Satisfies s φ ∨ M.Satisfies s ψ := by
  classical
  simp only [EpistemicFormula.or_def, satisfies_neg, satisfies_and]
  exact ⟨fun h ↦ by_contra fun hnot ↦ h ⟨fun hp ↦ hnot (Or.inl hp), fun hq ↦ hnot (Or.inr hq)⟩,
    fun h ⟨hn1, hn2⟩ ↦ h.elim hn1 hn2⟩

/-- Material implication satisfaction clause for `EpistemicFormula.imp`. -/
@[simp, grind =]
theorem satisfies_imp {M : EpistemicKripkeModel P I S} {s : S}
    {φ ψ : EpistemicFormula P I} :
    M.Satisfies s (φ.imp ψ) ↔ (M.Satisfies s φ → M.Satisfies s ψ) := by
  classical
  simp only [EpistemicFormula.imp_def, satisfies_neg, satisfies_and]
  exact ⟨fun h hp ↦ by_contra fun hq ↦ h ⟨hp, hq⟩, fun hpq ⟨hp, hq⟩ ↦ hq (hpq hp)⟩

/-- Biconditional satisfaction clause for `EpistemicFormula.iff`. -/
@[simp, grind =]
theorem satisfies_iff {M : EpistemicKripkeModel P I S} {s : S}
    {φ ψ : EpistemicFormula P I} :
    M.Satisfies s (φ.iff ψ) ↔ (M.Satisfies s φ ↔ M.Satisfies s ψ) := by
  simp only [EpistemicFormula.iff_def, satisfies_and, satisfies_imp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Dual epistemic possibility satisfaction clause: $\mathfrak{M}, s \models
\widehat{\mathcal{K}}_i \varphi$ iff some $E(i)$-accessible world $t$ satisfies $\varphi$. -/
@[simp, grind =]
theorem satisfies_dualKnow {M : EpistemicKripkeModel P I S} {s : S} {i : I}
    {φ : EpistemicFormula P I} :
    M.Satisfies s (.dualKnow i φ) ↔ ∃ t : S, (s, t) ∈ M.rel i ∧ M.Satisfies t φ := by
  classical
  simp only [EpistemicFormula.dualKnow_def, satisfies_neg, satisfies_know]
  exact ⟨fun h ↦ by_contra fun hne ↦ h fun t ht hφ ↦ hne ⟨t, ht, hφ⟩,
    fun ⟨t, ht, hφ⟩ h ↦ h t ht hφ⟩

end EpistemicKripkeModel

namespace ArgumentKripkeModel

variable {P : Type u} {I : Type v} {W : Type w}

/-- Tarskian satisfaction relation $\mathfrak{N}, U \models \xi$ for an argument Kripke model
$\mathfrak{N} = (\mathbb{W}, A, G)$, argument $U \in \mathbb{W}$, and argument formula $\xi$. -/
def Satisfies (N : ArgumentKripkeModel P I W) (U : W) : ArgumentFormula P I → Prop
  | .avail i => U ∈ N.avail i
  | .neg ξ => ¬ N.Satisfies U ξ
  | .and ξ ζ => N.Satisfies U ξ ∧ N.Satisfies U ζ
  | .attack p ξ => ∀ V : W, (U, V) ∈ N.attack p → N.Satisfies V ξ

/-- Structural match expansion of `ArgumentKripkeModel.Satisfies`. -/
lemma satisfies_def (N : ArgumentKripkeModel P I W) (U : W) (ξ : ArgumentFormula P I) :
    N.Satisfies U ξ =
      match ξ with
      | .avail i => U ∈ N.avail i
      | .neg ζ => ¬ N.Satisfies U ζ
      | .and ζ η => N.Satisfies U ζ ∧ N.Satisfies U η
      | .attack p ζ => ∀ V : W, (U, V) ∈ N.attack p → N.Satisfies V ζ := by
  cases ξ <;> rfl

/-- Availability satisfaction clause: $\mathfrak{N}, U \models i \iff U \in G(i)$. -/
@[simp, grind =]
theorem satisfies_avail {N : ArgumentKripkeModel P I W} {U : W} {i : I} :
    N.Satisfies U (.avail i) ↔ U ∈ N.avail i := Iff.rfl

/-- Negation satisfaction clause: $\mathfrak{N}, U \models \neg \xi \iff
\mathfrak{N}, U \not\models \xi$. -/
@[simp, grind =]
theorem satisfies_neg {N : ArgumentKripkeModel P I W} {U : W} {ξ : ArgumentFormula P I} :
    N.Satisfies U (.neg ξ) ↔ ¬ N.Satisfies U ξ := Iff.rfl

/-- Conjunction satisfaction clause: $\mathfrak{N}, U \models \xi \land \zeta \iff
\mathfrak{N}, U \models \xi \text{ and } \mathfrak{N}, U \models \zeta$. -/
@[simp, grind =]
theorem satisfies_and {N : ArgumentKripkeModel P I W} {U : W}
    {ξ ζ : ArgumentFormula P I} :
    N.Satisfies U (.and ξ ζ) ↔ N.Satisfies U ξ ∧ N.Satisfies U ζ := Iff.rfl

/-- Attack modality satisfaction clause: $\mathfrak{N}, U \models \mathcal{A}_p \xi$ iff every
argument $V$ attacking $U$ with respect to $p$ satisfies $\xi$. -/
@[simp, grind =]
theorem satisfies_attack {N : ArgumentKripkeModel P I W} {U : W} {p : P}
    {ξ : ArgumentFormula P I} :
    N.Satisfies U (.attack p ξ) ↔ ∀ V : W, (U, V) ∈ N.attack p → N.Satisfies V ξ := Iff.rfl

/-- Disjunction satisfaction clause for `ArgumentFormula.or`. -/
@[simp, grind =]
theorem satisfies_or {N : ArgumentKripkeModel P I W} {U : W}
    {ξ ζ : ArgumentFormula P I} :
    N.Satisfies U (ξ.or ζ) ↔ N.Satisfies U ξ ∨ N.Satisfies U ζ := by
  classical
  simp only [ArgumentFormula.or_def, satisfies_neg, satisfies_and]
  exact ⟨fun h ↦ by_contra fun hnot ↦ h ⟨fun hp ↦ hnot (Or.inl hp), fun hq ↦ hnot (Or.inr hq)⟩,
    fun h ⟨hn1, hn2⟩ ↦ h.elim hn1 hn2⟩

/-- Material implication satisfaction clause for `ArgumentFormula.imp`. -/
@[simp, grind =]
theorem satisfies_imp {N : ArgumentKripkeModel P I W} {U : W}
    {ξ ζ : ArgumentFormula P I} :
    N.Satisfies U (ξ.imp ζ) ↔ (N.Satisfies U ξ → N.Satisfies U ζ) := by
  classical
  simp only [ArgumentFormula.imp_def, satisfies_neg, satisfies_and]
  exact ⟨fun h hp ↦ by_contra fun hq ↦ h ⟨hp, hq⟩, fun hpq ⟨hp, hq⟩ ↦ hq (hpq hp)⟩

/-- Biconditional satisfaction clause for `ArgumentFormula.iff`. -/
@[simp, grind =]
theorem satisfies_iff {N : ArgumentKripkeModel P I W} {U : W}
    {ξ ζ : ArgumentFormula P I} :
    N.Satisfies U (ξ.iff ζ) ↔ (N.Satisfies U ξ ↔ N.Satisfies U ζ) := by
  simp only [ArgumentFormula.iff_def, satisfies_and, satisfies_imp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Dual attack satisfaction clause: $\mathfrak{N}, U \models \widehat{\mathcal{A}}_p \xi$ iff
some argument $V$ attacking $U$ with respect to $p$ satisfies $\xi$. -/
@[simp, grind =]
theorem satisfies_dualAttack {N : ArgumentKripkeModel P I W} {U : W} {p : P}
    {ξ : ArgumentFormula P I} :
    N.Satisfies U (.dualAttack p ξ) ↔ ∃ V : W, (U, V) ∈ N.attack p ∧ N.Satisfies V ξ := by
  classical
  simp only [ArgumentFormula.dualAttack_def, satisfies_neg, satisfies_attack]
  exact ⟨fun h ↦ by_contra fun hne ↦ h fun V hV hξ ↦ hne ⟨V, hV, hξ⟩,
    fun ⟨V, hV, hξ⟩ h ↦ h V hV hξ⟩

/-- Defeat (overruling) characterization for the argument formula $\mathcal{A}_p \neg i$:
argument $U$ satisfies $\mathcal{A}_p \neg i$ in $\mathfrak{N}$ iff every argument $V$ attacking
$U$ with respect to $p$ is unavailable to agent $i$. -/
theorem satisfies_defeat_iff {N : ArgumentKripkeModel P I W} {U : W} {p : P} {i : I} :
    N.Satisfies U (.attack p (.neg (.avail i))) ↔
      ∀ V : W, (U, V) ∈ N.attack p → V ∉ N.avail i :=
  Iff.rfl

end ArgumentKripkeModel

/-! ### Non-Vacuity Benchmarks -/

/-- Non-vacuity witness for `EpistemicKripkeModel.IsS5` and `EpistemicKripkeModel.Satisfies` on an
infinite world carrier $\mathbb{N}$: one agent knows parity while another knows exact worlds, so
distinct modal and atom-literal-modal formulas are separated. -/
theorem exists_nontrivial_epistemicKripkeModel_isS5 :
    ∃ (M : EpistemicKripkeModel Bool Bool ℕ),
      M.IsS5 ∧
        M.Satisfies 0 (.know true (.atom true)) ∧
        ¬ M.Satisfies 1 (.know true (.atom true)) ∧
        ¬ M.Satisfies 0 (.know true (.atom false)) ∧
        M.Satisfies 0 (.know false (.atom false)) := by
  let M : EpistemicKripkeModel Bool Bool ℕ :=
    { rel := fun b ↦ match b with
        | true => {(m, n) : ℕ × ℕ | m % 2 = n % 2}
        | false => {(m, n) : ℕ × ℕ | m = n}
      val := fun p ↦ match p with
        | true => {n : ℕ | n % 2 = 0}
        | false => {n : ℕ | n = 0} }
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b with
    | true => exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
    | false => exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  · intro t ht
    change 0 % 2 = t % 2 at ht
    change t % 2 = 0
    exact ht.symm
  · intro h
    have h1 : M.Satisfies 1 (.atom true) := h 1 rfl
    change 1 % 2 = 0 at h1
    omega
  · intro h
    have h2 : M.Satisfies 2 (.atom false) := h 2 (show 0 % 2 = 2 % 2 by decide)
    change (2 : ℕ) = 0 at h2
    omega
  · intro t ht
    change (0 : ℕ) = t at ht
    change t = 0
    exact ht.symm

/-- Non-vacuity witness for `ArgumentKripkeModel.IsIrrefl` and
`ArgumentKripkeModel.satisfies_defeat_iff` on an infinite argument carrier $\mathbb{N}$: some
arguments defeat an agent with respect to a proposition while others are refuted by an available
attacker. -/
theorem exists_nontrivial_argumentKripkeModel_isIrrefl :
    ∃ (N : ArgumentKripkeModel Bool Bool ℕ),
      N.IsIrrefl ∧
        N.Satisfies 2 (.attack true (.neg (.avail false))) ∧
        ¬ N.Satisfies 0 (.attack true (.neg (.avail true))) := by
  let N : ArgumentKripkeModel Bool Bool ℕ :=
    { attack := fun _ ↦ {(m, n) : ℕ × ℕ | m < n}
      avail := fun i ↦ match i with
        | true => {n : ℕ | n % 2 = 0}
        | false => {n : ℕ | n = 0} }
  refine ⟨N, ?_, ?_, ?_⟩
  · intro _
    exact ⟨fun n h ↦ Nat.lt_irrefl n h⟩
  · rw [ArgumentKripkeModel.satisfies_defeat_iff]
    intro V hV hmem
    change 2 < V at hV
    change V = 0 at hmem
    omega
  · rw [ArgumentKripkeModel.satisfies_defeat_iff]
    intro h
    have h2 : (2 : ℕ) ∉ N.avail true := h 2 (show 0 < 2 by omega)
    exact h2 (show 2 % 2 = 0 by decide)

end Papers.arxiv_2209_13082
