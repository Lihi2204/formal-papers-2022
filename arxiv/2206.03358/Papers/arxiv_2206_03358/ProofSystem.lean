module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana de Almeida Borges, "Towards a Coq
   formalization of a quantified modal logic", arXiv:2206.03358 (v1),
   https://arxiv.org/abs/2206.03358v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03358.Syntax

/-!
# Proof System and Syntactic Metatheory of $\mathsf{QRC}_1$

This module formalizes the Hilbert-style sequent proof system `QRC1Proof` ($\varphi \leadsto \psi$)
for the Quantified Reflection Calculus with one modality ($\mathsf{QRC}_1$) in Lean with standard
axioms, together with its core derived rules, syntactic modal-depth bounds, syntactic irreflexivity
($\varphi \not\leadsto \Diamond \varphi$), mutual provability equivalence `QRC1Equiv`, recursive
bound-variable freshening `Formula.cleanBound`, modal diamond chains `IsDiamChain`, and concrete
benchmark derivations.

## Main declarations

* `Papers.arxiv_2206_03358.QRC1Proof`: deeply embedded consequence relation
  $\varphi \leadsto \psi$ of $\mathsf{QRC}_1$, comprising verum, reflexivity, conjunction rules,
  cut, diamond monotonicity, diamond transitivity, left/right universal introduction, term
  instantiation, and constant elimination.
* `Papers.arxiv_2206_03358.QRC1Proof.all_comm`, `QRC1Proof.all_sub`, `QRC1Proof.diam_all`,
  `QRC1Proof.alpha_conversion`, `QRC1Proof.term_inst_right`,
  `QRC1Proof.const_all_intro_right`: core theorems and admissible/derivable rules of
  $\mathsf{QRC}_1$.
* `Papers.arxiv_2206_03358.QRC1Proof.modalDepth_le`, `QRC1Proof.diam_irreflexive`: syntactic
  monotonicity of modal depth (`ψ.modalDepth ≤ φ.modalDepth` whenever $\varphi \leadsto \psi$) and
  syntactic proof of irreflexivity $\varphi \not\leadsto \Diamond \varphi$.
* `Papers.arxiv_2206_03358.QRC1Proof.all_mono`, `QRC1Proof.conj_mono`, `QRC1Proof.conj_iff`,
  `QRC1Proof.var_all_intro_right`: structural monotonicity and fresh-variable universal
  generalization on the right.
* `Papers.arxiv_2206_03358.QRC1Equiv`: mutual derivability ($\varphi \leadsto \psi$ and
  $\psi \leadsto \varphi$), shown to be a congruence for all connectives of $\mathsf{QRC}_1$ and
  invariant under fresh bound-variable renaming (`QRC1Equiv.all_sub_fresh`).
* `Papers.arxiv_2206_03358.Formula.cleanBound`: recursive alpha-renaming pass replacing all
  quantifier-bound variables by fresh variables $\ge B$ while preserving free variables, constants,
  modal depth, and $\mathsf{QRC}_1$-equivalence (`Formula.qrc1Equiv_cleanBound`).
* `Papers.arxiv_2206_03358.IsDiamChain`, `QRC1Proof.diam_of_chain`: inductive diamond-step chains
  collapsing non-empty sequences $\alpha \leadsto \Diamond \beta_1, \dots,
  \beta_{k-1} \leadsto \Diamond \beta_k$ into $\alpha \leadsto \Diamond \beta_k$ with strict
  modal-depth decrease.

## Source correspondence

* Section 3 (`\label{sec:QRC1}`, Definition 3.1, lines 328–347): `QRC1Proof` (`QRC1Proof` in Coq),
  including axioms and rules (i)–(x).
* Section 3 (`\label{lem:QRC1consequences}`, Lemma 3.2, lines 353–364):
  - (i) `QRC1Proof.all_comm` (`AllC`),
  - (ii) `QRC1Proof.all_sub` (`All_sub`),
  - (iii) `QRC1Proof.diam_all` (`Diam_All`),
  - (iv) `QRC1Proof.alpha_conversion` (`alphaconversion`),
  - (v) `QRC1Proof.term_inst_right` (`TermIr`),
  - (vi) `QRC1Proof.const_all_intro_right` (`Const_AllIr`).
* Section 3 (line 366): `QRC1Proof.diam_irreflexive` (`Diam_irreflexive`), proved syntactically via
  `QRC1Proof.modalDepth_le` without semantics.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03358

/-! ### Proof system `QRC1Proof` -/

/-- Deeply embedded Hilbert-style sequent calculus for the Quantified Reflection Calculus with one
modality ($\mathsf{QRC}_1$): `QRC1Proof φ ψ` denotes $\varphi \leadsto \psi$, meaning that $\psi$
follows from $\varphi$ in $\mathsf{QRC}_1$. -/
inductive QRC1Proof {sig : Signature} : Formula sig → Formula sig → Prop
  /-- Verum axiom on the right: $\varphi \leadsto \top$. -/
  | top_right (φ : Formula sig) : QRC1Proof φ .top
  /-- Identity axiom: $\varphi \leadsto \varphi$. -/
  | refl (φ : Formula sig) : QRC1Proof φ φ
  /-- Left conjunction elimination: $\varphi \wedge \psi \leadsto \varphi$. -/
  | conj_left (φ ψ : Formula sig) : QRC1Proof (.conj φ ψ) φ
  /-- Right conjunction elimination: $\varphi \wedge \psi \leadsto \psi$. -/
  | conj_right (φ ψ : Formula sig) : QRC1Proof (.conj φ ψ) ψ
  /-- Conjunction introduction on the right: from $\varphi \leadsto \psi$ and
  $\varphi \leadsto \chi$, infer $\varphi \leadsto \psi \wedge \chi$. -/
  | conj_intro {φ ψ χ : Formula sig} :
      QRC1Proof φ ψ → QRC1Proof φ χ → QRC1Proof φ (.conj ψ χ)
  /-- Cut (transitivity of consequence): from $\varphi \leadsto \psi$ and $\psi \leadsto \chi$,
  infer $\varphi \leadsto \chi$. -/
  | cut {φ ψ χ : Formula sig} :
      QRC1Proof φ ψ → QRC1Proof ψ χ → QRC1Proof φ χ
  /-- Modal diamond monotonicity: from $\varphi \leadsto \psi$, infer
  $\Diamond \varphi \leadsto \Diamond \psi$. -/
  | diam_mono {φ ψ : Formula sig} :
      QRC1Proof φ ψ → QRC1Proof (.diam φ) (.diam ψ)
  /-- Modal transitivity axiom: $\Diamond \Diamond \varphi \leadsto \Diamond \varphi$. -/
  | diam_trans (φ : Formula sig) : QRC1Proof (.diam (.diam φ)) (.diam φ)
  /-- Universal introduction on the right: from $\varphi \leadsto \psi$ with
  $x \notin \mathrm{fv}(\varphi)$, infer $\varphi \leadsto \forall x\, \psi$. -/
  | all_intro_right {φ ψ : Formula sig} {x : VarName} :
      x ∉ φ.fv → QRC1Proof φ ψ → QRC1Proof φ (.all x ψ)
  /-- Universal introduction on the left: from $\varphi[x \leftarrow t] \leadsto \psi$ with $t$
  free for $x$ in $\varphi$, infer $\forall x\, \varphi \leadsto \psi$. -/
  | all_intro_left {φ ψ : Formula sig} {x : VarName} {t : Term sig} :
      φ.FreeFor x t → QRC1Proof (φ.sub (.var x) t) ψ → QRC1Proof (.all x φ) ψ
  /-- Simultaneous term instantiation: from $\varphi \leadsto \psi$ with $t$ free for $x$ in both
  $\varphi$ and $\psi$, infer $\varphi[x \leftarrow t] \leadsto \psi[x \leftarrow t]$. -/
  | term_inst {φ ψ : Formula sig} {x : VarName} {t : Term sig} :
      φ.FreeFor x t → ψ.FreeFor x t → QRC1Proof φ ψ →
        QRC1Proof (φ.sub (.var x) t) (ψ.sub (.var x) t)
  /-- Constant elimination: from $\varphi[x \leftarrow c] \leadsto \psi[x \leftarrow c]$ where $c$
  occurs in neither $\varphi$ nor $\psi$, infer $\varphi \leadsto \psi$. -/
  | const_elim {φ ψ : Formula sig} {x : VarName} {c : sig.Consts} :
      c ∉ φ.consts → c ∉ ψ.consts →
        QRC1Proof (φ.sub (.var x) (.const c)) (ψ.sub (.var x) (.const c)) →
          QRC1Proof φ ψ

namespace QRC1Proof

section CoreConsequences

variable {sig : Signature}

/-- Universal quantifiers commute in $\mathsf{QRC}_1$:
$\forall x\, \forall y\, \varphi \leadsto \forall y\, \forall x\, \varphi$. -/
theorem all_comm (x y : VarName) (φ : Formula sig) :
    QRC1Proof (.all x (.all y φ)) (.all y (.all x φ)) := by
  have hy : QRC1Proof (.all y φ) φ :=
    all_intro_left (Formula.freeFor_var_self φ y) (by simpa using refl φ)
  have hxy : QRC1Proof (.all x (.all y φ)) (.all y φ) :=
    all_intro_left (Formula.freeFor_var_self (.all y φ) x) (by simpa using refl (.all y φ))
  have hx_not_fv : x ∉ (Formula.all x (.all y φ)).fv := by
    rw [Formula.fv_all]
    exact Finset.notMem_erase x (Formula.all y φ).fv
  have hy_not_fv : y ∉ (Formula.all x (.all y φ)).fv := by
    rw [Formula.fv_all, Formula.fv_all]
    intro hmem
    exact Finset.notMem_erase y φ.fv (Finset.mem_of_mem_erase hmem)
  exact all_intro_right hy_not_fv (all_intro_right hx_not_fv (hxy.cut hy))

/-- Universal instantiation on the right: when $t$ is free for $x$ in $\varphi$,
$\forall x\, \varphi \leadsto \varphi[x \leftarrow t]$. -/
theorem all_sub {φ : Formula sig} {x : VarName} {t : Term sig} (ht : φ.FreeFor x t) :
    QRC1Proof (.all x φ) (φ.sub (.var x) t) :=
  all_intro_left ht (refl (φ.sub (.var x) t))

/-- Barcan-type converse distribution of $\Diamond$ over $\forall$:
$\Diamond \forall x\, \varphi \leadsto \forall x\, \Diamond \varphi$. -/
theorem diam_all (x : VarName) (φ : Formula sig) :
    QRC1Proof (.diam (.all x φ)) (.all x (.diam φ)) := by
  have hall : QRC1Proof (.all x φ) φ := by
    simpa using all_sub (Formula.freeFor_var_self φ x)
  have hx_not_fv : x ∉ (Formula.diam (.all x φ)).fv := by
    rw [Formula.fv_diam, Formula.fv_all]
    exact Finset.notMem_erase x φ.fv
  exact all_intro_right hx_not_fv (diam_mono hall)

/-- Bound-variable alpha-conversion: when $y$ is free for $x$ in $\varphi$ and
$y \notin \mathrm{fv}(\varphi)$,
$\forall x\, \varphi \leadsto \forall y\, \varphi[x \leftarrow y]$. -/
theorem alpha_conversion {φ : Formula sig} {x y : VarName}
    (hf : φ.FreeFor x (.var y)) (hy : y ∉ φ.fv) :
    QRC1Proof (.all x φ) (.all y (φ.sub (.var x) (.var y))) := by
  have hy_not_all : y ∉ (Formula.all x φ).fv := by
    rw [Formula.fv_all]
    exact fun hmem ↦ hy (Finset.mem_of_mem_erase hmem)
  exact all_intro_right hy_not_all (all_sub hf)

/-- Right-hand term instantiation: if $\varphi \leadsto \psi$, $x \notin \mathrm{fv}(\varphi)$, and
$t$ is free for $x$ in $\psi$, then $\varphi \leadsto \psi[x \leftarrow t]$. -/
theorem term_inst_right {φ ψ : Formula sig} {x : VarName} {t : Term sig}
    (hx : x ∉ φ.fv) (ht : ψ.FreeFor x t) (h : QRC1Proof φ ψ) :
    QRC1Proof φ (ψ.sub (.var x) t) := by
  have hinst := term_inst (Formula.freeFor_of_not_mem_fv hx t) ht h
  rwa [Formula.sub_eq_self_of_not_mem_fv hx t] at hinst

/-- Universal introduction from a fresh constant on the right: if
$\varphi \leadsto \psi[x \leftarrow c]$ where $x \notin \mathrm{fv}(\varphi)$ and $c$ occurs in
neither $\varphi$ nor $\psi$, then $\varphi \leadsto \forall x\, \psi$. -/
theorem const_all_intro_right {φ ψ : Formula sig} {x : VarName} {c : sig.Consts}
    (hx : x ∉ φ.fv) (hcφ : c ∉ φ.consts) (hcψ : c ∉ ψ.consts)
    (h : QRC1Proof φ (ψ.sub (.var x) (.const c))) :
    QRC1Proof φ (.all x ψ) := by
  have hsub : QRC1Proof (φ.sub (.var x) (.const c)) (ψ.sub (.var x) (.const c)) := by
    rwa [Formula.sub_eq_self_of_not_mem_fv hx (.const c)]
  exact all_intro_right hx (const_elim hcφ hcψ hsub)

end CoreConsequences

/-! ### Syntactic modal depth bound and irreflexivity -/

section ModalDepth

variable {sig : Signature}

/-- Every $\mathsf{QRC}_1$ derivation decreases or preserves modal nesting depth: if
$\varphi \leadsto \psi$, then $\mathrm{modalDepth}(\psi) \le \mathrm{modalDepth}(\varphi)$. -/
theorem modalDepth_le {φ ψ : Formula sig} (h : QRC1Proof φ ψ) :
    ψ.modalDepth ≤ φ.modalDepth := by
  induction h with
  | top_right _ => simp
  | refl _ => exact Nat.le_refl _
  | conj_left _ _ => simp
  | conj_right _ _ => simp
  | conj_intro _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cut _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | diam_mono _ ih => simpa using Nat.succ_le_succ ih
  | diam_trans _ => simp
  | all_intro_right _ _ ih => simpa using ih
  | all_intro_left _ _ ih => simpa using ih
  | term_inst _ _ _ ih => simpa using ih
  | const_elim _ _ _ ih => simpa using ih

/-- Every diamond consequence strictly decreases modal depth: if
$\varphi \leadsto \Diamond \psi$, then
$\mathrm{modalDepth}(\psi) < \mathrm{modalDepth}(\varphi)$. -/
theorem diam_step_modalDepth_lt {φ ψ : Formula sig} (h : QRC1Proof φ (.diam ψ)) :
    ψ.modalDepth < φ.modalDepth := by
  have hle := h.modalDepth_le
  rw [Formula.modalDepth_diam] at hle
  exact Nat.lt_of_succ_le hle

/-- Syntactic irreflexivity of $\mathsf{QRC}_1$: no formula $\varphi$ satisfies
$\varphi \leadsto \Diamond \varphi$. -/
theorem diam_irreflexive (φ : Formula sig) : ¬ QRC1Proof φ (.diam φ) :=
  fun h ↦ Nat.lt_irrefl φ.modalDepth (diam_step_modalDepth_lt h)

/-- Verum $\top$ cannot prove any diamond formula $\Diamond \varphi$ in $\mathsf{QRC}_1$. -/
theorem not_top_diam (φ : Formula sig) : ¬ QRC1Proof .top (.diam φ) := fun h ↦ by
  have hlt := diam_step_modalDepth_lt h
  rw [Formula.modalDepth_top] at hlt
  exact Nat.not_lt_zero _ hlt

/-- No atomic formula $P(t_0, \dots, t_{n-1})$ can prove a diamond formula $\Diamond \varphi$ in
$\mathsf{QRC}_1$. -/
theorem not_atom_diam (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) (φ : Formula sig) :
    ¬ QRC1Proof (.atom P ts) (.diam φ) := fun h ↦ by
  have hlt := diam_step_modalDepth_lt h
  rw [Formula.modalDepth_atom] at hlt
  exact Nat.not_lt_zero _ hlt

end ModalDepth

/-! ### Structural derivability and fresh-variable quantifier introduction -/

section Structural

variable {sig : Signature}

/-- Conjunction on the right is characterized by derivability of both conjuncts. -/
@[simp, grind =]
theorem conj_iff {φ ψ χ : Formula sig} :
    QRC1Proof φ (.conj ψ χ) ↔ QRC1Proof φ ψ ∧ QRC1Proof φ χ :=
  ⟨fun h ↦ ⟨h.cut (conj_left ψ χ), h.cut (conj_right ψ χ)⟩,
    fun ⟨h₁, h₂⟩ ↦ conj_intro h₁ h₂⟩

/-- Monotonicity of conjunction in both arguments: if $\varphi_1 \leadsto \psi_1$ and
$\varphi_2 \leadsto \psi_2$, then $\varphi_1 \wedge \varphi_2 \leadsto \psi_1 \wedge \psi_2$. -/
theorem conj_mono {φ₁ φ₂ ψ₁ ψ₂ : Formula sig}
    (h₁ : QRC1Proof φ₁ ψ₁) (h₂ : QRC1Proof φ₂ ψ₂) :
    QRC1Proof (.conj φ₁ φ₂) (.conj ψ₁ ψ₂) :=
  conj_intro ((conj_left φ₁ φ₂).cut h₁) ((conj_right φ₁ φ₂).cut h₂)

/-- Commutativity of conjunction: $\varphi \wedge \psi \leadsto \psi \wedge \varphi$. -/
theorem conj_comm (φ ψ : Formula sig) : QRC1Proof (.conj φ ψ) (.conj ψ φ) :=
  conj_intro (conj_right φ ψ) (conj_left φ ψ)

/-- Idempotence of conjunction: $\varphi \leadsto \varphi \wedge \varphi$. -/
theorem conj_idem (φ : Formula sig) : QRC1Proof φ (.conj φ φ) :=
  conj_intro (refl φ) (refl φ)

/-- Left-to-right associativity of conjunction:
$(\varphi \wedge \psi) \wedge \chi \leadsto \varphi \wedge (\psi \wedge \chi)$. -/
theorem conj_assoc_left (φ ψ χ : Formula sig) :
    QRC1Proof (.conj (.conj φ ψ) χ) (.conj φ (.conj ψ χ)) :=
  conj_intro ((conj_left (.conj φ ψ) χ).cut (conj_left φ ψ))
    (conj_intro ((conj_left (.conj φ ψ) χ).cut (conj_right φ ψ)) (conj_right (.conj φ ψ) χ))

/-- Right-to-left associativity of conjunction:
$\varphi \wedge (\psi \wedge \chi) \leadsto (\varphi \wedge \psi) \wedge \chi$. -/
theorem conj_assoc_right (φ ψ χ : Formula sig) :
    QRC1Proof (.conj φ (.conj ψ χ)) (.conj (.conj φ ψ) χ) :=
  conj_intro (conj_intro (conj_left φ (.conj ψ χ))
    ((conj_right φ (.conj ψ χ)).cut (conj_left ψ χ)))
    ((conj_right φ (.conj ψ χ)).cut (conj_right ψ χ))

/-- Weakening on the left via a right conjunct: if $\varphi \leadsto \chi$, then
$\varphi \wedge \psi \leadsto \chi$. -/
theorem conj_left_of_proof {φ ψ χ : Formula sig} (h : QRC1Proof φ χ) :
    QRC1Proof (.conj φ ψ) χ :=
  (conj_left φ ψ).cut h

/-- Weakening on the left via a left conjunct: if $\psi \leadsto \chi$, then
$\varphi \wedge \psi \leadsto \chi$. -/
theorem conj_right_of_proof {φ ψ χ : Formula sig} (h : QRC1Proof ψ χ) :
    QRC1Proof (.conj φ ψ) χ :=
  (conj_right φ ψ).cut h

/-- Modal diamond distributes subadditively over conjunction:
$\Diamond (\varphi \wedge \psi) \leadsto \Diamond \varphi \wedge \Diamond \psi$. -/
theorem diam_conj (φ ψ : Formula sig) :
    QRC1Proof (.diam (.conj φ ψ)) (.conj (.diam φ) (.diam ψ)) :=
  conj_intro (diam_mono (conj_left φ ψ)) (diam_mono (conj_right φ ψ))

/-- Elimination of a universal quantifier at its own bound variable:
$\forall x\, \varphi \leadsto \varphi$. -/
theorem all_elim_self (x : VarName) (φ : Formula sig) : QRC1Proof (.all x φ) φ := by
  simpa using all_sub (Formula.freeFor_var_self φ x)

/-- Introduction of a vacuous universal quantifier when $x \notin \mathrm{fv}(\varphi)$:
$\varphi \leadsto \forall x\, \varphi$. -/
theorem all_vacuous {φ : Formula sig} {x : VarName} (hx : x ∉ φ.fv) :
    QRC1Proof φ (.all x φ) :=
  all_intro_right hx (refl φ)

/-- Monotonicity of universal quantification: if $\varphi \leadsto \psi$, then
$\forall x\, \varphi \leadsto \forall x\, \psi$. -/
theorem all_mono {φ ψ : Formula sig} (x : VarName) (h : QRC1Proof φ ψ) :
    QRC1Proof (.all x φ) (.all x ψ) := by
  have hx : x ∉ (Formula.all x φ).fv := by
    rw [Formula.fv_all]
    exact Finset.notMem_erase x φ.fv
  exact all_intro_right hx ((all_elim_self x φ).cut h)

/-- Distribution of $\forall$ over conjunction (left-to-right):
$\forall x\, (\varphi \wedge \psi) \leadsto (\forall x\, \varphi) \wedge (\forall x\, \psi)$. -/
theorem all_conj (x : VarName) (φ ψ : Formula sig) :
    QRC1Proof (.all x (.conj φ ψ)) (.conj (.all x φ) (.all x ψ)) :=
  conj_intro (all_mono x (conj_left φ ψ)) (all_mono x (conj_right φ ψ))

/-- Distribution of $\forall$ over conjunction (right-to-left):
$(\forall x\, \varphi) \wedge (\forall x\, \psi) \leadsto \forall x\, (\varphi \wedge \psi)$. -/
theorem conj_all (x : VarName) (φ ψ : Formula sig) :
    QRC1Proof (.conj (.all x φ) (.all x ψ)) (.all x (.conj φ ψ)) := by
  have hx : x ∉ (Formula.conj (.all x φ) (.all x ψ)).fv := by
    rw [Formula.fv_conj, Formula.fv_all, Formula.fv_all, Finset.mem_union]
    rintro (h₁ | h₂)
    · exact Finset.notMem_erase x φ.fv h₁
    · exact Finset.notMem_erase x ψ.fv h₂
  exact all_intro_right hx (conj_mono (all_elim_self x φ) (all_elim_self x ψ))

/-- Universal generalization on the right from a fresh variable $z$: if
$\varphi \leadsto \psi[x \leftarrow z]$ where $z \notin \mathrm{fv}(\varphi)$ and
$z \notin \mathrm{allVars}(\psi)$, then $\varphi \leadsto \forall x\, \psi$. -/
theorem var_all_intro_right {φ ψ : Formula sig} {x z : VarName}
    (hzφ : z ∉ φ.fv) (hzψ : z ∉ ψ.allVars)
    (h : QRC1Proof φ (ψ.sub (.var x) (.var z))) :
    QRC1Proof φ (.all x ψ) := by
  by_cases hzx : z = x
  · subst hzx
    rw [Formula.sub_var_self] at h
    exact all_intro_right hzφ h
  · have hgen : QRC1Proof φ (.all z (ψ.sub (.var x) (.var z))) := all_intro_right hzφ h
    have halpha : QRC1Proof (.all z (ψ.sub (.var x) (.var z))) (.all x ψ) := by
      simpa [Formula.sub_var_cancel_of_not_mem_allVars hzψ x] using
        alpha_conversion (Formula.freeFor_rev_of_not_mem_allVars hzψ x)
          (Formula.not_mem_fv_sub_var_of_ne hzx)
    exact hgen.cut halpha

private lemma term_sub_var_trans_of_not_mem_fv {u : Term sig} {z : VarName}
    (hz : z ∉ u.fv) (x : VarName) (t : Term sig) :
    (u.sub (.var x) (.var z)).sub (.var z) t = u.sub (.var x) t := by
  cases u with
  | var y =>
    have hyz : y ≠ z := fun h ↦ hz (by simp [h])
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [Term.sub_of_ne (fun h ↦ hyx (Term.var.inj h)),
        Term.sub_of_ne (fun h ↦ hyz (Term.var.inj h))]
  | const _ => simp

private lemma formula_sub_var_trans_of_not_mem_allVars {φ : Formula sig} {z : VarName}
    (hz : z ∉ φ.allVars) (x : VarName) (t : Term sig) :
    (φ.sub (.var x) (.var z)).sub (.var z) t = φ.sub (.var x) t := by
  induction φ with
  | top => simp
  | atom P ts =>
    simp only [Formula.allVars_atom, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_exists] at hz
    simp only [Formula.sub_atom, Formula.atom.injEq, heq_eq_eq, true_and]
    funext i
    exact term_sub_var_trans_of_not_mem_fv (hz i) x t
  | conj _ _ ihφ ihψ =>
    simp only [Formula.allVars_conj, Finset.mem_union, not_or] at hz
    simp [ihφ hz.1, ihψ hz.2]
  | diam _ ih =>
    simp only [Formula.allVars_diam] at hz
    simp [ih hz]
  | all y φ ih =>
    simp only [Formula.allVars_all, Finset.mem_insert, not_or] at hz
    rcases hz with ⟨hzy, hzφ⟩
    by_cases hxy : x = y
    · subst hxy
      simp only [Formula.sub_all_same]
      refine Formula.sub_eq_self_of_not_mem_fv (fun hzfv ↦ ?_) t
      rw [Formula.fv_all] at hzfv
      exact hzφ (Formula.fv_subset_allVars φ (Finset.mem_of_mem_erase hzfv))
    · simp [hxy, hzy, ih hzφ]

/-- Unrestricted constant universal introduction on the right: if
$\varphi \leadsto \psi[x \leftarrow c]$ where $c$ occurs in neither $\varphi$ nor $\psi$ (even if
$x$ occurs free in $\varphi$), then $\varphi \leadsto \forall x\, \psi$. -/
theorem const_all_intro_right_of_not_mem_consts {φ ψ : Formula sig} {x : VarName}
    {c : sig.Consts} (hcφ : c ∉ φ.consts) (hcψ : c ∉ ψ.consts)
    (h : QRC1Proof φ (ψ.sub (.var x) (.const c))) :
    QRC1Proof φ (.all x ψ) := by
  let z := freshVar (φ.fv ∪ ψ.allVars)
  have hz_not_mem : z ∉ φ.fv ∪ ψ.allVars := freshVar_notMem (φ.fv ∪ ψ.allVars)
  have hzφ : z ∉ φ.fv := fun hmem ↦ hz_not_mem (Finset.mem_union_left _ hmem)
  have hzψ : z ∉ ψ.allVars := fun hmem ↦ hz_not_mem (Finset.mem_union_right _ hmem)
  have hsub :
      QRC1Proof (φ.sub (.var z) (.const c))
        ((ψ.sub (.var x) (.var z)).sub (.var z) (.const c)) := by
    rwa [Formula.sub_eq_self_of_not_mem_fv hzφ (.const c),
      formula_sub_var_trans_of_not_mem_allVars hzψ x (.const c)]
  have hz_proof : QRC1Proof φ (ψ.sub (.var x) (.var z)) :=
    const_elim hcφ (Formula.not_mem_consts_sub_var_var hcψ x z) hsub
  exact var_all_intro_right hzφ hzψ hz_proof

end Structural

end QRC1Proof

/-! ### Mutual provability equivalence `QRC1Equiv` -/

/-- Mutual derivability equivalence in $\mathsf{QRC}_1$: `QRC1Equiv φ ψ` holds when both
$\varphi \leadsto \psi$ and $\psi \leadsto \varphi$ are derivable. -/
def QRC1Equiv {sig : Signature} (φ ψ : Formula sig) : Prop :=
  QRC1Proof φ ψ ∧ QRC1Proof ψ φ

theorem qrc1Equiv_def {sig : Signature} (φ ψ : Formula sig) :
    QRC1Equiv φ ψ = (QRC1Proof φ ψ ∧ QRC1Proof ψ φ) := rfl

@[simp, grind =]
theorem qrc1Equiv_iff {sig : Signature} {φ ψ : Formula sig} :
    QRC1Equiv φ ψ ↔ QRC1Proof φ ψ ∧ QRC1Proof ψ φ := Iff.rfl

namespace QRC1Equiv

section Congruence

variable {sig : Signature}

/-- Reflexivity of $\mathsf{QRC}_1$-equivalence. -/
theorem refl (φ : Formula sig) : QRC1Equiv φ φ :=
  ⟨QRC1Proof.refl φ, QRC1Proof.refl φ⟩

/-- Symmetry of $\mathsf{QRC}_1$-equivalence. -/
theorem symm {φ ψ : Formula sig} (h : QRC1Equiv φ ψ) : QRC1Equiv ψ φ :=
  ⟨h.2, h.1⟩

/-- Transitivity of $\mathsf{QRC}_1$-equivalence. -/
theorem trans {φ ψ χ : Formula sig} (h₁ : QRC1Equiv φ ψ) (h₂ : QRC1Equiv ψ χ) :
    QRC1Equiv φ χ :=
  ⟨h₁.1.cut h₂.1, h₂.2.cut h₁.2⟩

/-- `QRC1Equiv` is an equivalence relation on `Formula sig`. -/
theorem equivalence (sig : Signature) : Equivalence (QRC1Equiv (sig := sig)) :=
  ⟨refl, symm, trans⟩

/-- Canonical `Setoid` on `Formula sig` induced by `QRC1Equiv` (for building the Lindenbaum-style
poset of formulas). -/
def setoid (sig : Signature) : Setoid (Formula sig) where
  r := QRC1Equiv
  iseqv := equivalence sig

/-- Congruence of `QRC1Equiv` under conjunction. -/
theorem conj_congr {φ₁ φ₂ ψ₁ ψ₂ : Formula sig}
    (h₁ : QRC1Equiv φ₁ ψ₁) (h₂ : QRC1Equiv φ₂ ψ₂) :
    QRC1Equiv (.conj φ₁ φ₂) (.conj ψ₁ ψ₂) :=
  ⟨QRC1Proof.conj_mono h₁.1 h₂.1, QRC1Proof.conj_mono h₁.2 h₂.2⟩

/-- Commutativity of conjunction up to `QRC1Equiv`. -/
theorem conj_comm (φ ψ : Formula sig) : QRC1Equiv (.conj φ ψ) (.conj ψ φ) :=
  ⟨QRC1Proof.conj_comm φ ψ, QRC1Proof.conj_comm ψ φ⟩

/-- Associativity of conjunction up to `QRC1Equiv`. -/
theorem conj_assoc (φ ψ χ : Formula sig) :
    QRC1Equiv (.conj (.conj φ ψ) χ) (.conj φ (.conj ψ χ)) :=
  ⟨QRC1Proof.conj_assoc_left φ ψ χ, QRC1Proof.conj_assoc_right φ ψ χ⟩

/-- Idempotence of conjunction up to `QRC1Equiv`. -/
theorem conj_idem (φ : Formula sig) : QRC1Equiv (.conj φ φ) φ :=
  ⟨QRC1Proof.conj_left φ φ, QRC1Proof.conj_idem φ⟩

/-- Right identity of $\top$ for conjunction up to `QRC1Equiv`. -/
theorem conj_top_right (φ : Formula sig) : QRC1Equiv (.conj φ .top) φ :=
  ⟨QRC1Proof.conj_left φ .top, QRC1Proof.conj_intro (QRC1Proof.refl φ) (QRC1Proof.top_right φ)⟩

/-- Left identity of $\top$ for conjunction up to `QRC1Equiv`. -/
theorem conj_top_left (φ : Formula sig) : QRC1Equiv (.conj .top φ) φ :=
  ⟨QRC1Proof.conj_right .top φ, QRC1Proof.conj_intro (QRC1Proof.top_right φ) (QRC1Proof.refl φ)⟩

/-- Congruence of `QRC1Equiv` under modal diamond $\Diamond$. -/
theorem diam_congr {φ ψ : Formula sig} (h : QRC1Equiv φ ψ) :
    QRC1Equiv (.diam φ) (.diam ψ) :=
  ⟨QRC1Proof.diam_mono h.1, QRC1Proof.diam_mono h.2⟩

/-- Congruence of `QRC1Equiv` under universal quantification $\forall x$. -/
theorem all_congr {φ ψ : Formula sig} (x : VarName) (h : QRC1Equiv φ ψ) :
    QRC1Equiv (.all x φ) (.all x ψ) :=
  ⟨QRC1Proof.all_mono x h.1, QRC1Proof.all_mono x h.2⟩

/-- Commutativity of universal quantifiers up to `QRC1Equiv`. -/
theorem all_comm (x y : VarName) (φ : Formula sig) :
    QRC1Equiv (.all x (.all y φ)) (.all y (.all x φ)) :=
  ⟨QRC1Proof.all_comm x y φ, QRC1Proof.all_comm y x φ⟩

/-- Distribution of universal quantification over conjunction up to `QRC1Equiv`. -/
theorem all_conj (x : VarName) (φ ψ : Formula sig) :
    QRC1Equiv (.all x (.conj φ ψ)) (.conj (.all x φ) (.all x ψ)) :=
  ⟨QRC1Proof.all_conj x φ ψ, QRC1Proof.conj_all x φ ψ⟩

/-- Vacuous universal quantification is $\mathsf{QRC}_1$-equivalent to the body when
$x \notin \mathrm{fv}(\varphi)$. -/
theorem all_vacuous {φ : Formula sig} {x : VarName} (hx : x ∉ φ.fv) :
    QRC1Equiv (.all x φ) φ :=
  ⟨QRC1Proof.all_elim_self x φ, QRC1Proof.all_vacuous hx⟩

/-- Provability `QRC1Proof` respects `QRC1Equiv` in both antecedent and succedent. -/
theorem qrc1Proof_congr {φ₁ φ₂ ψ₁ ψ₂ : Formula sig}
    (hφ : QRC1Equiv φ₁ φ₂) (hψ : QRC1Equiv ψ₁ ψ₂) :
    QRC1Proof φ₁ ψ₁ ↔ QRC1Proof φ₂ ψ₂ :=
  ⟨fun h ↦ hφ.2.cut (h.cut hψ.1), fun h ↦ hφ.1.cut (h.cut hψ.2)⟩

/-- Provability `QRC1Proof` respects `QRC1Equiv` in the antecedent. -/
theorem qrc1Proof_congr_left {φ₁ φ₂ : Formula sig} (hφ : QRC1Equiv φ₁ φ₂) (ψ : Formula sig) :
    QRC1Proof φ₁ ψ ↔ QRC1Proof φ₂ ψ :=
  qrc1Proof_congr hφ (refl ψ)

/-- Provability `QRC1Proof` respects `QRC1Equiv` in the succedent. -/
theorem qrc1Proof_congr_right (φ : Formula sig) {ψ₁ ψ₂ : Formula sig} (hψ : QRC1Equiv ψ₁ ψ₂) :
    QRC1Proof φ ψ₁ ↔ QRC1Proof φ ψ₂ :=
  qrc1Proof_congr (refl φ) hψ

/-- $\mathsf{QRC}_1$-equivalent formulas have identical modal depth. -/
theorem modalDepth_eq {φ ψ : Formula sig} (h : QRC1Equiv φ ψ) :
    φ.modalDepth = ψ.modalDepth :=
  Nat.le_antisymm h.2.modalDepth_le h.1.modalDepth_le

/-- Renaming a universally bound variable $x$ to any completely fresh variable
$z \notin \mathrm{allVars}(\varphi)$ yields a $\mathsf{QRC}_1$-equivalent formula:
$\forall x\, \varphi \equiv \forall z\, \varphi[x \leftarrow z]$. -/
theorem all_sub_fresh {φ : Formula sig} (x : VarName) {z : VarName} (hz : z ∉ φ.allVars) :
    QRC1Equiv (.all x φ) (.all z (φ.sub (.var x) (.var z))) := by
  have hz_bv : z ∉ φ.boundVars := fun h ↦ hz (Formula.boundVars_subset_allVars φ h)
  have hz_fv : z ∉ φ.fv := fun h ↦ hz (Formula.fv_subset_allVars φ h)
  refine ⟨QRC1Proof.alpha_conversion (Formula.freeFor_var_of_not_mem_boundVars hz_bv x) hz_fv, ?_⟩
  have hz_all_fv : z ∉ (Formula.all z (φ.sub (.var x) (.var z))).fv := by
    rw [Formula.fv_all]
    exact Finset.notMem_erase z _
  exact QRC1Proof.var_all_intro_right hz_all_fv hz
    (QRC1Proof.all_elim_self z (φ.sub (.var x) (.var z)))

end Congruence

end QRC1Equiv

/-! ### Recursive bound-variable freshening `Formula.cleanBound` -/

namespace Formula

section CleanBound

variable {sig : Signature}

/-- Recursively alpha-renames all quantifier-bound variables of a formula to fresh variables
$\ge B$, threading the fresh-variable counter through subformulas and returning `(φ', B')` where
`B'` is the updated counter. -/
def cleanBound (B : VarName) : Formula sig → Formula sig × VarName
  | .top => (.top, B)
  | .atom P ts => (.atom P ts, B)
  | .conj φ ψ =>
    let (φ', B₁) := φ.cleanBound B
    let (ψ', B₂) := ψ.cleanBound B₁
    (.conj φ' ψ', B₂)
  | .diam φ =>
    let (φ', B₁) := φ.cleanBound B
    (.diam φ', B₁)
  | .all x φ =>
    let (φ', B₁) := φ.cleanBound B
    (.all B₁ (φ'.sub (.var x) (.var B₁)), B₁ + 1)

theorem cleanBound_def (B : VarName) (φ : Formula sig) :
    φ.cleanBound B =
      match φ with
      | .top => (.top, B)
      | .atom P ts => (.atom P ts, B)
      | .conj φ₁ φ₂ =>
        let (φ₁', B₁) := φ₁.cleanBound B
        let (φ₂', B₂) := φ₂.cleanBound B₁
        (.conj φ₁' φ₂', B₂)
      | .diam φ₁ =>
        let (φ₁', B₁) := φ₁.cleanBound B
        (.diam φ₁', B₁)
      | .all x φ₁ =>
        let (φ₁', B₁) := φ₁.cleanBound B
        (.all B₁ (φ₁'.sub (.var x) (.var B₁)), B₁ + 1) := by
  cases φ <;> rfl

@[simp, grind =]
theorem cleanBound_top (B : VarName) : (top : Formula sig).cleanBound B = (top, B) := rfl

@[simp, grind =]
theorem cleanBound_atom (B : VarName) (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    (atom P ts).cleanBound B = (atom P ts, B) := rfl

@[simp, grind =]
theorem cleanBound_conj (B : VarName) (φ ψ : Formula sig) :
    (conj φ ψ).cleanBound B =
      (conj (φ.cleanBound B).1 (ψ.cleanBound (φ.cleanBound B).2).1,
        (ψ.cleanBound (φ.cleanBound B).2).2) := rfl

@[simp, grind =]
theorem cleanBound_diam (B : VarName) (φ : Formula sig) :
    (diam φ).cleanBound B = (diam (φ.cleanBound B).1, (φ.cleanBound B).2) := rfl

@[simp, grind =]
theorem cleanBound_all (B : VarName) (x : VarName) (φ : Formula sig) :
    (all x φ).cleanBound B =
      (all (φ.cleanBound B).2 ((φ.cleanBound B).1.sub (.var x) (.var (φ.cleanBound B).2)),
        (φ.cleanBound B).2 + 1) := rfl

/-- The fresh-variable counter returned by `Formula.cleanBound` is monotone (`B ≤ B'`). -/
theorem le_cleanBound_snd (B : VarName) (φ : Formula sig) : B ≤ (φ.cleanBound B).2 := by
  induction φ generalizing B with
  | top | atom _ _ => exact Nat.le_refl B
  | conj φ ψ ihφ ihψ => exact (ihφ B).trans (ihψ (φ.cleanBound B).2)
  | diam _ ih => exact ih B
  | all _ _ ih => exact Nat.le_succ_of_le (ih B)

/-- When `B` strictly exceeds every variable in `φ.allVars`, `φ.cleanBound B` preserves `φ.fv` and
places all quantifier-bound variables strictly within the half-open interval
`[B, (φ.cleanBound B).2)`. -/
theorem cleanBound_fv_and_boundVars {B : VarName} {φ : Formula sig}
    (hB : ∀ v ∈ φ.allVars, v < B) :
    (φ.cleanBound B).1.fv = φ.fv ∧
      ∀ v ∈ (φ.cleanBound B).1.boundVars, B ≤ v ∧ v < (φ.cleanBound B).2 := by
  induction φ generalizing B with
  | top => simp
  | atom _ _ => simp
  | conj φ ψ ihφ ihψ =>
    have hBφ : ∀ v ∈ φ.allVars, v < B :=
      fun v hv ↦ hB v (by rw [allVars_conj]; exact Finset.mem_union_left _ hv)
    have hBB₁ : B ≤ (φ.cleanBound B).2 := le_cleanBound_snd B φ
    have hB₁B₂ : (φ.cleanBound B).2 ≤ (ψ.cleanBound (φ.cleanBound B).2).2 :=
      le_cleanBound_snd (φ.cleanBound B).2 ψ
    have hBψ : ∀ v ∈ ψ.allVars, v < (φ.cleanBound B).2 := fun v hv ↦
      Nat.lt_of_lt_of_le (hB v (by rw [allVars_conj]; exact Finset.mem_union_right _ hv)) hBB₁
    rcases ihφ hBφ with ⟨hfv₁, hbv₁⟩
    rcases ihψ hBψ with ⟨hfv₂, hbv₂⟩
    refine ⟨by simp [hfv₁, hfv₂], fun v hv ↦ ?_⟩
    simp only [cleanBound_conj, boundVars_conj, Finset.mem_union] at hv
    rcases hv with hv₁ | hv₂
    · exact ⟨(hbv₁ v hv₁).1, Nat.lt_of_lt_of_le (hbv₁ v hv₁).2 hB₁B₂⟩
    · exact ⟨hBB₁.trans (hbv₂ v hv₂).1, (hbv₂ v hv₂).2⟩
  | diam φ ih =>
    simpa using ih hB
  | all x φ ih =>
    have hBφ : ∀ v ∈ φ.allVars, v < B :=
      fun v hv ↦ hB v (by rw [allVars_all]; exact Finset.mem_insert_of_mem hv)
    have hBB₁ : B ≤ (φ.cleanBound B).2 := le_cleanBound_snd B φ
    rcases ih hBφ with ⟨hfv, hbv⟩
    set φ' := (φ.cleanBound B).1
    set B₁ := (φ.cleanBound B).2
    have hB₁_not_fv : B₁ ∉ φ'.fv := by
      rw [hfv]
      exact fun hmem ↦
        Nat.not_lt_of_ge hBB₁ (hBφ B₁ (fv_subset_allVars φ hmem))
    have hB₁_not_bv : B₁ ∉ φ'.boundVars :=
      fun hmem ↦ Nat.lt_irrefl B₁ (hbv B₁ hmem).2
    refine ⟨?_, ?_⟩
    · simp only [cleanBound_all, fv_all]
      by_cases hx : x ∈ φ'.fv
      · have hsub_fv : (φ'.sub (.var x) (.var B₁)).fv = φ'.fv.erase x ∪ {B₁} := by
          simpa using fv_sub_var_eq_of_mem_fv (freeFor_var_of_not_mem_boundVars hB₁_not_bv x) hx
        rw [hsub_fv]
        ext v
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, hfv]
        constructor
        · rintro ⟨hvB₁, hv | rfl⟩
          · exact hv
          · exact (hvB₁ rfl).elim
        · intro hv
          refine ⟨?_, Or.inl hv⟩
          rintro rfl
          exact hB₁_not_fv (hfv.symm ▸ hv.2)
      · rw [sub_eq_self_of_not_mem_fv hx (.var B₁),
          Finset.erase_eq_of_notMem hB₁_not_fv, hfv,
          Finset.erase_eq_of_notMem (by rwa [← hfv])]
    · intro v hv
      simp only [cleanBound_all, boundVars_all, boundVars_sub, Finset.mem_insert] at hv
      rcases hv with rfl | hv'
      · exact ⟨hBB₁, Nat.lt_succ_self B₁⟩
      · exact ⟨(hbv v hv').1, Nat.lt_succ_of_lt (hbv v hv').2⟩

/-- `Formula.cleanBound B` preserves the set of free variables whenever `B` strictly bounds
`φ.allVars`. -/
theorem cleanBound_fv {B : VarName} {φ : Formula sig} (hB : ∀ v ∈ φ.allVars, v < B) :
    (φ.cleanBound B).1.fv = φ.fv :=
  (cleanBound_fv_and_boundVars hB).1

/-- Every bound variable of `(φ.cleanBound B).1` lies in `[B, (φ.cleanBound B).2)` whenever `B`
strictly bounds `φ.allVars`. -/
theorem cleanBound_boundVars_mem {B : VarName} {φ : Formula sig}
    (hB : ∀ v ∈ φ.allVars, v < B) {v : VarName} (hv : v ∈ (φ.cleanBound B).1.boundVars) :
    B ≤ v ∧ v < (φ.cleanBound B).2 :=
  (cleanBound_fv_and_boundVars hB).2 v hv

/-- Every variable (free or bound) of `(φ.cleanBound B).1` is strictly less than
`(φ.cleanBound B).2` whenever `B` strictly bounds `φ.allVars`. -/
theorem cleanBound_allVars_lt {B : VarName} {φ : Formula sig}
    (hB : ∀ v ∈ φ.allVars, v < B) :
    ∀ v ∈ (φ.cleanBound B).1.allVars, v < (φ.cleanBound B).2 := by
  intro v hv
  rw [allVars_def, Finset.mem_union] at hv
  rcases hv with hfv | hbv
  · rw [cleanBound_fv hB] at hfv
    exact Nat.lt_of_lt_of_le (hB v (fv_subset_allVars φ hfv)) (le_cleanBound_snd B φ)
  · exact (cleanBound_boundVars_mem hB hbv).2

/-- In `(φ.cleanBound B).1`, the free variables and bound variables are disjoint whenever `B`
strictly bounds `φ.allVars`. -/
theorem disjoint_fv_boundVars_cleanBound {B : VarName} {φ : Formula sig}
    (hB : ∀ v ∈ φ.allVars, v < B) :
    Disjoint (φ.cleanBound B).1.fv (φ.cleanBound B).1.boundVars := by
  rw [Finset.disjoint_left]
  intro v hfv hbv
  rw [cleanBound_fv hB] at hfv
  exact Nat.not_lt_of_ge (cleanBound_boundVars_mem hB hbv).1 (hB v (fv_subset_allVars φ hfv))

/-- Any term `t` whose variables are strictly below `B` is free for every variable `x` in
`(φ.cleanBound B).1` whenever `B` strictly bounds `φ.allVars`. -/
theorem cleanBound_freeFor_of_fv_lt {B : VarName} {φ : Formula sig}
    (hB : ∀ v ∈ φ.allVars, v < B) {t : Term sig} (ht : ∀ v ∈ t.fv, v < B) (x : VarName) :
    (φ.cleanBound B).1.FreeFor x t := by
  refine freeFor_of_disjoint_fv_boundVars (Finset.disjoint_left.mpr fun v hvt hvbv ↦ ?_) x
  exact Nat.not_lt_of_ge (cleanBound_boundVars_mem hB hvbv).1 (ht v hvt)

/-- `Formula.cleanBound` preserves the set of constant symbols occurring in a formula. -/
@[simp, grind =]
theorem cleanBound_consts (B : VarName) (φ : Formula sig) :
    (φ.cleanBound B).1.consts = φ.consts := by
  induction φ generalizing B with
  | top | atom _ _ => rfl
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | diam _ ih => simp [ih]
  | all _ _ ih => simp [ih]

/-- `Formula.cleanBound` preserves modal nesting depth. -/
@[simp, grind =]
theorem cleanBound_modalDepth (B : VarName) (φ : Formula sig) :
    (φ.cleanBound B).1.modalDepth = φ.modalDepth := by
  induction φ generalizing B with
  | top | atom _ _ => rfl
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | diam _ ih => simp [ih]
  | all _ _ ih => simp [ih]

/-- `Formula.cleanBound` preserves logical connective complexity. -/
@[simp, grind =]
theorem cleanBound_complexity (B : VarName) (φ : Formula sig) :
    (φ.cleanBound B).1.complexity = φ.complexity := by
  induction φ generalizing B with
  | top | atom _ _ => rfl
  | conj φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | diam _ ih => simp [ih]
  | all _ _ ih => simp [ih]

/-- When `B` strictly bounds `φ.allVars`, `φ` is $\mathsf{QRC}_1$-equivalent to its bound-variable
cleaned form `(φ.cleanBound B).1`. -/
theorem qrc1Equiv_cleanBound {B : VarName} {φ : Formula sig}
    (hB : ∀ v ∈ φ.allVars, v < B) :
    QRC1Equiv φ (φ.cleanBound B).1 := by
  induction φ generalizing B with
  | top | atom _ _ => exact QRC1Equiv.refl _
  | conj φ ψ ihφ ihψ =>
    have hBφ : ∀ v ∈ φ.allVars, v < B :=
      fun v hv ↦ hB v (by rw [allVars_conj]; exact Finset.mem_union_left _ hv)
    have hBψ : ∀ v ∈ ψ.allVars, v < (φ.cleanBound B).2 := fun v hv ↦
      Nat.lt_of_lt_of_le (hB v (by rw [allVars_conj]; exact Finset.mem_union_right _ hv))
        (le_cleanBound_snd B φ)
    exact QRC1Equiv.conj_congr (ihφ hBφ) (ihψ hBψ)
  | diam _ ih =>
    exact QRC1Equiv.diam_congr (ih hB)
  | all x φ ih =>
    have hBφ : ∀ v ∈ φ.allVars, v < B :=
      fun v hv ↦ hB v (by rw [allVars_all]; exact Finset.mem_insert_of_mem hv)
    have hB₁_fresh : (φ.cleanBound B).2 ∉ (φ.cleanBound B).1.allVars :=
      fun hmem ↦ Nat.lt_irrefl _ (cleanBound_allVars_lt hBφ _ hmem)
    exact (QRC1Equiv.all_congr x (ih hBφ)).trans (QRC1Equiv.all_sub_fresh x hB₁_fresh)

end CleanBound

end Formula

/-! ### Modal diamond chains `IsDiamChain` and `QRC1Proof.diam_of_chain` -/

/-- Inductive predicate witnessing that `l = [β₁, …, β_k]` is a chain of modal diamond derivations
starting from `α`: $\alpha \leadsto \Diamond \beta_1$, $\beta_1 \leadsto \Diamond \beta_2$, …,
$\beta_{k-1} \leadsto \Diamond \beta_k$. -/
inductive IsDiamChain {sig : Signature} : Formula sig → List (Formula sig) → Prop
  /-- Empty chain from any starting formula `α`. -/
  | nil (α : Formula sig) : IsDiamChain α []
  /-- Prepend a diamond step $\alpha \leadsto \Diamond \beta$ in front of a chain from `β`. -/
  | cons {α β : Formula sig} {l : List (Formula sig)} :
      QRC1Proof α (.diam β) → IsDiamChain β l → IsDiamChain α (β :: l)

namespace IsDiamChain

section Chains

variable {sig : Signature}

/-- A single step $\alpha \leadsto \Diamond \beta$ forms a length-1 diamond chain `[β]`. -/
theorem singleton {α β : Formula sig} (h : QRC1Proof α (.diam β)) : IsDiamChain α [β] :=
  cons h (nil β)

/-- Appending a single step $\mathrm{last}(l) \leadsto \Diamond \gamma$ at the end of a non-empty
diamond chain yields a diamond chain for `l ++ [γ]`. -/
theorem snoc {α γ : Formula sig} {l : List (Formula sig)} (hc : IsDiamChain α l) (hl : l ≠ [])
    (hstep : QRC1Proof (l.getLast hl) (.diam γ)) :
    IsDiamChain α (l ++ [γ]) := by
  induction hc with
  | nil _ => exact (hl rfl).elim
  | @cons _ β l' hαβ _ ih =>
    cases l' with
    | nil =>
      simp only [List.getLast_singleton] at hstep
      exact cons hαβ (singleton hstep)
    | cons δ rest =>
      have hl' : δ :: rest ≠ [] := List.cons_ne_nil δ rest
      rw [List.getLast_cons hl'] at hstep
      exact cons hαβ (ih hl' hstep)

/-- Concatenation of two non-empty diamond chains where the second starts at `l₁.getLast hl₁`. -/
theorem append {α : Formula sig} {l₁ l₂ : List (Formula sig)}
    (hc₁ : IsDiamChain α l₁) (hl₁ : l₁ ≠ []) (hc₂ : IsDiamChain (l₁.getLast hl₁) l₂) :
    IsDiamChain α (l₁ ++ l₂) := by
  induction hc₁ with
  | nil _ => exact (hl₁ rfl).elim
  | cons hαβ hβl ih =>
    cases hβl with
    | nil _ =>
      simpa using cons hαβ hc₂
    | @cons _ δ rest hβδ hδrest =>
      have hl' : δ :: rest ≠ [] := List.cons_ne_nil δ rest
      rw [List.getLast_cons hl'] at hc₂
      exact cons hαβ (ih hl' hc₂)

/-- Every non-empty diamond chain from `α` collapses via modal monotonicity and transitivity to a
single derivation $\alpha \leadsto \Diamond (\mathrm{last}(l))$. -/
theorem qrc1Proof_diam_getLast {α : Formula sig} {l : List (Formula sig)}
    (hc : IsDiamChain α l) (hl : l ≠ []) :
    QRC1Proof α (.diam (l.getLast hl)) := by
  induction hc with
  | nil _ => exact (hl rfl).elim
  | @cons _ β l' hαβ _ ih =>
    cases l' with
    | nil => simpa using hαβ
    | cons δ rest =>
      have hl' : δ :: rest ≠ [] := List.cons_ne_nil δ rest
      rw [List.getLast_cons hl']
      exact hαβ.cut ((QRC1Proof.diam_mono (ih hl')).cut (QRC1Proof.diam_trans _))

/-- Along any non-empty diamond chain from `α`, the final formula has strictly smaller modal depth
than `α`. -/
theorem modalDepth_lt {α : Formula sig} {l : List (Formula sig)}
    (hc : IsDiamChain α l) (hl : l ≠ []) :
    (l.getLast hl).modalDepth < α.modalDepth :=
  QRC1Proof.diam_step_modalDepth_lt (hc.qrc1Proof_diam_getLast hl)

/-- Acyclicity of diamond chains: no non-empty diamond chain starting at `α` can end at `α` (or at
any formula $\mathsf{QRC}_1$-equivalent to `α`). -/
theorem ne_of_nonempty {α : Formula sig} {l : List (Formula sig)}
    (hc : IsDiamChain α l) (hl : l ≠ []) :
    l.getLast hl ≠ α :=
  fun heq ↦ QRC1Proof.diam_irreflexive α (heq ▸ hc.qrc1Proof_diam_getLast hl)

/-- No non-empty diamond chain starting at `α` can end at a formula $\mathsf{QRC}_1$-equivalent to
`α`. -/
theorem not_qrc1Equiv_of_nonempty {α : Formula sig} {l : List (Formula sig)}
    (hc : IsDiamChain α l) (hl : l ≠ []) :
    ¬ QRC1Equiv α (l.getLast hl) :=
  fun heq ↦
    QRC1Proof.diam_irreflexive α
      ((hc.qrc1Proof_diam_getLast hl).cut (QRC1Proof.diam_mono heq.2))

/-- Constructs `IsDiamChain α l` from indexed step proofs
`(if i = 0 then α else l[i - 1]) ↝ ◇l[i]`. -/
theorem of_getElem {α : Formula sig} {l : List (Formula sig)}
    (h : ∀ i (hi : i < l.length),
      QRC1Proof (if i = 0 then α else l[i - 1]'(by omega)) (.diam l[i])) :
    IsDiamChain α l := by
  induction l generalizing α with
  | nil => exact nil α
  | cons β l' ih =>
    have h₀ : QRC1Proof α (.diam β) := h 0 (Nat.zero_lt_succ l'.length)
    refine cons h₀ (ih fun j hj ↦ ?_)
    have hj' : j + 1 < (β :: l').length := Nat.succ_lt_succ hj
    cases j with
    | zero => exact h 1 hj'
    | succ k => exact h (k + 2) hj'

end Chains

end IsDiamChain

/-- Non-empty indexed diamond chain lemma: if `l ≠ []` and each step satisfies
`(if i = 0 then α else l[i - 1]) ↝ ◇l[i]`, then $\alpha \leadsto \Diamond (\mathrm{last}(l))$ is
derivable in $\mathsf{QRC}_1$. -/
theorem QRC1Proof.diam_of_chain {sig : Signature} {α : Formula sig} {l : List (Formula sig)}
    (hl : l ≠ [])
    (h : ∀ i (hi : i < l.length),
      QRC1Proof (if i = 0 then α else l[i - 1]'(by omega)) (.diam l[i])) :
    QRC1Proof α (.diam (l.getLast hl)) :=
  (IsDiamChain.of_getElem h).qrc1Proof_diam_getLast hl

/-! ### Concrete benchmark derivations on `binaryPredSig` -/

/-- Over `binaryPredSig`, even though substituting `y` directly for `x` in $\forall y\, S(x, y)$
suffers binder capture when `x ≠ y`, alpha-converting the inner binder to a fresh variable
`z ≠ x, y` derives $\forall x\, \forall y\, S(x, y) \leadsto \forall z\, S(y, z)$ in
$\mathsf{QRC}_1$. -/
theorem binaryPred_all_inst_via_alpha {x y z : VarName} (hne : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) :
    QRC1Proof
      (.all x (.all y (.atom () ![.var x, .var y]) : Formula binaryPredSig))
      (.all z (.atom () ![.var y, .var z])) := by
  let Sxy : Formula binaryPredSig := .atom () ![.var x, .var y]
  let Sxz : Formula binaryPredSig := .atom () ![.var x, .var z]
  have hzv_not_fv : z ∉ Sxy.fv := by
    simp only [Sxy, Formula.fv_atom, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    intro ⟨k, hk⟩
    rcases k with _ | _ | k <;> [simp [hzx]; simp [hzy]; omega]
  have halpha : QRC1Proof (.all y Sxy) (.all z (Sxy.sub (.var y) (.var z))) :=
    QRC1Proof.alpha_conversion (by simp [Sxy]) hzv_not_fv
  have hSxz : Sxy.sub (.var y) (.var z) = Sxz := by
    simp only [Sxy, Sxz, Formula.sub_atom, Formula.atom.injEq, heq_eq_eq, true_and]
    funext ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp [Term.sub_of_ne (fun h ↦ hne (Term.var.inj h))]
    · simp
    · omega
  rw [hSxz] at halpha
  have hmono : QRC1Proof (.all x (.all y Sxy)) (.all x (.all z Sxz)) :=
    QRC1Proof.all_mono x halpha
  have hinst : QRC1Proof (.all x (.all z Sxz)) ((Formula.all z Sxz).sub (.var x) (.var y)) :=
    QRC1Proof.all_sub (binaryPred_freeFor_renamed hzy x)
  rw [binaryPred_renamed_sub hzx y] at hinst
  exact hmono.cut hinst

/-- Irreflexivity benchmark on `binaryPredSig`: the atomic formula $S(x, y)$ does not prove
$\Diamond S(x, y)$ in $\mathsf{QRC}_1$. -/
theorem binaryPred_atom_not_diam (x y : VarName) :
    ¬ QRC1Proof
      (.atom () ![.var x, .var y] : Formula binaryPredSig)
      (.diam (.atom () ![.var x, .var y])) :=
  QRC1Proof.diam_irreflexive _

end Papers.arxiv_2206_03358
