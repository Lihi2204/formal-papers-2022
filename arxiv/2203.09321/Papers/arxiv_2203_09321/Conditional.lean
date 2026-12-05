module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Papuc, Alban Ponse, "Non-commutative
   propositional logic with short-circuited biconditional and NAND", arXiv:2203.09321,
   https://arxiv.org/abs/2203.09321. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Function.Basic

/-!
# Hoare's Conditional, Basic Forms, and Left-Sequential Connectives

This module formalizes Section 2 of Papuc and Ponse,
*Non-commutative propositional logic with short-circuited biconditional and NAND*
(`arXiv:2203.09321`).

## Main definitions

* `Papers.arxiv_2203_09321.CPTerm`: open and closed terms over $\Sigma_{\mathrm{CP}}(A)$.
* `Papers.arxiv_2203_09321.CPProv`: equational derivability from $\mathrm{CP}$ (Table 1).
* `Papers.arxiv_2203_09321.BasicForm` and `Papers.arxiv_2203_09321.IsBasicForm`: basic forms
  $\mathrm{BF}_A$ (Definition `def:basic`).
* `Papers.arxiv_2203_09321.BasicForm.leafSubst` and `Papers.arxiv_2203_09321.bf`: leaf
  substitution and the basic form normalization function (Definition `def:bf`).
* `Papers.arxiv_2203_09321.FreeValCong`: free valuation congruence $=_{\mathit{bf}}$
  (Definition `def:freevca`).
* `Papers.arxiv_2203_09321.MixedTerm`, `Papers.arxiv_2203_09321.CPMixedProv`, and
  `Papers.arxiv_2203_09321.bfMixed`: extension to $\Sigma(A)$ and
  $\mathrm{CP}(\neg, \mathbin{\land_\ell}, \mathbin{\lor_\ell})$ (Definition `def:mix`).

## Main results

* `Papers.arxiv_2203_09321.cp_duality`: duality principle for $\mathrm{CP}$.
* `Papers.arxiv_2203_09321.exists_basicForm_cpProv`: Lemma `la:2.5`.
* `Papers.arxiv_2203_09321.bf_toCPTerm` and `Papers.arxiv_2203_09321.isBasicForm_bf`:
  Lemma `la:bf`.
* `Papers.arxiv_2203_09321.freeValCong_cond`: Lemma `la:rephrase` (congruence).
* `Papers.arxiv_2203_09321.bf_cp4`: Lemma `la:nieuw`.
* `Papers.arxiv_2203_09321.cpProv_iff_freeValCong`: Theorem `thm:1a`.
* `Papers.arxiv_2203_09321.cpMixedProv_iff_freeValCong`: Theorem `thm:1ab`.
-/

public section

namespace Papers.arxiv_2203_09321

universe u v w

/-! ### Signature $\Sigma_{\mathrm{CP}}(A)$ and Conditional Propositions ($\mathrm{CP}$) -/

/-- Open terms over the conditional proposition signature
$\Sigma_{\mathrm{CP}}(A) = \{\_\triangleleft\_\triangleright\_, \mathsf{T}, \mathsf{F}, a
\mid a \in A\}$ with schematic variables in `V`. Closed terms $C_A$ are given by `V = PEmpty`. -/
inductive CPTerm (A : Type u) (V : Type v) : Type max u v
  | tr : CPTerm A V
  | fa : CPTerm A V
  | atom : A → CPTerm A V
  | var : V → CPTerm A V
  | cond : CPTerm A V → CPTerm A V → CPTerm A V → CPTerm A V
  deriving DecidableEq

/-- Closed terms $C_A$ over $\Sigma_{\mathrm{CP}}(A)$. -/
abbrev ClosedCPTerm (A : Type u) : Type u := CPTerm A PEmpty.{1}

/-- Simultaneous substitution of schematic variables in a `CPTerm`. -/
@[expose] def CPTerm.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → CPTerm A W) : CPTerm A V → CPTerm A W
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => σ x
  | .cond p q r => .cond (p.subst σ) (q.subst σ) (r.subst σ)

/-- The duality involution $P^{\mathit{dl}}$ on terms over $\Sigma_{\mathrm{CP}}(A)$,
exchanging $\mathsf{T}$ with $\mathsf{F}$, reversing the outer arguments of conditionals, and
fixing atoms and variables. -/
@[expose] def CPTerm.dual {A : Type u} {V : Type v} : CPTerm A V → CPTerm A V
  | .tr => .fa
  | .fa => .tr
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond r.dual q.dual p.dual

/-- Duality on `CPTerm` is an involution: $(P^{\mathit{dl}})^{\mathit{dl}} = P$. -/
@[simp] theorem CPTerm.dual_dual {A : Type u} {V : Type v} (p : CPTerm A V) :
    p.dual.dual = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | cond p q r ihp ihq ihr => simp [CPTerm.dual, ihp, ihq, ihr]

/-- Equational derivability $\mathrm{CP} \vdash s = t$ from axioms `(CP1)`–`(CP4)` (Table 1). -/
inductive CPProv {A : Type u} {V : Type v} : CPTerm A V → CPTerm A V → Prop
  | cp1 (x y : CPTerm A V) : CPProv (.cond x .tr y) x
  | cp2 (x y : CPTerm A V) : CPProv (.cond x .fa y) y
  | cp3 (x : CPTerm A V) : CPProv (.cond .tr x .fa) x
  | cp4 (x y z u w : CPTerm A V) :
      CPProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | refl (x : CPTerm A V) : CPProv x x
  | symm {x y : CPTerm A V} : CPProv x y → CPProv y x
  | trans {x y z : CPTerm A V} : CPProv x y → CPProv y z → CPProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : CPTerm A V} :
      CPProv x₁ x₂ → CPProv y₁ y₂ → CPProv z₁ z₂ →
      CPProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)

/-- Substitution admissibility for $\mathrm{CP}$ derivations. -/
theorem CPProv.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → CPTerm A W) {s t : CPTerm A V} (h : CPProv s t) :
    CPProv (s.subst σ) (t.subst σ) := by
  induction h with
  | cp1 x y => exact .cp1 _ _
  | cp2 x y => exact .cp2 _ _
  | cp3 x => exact .cp3 _
  | cp4 x y z u w => exact .cp4 _ _ _ _ _
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃

private theorem cpProv_dual_of_cpProv {A : Type u} {V : Type v} {s t : CPTerm A V}
    (h : CPProv s t) : CPProv s.dual t.dual := by
  induction h with
  | cp1 x y => exact .cp2 y.dual x.dual
  | cp2 x y => exact .cp1 y.dual x.dual
  | cp3 x => exact .cp3 x.dual
  | cp4 x y z u w => exact .cp4 w.dual u.dual z.dual y.dual x.dual
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₃ ih₂ ih₁

/-- Duality principle for $\mathrm{CP}$: for all (open or closed) terms $s, t$ over
$\Sigma_{\mathrm{CP}}(A)$, $\mathrm{CP} \vdash s = t \iff \mathrm{CP} \vdash s^{\mathit{dl}} =
t^{\mathit{dl}}$. -/
theorem cp_duality {A : Type u} {V : Type v} {s t : CPTerm A V} :
    CPProv s t ↔ CPProv s.dual t.dual :=
  ⟨cpProv_dual_of_cpProv, fun h ↦ by
    simpa [CPTerm.dual_dual] using cpProv_dual_of_cpProv h⟩

/-! ### Basic Forms $\mathrm{BF}_A$ and Free Valuation Congruence $=_{\mathit{bf}}$ -/

/-- Basic forms over $A$, representing binary evaluation trees with
internal nodes labelled in $A$ and leaves in $\{\mathsf{T}, \mathsf{F}\}$. -/
inductive BasicForm (A : Type u) : Type u
  | tr : BasicForm A
  | fa : BasicForm A
  | cond : BasicForm A → A → BasicForm A → BasicForm A
  deriving DecidableEq

/-- Canonical embedding of basic forms $\mathrm{BF}_A$ into closed conditional terms $C_A$. -/
@[expose] def BasicForm.toCPTerm {A : Type u} : BasicForm A → ClosedCPTerm A
  | .tr => .tr
  | .fa => .fa
  | .cond p a q => .cond p.toCPTerm (.atom a) q.toCPTerm

/-- The embedding `BasicForm.toCPTerm` is injective. -/
theorem BasicForm.toCPTerm_injective {A : Type u} :
    Function.Injective (BasicForm.toCPTerm (A := A)) := by
  intro b₁ b₂ h
  induction b₁ generalizing b₂ with
  | tr => cases b₂ <;> cases h; rfl
  | fa => cases b₂ <;> cases h; rfl
  | cond p₁ a₁ q₁ ihp ihq =>
    cases b₂ with
    | tr | fa => cases h
    | cond p₂ a₂ q₂ =>
      injection h with hp ha hq
      injection ha with ha
      rw [ihp hp, ha, ihq hq]

/-- Inductive predicate characterizing basic forms as a subset of closed terms $C_A$. -/
inductive IsBasicForm {A : Type u} : ClosedCPTerm A → Prop
  | tr : IsBasicForm .tr
  | fa : IsBasicForm .fa
  | cond {p q : ClosedCPTerm A} (a : A) :
      IsBasicForm p → IsBasicForm q → IsBasicForm (.cond p (.atom a) q)

/-- Every `BasicForm` embeds as a basic form in $C_A$. -/
theorem BasicForm.isBasicForm_toCPTerm {A : Type u} (b : BasicForm A) :
    IsBasicForm b.toCPTerm := by
  induction b with
  | tr => exact .tr
  | fa => exact .fa
  | cond _ a _ ihp ihq => exact .cond a ihp ihq

/-- A closed conditional term satisfies `IsBasicForm` iff it is in the image of `BasicForm`. -/
theorem isBasicForm_iff_exists_basicForm {A : Type u} (p : ClosedCPTerm A) :
    IsBasicForm p ↔ ∃ b : BasicForm A, b.toCPTerm = p := by
  constructor
  · intro hp
    induction hp with
    | tr => exact ⟨.tr, rfl⟩
    | fa => exact ⟨.fa, rfl⟩
    | cond a _ _ ihp ihq =>
      rcases ihp with ⟨bp, rfl⟩
      rcases ihq with ⟨bq, rfl⟩
      exact ⟨.cond bp a bq, rfl⟩
  · rintro ⟨b, rfl⟩
    exact b.isBasicForm_toCPTerm

/-- Example : $\mathsf{F} \triangleleft b \triangleright (\mathsf{T} \triangleleft a
\triangleright \mathsf{F})$ is a basic form over $A$. -/
theorem example_ex1_isBasicForm {A : Type u} (a b : A) :
    IsBasicForm (.cond .fa (.atom b) (.cond .tr (.atom a) .fa)) :=
  .cond b .fa (.cond a .tr .fa)

/-- Auxiliary leaf-replacement function $P[\mathsf{T} \mapsto Q, \mathsf{F} \mapsto R]$ on basic
forms. -/
@[expose] def BasicForm.leafSubst {A : Type u} :
    BasicForm A → BasicForm A → BasicForm A → BasicForm A
  | .tr, q, _ => q
  | .fa, _, r => r
  | .cond p₁ a p₂, q, r => .cond (p₁.leafSubst q r) a (p₂.leafSubst q r)

/-- Leaf substitution at $\mathsf{T}$. -/
theorem BasicForm.leafSubst_tr {A : Type u} (q r : BasicForm A) :
    BasicForm.leafSubst .tr q r = q := rfl

/-- Leaf substitution at $\mathsf{F}$. -/
theorem BasicForm.leafSubst_fa {A : Type u} (q r : BasicForm A) :
    BasicForm.leafSubst .fa q r = r := rfl

/-- Leaf substitution distributes across conditional nodes. -/
theorem BasicForm.leafSubst_cond {A : Type u} (p₁ : BasicForm A) (a : A)
    (p₂ q r : BasicForm A) :
    BasicForm.leafSubst (.cond p₁ a p₂) q r = .cond (p₁.leafSubst q r) a (p₂.leafSubst q r) := rfl

/-- Replacing $\mathsf{T} \mapsto \mathsf{T}$ and $\mathsf{F} \mapsto \mathsf{F}$ is the
identity on basic forms. -/
@[simp] theorem BasicForm.leafSubst_tr_fa {A : Type u} (b : BasicForm A) :
    b.leafSubst .tr .fa = b := by
  induction b with
  | tr | fa => rfl
  | cond _ _ _ ih₁ ih₂ => simp [BasicForm.leafSubst, ih₁, ih₂]

/-- Associativity law for leaf substitution (used in the proof of Lemma ). -/
theorem BasicForm.leafSubst_leafSubst {A : Type u} (b p₁ p₂ q₁ q₂ : BasicForm A) :
    (b.leafSubst p₁ p₂).leafSubst q₁ q₂ =
      b.leafSubst (p₁.leafSubst q₁ q₂) (p₂.leafSubst q₁ q₂) := by
  induction b with
  | tr | fa => rfl
  | cond _ _ _ ih₁ ih₂ => simp [BasicForm.leafSubst, ih₁, ih₂]

/-- Basic form normalization function $\mathit{bf} : C_A \to \mathrm{BF}_A$. -/
@[expose] def bf {A : Type u} : ClosedCPTerm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .atom a => .cond .tr a .fa
  | .var x => PEmpty.elim x
  | .cond p q r => (bf q).leafSubst (bf p) (bf r)

/-- $\mathit{bf}(\mathsf{T}) = \mathsf{T}$. -/
theorem bf_tr {A : Type u} : bf (A := A) .tr = .tr := rfl

/-- $\mathit{bf}(\mathsf{F}) = \mathsf{F}$. -/
theorem bf_fa {A : Type u} : bf (A := A) .fa = .fa := rfl

/-- $\mathit{bf}(a) = \mathsf{T} \triangleleft a \triangleright \mathsf{F}$. -/
theorem bf_atom {A : Type u} (a : A) : bf (.atom a) = .cond .tr a .fa := rfl

/-- $\mathit{bf}(P \triangleleft Q \triangleright R) =
\mathit{bf}(Q)[\mathsf{T} \mapsto \mathit{bf}(P), \mathsf{F} \mapsto \mathit{bf}(R)]$. -/
theorem bf_cond {A : Type u} (p q r : ClosedCPTerm A) :
    bf (.cond p q r) = (bf q).leafSubst (bf p) (bf r) := rfl

/-- Lemma  (part 1): for all $P \in C_A$, $\mathit{bf}(P)$ is a basic form. -/
theorem isBasicForm_bf {A : Type u} (p : ClosedCPTerm A) :
    IsBasicForm (bf p).toCPTerm :=
  (bf p).isBasicForm_toCPTerm

/-- Lemma  (part 2, on `BasicForm`): for each basic form $B$,
$\mathit{bf}(B) = B$. -/
@[simp] theorem bf_toCPTerm {A : Type u} (b : BasicForm A) :
    bf b.toCPTerm = b := by
  induction b with
  | tr | fa => rfl
  | cond p a q ihp ihq => simp [BasicForm.toCPTerm, bf, BasicForm.leafSubst, ihp, ihq]

/-- Lemma  (part 2, on `ClosedCPTerm`): for every basic form $P \in C_A$,
$\mathit{bf}(P) = P$. -/
theorem bf_of_isBasicForm {A : Type u} {p : ClosedCPTerm A} (hp : IsBasicForm p) :
    (bf p).toCPTerm = p := by
  rcases (isBasicForm_iff_exists_basicForm p).mp hp with ⟨b, rfl⟩
  rw [bf_toCPTerm]

/-- Free valuation congruence $=_{\mathit{bf}}$ on $C_A$:
$P =_{\mathit{bf}} Q \iff \mathit{bf}(P) = \mathit{bf}(Q)$. -/
def FreeValCong {A : Type u} (p q : ClosedCPTerm A) : Prop :=
  bf p = bf q

/-- Characterization of `FreeValCong`. -/
theorem freeValCong_iff {A : Type u} {p q : ClosedCPTerm A} :
    FreeValCong p q ↔ bf p = bf q := Iff.rfl

/-- Lemma  (reflexivity): $=_{\mathit{bf}}$ is reflexive. -/
theorem freeValCong_refl {A : Type u} (p : ClosedCPTerm A) : FreeValCong p p :=
  freeValCong_iff.mpr rfl

/-- Lemma  (symmetry): $=_{\mathit{bf}}$ is symmetric. -/
theorem freeValCong_symm {A : Type u} {p q : ClosedCPTerm A} (h : FreeValCong p q) :
    FreeValCong q p := Eq.symm h

/-- Lemma  (transitivity): $=_{\mathit{bf}}$ is transitive. -/
theorem freeValCong_trans {A : Type u} {p q r : ClosedCPTerm A}
    (h₁ : FreeValCong p q) (h₂ : FreeValCong q r) : FreeValCong p r :=
  Eq.trans h₁ h₂

/-- Lemma  (congruence): $=_{\mathit{bf}}$ is a congruence relation on
$C_A$. -/
theorem freeValCong_cond {A : Type u} {p₁ p₂ q₁ q₂ r₁ r₂ : ClosedCPTerm A}
    (hp : FreeValCong p₁ p₂) (hq : FreeValCong q₁ q₂) (hr : FreeValCong r₁ r₂) :
    FreeValCong (.cond p₁ q₁ r₁) (.cond p₂ q₂ r₂) := by
  simp only [FreeValCong, bf] at hp hq hr ⊢
  rw [hp, hq, hr]

/-- Lemma : every closed instance of `(CP4)` preserves $\mathit{bf}$. -/
theorem bf_cp4 {A : Type u} (p p₁ p₂ q₁ q₂ : ClosedCPTerm A) :
    bf (.cond q₁ (.cond p₁ p p₂) q₂) =
      bf (.cond (.cond q₁ p₁ q₂) p (.cond q₁ p₂ q₂)) := by
  simp only [bf]
  exact BasicForm.leafSubst_leafSubst (bf p) (bf p₁) (bf p₂) (bf q₁) (bf q₂)

/-- Every conditional with basic-form components is $\mathrm{CP}$-provably equal to its leaf
substitution. -/
theorem cpProv_leafSubst {A : Type u} (b q r : BasicForm A) :
    CPProv (.cond q.toCPTerm b.toCPTerm r.toCPTerm) (b.leafSubst q r).toCPTerm := by
  induction b with
  | tr => exact .cp1 _ _
  | fa => exact .cp2 _ _
  | cond b₁ a b₂ ih₁ ih₂ =>
    exact .trans (.cp4 _ _ _ _ _) (.cond_congr ih₁ (.refl _) ih₂)

/-- Every closed conditional term $P \in C_A$ is $\mathrm{CP}$-provably equal to
$\mathit{bf}(P)$. -/
theorem cpProv_bf {A : Type u} (p : ClosedCPTerm A) :
    CPProv p (bf p).toCPTerm := by
  induction p with
  | tr => exact .refl _
  | fa => exact .refl _
  | atom a => exact .symm (.cp3 (.atom a))
  | var x => exact PEmpty.elim x
  | cond p q r ihp ihq ihr =>
    exact .trans (.cond_congr ihp ihq ihr) (cpProv_leafSubst (bf q) (bf p) (bf r))

/-- Lemma : for each $P \in C_A$ there exists $Q \in \mathrm{BF}_A$ such that
$\mathrm{CP} \vdash P = Q$. -/
theorem exists_basicForm_cpProv {A : Type u} (p : ClosedCPTerm A) :
    ∃ q : BasicForm A, CPProv p q.toCPTerm :=
  ⟨bf p, cpProv_bf p⟩

/-- Soundness of $\mathrm{CP}$ with respect to $=_{\mathit{bf}}$. -/
theorem freeValCong_of_cpProv {A : Type u} {p q : ClosedCPTerm A} (h : CPProv p q) :
    FreeValCong p q := by
  induction h with
  | cp1 x y => rfl
  | cp2 x y => rfl
  | cp3 x =>
    simp only [FreeValCong, bf, BasicForm.leafSubst_tr_fa]
  | cp4 x y z u w => exact bf_cp4 z y u x w
  | refl x => exact freeValCong_refl x
  | symm _ ih => exact freeValCong_symm ih
  | trans _ _ ih₁ ih₂ => exact freeValCong_trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact freeValCong_cond ih₁ ih₂ ih₃

/-- Theorem : for all $P, Q \in C_A$,
$\mathrm{CP} \vdash P = Q \iff P =_{\mathit{bf}} Q$. -/
theorem cpProv_iff_freeValCong {A : Type u} (p q : ClosedCPTerm A) :
    CPProv p q ↔ FreeValCong p q := by
  constructor
  · exact freeValCong_of_cpProv
  · intro h
    have hp := cpProv_bf p
    have hq := cpProv_bf q
    rw [freeValCong_iff] at h
    rw [h] at hp
    exact .trans hp (.symm hq)

/-! ### Left-Sequential Connectives and $\mathrm{CP}(\neg, \land_\ell, \lor_\ell)$ -/

/-- Terms over the mixed signature
$\Sigma(A) = \Sigma_{\mathrm{CP}}(A) \cup \Sigma_{\mathrm{SCL}}(A)$. -/
inductive MixedTerm (A : Type u) (V : Type v) : Type max u v
  | tr : MixedTerm A V
  | fa : MixedTerm A V
  | atom : A → MixedTerm A V
  | var : V → MixedTerm A V
  | cond : MixedTerm A V → MixedTerm A V → MixedTerm A V → MixedTerm A V
  | neg : MixedTerm A V → MixedTerm A V
  | land : MixedTerm A V → MixedTerm A V → MixedTerm A V
  | lor : MixedTerm A V → MixedTerm A V → MixedTerm A V
  deriving DecidableEq

/-- Closed terms $T_A$ over the mixed signature $\Sigma(A)$. -/
abbrev ClosedMixedTerm (A : Type u) : Type u := MixedTerm A PEmpty.{1}

/-- Embedding of `CPTerm` into `MixedTerm`. -/
@[expose] def CPTerm.toMixed {A : Type u} {V : Type v} : CPTerm A V → MixedTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond p.toMixed q.toMixed r.toMixed

/-- Simultaneous variable substitution on `MixedTerm`. -/
@[expose] def MixedTerm.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → MixedTerm A W) : MixedTerm A V → MixedTerm A W
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => σ x
  | .cond p q r => .cond (p.subst σ) (q.subst σ) (r.subst σ)
  | .neg p => .neg (p.subst σ)
  | .land p q => .land (p.subst σ) (q.subst σ)
  | .lor p q => .lor (p.subst σ) (q.subst σ)

/-- Translation from `MixedTerm` to `CPTerm` eliminating $\neg, \mathbin{\land_\ell},
\mathbin{\lor_\ell}$ via equations `(1)`–`(3)`. -/
@[expose] def MixedTerm.toCP {A : Type u} {V : Type v} : MixedTerm A V → CPTerm A V
  | .tr => .tr
  | .fa => .fa
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond p.toCP q.toCP r.toCP
  | .neg p => .cond .fa p.toCP .tr
  | .land p q => .cond q.toCP p.toCP .fa
  | .lor p q => .cond .tr p.toCP q.toCP

/-- `toCP` is a left inverse to `CPTerm.toMixed`. -/
@[simp] theorem CPTerm.toCP_toMixed {A : Type u} {V : Type v} (p : CPTerm A V) :
    p.toMixed.toCP = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [CPTerm.toMixed, MixedTerm.toCP, ih₁, ih₂, ih₃]

/-- Duality involution $P^{\mathit{dl}}$ on `MixedTerm`, exchanging $\mathsf{T} \leftrightarrow
\mathsf{F}$ and $\mathbin{\land_\ell} \leftrightarrow \mathbin{\lor_\ell}$ while preserving
$\neg$, atoms, and variables. -/
@[expose] def MixedTerm.dual {A : Type u} {V : Type v} : MixedTerm A V → MixedTerm A V
  | .tr => .fa
  | .fa => .tr
  | .atom a => .atom a
  | .var x => .var x
  | .cond p q r => .cond r.dual q.dual p.dual
  | .neg p => .neg p.dual
  | .land p q => .lor p.dual q.dual
  | .lor p q => .land p.dual q.dual

/-- Duality on `MixedTerm` is an involution. -/
@[simp] theorem MixedTerm.dual_dual {A : Type u} {V : Type v} (p : MixedTerm A V) :
    p.dual.dual = p := by
  induction p with
  | tr | fa | atom _ | var _ => rfl
  | cond _ _ _ ih₁ ih₂ ih₃ => simp [MixedTerm.dual, ih₁, ih₂, ih₃]
  | neg _ ih => simp [MixedTerm.dual, ih]
  | land _ _ ih₁ ih₂ => simp [MixedTerm.dual, ih₁, ih₂]
  | lor _ _ ih₁ ih₂ => simp [MixedTerm.dual, ih₁, ih₂]

/-- Equational derivability in $\mathrm{CP}(\neg, \mathbin{\land_\ell}, \mathbin{\lor_\ell})$,
extending $\mathrm{CP}$ with equations `(1)` (`negdef`), `(2)` (`anddef`), and `(3)` (`ordef`). -/
inductive CPMixedProv {A : Type u} {V : Type v} : MixedTerm A V → MixedTerm A V → Prop
  | cp1 (x y : MixedTerm A V) : CPMixedProv (.cond x .tr y) x
  | cp2 (x y : MixedTerm A V) : CPMixedProv (.cond x .fa y) y
  | cp3 (x : MixedTerm A V) : CPMixedProv (.cond .tr x .fa) x
  | cp4 (x y z u w : MixedTerm A V) :
      CPMixedProv (.cond x (.cond y z u) w) (.cond (.cond x y w) z (.cond x u w))
  | negDef (x : MixedTerm A V) : CPMixedProv (.neg x) (.cond .fa x .tr)
  | andDef (x y : MixedTerm A V) : CPMixedProv (.land x y) (.cond y x .fa)
  | orDef (x y : MixedTerm A V) : CPMixedProv (.lor x y) (.neg (.land (.neg x) (.neg y)))
  | refl (x : MixedTerm A V) : CPMixedProv x x
  | symm {x y : MixedTerm A V} : CPMixedProv x y → CPMixedProv y x
  | trans {x y z : MixedTerm A V} : CPMixedProv x y → CPMixedProv y z → CPMixedProv x z
  | cond_congr {x₁ x₂ y₁ y₂ z₁ z₂ : MixedTerm A V} :
      CPMixedProv x₁ x₂ → CPMixedProv y₁ y₂ → CPMixedProv z₁ z₂ →
      CPMixedProv (.cond x₁ y₁ z₁) (.cond x₂ y₂ z₂)
  | neg_congr {x₁ x₂ : MixedTerm A V} :
      CPMixedProv x₁ x₂ → CPMixedProv (.neg x₁) (.neg x₂)
  | land_congr {x₁ x₂ y₁ y₂ : MixedTerm A V} :
      CPMixedProv x₁ x₂ → CPMixedProv y₁ y₂ → CPMixedProv (.land x₁ y₁) (.land x₂ y₂)
  | lor_congr {x₁ x₂ y₁ y₂ : MixedTerm A V} :
      CPMixedProv x₁ x₂ → CPMixedProv y₁ y₂ → CPMixedProv (.lor x₁ y₁) (.lor x₂ y₂)

/-- Substitution admissibility for $\mathrm{CP}(\neg, \land_\ell, \lor_\ell)$. -/
theorem CPMixedProv.subst {A : Type u} {V : Type v} {W : Type w}
    (σ : V → MixedTerm A W) {s t : MixedTerm A V} (h : CPMixedProv s t) :
    CPMixedProv (s.subst σ) (t.subst σ) := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | negDef => exact .negDef _
  | andDef => exact .andDef _ _
  | orDef => exact .orDef _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂

/-- Lifting a `CPProv` derivation to `CPMixedProv`. -/
theorem CPProv.toMixed {A : Type u} {V : Type v} {s t : CPTerm A V} (h : CPProv s t) :
    CPMixedProv s.toMixed t.toMixed := by
  induction h with
  | cp1 => exact .cp1 _ _
  | cp2 => exact .cp2 _ _
  | cp3 => exact .cp3 _
  | cp4 => exact .cp4 _ _ _ _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₁ ih₂ ih₃

/-- Equation `(4)`: $\mathrm{CP}(\neg, \mathbin{\land_\ell},
\mathbin{\lor_\ell}) \vdash \neg \mathsf{T} = \mathsf{F}$. -/
theorem cpMixed_neg_tr {A : Type u} {V : Type v} :
    CPMixedProv (A := A) (V := V) (.neg .tr) .fa :=
  .trans (.negDef .tr) (.cp1 .fa .tr)

/-- Equation `(6)`: $\mathrm{CP}(\neg, \mathbin{\land_\ell},
\mathbin{\lor_\ell}) \vdash \neg \neg x = x$. -/
theorem cpMixed_neg_neg {A : Type u} {V : Type v} (x : MixedTerm A V) :
    CPMixedProv (.neg (.neg x)) x :=
  calc_cpMixed
where
  calc_cpMixed : CPMixedProv (.neg (.neg x)) x :=
    .trans (.negDef (.neg x)) <|
    .trans (.cond_congr (.refl .fa) (.negDef x) (.refl .tr)) <|
    .trans (.cp4 .fa .fa x .tr .tr) <|
    .trans (.cond_congr (.cp2 .fa .tr) (.refl x) (.cp1 .fa .tr)) (.cp3 x)

/-- Equation `(5)`: $\mathrm{CP}(\neg, \land_\ell, \lor_\ell) \vdash
x \mathbin{\lor_\ell} y = \mathsf{T} \triangleleft x \triangleright y$. -/
theorem cpMixed_lor_eq_cond {A : Type u} {V : Type v} (x y : MixedTerm A V) :
    CPMixedProv (.lor x y) (.cond .tr x y) := by
  have h1 : CPMixedProv (.lor x y)
      (.cond .fa (.cond (.cond .fa y .tr) (.cond .fa x .tr) .fa) .tr) :=
    .trans (.orDef x y) <|
    .trans (.negDef _) <|
    .cond_congr (.refl .fa)
      (.trans (.andDef (.neg x) (.neg y))
        (.cond_congr (.negDef y) (.negDef x) (.refl .fa)))
      (.refl .tr)
  have h2 : CPMixedProv (.cond (.cond .fa y .tr) (.cond .fa x .tr) .fa)
      (.cond .fa x (.cond .fa y .tr)) :=
    .trans (.cp4 _ _ _ _ _)
      (.cond_congr (.cp2 _ _) (.refl x) (.cp1 _ _))
  have h3 : CPMixedProv (.cond .fa (.cond .fa x (.cond .fa y .tr)) .tr)
      (.cond .tr x y) :=
    .trans (.cp4 .fa .fa x (.cond .fa y .tr) .tr) <|
    .cond_congr (.cp2 .fa .tr) (.refl x)
      (.trans (.cp4 .fa .fa y .tr .tr) <|
       .trans (.cond_congr (.cp2 .fa .tr) (.refl y) (.cp1 .fa .tr)) (.cp3 y))
  exact .trans h1 (.trans (.cond_congr (.refl .fa) h2 (.refl .tr)) h3)

/-- Every mixed term is provably equal in $\mathrm{CP}(\neg, \mathbin{\land_\ell},
\mathbin{\lor_\ell})$ to its $\Sigma_{\mathrm{CP}}$-translation. -/
theorem cpMixed_eq_toCP {A : Type u} {V : Type v} (p : MixedTerm A V) :
    CPMixedProv p p.toCP.toMixed := by
  induction p with
  | tr | fa | atom _ | var _ => exact .refl _
  | cond p q r ihp ihq ihr => exact .cond_congr ihp ihq ihr
  | neg p ih =>
    exact .trans (.negDef p) (.cond_congr (.refl .fa) ih (.refl .tr))
  | land p q ihp ihq =>
    exact .trans (.andDef p q) (.cond_congr ihq ihp (.refl .fa))
  | lor p q ihp ihq =>
    exact .trans (cpMixed_lor_eq_cond p q) (.cond_congr (.refl .tr) ihp ihq)

/-- Extension of the basic form function $\mathit{bf}$ to closed mixed terms $T_A$. -/
@[expose] def bfMixed {A : Type u} : ClosedMixedTerm A → BasicForm A
  | .tr => .tr
  | .fa => .fa
  | .atom a => .cond .tr a .fa
  | .var x => PEmpty.elim x
  | .cond p q r => (bfMixed q).leafSubst (bfMixed p) (bfMixed r)
  | .neg p => (bfMixed p).leafSubst .fa .tr
  | .land p q => (bfMixed p).leafSubst (bfMixed q) .fa
  | .lor p q => (bfMixed p).leafSubst .tr (bfMixed q)

/-- `bfMixed` agrees with `bf` after `MixedTerm.toCP`. -/
@[simp] theorem bfMixed_eq_bf_toCP {A : Type u} (p : ClosedMixedTerm A) :
    bfMixed p = bf p.toCP := by
  induction p with
  | tr | fa | atom _ => rfl
  | var x => exact PEmpty.elim x
  | cond _ _ _ ihp ihq ihr => simp [bfMixed, MixedTerm.toCP, bf, ihp, ihq, ihr]
  | neg _ ih => simp [bfMixed, MixedTerm.toCP, bf, ih]
  | land _ _ ihp ihq => simp [bfMixed, MixedTerm.toCP, bf, ihp, ihq]
  | lor _ _ ihp ihq => simp [bfMixed, MixedTerm.toCP, bf, ihp, ihq]

/-- Definition  equation for negation:
$\mathit{bf}(\neg P) = \mathit{bf}(\mathsf{F} \triangleleft P \triangleright \mathsf{T})$. -/
theorem bfMixed_neg {A : Type u} (p : ClosedMixedTerm A) :
    bfMixed (.neg p) = bfMixed (.cond .fa p .tr) := rfl

/-- Definition  equation for left-sequential conjunction:
$\mathit{bf}(P \mathbin{\land_\ell} Q) = \mathit{bf}(Q \triangleleft P \triangleright
\mathsf{F})$. -/
theorem bfMixed_land {A : Type u} (p q : ClosedMixedTerm A) :
    bfMixed (.land p q) = bfMixed (.cond q p .fa) := rfl

/-- Definition  equation for left-sequential disjunction:
$\mathit{bf}(P \mathbin{\lor_\ell} Q) =
\mathit{bf}(\mathsf{T} \triangleleft P \triangleright Q)$. -/
theorem bfMixed_lor {A : Type u} (p q : ClosedMixedTerm A) :
    bfMixed (.lor p q) = bfMixed (.cond .tr p q) := rfl

/-- `MixedTerm.toCP` on $\mathsf{T}$. -/
theorem MixedTerm.toCP_tr {A : Type u} {V : Type v} :
    (MixedTerm.tr (A := A) (V := V)).toCP = .tr := rfl

/-- `MixedTerm.toCP` on $\mathsf{F}$. -/
theorem MixedTerm.toCP_fa {A : Type u} {V : Type v} :
    (MixedTerm.fa (A := A) (V := V)).toCP = .fa := rfl

/-- `MixedTerm.toCP` on an atom. -/
theorem MixedTerm.toCP_atom {A : Type u} {V : Type v} (a : A) :
    (MixedTerm.atom (V := V) a).toCP = .atom a := rfl

/-- `MixedTerm.toCP` on a conditional. -/
theorem MixedTerm.toCP_cond {A : Type u} {V : Type v} (p q r : MixedTerm A V) :
    (MixedTerm.cond p q r).toCP = .cond p.toCP q.toCP r.toCP := rfl

/-- `MixedTerm.toCP` on negation. -/
theorem MixedTerm.toCP_neg {A : Type u} {V : Type v} (p : MixedTerm A V) :
    (MixedTerm.neg p).toCP = .cond .fa p.toCP .tr := rfl

/-- `MixedTerm.toCP` on left-sequential conjunction. -/
theorem MixedTerm.toCP_land {A : Type u} {V : Type v} (p q : MixedTerm A V) :
    (MixedTerm.land p q).toCP = .cond q.toCP p.toCP .fa := rfl

/-- `MixedTerm.toCP` on left-sequential disjunction. -/
theorem MixedTerm.toCP_lor {A : Type u} {V : Type v} (p q : MixedTerm A V) :
    (MixedTerm.lor p q).toCP = .cond .tr p.toCP q.toCP := rfl

/-- `bfMixed` on $\mathsf{T}$. -/
theorem bfMixed_tr {A : Type u} : bfMixed (A := A) .tr = .tr := rfl

/-- `bfMixed` on $\mathsf{F}$. -/
theorem bfMixed_fa {A : Type u} : bfMixed (A := A) .fa = .fa := rfl

/-- `bfMixed` on an atom. -/
theorem bfMixed_atom {A : Type u} (a : A) : bfMixed (.atom a) = .cond .tr a .fa := rfl

/-- `bfMixed` on a conditional. -/
theorem bfMixed_cond {A : Type u} (p q r : ClosedMixedTerm A) :
    bfMixed (.cond p q r) = (bfMixed q).leafSubst (bfMixed p) (bfMixed r) := rfl

/-- `bfMixed` on negation in terms of `leafSubst`. -/
theorem bfMixed_neg_leaf {A : Type u} (p : ClosedMixedTerm A) :
    bfMixed (.neg p) = (bfMixed p).leafSubst .fa .tr := rfl

/-- `bfMixed` on conjunction in terms of `leafSubst`. -/
theorem bfMixed_land_leaf {A : Type u} (p q : ClosedMixedTerm A) :
    bfMixed (.land p q) = (bfMixed p).leafSubst (bfMixed q) .fa := rfl

/-- `bfMixed` on disjunction in terms of `leafSubst`. -/
theorem bfMixed_lor_leaf {A : Type u} (p q : ClosedMixedTerm A) :
    bfMixed (.lor p q) = (bfMixed p).leafSubst .tr (bfMixed q) := rfl

/-- Extended free valuation congruence $=_{\mathit{bf}}$ on $T_A$. -/
def MixedFreeValCong {A : Type u} (p q : ClosedMixedTerm A) : Prop :=
  bfMixed p = bfMixed q

/-- Characterization of `MixedFreeValCong`. -/
theorem mixedFreeValCong_iff {A : Type u} {p q : ClosedMixedTerm A} :
    MixedFreeValCong p q ↔ bfMixed p = bfMixed q := Iff.rfl

private theorem leafSubst_neg_neg {A : Type u} (b : BasicForm A) :
    (b.leafSubst .fa .tr).leafSubst .fa .tr = b := by
  rw [BasicForm.leafSubst_leafSubst]
  exact b.leafSubst_tr_fa

private theorem bfMixed_orDef {A : Type u} (p q : ClosedMixedTerm A) :
    bfMixed (.lor p q) = bfMixed (.neg (.land (.neg p) (.neg q))) := by
  simp only [bfMixed]
  rw [BasicForm.leafSubst_leafSubst, BasicForm.leafSubst_leafSubst]
  simp only [BasicForm.leafSubst]
  rw [leafSubst_neg_neg]

/-- Soundness of $\mathrm{CP}(\neg, \mathbin{\land_\ell}, \mathbin{\lor_\ell})$ with respect to
$=_{\mathit{bf}}$ on $T_A$. -/
theorem mixedFreeValCong_of_cpMixedProv {A : Type u} {p q : ClosedMixedTerm A}
    (h : CPMixedProv p q) : MixedFreeValCong p q := by
  induction h with
  | cp1 x y => rfl
  | cp2 x y => rfl
  | cp3 x => simp only [MixedFreeValCong, bfMixed, BasicForm.leafSubst_tr_fa]
  | cp4 x y z u w =>
    simp only [MixedFreeValCong, bfMixed]
    exact BasicForm.leafSubst_leafSubst (bfMixed z) (bfMixed y) (bfMixed u) (bfMixed x) (bfMixed w)
  | negDef x => rfl
  | andDef x y => rfl
  | orDef x y => exact bfMixed_orDef x y
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ =>
    simp only [MixedFreeValCong, bfMixed] at ih₁ ih₂ ih₃ ⊢
    rw [ih₁, ih₂, ih₃]
  | neg_congr _ ih =>
    simp only [MixedFreeValCong, bfMixed] at ih ⊢
    rw [ih]
  | land_congr _ _ ih₁ ih₂ =>
    simp only [MixedFreeValCong, bfMixed] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | lor_congr _ _ ih₁ ih₂ =>
    simp only [MixedFreeValCong, bfMixed] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]

/-- Theorem : for all $P, Q \in T_A$,
$\mathrm{CP}(\neg, \mathbin{\land_\ell}, \mathbin{\lor_\ell}) \vdash P = Q \iff
P =_{\mathit{bf}} Q$. -/
theorem cpMixedProv_iff_freeValCong {A : Type u} (p q : ClosedMixedTerm A) :
    CPMixedProv p q ↔ MixedFreeValCong p q := by
  constructor
  · exact mixedFreeValCong_of_cpMixedProv
  · intro h
    rw [mixedFreeValCong_iff, bfMixed_eq_bf_toCP, bfMixed_eq_bf_toCP] at h
    have hcp : CPProv p.toCP q.toCP := (cpProv_iff_freeValCong p.toCP q.toCP).mpr h
    exact .trans (cpMixed_eq_toCP p) (.trans hcp.toMixed (.symm (cpMixed_eq_toCP q)))

private theorem cpMixedProv_dual_of_cpMixedProv {A : Type u} {V : Type v}
    {s t : MixedTerm A V} (h : CPMixedProv s t) : CPMixedProv s.dual t.dual := by
  induction h with
  | cp1 x y => exact .cp2 y.dual x.dual
  | cp2 x y => exact .cp1 y.dual x.dual
  | cp3 x => exact .cp3 x.dual
  | cp4 x y z u w => exact .cp4 w.dual u.dual z.dual y.dual x.dual
  | negDef x => exact .negDef x.dual
  | andDef x y => exact cpMixed_lor_eq_cond x.dual y.dual
  | orDef x y =>
    exact .trans (.symm (cpMixed_neg_neg (.land x.dual y.dual))) <|
      .neg_congr <|
      .trans (.neg_congr (.land_congr (.symm (cpMixed_neg_neg x.dual))
        (.symm (cpMixed_neg_neg y.dual))))
        (.symm (.orDef (.neg x.dual) (.neg y.dual)))
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | cond_congr _ _ _ ih₁ ih₂ ih₃ => exact .cond_congr ih₃ ih₂ ih₁
  | neg_congr _ ih => exact .neg_congr ih
  | land_congr _ _ ih₁ ih₂ => exact .lor_congr ih₁ ih₂
  | lor_congr _ _ ih₁ ih₂ => exact .land_congr ih₁ ih₂

/-- Duality principle for $\mathrm{CP}(\neg, \mathbin{\land_\ell}, \mathbin{\lor_\ell})$
(Section 2): $\mathrm{CP}(\neg, \land_\ell, \lor_\ell) \vdash s = t \iff
\mathrm{CP}(\neg, \land_\ell, \lor_\ell) \vdash s^{\mathrm{d}} = t^{\mathrm{d}}$. -/
theorem cpMixed_duality {A : Type u} {V : Type v} {s t : MixedTerm A V} :
    CPMixedProv s t ↔ CPMixedProv s.dual t.dual :=
  ⟨cpMixedProv_dual_of_cpMixedProv, fun h ↦ by
    simpa [MixedTerm.dual_dual] using cpMixedProv_dual_of_cpMixedProv h⟩

end Papers.arxiv_2203_09321
