module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simona Kašterović and Silvia Ghilezan, "Logic of Combinatory Logic", arXiv:2212.06675,
https://arxiv.org/abs/2212.06675. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_06675.LCLSyntax
public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra

import Papers.arxiv_2212_06675.Equational

/-!
# Semantics of $LCL$ and Soundness and Completeness of $\mathcal{EQ}^\eta$

Formalization of Section 3.3 (Semantics of $LCL$: applicative structures, environments,
models, term interpretation, Lemmas 3.10 and 3.11, satisfiability, and semantic consequence)
and Section 4 (Soundness and Completeness of the equational theory $\mathcal{EQ}^\eta$:
Theorems 4.1 and 4.2 and Section 4.3 single-model reduction) of *Logic of Combinatory Logic*
(`arXiv:2212.06675`).

## Main declarations

- `Papers.arxiv_2212_06675.ApplicativeStructure`: Definition 3.6
  ($\mathcal{M} = \langle D, \{A^\sigma\}_\sigma, \cdot, \mathbf{s}, \mathbf{k}, \mathbf{i}
  \rangle$, extensional applicative structure with type subsets and primitive combinator
  elements).
- `Papers.arxiv_2212_06675.ApplicativeStructure.combS_unique`,
  `Papers.arxiv_2212_06675.ApplicativeStructure.combK_unique`,
  `Papers.arxiv_2212_06675.ApplicativeStructure.combI_unique`: uniqueness of
  $\mathbf{s}, \mathbf{k}, \mathbf{i}$ from extensionality (Section 3.3, line 599).
- `Papers.arxiv_2212_06675.ApplicativeStructure.toCombinatoryAlgebra`,
  `Papers.arxiv_2212_06675.ApplicativeStructure.iComb_eq_ci`: canonical bridge inducing a
  total combinatory algebra (`CombinatoryAlgebra`) on `M.D` and identifying its derived
  identity combinator with `M.ci`.
- `Papers.arxiv_2212_06675.Env`, `Papers.arxiv_2212_06675.Env.update`,
  `Papers.arxiv_2212_06675.Model`: Definitions 3.7 and 3.8 (environments, updates
  $\rho(x := d)$, and $LCL$-models $\mathcal{M}_\rho = \langle \mathcal{M}, \rho \rangle$).
- `Papers.arxiv_2212_06675.Term.interp`: Definition 3.9 (term interpretation
  $\llbracket M \rrbracket_\rho$).
- `Papers.arxiv_2212_06675.Term.interp_eq_of_eq_on_freeVars`: Lemma 3.10 (coincidence on
  $FV(M)$).
- `Papers.arxiv_2212_06675.Term.interp_subst`: Lemma 3.11 (Substitution Lemma:
  $\llbracket M\{N/x\} \rrbracket_\rho = \llbracket M \rrbracket_{\rho(x := \llbracket N
  \rrbracket_\rho)}$).
- `Papers.arxiv_2212_06675.Model.Satisfies`,
  `Papers.arxiv_2212_06675.Model.SatisfiesSet`,
  `Papers.arxiv_2212_06675.SemEntails`: Definitions 3.12 and 3.13
  ($\mathcal{M}_\rho \models \alpha$, $\mathcal{M}_\rho \models T$, and $T \models \alpha$).
- `Papers.arxiv_2212_06675.ApplicativeStructure.ulift`,
  `Papers.arxiv_2212_06675.Model.ulift`, `Papers.arxiv_2212_06675.Term.interp_ulift`,
  `Papers.arxiv_2212_06675.Model.satisfies_ulift_iff`,
  `Papers.arxiv_2212_06675.Model.satisfiesSet_ulift_iff`: universe-lifting of applicative
  structures and models preserving term interpretation and formula satisfaction.
- `Papers.arxiv_2212_06675.eqEta_soundness`: Theorem 4.1 (Soundness of $\mathcal{EQ}^\eta$).
- `Papers.arxiv_2212_06675.eqTermStructure`, `Papers.arxiv_2212_06675.eqTermModel`,
  `Papers.arxiv_2212_06675.eqEta_completeness`,
  `Papers.arxiv_2212_06675.eqEta_iff_semEq`,
  `Papers.arxiv_2212_06675.eqEtaProves_iff_interp_eqTermModel`: Theorem 4.2 (universe-polymorphic
  Completeness of $\mathcal{EQ}^\eta$) and the Section 4.3 single-model equivalence via the
  canonical term model $\mathcal{M}_{\rho^\star}$.

## Source correspondence

Corresponds to `main_arxiv.tex` Section 3.3
(`\label{sec:semantics}`, lines 561–676) and Section 4
(`\label{sec:equational soundness and completeness}`, lines 678–804):
- Definition 3.6 (`\label{def:applicative structure}`, lines 573–599):
  `Papers.arxiv_2212_06675.ApplicativeStructure`, `combS_unique`, `combK_unique`,
  `combI_unique`.
- Definition 3.7 (`\label{def:environment}`, lines 603–614):
  `Papers.arxiv_2212_06675.Env`, `Papers.arxiv_2212_06675.Env.update`.
- Definition 3.8 (`\label{def:model}`, lines 615–616): `Papers.arxiv_2212_06675.Model`.
- Definition 3.9 (`\label{def:meaning of term}`, lines 620–628):
  `Papers.arxiv_2212_06675.Term.interp`.
- Lemma 3.10 (`\label{lemma:diff env same meaning}`, lines 636–641):
  `Papers.arxiv_2212_06675.Term.interp_eq_of_eq_on_freeVars`.
- Lemma 3.11 (`\label{lemma:substitution lemma}`, lines 645–652):
  `Papers.arxiv_2212_06675.Term.interp_subst`.
- Definition 3.12 (`\label{def:satisfiability}`, lines 655–661):
  `Papers.arxiv_2212_06675.Model.Satisfies`.
- Definition 3.13 (`\label{def:semantical consequence}`, lines 665–670):
  `Papers.arxiv_2212_06675.Model.SatisfiesSet`, `Papers.arxiv_2212_06675.SemEntails`.
- Theorem 4.1 (`\label{thm:soundness of eq theory}`, lines 690–726):
  `Papers.arxiv_2212_06675.eqEta_soundness`.
- Theorem 4.2 (`\label{thm:completeness of eq theory}`, lines 736–786) and Section 4.3
  (lines 798–801): `Papers.arxiv_2212_06675.eqTermStructure`,
  `Papers.arxiv_2212_06675.eqTermModel`, `Papers.arxiv_2212_06675.eqEta_completeness`,
  `Papers.arxiv_2212_06675.eqEta_iff_semEq`,
  `Papers.arxiv_2212_06675.eqEtaProves_iff_interp_eqTermModel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_06675

/-- An applicative structure for $LCL$: a nonempty domain $D$, type-indexed subsets
$\{A^\sigma\}_\sigma$, an extensional binary application operation $\cdot : D \times D \to D$
respecting arrow types, and combinator elements $\mathbf{s}, \mathbf{k}, \mathbf{i} \in D$
satisfying the characteristic combinator equations and typing memberships. -/
structure ApplicativeStructure.{u} : Type (u + 1) where
  /-- Nonempty carrier domain $D$. -/
  D : Type u
  /-- Witness that $D$ is nonempty. -/
  nonempty : Nonempty D
  /-- Family of type subsets $A^\sigma \subseteq D$ indexed by $\sigma \in \mathsf{Types}$. -/
  A : SimpleType → Set D
  /-- Binary application operation $\cdot : D \times D \to D$. -/
  app : D → D → D
  /-- Extensionality of $\cdot$: $d_1 = d_2$ whenever $\forall e \in D,\, d_1 \cdot e =
  d_2 \cdot e$. -/
  ext : ∀ {d₁ d₂ : D}, (∀ e : D, app d₁ e = app d₂ e) → d₁ = d₂
  /-- Closure of type subsets under application:
  $\cdot : A^{\sigma \to \tau} \times A^\sigma \to A^\tau$. -/
  app_mem : ∀ {σ τ : SimpleType} {d e : D}, d ∈ A (σ.arrow τ) → e ∈ A σ → app d e ∈ A τ
  /-- Combinator element $\mathbf{s} \in D$. -/
  cs : D
  /-- Typing membership $\mathbf{s} \in A^{(\sigma \to (\tau \to \rho)) \to ((\sigma \to \tau) \to
  (\sigma \to \rho))}$. -/
  cs_mem : ∀ σ τ ρ : SimpleType, cs ∈ A (SimpleType.typeS σ τ ρ)
  /-- Reduction law $((\mathbf{s} \cdot d) \cdot e) \cdot f = (d \cdot f) \cdot (e \cdot f)$. -/
  cs_app : ∀ d e f : D, app (app (app cs d) e) f = app (app d f) (app e f)
  /-- Combinator element $\mathbf{k} \in D$. -/
  ck : D
  /-- Typing membership $\mathbf{k} \in A^{\sigma \to (\tau \to \sigma)}$. -/
  ck_mem : ∀ σ τ : SimpleType, ck ∈ A (SimpleType.typeK σ τ)
  /-- Reduction law $(\mathbf{k} \cdot d) \cdot e = d$. -/
  ck_app : ∀ d e : D, app (app ck d) e = d
  /-- Combinator element $\mathbf{i} \in D$. -/
  ci : D
  /-- Typing membership $\mathbf{i} \in A^{\sigma \to \sigma}$. -/
  ci_mem : ∀ σ : SimpleType, ci ∈ A (SimpleType.typeI σ)
  /-- Reduction law $\mathbf{i} \cdot d = d$. -/
  ci_app : ∀ d : D, app ci d = d

namespace ApplicativeStructure

/-- Uniqueness of $\mathbf{s}$ in any applicative structure due to extensionality. -/
theorem combS_unique.{u} (M : ApplicativeStructure.{u}) {s' : M.D}
    (hs' : ∀ d e f : M.D, M.app (M.app (M.app s' d) e) f = M.app (M.app d f) (M.app e f)) :
    s' = M.cs :=
  M.ext fun d ↦ M.ext fun e ↦ M.ext fun f ↦ (hs' d e f).trans (M.cs_app d e f).symm

/-- Uniqueness of $\mathbf{k}$ in any applicative structure due to extensionality. -/
theorem combK_unique.{u} (M : ApplicativeStructure.{u}) {k' : M.D}
    (hk' : ∀ d e : M.D, M.app (M.app k' d) e = d) : k' = M.ck :=
  M.ext fun d ↦ M.ext fun e ↦ (hk' d e).trans (M.ck_app d e).symm

/-- Uniqueness of $\mathbf{i}$ in any applicative structure due to extensionality. -/
theorem combI_unique.{u} (M : ApplicativeStructure.{u}) {i' : M.D}
    (hi' : ∀ d : M.D, M.app i' d = d) : i' = M.ci :=
  M.ext fun d ↦ (hi' d).trans (M.ci_app d).symm

/-- Canonical `CombinatoryAlgebra` structure induced on `M.D` by an `ApplicativeStructure`. -/
@[instance_reducible]
def toCombinatoryAlgebra.{u} (M : ApplicativeStructure.{u}) :
    CombinatoryAlgebra M.D where
  mul := M.app
  kComb := M.ck
  sComb := M.cs
  mul_kComb := M.ck_app
  mul_sComb := M.cs_app

/-- Definitional expansion of `ApplicativeStructure.toCombinatoryAlgebra`. -/
lemma toCombinatoryAlgebra_def.{u} (M : ApplicativeStructure.{u}) :
    M.toCombinatoryAlgebra =
      { toMul := ⟨M.app⟩, kComb := M.ck, sComb := M.cs,
        mul_kComb := M.ck_app, mul_sComb := M.cs_app } := by rfl

/-- The underlying `Mul` instance of `M.toCombinatoryAlgebra` is `⟨M.app⟩`. -/
@[simp]
lemma toCombinatoryAlgebra_toMul.{u} (M : ApplicativeStructure.{u}) :
    M.toCombinatoryAlgebra.toMul = ⟨M.app⟩ := by rfl

/-- The derived identity combinator `CombinatoryAlgebra.iComb` of `M.toCombinatoryAlgebra`
coincides with `M.ci` by extensionality. -/
theorem iComb_eq_ci.{u} (M : ApplicativeStructure.{u}) :
    @CombinatoryAlgebra.iComb M.D M.toCombinatoryAlgebra = M.ci := by
  refine M.combI_unique fun d ↦ ?_
  exact @CombinatoryAlgebra.iComb_mul M.D M.toCombinatoryAlgebra d

end ApplicativeStructure

/-- An environment $\rho : V \to D$ for an applicative structure $\mathcal{M}$. -/
abbrev Env.{u} (M : ApplicativeStructure.{u}) : Type u := ℕ → M.D

namespace Env

/-- Pointwise environment update $\rho(x := d)$. -/
def update.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (x : ℕ) (d : M.D) : Env M :=
  fun y ↦ if y = x then d else ρ y

/-- Definitional expansion of `Env.update`. -/
lemma update_def.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (x : ℕ) (d : M.D) :
    update ρ x d = fun y ↦ if y = x then d else ρ y := by rfl

@[simp, grind =]
lemma update_self.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (x : ℕ) (d : M.D) :
    update ρ x d x = d := by
  simp [update]

@[simp, grind =]
lemma update_of_ne.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) {x y : ℕ} (d : M.D)
    (h : y ≠ x) : update ρ x d y = ρ y := by
  simp [update, h]

end Env

/-- An $LCL$-model $\mathcal{M}_\rho = \langle \mathcal{M}, \rho \rangle$. -/
structure Model.{u} : Type (u + 1) where
  /-- Underlying applicative structure $\mathcal{M}$. -/
  struct : ApplicativeStructure.{u}
  /-- Variable environment $\rho : V \to D$. -/
  env : Env struct

/-- Term interpretation $\llbracket M \rrbracket_\rho \in D$ in an applicative structure
$\mathcal{M}$ under environment $\rho$. -/
def Term.interp.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) : Term → M.D
  | .var x => ρ x
  | .combS => M.cs
  | .combK => M.ck
  | .combI => M.ci
  | .app t₁ t₂ => M.app (t₁.interp ρ) (t₂.interp ρ)

/-- Definitional expansion of `Term.interp` by structural cases. -/
lemma Term.interp_def.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (t : Term) :
    t.interp ρ = match t with
      | .var x => ρ x
      | .combS => M.cs
      | .combK => M.ck
      | .combI => M.ci
      | .app t₁ t₂ => M.app (t₁.interp ρ) (t₂.interp ρ) := by
  cases t <;> rfl

@[simp, grind =]
lemma Term.interp_var.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (x : ℕ) :
    (Term.var x).interp ρ = ρ x := by rfl

@[simp, grind =]
lemma Term.interp_combS.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) :
    Term.combS.interp ρ = M.cs := by rfl

@[simp, grind =]
lemma Term.interp_combK.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) :
    Term.combK.interp ρ = M.ck := by rfl

@[simp, grind =]
lemma Term.interp_combI.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) :
    Term.combI.interp ρ = M.ci := by rfl

@[simp, grind =]
lemma Term.interp_app.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (t₁ t₂ : Term) :
    (Term.app t₁ t₂).interp ρ = M.app (t₁.interp ρ) (t₂.interp ρ) := by rfl

/-- Environment coincidence on occurring variables: if $\rho_1(x) = \rho_2(x)$ for every
variable $x$ occurring in $t$, then $\llbracket t \rrbracket_{\rho_1} =
\llbracket t \rrbracket_{\rho_2}$. -/
theorem Term.interp_eq_of_eq_on_freeVars.{u} {M : ApplicativeStructure.{u}} {ρ₁ ρ₂ : Env M}
    {t : Term} (h : ∀ x ∈ t.freeVars, ρ₁ x = ρ₂ x) :
    t.interp ρ₁ = t.interp ρ₂ := by
  induction t with
  | var x => exact h x (by simp)
  | combS | combK | combI => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [interp_app]
    rw [ih₁ (fun x hx ↦ h x (by simp [hx])), ih₂ (fun x hx ↦ h x (by simp [hx]))]

/-- Substitution Lemma for term interpretation:
$\llbracket t\{s / x\} \rrbracket_\rho = \llbracket t \rrbracket_{\rho(x := \llbracket s
\rrbracket_\rho)}$. -/
theorem Term.interp_subst.{u} {M : ApplicativeStructure.{u}} (ρ : Env M) (t s : Term) (x : ℕ) :
    (t.subst s x).interp ρ = t.interp (Env.update ρ x (s.interp ρ)) := by
  induction t with
  | var y =>
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  | combS => simp
  | combK => simp
  | combI => simp
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [subst_app, interp_app, ih₁, ih₂]

/-- Satisfiability $\mathcal{M}_\rho \models \alpha$ of an $LCL$-formula in an $LCL$-model. -/
def Model.Satisfies.{u} (ℳ : Model.{u}) : Formula → Prop
  | .atom t σ => t.interp ℳ.env ∈ ℳ.struct.A σ
  | .neg α => ¬ ℳ.Satisfies α
  | .imp α β => ℳ.Satisfies α → ℳ.Satisfies β

/-- Definitional expansion of `Model.Satisfies` by structural cases. -/
lemma Model.satisfies_def.{u} (ℳ : Model.{u}) (α : Formula) :
    ℳ.Satisfies α = match α with
      | .atom t σ => t.interp ℳ.env ∈ ℳ.struct.A σ
      | .neg β => ¬ ℳ.Satisfies β
      | .imp β γ => ℳ.Satisfies β → ℳ.Satisfies γ := by
  cases α <;> rfl

@[simp, grind =]
lemma Model.satisfies_atom.{u} (ℳ : Model.{u}) (t : Term) (σ : SimpleType) :
    ℳ.Satisfies (.atom t σ) ↔ t.interp ℳ.env ∈ ℳ.struct.A σ := Iff.rfl

@[simp, grind =]
lemma Model.satisfies_neg.{u} (ℳ : Model.{u}) (α : Formula) :
    ℳ.Satisfies (.neg α) ↔ ¬ ℳ.Satisfies α := Iff.rfl

@[simp, grind =]
lemma Model.satisfies_imp.{u} (ℳ : Model.{u}) (α β : Formula) :
    ℳ.Satisfies (.imp α β) ↔ (ℳ.Satisfies α → ℳ.Satisfies β) := Iff.rfl

/-- Satisfiability of derived conjunction $\alpha \wedge \beta$. -/
@[simp, grind =]
lemma Model.satisfies_and.{u} (ℳ : Model.{u}) (α β : Formula) :
    ℳ.Satisfies (α.and β) ↔ ℳ.Satisfies α ∧ ℳ.Satisfies β := by
  rw [Formula.and_def, satisfies_neg, satisfies_imp, satisfies_neg]
  tauto

/-- Satisfiability of derived disjunction $\alpha \vee \beta$. -/
@[simp, grind =]
lemma Model.satisfies_or.{u} (ℳ : Model.{u}) (α β : Formula) :
    ℳ.Satisfies (α.or β) ↔ ℳ.Satisfies α ∨ ℳ.Satisfies β := by
  rw [Formula.or_def, satisfies_imp, satisfies_neg]
  tauto

/-- Satisfiability of derived biconditional $\alpha \Leftrightarrow \beta$. -/
@[simp, grind =]
lemma Model.satisfies_iff.{u} (ℳ : Model.{u}) (α β : Formula) :
    ℳ.Satisfies (α.iff β) ↔ (ℳ.Satisfies α ↔ ℳ.Satisfies β) := by
  rw [Formula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  tauto

/-- No model satisfies $\bot$. -/
@[simp]
lemma Model.not_satisfies_bot.{u} (ℳ : Model.{u}) : ¬ ℳ.Satisfies Formula.bot := by
  rw [Formula.bot_def, satisfies_and, satisfies_neg]
  tauto

/-- Satisfiability of a set of formulas $\mathcal{M}_\rho \models T$. -/
def Model.SatisfiesSet.{u} (ℳ : Model.{u}) (T : Set Formula) : Prop :=
  ∀ α ∈ T, ℳ.Satisfies α

/-- Definitional expansion of `Model.SatisfiesSet`. -/
lemma Model.satisfiesSet_def.{u} (ℳ : Model.{u}) (T : Set Formula) :
    ℳ.SatisfiesSet T = ∀ α ∈ T, ℳ.Satisfies α := by rfl

@[simp, grind =]
lemma Model.satisfiesSet_iff.{u} (ℳ : Model.{u}) (T : Set Formula) :
    ℳ.SatisfiesSet T ↔ ∀ α ∈ T, ℳ.Satisfies α := Iff.rfl

/-- Semantic consequence $T \models \alpha$ across all $LCL$-models at universe level `u`. -/
def SemEntails.{u} (T : Set Formula) (α : Formula) : Prop :=
  ∀ ℳ : Model.{u}, ℳ.SatisfiesSet T → ℳ.Satisfies α

/-- Definitional expansion of `SemEntails`. -/
lemma semEntails_def.{u} (T : Set Formula) (α : Formula) :
    SemEntails.{u} T α = ∀ ℳ : Model.{u}, ℳ.SatisfiesSet T → ℳ.Satisfies α := by rfl

@[simp, grind =]
lemma semEntails_iff.{u} (T : Set Formula) (α : Formula) :
    SemEntails.{u} T α ↔ ∀ ℳ : Model.{u}, ℳ.SatisfiesSet T → ℳ.Satisfies α := Iff.rfl

/-! ### Universe Lifting for Applicative Structures and Models -/

/-- Universe lift of an applicative structure `M : ApplicativeStructure.{u}` to
`ApplicativeStructure.{max u v}` via `ULift.{v, u} M.D`. -/
@[expose] def ApplicativeStructure.ulift.{v, u} (M : ApplicativeStructure.{u}) :
    ApplicativeStructure.{max u v} where
  D := ULift.{v, u} M.D
  nonempty := let ⟨d⟩ := M.nonempty; ⟨ULift.up d⟩
  A σ := { d : ULift.{v, u} M.D | d.down ∈ M.A σ }
  app d₁ d₂ := ULift.up (M.app d₁.down d₂.down)
  ext {d₁ d₂} h := by
    rcases d₁ with ⟨x₁⟩
    rcases d₂ with ⟨x₂⟩
    congr 1
    refine M.ext fun e ↦ ?_
    exact ULift.up.inj (h (ULift.up e))
  app_mem hd he := M.app_mem hd he
  cs := ULift.up M.cs
  cs_mem σ τ ρ := M.cs_mem σ τ ρ
  cs_app d e f := congrArg ULift.up (M.cs_app d.down e.down f.down)
  ck := ULift.up M.ck
  ck_mem σ τ := M.ck_mem σ τ
  ck_app d e := congrArg ULift.up (M.ck_app d.down e.down)
  ci := ULift.up M.ci
  ci_mem σ := M.ci_mem σ
  ci_app d := congrArg ULift.up (M.ci_app d.down)

/-- Universe lift of an $LCL$-model `ℳ : Model.{u}` to `Model.{max u v}`. -/
@[expose] def Model.ulift.{v, u} (ℳ : Model.{u}) : Model.{max u v} where
  struct := ℳ.struct.ulift.{v, u}
  env x := ULift.up (ℳ.env x)

/-- Term interpretation commutes with universe lifting `Model.ulift`. -/
lemma Term.interp_ulift.{v, u} (ℳ : Model.{u}) (t : Term) :
    t.interp (ℳ.ulift.{v}).env = ULift.up (t.interp ℳ.env) := by
  induction t with
  | var _ => rfl
  | combS => rfl
  | combK => rfl
  | combI => rfl
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [interp_app, ih₁, ih₂]
    rfl

/-- Formula satisfaction is invariant under universe lifting `Model.ulift`. -/
@[simp]
lemma Model.satisfies_ulift_iff.{v, u} (ℳ : Model.{u}) (α : Formula) :
    (ℳ.ulift.{v}).Satisfies α ↔ ℳ.Satisfies α := by
  induction α with
  | atom t σ =>
    simp only [satisfies_atom, Term.interp_ulift]
    rfl
  | neg β ih =>
    simp only [satisfies_neg, ih]
  | imp β γ ihβ ihγ =>
    simp only [satisfies_imp, ihβ, ihγ]

/-- Set satisfaction is invariant under universe lifting `Model.ulift`. -/
lemma Model.satisfiesSet_ulift_iff.{v, u} (ℳ : Model.{u}) (T : Set Formula) :
    (ℳ.ulift.{v}).SatisfiesSet T ↔ ℳ.SatisfiesSet T := by
  simp only [satisfiesSet_iff, satisfies_ulift_iff]

/-! ### Soundness and Completeness of $\mathcal{EQ}^\eta$ -/

/-- Soundness of $\mathcal{EQ}^\eta$: if $M = N$ is provable in $\mathcal{EQ}^\eta$, then
$\llbracket M \rrbracket_\rho = \llbracket N \rrbracket_\rho$ for every $LCL$-model
$\mathcal{M}_\rho = \langle \mathcal{M}, \rho \rangle$. -/
theorem eqEta_soundness.{u} {t₁ t₂ : Term} (h : Term.EqEtaProves t₁ t₂)
    (M : ApplicativeStructure.{u}) (ρ : Env M) :
    t₁.interp ρ = t₂.interp ρ := by
  rw [Term.eqEtaProves_def] at h
  induction h generalizing ρ with
  | id _ => rfl
  | combS P Q R =>
    simp only [Term.interp_app, Term.interp_combS]
    exact M.cs_app (P.interp ρ) (Q.interp ρ) (R.interp ρ)
  | combK P Q =>
    simp only [Term.interp_app, Term.interp_combK]
    exact M.ck_app (P.interp ρ) (Q.interp ρ)
  | combI P =>
    simp only [Term.interp_app, Term.interp_combI]
    exact M.ci_app (P.interp ρ)
  | sym _ ih => exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ ρ).trans (ih₂ ρ)
  | appL P _ ih => simp only [Term.interp_app, ih ρ]
  | appR P _ ih => simp only [Term.interp_app, ih ρ]
  | @ext A B x hAx hBx _ ih =>
    refine M.ext fun d ↦ ?_
    have hstep := ih (Env.update ρ x d)
    simp only [Term.interp_app, Term.interp_var, Env.update_self] at hstep
    have hA : A.interp (Env.update ρ x d) = A.interp ρ :=
      Term.interp_eq_of_eq_on_freeVars fun y hy ↦
        Env.update_of_ne ρ d (fun hEq ↦ hAx (hEq ▸ hy))
    have hB : B.interp (Env.update ρ x d) = B.interp ρ :=
      Term.interp_eq_of_eq_on_freeVars fun y hy ↦
        Env.update_of_ne ρ d (fun hEq ↦ hBx (hEq ▸ hy))
    rwa [hA, hB] at hstep

/-- Quotient domain $D = CL / \mathcal{EQ}^\eta$ of $\mathcal{EQ}^\eta$-equivalence classes
$[M]$. -/
abbrev EqEtaQuot : Type := Quotient Term.eqEtaSetoid

/-- Canonical quotient projection $M \mapsto [M]$ into `EqEtaQuot`. -/
def eqClass (t : Term) : EqEtaQuot :=
  Quotient.mk Term.eqEtaSetoid t

/-- Definitional expansion of `eqClass`. -/
lemma eqClass_def (t : Term) : eqClass t = Quotient.mk Term.eqEtaSetoid t := by rfl

/-- Equality of equivalence classes coincides with $\mathcal{EQ}^\eta$-provability. -/
@[simp]
lemma eqClass_eq_iff (t₁ t₂ : Term) : eqClass t₁ = eqClass t₂ ↔ Term.EqEtaProves t₁ t₂ :=
  Quotient.eq (r := Term.eqEtaSetoid)

/-- Well-defined application $[M] \cdot [N] = [MN]$ on `EqEtaQuot`. -/
def eqQuotApp : EqEtaQuot → EqEtaQuot → EqEtaQuot :=
  Quotient.lift₂ (fun t₁ t₂ ↦ eqClass (t₁.app t₂)) fun a₁ a₂ b₁ b₂ h₁ h₂ ↦
    (eqClass_eq_iff (a₁.app a₂) (b₁.app b₂)).mpr (h₁.app h₂)

/-- Definitional expansion of `eqQuotApp`. -/
lemma eqQuotApp_def :
    eqQuotApp = Quotient.lift₂ (s₁ := Term.eqEtaSetoid) (s₂ := Term.eqEtaSetoid)
      (fun t₁ t₂ ↦ eqClass (t₁.app t₂)) fun a₁ a₂ b₁ b₂ h₁ h₂ ↦
        (eqClass_eq_iff (a₁.app a₂) (b₁.app b₂)).mpr (h₁.app h₂) := by rfl

@[simp, grind =]
lemma eqQuotApp_eqClass (t₁ t₂ : Term) :
    eqQuotApp (eqClass t₁) (eqClass t₂) = eqClass (t₁.app t₂) := by rfl

/-- Extensionality of application on `EqEtaQuot`: if $[M] \cdot e = [N] \cdot e$ for all
$e \in CL / \mathcal{EQ}^\eta$, then $[M] = [N]$. -/
theorem eqQuotApp_ext {d₁ d₂ : EqEtaQuot} (h : ∀ e : EqEtaQuot, eqQuotApp d₁ e = eqQuotApp d₂ e) :
    d₁ = d₂ := by
  induction d₁ using Quotient.inductionOn with
  | h t₁ =>
    induction d₂ using Quotient.inductionOn with
    | h t₂ =>
      obtain ⟨x, hx⟩ := Term.exists_fresh_var (t₁.freeVars ∪ t₂.freeVars)
      simp only [Finset.mem_union, not_or] at hx
      have happ : eqClass (t₁.app (.var x)) = eqClass (t₂.app (.var x)) := h (eqClass (.var x))
      rw [eqClass_eq_iff, Term.eqEtaProves_def] at happ
      exact (eqClass_eq_iff t₁ t₂).mpr
        ((Term.eqEtaProves_def _ _).mpr (Term.EqEtaDeriv.ext x hx.1 hx.2 happ))

/-- Generic builder for quotient applicative structures on `EqEtaQuot` whose type subsets
$A^\sigma$ are given by any predicate $P : \mathsf{Term} \to \mathsf{SimpleType} \to
\mathsf{Prop}$ closed under `(Ax 1)`–`(Ax 4)`. -/
@[expose] def mkQuotApplicativeStructure (P : Term → SimpleType → Prop)
    (hApp : ∀ {M N σ τ}, P M (σ.arrow τ) → P N σ → P (M.app N) τ)
    (hS : ∀ σ τ ρ, P .combS (SimpleType.typeS σ τ ρ))
    (hK : ∀ σ τ, P .combK (SimpleType.typeK σ τ))
    (hI : ∀ σ, P .combI (SimpleType.typeI σ)) :
    ApplicativeStructure.{0} where
  D := EqEtaQuot
  nonempty := ⟨eqClass .combI⟩
  A σ := {d | ∃ M : Term, d = eqClass M ∧ P M σ}
  app := eqQuotApp
  ext := eqQuotApp_ext
  app_mem := by
    rintro σ τ d e ⟨M, rfl, hM⟩ ⟨N, rfl, hN⟩
    exact ⟨M.app N, rfl, hApp hM hN⟩
  cs := eqClass .combS
  cs_mem σ τ ρ := ⟨.combS, rfl, hS σ τ ρ⟩
  cs_app d e f := by
    induction d using Quotient.inductionOn with
    | h M =>
      induction e using Quotient.inductionOn with
      | h N =>
        induction f using Quotient.inductionOn with
        | h L =>
          simp only [← eqClass_def, eqQuotApp_eqClass, eqClass_eq_iff, Term.eqEtaProves_def]
          exact Term.EqEtaDeriv.combS M N L
  ck := eqClass .combK
  ck_mem σ τ := ⟨.combK, rfl, hK σ τ⟩
  ck_app d e := by
    induction d using Quotient.inductionOn with
    | h M =>
      induction e using Quotient.inductionOn with
      | h N =>
        simp only [← eqClass_def, eqQuotApp_eqClass, eqClass_eq_iff, Term.eqEtaProves_def]
        exact Term.EqEtaDeriv.combK M N
  ci := eqClass .combI
  ci_mem σ := ⟨.combI, rfl, hI σ⟩
  ci_app d := by
    induction d using Quotient.inductionOn with
    | h M =>
      simp only [← eqClass_def, eqQuotApp_eqClass, eqClass_eq_iff, Term.eqEtaProves_def]
      exact Term.EqEtaDeriv.combI M

/-- Membership characterization in type subsets of `mkQuotApplicativeStructure` when $P$ is
invariant under $\mathcal{EQ}^\eta$: $[M] \in A^\sigma \iff P\,M\,\sigma$. -/
lemma mem_mkQuotApplicativeStructure_A
    {P : Term → SimpleType → Prop}
    {hApp hS hK hI}
    (hEq : ∀ {M N σ}, Term.EqEtaProves M N → P M σ → P N σ)
    (M : Term) (σ : SimpleType) :
    eqClass M ∈ (mkQuotApplicativeStructure P hApp hS hK hI).A σ ↔ P M σ := by
  constructor
  · rintro ⟨N, hMN, hN⟩
    have hEq' : Term.EqEtaProves M N := (eqClass_eq_iff M N).mp hMN
    rw [Term.eqEtaProves_def] at hEq'
    exact hEq ((Term.eqEtaProves_def _ _).mpr (Term.EqEtaDeriv.sym hEq')) hN
  · intro hM
    exact ⟨M, rfl, hM⟩

/-- Canonical environment $\rho^\star(x) = [x]$ on any `mkQuotApplicativeStructure`. -/
def canonicalEnv {P : Term → SimpleType → Prop} {hApp hS hK hI} :
    Env (mkQuotApplicativeStructure P hApp hS hK hI) :=
  fun x ↦ eqClass (.var x)

/-- Definitional expansion of `canonicalEnv`. -/
lemma canonicalEnv_def {P : Term → SimpleType → Prop} {hApp hS hK hI} (x : ℕ) :
    canonicalEnv (P := P) (hApp := hApp) (hS := hS) (hK := hK) (hI := hI) x =
      eqClass (.var x) := by rfl

/-- Fundamental property of the canonical environment $\rho^\star$:
$\llbracket M \rrbracket_{\rho^\star} = [M]$ for every $CL$-term $M$. -/
theorem interp_canonicalEnv {P : Term → SimpleType → Prop} {hApp hS hK hI} (M : Term) :
    M.interp (canonicalEnv (P := P) (hApp := hApp) (hS := hS) (hK := hK) (hI := hI)) =
      eqClass M := by
  induction M with
  | var x => rfl
  | combS => rfl
  | combK => rfl
  | combI => rfl
  | app M₁ M₂ ih₁ ih₂ =>
    simp only [Term.interp_app, ih₁, ih₂]
    rfl

/-- Canonical term applicative structure $\mathcal{M}_0$ on $CL / \mathcal{EQ}^\eta$, with
$A^\sigma = \{[M] \mid \emptyset \vdash M : \sigma\}$. -/
@[expose] def eqTermStructure : ApplicativeStructure.{0} :=
  mkQuotApplicativeStructure
    (fun M σ ↦ Proves ∅ (.atom M σ))
    (fun {M N σ τ} h₁ h₂ ↦ by
      rw [proves_iff] at h₁ h₂ ⊢
      obtain ⟨d₁⟩ := h₁
      obtain ⟨d₂⟩ := h₂
      exact ⟨Deriv.mp (Deriv.mp (Deriv.ax (.ax4 M N σ τ)) d₁) d₂⟩)
    (fun σ τ ρ ↦ (proves_iff _ _).mpr ⟨Deriv.ax (.ax1 σ τ ρ)⟩)
    (fun σ τ ↦ (proves_iff _ _).mpr ⟨Deriv.ax (.ax2 σ τ)⟩)
    (fun σ ↦ (proves_iff _ _).mpr ⟨Deriv.ax (.ax3 σ)⟩)

/-- Canonical term $LCL$-model $\mathcal{M}_{\rho^\star} = \langle \mathcal{M}_0,
\rho^\star \rangle$. -/
@[expose] def eqTermModel : Model.{0} where
  struct := eqTermStructure
  env := canonicalEnv

/-- Definitional expansion of `eqTermModel`. -/
lemma eqTermModel_def :
    eqTermModel = { struct := eqTermStructure, env := canonicalEnv } := by rfl

/-- The underlying applicative structure of `eqTermModel` is `eqTermStructure`. -/
@[simp]
lemma eqTermModel_struct : eqTermModel.struct = eqTermStructure := by rfl

/-- The environment of `eqTermModel` is `canonicalEnv`. -/
@[simp]
lemma eqTermModel_env : eqTermModel.env = (canonicalEnv : Env eqTermStructure) := by rfl

/-- Interpretation in `eqTermModel` sends every term $M$ to its $\mathcal{EQ}^\eta$-equivalence
class $[M]$. -/
lemma interp_eqTermModel (M : Term) :
    M.interp eqTermModel.env = (eqClass M : eqTermStructure.D) := by
  induction M with
  | var x => rfl
  | combS => rfl
  | combK => rfl
  | combI => rfl
  | app M₁ M₂ ih₁ ih₂ =>
    simp only [Term.interp_app, ih₁, ih₂]
    rfl

/-- Membership characterization for `eqTermStructure.A`: $[M] \in A^\sigma \iff
\emptyset \vdash M : \sigma$. -/
lemma mem_eqTermStructure_A (M : Term) (σ : SimpleType) :
    (eqClass M : eqTermStructure.D) ∈ eqTermStructure.A σ ↔ Proves ∅ (.atom M σ) :=
  mem_mkQuotApplicativeStructure_A
    (fun {A B τ} heq hA ↦ by
      rw [proves_iff] at hA ⊢
      obtain ⟨d⟩ := hA
      exact ⟨Deriv.mp (Deriv.ax (.ax5 τ ((Term.eqEtaProves_iff_extWeakEq A B).mp heq))) d⟩) M σ

/-- Section 4.3 single-model equivalence for $\mathcal{EQ}^\eta$: $M = N$ is provable in
$\mathcal{EQ}^\eta$ if and only if $\llbracket M \rrbracket_{\rho^\star} =
\llbracket N \rrbracket_{\rho^\star}$ in the canonical term model $\mathcal{M}_{\rho^\star}$. -/
theorem eqEtaProves_iff_interp_eqTermModel (t₁ t₂ : Term) :
    Term.EqEtaProves t₁ t₂ ↔ t₁.interp eqTermModel.env = t₂.interp eqTermModel.env := by
  have h1 : t₁.interp eqTermModel.env = eqClass t₁ := interp_eqTermModel t₁
  have h2 : t₂.interp eqTermModel.env = eqClass t₂ := interp_eqTermModel t₂
  rw [← eqClass_eq_iff]
  exact ⟨fun h ↦ h1.trans (h.trans h2.symm), fun h ↦ h1.symm.trans (h.trans h2)⟩

/-- Completeness of $\mathcal{EQ}^\eta$: if $\llbracket M \rrbracket_\rho =
\llbracket N \rrbracket_\rho$ in every $LCL$-model $\mathcal{M}_\rho$ at universe level `u`,
then $M = N$ is provable in $\mathcal{EQ}^\eta$. -/
theorem eqEta_completeness.{u} {t₁ t₂ : Term}
    (h : ∀ (M : ApplicativeStructure.{u}) (ρ : Env M), t₁.interp ρ = t₂.interp ρ) :
    Term.EqEtaProves t₁ t₂ := by
  have h0 := h (eqTermModel.ulift.{u}).struct (eqTermModel.ulift.{u}).env
  rw [Term.interp_ulift, Term.interp_ulift] at h0
  exact (eqEtaProves_iff_interp_eqTermModel t₁ t₂).mpr (ULift.up.inj h0)

/-- Soundness and completeness equivalence for $\mathcal{EQ}^\eta$: $M = N$ is provable in
$\mathcal{EQ}^\eta$ if and only if $\llbracket M \rrbracket_\rho =
\llbracket N \rrbracket_\rho$ in every $LCL$-model at universe level `u`. -/
theorem eqEta_iff_semEq.{u} (t₁ t₂ : Term) :
    Term.EqEtaProves t₁ t₂ ↔
      ∀ (M : ApplicativeStructure.{u}) (ρ : Env M), t₁.interp ρ = t₂.interp ρ :=
  ⟨fun h M ρ ↦ eqEta_soundness h M ρ, eqEta_completeness.{u}⟩

end Papers.arxiv_2212_06675
