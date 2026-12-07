module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. A. Kavvos and Daniel Gratzer,
"Under Lock and Key: A Proof System for a Multimodal Logic", arXiv:2211.06217 (v2),
https://arxiv.org/abs/2211.06217 (DOI: 10.1017/bsl.2023.14). Original paper copyright (c) 2022
G. A. Kavvos and Daniel Gratzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_06217.TermContexts

/-!
# Proof Terms, Typing Judgement, and Structural Rules of the Multimodal Lambda Calculus

Formalization of canonical context-variable lookup (`TermPreContext.VarIn`), proof-term syntax
(`PreTerm`), bound-variable tracking (`PreTerm.BoundVar`), the typing judgement (`HasType`,
`Γ ⊢ M : A @ m`), the structural metatheorems (`HasType.varWk` and `HasType.exch`), and concrete
modal proof-term derivations from Section 5 and Subsection 5.1 of G. A. Kavvos and Daniel Gratzer,
*Under Lock and Key: A Proof System for a Multimodal Logic* (arXiv:2211.06217v2,
`smtt.tex` and `terms.tex`).

## Main declarations

- **Context variable lookup**: `TermPreContext.VarIn`, `TermPreContext.VarIn.exists_split`,
  `TermPreContext.VarIn.of_append_ext`, `TermPreContext.VarIn.unique`, `EqTermCx.varIn_iff`,
  and `TermPreContext.varIn_append_iff`.
- **Proof terms and bound variables**: `MultimodalLogic.PreTerm` and `PreTerm.BoundVar`.
- **Typing judgement and invariants**: `MultimodalLogic.HasType`, `HasType.isCx`, `HasType.isWff`,
  `HasType.of_varIn`, and `HasType.var_inv`.
- **Structural rules**: `HasType.varWk` (variable weakening under capture avoidance),
  `MultimodalLogic.not_hasType_varWk_self_lam` (sharpness of capture avoidance on named syntax),
  and `HasType.exch` (variable exchange).
- **Concrete modal lambda terms**: `MultimodalLogic.modalUnitTerm` and
  `MultimodalLogic.modalUnitTerm_hasType`.

## Source correspondence

- `smtt.tex` (Section 5 and Subsection 5.1, lines 1552–1604) and
  `terms.tex` (lines 1–78): `\label{figure:terms}` and
  `\label{theorem:struct}` (`VarWk` and `Exch`).

## Formalization Notes

None. Note on completeness of the term grammar: `\True` (`⊤`) and `\False` (`⊥`) appear in the
compiled type-formation rules (`smtt.tex` lines 1468–1477) and Section 5.1 (lines 1579–1583)
states that erasing proof terms recovers the full natural deduction system, while the `unit` and
`absurd` rules in `terms.tex` (lines 9–19, macros `\UnitV` and `\Absurd` in `mtt-macros.sty`
lines 64–66) are commented out in Figure 2 for space; we include `PreTerm.unit` and
`PreTerm.absurd` so every connective of `PreType` has its term assignment. Likewise, the standing
capture-avoidance convention stated at `smtt.tex` lines 1568–1573 for binders in `λ`, `case`, and
`let` is recorded explicitly on raw named `PreTerm`s via `¬ M₀.BoundVar x` in `HasType.varWk`.
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u' u''

namespace MultimodalLogic

open CategoryTheory Bicategory

/-! ### Canonical variable lookup in named-variable contexts -/

namespace TermPreContext

section VarLookup

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Inductive lookup relation `VarIn Γ p x ρ C L` witnessing that variable `x` is declared in `Γ`
(at target mode `p`) with modal tag `ρ : n ⟶ d`, type `C`, and accumulated trailing lock
`L : p ⟶ d` strictly to its right. -/
inductive VarIn :
    TermPreContext M PropVar TermVar → ∀ (p : M), TermVar →
      ∀ {n d : M}, (n ⟶ d) → PreFormula M PropVar → (p ⟶ d) → Prop where
  /-- Rightmost binding `x : (μ | A)` at mode `m` has trailing lock `𝟙 m`. -/
  | here {Γ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M}
      (μ : n ⟶ m) (A : PreFormula M PropVar) :
      VarIn (Γ.ext x μ A) m x μ A (𝟙 m)
  /-- Skipping past a distinct variable `y ≠ x` leaves the trailing lock `L` unchanged. -/
  | ext {Γ : TermPreContext M PropVar TermVar} {x y : TermVar} {n m k d : M}
      {ρ : n ⟶ d} {C : PreFormula M PropVar} {L : m ⟶ d}
      (h : VarIn Γ m x ρ C L) (hne : x ≠ y) (μ : k ⟶ m) (A : PreFormula M PropVar) :
      VarIn (Γ.ext y μ A) m x ρ C L
  /-- Skipping past a lock `🔒_μ` (`μ : k ⟶ m`) precomposes `L` with `μ`. -/
  | lock {Γ : TermPreContext M PropVar TermVar} {x : TermVar} {n m k d : M}
      {ρ : n ⟶ d} {C : PreFormula M PropVar} {L : m ⟶ d}
      (h : VarIn Γ m x ρ C L) (μ : k ⟶ m) :
      VarIn (Γ.lock μ) k x ρ C (μ ≫ L)

/-- Every `VarIn` entry witnesses membership `Γ.MemVar x`. -/
theorem VarIn.memVar {Γ : TermPreContext M PropVar TermVar} {p n d : M} {x : TermVar}
    {ρ : n ⟶ d} {C : PreFormula M PropVar} {L : p ⟶ d}
    (h : VarIn Γ p x ρ C L) : Γ.MemVar x := by
  induction h with
  | here => exact (memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl)
  | ext _ _ _ _ ih => exact (memVar_ext_iff _ _ _ _ _).mpr (Or.inr ih)
  | lock _ _ ih => exact (memVar_lock_iff _ _ _).mpr ih

/-- Any `VarIn` entry in a well-formed context `Γ.IsCx p` splits `Γ` as
`(Γ₀.ext x ρ C).append Δ₀` with `Δ₀.locks = L`. -/
theorem VarIn.exists_split {Γ : TermPreContext M PropVar TermVar} {p n d : M} {x : TermVar}
    {ρ : n ⟶ d} {C : PreFormula M PropVar} {L : p ⟶ d}
    (hΓ : Γ.IsCx p) (h : VarIn Γ p x ρ C L) :
    ∃ (Γ₀ Δ₀ : TermPreContext M PropVar TermVar) (hΔ₀ : IsExt d Δ₀ p),
      Γ = (Γ₀.ext x ρ C).append Δ₀ ∧ Δ₀.locks hΔ₀ = L := by
  induction h with
  | here μ A => exact ⟨_, .emp, .emp _, (append_emp _).symm, locks_emp _⟩
  | ext _ _ μ A ih =>
    rcases isCx_ext_iff.mp hΓ with ⟨_, hΓ', hy, hA⟩
    rcases ih hΓ' with ⟨Γ₀, Δ₀, hΔ₀, rfl, hL⟩
    have hyΔ₀ : ¬ Δ₀.MemVar _ := fun hm ↦ hy ((memVar_append_iff _ _ _).mpr (Or.inr hm))
    exact ⟨Γ₀, Δ₀.ext _ μ A, hΔ₀.ext hyΔ₀ μ hA, (append_ext _ _ _ _ _).symm,
      (locks_ext hΔ₀ hyΔ₀ μ hA).trans hL⟩
  | lock _ μ ih =>
    rcases isCx_lock_iff.mp hΓ with ⟨_, hΓ'⟩
    rcases ih hΓ' with ⟨Γ₀, Δ₀, hΔ₀, rfl, hL⟩
    exact ⟨Γ₀, Δ₀.lock μ, hΔ₀.lock μ, (append_lock _ _ _).symm,
      (locks_lock hΔ₀ μ).trans (congrArg (μ ≫ ·) hL)⟩

/-- Conversely, every split `(Γ₀.ext x ρ C).append Δ₀` with `x ∉ Δ₀` yields a `VarIn` entry
with trailing lock `Δ₀.locks hΔ₀`. -/
theorem VarIn.of_append_ext {Γ₀ Δ₀ : TermPreContext M PropVar TermVar} {x : TermVar}
    {n d p : M} {ρ : n ⟶ d} {C : PreFormula M PropVar}
    (hxΔ : ¬ Δ₀.MemVar x) (hΔ₀ : IsExt d Δ₀ p) :
    VarIn ((Γ₀.ext x ρ C).append Δ₀) p x ρ C (Δ₀.locks hΔ₀) := by
  induction Δ₀ generalizing p with
  | emp =>
    cases isExt_emp_iff.mp hΔ₀
    rw [append_emp, locks_emp]
    exact .here ρ C
  | ext Δ₀ y μ A ih =>
    rcases isExt_ext_iff.mp hΔ₀ with ⟨rfl, hΔ₀', _, _⟩
    rw [append_ext, locks_ext_of]
    have hxy : x ≠ y := fun h ↦ hxΔ ((memVar_ext_iff _ _ _ _ _).mpr (Or.inl h))
    have hxΔ' : ¬ Δ₀.MemVar x := fun h ↦ hxΔ ((memVar_ext_iff _ _ _ _ _).mpr (Or.inr h))
    exact (ih hxΔ' hΔ₀').ext hxy μ A
  | lock Δ₀ μ ih =>
    rcases isExt_lock_iff.mp hΔ₀ with ⟨rfl, hΔ₀'⟩
    rw [append_lock, locks_lock_of]
    exact (ih (fun h ↦ hxΔ ((memVar_lock_iff _ _ _).mpr h)) hΔ₀').lock μ

/-- Uniqueness of `VarIn` entries for any variable `x` in `Γ`. -/
theorem VarIn.unique {Γ : TermPreContext M PropVar TermVar} {p : M} {x : TermVar}
    {n₁ d₁ n₂ d₂ : M} {ρ₁ : n₁ ⟶ d₁} {C₁ : PreFormula M PropVar} {L₁ : p ⟶ d₁}
    {ρ₂ : n₂ ⟶ d₂} {C₂ : PreFormula M PropVar} {L₂ : p ⟶ d₂}
    (h₁ : VarIn Γ p x ρ₁ C₁ L₁) (h₂ : VarIn Γ p x ρ₂ C₂ L₂) :
    (⟨n₁, d₁, ρ₁, C₁, L₁⟩ : Σ (n d : M), (n ⟶ d) × PreFormula M PropVar × (p ⟶ d)) =
      ⟨n₂, d₂, ρ₂, C₂, L₂⟩ := by
  induction h₁ with
  | here =>
    cases h₂ with
    | here => rfl
    | ext _ hne => exact absurd rfl hne
  | ext _ hne _ _ ih =>
    cases h₂ with
    | here => exact absurd rfl hne
    | ext h₂' _ => exact ih h₂'
  | lock _ _ ih =>
    cases h₂ with
    | lock h₂' _ =>
      injection ih h₂' with hn h₁'
      subst hn
      injection h₁' with hd h₂''
      subst hd
      injection h₂'' with hρ h₃'
      injection h₃' with hC hL
      subst hρ hC hL; rfl

private theorem varIn_lock_iff {Γ : TermPreContext M PropVar TermVar} {n₀ m₀ n d : M}
    {μ : n₀ ⟶ m₀} {x : TermVar} {ρ : n ⟶ d} {C : PreFormula M PropVar} {L : n₀ ⟶ d} :
    VarIn (Γ.lock μ) n₀ x ρ C L ↔
      ∃ L₀ : m₀ ⟶ d, VarIn Γ m₀ x ρ C L₀ ∧ L = μ ≫ L₀ :=
  ⟨fun h ↦ by cases h with | lock h₀ _ => exact ⟨_, h₀, rfl⟩,
    by rintro ⟨L₀, h₀, rfl⟩; exact h₀.lock μ⟩

end VarLookup

end TermPreContext

section StrictVarLookup

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {PropVar : Type u'} {TermVar : Type u''}

/-- Invariance of `TermPreContext.VarIn` under context equality `EqTermCx`. -/
theorem EqTermCx.varIn_iff {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {p n d : M}
    (h : EqTermCx Γ₁ Γ₂ p) {x : TermVar} {ρ : n ⟶ d} {C : PreFormula M PropVar}
    {L : p ⟶ d} :
    TermPreContext.VarIn Γ₁ p x ρ C L ↔ TermPreContext.VarIn Γ₂ p x ρ C L := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext _ _ _ _ ih =>
    constructor <;> intro hV
    · cases hV with | here => exact .here _ _ | ext hV' hne => exact .ext (ih.mp hV') hne _ _
    · cases hV with | here => exact .here _ _ | ext hV' hne => exact .ext (ih.mpr hV') hne _ _
  | lock _ _ ih =>
    simp only [TermPreContext.varIn_lock_iff]
    exact ⟨fun ⟨L₀, h₀, hL⟩ ↦ ⟨L₀, ih.mp h₀, hL⟩, fun ⟨L₀, h₀, hL⟩ ↦ ⟨L₀, ih.mpr h₀, hL⟩⟩
  | lockId _ =>
    rw [TermPreContext.varIn_lock_iff]
    exact ⟨by rintro ⟨L₀, h₀, rfl⟩; simpa using h₀, fun h₀ ↦ ⟨L, h₀, (Category.id_comp L).symm⟩⟩
  | lockComp _ μ ν =>
    rw [TermPreContext.varIn_lock_iff, TermPreContext.varIn_lock_iff]
    exact ⟨by rintro ⟨L₁, h₁, rfl⟩; rcases TermPreContext.varIn_lock_iff.mp h₁ with ⟨L₀, h₀, rfl⟩
              exact ⟨L₀, h₀, (Category.assoc ν μ L₀).symm⟩,
      by rintro ⟨L₀, h₀, rfl⟩
         exact ⟨μ ≫ L₀, TermPreContext.varIn_lock_iff.mpr ⟨L₀, h₀, rfl⟩, Category.assoc ν μ L₀⟩⟩

/-- Exact splitting of `TermPreContext.VarIn` across concatenated contexts `Γ, Δ`. -/
theorem TermPreContext.varIn_append_iff {Γ Δ : TermPreContext M PropVar TermVar}
    {m p n d : M} (hΔ : TermPreContext.IsExt m Δ p) {x : TermVar} {ρ : n ⟶ d}
    {C : PreFormula M PropVar} {L : p ⟶ d} :
    TermPreContext.VarIn (Γ.append Δ) p x ρ C L ↔
      TermPreContext.VarIn Δ p x ρ C L ∨
        (¬ Δ.MemVar x ∧ ∃ L_Γ : m ⟶ d,
          TermPreContext.VarIn Γ m x ρ C L_Γ ∧ L = Δ.locks hΔ ≫ L_Γ) := by
  induction Δ generalizing p with
  | emp =>
    cases TermPreContext.isExt_emp_iff.mp hΔ
    rw [TermPreContext.append_emp, TermPreContext.locks_emp]
    exact ⟨fun h ↦ Or.inr ⟨TermPreContext.memVar_emp x, L, h, (Category.id_comp L).symm⟩,
      fun h ↦ h.elim (fun h ↦ by cases h) (by rintro ⟨_, L_Γ, hΓ, rfl⟩; simpa using hΓ)⟩
  | ext Δ y μ A ih =>
    rcases TermPreContext.isExt_ext_iff.mp hΔ with ⟨rfl, hΔ', _, _⟩
    rw [TermPreContext.append_ext, TermPreContext.locks_ext_of]
    constructor
    · intro h; cases h with
      | here => exact Or.inl (.here _ _)
      | ext h' hne =>
        rcases (ih hΔ').mp h' with hΔV | ⟨hxΔ, L_Γ, hΓV, hL⟩
        · exact Or.inl (hΔV.ext hne _ _)
        · exact Or.inr ⟨by simp [hne, hxΔ], L_Γ, hΓV, hL⟩
    · rintro (hΔV | ⟨hxΔ, L_Γ, hΓV, hL⟩)
      · cases hΔV with
        | here => exact .here _ _
        | ext hΔV' hne => exact ((ih hΔ').mpr (Or.inl hΔV')).ext hne _ _
      · have hne : x ≠ y := fun h ↦ hxΔ ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl h))
        have hxΔ' : ¬ Δ.MemVar x :=
          fun h ↦ hxΔ ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inr h))
        exact ((ih hΔ').mpr (Or.inr ⟨hxΔ', L_Γ, hΓV, hL⟩)).ext hne μ A
  | lock Δ μ ih =>
    rcases TermPreContext.isExt_lock_iff.mp hΔ with ⟨rfl, hΔ'⟩
    rw [TermPreContext.append_lock, TermPreContext.locks_lock_of,
      TermPreContext.varIn_lock_iff, TermPreContext.varIn_lock_iff]
    constructor
    · rintro ⟨L₁, h₁, rfl⟩
      rcases (ih hΔ').mp h₁ with hΔV | ⟨hxΔ, L_Γ, hΓV, rfl⟩
      · exact Or.inl ⟨L₁, hΔV, rfl⟩
      · exact Or.inr ⟨by simpa using hxΔ, L_Γ, hΓV, (Category.assoc μ (Δ.locks hΔ') L_Γ).symm⟩
    · rintro (⟨L₁, hΔV, rfl⟩ | ⟨hxΔ, L_Γ, hΓV, rfl⟩)
      · exact ⟨L₁, (ih hΔ').mpr (Or.inl hΔV), rfl⟩
      · exact ⟨Δ.locks hΔ' ≫ L_Γ, (ih hΔ').mpr (Or.inr ⟨by simpa using hxΔ, L_Γ, hΓV, rfl⟩),
          Category.assoc μ (Δ.locks hΔ') L_Γ⟩

end StrictVarLookup

/-! ### Proof pre-terms and bound variables -/

/-- Untyped proof pre-terms of the multimodal lambda calculus over mode theory `M`,
propositional variables `PropVar`, and term variables `TermVar`. -/
inductive PreTerm (M : Type u) [Bicategory.{w, v} M] (PropVar : Type u')
    (TermVar : Type u'') : Type (max u w v u' u'') where
  /-- Key-annotated variable `x^α` for a 2-cell `α : ρ ⟶ σ`. -/
  | var : TermVar → {n m : M} → {ρ σ : n ⟶ m} → (ρ ⟶ σ) → PreTerm M PropVar TermVar
  /-- Unit inhabitant `*` of `⊤`. -/
  | unit : PreTerm M PropVar TermVar
  /-- Falsum elimination `absurd_A(M)` into type `A`. -/
  | absurd : PreFormula M PropVar → PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Cartesian pair `(M, N)` inhabiting `A × B`. -/
  | pair : PreTerm M PropVar TermVar → PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- First product projection `π₁(P)`. -/
  | fst : PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Second product projection `π₂(P)`. -/
  | snd : PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Modal lambda abstraction `λ x : (μ | A). M`. -/
  | lam : TermVar → {n m : M} → (n ⟶ m) → PreFormula M PropVar →
      PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Modal application `M(N)_μ`. -/
  | app : {n m : M} → (n ⟶ m) → PreTerm M PropVar TermVar →
      PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Left sum injection `in₁(M)`. -/
  | inl : PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Right sum injection `in₂(M)`. -/
  | inr : PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Sum case split `case(M; x_A. P; y_B. Q)` at mode `m`. -/
  | case : M → PreTerm M PropVar TermVar →
      TermVar → PreFormula M PropVar → PreTerm M PropVar TermVar →
      TermVar → PreFormula M PropVar → PreTerm M PropVar TermVar →
      PreTerm M PropVar TermVar
  /-- Modal introduction `mod_μ(M)`. -/
  | mod : {n m : M} → (n ⟶ m) → PreTerm M PropVar TermVar → PreTerm M PropVar TermVar
  /-- Modal let-elimination `let_μ mod_ν x_A ← M in N`. -/
  | letMod : {o n m : M} → (n ⟶ m) → (o ⟶ n) → TermVar → PreFormula M PropVar →
      PreTerm M PropVar TermVar → PreTerm M PropVar TermVar → PreTerm M PropVar TermVar

namespace PreTerm

section BoundVars

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Predicate `M₀.BoundVar z` holding iff `z` appears as a binder variable in `lam`, `case`, or
`letMod` somewhere inside `M₀`. -/
def BoundVar : PreTerm M PropVar TermVar → TermVar → Prop
  | .var _ _, _ => False
  | .unit, _ => False
  | .absurd _ M₀, z => M₀.BoundVar z
  | .pair M₁ M₂, z => M₁.BoundVar z ∨ M₂.BoundVar z
  | .fst P, z => P.BoundVar z
  | .snd P, z => P.BoundVar z
  | .lam y _ _ M₀, z => z = y ∨ M₀.BoundVar z
  | .app _ M₁ M₂, z => M₁.BoundVar z ∨ M₂.BoundVar z
  | .inl M₀, z => M₀.BoundVar z
  | .inr M₀, z => M₀.BoundVar z
  | .case _ M₀ x _ P y _ Q, z =>
      M₀.BoundVar z ∨ z = x ∨ P.BoundVar z ∨ z = y ∨ Q.BoundVar z
  | .mod _ M₀, z => M₀.BoundVar z
  | .letMod _ _ y _ M₀ N₀, z => M₀.BoundVar z ∨ z = y ∨ N₀.BoundVar z

@[simp] theorem boundVar_var (x : TermVar) {n m : M} {ρ σ : n ⟶ m} (α : ρ ⟶ σ) (z : TermVar) :
    ¬ (PreTerm.var (PropVar := PropVar) x α).BoundVar z := by simp [BoundVar]
@[simp] theorem boundVar_unit (z : TermVar) :
    ¬ (PreTerm.unit : PreTerm M PropVar TermVar).BoundVar z := by simp [BoundVar]
@[simp] theorem boundVar_absurd (A : PreFormula M PropVar)
    (M₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.absurd A M₀).BoundVar z ↔ M₀.BoundVar z := by rfl
@[simp] theorem boundVar_pair (M₁ M₂ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.pair M₁ M₂).BoundVar z ↔ M₁.BoundVar z ∨ M₂.BoundVar z := by rfl
@[simp] theorem boundVar_fst (P : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.fst P).BoundVar z ↔ P.BoundVar z := by rfl
@[simp] theorem boundVar_snd (P : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.snd P).BoundVar z ↔ P.BoundVar z := by rfl
@[simp] theorem boundVar_lam (y : TermVar) {n m : M} (μ : n ⟶ m)
    (A : PreFormula M PropVar) (M₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.lam y μ A M₀).BoundVar z ↔ z = y ∨ M₀.BoundVar z := by rfl
@[simp] theorem boundVar_app {n m : M} (μ : n ⟶ m)
    (M₁ M₂ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.app μ M₁ M₂).BoundVar z ↔ M₁.BoundVar z ∨ M₂.BoundVar z := by rfl
@[simp] theorem boundVar_inl (M₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.inl M₀).BoundVar z ↔ M₀.BoundVar z := by rfl
@[simp] theorem boundVar_inr (M₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.inr M₀).BoundVar z ↔ M₀.BoundVar z := by rfl
@[simp] theorem boundVar_case (m : M) (M₀ : PreTerm M PropVar TermVar)
    (x : TermVar) (A : PreFormula M PropVar) (P : PreTerm M PropVar TermVar)
    (y : TermVar) (B : PreFormula M PropVar) (Q : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.case m M₀ x A P y B Q).BoundVar z ↔
      M₀.BoundVar z ∨ z = x ∨ P.BoundVar z ∨ z = y ∨ Q.BoundVar z := by rfl
@[simp] theorem boundVar_mod {n m : M} (μ : n ⟶ m)
    (M₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.mod μ M₀).BoundVar z ↔ M₀.BoundVar z := by rfl
@[simp] theorem boundVar_letMod {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n) (y : TermVar)
    (A : PreFormula M PropVar) (M₀ N₀ : PreTerm M PropVar TermVar) (z : TermVar) :
    (PreTerm.letMod μ ν y A M₀ N₀).BoundVar z ↔
      M₀.BoundVar z ∨ z = y ∨ N₀.BoundVar z := by rfl

end BoundVars

end PreTerm

/-! ### Typing judgement `Γ ⊢ M : A @ m` -/

section Typing

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

/-- Typing judgement `HasType Γ M A m` (`Γ ⊢ M : A @ m`) for the multimodal lambda calculus,
respecting context equality `EqTermCx`. -/
inductive HasType :
    TermPreContext M PropVar TermVar → PreTerm M PropVar TermVar →
      PreFormula M PropVar → M → Prop where
  /-- Conversion along equal term contexts `Γ₁ = Γ₂ ctx @ m`. -/
  | conv {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {M₀ : PreTerm M PropVar TermVar}
      {A : PreFormula M PropVar} {m : M}
      (hEq : EqTermCx Γ₁ Γ₂ m) (hM : HasType Γ₁ M₀ A m) : HasType Γ₂ M₀ A m
  /-- Key-annotated variable rule `Γ, x : (μ | A), Δ ⊢ x^α : A @ n` for `α : μ ⟶ locks(Δ)`. -/
  | var {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M}
      (hΓ : Γ.IsCx m) (hx : ¬ Γ.MemVar x) (μ : n ⟶ m) {A : PreFormula M PropVar}
      (hA : A.IsWff n) (hΔ : TermPreContext.IsExt m Δ n)
      (hdisj : (Γ.ext x μ A).DisjointVars Δ) (α : μ ⟶ Δ.locks hΔ) :
      HasType ((Γ.ext x μ A).append Δ) (.var x α) A n
  /-- Unit introduction `Γ ⊢ * : ⊤ @ m`. -/
  | unit {Γ : TermPreContext M PropVar TermVar} {m : M} (hΓ : Γ.IsCx m) :
      HasType Γ .unit .top m
  /-- Falsum elimination `Γ ⊢ absurd_A(M) : A @ m`. -/
  | absurd {Γ : TermPreContext M PropVar TermVar} {M₀ : PreTerm M PropVar TermVar}
      {A : PreFormula M PropVar} {m : M}
      (hM : HasType Γ M₀ .bot m) (hA : A.IsWff m) : HasType Γ (.absurd A M₀) A m
  /-- Product introduction `Γ ⊢ (M, N) : A × B @ m`. -/
  | pair {Γ : TermPreContext M PropVar TermVar} {M₀ N₀ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hM : HasType Γ M₀ A m) (hN : HasType Γ N₀ B m) : HasType Γ (.pair M₀ N₀) (.conj A B) m
  /-- First projection `Γ ⊢ π₁(P) : A @ m`. -/
  | fst {Γ : TermPreContext M PropVar TermVar} {P : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hP : HasType Γ P (.conj A B) m) : HasType Γ (.fst P) A m
  /-- Second projection `Γ ⊢ π₂(P) : B @ m`. -/
  | snd {Γ : TermPreContext M PropVar TermVar} {P : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hP : HasType Γ P (.conj A B) m) : HasType Γ (.snd P) B m
  /-- Modal lambda abstraction `Γ ⊢ (λ x : (μ | A). M) : (μ | A) → B @ m`. -/
  | lam {Γ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M} (μ : n ⟶ m)
      {A B : PreFormula M PropVar} {M₀ : PreTerm M PropVar TermVar}
      (hM : HasType (Γ.ext x μ A) M₀ B m) : HasType Γ (.lam x μ A M₀) (.imp μ A B) m
  /-- Modal application `Γ ⊢ M(N)_μ : B @ m`. -/
  | app {Γ : TermPreContext M PropVar TermVar} {n m : M} (μ : n ⟶ m)
      {M₀ N₀ : PreTerm M PropVar TermVar} {A B : PreFormula M PropVar}
      (hM : HasType Γ M₀ (.imp μ A B) m) (hN : HasType (Γ.lock μ) N₀ A n) :
      HasType Γ (.app μ M₀ N₀) B m
  /-- Left sum injection `Γ ⊢ in₁(M) : A + B @ m`. -/
  | inl {Γ : TermPreContext M PropVar TermVar} {M₀ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hM : HasType Γ M₀ A m) (hB : B.IsWff m) : HasType Γ (.inl M₀) (.disj A B) m
  /-- Right sum injection `Γ ⊢ in₂(M) : A + B @ m`. -/
  | inr {Γ : TermPreContext M PropVar TermVar} {M₀ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hM : HasType Γ M₀ B m) (hA : A.IsWff m) : HasType Γ (.inr M₀) (.disj A B) m
  /-- Sum elimination `Γ ⊢ case(M; x_A. P; y_B. Q) : C @ m`. -/
  | case {Γ : TermPreContext M PropVar TermVar} {M₀ P Q : PreTerm M PropVar TermVar}
      {x y : TermVar} {A B C : PreFormula M PropVar} {m : M}
      (hM : HasType Γ M₀ (.disj A B) m) (hP : HasType (Γ.ext x (𝟙 m) A) P C m)
      (hQ : HasType (Γ.ext y (𝟙 m) B) Q C m) :
      HasType Γ (.case m M₀ x A P y B Q) C m
  /-- Modal introduction `Γ ⊢ mod_μ(M) : ⟨μ | A⟩ @ m`. -/
  | mod {Γ : TermPreContext M PropVar TermVar} {n m : M} (μ : n ⟶ m)
      {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar}
      (hM : HasType (Γ.lock μ) M₀ A n) : HasType Γ (.mod μ M₀) (.mod μ A) m
  /-- Modal let-elimination `Γ ⊢ (let_μ mod_ν x_A ← M in N) : B @ m`. -/
  | letMod {Γ : TermPreContext M PropVar TermVar} {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n)
      {x : TermVar} {A B : PreFormula M PropVar} {M₀ N₀ : PreTerm M PropVar TermVar}
      (hM : HasType (Γ.lock μ) M₀ (.mod ν A) n)
      (hN : HasType (Γ.ext x (ν ≫ μ) A) N₀ B m) :
      HasType Γ (.letMod μ ν x A M₀ N₀) B m

private theorem HasType.isCx_and_isWff {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar} {m : M}
    (h : HasType Γ M₀ A m) : Γ.IsCx m ∧ A.IsWff m := by
  induction h with
  | conv hEq _ ih => exact ⟨hEq.right_isCx, ih.2⟩
  | var hΓ hx μ hA hΔ hdisj _ => exact ⟨(hΓ.ext hx μ hA).append hΔ hdisj, hA⟩
  | unit hΓ => exact ⟨hΓ, .top⟩
  | absurd _ hA ih => exact ⟨ih.1, hA⟩
  | pair _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.conj ih₂.2⟩
  | fst _ ih => exact ⟨ih.1, ((PreFormula.isWff_conj_iff _ _ _).mp ih.2).1⟩
  | snd _ ih => exact ⟨ih.1, ((PreFormula.isWff_conj_iff _ _ _).mp ih.2).2⟩
  | lam _ _ ih =>
    rcases TermPreContext.isCx_ext_iff.mp ih.1 with ⟨_, hΓ, _, hA⟩
    exact ⟨hΓ, .imp hA ih.2⟩
  | app _ _ _ ihM _ => exact ⟨ihM.1, ((PreFormula.isWff_imp_iff _ _ _).mp ihM.2).2.2⟩
  | inl _ hB ih => exact ⟨ih.1, ih.2.disj hB⟩
  | inr _ hA ih => exact ⟨ih.1, hA.disj ih.2⟩
  | case _ _ _ ihM ihP _ => exact ⟨ihM.1, ihP.2⟩
  | mod _ _ ih =>
    rcases TermPreContext.isCx_lock_iff.mp ih.1 with ⟨_, hΓ⟩
    exact ⟨hΓ, .mod ih.2⟩
  | letMod _ _ _ _ _ ihN =>
    rcases TermPreContext.isCx_ext_iff.mp ihN.1 with ⟨_, hΓ, _, _⟩
    exact ⟨hΓ, ihN.2⟩

/-- Every derivable typing judgement `Γ ⊢ M : A @ m` has a well-formed context `Γ ctx @ m`. -/
theorem HasType.isCx {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar} {m : M}
    (h : HasType Γ M₀ A m) : Γ.IsCx m := h.isCx_and_isWff.1

/-- Every derivable typing judgement `Γ ⊢ M : A @ m` has a well-formed type `A type @ m`. -/
theorem HasType.isWff {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar} {m : M}
    (h : HasType Γ M₀ A m) : A.IsWff m := h.isCx_and_isWff.2

/-- Deriving a variable typing judgement from a `TermPreContext.VarIn` lookup witness. -/
theorem HasType.of_varIn {Γ : TermPreContext M PropVar TermVar} {p d : M} {x : TermVar}
    {ρ L : p ⟶ d} {A : PreFormula M PropVar}
    (hΓ : Γ.IsCx p) (hV : TermPreContext.VarIn Γ p x ρ A L) (α : ρ ⟶ L) :
    HasType Γ (.var x α) A p := by
  rcases hV.exists_split hΓ with ⟨Γ₀, Δ₀, hΔ₀, rfl, hL⟩
  rcases TermPreContext.isCx_append_iff.mp hΓ with ⟨hdisj, m', hΓ₀ext, hΔ₀'⟩
  cases hΔ₀.unique_left hΔ₀'
  rcases TermPreContext.isCx_ext_iff.mp hΓ₀ext with ⟨_, hΓ₀, hx, hA⟩
  cases hL
  exact HasType.var hΓ₀ hx ρ hA hΔ₀ hdisj α

private theorem not_hasType_lam_of_memVar {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {C : PreFormula M PropVar} {m : M}
    (h : HasType Γ M₀ C m)
    {x : TermVar} {n : M} {μ : n ⟶ m} {A : PreFormula M PropVar}
    {body : PreTerm M PropVar TermVar}
    (hM : M₀ = .lam x μ A body) (hx : Γ.MemVar x) : False := by
  induction h with
  | conv hEq _ ih => exact ih hM ((hEq.memVar_iff x).mpr hx)
  | lam _ hBody _ =>
    injection hM with hx_eq _ _ _ _ _
    subst hx_eq
    exact (TermPreContext.isCx_ext_iff.mp hBody.isCx).2.2.1 hx
  | _ => cases hM

/-- Sharpness of capture avoidance in `HasType.varWk`: without `¬ M₀.BoundVar x`, the closed
identity term `λ x : (𝟙 m | A). x^{1}` is well-typed in the empty context yet cannot be typed
in `·, x : (𝟙 m | A)` without α-renaming its bound variable `x`. -/
theorem not_hasType_varWk_self_lam (m : M) (x : TermVar)
    {A : PreFormula M PropVar} (hA : A.IsWff m) :
    let idTm : PreTerm M PropVar TermVar := .lam x (𝟙 m) A (.var x (𝟙 (𝟙 m)))
    (TermPreContext.emp.ext x (𝟙 m) A : TermPreContext M PropVar TermVar).IsCx m ∧
      HasType .emp idTm (.imp (𝟙 m) A A) m ∧
      ¬ HasType (TermPreContext.emp.ext x (𝟙 m) A) idTm (.imp (𝟙 m) A A) m := by
  have hCx : (TermPreContext.emp.ext x (𝟙 m) A : TermPreContext M PropVar TermVar).IsCx m :=
    TermPreContext.IsCx.emp.ext (TermPreContext.memVar_emp x) (𝟙 m) hA
  refine ⟨hCx, HasType.lam (𝟙 m) (HasType.of_varIn hCx (.here (𝟙 m) A) (𝟙 (𝟙 m))), fun hBad ↦ ?_⟩
  exact not_hasType_lam_of_memVar hBad rfl
    ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))

private theorem isCx_exch {Γ Δ : TermPreContext M PropVar TermVar} {x y : TermVar}
    {n₁ n₂ m p : M} {μ : n₁ ⟶ m} {ν : n₂ ⟶ m} {A B : PreFormula M PropVar}
    (hCx : (((Γ.ext x μ A).ext y ν B).append Δ).IsCx p) :
    (((Γ.ext y ν B).ext x μ A).append Δ).IsCx p := by
  rcases TermPreContext.isCx_append_iff.mp hCx with ⟨hdisj, m', hΓxy, hΔ⟩
  rcases TermPreContext.isCx_ext_iff.mp hΓxy with ⟨rfl, hΓx, hy, hB⟩
  rcases TermPreContext.isCx_ext_iff.mp hΓx with ⟨_, hΓ, hx, hA⟩
  have hne : x ≠ y := fun h ↦ hy ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl h.symm))
  have hyΓ : ¬ Γ.MemVar y :=
    fun hm ↦ hy ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inr hm))
  have hdisj' : ((Γ.ext y ν B).ext x μ A).DisjointVars Δ := by
    simp only [TermPreContext.disjointVars_ext_left_iff] at hdisj ⊢
    exact ⟨hdisj.2.1, hdisj.1, hdisj.2.2⟩
  exact ((hΓ.ext hyΓ ν hB).ext (by simp [hne, hx]) μ hA).append hΔ hdisj'

private theorem varIn_exch_prefix {Γ : TermPreContext M PropVar TermVar} {x y z : TermVar}
    {n₁ n₂ m n d : M} {μ : n₁ ⟶ m} {ν : n₂ ⟶ m} {A B C : PreFormula M PropVar}
    {ρ : n ⟶ d} {L : m ⟶ d} (hne : x ≠ y)
    (hV : TermPreContext.VarIn ((Γ.ext x μ A).ext y ν B) m z ρ C L) :
    TermPreContext.VarIn ((Γ.ext y ν B).ext x μ A) m z ρ C L := by
  cases hV with
  | here => exact (TermPreContext.VarIn.here ν B).ext hne.symm μ A
  | ext hV' hzy =>
    cases hV' with
    | here => exact .here μ A
    | ext hV'' hzx => exact (hV''.ext hzy ν B).ext hzx μ A

private theorem eqTermCx_append_ext {Γ Δ Ξ : TermPreContext M PropVar TermVar} {w : TermVar}
    {q p : M} {ξ : q ⟶ p} {D : PreFormula M PropVar}
    (hEq : EqTermCx (Γ.append Δ) Ξ p) (hCxΞ : (Ξ.ext w ξ D).IsCx p) :
    EqTermCx (Γ.append (Δ.ext w ξ D)) (Ξ.ext w ξ D) p := by
  rcases TermPreContext.isCx_ext_iff.mp hCxΞ with ⟨_, _, hwΞ, hD⟩
  rw [TermPreContext.append_ext]
  exact hEq.ext (fun hm ↦ hwΞ ((hEq.memVar_iff w).mp hm)) ξ hD

private theorem eqTermCx_append_lock {Γ Δ Ξ : TermPreContext M PropVar TermVar}
    {q p : M} (ξ : q ⟶ p) (hEq : EqTermCx (Γ.append Δ) Ξ p) :
    EqTermCx (Γ.append (Δ.lock ξ)) (Ξ.lock ξ) q := by
  rw [TermPreContext.append_lock]; exact hEq.lock ξ

private theorem isCx_varWk_ext {Γ Δ Ξ : TermPreContext M PropVar TermVar} {x w : TermVar}
    {n m q p : M} {μ : n ⟶ m} {ξ : q ⟶ p} {A D : PreFormula M PropVar}
    (hEq : EqTermCx (Γ.append Δ) Ξ p) (hCxΞ : (Ξ.ext w ξ D).IsCx p)
    (hCx : ((Γ.ext x μ A).append Δ).IsCx p) (hne : x ≠ w) :
    ((Γ.ext x μ A).append (Δ.ext w ξ D)).IsCx p := by
  rcases TermPreContext.isCx_ext_iff.mp hCxΞ with ⟨_, _, hwΞ, hD⟩
  have hw_old : ¬ (Γ.append Δ).MemVar w := fun hm ↦ hwΞ ((hEq.memVar_iff w).mp hm)
  have hw_new : ¬ ((Γ.ext x μ A).append Δ).MemVar w := by
    simp only [TermPreContext.memVar_append_iff, TermPreContext.memVar_ext_iff] at hw_old ⊢
    exact fun h ↦ h.elim (fun hx ↦ hx.elim (fun hwx ↦ hne hwx.symm)
      (fun hΓ ↦ hw_old (Or.inl hΓ))) (fun hΔ ↦ hw_old (Or.inr hΔ))
  rw [TermPreContext.append_ext]
  exact hCx.ext hw_new ξ hD

private theorem isCx_varWk_lock {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar}
    {n m q p : M} {μ : n ⟶ m} (ξ : q ⟶ p) {A : PreFormula M PropVar}
    (hCx : ((Γ.ext x μ A).append Δ).IsCx p) :
    ((Γ.ext x μ A).append (Δ.lock ξ)).IsCx q := by
  rw [TermPreContext.append_lock]; exact hCx.lock ξ

/-- Closed proof term `λ x : (μ | A). mod_μ(x^{1_μ})` witnessing `(μ | A) → ⟨μ | A⟩`. -/
def modalUnitTerm {n m : M} (x : TermVar) (μ : n ⟶ m) (A : PreFormula M PropVar) :
    PreTerm M PropVar TermVar :=
  .lam x μ A (.mod μ (.var x (𝟙 μ)))

theorem modalUnitTerm_def {n m : M} (x : TermVar) (μ : n ⟶ m) (A : PreFormula M PropVar) :
    modalUnitTerm x μ A = .lam x μ A (.mod μ (.var x (𝟙 μ))) := by rfl

end Typing

/-! ### Variable inversion and structural rules (`VarWk` and `Exch`) -/

section StructuralRules

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {PropVar : Type u'} {TermVar : Type u''}

private theorem var_inv_aux {Γ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar} {p : M}
    (h : HasType Γ M₀ A p)
    {x : TermVar} {n₀ d : M} {ρ L : n₀ ⟶ d} {α : ρ ⟶ L}
    (hM : M₀ = .var x α) :
    ∃ (hn : n₀ = p), TermPreContext.VarIn Γ p x (hn ▸ ρ) A (hn ▸ L) := by
  induction h with
  | conv hEq _ ih =>
    rcases ih hM with ⟨rfl, hV⟩
    exact ⟨rfl, hEq.varIn_iff.mp hV⟩
  | var _ _ _ _ hΔ hdisj _ =>
    injection hM with hx_eq hn_eq hd_eq hρ_heq hL_heq _
    subst hx_eq hn_eq hd_eq
    cases eq_of_heq hρ_heq; cases eq_of_heq hL_heq
    have hxΔ := hdisj.not_mem_right ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))
    exact ⟨rfl, .of_append_ext hxΔ hΔ⟩
  | _ => cases hM

/-- Inversion of `HasType` on a key-annotated variable `.var x α`. -/
theorem HasType.var_inv {Γ : TermPreContext M PropVar TermVar} {x : TermVar}
    {n₀ d p : M} {ρ L : n₀ ⟶ d} {α : ρ ⟶ L} {A : PreFormula M PropVar}
    (h : HasType Γ (.var x α) A p) :
    ∃ (hn : n₀ = p), TermPreContext.VarIn Γ p x (hn ▸ ρ) A (hn ▸ L) :=
  var_inv_aux h rfl

private theorem varWk_aux {Ξ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {C : PreFormula M PropVar} {p : M}
    (hM : HasType Ξ M₀ C p)
    {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M}
    {μ : n ⟶ m} {A : PreFormula M PropVar}
    (hEq : EqTermCx (Γ.append Δ) Ξ p)
    (hCx : ((Γ.ext x μ A).append Δ).IsCx p)
    (hFresh : ¬ M₀.BoundVar x) :
    HasType ((Γ.ext x μ A).append Δ) M₀ C p := by
  induction hM generalizing Δ with
  | conv hEq' _ ih => exact ih (hEq.trans hEq'.symm) hCx hFresh
  | @var Γ₀ Δ₀ z _ _ _ _ ρ A₀ _ hΔ₀ hdisj₀ α =>
    have hzΔ₀ := hdisj₀.not_mem_right ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))
    have hV := hEq.symm.varIn_iff.mp (TermPreContext.VarIn.of_append_ext hzΔ₀ hΔ₀)
    rcases TermPreContext.isCx_append_iff.mp hCx with ⟨_, m', hΓext, hΔ⟩
    rcases TermPreContext.isCx_ext_iff.mp hΓext with ⟨rfl, _, hxΓ, _⟩
    rcases (TermPreContext.varIn_append_iff hΔ).mp hV with hVΔ | ⟨hzΔ, L_Γ, hVΓ, hL⟩
    · exact .of_varIn hCx ((TermPreContext.varIn_append_iff hΔ).mpr (Or.inl hVΔ)) α
    · have hzx : z ≠ x := fun h ↦ hxΓ (h ▸ hVΓ.memVar)
      exact .of_varIn hCx
        ((TermPreContext.varIn_append_iff hΔ).mpr (Or.inr ⟨hzΔ, L_Γ, hVΓ.ext hzx μ A, hL⟩)) α
  | unit _ => exact .unit hCx
  | absurd _ hC ih => exact .absurd (ih hEq hCx hFresh) hC
  | pair _ _ ih₁ ih₂ =>
    simp only [PreTerm.boundVar_pair, not_or] at hFresh
    exact .pair (ih₁ hEq hCx hFresh.1) (ih₂ hEq hCx hFresh.2)
  | fst _ ih => exact .fst (ih hEq hCx hFresh)
  | snd _ ih => exact .snd (ih hEq hCx hFresh)
  | lam ξ hBody ih =>
    simp only [PreTerm.boundVar_lam, not_or] at hFresh
    have hBody' := ih (eqTermCx_append_ext hEq hBody.isCx)
      (isCx_varWk_ext hEq hBody.isCx hCx hFresh.1) hFresh.2
    rw [TermPreContext.append_ext] at hBody'
    exact .lam ξ hBody'
  | app ξ _ _ ihM ihN =>
    simp only [PreTerm.boundVar_app, not_or] at hFresh
    have hN' := ihN (eqTermCx_append_lock ξ hEq) (isCx_varWk_lock ξ hCx) hFresh.2
    rw [TermPreContext.append_lock] at hN'
    exact .app ξ (ihM hEq hCx hFresh.1) hN'
  | inl _ hB ih => exact .inl (ih hEq hCx hFresh) hB
  | inr _ hA ih => exact .inr (ih hEq hCx hFresh) hA
  | case _ hP hQ ihM ihP ihQ =>
    simp only [PreTerm.boundVar_case, not_or] at hFresh
    rcases hFresh with ⟨hfM, hfx, hfP, hfy, hfQ⟩
    have hP' := ihP (eqTermCx_append_ext hEq hP.isCx)
      (isCx_varWk_ext hEq hP.isCx hCx hfx) hfP
    have hQ' := ihQ (eqTermCx_append_ext hEq hQ.isCx)
      (isCx_varWk_ext hEq hQ.isCx hCx hfy) hfQ
    rw [TermPreContext.append_ext] at hP' hQ'
    exact .case (ihM hEq hCx hfM) hP' hQ'
  | mod ξ _ ih =>
    have h' := ih (eqTermCx_append_lock ξ hEq) (isCx_varWk_lock ξ hCx) hFresh
    rw [TermPreContext.append_lock] at h'
    exact .mod ξ h'
  | letMod ρ ξ _ hN ihM ihN =>
    simp only [PreTerm.boundVar_letMod, not_or] at hFresh
    rcases hFresh with ⟨hfM, hfy, hfN⟩
    have hM' := ihM (eqTermCx_append_lock ρ hEq) (isCx_varWk_lock ρ hCx) hfM
    have hN' := ihN (eqTermCx_append_ext hEq hN.isCx)
      (isCx_varWk_ext hEq hN.isCx hCx hfy) hfN
    rw [TermPreContext.append_lock] at hM'
    rw [TermPreContext.append_ext] at hN'
    exact .letMod ρ ξ hM' hN'

/-- Admissibility of variable weakening (`VarWk`): inserting a fresh assumption `x : (μ | A)`
into `Γ, Δ` preserves typing of any capture-avoiding term `M₀` (`¬ M₀.BoundVar x`). -/
theorem HasType.varWk {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar}
    {n m p : M} {μ : n ⟶ m} {A C : PreFormula M PropVar}
    {M₀ : PreTerm M PropVar TermVar}
    (hCx : ((Γ.ext x μ A).append Δ).IsCx p)
    (hFresh : ¬ M₀.BoundVar x)
    (hM : HasType (Γ.append Δ) M₀ C p) :
    HasType ((Γ.ext x μ A).append Δ) M₀ C p :=
  varWk_aux hM (.refl hM.isCx) hCx hFresh

private theorem exch_aux {Ξ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {C : PreFormula M PropVar} {p : M}
    (hM : HasType Ξ M₀ C p)
    {Γ Δ : TermPreContext M PropVar TermVar} {x y : TermVar}
    {n₁ n₂ m : M} {μ : n₁ ⟶ m} {ν : n₂ ⟶ m} {A B : PreFormula M PropVar}
    (hEq : EqTermCx (((Γ.ext x μ A).ext y ν B).append Δ) Ξ p) :
    HasType (((Γ.ext y ν B).ext x μ A).append Δ) M₀ C p := by
  induction hM generalizing Δ with
  | conv hEq' _ ih => exact ih (hEq.trans hEq'.symm)
  | @var Γ₀ Δ₀ z _ _ _ _ ρ A₀ _ hΔ₀ hdisj₀ α =>
    have hCx_old := hEq.left_isCx
    have hCx_new := isCx_exch hCx_old
    have hzΔ₀ := hdisj₀.not_mem_right ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))
    have hV := hEq.symm.varIn_iff.mp (TermPreContext.VarIn.of_append_ext hzΔ₀ hΔ₀)
    rcases TermPreContext.isCx_append_iff.mp hCx_old with ⟨_, m', hΓxy, hΔ⟩
    rcases TermPreContext.isCx_ext_iff.mp hΓxy with ⟨rfl, _, hy, _⟩
    have hne : x ≠ y := fun h ↦ hy ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl h.symm))
    rcases (TermPreContext.varIn_append_iff hΔ).mp hV with hVΔ | ⟨hzΔ, L_Γ, hVΓ, hL⟩
    · exact .of_varIn hCx_new ((TermPreContext.varIn_append_iff hΔ).mpr (Or.inl hVΔ)) α
    · exact .of_varIn hCx_new ((TermPreContext.varIn_append_iff hΔ).mpr
        (Or.inr ⟨hzΔ, L_Γ, varIn_exch_prefix hne hVΓ, hL⟩)) α
  | unit _ => exact .unit (isCx_exch hEq.left_isCx)
  | absurd _ hC ih => exact .absurd (ih hEq) hC
  | pair _ _ ih₁ ih₂ => exact .pair (ih₁ hEq) (ih₂ hEq)
  | fst _ ih => exact .fst (ih hEq)
  | snd _ ih => exact .snd (ih hEq)
  | lam ξ hBody ih =>
    have h' := ih (eqTermCx_append_ext hEq hBody.isCx)
    rw [TermPreContext.append_ext] at h'; exact .lam ξ h'
  | app ξ _ _ ihM ihN =>
    have hN' := ihN (eqTermCx_append_lock ξ hEq)
    rw [TermPreContext.append_lock] at hN'; exact .app ξ (ihM hEq) hN'
  | inl _ hD ih => exact .inl (ih hEq) hD
  | inr _ hD ih => exact .inr (ih hEq) hD
  | case _ hP hQ ihM ihP ihQ =>
    have hP' := ihP (eqTermCx_append_ext hEq hP.isCx)
    have hQ' := ihQ (eqTermCx_append_ext hEq hQ.isCx)
    rw [TermPreContext.append_ext] at hP' hQ'
    exact .case (ihM hEq) hP' hQ'
  | mod ξ _ ih =>
    have h' := ih (eqTermCx_append_lock ξ hEq)
    rw [TermPreContext.append_lock] at h'; exact .mod ξ h'
  | letMod ρ ξ _ hN ihM ihN =>
    have hM' := ihM (eqTermCx_append_lock ρ hEq)
    have hN' := ihN (eqTermCx_append_ext hEq hN.isCx)
    rw [TermPreContext.append_lock] at hM'; rw [TermPreContext.append_ext] at hN'
    exact .letMod ρ ξ hM' hN'

/-- Admissibility of variable exchange (`Exch`): swapping two adjacent assumptions `x : (μ | A)`
and `y : (ν | B)` preserves typing of any term `M₀`. -/
theorem HasType.exch {Γ Δ : TermPreContext M PropVar TermVar} {x y : TermVar}
    {n₁ n₂ m p : M} {μ : n₁ ⟶ m} {ν : n₂ ⟶ m} {A B C : PreFormula M PropVar}
    {M₀ : PreTerm M PropVar TermVar}
    (hM : HasType (((Γ.ext x μ A).ext y ν B).append Δ) M₀ C p) :
    HasType (((Γ.ext y ν B).ext x μ A).append Δ) M₀ C p :=
  exch_aux hM (.refl hM.isCx)

/-- Typing derivation `· ⊢ (λ x : (μ | A). mod_μ(x^{1_μ})) : (μ | A) → ⟨μ | A⟩ @ m`. -/
theorem modalUnitTerm_hasType {n m : M} (x : TermVar) (μ : n ⟶ m)
    {A : PreFormula M PropVar} (hA : A.IsWff n) :
    HasType .emp (modalUnitTerm x μ A) (.imp μ A (.mod μ A)) m := by
  refine HasType.lam μ (HasType.mod μ ?_)
  have hCx : ((TermPreContext.emp.ext x μ A).lock μ :
      TermPreContext M PropVar TermVar).IsCx n :=
    (TermPreContext.IsCx.emp.ext (TermPreContext.memVar_emp x) μ hA).lock μ
  have hV : TermPreContext.VarIn ((TermPreContext.emp.ext x μ A).lock μ) n x μ A (μ ≫ 𝟙 m) :=
    (TermPreContext.VarIn.here (Γ := .emp) (x := x) μ A).lock μ
  rw [Category.comp_id] at hV
  exact HasType.of_varIn hCx hV (𝟙 μ)

end StructuralRules

end MultimodalLogic

end Papers.arxiv_2211_06217

end
