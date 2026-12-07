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

public import Papers.arxiv_2211_06217.NormalForms

/-!
# Natural Deduction and Metatheory for Multimodal Logic

Formalization of the natural deduction proof system and structural metatheorems for multimodal
logic over a strict 2-category mode theory from Sections 3.4 and 3.5 of G. A. Kavvos and Daniel
Gratzer, *Under Lock and Key: A Proof System for a Multimodal Logic* (arXiv:2211.06217v2,
`smtt.tex` and `rules.tex`).

## Main declarations

- **Natural deduction on pre-contexts modulo `EqCx`**: `MultimodalLogic.Derives`,
  `Derives.isCx`, `Derives.isWff`, `Derives.var_top`, `Derives.var_lock`,
  `Derives.var_lock_key`, and `Derives.var_lock_comp`.
- **Natural deduction on quotiented contexts**: `MultimodalLogic.Ctx.Derives`,
  `Ctx.derives_def`, `Ctx.derives_mk_iff`, `Ctx.Derives.isWff`, and quotient-level inference
  constructors.
- **Admissible structural and cut rules**: `Derives.weaken_emp`, `Derives.emp_lock_iff`,
  `Derives.weakening`, `Derives.exchange`, `Derives.lock_weakening`,
  `Derives.strengthen_unreachable`, `Derives.cut`, together with quotiented counterparts
  `Ctx.Derives.weakening`, `Ctx.Derives.exchange`, `Ctx.Derives.lock_weakening`, and
  `Ctx.Derives.cut`.

## Source correspondence

- `rules.tex` and `smtt.tex`
  (Section 3.4, lines 695–938): `\label{figure:rules}`, variable rule with transformations as
  keys, propositional connectives, modal introduction/elimination, and modal implication.
- `smtt.tex` (Section 3.5, lines 940–1005):
  `\label{section:logic-metatheory}`, `\label{theorem:structf}` (`Derives.weakening`,
  `Derives.exchange`), `\label{theorem:lockwkf}` (`Derives.lock_weakening`), and
  `\label{theorem:cutf}` (`Derives.cut`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06217

universe w v u u'

namespace MultimodalLogic

open CategoryTheory Bicategory

/-! ### Natural deduction system -/

section Rules

variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Natural deduction derivability judgement `Γ ⊢ φ @ m` for well-formed multimodal contexts and
formulas modulo context equality `EqCx`. -/
inductive Derives : PreContext M PropVar → PreFormula M PropVar → M → Prop where
  /-- Context conversion along context equality `Γ₁ = Γ₂ ctx @ m`. -/
  | conv {Γ₁ Γ₂ : PreContext M PropVar} {φ : PreFormula M PropVar} {m : M}
      (heq : EqCx Γ₁ Γ₂ m) (h : Derives Γ₁ φ m) : Derives Γ₂ φ m
  /-- Assumption rule unlocking a `μ`-tagged variable across suffix `Δ` via `α : μ ⟶ Δ.locks hΔ`. -/
  | var {Γ : PreContext M PropVar} {n m : M} (hΓ : Γ.IsCx m) (μ : n ⟶ m)
      {φ : PreFormula M PropVar} (hφ : φ.IsWff n) {Δ : PreContext M PropVar}
      (hΔ : PreContext.IsExt m Δ n) (α : μ ⟶ Δ.locks hΔ) : Derives ((Γ.ext μ φ).append Δ) φ n
  /-- Verum introduction `Γ ⊢ ⊤ @ m` in any well-formed context. -/
  | top {Γ : PreContext M PropVar} {m : M} (hΓ : Γ.IsCx m) : Derives Γ .top m
  /-- Falsum elimination `Γ ⊢ ⊥ @ m → Γ ⊢ φ @ m` for well-formed `φ` at mode `m`. -/
  | botElim {Γ : PreContext M PropVar} {φ : PreFormula M PropVar} {m : M}
      (hbot : Derives Γ .bot m) (hφ : φ.IsWff m) : Derives Γ φ m
  /-- Conjunction introduction `Γ ⊢ φ ∧ ψ @ m`. -/
  | conjIntro {Γ : PreContext M PropVar} {φ ψ : PreFormula M PropVar} {m : M}
      (hφ : Derives Γ φ m) (hψ : Derives Γ ψ m) : Derives Γ (.conj φ ψ) m
  /-- Left conjunction elimination `Γ ⊢ φ ∧ ψ @ m → Γ ⊢ φ @ m`. -/
  | conjElimLeft {Γ : PreContext M PropVar} {φ ψ : PreFormula M PropVar} {m : M}
      (h : Derives Γ (.conj φ ψ) m) : Derives Γ φ m
  /-- Right conjunction elimination `Γ ⊢ φ ∧ ψ @ m → Γ ⊢ ψ @ m`. -/
  | conjElimRight {Γ : PreContext M PropVar} {φ ψ : PreFormula M PropVar} {m : M}
      (h : Derives Γ (.conj φ ψ) m) : Derives Γ ψ m
  /-- Left disjunction introduction `Γ ⊢ φ @ m → Γ ⊢ φ ∨ ψ @ m`. -/
  | disjIntroLeft {Γ : PreContext M PropVar} {φ ψ : PreFormula M PropVar} {m : M}
      (hφ : Derives Γ φ m) (hψ : ψ.IsWff m) : Derives Γ (.disj φ ψ) m
  /-- Right disjunction introduction `Γ ⊢ ψ @ m → Γ ⊢ φ ∨ ψ @ m`. -/
  | disjIntroRight {Γ : PreContext M PropVar} {φ ψ : PreFormula M PropVar} {m : M}
      (hφ : φ.IsWff m) (hψ : Derives Γ ψ m) : Derives Γ (.disj φ ψ) m
  /-- Disjunction elimination with `𝟙 m`-tagged local branch assumptions. -/
  | disjElim {Γ : PreContext M PropVar} {φ ψ C : PreFormula M PropVar} {m : M}
      (hdisj : Derives Γ (.disj φ ψ) m) (hleft : Derives (Γ.ext (𝟙 m) φ) C m)
      (hright : Derives (Γ.ext (𝟙 m) ψ) C m) : Derives Γ C m
  /-- Modal implication introduction discharging a `μ`-tagged assumption `(μ | φ)`. -/
  | impIntro {Γ : PreContext M PropVar} {n m : M} {μ : n ⟶ m}
      {φ ψ : PreFormula M PropVar} (h : Derives (Γ.ext μ φ) ψ m) : Derives Γ (.imp μ φ ψ) m
  /-- Modal implication elimination evaluating `(μ | φ) → ψ` against `Γ, 🔒_μ ⊢ φ @ n`. -/
  | impElim {Γ : PreContext M PropVar} {n m : M} {μ : n ⟶ m} {φ ψ : PreFormula M PropVar}
      (himp : Derives Γ (.imp μ φ ψ) m) (harg : Derives (Γ.lock μ) φ n) : Derives Γ ψ m
  /-- Modality introduction `Γ, 🔒_μ ⊢ φ @ n → Γ ⊢ ⟨μ | φ⟩ @ m`. -/
  | modIntro {Γ : PreContext M PropVar} {n m : M} {μ : n ⟶ m}
      {φ : PreFormula M PropVar} (h : Derives (Γ.lock μ) φ n) : Derives Γ (.mod μ φ) m
  /-- Modality elimination splitting composite modality `ν ≫ μ` across `Γ, 🔒_μ ⊢ ⟨ν | φ⟩ @ n`
  and `Γ, (ν ≫ μ | φ) ⊢ ψ @ m`. -/
  | modElim {Γ : PreContext M PropVar} {o n m : M} {ν : o ⟶ n} {μ : n ⟶ m}
      {φ ψ : PreFormula M PropVar} (hmaj : Derives (Γ.lock μ) (.mod ν φ) n)
      (hmin : Derives (Γ.ext (ν ≫ μ) φ) ψ m) : Derives Γ ψ m

namespace Derives

private theorem isCx_and_isWff {Γ : PreContext M PropVar} {φ : PreFormula M PropVar} {m : M}
    (h : Derives Γ φ m) : Γ.IsCx m ∧ φ.IsWff m := by
  induction h with
  | conv heq _ ih => exact ⟨heq.right_isCx, ih.2⟩
  | var hΓ μ hφ hΔ _ => exact ⟨(hΓ.ext μ hφ).append hΔ, hφ⟩
  | top hΓ => exact ⟨hΓ, .top⟩
  | botElim _ hφ ih => exact ⟨ih.1, hφ⟩
  | conjIntro _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.conj ih₂.2⟩
  | conjElimLeft _ ih => exact ⟨ih.1, ((PreFormula.isWff_conj_iff _ _ _).mp ih.2).1⟩
  | conjElimRight _ ih => exact ⟨ih.1, ((PreFormula.isWff_conj_iff _ _ _).mp ih.2).2⟩
  | disjIntroLeft _ hψ ih => exact ⟨ih.1, ih.2.disj hψ⟩
  | disjIntroRight hφ _ ih => exact ⟨ih.1, hφ.disj ih.2⟩
  | disjElim _ _ _ ihd ihl _ => exact ⟨ihd.1, ihl.2⟩
  | impIntro _ ih =>
    rcases PreContext.isCx_ext_iff.mp ih.1 with ⟨_, hΓ, hφ⟩; exact ⟨hΓ, hφ.imp ih.2⟩
  | impElim _ _ ihimp _ =>
    rcases (PreFormula.isWff_imp_iff _ _ _).mp ihimp.2 with ⟨_, _, hψ⟩; exact ⟨ihimp.1, hψ⟩
  | modIntro _ ih => rcases PreContext.isCx_lock_iff.mp ih.1 with ⟨_, hΓ⟩; exact ⟨hΓ, ih.2.mod⟩
  | modElim _ _ ihmaj ihmin =>
    rcases PreContext.isCx_lock_iff.mp ihmaj.1 with ⟨_, hΓ⟩; exact ⟨hΓ, ihmin.2⟩

/-- Every derivable judgement `Γ ⊢ φ @ m` has a well-formed context `Γ ctx @ m`. -/
theorem isCx {Γ : PreContext M PropVar} {φ : PreFormula M PropVar} {m : M}
    (h : Derives Γ φ m) : Γ.IsCx m := h.isCx_and_isWff.1

/-- Every derivable judgement `Γ ⊢ φ @ m` has a well-formed conclusion `φ wff @ m`. -/
theorem isWff {Γ : PreContext M PropVar} {φ : PreFormula M PropVar} {m : M}
    (h : Derives Γ φ m) : φ.IsWff m := h.isCx_and_isWff.2

/-- Immediate mode-local variable access `Γ, (𝟙 m | φ) ⊢ φ @ m`. -/
theorem var_top {Γ : PreContext M PropVar} {m : M} (hΓ : Γ.IsCx m)
    {φ : PreFormula M PropVar} (hφ : φ.IsWff m) : Derives (Γ.ext (𝟙 m) φ) φ m := by
  rw [← PreContext.append_emp (Γ.ext (𝟙 m) φ)]
  exact .var hΓ (𝟙 m) hφ (.emp m) (eqToHom (PreContext.locks_emp m).symm)

/-- Unlocking a `ν`-tagged assumption across a single `μ`-lock via a key `α : ν ⟶ μ`. -/
theorem var_lock_key {Γ : PreContext M PropVar} {n m : M} (hΓ : Γ.IsCx m)
    {ν μ : n ⟶ m} (α : ν ⟶ μ) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    Derives ((Γ.ext ν φ).lock μ) φ n := by
  let emp₀ : PreContext M PropVar := .emp
  have hEmp : PreContext.IsExt m emp₀ m := .emp m
  have hΔ : PreContext.IsExt m (emp₀.lock μ) n := hEmp.lock μ
  have hEq : (Γ.ext ν φ).lock μ = (Γ.ext ν φ).append (emp₀.lock μ) := by
    rw [PreContext.append_lock, PreContext.append_emp]
  have hLocks : (emp₀.lock μ).locks hΔ = μ ≫ 𝟙 m := by
    rw [PreContext.locks_lock hEmp μ, PreContext.locks_emp m]
  rw [hEq]; exact .var hΓ ν hφ hΔ (α ≫ (ρ_ μ).inv ≫ eqToHom hLocks.symm)

/-- Unlocking a `μ`-tagged assumption across its matching `μ`-lock `(Γ, (μ | φ)), 🔒_μ ⊢ φ @ n`. -/
theorem var_lock {Γ : PreContext M PropVar} {n m : M} (hΓ : Γ.IsCx m)
    (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    Derives ((Γ.ext μ φ).lock μ) φ n := var_lock_key hΓ (𝟙 μ) hφ

/-- Unlocking a `(ν ≫ μ)`-tagged assumption across two successive locks `🔒_μ, 🔒_ν` using context
equality `((Γ, (ν ≫ μ | φ)), 🔒_μ), 🔒_ν = (Γ, (ν ≫ μ | φ)), 🔒_{ν ≫ μ}`. -/
theorem var_lock_comp {Γ : PreContext M PropVar} {o n m : M} (hΓ : Γ.IsCx m)
    (μ : n ⟶ m) (ν : o ⟶ n) {φ : PreFormula M PropVar} (hφ : φ.IsWff o) :
    Derives (((Γ.ext (ν ≫ μ) φ).lock μ).lock ν) φ o :=
  .conv (EqCx.lockComp (hΓ.ext (ν ≫ μ) hφ) μ ν).symm (var_lock hΓ (ν ≫ μ) hφ)

end Derives

/-! ### Derivability on quotiented contexts -/

namespace Ctx

/-- Natural deduction derivability `Γ ⊢ φ @ m` lifted to quotiented contexts `Ctx M PropVar m`. -/
def Derives {m : M} (Γ : Ctx M PropVar m) (φ : PreFormula M PropVar) : Prop :=
  ∃ (Γ₀ : PreContext M PropVar) (hΓ₀ : Γ₀.IsCx m),
    Γ = mk Γ₀ hΓ₀ ∧ MultimodalLogic.Derives Γ₀ φ m

/-- Definitional expansion of `Ctx.Derives`. -/
theorem derives_def {m : M} (Γ : Ctx M PropVar m) (φ : PreFormula M PropVar) :
    Γ.Derives φ = ∃ (Γ₀ : PreContext M PropVar) (hΓ₀ : Γ₀.IsCx m),
      Γ = mk Γ₀ hΓ₀ ∧ MultimodalLogic.Derives Γ₀ φ m := by rfl

/-- Derivability from a quotient representative agrees with `MultimodalLogic.Derives`. -/
@[simp, grind =] theorem derives_mk_iff {m : M} {Γ : PreContext M PropVar} (hΓ : Γ.IsCx m)
    {φ : PreFormula M PropVar} : (mk Γ hΓ).Derives φ ↔ MultimodalLogic.Derives Γ φ m :=
  ⟨fun ⟨_, hΓ₀, heq, hD⟩ ↦
    MultimodalLogic.Derives.conv ((mk_eq_mk_iff hΓ hΓ₀).mp heq).symm hD,
   fun h ↦ ⟨Γ, hΓ, rfl, h⟩⟩

namespace Derives

/-- Every formula derivable from a quotiented context at `m` is well-formed at `m`. -/
theorem isWff {m : M} {Γ : Ctx M PropVar m} {φ : PreFormula M PropVar} (h : Γ.Derives φ) :
    φ.IsWff m := by rcases h with ⟨_, _, _, hD⟩; exact hD.isWff

/-- Quotient-level variable rule unlocking `(μ | φ)` across suffix `Δ` via `α : μ ⟶ Δ.locks hΔ`. -/
theorem var {n m : M} (Γ : Ctx M PropVar m) (μ : n ⟶ m) {φ : PreFormula M PropVar}
    (hφ : φ.IsWff n) {Δ : PreContext M PropVar} (hΔ : PreContext.IsExt m Δ n)
    (α : μ ⟶ Δ.locks hΔ) : ((Γ.ext μ hφ).append Δ hΔ).Derives φ := by
  induction Γ using Ctx.ind with
  | h Γ₀ hΓ₀ => simp only [ext_mk, append_mk, derives_mk_iff]; exact .var hΓ₀ μ hφ hΔ α

/-- Quotient-level verum introduction `Γ ⊢ ⊤ @ m`. -/
theorem top {m : M} (Γ : Ctx M PropVar m) : Γ.Derives .top := by
  induction Γ using Ctx.ind with | h _ hΓ₀ => exact derives_mk_iff _ |>.mpr (.top hΓ₀)

/-- Quotient-level falsum elimination `Γ ⊢ ⊥ @ m → Γ ⊢ φ @ m`. -/
theorem botElim {m : M} {Γ : Ctx M PropVar m} {φ : PreFormula M PropVar}
    (hbot : Γ.Derives .bot) (hφ : φ.IsWff m) : Γ.Derives φ := by
  induction Γ using Ctx.ind with | h _ _ => rw [derives_mk_iff] at hbot ⊢; exact .botElim hbot hφ

/-- Quotient-level conjunction introduction. -/
theorem conjIntro {m : M} {Γ : Ctx M PropVar m} {φ ψ : PreFormula M PropVar}
    (hφ : Γ.Derives φ) (hψ : Γ.Derives ψ) : Γ.Derives (.conj φ ψ) := by
  induction Γ using Ctx.ind with | h _ _ => rw [derives_mk_iff] at hφ hψ ⊢; exact .conjIntro hφ hψ

/-- Quotient-level left conjunction elimination. -/
theorem conjElimLeft {m : M} {Γ : Ctx M PropVar m} {φ ψ : PreFormula M PropVar}
    (h : Γ.Derives (.conj φ ψ)) : Γ.Derives φ := by
  induction Γ using Ctx.ind with | h _ _ => rw [derives_mk_iff] at h ⊢; exact .conjElimLeft h

/-- Quotient-level right conjunction elimination. -/
theorem conjElimRight {m : M} {Γ : Ctx M PropVar m} {φ ψ : PreFormula M PropVar}
    (h : Γ.Derives (.conj φ ψ)) : Γ.Derives ψ := by
  induction Γ using Ctx.ind with | h _ _ => rw [derives_mk_iff] at h ⊢; exact .conjElimRight h

/-- Quotient-level left disjunction introduction. -/
theorem disjIntroLeft {m : M} {Γ : Ctx M PropVar m} {φ ψ : PreFormula M PropVar}
    (hφ : Γ.Derives φ) (hψ : ψ.IsWff m) : Γ.Derives (.disj φ ψ) := by
  induction Γ using Ctx.ind with | h _ _ => rw [derives_mk_iff] at hφ ⊢; exact .disjIntroLeft hφ hψ

/-- Quotient-level right disjunction introduction. -/
theorem disjIntroRight {m : M} {Γ : Ctx M PropVar m} {φ ψ : PreFormula M PropVar}
    (hφ : φ.IsWff m) (hψ : Γ.Derives ψ) : Γ.Derives (.disj φ ψ) := by
  induction Γ using Ctx.ind with | h _ _ => rw [derives_mk_iff] at hψ ⊢; exact .disjIntroRight hφ hψ

/-- Quotient-level disjunction elimination. -/
theorem disjElim {m : M} {Γ : Ctx M PropVar m} {φ ψ C : PreFormula M PropVar}
    (hdisj : Γ.Derives (.disj φ ψ))
    (hleft : (Γ.ext (𝟙 m) ((PreFormula.isWff_disj_iff φ ψ m).mp hdisj.isWff).1).Derives C)
    (hright : (Γ.ext (𝟙 m) ((PreFormula.isWff_disj_iff φ ψ m).mp hdisj.isWff).2).Derives C) :
    Γ.Derives C := by
  induction Γ using Ctx.ind with | h _ _ =>
    simp only [ext_mk, derives_mk_iff] at hdisj hleft hright ⊢; exact .disjElim hdisj hleft hright

/-- Quotient-level modal implication introduction. -/
theorem impIntro {n m : M} {Γ : Ctx M PropVar m} {μ : n ⟶ m}
    {φ ψ : PreFormula M PropVar} (hφ : φ.IsWff n) (h : (Γ.ext μ hφ).Derives ψ) :
    Γ.Derives (.imp μ φ ψ) := by
  induction Γ using Ctx.ind with | h _ _ =>
    simp only [ext_mk, derives_mk_iff] at h ⊢; exact .impIntro h

/-- Quotient-level modal implication elimination. -/
theorem impElim {n m : M} {Γ : Ctx M PropVar m} {μ : n ⟶ m} {φ ψ : PreFormula M PropVar}
    (himp : Γ.Derives (.imp μ φ ψ)) (harg : (Γ.lock μ).Derives φ) : Γ.Derives ψ := by
  induction Γ using Ctx.ind with | h _ _ =>
    simp only [lock_mk, derives_mk_iff] at himp harg ⊢; exact .impElim himp harg

/-- Quotient-level modality introduction. -/
theorem modIntro {n m : M} {Γ : Ctx M PropVar m} {μ : n ⟶ m}
    {φ : PreFormula M PropVar} (h : (Γ.lock μ).Derives φ) : Γ.Derives (.mod μ φ) := by
  induction Γ using Ctx.ind with | h _ _ =>
    simp only [lock_mk, derives_mk_iff] at h ⊢; exact .modIntro h

/-- Quotient-level modality elimination. -/
theorem modElim {o n m : M} {Γ : Ctx M PropVar m} {ν : o ⟶ n} {μ : n ⟶ m}
    {φ ψ : PreFormula M PropVar} (hmaj : (Γ.lock μ).Derives (.mod ν φ))
    (hmin : (Γ.ext (ν ≫ μ) ((PreFormula.isWff_mod_iff ν φ).mp hmaj.isWff).2).Derives ψ) :
    Γ.Derives ψ := by
  induction Γ using Ctx.ind with | h _ _ =>
    simp only [lock_mk, ext_mk, derives_mk_iff] at hmaj hmin ⊢; exact .modElim hmaj hmin

end Derives

end Ctx

private def HasAssump (Γ : PreContext M PropVar) (p : M) {n m : M}
    (μ : n ⟶ m) (φ : PreFormula M PropVar) (L : p ⟶ m) : Prop :=
  ∃ (Γ₀ Δ : PreContext M PropVar) (_ : Γ₀.IsCx m) (_ : φ.IsWff n)
    (hΔ : PreContext.IsExt m Δ p), EqCx ((Γ₀.ext μ φ).append Δ) Γ p ∧ Δ.locks hΔ = L

private theorem HasAssump.of_eqCx {Γ₁ Γ₂ : PreContext M PropVar} {p n m : M}
    {μ : n ⟶ m} {φ : PreFormula M PropVar} {L : p ⟶ m}
    (h : HasAssump Γ₁ p μ φ L) (heq : EqCx Γ₁ Γ₂ p) : HasAssump Γ₂ p μ φ L := by
  rcases h with ⟨Γ₀, Δ, hΓ₀, hφ, hΔ, h₁, hL⟩; exact ⟨Γ₀, Δ, hΓ₀, hφ, hΔ, h₁.trans heq, hL⟩

private theorem HasAssump.derives {Γ : PreContext M PropVar} {p m : M}
    {μ L : p ⟶ m} {φ : PreFormula M PropVar}
    (h : HasAssump Γ p μ φ L) (α : μ ⟶ L) : Derives Γ φ p := by
  rcases h with ⟨Γ₀, Δ, hΓ₀, hφ, hΔ, heq, rfl⟩; exact .conv heq (.var hΓ₀ μ hφ hΔ α)

private theorem HasAssump.lock {Γ : PreContext M PropVar} {p q n m : M}
    {μ : n ⟶ m} {φ : PreFormula M PropVar} {L : p ⟶ m}
    (h : HasAssump Γ p μ φ L) (ν : q ⟶ p) : HasAssump (Γ.lock ν) q μ φ (ν ≫ L) := by
  rcases h with ⟨Γ₀, Δ, hΓ₀, hφ, hΔ, heq, rfl⟩
  refine ⟨Γ₀, Δ.lock ν, hΓ₀, hφ, hΔ.lock ν, ?_, PreContext.locks_lock hΔ ν⟩
  rw [PreContext.append_lock]; exact heq.lock ν

private theorem HasAssump.ext {Γ : PreContext M PropVar} {p k n m : M}
    {μ : n ⟶ m} {φ : PreFormula M PropVar} {L : p ⟶ m}
    (h : HasAssump Γ p μ φ L) {ρ : k ⟶ p} {ψ : PreFormula M PropVar} (hψ : ψ.IsWff k) :
    HasAssump (Γ.ext ρ ψ) p μ φ L := by
  rcases h with ⟨Γ₀, Δ, hΓ₀, hφ, hΔ, heq, rfl⟩
  refine ⟨Γ₀, Δ.ext ρ ψ, hΓ₀, hφ, hΔ.ext ρ hψ, ?_, PreContext.locks_ext hΔ ρ hψ⟩
  rw [PreContext.append_ext]; exact heq.ext ρ hψ

private theorem HasAssump.top {Γ : PreContext M PropVar} {n m : M}
    (hΓ : Γ.IsCx m) (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    HasAssump (Γ.ext μ φ) m μ φ (𝟙 m) := by
  refine ⟨Γ, .emp, hΓ, hφ, .emp m, ?_, PreContext.locks_emp m⟩
  rw [PreContext.append_emp]; exact EqCx.refl (hΓ.ext μ hφ)

private def NormHom {r : M} : ∀ {p : M}, NormCtx M PropVar r p →
    ∀ {q : M}, (q ⟶ p) → PreContext M PropVar → Prop
  | _, .base _, _, _, _ => True
  | _, @NormCtx.ext _ _ _ _ m _ _ N μ φ _ ξ, q, ζ, Γ₂ =>
    (∃ L₂ : q ⟶ m, HasAssump Γ₂ q μ φ L₂ ∧ Nonempty ((ζ ≫ ξ) ⟶ L₂)) ∧ NormHom N (ζ ≫ ξ) Γ₂

private theorem normHom_of_eqCx {r p q : M} (N : NormCtx M PropVar r p) (ζ : q ⟶ p)
    {Γ₁ Γ₂ : PreContext M PropVar} (heq : EqCx Γ₁ Γ₂ q) (h : NormHom N ζ Γ₁) :
    NormHom N ζ Γ₂ := by
  induction N generalizing q with
  | base _ => trivial
  | ext _ _ _ _ ξ ih =>
    rcases h with ⟨⟨L₂, hA, hβ⟩, hN⟩; exact ⟨⟨L₂, hA.of_eqCx heq, hβ⟩, ih (ζ ≫ ξ) heq hN⟩

private theorem normHom_mono {r p q : M} (N : NormCtx M PropVar r p)
    {ζ₁ ζ₂ : q ⟶ p} (α : ζ₁ ⟶ ζ₂) {Γ₂ : PreContext M PropVar}
    (h : NormHom N ζ₂ Γ₂) : NormHom N ζ₁ Γ₂ := by
  induction N generalizing q with
  | base _ => trivial
  | ext _ _ _ _ ξ ih =>
    rcases h with ⟨⟨L₂, hA, ⟨β⟩⟩, hN⟩; exact ⟨⟨L₂, hA, ⟨(α ▷ ξ) ≫ β⟩⟩, ih (α ▷ ξ) hN⟩

private def NormSubsumes {r : M} : ∀ {p : M}, NormCtx M PropVar r p →
    ∀ {q : M}, (q ⟶ p) → PreContext M PropVar → Prop
  | _, .base _, _, _, _ => True
  | _, @NormCtx.ext _ _ _ _ _ n _ N μ φ _ ξ, _, ζ, Γ₂ =>
    (∀ (θ : n ⟶ _), Nonempty (μ ⟶ θ ≫ (ζ ≫ ξ)) → Derives (Γ₂.lock θ) φ n) ∧
      NormSubsumes N (ζ ≫ ξ) Γ₂

private theorem normSubsumes_of_normHom {r p q : M} (N : NormCtx M PropVar r p)
    (ζ : q ⟶ p) {Γ₂ : PreContext M PropVar} (h : NormHom N ζ Γ₂) : NormSubsumes N ζ Γ₂ := by
  induction N generalizing q with
  | base _ => trivial
  | ext _ _ _ _ ξ ih =>
    rcases h with ⟨⟨L₂, hA, ⟨β⟩⟩, hN⟩
    exact ⟨fun θ ⟨α⟩ ↦ (hA.lock θ).derives (α ≫ (θ ◁ β)), ih (ζ ≫ ξ) hN⟩

end Rules

/-! ### Structural metatheory and modal cut -/

section Metatheory

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

private theorem Derives.rel_admissible
    (R : ∀ {r p : M}, NormCtx M PropVar r p → PreContext M PropVar → Prop)
    (hvar : ∀ {r n m : M} {Γ₀ Δ Γ₂ : PreContext M PropVar} (hΓ₀ : PreContext.IsExt r Γ₀ m)
      (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) (hΔ : PreContext.IsExt m Δ n),
      (μ ⟶ Δ.locks hΔ) → Γ₂.IsCx n →
      R (((NormCtx.normalize Γ₀ hΓ₀).extTop μ φ hφ).append (NormCtx.normalize Δ hΔ)) Γ₂ →
      Derives Γ₂ φ n)
    (hext : ∀ {r p n : M} {Γ₁ Γ₂ : PreContext M PropVar} (h₁ : PreContext.IsExt r Γ₁ p),
      Γ₂.IsCx p → (μ : n ⟶ p) → {φ : PreFormula M PropVar} → (hφ : φ.IsWff n) →
      R (NormCtx.normalize Γ₁ h₁) Γ₂ →
      R (NormCtx.normalize (Γ₁.ext μ φ) (h₁.ext μ hφ)) (Γ₂.ext μ φ))
    (hlock : ∀ {r p s : M} {Γ₁ Γ₂ : PreContext M PropVar} (h₁ : PreContext.IsExt r Γ₁ p),
      Γ₂.IsCx p → (μ : s ⟶ p) → R (NormCtx.normalize Γ₁ h₁) Γ₂ →
      R (NormCtx.normalize (Γ₁.lock μ) (h₁.lock μ)) (Γ₂.lock μ))
    {Γ₁ : PreContext M PropVar} {C : PreFormula M PropVar} {p : M} (h : Derives Γ₁ C p) :
    ∀ {r : M} (h₁ : PreContext.IsExt r Γ₁ p) {Γ₂ : PreContext M PropVar},
      Γ₂.IsCx p → R (NormCtx.normalize Γ₁ h₁) Γ₂ → Derives Γ₂ C p := by
  induction h with
  | conv heq _ ih =>
    intro r h₁ Γ₂ hΓ₂ hR
    have h₁' := heq.isExt_left_iff.mpr h₁
    rw [← heq.normalize_eq h₁' h₁] at hR; exact ih h₁' hΓ₂ hR
  | @var Γ₀ n m _ μ φ hφ Δ hΔ α =>
    intro r h₁ Γ₂ hΓ₂ hR
    rcases PreContext.IsExt.append_iff.mp h₁ with ⟨m', h₁₀, _⟩
    rcases PreContext.isExt_ext_iff.mp h₁₀ with ⟨rfl, hΓ₀_ext, _⟩
    have hnorm : NormCtx.normalize ((Γ₀.ext μ φ).append Δ) h₁ =
        ((NormCtx.normalize Γ₀ hΓ₀_ext).extTop μ φ hφ).append (NormCtx.normalize Δ hΔ) := by
      rw [← NormCtx.normalize_ext hΓ₀_ext μ hφ]
      exact NormCtx.normalize_append (hΓ₀_ext.ext μ hφ) hΔ
    rw [hnorm] at hR; exact hvar hΓ₀_ext μ hφ hΔ α hΓ₂ hR
  | top _ => intro _ _ _ hΓ₂ _; exact .top hΓ₂
  | botElim _ hφ ih => intro _ h₁ _ hΓ₂ hR; exact .botElim (ih h₁ hΓ₂ hR) hφ
  | conjIntro _ _ ih₁ ih₂ => intro _ h₁ _ hΓ₂ hR; exact .conjIntro (ih₁ h₁ hΓ₂ hR) (ih₂ h₁ hΓ₂ hR)
  | conjElimLeft _ ih => intro _ h₁ _ hΓ₂ hR; exact .conjElimLeft (ih h₁ hΓ₂ hR)
  | conjElimRight _ ih => intro _ h₁ _ hΓ₂ hR; exact .conjElimRight (ih h₁ hΓ₂ hR)
  | disjIntroLeft _ hψ ih => intro _ h₁ _ hΓ₂ hR; exact .disjIntroLeft (ih h₁ hΓ₂ hR) hψ
  | disjIntroRight hφ _ ih => intro _ h₁ _ hΓ₂ hR; exact .disjIntroRight hφ (ih h₁ hΓ₂ hR)
  | disjElim hdisj _ _ ihd ihl ihr =>
    intro _ h₁ _ hΓ₂ hR
    rcases (PreFormula.isWff_disj_iff _ _ _).mp hdisj.isWff with ⟨hφ, hψ⟩
    exact .disjElim (ihd h₁ hΓ₂ hR)
      (ihl (h₁.ext (𝟙 _) hφ) (hΓ₂.ext (𝟙 _) hφ) (hext h₁ hΓ₂ (𝟙 _) hφ hR))
      (ihr (h₁.ext (𝟙 _) hψ) (hΓ₂.ext (𝟙 _) hψ) (hext h₁ hΓ₂ (𝟙 _) hψ hR))
  | @impIntro _ _ _ μ _ _ hbody ih =>
    intro _ h₁ _ hΓ₂ hR
    rcases PreContext.isCx_ext_iff.mp hbody.isCx with ⟨_, _, hφ⟩
    exact .impIntro (ih (h₁.ext μ hφ) (hΓ₂.ext μ hφ) (hext h₁ hΓ₂ μ hφ hR))
  | @impElim _ _ _ μ _ _ _ _ ihimp iharg =>
    intro _ h₁ _ hΓ₂ hR
    exact .impElim (ihimp h₁ hΓ₂ hR) (iharg (h₁.lock μ) (hΓ₂.lock μ) (hlock h₁ hΓ₂ μ hR))
  | @modIntro _ _ _ μ _ _ ih =>
    intro _ h₁ _ hΓ₂ hR
    exact .modIntro (ih (h₁.lock μ) (hΓ₂.lock μ) (hlock h₁ hΓ₂ μ hR))
  | @modElim _ _ _ _ ν μ _ _ hmaj _ ihmaj ihmin =>
    intro _ h₁ _ hΓ₂ hR
    rcases (PreFormula.isWff_mod_iff _ _).mp hmaj.isWff with ⟨_, hφ⟩
    exact .modElim (ihmaj (h₁.lock μ) (hΓ₂.lock μ) (hlock h₁ hΓ₂ μ hR))
      (ihmin (h₁.ext (ν ≫ μ) hφ) (hΓ₂.ext (ν ≫ μ) hφ) (hext h₁ hΓ₂ (ν ≫ μ) hφ hR))

private theorem normHom_lock_left {r p s q : M} (N : NormCtx M PropVar r p)
    (μ : s ⟶ p) (ζ : q ⟶ s) (Γ₂ : PreContext M PropVar) :
    NormHom (N.lock μ) ζ Γ₂ ↔ NormHom N (ζ ≫ μ) Γ₂ := by
  cases N with
  | base _ => rw [NormCtx.lock_base]; rfl
  | ext _ _ _ _ _ => rw [NormCtx.lock_ext]; dsimp [NormHom]; rw [Category.assoc]

private theorem normHom_append {r m p q : M} (N₁ : NormCtx M PropVar r m)
    (N₂ : NormCtx M PropVar m p) (ζ : q ⟶ p) (Γ₂ : PreContext M PropVar) :
    NormHom (N₁.append N₂) ζ Γ₂ ↔ NormHom N₂ ζ Γ₂ ∧ NormHom N₁ (ζ ≫ N₂.locks) Γ₂ := by
  induction N₂ generalizing q with
  | base μ =>
    simp only [NormCtx.append_base, NormCtx.locks_base, normHom_lock_left]
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  | ext _ _ _ _ ξ ih =>
    rw [NormCtx.append_ext, NormCtx.locks_ext]; dsimp [NormHom]
    rw [ih (ζ ≫ ξ), Category.assoc, and_assoc]

private theorem normHom_lock_both {r p s : M} {N : NormCtx M PropVar r p}
    (μ : s ⟶ p) {Γ₂ : PreContext M PropVar} (h : NormHom N (𝟙 p) Γ₂) :
    NormHom (N.lock μ) (𝟙 s) (Γ₂.lock μ) := by
  rw [normHom_lock_left, Category.id_comp]
  have aux : ∀ {p₀ : M} (M₀ : NormCtx M PropVar r p₀) (ζ : p ⟶ p₀),
      NormHom M₀ ζ Γ₂ → NormHom M₀ (μ ≫ ζ) (Γ₂.lock μ) := by
    intro p₀ M₀; induction M₀ with
    | base _ => intro _ _; trivial
    | ext _ _ _ _ ξ ih =>
      intro ζ ⟨⟨L₂, hA, ⟨β⟩⟩, hN⟩
      refine ⟨⟨μ ≫ L₂, hA.lock μ, ⟨eqToHom (Category.assoc μ ζ ξ) ≫ (μ ◁ β)⟩⟩, ?_⟩
      rw [Category.assoc]; exact ih (ζ ≫ ξ) hN
  have h' := aux N (𝟙 p) h; rwa [Category.comp_id] at h'

private theorem normHom_self_aux {r p q : M} (N : NormCtx M PropVar r p)
    {Θ : PreContext M PropVar} (hΘ : PreContext.IsExt p Θ q) :
    NormHom N (Θ.locks hΘ) (N.toPreContext.append Θ) := by
  induction N generalizing Θ with
  | base _ => trivial
  | @ext m n k N₀ μ φ hφ ξ ih =>
    rw [NormCtx.toPreContext_ext]; dsimp [NormHom]
    let empM : PreContext M PropVar := .emp
    have hEmp : PreContext.IsExt m empM m := .emp m
    have hLock : PreContext.IsExt m (empM.lock ξ) k := hEmp.lock ξ
    have hΔ : PreContext.IsExt m ((empM.lock ξ).append Θ) q := hLock.append hΘ
    have hL : ((empM.lock ξ).append Θ).locks hΔ = Θ.locks hΘ ≫ ξ := by
      rw [PreContext.locks_append hLock hΘ, PreContext.locks_lock hEmp ξ,
        PreContext.locks_emp m, Category.comp_id]
    have hEq : EqCx ((N₀.toPreContext.ext μ φ).append ((empM.lock ξ).append Θ))
        (((N₀.toPreContext.ext μ φ).lock ξ).append Θ) q := by
      rw [← PreContext.append_assoc, PreContext.append_lock, PreContext.append_emp]
      exact EqCx.refl (((N₀.isCx_toPreContext.ext μ hφ).lock ξ).append hΘ)
    refine ⟨⟨Θ.locks hΘ ≫ ξ, ⟨N₀.toPreContext, (empM.lock ξ).append Θ,
      N₀.isCx_toPreContext, hφ, hΔ, hEq, hL⟩, ⟨𝟙 _⟩⟩, ?_⟩
    let Θ' := ((empM.ext μ φ).lock ξ).append Θ
    have hExt : PreContext.IsExt m (empM.ext μ φ) m := hEmp.ext μ hφ
    have hExtLock : PreContext.IsExt m ((empM.ext μ φ).lock ξ) k := hExt.lock ξ
    have hΘ' : PreContext.IsExt m Θ' q := hExtLock.append hΘ
    have hL' : Θ'.locks hΘ' = Θ.locks hΘ ≫ ξ := by
      rw [PreContext.locks_append hExtLock hΘ, PreContext.locks_lock hExt ξ,
        PreContext.locks_ext hEmp μ hφ, PreContext.locks_emp m, Category.comp_id]
    have hAssoc : N₀.toPreContext.append Θ' = ((N₀.toPreContext.ext μ φ).lock ξ).append Θ := by
      simp only [Θ', empM, PreContext.append_lock, PreContext.append_ext, PreContext.append_emp,
        ← PreContext.append_assoc]
    rw [← hL', ← hAssoc]; exact ih hΘ'

private theorem normHom_refl {r p : M} {Γ : PreContext M PropVar}
    (hΓ : PreContext.IsExt r Γ p) : NormHom (NormCtx.normalize Γ hΓ) (𝟙 p) Γ := by
  have h₀ := normHom_self_aux (NormCtx.normalize Γ hΓ) (PreContext.IsExt.emp p)
  simp only [PreContext.locks_emp, PreContext.append_emp] at h₀
  exact normHom_of_eqCx _ (𝟙 p) (NormCtx.eqCx_toPreContext_normalize hΓ) h₀

private theorem Derives.of_normHom {Γ₁ : PreContext M PropVar} {C : PreFormula M PropVar}
    {p : M} (h : Derives Γ₁ C p) {r : M} (h₁ : PreContext.IsExt r Γ₁ p)
    {Γ₂ : PreContext M PropVar} (hΓ₂ : Γ₂.IsCx p)
    (hHom : NormHom (NormCtx.normalize Γ₁ h₁) (𝟙 p) Γ₂) : Derives Γ₂ C p := by
  refine Derives.rel_admissible (fun {r₀ p₀} N Δ₂ ↦ NormHom N (𝟙 p₀) Δ₂) ?_ ?_ ?_ h h₁ hΓ₂ hHom
  · intro r₀ n m Γ₀ Δ Δ₂ hΓ₀ μ φ hφ hΔ α _ hR
    rw [normHom_append, NormCtx.locks_normalize, Category.id_comp, NormCtx.extTop_def] at hR
    rcases hR.2.1 with ⟨L₂, hA, ⟨β⟩⟩; rw [Category.comp_id] at β; exact hA.derives (α ≫ β)
  · intro r₀ p₀ n Δ₁ Δ₂ hΔ₁ hΔ₂ μ φ hφ hR
    rw [NormCtx.normalize_ext hΔ₁ μ hφ, NormCtx.extTop_def]; dsimp [NormHom]; rw [Category.id_comp]
    refine ⟨⟨𝟙 p₀, HasAssump.top hΔ₂ μ hφ, ⟨𝟙 (𝟙 p₀)⟩⟩, ?_⟩
    have aux : ∀ {q₀ : M} (M₀ : NormCtx M PropVar r₀ q₀) (ζ : p₀ ⟶ q₀),
        NormHom M₀ ζ Δ₂ → NormHom M₀ ζ (Δ₂.ext μ φ) := by
      intro q₀ M₀; induction M₀ with
      | base _ => intro _ _; trivial
      | ext _ _ _ _ ξ ih =>
        intro ζ ⟨⟨L₂, hA, hβ⟩, hN⟩; exact ⟨⟨L₂, hA.ext hφ, hβ⟩, ih (ζ ≫ ξ) hN⟩
    exact aux _ (𝟙 p₀) hR
  · intro _ _ _ _ _ hΔ₁ _ μ hR
    rw [NormCtx.normalize_lock hΔ₁ μ]; exact normHom_lock_both μ hR

namespace Derives

/-- Admissibility of weakening: inserting a tagged assumption `(μ | φ)` anywhere inside a
well-formed context preserves derivability. -/
theorem weakening {Γ Δ : PreContext M PropVar} {n m p : M} {μ : n ⟶ m}
    {φ C : PreFormula M PropVar} (hCx : ((Γ.ext μ φ).append Δ).IsCx p)
    (h : Derives (Γ.append Δ) C p) : Derives ((Γ.ext μ φ).append Δ) C p := by
  rcases PreContext.isCx_append_iff.mp hCx with ⟨m', hΓext, hΔ⟩
  rcases PreContext.isCx_ext_iff.mp hΓext with ⟨rfl, hΓ, hφ⟩
  rcases PreContext.isCx_iff_exists_isExt.mp hΓ with ⟨r, hrΓ⟩
  have hRefl := normHom_refl ((hrΓ.ext μ hφ).append hΔ)
  rw [NormCtx.normalize_append (hrΓ.ext μ hφ) hΔ, normHom_append,
    NormCtx.normalize_ext hrΓ μ hφ, NormCtx.extTop_def] at hRefl
  have hGoal : NormHom (NormCtx.normalize (Γ.append Δ) (hrΓ.append hΔ)) (𝟙 p)
      ((Γ.ext μ φ).append Δ) := by
    rw [NormCtx.normalize_append hrΓ hΔ, normHom_append]
    have hTail := hRefl.2.2; rw [Category.comp_id] at hTail; exact ⟨hRefl.1, hTail⟩
  exact h.of_normHom (hrΓ.append hΔ) hCx hGoal

/-- Admissibility of exchange: swapping two adjacent tagged assumptions `(μ | φ)` and `(ν | ψ)`
at the same mode preserves derivability. -/
theorem exchange {Γ Δ : PreContext M PropVar} {n₁ n₂ m p : M} {μ : n₁ ⟶ m} {ν : n₂ ⟶ m}
    {φ ψ C : PreFormula M PropVar}
    (h : Derives (((Γ.ext μ φ).ext ν ψ).append Δ) C p) :
    Derives (((Γ.ext ν ψ).ext μ φ).append Δ) C p := by
  rcases PreContext.isCx_append_iff.mp h.isCx with ⟨m', hΓ₂, hΔ⟩
  rcases PreContext.isCx_ext_iff.mp hΓ₂ with ⟨rfl, hΓ₁, hψ⟩
  rcases PreContext.isCx_ext_iff.mp hΓ₁ with ⟨_, hΓ, hφ⟩
  rcases PreContext.isCx_iff_exists_isExt.mp hΓ with ⟨r, hrΓ⟩
  have h₁ := ((hrΓ.ext μ hφ).ext ν hψ).append hΔ
  have h₂ := ((hrΓ.ext ν hψ).ext μ hφ).append hΔ
  have hRefl := normHom_refl h₂
  rw [NormCtx.normalize_append ((hrΓ.ext ν hψ).ext μ hφ) hΔ, normHom_append,
    NormCtx.normalize_ext (hrΓ.ext ν hψ) μ hφ, NormCtx.normalize_ext hrΓ ν hψ,
    NormCtx.extTop_def, NormCtx.extTop_def] at hRefl
  dsimp [NormHom] at hRefl
  have hGoal : NormHom (NormCtx.normalize (((Γ.ext μ φ).ext ν ψ).append Δ) h₁) (𝟙 p)
      (((Γ.ext ν ψ).ext μ φ).append Δ) := by
    rw [NormCtx.normalize_append ((hrΓ.ext μ hφ).ext ν hψ) hΔ, normHom_append,
      NormCtx.normalize_ext (hrΓ.ext μ hφ) ν hψ, NormCtx.normalize_ext hrΓ μ hφ,
      NormCtx.extTop_def, NormCtx.extTop_def]
    dsimp [NormHom]; rw [Category.comp_id, Category.comp_id] at hRefl ⊢
    exact ⟨hRefl.1, hRefl.2.2.1, hRefl.2.1, hRefl.2.2.2⟩
  exact h.of_normHom h₁ h₂.toIsCx hGoal

/-- Admissibility of lock weakening: replacing a lock `🔒_μ` by a weaker lock `🔒_ν` along a
transformation `α : μ ⟶ ν` preserves derivability. -/
theorem lock_weakening {Γ Δ : PreContext M PropVar} {n m p : M} {μ ν : n ⟶ m}
    {φ : PreFormula M PropVar}
    (h : Derives ((Γ.lock μ).append Δ) φ p) (α : μ ⟶ ν) :
    Derives ((Γ.lock ν).append Δ) φ p := by
  rcases PreContext.isCx_append_iff.mp h.isCx with ⟨n', hΓμ, hΔ⟩
  rcases PreContext.isCx_lock_iff.mp hΓμ with ⟨rfl, hΓ⟩
  rcases PreContext.isCx_iff_exists_isExt.mp hΓ with ⟨r, hrΓ⟩
  have h₁ := (hrΓ.lock μ).append hΔ
  have h₂ := (hrΓ.lock ν).append hΔ
  have hRefl := normHom_refl h₂
  rw [NormCtx.normalize_append (hrΓ.lock ν) hΔ, normHom_append,
    NormCtx.normalize_lock hrΓ ν, normHom_lock_left] at hRefl
  have hGoal : NormHom (NormCtx.normalize ((Γ.lock μ).append Δ) h₁) (𝟙 p)
      ((Γ.lock ν).append Δ) := by
    rw [NormCtx.normalize_append (hrΓ.lock μ) hΔ, normHom_append,
      NormCtx.normalize_lock hrΓ μ, normHom_lock_left]
    exact ⟨hRefl.1, normHom_mono _ ((𝟙 p ≫ (NormCtx.normalize Δ hΔ).locks) ◁ α) hRefl.2⟩
  exact h.of_normHom h₁ h₂.toIsCx hGoal

/-- Weakening an empty-context derivation `· ⊢ C @ p` to any well-formed context `Γ ctx @ p`. -/
theorem weaken_emp {Γ : PreContext M PropVar} {C : PreFormula M PropVar} {p : M}
    (hΓ : Γ.IsCx p) (h : Derives .emp C p) : Derives Γ C p := by
  refine h.of_normHom (.emp p) hΓ ?_; rw [NormCtx.normalize_emp]; trivial

/-- Locking the empty context preserves derivability: `·, 🔒_μ ⊢ C @ n ↔ · ⊢ C @ n`. -/
theorem emp_lock_iff {n m : M} (μ : n ⟶ m) {C : PreFormula M PropVar} :
    Derives (PreContext.emp.lock μ) C n ↔ Derives .emp C n := by
  refine ⟨fun h ↦ h.of_normHom ((PreContext.IsExt.emp m).lock μ) .emp ?_,
    weaken_emp (PreContext.IsCx.emp.lock μ)⟩
  rw [NormCtx.normalize_lock (.emp m) μ, NormCtx.normalize_emp, NormCtx.lock_base]; trivial

end Derives

private theorem normSubsumes_lock_left {r p s q : M} (N : NormCtx M PropVar r p)
    (μ : s ⟶ p) (ζ : q ⟶ s) (Γ₂ : PreContext M PropVar) :
    NormSubsumes (N.lock μ) ζ Γ₂ ↔ NormSubsumes N (ζ ≫ μ) Γ₂ := by
  cases N with
  | base _ => rw [NormCtx.lock_base]; rfl
  | ext _ _ _ _ _ => rw [NormCtx.lock_ext]; dsimp [NormSubsumes]; rw [Category.assoc]

private theorem normSubsumes_append {r m p q : M} (N₁ : NormCtx M PropVar r m)
    (N₂ : NormCtx M PropVar m p) (ζ : q ⟶ p) (Γ₂ : PreContext M PropVar) :
    NormSubsumes (N₁.append N₂) ζ Γ₂ ↔
      NormSubsumes N₂ ζ Γ₂ ∧ NormSubsumes N₁ (ζ ≫ N₂.locks) Γ₂ := by
  induction N₂ generalizing q with
  | base μ =>
    simp only [NormCtx.append_base, NormCtx.locks_base, normSubsumes_lock_left]
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  | ext _ _ _ _ ξ ih =>
    rw [NormCtx.append_ext, NormCtx.locks_ext]; dsimp [NormSubsumes]
    rw [ih (ζ ≫ ξ), Category.assoc, and_assoc]

private theorem Derives.of_normSubsumes {Γ₁ : PreContext M PropVar}
    {C : PreFormula M PropVar} {p : M} (h : Derives Γ₁ C p) {r : M}
    (h₁ : PreContext.IsExt r Γ₁ p) {Γ₂ : PreContext M PropVar} (hΓ₂ : Γ₂.IsCx p)
    (hSub : NormSubsumes (NormCtx.normalize Γ₁ h₁) (𝟙 p) Γ₂) : Derives Γ₂ C p := by
  refine Derives.rel_admissible (fun {r₀ p₀} N Δ₂ ↦ NormSubsumes N (𝟙 p₀) Δ₂)
    ?_ ?_ ?_ h h₁ hΓ₂ hSub
  · intro r₀ n m Γ₀ Δ Δ₂ hΓ₀ μ φ hφ hΔ α hΔ₂ hR
    rw [normSubsumes_append, NormCtx.locks_normalize, Category.id_comp, NormCtx.extTop_def] at hR
    have hα : Nonempty (μ ⟶ 𝟙 n ≫ (Δ.locks hΔ ≫ 𝟙 m)) :=
      ⟨α ≫ eqToHom (by simp only [Category.comp_id, Category.id_comp])⟩
    exact Derives.conv (EqCx.lockId hΔ₂) (hR.2.1 (𝟙 n) hα)
  · intro r₀ p₀ n Δ₁ Δ₂ hΔ₁ hΔ₂ μ φ hφ hR
    rw [NormCtx.normalize_ext hΔ₁ μ hφ, NormCtx.extTop_def]; dsimp [NormSubsumes]
    rw [Category.id_comp]
    refine ⟨fun θ ⟨α⟩ ↦ ((HasAssump.top hΔ₂ μ hφ).lock θ).derives α, ?_⟩
    have aux : ∀ {q₀ : M} (M₀ : NormCtx M PropVar r₀ q₀) (ζ : p₀ ⟶ q₀),
        NormSubsumes M₀ ζ Δ₂ → NormSubsumes M₀ ζ (Δ₂.ext μ φ) := by
      intro q₀ M₀; induction M₀ with
      | base _ => intro _ _; trivial
      | @ext m₁ n₁ k₁ M₁ μ₀ φ₀ _ ξ ih =>
        intro ζ ⟨hHead, hTail⟩; refine ⟨fun θ hα ↦ ?_, ih (ζ ≫ ξ) hTail⟩
        let empP : PreContext M PropVar := .emp
        have hEq₁ : (Δ₂.ext μ φ).append (empP.lock θ) = (Δ₂.ext μ φ).lock θ := by
          rw [PreContext.append_lock, PreContext.append_emp]
        have hEq₂ : Δ₂.append (empP.lock θ) = Δ₂.lock θ := by
          rw [PreContext.append_lock, PreContext.append_emp]
        have hWk : ((Δ₂.ext μ φ).append (empP.lock θ)).IsCx n₁ := by
          rw [hEq₁]; exact (hΔ₂.ext μ hφ).lock θ
        have hPrev : Derives (Δ₂.append (empP.lock θ)) φ₀ n₁ := by rw [hEq₂]; exact hHead θ hα
        have hRes := Derives.weakening (Δ := empP.lock θ) hWk hPrev; rwa [hEq₁] at hRes
    exact aux _ (𝟙 p₀) hR
  · intro r₀ p₀ s Δ₁ Δ₂ hΔ₁ hΔ₂ μ hR
    rw [NormCtx.normalize_lock hΔ₁ μ, normSubsumes_lock_left, Category.id_comp]
    have aux : ∀ {q₀ : M} (M₀ : NormCtx M PropVar r₀ q₀) (ζ : p₀ ⟶ q₀),
        NormSubsumes M₀ ζ Δ₂ → NormSubsumes M₀ (μ ≫ ζ) (Δ₂.lock μ) := by
      intro q₀ M₀; induction M₀ with
      | base _ => intro _ _; trivial
      | ext _ μ₀ _ _ ξ ih =>
        intro ζ ⟨hHead, hTail⟩; refine ⟨fun θ ⟨α⟩ ↦ ?_, ?_⟩
        · have hα : Nonempty (μ₀ ⟶ (θ ≫ μ) ≫ (ζ ≫ ξ)) :=
            ⟨α ≫ eqToHom (by simp only [Category.assoc])⟩
          exact Derives.conv (EqCx.lockComp hΔ₂ μ θ).symm (hHead (θ ≫ μ) hα)
        · rw [Category.assoc]; exact ih (ζ ≫ ξ) hTail
    have h' := aux _ (𝟙 p₀) hR; rwa [Category.comp_id] at h'

/-- Strengthening away an assumption at mode `n` when no modality enters `p` from `n`. -/
theorem Derives.strengthen_unreachable {Γ Δ : PreContext M PropVar} {n m p : M} [IsEmpty (n ⟶ p)]
    {μ : n ⟶ m} {φ C : PreFormula M PropVar}
    (h : Derives ((Γ.ext μ φ).append Δ) C p) : Derives (Γ.append Δ) C p := by
  rcases PreContext.isCx_append_iff.mp h.isCx with ⟨m', hΓext, hΔ⟩
  rcases PreContext.isCx_ext_iff.mp hΓext with ⟨rfl, hΓ, hφ⟩
  rcases PreContext.isCx_iff_exists_isExt.mp hΓ with ⟨r, hrΓ⟩
  have hRefl := normHom_refl (hrΓ.append hΔ)
  rw [NormCtx.normalize_append hrΓ hΔ, normHom_append] at hRefl
  refine h.of_normSubsumes ((hrΓ.ext μ hφ).append hΔ) (hrΓ.append hΔ).toIsCx ?_
  rw [NormCtx.normalize_append (hrΓ.ext μ hφ) hΔ, normSubsumes_append,
    NormCtx.normalize_ext hrΓ μ hφ, NormCtx.extTop_def]
  refine ⟨normSubsumes_of_normHom _ _ hRefl.1, ?_⟩
  dsimp [NormSubsumes]; rw [Category.comp_id]
  exact ⟨fun θ _ ↦ isEmptyElim θ, normSubsumes_of_normHom _ _ hRefl.2⟩

/-- Admissibility of modal cut: `Γ, 🔒_μ ⊢ φ @ n` and `Γ, (μ | φ), Δ ⊢ ψ @ b` imply
`Γ, Δ ⊢ ψ @ b`. -/
theorem Derives.cut {Γ Δ : PreContext M PropVar} {n m b : M} {μ : n ⟶ m}
    {φ ψ : PreFormula M PropVar}
    (hφ : Derives (Γ.lock μ) φ n) (hψ : Derives ((Γ.ext μ φ).append Δ) ψ b) :
    Derives (Γ.append Δ) ψ b := by
  rcases PreContext.isCx_append_iff.mp hψ.isCx with ⟨m', hΓext, hΔ⟩
  rcases PreContext.isCx_ext_iff.mp hΓext with ⟨rfl, hΓ, hφWff⟩
  rcases PreContext.isCx_iff_exists_isExt.mp hΓ with ⟨r, hrΓ⟩
  have h₁ := (hrΓ.ext μ hφWff).append hΔ
  have h₂ := hrΓ.append hΔ
  have hRefl := normHom_refl h₂
  rw [NormCtx.normalize_append hrΓ hΔ, normHom_append] at hRefl
  have hSub : NormSubsumes (NormCtx.normalize ((Γ.ext μ φ).append Δ) h₁) (𝟙 b) (Γ.append Δ) := by
    rw [NormCtx.normalize_append (hrΓ.ext μ hφWff) hΔ, normSubsumes_append,
      NormCtx.normalize_ext hrΓ μ hφWff, NormCtx.extTop_def]
    refine ⟨normSubsumes_of_normHom _ _ hRefl.1, ?_⟩
    dsimp [NormSubsumes]; rw [Category.comp_id, NormCtx.locks_normalize, Category.id_comp]
    refine ⟨fun θ ⟨α⟩ ↦ ?_, ?_⟩
    · have hφEmp : Derives ((Γ.lock μ).append .emp) φ n := by rw [PreContext.append_emp]; exact hφ
      have hLW := Derives.lock_weakening (Δ := .emp) hφEmp α; rw [PreContext.append_emp] at hLW
      have hTarget := normHom_lock_both θ (normHom_refl h₂)
      rw [NormCtx.normalize_append hrΓ hΔ, normHom_lock_left, Category.id_comp,
        normHom_append, NormCtx.locks_normalize] at hTarget
      have hFromLock : NormHom (NormCtx.normalize (Γ.lock (θ ≫ Δ.locks hΔ))
          (hrΓ.lock (θ ≫ Δ.locks hΔ))) (𝟙 n) ((Γ.append Δ).lock θ) := by
        rw [NormCtx.normalize_lock hrΓ (θ ≫ Δ.locks hΔ), normHom_lock_left, Category.id_comp]
        exact hTarget.2
      exact hLW.of_normHom (hrΓ.lock (θ ≫ Δ.locks hΔ)) (h₂.toIsCx.lock θ) hFromLock
    · have hΓHom := hRefl.2; rw [NormCtx.locks_normalize, Category.id_comp] at hΓHom
      exact normSubsumes_of_normHom _ _ hΓHom
  exact hψ.of_normSubsumes h₁ h₂.toIsCx hSub

namespace Ctx.Derives

/-- Quotiented admissibility of weakening. -/
theorem weakening {n m p : M} {Γ : Ctx M PropVar m} {μ : n ⟶ m}
    {φ C : PreFormula M PropVar} (hφ : PreFormula.IsWff φ n) {Δ : PreContext M PropVar}
    (hΔ : PreContext.IsExt m Δ p) (h : (Γ.append Δ hΔ).Derives C) :
    ((Γ.ext μ hφ).append Δ hΔ).Derives C := by
  induction Γ using Ctx.ind with
  | h Γ₀ hΓ₀ =>
    simp only [Ctx.ext_mk, Ctx.append_mk, Ctx.derives_mk_iff] at h ⊢
    exact MultimodalLogic.Derives.weakening ((hΓ₀.ext μ hφ).append hΔ) h

/-- Quotiented admissibility of exchange. -/
theorem exchange {n₁ n₂ m p : M} {Γ : Ctx M PropVar m} {μ : n₁ ⟶ m} {ν : n₂ ⟶ m}
    {φ ψ C : PreFormula M PropVar} (hφ : PreFormula.IsWff φ n₁) (hψ : PreFormula.IsWff ψ n₂)
    {Δ : PreContext M PropVar} (hΔ : PreContext.IsExt m Δ p)
    (h : (((Γ.ext μ hφ).ext ν hψ).append Δ hΔ).Derives C) :
    (((Γ.ext ν hψ).ext μ hφ).append Δ hΔ).Derives C := by
  induction Γ using Ctx.ind with
  | h _ _ =>
    simp only [Ctx.ext_mk, Ctx.append_mk, Ctx.derives_mk_iff] at h ⊢
    exact MultimodalLogic.Derives.exchange h

/-- Quotiented admissibility of lock weakening. -/
theorem lock_weakening {n m p : M} {Γ : Ctx M PropVar m} {μ ν : n ⟶ m}
    {φ : PreFormula M PropVar} {Δ : PreContext M PropVar} (hΔ : PreContext.IsExt n Δ p)
    (h : ((Γ.lock μ).append Δ hΔ).Derives φ) (α : μ ⟶ ν) :
    ((Γ.lock ν).append Δ hΔ).Derives φ := by
  induction Γ using Ctx.ind with
  | h _ _ =>
    simp only [Ctx.lock_mk, Ctx.append_mk, Ctx.derives_mk_iff] at h ⊢
    exact MultimodalLogic.Derives.lock_weakening h α

/-- Quotiented admissibility of modal cut. -/
theorem cut {n m b : M} {Γ : Ctx M PropVar m} {μ : n ⟶ m}
    {φ ψ : PreFormula M PropVar} {Δ : PreContext M PropVar} (hΔ : PreContext.IsExt m Δ b)
    (hφ : (Γ.lock μ).Derives φ) (hψ : ((Γ.ext μ hφ.isWff).append Δ hΔ).Derives ψ) :
    (Γ.append Δ hΔ).Derives ψ := by
  induction Γ using Ctx.ind with
  | h _ _ =>
    have hφ' := hφ
    simp only [Ctx.lock_mk, Ctx.ext_mk, Ctx.append_mk, Ctx.derives_mk_iff] at hφ' hψ ⊢
    exact MultimodalLogic.Derives.cut hφ' hψ

end Ctx.Derives

end Metatheory

end MultimodalLogic

end Papers.arxiv_2211_06217

end
