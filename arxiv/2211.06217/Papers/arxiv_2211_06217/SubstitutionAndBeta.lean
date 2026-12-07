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

public import Papers.arxiv_2211_06217.LambdaCalculus

/-!
# Lock Weakening, Modal Substitution, Cut Admissibility, and Beta Equational Theory

Formalization of the partial key-weakening operation `M[Γ; α; Δ]` (`tmKeyOpt`), lock weakening
(`HasType.lockWk`, `tmKey`), modal substitution `N[Γ; M/x]` (`substOpt`), modal cut (`HasType.cut`,
`subst`), the typed equational theory (`EqTm`, `Γ ⊢ M = N : B @ m`) with implicational and modal
`β`-rules, type preservation, and directed `β`-reduction (`BetaStep`, subject reduction) from
Subsection 5.1 of G. A. Kavvos and Daniel Gratzer, *Under Lock and Key: A Proof System for a
Multimodal Logic* (arXiv:2211.06217v2, `smtt.tex` lines 1605–1926: `\label{theorem:lockwk}`,
equational `β`-rules, and operational reductions).

## Main declarations

- **Key weakening**: `MultimodalLogic.tmKeyOpt`, `MultimodalLogic.tmKeyOpt_var_left`,
  `MultimodalLogic.tmKeyOpt_var_right`, `MultimodalLogic.tmKeyOpt_boundVar_iff`, `HasType.lockWk`,
  `MultimodalLogic.tmKey`, `MultimodalLogic.tmKey_spec`, and `MultimodalLogic.tmKey_hasType`.
- **Modal substitution and cut**: `HasType.unfuseLocks`, `MultimodalLogic.substOpt`,
  `HasType.cut`, `HasType.cut_emp`, `MultimodalLogic.subst`, `MultimodalLogic.subst_spec`, and
  `MultimodalLogic.subst_hasType`.
- **Equational theory and reduction**: `MultimodalLogic.EqTm`, `EqTm.betaApp_subst`,
  `EqTm.betaLet_subst`, `EqTm.hasType_left`, `EqTm.hasType_right`, `MultimodalLogic.BetaStep`,
  `BetaStep.toEqTm`, `BetaStep.subject_reduction`, and `MultimodalLogic.modalUnitTerm_beta_var`.

## Formalization Notes

None. Capture avoidance (`smtt.tex` lines 1568–1573) is expressed via `PreTerm.BoundVar`.
-/

public section

namespace Papers.arxiv_2211_06217
universe w v u u' u''
namespace MultimodalLogic
open CategoryTheory Bicategory
section NonStrictDefs
variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'} {TermVar : Type u''}

private def domOf {a b : M} (_ : a ⟶ b) : M := a
private def codOf {a b : M} (_ : a ⟶ b) : M := b

private noncomputable def locksFrom (r : M) :
    TermPreContext M PropVar TermVar → Option (Σ p : M, p ⟶ r)
  | .emp => some ⟨r, 𝟙 r⟩
  | .ext Δ _ μ _ => by
      classical exact match locksFrom r Δ with
        | some ⟨p', L⟩ => if hp : codOf μ = p' then some ⟨codOf μ, hp ▸ L⟩ else none | none => none
  | .lock Δ ξ => by
      classical exact match locksFrom r Δ with
        | some ⟨k', L⟩ =>
          if hk : codOf ξ = k' then some ⟨domOf ξ, ξ ≫ (hk ▸ L : codOf ξ ⟶ r)⟩ else none
        | none => none

private theorem locksFrom_of_isExt {r p : M} {Δ : TermPreContext M PropVar TermVar}
    (h : TermPreContext.IsExt r Δ p) : locksFrom r Δ = some ⟨p, Δ.locks h⟩ := by
  induction h with
  | emp => simp [locksFrom]
  | ext _ _ _ _ ih => simp [locksFrom, codOf, TermPreContext.locks_ext_of, ih]
  | lock _ _ ih => simp [locksFrom, domOf, codOf, TermPreContext.locks_lock_of, ih]

private noncomputable def lookupLocksAfter (m : M) (x : TermVar) :
    TermPreContext M PropVar TermVar → Option (Σ d : M, m ⟶ d)
  | .emp => none
  | .ext Γ y μ _ => by
      classical exact if x = y then
        (if hm : m = codOf μ then some ⟨codOf μ, hm ▸ 𝟙 (codOf μ)⟩ else none)
      else lookupLocksAfter m x Γ
  | .lock Γ ξ => by
      classical exact if hm : m = domOf ξ then match lookupLocksAfter (codOf ξ) x Γ with
        | some ⟨d, L⟩ => some ⟨d, hm ▸ (ξ ≫ L)⟩ | none => none else none

private theorem lookupLocksAfter_of_varIn {Γ : TermPreContext M PropVar TermVar} {m n d : M}
    {x : TermVar} {ρ : n ⟶ d} {C : PreFormula M PropVar} {L : m ⟶ d}
    (h : TermPreContext.VarIn Γ m x ρ C L) : lookupLocksAfter m x Γ = some ⟨d, L⟩ := by
  induction h with
  | here => simp [lookupLocksAfter, codOf]
  | ext _ hne _ _ ih => simp [lookupLocksAfter, hne, ih]
  | lock _ _ ih => simp [lookupLocksAfter, domOf, codOf, ih]

private noncomputable def tmKeyCell (Γ : TermPreContext M PropVar TermVar)
    {n m : M} {μ ν : n ⟶ m} (α : μ ⟶ ν) (Δ : TermPreContext M PropVar TermVar)
    (x : TermVar) {a b : M} {ρ σ' : a ⟶ b} (α' : ρ ⟶ σ') : Option (Σ σ'' : a ⟶ b, ρ ⟶ σ'') := by
  classical exact if Δ.MemVar x then (if ¬ Γ.MemVar x then some ⟨σ', α'⟩ else none)
  else match lookupLocksAfter m x Γ, locksFrom n Δ with
    | some ⟨d, L_Γ'⟩, some ⟨p, L_Δ⟩ =>
      if ha : a = p then if hb : b = d then
        let L₁ : a ⟶ n := ha.symm ▸ L_Δ; let L₂ : m ⟶ b := hb ▸ L_Γ'
        if hσ : σ' = (L₁ ≫ μ) ≫ L₂ then
          some ⟨(L₁ ≫ ν) ≫ L₂, α' ≫ eqToHom hσ ≫ ((L₁ ◁ α) ▷ L₂)⟩
        else none
      else none else none
    | _, _ => none

/-- Partial metatheoretic key-weakening operation `M[Γ; α; Δ]` weakening a `μ`-lock between
disjoint contexts `Γ` and `Δ` along a 2-cell `α : μ ⟶ ν`. -/
noncomputable def tmKeyOpt (Γ : TermPreContext M PropVar TermVar)
    {n m : M} {μ ν : n ⟶ m} (α : μ ⟶ ν) (Δ : TermPreContext M PropVar TermVar) :
    PreTerm M PropVar TermVar → Option (PreTerm M PropVar TermVar)
  | .var x α' => (tmKeyCell Γ α Δ x α').map fun c ↦ .var x c.2
  | .unit => some .unit
  | .absurd A M₀ => (tmKeyOpt Γ α Δ M₀).map (.absurd A)
  | .pair M₁ M₂ => (tmKeyOpt Γ α Δ M₁).bind fun M₁' ↦ (tmKeyOpt Γ α Δ M₂).map (.pair M₁')
  | .fst P => (tmKeyOpt Γ α Δ P).map .fst
  | .snd P => (tmKeyOpt Γ α Δ P).map .snd
  | .lam x ξ A M₀ => (tmKeyOpt Γ α (Δ.ext x ξ A) M₀).map (.lam x ξ A)
  | .app ξ M₁ M₂ => (tmKeyOpt Γ α Δ M₁).bind fun M₁' ↦
      (tmKeyOpt Γ α (Δ.lock ξ) M₂).map (.app ξ M₁')
  | .inl M₀ => (tmKeyOpt Γ α Δ M₀).map .inl
  | .inr M₀ => (tmKeyOpt Γ α Δ M₀).map .inr
  | .case m₀ M₀ x A P y B Q => (tmKeyOpt Γ α Δ M₀).bind fun M₀' ↦
      (tmKeyOpt Γ α (Δ.ext x (𝟙 m₀) A) P).bind fun P' ↦
      (tmKeyOpt Γ α (Δ.ext y (𝟙 m₀) B) Q).map (.case m₀ M₀' x A P' y B)
  | .mod ξ M₀ => (tmKeyOpt Γ α (Δ.lock ξ) M₀).map (.mod ξ)
  | .letMod ρ ξ x A M₀ N₀ => (tmKeyOpt Γ α (Δ.lock ρ) M₀).bind fun M₀' ↦
      (tmKeyOpt Γ α (Δ.ext x (ξ ≫ ρ) A) N₀).map (.letMod ρ ξ x A M₀')

private theorem tmKeyOpt_var_of_mem_right {Γ Δ : TermPreContext M PropVar TermVar}
    {n m a b : M} {μ ν : n ⟶ m} (α : μ ⟶ ν) {x : TermVar} {ρ σ' : a ⟶ b} (α' : ρ ⟶ σ')
    (hxΔ : Δ.MemVar x) (hxΓ : ¬ Γ.MemVar x) :
    tmKeyOpt Γ α Δ (.var x α') = some (.var x α') := by simp [tmKeyOpt, tmKeyCell, hxΔ, hxΓ]

private theorem tmKeyOpt_var_of_varIn_left {Γ Δ : TermPreContext M PropVar TermVar}
    {n m p d : M} {μ ν : n ⟶ m} (α : μ ⟶ ν) {x : TermVar}
    {ρ σ' : p ⟶ d} (α' : ρ ⟶ σ') {C : PreFormula M PropVar} {L_Γ' : m ⟶ d}
    (hxΔ : ¬ Δ.MemVar x) (hV : TermPreContext.VarIn Γ m x ρ C L_Γ')
    (hΔ : TermPreContext.IsExt n Δ p) (hσ : σ' = (Δ.locks hΔ ≫ μ) ≫ L_Γ') :
    tmKeyOpt Γ α Δ (.var x α') =
      some (.var x (α' ≫ eqToHom hσ ≫ ((Δ.locks hΔ ◁ α) ▷ L_Γ'))) := by
  simp [tmKeyOpt, tmKeyCell, hxΔ, lookupLocksAfter_of_varIn hV, locksFrom_of_isExt hΔ, hσ]

section TmKeySimp
variable (Γ : TermPreContext M PropVar TermVar) {n m : M} {μ ν : n ⟶ m} (α : μ ⟶ ν)
  (Δ : TermPreContext M PropVar TermVar)
@[simp] theorem tmKeyOpt_unit : tmKeyOpt Γ α Δ .unit = some .unit := by rfl
@[simp] theorem tmKeyOpt_absurd (A : PreFormula M PropVar) (M₀ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.absurd A M₀) = (tmKeyOpt Γ α Δ M₀).map (.absurd A) := by rfl
@[simp] theorem tmKeyOpt_pair (M₁ M₂ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.pair M₁ M₂) =
      ((tmKeyOpt Γ α Δ M₁).bind fun M₁' ↦ (tmKeyOpt Γ α Δ M₂).map (.pair M₁')) := by rfl
@[simp] theorem tmKeyOpt_fst (P : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.fst P) = (tmKeyOpt Γ α Δ P).map .fst := by rfl
@[simp] theorem tmKeyOpt_snd (P : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.snd P) = (tmKeyOpt Γ α Δ P).map .snd := by rfl
@[simp] theorem tmKeyOpt_lam {q p : M} (x : TermVar) (ξ : q ⟶ p)
    (A : PreFormula M PropVar) (M₀ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.lam x ξ A M₀) = (tmKeyOpt Γ α (Δ.ext x ξ A) M₀).map (.lam x ξ A) := by rfl
@[simp] theorem tmKeyOpt_app {q p : M} (ξ : q ⟶ p) (M₁ M₂ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.app ξ M₁ M₂) = ((tmKeyOpt Γ α Δ M₁).bind fun M₁' ↦
      (tmKeyOpt Γ α (Δ.lock ξ) M₂).map (.app ξ M₁')) := by rfl
@[simp] theorem tmKeyOpt_inl (M₀ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.inl M₀) = (tmKeyOpt Γ α Δ M₀).map .inl := by rfl
@[simp] theorem tmKeyOpt_inr (M₀ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.inr M₀) = (tmKeyOpt Γ α Δ M₀).map .inr := by rfl
@[simp] theorem tmKeyOpt_case (m₀ : M) (M₀ : PreTerm M PropVar TermVar) (x : TermVar)
    (A : PreFormula M PropVar) (P : PreTerm M PropVar TermVar) (y : TermVar)
    (B : PreFormula M PropVar) (Q : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.case m₀ M₀ x A P y B Q) = ((tmKeyOpt Γ α Δ M₀).bind fun M₀' ↦
      (tmKeyOpt Γ α (Δ.ext x (𝟙 m₀) A) P).bind fun P' ↦
      (tmKeyOpt Γ α (Δ.ext y (𝟙 m₀) B) Q).map (.case m₀ M₀' x A P' y B)) := by rfl
@[simp] theorem tmKeyOpt_mod {q p : M} (ξ : q ⟶ p) (M₀ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.mod ξ M₀) = (tmKeyOpt Γ α (Δ.lock ξ) M₀).map (.mod ξ) := by rfl
@[simp] theorem tmKeyOpt_letMod {o q p : M} (ρ : q ⟶ p) (ξ : o ⟶ q) (x : TermVar)
    (A : PreFormula M PropVar) (M₀ N₀ : PreTerm M PropVar TermVar) :
    tmKeyOpt Γ α Δ (.letMod ρ ξ x A M₀ N₀) = ((tmKeyOpt Γ α (Δ.lock ρ) M₀).bind fun M₀' ↦
      (tmKeyOpt Γ α (Δ.ext x (ξ ≫ ρ) A) N₀).map (.letMod ρ ξ x A M₀')) := by rfl
end TmKeySimp

/-- Defining equation of `tmKeyOpt` for a variable declared in `(Γ₀, x : (ρ | A)), Γ'`. -/
theorem tmKeyOpt_var_left {Γ₀ Γ' Δ : TermPreContext M PropVar TermVar} {x : TermVar}
    {p d n m : M} {ρ : p ⟶ d} {A : PreFormula M PropVar} {μ ν : n ⟶ m} (α : μ ⟶ ν)
    (hxΓ' : ¬ Γ'.MemVar x) (hΓ' : TermPreContext.IsExt d Γ' m)
    (hΔ : TermPreContext.IsExt n Δ p) (hxΔ : ¬ Δ.MemVar x)
    (α' : ρ ⟶ (Δ.locks hΔ ≫ μ) ≫ Γ'.locks hΓ') :
    tmKeyOpt ((Γ₀.ext x ρ A).append Γ') α Δ (.var x α') =
      some (.var x (α' ≫ ((Δ.locks hΔ ◁ α) ▷ Γ'.locks hΓ'))) := by
  have hV := TermPreContext.VarIn.of_append_ext hxΓ' hΓ' (Γ₀ := Γ₀) (ρ := ρ) (C := A)
  simpa using tmKeyOpt_var_of_varIn_left α α' hxΔ hV hΔ rfl

/-- Defining equation of `tmKeyOpt` for a variable declared in `(Δ₀, x : (ρ₀ | A)), Δ'`. -/
theorem tmKeyOpt_var_right {Γ Δ₀ Δ' : TermPreContext M PropVar TermVar} {x : TermVar}
    {a b c d n m : M} {ρ₀ : c ⟶ d} {A : PreFormula M PropVar}
    {μ ν : n ⟶ m} (α : μ ⟶ ν) {ρ σ' : a ⟶ b} (α' : ρ ⟶ σ') (hxΓ : ¬ Γ.MemVar x) :
    tmKeyOpt Γ α ((Δ₀.ext x ρ₀ A).append Δ') (.var x α') = some (.var x α') :=
  tmKeyOpt_var_of_mem_right α α' (by simp) hxΓ

/-- Key weakening preserves the set of bound variables of any term. -/
theorem tmKeyOpt_boundVar_iff {Γ Δ : TermPreContext M PropVar TermVar}
    {n m : M} {μ ν : n ⟶ m} {α : μ ⟶ ν} {M₀ M' : PreTerm M PropVar TermVar}
    (h : tmKeyOpt Γ α Δ M₀ = some M') (z : TermVar) :
    M'.BoundVar z ↔ M₀.BoundVar z := by
  induction M₀ generalizing Δ M' with
  | var _ _ => rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; simp
  | unit => simp only [tmKeyOpt_unit, Option.some.injEq] at h; subst h; rfl
  | absurd _ _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | pair _ _ ih₁ ih₂ =>
    simp only [tmKeyOpt_pair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨_, h₁, _, h₂, rfl⟩; simp [ih₁ h₁, ih₂ h₂]
  | fst _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | snd _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | lam _ _ _ _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | app _ _ _ ih₁ ih₂ =>
    simp only [tmKeyOpt_app, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨_, h₁, _, h₂, rfl⟩; simp [ih₁ h₁, ih₂ h₂]
  | inl _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | inr _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | case _ _ _ _ _ _ _ _ ihM ihP ihQ =>
    simp only [tmKeyOpt_case, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨_, h₁, _, hP, _, hQ, rfl⟩; simp [ihM h₁, ihP hP, ihQ hQ]
  | mod _ _ ih => rcases Option.map_eq_some_iff.mp h with ⟨_, h₁, rfl⟩; simp [ih h₁]
  | letMod _ _ _ _ _ _ ihM ihN =>
    simp only [tmKeyOpt_letMod, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨_, h₁, _, h₂, rfl⟩; simp [ihM h₁, ihN h₂]

/-- Partial capture-avoiding modal substitution `N[Γ; M₀/x]` substituting `M₀` for `x` under `Γ`. -/
noncomputable def substOpt (Γ : TermPreContext M PropVar TermVar)
    (M₀ : PreTerm M PropVar TermVar) (x : TermVar) :
    PreTerm M PropVar TermVar → Option (PreTerm M PropVar TermVar)
  | .var y α => by classical exact if y = x then tmKeyOpt Γ α .emp M₀ else some (.var y α)
  | .unit => some .unit
  | .absurd A N₀ => (substOpt Γ M₀ x N₀).map (.absurd A)
  | .pair N₁ N₂ => (substOpt Γ M₀ x N₁).bind fun N₁' ↦ (substOpt Γ M₀ x N₂).map (.pair N₁')
  | .fst P => (substOpt Γ M₀ x P).map .fst
  | .snd P => (substOpt Γ M₀ x P).map .snd
  | .lam y ξ C N₀ => by
      classical exact if y = x then some (.lam y ξ C N₀) else (substOpt Γ M₀ x N₀).map (.lam y ξ C)
  | .app ξ N₁ N₂ => (substOpt Γ M₀ x N₁).bind fun N₁' ↦ (substOpt Γ M₀ x N₂).map (.app ξ N₁')
  | .inl N₀ => (substOpt Γ M₀ x N₀).map .inl
  | .inr N₀ => (substOpt Γ M₀ x N₀).map .inr
  | .case m₀ N₀ y₁ A P y₂ B Q => by
      classical exact (substOpt Γ M₀ x N₀).bind fun N₀' ↦
        (if y₁ = x then some P else substOpt Γ M₀ x P).bind fun P' ↦
        (if y₂ = x then some Q else substOpt Γ M₀ x Q).map (.case m₀ N₀' y₁ A P' y₂ B)
  | .mod ξ N₀ => (substOpt Γ M₀ x N₀).map (.mod ξ)
  | .letMod ρ ξ y C N₁ N₂ => by
      classical exact (substOpt Γ M₀ x N₁).bind fun N₁' ↦
        (if y = x then some N₂ else substOpt Γ M₀ x N₂).map (.letMod ρ ξ y C N₁')

section SubstSimp
variable (Γ : TermPreContext M PropVar TermVar) (M₀ : PreTerm M PropVar TermVar)
@[simp] theorem substOpt_var_same (x : TermVar) {n m : M} {ρ σ : n ⟶ m} (α : ρ ⟶ σ) :
    substOpt Γ M₀ x (.var x α) = tmKeyOpt Γ α .emp M₀ := by simp [substOpt]
@[simp] theorem substOpt_var_ne {y x : TermVar} (h : y ≠ x) {n m : M} {ρ σ : n ⟶ m} (α : ρ ⟶ σ) :
    substOpt Γ M₀ x (.var y α) = some (.var y α) := by simp [substOpt, h]
@[simp] theorem substOpt_unit (x : TermVar) : substOpt Γ M₀ x .unit = some .unit := by rfl
@[simp] theorem substOpt_absurd (x : TermVar) (A : PreFormula M PropVar)
    (N₀ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.absurd A N₀) = (substOpt Γ M₀ x N₀).map (.absurd A) := by rfl
@[simp] theorem substOpt_pair (x : TermVar) (N₁ N₂ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.pair N₁ N₂) =
      ((substOpt Γ M₀ x N₁).bind fun N₁' ↦ (substOpt Γ M₀ x N₂).map (.pair N₁')) := by rfl
@[simp] theorem substOpt_fst (x : TermVar) (P : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.fst P) = (substOpt Γ M₀ x P).map .fst := by rfl
@[simp] theorem substOpt_snd (x : TermVar) (P : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.snd P) = (substOpt Γ M₀ x P).map .snd := by rfl
@[simp] theorem substOpt_lam_ne {y x : TermVar} (h : y ≠ x) {q p : M} (ξ : q ⟶ p)
    (C : PreFormula M PropVar) (N₀ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.lam y ξ C N₀) = (substOpt Γ M₀ x N₀).map (.lam y ξ C) := by simp [substOpt, h]
@[simp] theorem substOpt_app (x : TermVar) {q p : M} (ξ : q ⟶ p)
    (N₁ N₂ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.app ξ N₁ N₂) =
      ((substOpt Γ M₀ x N₁).bind fun N₁' ↦ (substOpt Γ M₀ x N₂).map (.app ξ N₁')) := by rfl
@[simp] theorem substOpt_inl (x : TermVar) (N₀ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.inl N₀) = (substOpt Γ M₀ x N₀).map .inl := by rfl
@[simp] theorem substOpt_inr (x : TermVar) (N₀ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.inr N₀) = (substOpt Γ M₀ x N₀).map .inr := by rfl
@[simp] theorem substOpt_case_ne {y₁ y₂ x : TermVar} (h₁ : y₁ ≠ x) (h₂ : y₂ ≠ x) (m₀ : M)
    (N₀ : PreTerm M PropVar TermVar) (A : PreFormula M PropVar) (P : PreTerm M PropVar TermVar)
    (B : PreFormula M PropVar) (Q : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.case m₀ N₀ y₁ A P y₂ B Q) = ((substOpt Γ M₀ x N₀).bind fun N₀' ↦
      (substOpt Γ M₀ x P).bind fun P' ↦
      (substOpt Γ M₀ x Q).map (.case m₀ N₀' y₁ A P' y₂ B)) := by simp [substOpt, h₁, h₂]
@[simp] theorem substOpt_mod (x : TermVar) {q p : M} (ξ : q ⟶ p)
    (N₀ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.mod ξ N₀) = (substOpt Γ M₀ x N₀).map (.mod ξ) := by rfl
@[simp] theorem substOpt_letMod_ne {y x : TermVar} (h : y ≠ x) {o q p : M}
    (ρ : q ⟶ p) (ξ : o ⟶ q) (C : PreFormula M PropVar) (N₁ N₂ : PreTerm M PropVar TermVar) :
    substOpt Γ M₀ x (.letMod ρ ξ y C N₁ N₂) = ((substOpt Γ M₀ x N₁).bind fun N₁' ↦
      (substOpt Γ M₀ x N₂).map (.letMod ρ ξ y C N₁')) := by simp [substOpt, h]
end SubstSimp

private theorem varIn_of_ext_ne {Γ : TermPreContext M PropVar TermVar} {x y : TermVar}
    {n m b d : M} {μ : n ⟶ m} {A B : PreFormula M PropVar} {ρ : b ⟶ d} {L : m ⟶ d}
    (hne : y ≠ x) (h : TermPreContext.VarIn (Γ.ext x μ A) m y ρ B L) :
    TermPreContext.VarIn Γ m y ρ B L := by
  cases h with | here => exact absurd rfl hne | ext h' _ => exact h'

private theorem eqTermCx_append_ext' {Γ Δ Ξ : TermPreContext M PropVar TermVar} {w : TermVar}
    {q p : M} {ξ : q ⟶ p} {D : PreFormula M PropVar}
    (hEq : EqTermCx (Γ.append Δ) Ξ p) (hCxΞ : (Ξ.ext w ξ D).IsCx p) :
    EqTermCx (Γ.append (Δ.ext w ξ D)) (Ξ.ext w ξ D) p := by
  rcases TermPreContext.isCx_ext_iff.mp hCxΞ with ⟨_, _, hwΞ, hD⟩
  rw [TermPreContext.append_ext]; exact hEq.ext (fun hm ↦ hwΞ ((hEq.memVar_iff w).mp hm)) ξ hD

private theorem eqTermCx_append_lock' {Γ Δ Ξ : TermPreContext M PropVar TermVar}
    {q p : M} (ξ : q ⟶ p) (hEq : EqTermCx (Γ.append Δ) Ξ p) :
    EqTermCx (Γ.append (Δ.lock ξ)) (Ξ.lock ξ) q := by
  rw [TermPreContext.append_lock]; exact hEq.lock ξ

private theorem binder_ne_cut_var {Γ Δ Ξ : TermPreContext M PropVar TermVar} {x w : TermVar}
    {n m q b : M} {μ : n ⟶ m} {ξ : q ⟶ b} {A D : PreFormula M PropVar}
    (hEq : EqTermCx ((Γ.ext x μ A).append Δ) Ξ b) (hCxΞ : (Ξ.ext w ξ D).IsCx b) :
    w ≠ x := by
  rcases TermPreContext.isCx_ext_iff.mp hCxΞ with ⟨_, _, hwΞ, _⟩
  rintro rfl; exact hwΞ ((hEq.memVar_iff w).mp (by simp))

private theorem fresh_sub {M₀ N N₁ : PreTerm M PropVar TermVar}
    {Δ : TermPreContext M PropVar TermVar}
    (hF : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z)
    (hSub : ∀ z, N₁.BoundVar z → N.BoundVar z) :
    ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N₁.BoundVar z :=
  fun z hz ↦ ⟨(hF z hz).1, fun hb ↦ (hF z hz).2 (hSub z hb)⟩

private theorem fresh_ext {M₀ N N₁ : PreTerm M PropVar TermVar}
    {Δ : TermPreContext M PropVar TermVar} {w : TermVar} {q p : M}
    {ξ : q ⟶ p} {D : PreFormula M PropVar}
    (hF : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z)
    (hSub : ∀ z, z = w ∨ N₁.BoundVar z → N.BoundVar z) :
    ∀ z, M₀.BoundVar z → ¬ (Δ.ext w ξ D).MemVar z ∧ ¬ N₁.BoundVar z := fun z hz ↦ by
  have hn := (hF z hz).2; have hnw : z ≠ w := fun hzw ↦ hn (hSub z (Or.inl hzw))
  exact ⟨by simp [(hF z hz).1, hnw], fun hb ↦ hn (hSub z (Or.inr hb))⟩

private theorem preTerm_var_comp_eqToHom {a b : M} {ρ σ₁ σ₂ : a ⟶ b}
    (y : TermVar) (β : ρ ⟶ σ₁) (h : σ₁ = σ₂) :
    (PreTerm.var y (β ≫ eqToHom h) : PreTerm M PropVar TermVar) = .var y β := by cases h; simp

/-- Typed equational theory `EqTm Γ M N B m` (`Γ ⊢ M = N : B @ m`) generated by congruence on
well-typed terms together with the implicational and modal `β`-rules. -/
inductive EqTm :
    TermPreContext M PropVar TermVar → PreTerm M PropVar TermVar →
      PreTerm M PropVar TermVar → PreFormula M PropVar → M → Prop where
  /-- Reflexivity on well-typed terms. -/
  | refl {Γ : TermPreContext M PropVar TermVar} {M₀ : PreTerm M PropVar TermVar}
      {B : PreFormula M PropVar} {m : M} (hM : HasType Γ M₀ B m) : EqTm Γ M₀ M₀ B m
  /-- Symmetry of term equality. -/
  | symm {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ : PreTerm M PropVar TermVar}
      {B : PreFormula M PropVar} {m : M} (h : EqTm Γ M₁ M₂ B m) : EqTm Γ M₂ M₁ B m
  /-- Transitivity of term equality. -/
  | trans {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ M₃ : PreTerm M PropVar TermVar}
      {B : PreFormula M PropVar} {m : M}
      (h₁ : EqTm Γ M₁ M₂ B m) (h₂ : EqTm Γ M₂ M₃ B m) : EqTm Γ M₁ M₃ B m
  /-- Conversion along equal term contexts `Γ₁ = Γ₂ ctx @ m`. -/
  | conv {Γ₁ Γ₂ : TermPreContext M PropVar TermVar} {M₁ M₂ : PreTerm M PropVar TermVar}
      {B : PreFormula M PropVar} {m : M}
      (hEq : EqTermCx Γ₁ Γ₂ m) (h : EqTm Γ₁ M₁ M₂ B m) : EqTm Γ₂ M₁ M₂ B m
  /-- Congruence under `absurd`. -/
  | absurd {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ : PreTerm M PropVar TermVar}
      {A : PreFormula M PropVar} {m : M}
      (hM : EqTm Γ M₁ M₂ .bot m) (hA : A.IsWff m) : EqTm Γ (.absurd A M₁) (.absurd A M₂) A m
  /-- Congruence under product pairing. -/
  | pair {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ N₁ N₂ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M} (hM : EqTm Γ M₁ M₂ A m) (hN : EqTm Γ N₁ N₂ B m) :
      EqTm Γ (.pair M₁ N₁) (.pair M₂ N₂) (.conj A B) m
  /-- Congruence under first projection. -/
  | fst {Γ : TermPreContext M PropVar TermVar} {P₁ P₂ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hP : EqTm Γ P₁ P₂ (.conj A B) m) : EqTm Γ (.fst P₁) (.fst P₂) A m
  /-- Congruence under second projection. -/
  | snd {Γ : TermPreContext M PropVar TermVar} {P₁ P₂ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hP : EqTm Γ P₁ P₂ (.conj A B) m) : EqTm Γ (.snd P₁) (.snd P₂) B m
  /-- Congruence under modal lambda abstraction. -/
  | lam {Γ : TermPreContext M PropVar TermVar} {x : TermVar} {n m : M} (μ : n ⟶ m)
      {A B : PreFormula M PropVar} {M₁ M₂ : PreTerm M PropVar TermVar}
      (hM : EqTm (Γ.ext x μ A) M₁ M₂ B m) : EqTm Γ (.lam x μ A M₁) (.lam x μ A M₂) (.imp μ A B) m
  /-- Congruence under modal application. -/
  | app {Γ : TermPreContext M PropVar TermVar} {n m : M} (μ : n ⟶ m)
      {M₁ M₂ N₁ N₂ : PreTerm M PropVar TermVar} {A B : PreFormula M PropVar}
      (hM : EqTm Γ M₁ M₂ (.imp μ A B) m) (hN : EqTm (Γ.lock μ) N₁ N₂ A n) :
      EqTm Γ (.app μ M₁ N₁) (.app μ M₂ N₂) B m
  /-- Congruence under left sum injection. -/
  | inl {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hM : EqTm Γ M₁ M₂ A m) (hB : B.IsWff m) : EqTm Γ (.inl M₁) (.inl M₂) (.disj A B) m
  /-- Congruence under right sum injection. -/
  | inr {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ : PreTerm M PropVar TermVar}
      {A B : PreFormula M PropVar} {m : M}
      (hM : EqTm Γ M₁ M₂ B m) (hA : A.IsWff m) : EqTm Γ (.inr M₁) (.inr M₂) (.disj A B) m
  /-- Congruence under sum case analysis. -/
  | case {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ P₁ P₂ Q₁ Q₂ : PreTerm M PropVar TermVar}
      {x y : TermVar} {A B C : PreFormula M PropVar} {m : M}
      (hM : EqTm Γ M₁ M₂ (.disj A B) m) (hP : EqTm (Γ.ext x (𝟙 m) A) P₁ P₂ C m)
      (hQ : EqTm (Γ.ext y (𝟙 m) B) Q₁ Q₂ C m) :
      EqTm Γ (.case m M₁ x A P₁ y B Q₁) (.case m M₂ x A P₂ y B Q₂) C m
  /-- Congruence under modal introduction. -/
  | mod {Γ : TermPreContext M PropVar TermVar} {n m : M} (μ : n ⟶ m)
      {M₁ M₂ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar}
      (hM : EqTm (Γ.lock μ) M₁ M₂ A n) : EqTm Γ (.mod μ M₁) (.mod μ M₂) (.mod μ A) m
  /-- Congruence under modal let-elimination. -/
  | letMod {Γ : TermPreContext M PropVar TermVar} {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n)
      {x : TermVar} {A B : PreFormula M PropVar} {M₁ M₂ N₁ N₂ : PreTerm M PropVar TermVar}
      (hM : EqTm (Γ.lock μ) M₁ M₂ (.mod ν A) n) (hN : EqTm (Γ.ext x (ν ≫ μ) A) N₁ N₂ B m) :
      EqTm Γ (.letMod μ ν x A M₁ N₁) (.letMod μ ν x A M₂ N₂) B m
  /-- Implicational `β`-rule: `Γ ⊢ (λ x : (μ | A). M₀)(N₀)_μ = M₀[Γ; N₀/x] : B @ m`. -/
  | betaApp {Γ : TermPreContext M PropVar TermVar} {n m : M} (μ : n ⟶ m) {x : TermVar}
      {A B : PreFormula M PropVar} {M₀ N₀ M' : PreTerm M PropVar TermVar}
      (hM : HasType (Γ.ext x μ A) M₀ B m) (hN : HasType (Γ.lock μ) N₀ A n)
      (hFresh : ∀ z, N₀.BoundVar z → ¬ M₀.BoundVar z) (hSub : substOpt Γ N₀ x M₀ = some M') :
      EqTm Γ (.app μ (.lam x μ A M₀) N₀) M' B m
  /-- Modal `β`-rule: `Γ ⊢ (let_μ mod_ν x_A ← mod_ν(M₀) in N₀) = N₀[Γ; M₀/x] : B @ m`. -/
  | betaLet {Γ : TermPreContext M PropVar TermVar} {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n)
      {x : TermVar} {A B : PreFormula M PropVar} {M₀ N₀ N' : PreTerm M PropVar TermVar}
      (hM : HasType ((Γ.lock μ).lock ν) M₀ A o) (hN : HasType (Γ.ext x (ν ≫ μ) A) N₀ B m)
      (hFresh : ∀ z, M₀.BoundVar z → ¬ N₀.BoundVar z) (hSub : substOpt Γ M₀ x N₀ = some N') :
      EqTm Γ (.letMod μ ν x A (.mod ν M₀) N₀) N' B m

/-- Directed single-step `β`-reduction relation oriented from redexes to contracta. -/
inductive BetaStep (Γ : TermPreContext M PropVar TermVar) :
    PreTerm M PropVar TermVar → PreTerm M PropVar TermVar → PreFormula M PropVar → M → Prop where
  /-- Implicational `β`-contraction `(λ x : (μ | A). M₀)(N₀)_μ ↦ M'`. -/
  | betaApp {n m : M} (μ : n ⟶ m) {x : TermVar}
      {A B : PreFormula M PropVar} {M₀ N₀ M' : PreTerm M PropVar TermVar}
      (hM : HasType (Γ.ext x μ A) M₀ B m) (hN : HasType (Γ.lock μ) N₀ A n)
      (hFresh : ∀ z, N₀.BoundVar z → ¬ M₀.BoundVar z) (hSub : substOpt Γ N₀ x M₀ = some M') :
      BetaStep Γ (.app μ (.lam x μ A M₀) N₀) M' B m
  /-- Modal `β`-contraction `(let_μ mod_ν x_A ← mod_ν(M₀) in N₀) ↦ N'`. -/
  | betaLet {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n)
      {x : TermVar} {A B : PreFormula M PropVar} {M₀ N₀ N' : PreTerm M PropVar TermVar}
      (hM : HasType ((Γ.lock μ).lock ν) M₀ A o) (hN : HasType (Γ.ext x (ν ≫ μ) A) N₀ B m)
      (hFresh : ∀ z, M₀.BoundVar z → ¬ N₀.BoundVar z) (hSub : substOpt Γ M₀ x N₀ = some N') :
      BetaStep Γ (.letMod μ ν x A (.mod ν M₀) N₀) N' B m

/-- Every directed `β`-reduction step is sound in the equational theory `EqTm`. -/
theorem BetaStep.toEqTm {Γ : TermPreContext M PropVar TermVar}
    {M₁ M₂ : PreTerm M PropVar TermVar} {B : PreFormula M PropVar} {m : M}
    (h : BetaStep Γ M₁ M₂ B m) : EqTm Γ M₁ M₂ B m := by
  cases h with
  | betaApp μ hM hN hFresh hSub => exact .betaApp μ hM hN hFresh hSub
  | betaLet μ ν hM hN hFresh hSub => exact .betaLet μ ν hM hN hFresh hSub

end NonStrictDefs

section StrictTheorems

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M]
  {PropVar : Type u'} {TermVar : Type u''}

private theorem lockWk_aux {Ξ : TermPreContext M PropVar TermVar}
    {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar} {p : M} (hM : HasType Ξ M₀ A p)
    {Γ Δ : TermPreContext M PropVar TermVar} {n m : M} {μ ν : n ⟶ m} (α : μ ⟶ ν)
    (hEq : EqTermCx ((Γ.lock μ).append Δ) Ξ p) :
    ∃ M', tmKeyOpt Γ α Δ M₀ = some M' ∧ HasType ((Γ.lock ν).append Δ) M' A p := by
  induction hM generalizing Δ with
  | conv hEq' _ ih => exact ih (hEq.trans hEq'.symm)
  | @var Γ₀ Δ₀ x _ _ _ _ ρ A₀ _ hΔ₀ hdisj₀ α' =>
    rcases TermPreContext.isCx_append_iff.mp hEq.left_isCx with ⟨hdisj, n', hΓlock, hΔ⟩
    rcases TermPreContext.isCx_lock_iff.mp hΓlock with ⟨rfl, hΓ⟩
    have hCx_new := (hΓ.lock ν).append hΔ (by simpa using hdisj)
    have hxΔ₀ := hdisj₀.not_mem_right ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))
    have hV := hEq.symm.varIn_iff.mp (TermPreContext.VarIn.of_append_ext hxΔ₀ hΔ₀)
    rcases (TermPreContext.varIn_append_iff hΔ).mp hV with hVΔ | ⟨hxΔ, _, hVlock, hL⟩
    · have hxΓ : ¬ Γ.MemVar x := fun hm ↦
        hdisj.not_mem_right ((TermPreContext.memVar_lock_iff _ _ _).mpr hm) hVΔ.memVar
      exact ⟨.var x α', tmKeyOpt_var_of_mem_right α α' hVΔ.memVar hxΓ,
        .of_varIn hCx_new ((TermPreContext.varIn_append_iff hΔ).mpr (Or.inl hVΔ)) α'⟩
    · cases hVlock with
      | lock hVΓ _ =>
        have hσ : Δ₀.locks hΔ₀ = (Δ.locks hΔ ≫ μ) ≫ _ := hL.trans (Category.assoc _ _ _).symm
        have hV_new := (TermPreContext.varIn_append_iff hΔ).mpr
          (Or.inr ⟨hxΔ, ν ≫ _, hVΓ.lock ν, Category.assoc (Δ.locks hΔ) ν _⟩)
        exact ⟨.var x (α' ≫ eqToHom hσ ≫ ((Δ.locks hΔ ◁ α) ▷ _)),
          tmKeyOpt_var_of_varIn_left α α' hxΔ hVΓ hΔ hσ, .of_varIn hCx_new hV_new _⟩
  | unit _ =>
    rcases TermPreContext.isCx_append_iff.mp hEq.left_isCx with ⟨hdisj, n', hΓlock, hΔ⟩
    rcases TermPreContext.isCx_lock_iff.mp hΓlock with ⟨rfl, hΓ⟩
    exact ⟨.unit, rfl, .unit ((hΓ.lock ν).append hΔ (by simpa using hdisj))⟩
  | absurd _ hA ih =>
    rcases ih hEq with ⟨M', hK, hT⟩; exact ⟨.absurd _ M', by simp [hK], .absurd hT hA⟩
  | pair _ _ ih₁ ih₂ =>
    rcases ih₁ hEq with ⟨M₁', hK₁, hT₁⟩; rcases ih₂ hEq with ⟨M₂', hK₂, hT₂⟩
    exact ⟨.pair M₁' M₂', by simp [hK₁, hK₂], .pair hT₁ hT₂⟩
  | fst _ ih => rcases ih hEq with ⟨P', hK, hT⟩; exact ⟨.fst P', by simp [hK], .fst hT⟩
  | snd _ ih => rcases ih hEq with ⟨P', hK, hT⟩; exact ⟨.snd P', by simp [hK], .snd hT⟩
  | lam ξ hBody ih =>
    rcases ih (eqTermCx_append_ext' hEq hBody.isCx) with ⟨M₁', hK, hT⟩
    rw [TermPreContext.append_ext] at hT; exact ⟨.lam _ ξ _ M₁', by simp [hK], .lam ξ hT⟩
  | app ξ _ _ ihM ihN =>
    rcases ihM hEq with ⟨M₁', hKM, hTM⟩
    rcases ihN (eqTermCx_append_lock' ξ hEq) with ⟨N₁', hKN, hTN⟩
    rw [TermPreContext.append_lock] at hTN
    exact ⟨.app ξ M₁' N₁', by simp [hKM, hKN], .app ξ hTM hTN⟩
  | inl _ hB ih => rcases ih hEq with ⟨M₁', hK, hT⟩; exact ⟨.inl M₁', by simp [hK], .inl hT hB⟩
  | inr _ hA ih => rcases ih hEq with ⟨M₁', hK, hT⟩; exact ⟨.inr M₁', by simp [hK], .inr hT hA⟩
  | case _ hP hQ ihM ihP ihQ =>
    rcases ihM hEq with ⟨M₁', hKM, hTM⟩
    rcases ihP (eqTermCx_append_ext' hEq hP.isCx) with ⟨P', hKP, hTP⟩
    rcases ihQ (eqTermCx_append_ext' hEq hQ.isCx) with ⟨Q', hKQ, hTQ⟩
    rw [TermPreContext.append_ext] at hTP hTQ
    exact ⟨.case _ M₁' _ _ P' _ _ Q', by simp [hKM, hKP, hKQ], .case hTM hTP hTQ⟩
  | mod ξ _ ih =>
    rcases ih (eqTermCx_append_lock' ξ hEq) with ⟨M₁', hK, hT⟩
    rw [TermPreContext.append_lock] at hT; exact ⟨.mod ξ M₁', by simp [hK], .mod ξ hT⟩
  | letMod ρ ξ _ hN ihM ihN =>
    rcases ihM (eqTermCx_append_lock' ρ hEq) with ⟨M₁', hKM, hTM⟩
    rcases ihN (eqTermCx_append_ext' hEq hN.isCx) with ⟨N₁', hKN, hTN⟩
    rw [TermPreContext.append_lock] at hTM; rw [TermPreContext.append_ext] at hTN
    exact ⟨.letMod ρ ξ _ _ M₁' N₁', by simp [hKM, hKN], .letMod ρ ξ hTM hTN⟩

section LockWkAPI
variable {Γ Δ : TermPreContext M PropVar TermVar} {n m p : M} {μ ν : n ⟶ m}
  {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar}
/-- Well-definedness and admissibility of lock weakening (`LockWk`) along `α : μ ⟶ ν`. -/
theorem HasType.lockWk (hM : HasType ((Γ.lock μ).append Δ) M₀ A p) (α : μ ⟶ ν) :
    ∃ M', tmKeyOpt Γ α Δ M₀ = some M' ∧ HasType ((Γ.lock ν).append Δ) M' A p :=
  lockWk_aux hM α (.refl hM.isCx)
/-- Total key-weakened term extracted from `HasType ((Γ.lock μ).append Δ) M₀ A p`. -/
noncomputable def tmKey (hM : HasType ((Γ.lock μ).append Δ) M₀ A p) (α : μ ⟶ ν) :
    PreTerm M PropVar TermVar := (hM.lockWk α).choose
theorem tmKey_spec (hM : HasType ((Γ.lock μ).append Δ) M₀ A p) (α : μ ⟶ ν) :
    tmKeyOpt Γ α Δ M₀ = some (tmKey hM α) := (hM.lockWk α).choose_spec.1
/-- Typing rule for `tmKey`: `(Γ, 🔒_ν), Δ ⊢ tmKey hM α : A @ p`. -/
theorem tmKey_hasType (hM : HasType ((Γ.lock μ).append Δ) M₀ A p) (α : μ ⟶ ν) :
    HasType ((Γ.lock ν).append Δ) (tmKey hM α) A p := (hM.lockWk α).choose_spec.2
end LockWkAPI

private theorem unfuseLocks_aux {Γ Δ : TermPreContext M PropVar TermVar} {m p q : M}
    (hΓ : Γ.IsCx m) (hΔ : TermPreContext.IsExt m Δ p) (hdisj : Γ.DisjointVars Δ)
    (ζ : q ⟶ p) {M' : PreTerm M PropVar TermVar} {A : PreFormula M PropVar}
    (hFresh : ∀ z, M'.BoundVar z → ¬ Δ.MemVar z)
    (hM : HasType (Γ.lock (ζ ≫ Δ.locks hΔ)) M' A q) :
    HasType ((Γ.append Δ).lock ζ) M' A q := by
  induction Δ generalizing p q with
  | emp =>
    cases TermPreContext.isExt_emp_iff.mp hΔ
    rw [TermPreContext.locks_emp, Category.comp_id] at hM
    rw [TermPreContext.append_emp]; exact hM
  | ext Δ' w ξ C ih =>
    rcases TermPreContext.isExt_ext_iff.mp hΔ with ⟨rfl, hΔ', _, _⟩
    rw [TermPreContext.locks_ext_of] at hM
    rcases (TermPreContext.disjointVars_ext_right_iff _ _ _ _ _).mp hdisj with ⟨_, hdisj'⟩
    have hIH : HasType ((Γ.append Δ').append (TermPreContext.emp.lock ζ)) M' A q := by
      simpa using ih hΔ' hdisj' ζ (fun z hz hm ↦ hFresh z hz (by simp [hm])) hM
    have hCx' : (((Γ.append Δ').ext w ξ C).append (TermPreContext.emp.lock ζ)).IsCx q := by
      simpa using (hΓ.append hΔ hdisj).lock ζ
    simpa using hIH.varWk hCx' (fun hbw ↦ hFresh w hbw (by simp))
  | lock Δ' ξ ih =>
    rcases TermPreContext.isExt_lock_iff.mp hΔ with ⟨rfl, hΔ'⟩
    rw [TermPreContext.locks_lock_of, ← Category.assoc] at hM
    have hdisj' := (TermPreContext.disjointVars_lock_right_iff _ _ _).mp hdisj
    rw [TermPreContext.append_lock]
    exact .conv (EqTermCx.lockComp (hΓ.append hΔ' hdisj') ξ ζ).symm
      (ih hΔ' hdisj' (ζ ≫ ξ) (fun z hz hm ↦ hFresh z hz (by simp [hm])) hM)

/-- Unfusing a composite lock `Γ, 🔒_{locks(Δ)}` into `Γ, Δ` via lock equations and `VarWk`. -/
theorem HasType.unfuseLocks {Γ Δ : TermPreContext M PropVar TermVar} {m p : M}
    {M' : PreTerm M PropVar TermVar} {A : PreFormula M PropVar}
    {hΔ : TermPreContext.IsExt m Δ p} (hM : HasType (Γ.lock (Δ.locks hΔ)) M' A p)
    (hΓ : Γ.IsCx m) (hdisj : Γ.DisjointVars Δ)
    (hFresh : ∀ z, M'.BoundVar z → ¬ Δ.MemVar z) :
    HasType (Γ.append Δ) M' A p := by
  have hM₁ : HasType (Γ.lock (𝟙 p ≫ Δ.locks hΔ)) M' A p := by rw [Category.id_comp]; exact hM
  exact .conv (EqTermCx.lockId (hΓ.append hΔ hdisj))
    (unfuseLocks_aux hΓ hΔ hdisj (𝟙 p) hFresh hM₁)

private theorem cut_aux {n m b : M} {Γ : TermPreContext M PropVar TermVar}
    {μ : n ⟶ m} {M₀ : PreTerm M PropVar TermVar} {A : PreFormula M PropVar}
    (hM : HasType (Γ.lock μ) M₀ A n)
    {Ξ : TermPreContext M PropVar TermVar} {N : PreTerm M PropVar TermVar}
    {B : PreFormula M PropVar} (hN : HasType Ξ N B b)
    {x : TermVar} {Δ : TermPreContext M PropVar TermVar}
    (hEq : EqTermCx ((Γ.ext x μ A).append Δ) Ξ b)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z) :
    ∃ N', substOpt Γ M₀ x N = some N' ∧ HasType (Γ.append Δ) N' B b := by
  induction hN generalizing Δ with
  | conv hEq' _ ih => exact ih (hEq.trans hEq'.symm) hFresh
  | @var Γ₀ Δ₀ y n₀ _ _ _ ρ B₀ _ hΔ₀ hdisj₀ α =>
    rcases TermPreContext.isCx_append_iff.mp hEq.left_isCx with ⟨hdisj_ext, m', hΓext, hΔ⟩
    rcases TermPreContext.isCx_ext_iff.mp hΓext with ⟨rfl, hΓ, _, _⟩
    rcases (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mp hdisj_ext with ⟨hxΔ, hdisj⟩
    have hyΔ₀ := hdisj₀.not_mem_right ((TermPreContext.memVar_ext_iff _ _ _ _ _).mpr (Or.inl rfl))
    have hV := hEq.symm.varIn_iff.mp (TermPreContext.VarIn.of_append_ext hyΔ₀ hΔ₀)
    classical
    by_cases hyx : y = x
    · subst hyx
      rcases (TermPreContext.varIn_append_iff hΔ).mp hV with hVΔ | ⟨_, L_Γ, hVΓ, hL⟩
      · exact absurd hVΔ.memVar hxΔ
      · injection hVΓ.unique (.here _ _) with hb h₁'; subst hb
        injection h₁' with hd h₂'; subst hd
        injection h₂' with hρ h₃'; injection h₃' with hB hL₀; subst hρ hB hL₀
        have hM_emp : HasType ((Γ.lock ρ).append .emp) M₀ B₀ n₀ := by simpa using hM
        rcases hM_emp.lockWk α with ⟨M', hKey, hM'_ty⟩
        rw [TermPreContext.append_emp, hL.trans (Category.comp_id _)] at hM'_ty
        exact ⟨M', by simp [hKey], hM'_ty.unfuseLocks hΓ hdisj
          (fun z hz ↦ (hFresh z ((tmKeyOpt_boundVar_iff hKey z).mp hz)).1)⟩
    · rcases (TermPreContext.varIn_append_iff hΔ).mp hV with hVΔ | ⟨hyΔ, L_Γ, hVΓext, hL⟩
      · have hV' := (TermPreContext.varIn_append_iff (Γ := Γ) hΔ).mpr (Or.inl hVΔ)
        exact ⟨.var y α, substOpt_var_ne Γ M₀ hyx α, .of_varIn (hΓ.append hΔ hdisj) hV' α⟩
      · exact ⟨.var y α, substOpt_var_ne Γ M₀ hyx α,
          .of_varIn (hΓ.append hΔ hdisj) ((TermPreContext.varIn_append_iff hΔ).mpr
            (Or.inr ⟨hyΔ, L_Γ, varIn_of_ext_ne hyx hVΓext, hL⟩)) α⟩
  | unit _ =>
    rcases TermPreContext.isCx_append_iff.mp hEq.left_isCx with ⟨hdisj_ext, m', hΓext, hΔ⟩
    rcases TermPreContext.isCx_ext_iff.mp hΓext with ⟨rfl, hΓ, _, _⟩
    rcases (TermPreContext.disjointVars_ext_left_iff _ _ _ _ _).mp hdisj_ext with ⟨_, hdisj⟩
    exact ⟨.unit, rfl, .unit (hΓ.append hΔ hdisj)⟩
  | absurd _ hB ih =>
    rcases ih hEq (fresh_sub hFresh (by simp)) with ⟨N', hS, hT⟩
    exact ⟨.absurd _ N', by simp [hS], .absurd hT hB⟩
  | pair _ _ ih₁ ih₂ =>
    rcases ih₁ hEq (fresh_sub hFresh (by simp +contextual)) with ⟨N₁', hS₁, hT₁⟩
    rcases ih₂ hEq (fresh_sub hFresh (by simp +contextual)) with ⟨N₂', hS₂, hT₂⟩
    exact ⟨.pair N₁' N₂', by simp [hS₁, hS₂], .pair hT₁ hT₂⟩
  | fst _ ih =>
    rcases ih hEq (fresh_sub hFresh (by simp)) with ⟨P', hS, hT⟩
    exact ⟨.fst P', by simp [hS], .fst hT⟩
  | snd _ ih =>
    rcases ih hEq (fresh_sub hFresh (by simp)) with ⟨P', hS, hT⟩
    exact ⟨.snd P', by simp [hS], .snd hT⟩
  | lam ξ hBody ih =>
    have hyx := binder_ne_cut_var hEq hBody.isCx
    rcases ih (eqTermCx_append_ext' hEq hBody.isCx)
      (fresh_ext hFresh (by simp)) with ⟨N₁', hS, hT⟩
    rw [TermPreContext.append_ext] at hT; exact ⟨.lam _ ξ _ N₁', by simp [hyx, hS], .lam ξ hT⟩
  | app ξ _ _ ih₁ ih₂ =>
    rcases ih₁ hEq (fresh_sub hFresh (by simp +contextual)) with ⟨N₁', hS₁, hT₁⟩
    rcases ih₂ (eqTermCx_append_lock' ξ hEq) (fun z hz ↦ ⟨by simpa using (hFresh z hz).1,
      fun hb ↦ (hFresh z hz).2 (by simp [hb])⟩) with ⟨N₂', hS₂, hT₂⟩
    rw [TermPreContext.append_lock] at hT₂
    exact ⟨.app ξ N₁' N₂', by simp [hS₁, hS₂], .app ξ hT₁ hT₂⟩
  | inl _ hB ih =>
    rcases ih hEq (fresh_sub hFresh (by simp)) with ⟨N', hS, hT⟩
    exact ⟨.inl N', by simp [hS], .inl hT hB⟩
  | inr _ hA ih =>
    rcases ih hEq (fresh_sub hFresh (by simp)) with ⟨N', hS, hT⟩
    exact ⟨.inr N', by simp [hS], .inr hT hA⟩
  | case _ hP hQ ihM ihP ihQ =>
    have hy₁x := binder_ne_cut_var hEq hP.isCx; have hy₂x := binder_ne_cut_var hEq hQ.isCx
    rcases ihM hEq (fresh_sub hFresh (by simp +contextual)) with ⟨N₀', hSN, hTN⟩
    rcases ihP (eqTermCx_append_ext' hEq hP.isCx)
      (fresh_ext hFresh (fun _ h ↦ by simp at h ⊢; tauto)) with ⟨P', hSP, hTP⟩
    rcases ihQ (eqTermCx_append_ext' hEq hQ.isCx)
      (fresh_ext hFresh (fun _ h ↦ by simp at h ⊢; tauto)) with ⟨Q', hSQ, hTQ⟩
    rw [TermPreContext.append_ext] at hTP hTQ
    exact ⟨.case _ N₀' _ _ P' _ _ Q', by simp [hy₁x, hy₂x, hSN, hSP, hSQ], .case hTN hTP hTQ⟩
  | mod ξ _ ih =>
    rcases ih (eqTermCx_append_lock' ξ hEq) (fun z hz ↦
      ⟨by simpa using (hFresh z hz).1, by simpa using (hFresh z hz).2⟩) with ⟨N', hS, hT⟩
    rw [TermPreContext.append_lock] at hT; exact ⟨.mod ξ N', by simp [hS], .mod ξ hT⟩
  | letMod ρ ξ _ hN₂ ih₁ ih₂ =>
    have hyx := binder_ne_cut_var hEq hN₂.isCx
    rcases ih₁ (eqTermCx_append_lock' ρ hEq) (fun z hz ↦ ⟨by simpa using (hFresh z hz).1,
      fun hb ↦ (hFresh z hz).2 (by simp [hb])⟩) with ⟨N₁', hS₁, hT₁⟩
    rcases ih₂ (eqTermCx_append_ext' hEq hN₂.isCx)
      (fresh_ext hFresh (fun _ h ↦ by simp at h ⊢; tauto)) with ⟨N₂', hS₂, hT₂⟩
    rw [TermPreContext.append_lock] at hT₁; rw [TermPreContext.append_ext] at hT₂
    exact ⟨.letMod ρ ξ _ _ N₁' N₂', by simp [hyx, hS₁, hS₂], .letMod ρ ξ hT₁ hT₂⟩

section CutAPI
variable {n m b : M} {Γ Δ : TermPreContext M PropVar TermVar} {x : TermVar}
  {μ : n ⟶ m} {M₀ N : PreTerm M PropVar TermVar} {A B : PreFormula M PropVar}
/-- Admissibility of modal cut (`Cut`) under Barendregt capture avoidance. -/
theorem HasType.cut (hM : HasType (Γ.lock μ) M₀ A n)
    (hN : HasType ((Γ.ext x μ A).append Δ) N B b)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z) :
    ∃ N', substOpt Γ M₀ x N = some N' ∧ HasType (Γ.append Δ) N' B b :=
  cut_aux hM hN (.refl hN.isCx) hFresh
/-- Total substituted term extracted from well-typed cut premises. -/
noncomputable def subst (hM : HasType (Γ.lock μ) M₀ A n)
    (hN : HasType ((Γ.ext x μ A).append Δ) N B b)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z) :
    PreTerm M PropVar TermVar := (hM.cut hN hFresh).choose
theorem subst_spec (hM : HasType (Γ.lock μ) M₀ A n)
    (hN : HasType ((Γ.ext x μ A).append Δ) N B b)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z) :
    substOpt Γ M₀ x N = some (subst hM hN hFresh) := (hM.cut hN hFresh).choose_spec.1
/-- Typing rule for `subst`: `Γ, Δ ⊢ subst hM hN hFresh : B @ b`. -/
theorem subst_hasType (hM : HasType (Γ.lock μ) M₀ A n)
    (hN : HasType ((Γ.ext x μ A).append Δ) N B b)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ Δ.MemVar z ∧ ¬ N.BoundVar z) :
    HasType (Γ.append Δ) (subst hM hN hFresh) B b := (hM.cut hN hFresh).choose_spec.2
end CutAPI
/-- Specialization of `HasType.cut` to an empty suffix `Δ = ·`. -/
theorem HasType.cut_emp {n m : M} {Γ : TermPreContext M PropVar TermVar} {x : TermVar}
    {μ : n ⟶ m} {M₀ N : PreTerm M PropVar TermVar} {A B : PreFormula M PropVar}
    (hM : HasType (Γ.lock μ) M₀ A n) (hN : HasType (Γ.ext x μ A) N B m)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ N.BoundVar z) :
    ∃ N', substOpt Γ M₀ x N = some N' ∧ HasType Γ N' B m := by
  have hN' : HasType ((Γ.ext x μ A).append .emp) N B m := by simpa using hN
  rcases hM.cut hN' (fun z hz ↦ ⟨TermPreContext.memVar_emp z, hFresh z hz⟩) with ⟨N', hS, hT⟩
  rw [TermPreContext.append_emp] at hT; exact ⟨N', hS, hT⟩
section EqTmPreservation
variable {Γ : TermPreContext M PropVar TermVar} {M₁ M₂ : PreTerm M PropVar TermVar}
  {B : PreFormula M PropVar} {m : M}
private theorem EqTm.hasType_both (h : EqTm Γ M₁ M₂ B m) :
    HasType Γ M₁ B m ∧ HasType Γ M₂ B m := by
  induction h with
  | refl hM => exact ⟨hM, hM⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | conv hEq _ ih => exact ⟨.conv hEq ih.1, .conv hEq ih.2⟩
  | absurd _ hA ih => exact ⟨.absurd ih.1 hA, .absurd ih.2 hA⟩
  | pair _ _ ihM ihN => exact ⟨.pair ihM.1 ihN.1, .pair ihM.2 ihN.2⟩
  | fst _ ih => exact ⟨.fst ih.1, .fst ih.2⟩
  | snd _ ih => exact ⟨.snd ih.1, .snd ih.2⟩
  | lam μ _ ih => exact ⟨.lam μ ih.1, .lam μ ih.2⟩
  | app μ _ _ ihM ihN => exact ⟨.app μ ihM.1 ihN.1, .app μ ihM.2 ihN.2⟩
  | inl _ hB ih => exact ⟨.inl ih.1 hB, .inl ih.2 hB⟩
  | inr _ hA ih => exact ⟨.inr ih.1 hA, .inr ih.2 hA⟩
  | case _ _ _ ihM ihP ihQ => exact ⟨.case ihM.1 ihP.1 ihQ.1, .case ihM.2 ihP.2 ihQ.2⟩
  | mod μ _ ih => exact ⟨.mod μ ih.1, .mod μ ih.2⟩
  | letMod μ ν _ _ ihM ihN => exact ⟨.letMod μ ν ihM.1 ihN.1, .letMod μ ν ihM.2 ihN.2⟩
  | betaApp μ hM hN hFresh hSub =>
    rcases hN.cut_emp hM hFresh with ⟨_, hSub', hT⟩
    cases hSub.symm.trans hSub'; exact ⟨.app μ (.lam μ hM) hN, hT⟩
  | betaLet μ ν hM hN hFresh hSub =>
    have hΓ := (TermPreContext.isCx_ext_iff.mp hN.isCx).2.1
    rcases (HasType.conv (EqTermCx.lockComp hΓ μ ν) hM).cut_emp hN hFresh with ⟨_, hSub', hT⟩
    cases hSub.symm.trans hSub'; exact ⟨.letMod μ ν (.mod ν hM) hN, hT⟩
/-- Left-hand term in `EqTm Γ M₁ M₂ B m` has type `B` at mode `m`. -/
theorem EqTm.hasType_left (h : EqTm Γ M₁ M₂ B m) : HasType Γ M₁ B m := h.hasType_both.1
/-- Right-hand term in `EqTm Γ M₁ M₂ B m` has type `B` at mode `m`. -/
theorem EqTm.hasType_right (h : EqTm Γ M₁ M₂ B m) : HasType Γ M₂ B m := h.hasType_both.2
/-- Subject reduction: directed `β`-reduction preserves typing. -/
theorem BetaStep.subject_reduction (h : BetaStep Γ M₁ M₂ B m) :
    HasType Γ M₁ B m ∧ HasType Γ M₂ B m := h.toEqTm.hasType_both
end EqTmPreservation
/-- Total witness form of the implicational `β`-rule using `subst`. -/
theorem EqTm.betaApp_subst {Γ : TermPreContext M PropVar TermVar} {n m : M} (μ : n ⟶ m)
    {x : TermVar} {A B : PreFormula M PropVar} {M₀ N₀ : PreTerm M PropVar TermVar}
    (hM : HasType (Γ.ext x μ A) M₀ B m) (hN : HasType (Γ.lock μ) N₀ A n)
    (hFresh : ∀ z, N₀.BoundVar z → ¬ M₀.BoundVar z) :
    EqTm Γ (.app μ (.lam x μ A M₀) N₀)
      (subst hN (show HasType ((Γ.ext x μ A).append .emp) M₀ B m by simpa using hM)
        (fun z hz ↦ ⟨TermPreContext.memVar_emp z, hFresh z hz⟩)) B m :=
  .betaApp μ hM hN hFresh (subst_spec _ _ _)
/-- Total witness form of the modal `let`/`mod` `β`-rule using `subst`. -/
theorem EqTm.betaLet_subst {Γ : TermPreContext M PropVar TermVar} {o n m : M}
    (μ : n ⟶ m) (ν : o ⟶ n) {x : TermVar} {A B : PreFormula M PropVar}
    {M₀ N₀ : PreTerm M PropVar TermVar}
    (hM : HasType ((Γ.lock μ).lock ν) M₀ A o) (hN : HasType (Γ.ext x (ν ≫ μ) A) N₀ B m)
    (hFresh : ∀ z, M₀.BoundVar z → ¬ N₀.BoundVar z) :
    EqTm Γ (.letMod μ ν x A (.mod ν M₀) N₀)
      (subst (.conv (EqTermCx.lockComp (TermPreContext.isCx_ext_iff.mp hN.isCx).2.1 μ ν) hM)
        (show HasType ((Γ.ext x (ν ≫ μ) A).append .emp) N₀ B m by simpa using hN)
        (fun z hz ↦ ⟨TermPreContext.memVar_emp z, hFresh z hz⟩)) B m :=
  .betaLet μ ν hM hN hFresh (subst_spec _ _ _)
/-- Concrete modal `β`-contraction: applying `modalUnitTerm x μ A` (`λ x : (μ | A). mod_μ(x^1)`)
to `y^α` (`y ≠ x`) reduces in a single `BetaStep` to `mod_μ(y^α)`. -/
theorem modalUnitTerm_beta_var {n m : M} {x y : TermVar} (hne : y ≠ x)
    {ρ μ : n ⟶ m} (α : ρ ⟶ μ) {A : PreFormula M PropVar} (hA : A.IsWff n) :
    BetaStep (TermPreContext.emp.ext y ρ A)
      (.app μ (modalUnitTerm x μ A) (.var y α)) (.mod μ (.var y α)) (.mod μ A) m := by
  set Γ : TermPreContext M PropVar TermVar := TermPreContext.emp.ext y ρ A
  rw [modalUnitTerm_def]
  have hΓ : Γ.IsCx m := TermPreContext.IsCx.emp.ext (TermPreContext.memVar_emp y) ρ hA
  have hVx : TermPreContext.VarIn ((Γ.ext x μ A).lock μ) n x μ A μ := by
    simpa using (TermPreContext.VarIn.here (Γ := Γ) (x := x) μ A).lock μ
  have hM : HasType (Γ.ext x μ A) (.mod μ (.var x (𝟙 μ))) (.mod μ A) m :=
    .mod μ (.of_varIn ((hΓ.ext (by simp [Γ, hne.symm]) μ hA).lock μ) hVx (𝟙 μ))
  have hVy : TermPreContext.VarIn (Γ.lock μ) n y ρ A μ := by
    simpa using (TermPreContext.VarIn.here (Γ := .emp) (x := y) ρ A).lock μ
  have hEmp : TermPreContext.IsExt n (TermPreContext.emp : TermPreContext M PropVar TermVar) n :=
    .emp n
  have hKey := tmKeyOpt_var_of_varIn_left (𝟙 μ) α (TermPreContext.memVar_emp y)
    (TermPreContext.VarIn.here (Γ := .emp) (x := y) ρ A) hEmp (by simp)
  simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, preTerm_var_comp_eqToHom] at hKey
  exact .betaApp μ hM (.of_varIn (hΓ.lock μ) hVy α) (by simp) (by simpa using hKey)
/-- Concrete modal `let`/`mod` `β`-contraction: reducing
`let_μ mod_ν x_A ← mod_ν(y^1) in mod_{ν ≫ μ}(x^1)` in context `·, y : (ν ≫ μ | A)` yields
`mod_{ν ≫ μ}(y^1)` in a single `BetaStep`. -/
theorem modalLet_beta_var {o n m : M} (μ : n ⟶ m) (ν : o ⟶ n)
    {x y : TermVar} (hne : y ≠ x) {A : PreFormula M PropVar} (hA : A.IsWff o) :
    BetaStep (TermPreContext.emp.ext y (ν ≫ μ) A)
      (.letMod μ ν x A (.mod ν (.var y (𝟙 (ν ≫ μ)))) (.mod (ν ≫ μ) (.var x (𝟙 (ν ≫ μ)))))
      (.mod (ν ≫ μ) (.var y (𝟙 (ν ≫ μ)))) (.mod (ν ≫ μ) A) m := by
  set Γ : TermPreContext M PropVar TermVar := TermPreContext.emp.ext y (ν ≫ μ) A
  have hΓ : Γ.IsCx m := TermPreContext.IsCx.emp.ext (TermPreContext.memVar_emp y) (ν ≫ μ) hA
  have hVy : TermPreContext.VarIn ((Γ.lock μ).lock ν) o y (ν ≫ μ) A (ν ≫ μ) := by
    simpa [Category.assoc] using
      ((TermPreContext.VarIn.here (Γ := .emp) (x := y) (ν ≫ μ) A).lock μ).lock ν
  have hM : HasType ((Γ.lock μ).lock ν) (.var y (𝟙 (ν ≫ μ))) A o :=
    .of_varIn ((hΓ.lock μ).lock ν) hVy (𝟙 (ν ≫ μ))
  have hVx : TermPreContext.VarIn ((Γ.ext x (ν ≫ μ) A).lock (ν ≫ μ)) o x (ν ≫ μ) A (ν ≫ μ) := by
    simpa using (TermPreContext.VarIn.here (Γ := Γ) (x := x) (ν ≫ μ) A).lock (ν ≫ μ)
  have hN : HasType (Γ.ext x (ν ≫ μ) A) (.mod (ν ≫ μ) (.var x (𝟙 (ν ≫ μ))))
      (.mod (ν ≫ μ) A) m :=
    .mod (ν ≫ μ) (.of_varIn ((hΓ.ext (by simp [Γ, hne.symm]) (ν ≫ μ) hA).lock (ν ≫ μ))
      hVx (𝟙 (ν ≫ μ)))
  have hEmp : TermPreContext.IsExt o (TermPreContext.emp : TermPreContext M PropVar TermVar) o :=
    .emp o
  have hKey := tmKeyOpt_var_of_varIn_left (𝟙 (ν ≫ μ)) (𝟙 (ν ≫ μ)) (TermPreContext.memVar_emp y)
    (TermPreContext.VarIn.here (Γ := .emp) (x := y) (ν ≫ μ) A) hEmp (by simp)
  simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, preTerm_var_comp_eqToHom] at hKey
  exact .betaLet μ ν hM hN (by simp) (by simpa using hKey)
end StrictTheorems
end MultimodalLogic
end Papers.arxiv_2211_06217
end
