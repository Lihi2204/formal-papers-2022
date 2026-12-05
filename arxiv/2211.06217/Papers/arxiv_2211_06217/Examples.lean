module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. A. Kavvos and Daniel Gratzer,
"Under Lock and Key: A Proof System for a Multimodal Logic", arXiv:2211.06217 (v1),
https://arxiv.org/abs/2211.06217 (DOI: 10.1017/bsl.2023.14). Original paper copyright (c) 2022
G. A. Kavvos and Daniel Gratzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.CategoryTheory.Bicategory.WalkingMonad
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2211_06217.NaturalDeduction

/-!
# Modal Reasoning Examples and Concrete Mode Theories

General derived modal rules, necessity-modality equivalences, and concrete single-mode and
multimode theories from Sections 2–4 of G. A. Kavvos and Daniel Gratzer, *Under Lock and Key: A
Proof System for a Multimodal Logic* (arXiv:2211.06217v1).

## Main declarations

- **General modal rules**: `Derives.plainImpIntro`, `Derives.modusPonens`, `Derives.necessitation`,
  `Derives.hypothetical_syllogism`, `Derives.iffIntro`, `Derives.imp_mod_self`,
  `Derives.mod_promote`, `Derives.tagged_k`, `Derives.mod_conj_proj_left`,
  `Derives.mod_conj_proj_right`, `Derives.modal_k`, `Derives.modal_conj_iff`,
  `Derives.modal_id_iff`, `Derives.modal_comp_iff`, `Derives.modal_map`, `Derives.modal_horiz_map`.
- **Single-mode theories**: `MultimodalLogic.ModeK`, `WalkingComonad` theorems (`s4_axiom_four_pow`,
  `s4_axiom_four`, `s4_whiskered_four`, `s4_axiom_t_pow`, `s4_axiom_t`, `s4_counit_coherence`,
  `s4_coassoc_coherence`), `MultimodalLogic.ModeK4Idem`, `MultimodalLogic.IdemS4Hom`,
  `MultimodalLogic.ModeS4Idem`, and `MultimodalLogic.DoxasticMode`.
- **Two-mode provability logic**: `MultimodalLogic.IntClObj`, `MultimodalLogic.IntClMode`,
  `MultimodalLogic.DerivesIntCl`, `DerivesIntCl.prov_lem_cl`, `DerivesIntCl.iff_derives_at_intMode`,
  `DerivesIntCl.mod_prov_iff_derives`, and `IntClMode.exists_wff_int_not_wff_inclusion`.

## Source correspondence

- `smtt.tex` (Sections 2–4, lines 173–375, 675–680, and 1008–1406):
  `\label{section:examples}` and `\label{equation:K}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06217
universe w v u u'
namespace MultimodalLogic
open CategoryTheory Bicategory

/-! ### General derived rules and theorems across all mode theories -/

section GeneralDerived
variable {M : Type u} [Bicategory.{w, v} M] {PropVar : Type u'}

/-- Introduction rule for mode-local implication `φ → ψ`. -/
theorem Derives.plainImpIntro {Γ : PreContext M PropVar} {m : M} {φ ψ : PreFormula M PropVar}
    (h : Derives (Γ.ext (𝟙 m) φ) ψ m) : Derives Γ (φ.plainImp m ψ) m := by
  rw [PreFormula.plainImp_def]; exact .impIntro h
/-- Derived mode-local modus ponens from `EqCx.lockId` and modal implication elimination. -/
theorem Derives.modusPonens {Γ : PreContext M PropVar} {m : M} {φ ψ : PreFormula M PropVar}
    (himp : Derives Γ (φ.plainImp m ψ) m) (hφ : Derives Γ φ m) : Derives Γ ψ m := by
  rw [PreFormula.plainImp_def] at himp
  exact .impElim himp (.conv (EqCx.lockId himp.isCx).symm hφ)
/-- Introduction rule for mode-local bi-implication `φ ↔ ψ`. -/
theorem Derives.iffIntro {Γ : PreContext M PropVar} {m : M} {φ ψ : PreFormula M PropVar}
    (hfwd : Derives (Γ.ext (𝟙 m) φ) ψ m) (hbwd : Derives (Γ.ext (𝟙 m) ψ) φ m) :
    Derives Γ (PreFormula.iff m φ ψ) m := by
  rw [PreFormula.iff_def]; exact .conjIntro (.plainImpIntro hfwd) (.plainImpIntro hbwd)
/-- Every `μ`-tagged antecedent implies its modal formula: `· ⊢ (μ | φ) → ⟨μ | φ⟩ @ m`. -/
theorem Derives.imp_mod_self {n m : M} (μ : n ⟶ m) {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    Derives .emp (.imp μ φ (.mod μ φ)) m := .impIntro (.modIntro (.var_lock .emp μ hφ))
end GeneralDerived

section StrictGeneralModal
variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {PropVar : Type u'}

private theorem Derives.weaken_top {Γ : PreContext M PropVar} {n m : M} (μ : n ⟶ m)
    {φ C : PreFormula M PropVar} (hφ : φ.IsWff n) (h : Derives Γ C m) :
    Derives (Γ.ext μ φ) C m := by
  have h₁ : ((Γ.ext μ φ).append .emp).IsCx m := by simpa using h.isCx.ext μ hφ
  simpa using Derives.weakening h₁ (by simpa using h)
private theorem Derives.weaken_under_lock {Γ : PreContext M PropVar} {n k m : M}
    (ν : k ⟶ m) {ψ : PreFormula M PropVar} (hψ : ψ.IsWff k) (μ : n ⟶ m)
    {C : PreFormula M PropVar} (h : Derives (Γ.lock μ) C n) : Derives ((Γ.ext ν ψ).lock μ) C n := by
  rcases PreContext.isCx_lock_iff.mp h.isCx with ⟨_, hΓ⟩
  have h₁ : ((Γ.ext ν ψ).append (PreContext.emp.lock μ)).IsCx n := by
    simpa [PreContext.append_lock] using (hΓ.ext ν hψ).lock μ
  simpa [PreContext.append_lock] using
    Derives.weakening h₁ (by simpa [PreContext.append_lock] using h)

/-- Tagged necessity version of the K rule: `(μ | φ → ψ), (μ | φ) ⊢ ⟨μ | ψ⟩ @ m`. -/
theorem Derives.tagged_k {n m : M} (μ : n ⟶ m) {φ ψ : PreFormula M PropVar}
    (hφ : φ.IsWff n) (hψ : ψ.IsWff n) :
    Derives ((PreContext.emp.ext μ (φ.plainImp n ψ)).ext μ φ) (.mod μ ψ) m := by
  have hImp : (φ.plainImp n ψ).IsWff n := (PreFormula.isWff_plainImp_iff φ ψ).mpr ⟨rfl, hφ, hψ⟩
  exact .modIntro (.modusPonens ((Derives.var_lock .emp μ hImp).weaken_under_lock μ hφ μ)
    (.var_lock (PreContext.IsCx.emp.ext μ hImp) μ hφ))
/-- Derived necessitation rule: `· ⊢ φ @ n` implies `· ⊢ ⟨μ | φ⟩ @ m` for any `μ : n ⟶ m`. -/
theorem Derives.necessitation {n m : M} (μ : n ⟶ m) {φ : PreFormula M PropVar}
    (h : Derives .emp φ n) : Derives .emp (.mod μ φ) m := .modIntro ((Derives.emp_lock_iff μ).mpr h)
/-- Derived hypothetical syllogism for mode-local implications. -/
theorem Derives.hypothetical_syllogism {Γ : PreContext M PropVar} {m : M}
    {φ ψ χ : PreFormula M PropVar}
    (h₁ : Derives Γ (φ.plainImp m ψ) m) (h₂ : Derives Γ (ψ.plainImp m χ) m) :
    Derives Γ (φ.plainImp m χ) m := by
  have hφ : φ.IsWff m := ((PreFormula.isWff_plainImp_iff φ ψ).mp h₁.isWff).2.1
  exact .plainImpIntro (.modusPonens (h₂.weaken_top (𝟙 m) hφ)
    (.modusPonens (h₁.weaken_top (𝟙 m) hφ) (.var_top h₁.isCx hφ)))
/-- Modal promotion rule: `Γ ⊢ ⟨μ | φ⟩ @ m` and `Γ, (μ | φ) ⊢ ψ @ m` imply `Γ ⊢ ψ @ m`. -/
theorem Derives.mod_promote {Γ : PreContext M PropVar} {n m : M} {μ : n ⟶ m}
    {φ ψ : PreFormula M PropVar}
    (hmaj : Derives Γ (.mod μ φ) m) (hmin : Derives (Γ.ext μ φ) ψ m) : Derives Γ ψ m := by
  have hmin' : Derives (Γ.ext (μ ≫ 𝟙 m) φ) ψ m := by rwa [Category.comp_id]
  exact .modElim (.conv (EqCx.lockId hmaj.isCx).symm hmaj) hmin'
/-- Left conjunction projection under a modality: `· ⊢ ⟨μ | φ ∧ ψ⟩ → ⟨μ | φ⟩ @ m`. -/
theorem Derives.mod_conj_proj_left {n m : M} (μ : n ⟶ m) {φ ψ : PreFormula M PropVar}
    (hφ : φ.IsWff n) (hψ : ψ.IsWff n) :
    Derives .emp ((PreFormula.mod μ (.conj φ ψ)).plainImp m (.mod μ φ)) m := by
  have hMod : (PreFormula.mod μ (.conj φ ψ)).IsWff m := (hφ.conj hψ).mod
  exact .plainImpIntro (.mod_promote (.var_top .emp hMod)
    (.modIntro (.conjElimLeft (.var_lock (PreContext.IsCx.emp.ext (𝟙 m) hMod) μ (hφ.conj hψ)))))
/-- Right conjunction projection under a modality: `· ⊢ ⟨μ | φ ∧ ψ⟩ → ⟨μ | ψ⟩ @ m`. -/
theorem Derives.mod_conj_proj_right {n m : M} (μ : n ⟶ m) {φ ψ : PreFormula M PropVar}
    (hφ : φ.IsWff n) (hψ : ψ.IsWff n) :
    Derives .emp ((PreFormula.mod μ (.conj φ ψ)).plainImp m (.mod μ ψ)) m := by
  have hMod : (PreFormula.mod μ (.conj φ ψ)).IsWff m := (hφ.conj hψ).mod
  exact .plainImpIntro (.mod_promote (.var_top .emp hMod)
    (.modIntro (.conjElimRight (.var_lock (PreContext.IsCx.emp.ext (𝟙 m) hMod) μ (hφ.conj hψ)))))
/-- Untagged modal K axiom for any modality `μ`: `· ⊢ ⟨μ | φ → ψ⟩ → ⟨μ | φ⟩ → ⟨μ | ψ⟩ @ m`. -/
theorem Derives.modal_k {n m : M} (μ : n ⟶ m) {φ ψ : PreFormula M PropVar}
    (hφ : φ.IsWff n) (hψ : ψ.IsWff n) :
    Derives .emp ((PreFormula.mod μ (φ.plainImp n ψ)).plainImp m
      ((PreFormula.mod μ φ).plainImp m (.mod μ ψ))) m := by
  have hImp : (φ.plainImp n ψ).IsWff n := (PreFormula.isWff_plainImp_iff φ ψ).mpr ⟨rfl, hφ, hψ⟩
  have hImpMod : (PreFormula.mod μ (φ.plainImp n ψ)).IsWff m := hImp.mod
  have hφMod : (PreFormula.mod μ φ).IsWff m := hφ.mod
  have hΓ₁ := PreContext.IsCx.emp (PropVar := PropVar).ext (𝟙 m) hImpMod
  have hΓ₂ := hΓ₁.ext (𝟙 m) hφMod
  refine .plainImpIntro (.plainImpIntro (.mod_promote
    ((Derives.var_top .emp hImpMod).weaken_top (𝟙 m) hφMod)
    (.mod_promote ((Derives.var_top hΓ₁ hφMod).weaken_top μ hImp) (.modIntro (.modusPonens
      ((Derives.var_lock hΓ₂ μ hImp).weaken_under_lock μ hφ μ)
      (.var_lock (hΓ₂.ext μ hImp) μ hφ))))))
/-- Preservation of conjunctions by modalities: `· ⊢ ⟨μ | φ ∧ ψ⟩ ↔ ⟨μ | φ⟩ ∧ ⟨μ | ψ⟩ @ m`. -/
theorem Derives.modal_conj_iff {n m : M} (μ : n ⟶ m) {φ ψ : PreFormula M PropVar}
    (hφ : φ.IsWff n) (hψ : ψ.IsWff n) :
    Derives .emp (PreFormula.iff m (.mod μ (.conj φ ψ)) (.conj (.mod μ φ) (.mod μ ψ))) m := by
  have hConjMod : (PreFormula.mod μ (.conj φ ψ)).IsWff m := (hφ.conj hψ).mod
  have hBoth : (PreFormula.conj (.mod μ φ) (.mod μ ψ)).IsWff m := hφ.mod.conj hψ.mod
  have hΓ₁ := PreContext.IsCx.emp (PropVar := PropVar).ext (𝟙 m) hBoth
  have hV := Derives.var_top (PropVar := PropVar) .emp hConjMod
  exact .iffIntro
    (.conjIntro (.modusPonens ((Derives.mod_conj_proj_left μ hφ hψ).weaken_top (𝟙 m) hConjMod) hV)
      (.modusPonens ((Derives.mod_conj_proj_right μ hφ hψ).weaken_top (𝟙 m) hConjMod) hV))
    (.mod_promote (.conjElimLeft (.var_top .emp hBoth))
      (.mod_promote ((Derives.conjElimRight (.var_top .emp hBoth)).weaken_top μ hφ)
        (.modIntro (.conjIntro ((Derives.var_lock hΓ₁ μ hφ).weaken_under_lock μ hψ μ)
          (.var_lock (hΓ₁.ext μ hφ) μ hψ)))))
/-- Identity modality logical equivalence: `· ⊢ ⟨𝟙 m | φ⟩ ↔ φ @ m`. -/
theorem Derives.modal_id_iff {m : M} {φ : PreFormula M PropVar} (hφ : φ.IsWff m) :
    Derives .emp (PreFormula.iff m (.mod (𝟙 m) φ) φ) m :=
  .iffIntro (.mod_promote (.var_top .emp hφ.mod) (.var_top (PreContext.IsCx.emp.ext (𝟙 m) hφ.mod)
    hφ)) (.modIntro (.conv (EqCx.lockId (PreContext.IsCx.emp.ext (𝟙 m) hφ)).symm
    (.var_top .emp hφ)))
/-- Composite modality logical equivalence: `· ⊢ ⟨μ | ⟨ν | φ⟩⟩ ↔ ⟨ν ≫ μ | φ⟩ @ m`. -/
theorem Derives.modal_comp_iff {o n m : M} (ν : o ⟶ n) (μ : n ⟶ m)
    {φ : PreFormula M PropVar} (hφ : φ.IsWff o) :
    Derives .emp (PreFormula.iff m (.mod μ (.mod ν φ)) (.mod (ν ≫ μ) φ)) m := by
  have hνMod : (PreFormula.mod ν φ).IsWff n := hφ.mod
  have hμνMod : (PreFormula.mod μ (.mod ν φ)).IsWff m := hνMod.mod
  have hCompMod : (PreFormula.mod (ν ≫ μ) φ).IsWff m := hφ.mod
  have hΓ₁ := PreContext.IsCx.emp (PropVar := PropVar).ext (𝟙 m) hμνMod
  have hΓ₂ := PreContext.IsCx.emp (PropVar := PropVar).ext (𝟙 m) hCompMod
  exact .iffIntro
    (.mod_promote (.var_top .emp hμνMod)
      (.modElim (.var_lock hΓ₁ μ hνMod) (.modIntro (.var_lock (hΓ₁.ext μ hνMod) (ν ≫ μ) hφ))))
    (.mod_promote (.var_top .emp hCompMod) (.modIntro (.modIntro (.var_lock_comp hΓ₂ μ ν hφ))))
/-- Functoriality of modalities on 2-cells: `α : μ ⟶ ν` yields `· ⊢ ⟨μ | φ⟩ → ⟨ν | φ⟩ @ m`. -/
theorem Derives.modal_map {n m : M} {μ ν : n ⟶ m} (α : μ ⟶ ν)
    {φ : PreFormula M PropVar} (hφ : φ.IsWff n) :
    Derives .emp ((PreFormula.mod μ φ).plainImp m (.mod ν φ)) m :=
  .plainImpIntro (.mod_promote (.var_top .emp hφ.mod)
    (.modIntro (.var_lock_key (PreContext.IsCx.emp.ext (𝟙 m) hφ.mod) α hφ)))
/-- Horizontal composition action on nested modalities: `β : θ ⟶ ξ` and `α : μ ⟶ ν` induce
`· ⊢ ⟨μ | ⟨θ | φ⟩⟩ → ⟨ν | ⟨ξ | φ⟩⟩ @ m`. -/
theorem Derives.modal_horiz_map {o n m : M} {θ ξ : o ⟶ n} {μ ν : n ⟶ m}
    (β : θ ⟶ ξ) (α : μ ⟶ ν) {φ : PreFormula M PropVar} (hφ : φ.IsWff o) :
    Derives .emp ((PreFormula.mod μ (.mod θ φ)).plainImp m (.mod ν (.mod ξ φ))) m := by
  have hIff₁ := Derives.modal_comp_iff (PropVar := PropVar) θ μ hφ
  have hIff₂ := Derives.modal_comp_iff (PropVar := PropVar) ξ ν hφ
  rw [PreFormula.iff_def] at hIff₁ hIff₂
  exact .hypothetical_syllogism (.conjElimLeft hIff₁)
    (.hypothetical_syllogism (Derives.modal_map ((β ▷ μ) ≫ (ξ ◁ α)) hφ) (.conjElimRight hIff₂))
end StrictGeneralModal

/-! ### Minimal normal mode theory `ModeK` -/

/-- Single-mode free-monoid mode theory `M_K` as `LocallyDiscrete` on `Multiplicative ℕ`. -/
abbrev ModeK : Type := LocallyDiscrete (SingleObj (Multiplicative ℕ))

namespace ModeK
/-- The unique mode `•` of `ModeK`. -/
abbrev bullet : ModeK := ⟨SingleObj.star (Multiplicative ℕ)⟩
/-- The `n`-th power modality `□^n : • ⟶ •` in `ModeK`. -/
def boxPow (n : ℕ) : bullet ⟶ bullet :=
  ⟨(Multiplicative.ofAdd n :
    SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ))⟩
/-- Generating endomodality `□ = □^1 : • ⟶ •` of `ModeK`. -/
def box : bullet ⟶ bullet := boxPow 1
/-- Unary necessity connective `□φ := ⟨□ | φ⟩` in `ModeK`. -/
abbrev boxFm {PropVar : Type u'} (φ : PreFormula ModeK PropVar) : PreFormula ModeK PropVar :=
  .mod box φ
/-- `□^0` is the identity modality on `•`. -/
@[simp] theorem boxPow_zero : boxPow 0 = 𝟙 bullet := by rfl
/-- `□^1` is the generator `□`. -/
@[simp] theorem boxPow_one : boxPow 1 = box := by rfl

/-- Composition of modalities in `ModeK` adds exponents: `□^a ≫ □^b = □^(a + b)`. -/
theorem boxPow_add (a b : ℕ) : boxPow a ≫ boxPow b = boxPow (a + b) := by
  apply Discrete.ext
  change Multiplicative.ofAdd b * Multiplicative.ofAdd a = Multiplicative.ofAdd (a + b)
  rw [← ofAdd_add, Nat.add_comm]
/-- Distinct powers `□^n` are distinct 1-morphisms in `ModeK`. -/
theorem boxPow_injective : Function.Injective boxPow := fun _ _ h ↦
  Multiplicative.ofAdd.injective (congrArg Discrete.as h)
/-- `ModeK` has only identity 2-cells: `□^a ⟶ □^b` is nonempty iff `a = b`. -/
theorem nonempty_twoCell_iff {a b : ℕ} : Nonempty (boxPow a ⟶ boxPow b) ↔ a = b :=
  ⟨fun ⟨η⟩ ↦ boxPow_injective (LocallyDiscrete.eq_of_hom η), fun h ↦ ⟨eqToHom (h ▸ rfl)⟩⟩
/-- Normal K distribution theorem in `ModeK`: `· ⊢ □(φ → ψ) → □φ → □ψ @ •`. -/
theorem derives_k {PropVar : Type u'} {φ ψ : PreFormula ModeK PropVar}
    (hφ : φ.IsWff bullet) (hψ : ψ.IsWff bullet) :
    Derives .emp ((boxFm (φ.plainImp bullet ψ)).plainImp bullet
      ((boxFm φ).plainImp bullet (boxFm ψ))) bullet := Derives.modal_k box hφ hψ
/-- Conjunction distribution theorem in `ModeK`: `· ⊢ □(φ ∧ ψ) ↔ □φ ∧ □ψ @ •`. -/
theorem derives_box_conj_iff {PropVar : Type u'} {φ ψ : PreFormula ModeK PropVar}
    (hφ : φ.IsWff bullet) (hψ : ψ.IsWff bullet) :
    Derives .emp (PreFormula.iff bullet (boxFm (.conj φ ψ))
      (.conj (boxFm φ) (boxFm ψ))) bullet := Derives.modal_conj_iff box hφ hψ
end ModeK

/-! ### Walking comonad mode theory `WalkingComonad` for S4 -/

section WalkingComonadExamples
open WalkingComonad hiding star
variable {PropVar : Type u'}

/-- Axiom `4` in power form `· ⊢ ⟨□ | φ⟩ → ⟨□^2 | φ⟩ @ ★` over `WalkingComonad`. -/
theorem s4_axiom_four_pow {φ : PreFormula WalkingComonad PropVar}
    (hφ : φ.IsWff WalkingComonad.star) :
    Derives .emp ((PreFormula.mod box φ).plainImp WalkingComonad.star
      (.mod (boxPow 2) φ)) WalkingComonad.star := by
  rw [boxPow_succ 1, boxPow_one]; exact Derives.modal_map comul hφ
/-- Nested Axiom `4` `· ⊢ ⟨□ | φ⟩ → ⟨□ | ⟨□ | φ⟩⟩ @ ★` over `WalkingComonad`. -/
theorem s4_axiom_four {φ : PreFormula WalkingComonad PropVar} (hφ : φ.IsWff WalkingComonad.star) :
    Derives .emp ((PreFormula.mod box φ).plainImp WalkingComonad.star
      (.mod box (.mod box φ))) WalkingComonad.star := by
  have hIff := Derives.modal_comp_iff (PropVar := PropVar) box box hφ
  rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism (Derives.modal_map comul hφ) (.conjElimRight hIff)
/-- Whiskered Axiom `4` `· ⊢ ⟨□^2 | φ⟩ → ⟨□^3 | φ⟩ @ ★` over `WalkingComonad`. -/
theorem s4_whiskered_four {φ : PreFormula WalkingComonad PropVar}
    (hφ : φ.IsWff WalkingComonad.star) :
    Derives .emp ((PreFormula.mod (boxPow 2) φ).plainImp WalkingComonad.star
      (.mod (boxPow 3) φ)) WalkingComonad.star := by
  rw [boxPow_succ' 2, boxPow_succ 1, boxPow_one]; exact Derives.modal_map (box ◁ comul) hφ
/-- Axiom `T` in power form `· ⊢ ⟨□^1 | φ⟩ → ⟨□^0 | φ⟩ @ ★` over `WalkingComonad`. -/
theorem s4_axiom_t_pow {φ : PreFormula WalkingComonad PropVar} (hφ : φ.IsWff WalkingComonad.star) :
    Derives .emp ((PreFormula.mod (boxPow 1) φ).plainImp WalkingComonad.star
      (.mod (boxPow 0) φ)) WalkingComonad.star := by
  rw [boxPow_one, boxPow_zero]; exact Derives.modal_map counit hφ
/-- Axiom `T` `· ⊢ ⟨□ | φ⟩ → φ @ ★` over `WalkingComonad`. -/
theorem s4_axiom_t {φ : PreFormula WalkingComonad PropVar} (hφ : φ.IsWff WalkingComonad.star) :
    Derives .emp ((PreFormula.mod box φ).plainImp WalkingComonad.star φ) WalkingComonad.star := by
  have hIff := Derives.modal_id_iff (PropVar := PropVar) hφ; rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism (Derives.modal_map counit hφ) (.conjElimLeft hIff)
/-- Counit coherence equations `(T * 1_□) ∘ 4 = 1_□ = (1_□ * T) ∘ 4` in `WalkingComonad`. -/
theorem s4_counit_coherence :
    comul ≫ (counit ▷ box) = 𝟙 box ∧ comul ≫ (box ◁ counit) = 𝟙 box :=
  ⟨comul_comp_counit_whiskerRight, comul_comp_whiskerLeft_counit⟩
/-- Coassociativity coherence equation `(4 * 1_□) ∘ 4 = (1_□ * 4) ∘ 4` in `WalkingComonad`. -/
theorem s4_coassoc_coherence :
    comul ≫ (comul ▷ box) =
      comul ≫ (box ◁ comul) ≫ eqToHom (Bicategory.Strict.assoc box box box).symm :=
  comul_comp_comul_whiskerRight

/-- Non-idempotence of `WalkingComonad`: `box ≫ box ≠ box` (unlike `ModeS4Idem.box_comp_box`). -/
theorem s4_box_comp_ne_box : box ≫ box ≠ box := by
  rw [← boxPow_one, ← boxPow_add]
  exact fun h ↦ absurd (boxPow_injective h) (by decide)

/-- Distinctness of the two whiskered counit transformations `(T * 1_□) ≠ (1_□ * T)` in
`WalkingComonad` (unlike `ModeS4Idem.eps_whisker_eq`). -/
theorem s4_counit_whisker_ne :
    (counit ▷ box : box ≫ box ⟶ box) ≠ (box ◁ counit : box ≫ box ⟶ box) :=
  counit_whiskerRight_ne_whiskerLeft_counit
end WalkingComonadExamples

/-! ### Idempotent mode theories `ModeK4Idem` and `ModeS4Idem` -/

/-- Idempotent K4 mode theory `M_K4^idem` with two modalities `{𝟙 •, □}` and discrete 2-cells. -/
abbrev ModeK4Idem : Type := LocallyDiscrete (SingleObj (WithOne PUnit.{1}))

namespace ModeK4Idem
/-- The unique mode `•` of `ModeK4Idem`. -/
abbrev bullet : ModeK4Idem := ⟨SingleObj.star (WithOne PUnit.{1})⟩
/-- The idempotent endomodality `□ : • ⟶ •` in `ModeK4Idem`. -/
def box : bullet ⟶ bullet :=
  ⟨(WithOne.coe PUnit.unit :
    SingleObj.star (WithOne PUnit.{1}) ⟶ SingleObj.star (WithOne PUnit.{1}))⟩
/-- Strict idempotence `□ ≫ □ = □` in `ModeK4Idem`. -/
@[simp] theorem box_comp_box : box ≫ box = box := by rfl
/-- Non-degeneracy: `□` is distinct from the identity modality `𝟙 •`. -/
theorem box_ne_id : box ≠ 𝟙 bullet := fun h ↦ WithOne.coe_ne_one (congrArg Discrete.as h)
/-- `ModeK4Idem` admits no transformation `□ ⟶ 𝟙 •`. -/
theorem isEmpty_box_hom_id : IsEmpty (box ⟶ 𝟙 bullet) :=
  ⟨fun η ↦ box_ne_id (LocallyDiscrete.eq_of_hom η)⟩
/-- Derivation of `· ⊢ ⟨□ | φ⟩ → ⟨□ | ⟨□ | φ⟩⟩ @ •` in `ModeK4Idem` via `□ ≫ □ = □`. -/
theorem derives_four {PropVar : Type u'} {φ : PreFormula ModeK4Idem PropVar}
    (hφ : φ.IsWff bullet) :
    Derives .emp ((PreFormula.mod box φ).plainImp bullet (.mod box (.mod box φ))) bullet := by
  have hMod : (PreFormula.mod box φ).IsWff bullet := hφ.mod
  have hΓ₁ := PreContext.IsCx.emp (PropVar := PropVar).ext (𝟙 bullet) hMod
  have hLeaf := Derives.var_lock_comp hΓ₁ box box hφ; rw [box_comp_box] at hLeaf
  exact .plainImpIntro (.mod_promote (.var_top .emp hMod) (.modIntro (.modIntro hLeaf)))
end ModeK4Idem

/-- Endomorphism poset `{□ ≤ 1}` underlying the idempotent S4 mode theory `ModeS4Idem`. -/
@[ext]
structure IdemS4Hom : Type where
  /-- `false` denotes `□` and `true` denotes the identity modality `1_•`. -/
  isId : Bool
  deriving DecidableEq

namespace IdemS4Hom
/-- Preorder on `IdemS4Hom` with unique non-identity arrow `⟨false⟩ ≤ ⟨true⟩` (`□ ≤ 1_•`). -/
instance instPreorder : Preorder IdemS4Hom where
  le x y := x.isId ≤ y.isId
  le_refl x := le_refl x.isId
  le_trans _ _ _ := le_trans
/-- Monotonicity of Boolean conjunction on `IdemS4Hom`. -/
theorem and_mono {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ && b₁) ≤ (a₂ && b₂) := by
  revert ha hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
/-- Monoidal structure on `IdemS4Hom` (`⟨true⟩` as unit, `□ ⊗ □ = □`). -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct IdemS4Hom where
  tensorObj x y := ⟨x.isId && y.isId⟩
  whiskerLeft X _ _ f := homOfLE (and_mono (le_refl X.isId) (leOfHom f))
  whiskerRight f Y := homOfLE (and_mono (leOfHom f) (le_refl Y.isId))
  tensorHom f g := homOfLE (and_mono (leOfHom f) (leOfHom g))
  tensorUnit := ⟨true⟩
  associator X Y Z := eqToIso (IdemS4Hom.ext (Bool.and_assoc X.isId Y.isId Z.isId))
  leftUnitor X := eqToIso (IdemS4Hom.ext (Bool.true_and X.isId))
  rightUnitor X := eqToIso (IdemS4Hom.ext (Bool.and_true X.isId))
/-- Coherent monoidal category instance on `IdemS4Hom`. -/
instance instMonoidalCategory : MonoidalCategory IdemS4Hom where
/-- Strict monoidal category instance on `IdemS4Hom`. -/
instance instMonoidalStrict : MonoidalCategory.Strict IdemS4Hom where
  tensorUnit_tensorObj X := IdemS4Hom.ext (Bool.true_and X.isId)
  tensorObj_tensorUnit X := IdemS4Hom.ext (Bool.and_true X.isId)
  tensorObj_assoc X Y Z := IdemS4Hom.ext (Bool.and_assoc X.isId Y.isId Z.isId)
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim _ _)
end IdemS4Hom

/-- Idempotent S4 mode theory `M_S4^idem`, promoting `IdemS4Hom` to a strict 1-object bicategory. -/
abbrev ModeS4Idem : Type := MonoidalSingleObj IdemS4Hom

namespace ModeS4Idem
/-- The unique mode `•` of `ModeS4Idem`. -/
abbrev bullet : ModeS4Idem := MonoidalSingleObj.star IdemS4Hom
/-- The idempotent necessity modality `□ : • ⟶ •` in `ModeS4Idem`. -/
def box : bullet ⟶ bullet := (⟨false⟩ : IdemS4Hom)
/-- Unique counit transformation `ε : □ ⟶ 𝟙 •` in `ModeS4Idem`. -/
def eps : box ⟶ 𝟙 bullet := (homOfLE (by decide) : (⟨false⟩ : IdemS4Hom) ⟶ ⟨true⟩)
/-- Strict idempotence `□ ≫ □ = □` in `ModeS4Idem`. -/
@[simp] theorem box_comp_box : box ≫ box = box := by rfl
/-- Non-degeneracy: `□ ≠ 𝟙 •` in `ModeS4Idem`. -/
theorem box_ne_id : box ≠ 𝟙 bullet := fun h ↦ by
  have h' : (⟨false⟩ : IdemS4Hom) = ⟨true⟩ := h; cases h'
/-- `ModeS4Idem` has no transformation `𝟙 • ⟶ □`. -/
theorem isEmpty_id_hom_box : IsEmpty (𝟙 bullet ⟶ box) :=
  ⟨fun (f : (⟨true⟩ : IdemS4Hom) ⟶ ⟨false⟩) ↦ absurd (leOfHom f) (by decide)⟩
/-- Both whiskered projections `eps ▷ box` and `box ◁ eps` coincide in thin `ModeS4Idem`. -/
theorem eps_whisker_eq : (eps ▷ box : box ≫ box ⟶ 𝟙 bullet ≫ box) =
    (box ◁ eps : box ≫ box ⟶ box ≫ 𝟙 bullet) ≫
      eqToHom (by rw [Category.comp_id, Category.id_comp]) := Subsingleton.elim _ _
/-- Axiom `4` `· ⊢ ⟨□ | φ⟩ → ⟨□ | ⟨□ | φ⟩⟩ @ •` in `ModeS4Idem`. -/
theorem derives_four {PropVar : Type u'} {φ : PreFormula ModeS4Idem PropVar}
    (hφ : φ.IsWff bullet) :
    Derives .emp ((PreFormula.mod box φ).plainImp bullet (.mod box (.mod box φ))) bullet := by
  have h₁ : Derives .emp ((PreFormula.mod box φ).plainImp bullet (.mod (box ≫ box) φ)) bullet := by
    rw [box_comp_box]; exact Derives.modal_map (𝟙 box) hφ
  have hIff := Derives.modal_comp_iff (PropVar := PropVar) box box hφ
  rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism h₁ (.conjElimRight hIff)
/-- Axiom `T` `· ⊢ ⟨□ | φ⟩ → φ @ •` in `ModeS4Idem`. -/
theorem derives_t {PropVar : Type u'} {φ : PreFormula ModeS4Idem PropVar}
    (hφ : φ.IsWff bullet) : Derives .emp ((PreFormula.mod box φ).plainImp bullet φ) bullet := by
  have hIff := Derives.modal_id_iff (PropVar := PropVar) hφ; rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism (Derives.modal_map eps hφ) (.conjElimLeft hIff)
end ModeS4Idem

/-! ### Multi-agent epistemic and doxastic mode theory -/

/-- Atomic modalities `K_i` (knowledge) and `B_i` (belief) for an agent set `Ag`. -/
inductive DoxasticGen (Ag : Type u) : Type u
  /-- Epistemic generator `K_i` ("agent `i` knows"). -/
  | know (i : Ag)
  /-- Doxastic generator `B_i` ("agent `i` believes"). -/
  | believe (i : Ag)

/-- Words of epistemic and doxastic modalities over `Ag`. -/
@[ext]
structure DoxasticEnd (Ag : Type u) : Type u where
  /-- Underlying word of atomic epistemic/doxastic modalities in diagram order. -/
  word : List (DoxasticGen Ag)

namespace DoxasticEnd
/-- Rewriting relation generated by veridicality, positive introspection, Aristotle's principle,
and strong introspection. -/
inductive Rel {Ag : Type u} : List (DoxasticGen Ag) → List (DoxasticGen Ag) → Prop
  /-- Identity transformation on a word. -/
  | refl (w : List (DoxasticGen Ag)) : Rel w w
  /-- Vertical composition of transformations. -/
  | trans {u v w : List (DoxasticGen Ag)} : Rel u v → Rel v w → Rel u w
  /-- Horizontal composition of transformations. -/
  | append {u₁ v₁ u₂ v₂ : List (DoxasticGen Ag)} :
      Rel u₁ v₁ → Rel u₂ v₂ → Rel (u₁ ++ u₂) (v₁ ++ v₂)
  /-- Veridicality `K_i ⇒ 1`. -/
  | veridicality (i : Ag) : Rel [.know i] []
  /-- Positive introspection `K_i ⇒ K_i ≫ K_i`. -/
  | posIntrosp (i : Ag) : Rel [.know i] [.know i, .know i]
  /-- Aristotle's axiom `K_i ⇒ B_i`. -/
  | aristotle (i : Ag) : Rel [.know i] [.believe i]
  /-- Strong introspection `B_i ⇒ B_i ≫ K_i` (encoding `B_i φ → K_i (B_i φ)`). -/
  | strongIntrosp (i : Ag) : Rel [.believe i] [.believe i, .know i]

/-- Preorder on `DoxasticEnd Ag` induced by `DoxasticEnd.Rel`. -/
instance instPreorder (Ag : Type u) : Preorder (DoxasticEnd Ag) where
  le x y := Rel x.word y.word
  le_refl x := .refl x.word
  le_trans _ _ _ := .trans
/-- Monoidal structure on `DoxasticEnd Ag` given by word concatenation. -/
instance instMonoidalCategoryStruct (Ag : Type u) : MonoidalCategoryStruct (DoxasticEnd Ag) where
  tensorObj x y := ⟨x.word ++ y.word⟩
  whiskerLeft X _ _ f := homOfLE (.append (.refl X.word) (leOfHom f))
  whiskerRight f Y := homOfLE (.append (leOfHom f) (.refl Y.word))
  tensorHom f g := homOfLE (.append (leOfHom f) (leOfHom g))
  tensorUnit := ⟨[]⟩
  associator X Y Z := eqToIso (DoxasticEnd.ext (List.append_assoc X.word Y.word Z.word))
  leftUnitor X := eqToIso (DoxasticEnd.ext (List.nil_append X.word))
  rightUnitor X := eqToIso (DoxasticEnd.ext (List.append_nil X.word))
/-- Coherent monoidal category instance on `DoxasticEnd Ag`. -/
instance instMonoidalCategory (Ag : Type u) : MonoidalCategory (DoxasticEnd Ag) where
/-- Strict monoidal category instance on `DoxasticEnd Ag`. -/
instance instMonoidalStrict (Ag : Type u) : MonoidalCategory.Strict (DoxasticEnd Ag) where
  tensorUnit_tensorObj X := DoxasticEnd.ext (List.nil_append X.word)
  tensorObj_tensorUnit X := DoxasticEnd.ext (List.append_nil X.word)
  tensorObj_assoc X Y Z := DoxasticEnd.ext (List.append_assoc X.word Y.word Z.word)
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim _ _)

private def allKnow {Ag : Type u} : List (DoxasticGen Ag) → Prop
  | [] => True | .know _ :: xs => allKnow xs | .believe _ :: _ => False
private theorem allKnow_append {Ag : Type u} (u v : List (DoxasticGen Ag)) :
    allKnow (u ++ v) ↔ allKnow u ∧ allKnow v := by
  induction u with | nil => simp [allKnow] | cons g _ ih => cases g <;> simp [allKnow, ih]
private theorem allKnow_of_rel {Ag : Type u} {u v : List (DoxasticGen Ag)}
    (h : Rel u v) (hv : allKnow v) : allKnow u := by
  induction h with
  | refl _ => exact hv | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hv)
  | append _ _ ih₁ ih₂ => rw [allKnow_append] at hv ⊢; exact ⟨ih₁ hv.1, ih₂ hv.2⟩
  | veridicality _ | posIntrosp _ => trivial | aristotle _ | strongIntrosp _ => exact False.elim hv
end DoxasticEnd

/-- Strict 1-object 2-category `DoxasticMode Ag` of epistemic and doxastic modalities. -/
abbrev DoxasticMode (Ag : Type u) : Type := MonoidalSingleObj (DoxasticEnd Ag)

namespace DoxasticMode
variable {Ag : Type u} {PropVar : Type u'}
/-- Unique mode `•` of `DoxasticMode Ag`. -/
abbrev bullet (Ag : Type u) : DoxasticMode Ag := MonoidalSingleObj.star (DoxasticEnd Ag)
/-- Epistemic modality `K_i : • ⟶ •` for agent `i`. -/
def know (i : Ag) : bullet Ag ⟶ bullet Ag := (⟨[.know i]⟩ : DoxasticEnd Ag)
/-- Doxastic modality `B_i : • ⟶ •` for agent `i`. -/
def believe (i : Ag) : bullet Ag ⟶ bullet Ag := (⟨[.believe i]⟩ : DoxasticEnd Ag)
/-- Epistemic formula `K_i φ := ⟨K_i | φ⟩`. -/
abbrev knowFm (i : Ag) (φ : PreFormula (DoxasticMode Ag) PropVar) :
    PreFormula (DoxasticMode Ag) PropVar := .mod (know i) φ
/-- Doxastic formula `B_i φ := ⟨B_i | φ⟩`. -/
abbrev believeFm (i : Ag) (φ : PreFormula (DoxasticMode Ag) PropVar) :
    PreFormula (DoxasticMode Ag) PropVar := .mod (believe i) φ
/-- Distinct agents induce distinct knowledge modalities. -/
theorem know_injective : Function.Injective (know (Ag := Ag)) := fun _ _ h ↦ by
  have hw := congrArg DoxasticEnd.word (h : (⟨[_]⟩ : DoxasticEnd Ag) = ⟨[_]⟩)
  injection hw with hhd; injection hhd
/-- Knowledge and belief modalities are distinct for all agents `i, j`. -/
theorem know_ne_believe (i j : Ag) : know i ≠ believe j := fun h ↦ by
  have hw := congrArg DoxasticEnd.word (h : (⟨[.know i]⟩ : DoxasticEnd Ag) = ⟨[.believe j]⟩)
  injection hw with hhd; cases hhd
/-- Veridicality transformation `K_i ⟶ 𝟙 •`. -/
def veridicality (i : Ag) : know i ⟶ 𝟙 (bullet Ag) :=
  (homOfLE (.veridicality i) : (⟨[.know i]⟩ : DoxasticEnd Ag) ⟶ ⟨[]⟩)
/-- Positive introspection transformation `K_i ⟶ K_i ≫ K_i`. -/
def posIntrosp (i : Ag) : know i ⟶ know i ≫ know i :=
  (homOfLE (.posIntrosp i) : (⟨[.know i]⟩ : DoxasticEnd Ag) ⟶ ⟨[.know i, .know i]⟩)
/-- Aristotle's transformation `K_i ⟶ B_i` ("knowledge implies belief"). -/
def aristotle (i : Ag) : know i ⟶ believe i :=
  (homOfLE (.aristotle i) : (⟨[.know i]⟩ : DoxasticEnd Ag) ⟶ ⟨[.believe i]⟩)
/-- Strong introspection transformation `B_i ⟶ B_i ≫ K_i`. -/
def strongIntrosp (i : Ag) : believe i ⟶ believe i ≫ know i :=
  (homOfLE (.strongIntrosp i) : (⟨[.believe i]⟩ : DoxasticEnd Ag) ⟶ ⟨[.believe i, .know i]⟩)
/-- Non-degeneracy: belief is not veridical (`IsEmpty (believe i ⟶ 𝟙 •)`). -/
theorem isEmpty_believe_hom_id (i : Ag) : IsEmpty (believe i ⟶ 𝟙 (bullet Ag)) :=
  ⟨fun (f : (⟨[.believe i]⟩ : DoxasticEnd Ag) ⟶ ⟨[]⟩) ↦
    DoxasticEnd.allKnow_of_rel (leOfHom f) trivial⟩

/-- Epistemic veridicality theorem: `· ⊢ K_i φ → φ @ •`. -/
theorem derives_veridicality (i : Ag) {φ : PreFormula (DoxasticMode Ag) PropVar}
    (hφ : φ.IsWff (bullet Ag)) :
    Derives .emp ((knowFm i φ).plainImp (bullet Ag) φ) (bullet Ag) := by
  have hIff := Derives.modal_id_iff (PropVar := PropVar) hφ; rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism (Derives.modal_map (veridicality i) hφ) (.conjElimLeft hIff)
/-- Epistemic positive introspection theorem: `· ⊢ K_i φ → K_i (K_i φ) @ •`. -/
theorem derives_pos_introspection (i : Ag) {φ : PreFormula (DoxasticMode Ag) PropVar}
    (hφ : φ.IsWff (bullet Ag)) :
    Derives .emp ((knowFm i φ).plainImp (bullet Ag) (knowFm i (knowFm i φ))) (bullet Ag) := by
  have hIff := Derives.modal_comp_iff (PropVar := PropVar) (know i) (know i) hφ
  rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism (Derives.modal_map (posIntrosp i) hφ) (.conjElimRight hIff)
/-- Aristotle's theorem: `· ⊢ K_i φ → B_i φ @ •`. -/
theorem derives_aristotle (i : Ag) {φ : PreFormula (DoxasticMode Ag) PropVar}
    (hφ : φ.IsWff (bullet Ag)) :
    Derives .emp ((knowFm i φ).plainImp (bullet Ag) (believeFm i φ)) (bullet Ag) :=
  Derives.modal_map (aristotle i) hφ
/-- Strong introspection theorem: `· ⊢ B_i φ → K_i (B_i φ) @ •`. -/
theorem derives_strong_introspection (i : Ag) {φ : PreFormula (DoxasticMode Ag) PropVar}
    (hφ : φ.IsWff (bullet Ag)) :
    Derives .emp ((believeFm i φ).plainImp (bullet Ag) (knowFm i (believeFm i φ))) (bullet Ag) := by
  have hIff := Derives.modal_comp_iff (PropVar := PropVar) (believe i) (know i) hφ
  rw [PreFormula.iff_def] at hIff
  exact .hypothetical_syllogism (Derives.modal_map (strongIntrosp i) hφ) (.conjElimRight hIff)
end DoxasticMode

/-! ### Two-mode intuitionistic/classical provability logic -/

/-- Two-element poset `{intMode ≤ clMode}` underlying the two-mode provability mode theory. -/
inductive IntClObj : Type
  /-- Intuitionistic mode `int`. -/
  | intMode
  /-- Classical mode `cl`. -/
  | clMode
  deriving DecidableEq

namespace IntClObj
/-- Preorder on `IntClObj` with unique non-identity arrow `intMode ≤ clMode`. -/
instance instPreorder : Preorder IntClObj where
  le x y := x = .intMode ∨ y = .clMode
  le_refl x := by cases x <;> simp
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
end IntClObj

/-- Two-mode strict 2-category `IntClMode` with cross-mode modality `prov : intMode ⟶ clMode`. -/
abbrev IntClMode : Type := LocallyDiscrete IntClObj

namespace IntClMode
/-- Intuitionistic mode `int`. -/
abbrev intMode : IntClMode := ⟨.intMode⟩
/-- Classical mode `cl`. -/
abbrev clMode : IntClMode := ⟨.clMode⟩
/-- Intuitionistic provability modality `P : intMode ⟶ clMode`. -/
def prov : intMode ⟶ clMode := ⟨homOfLE (Or.inl rfl)⟩
/-- The intuitionistic and classical modes are distinct. -/
theorem intMode_ne_clMode : intMode ≠ clMode := fun h ↦ by cases h
/-- Every hom-type between modes in `IntClMode` has at most one 1-morphism. -/
instance instSubsingletonHom (a b : IntClMode) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ ↦ Discrete.ext (Subsingleton.elim _ _)⟩
/-- There is no modality from `clMode` into `intMode`. -/
instance isEmpty_cl_to_int : IsEmpty (clMode ⟶ intMode) :=
  ⟨fun f ↦ by
    have h : IntClObj.clMode = .intMode ∨ IntClObj.intMode = .clMode := leOfHom f.as; simp at h⟩
/-- Every modality targeting `intMode` originates at `intMode` and equals `𝟙 intMode`. -/
theorem eq_id_of_to_intMode {n : IntClMode} (μ : n ⟶ intMode) :
    ∃ h : n = intMode, h ▸ μ = 𝟙 intMode := by
  rcases n with ⟨_ | _⟩; · exact ⟨rfl, Subsingleton.elim _ _⟩
  · exact isEmptyElim μ
/-- Witness that `⟨P | φ⟩ → φ` need not even be well-formed at `clMode` when `φ wff @ intMode`. -/
theorem exists_wff_int_not_wff_inclusion {PropVar : Type u'} :
    ∃ φ : PreFormula IntClMode PropVar,
      φ.IsWff intMode ∧ ¬ ((PreFormula.mod prov φ).plainImp clMode φ).IsWff clMode := by
  refine ⟨PreFormula.mod (𝟙 intMode) .top, PreFormula.IsWff.top.mod, fun h ↦ ?_⟩
  rcases (PreFormula.isWff_plainImp_iff _ _).mp h with ⟨_, _, hφCl⟩
  exact intMode_ne_clMode ((PreFormula.isWff_mod_iff _ _).mp hφCl).1.symm
end IntClMode

/-- Extended natural deduction over `IntClMode` with Excluded Middle restricted to `clMode`. -/
inductive DerivesIntCl {PropVar : Type u'} :
    PreContext IntClMode PropVar → PreFormula IntClMode PropVar → IntClMode → Prop where
  /-- Context conversion along `EqCx`. -/
  | conv {Γ₁ Γ₂ φ m} : EqCx Γ₁ Γ₂ m → DerivesIntCl Γ₁ φ m → DerivesIntCl Γ₂ φ m
  /-- Assumption rule unlocking `(μ | φ)` across `Θ` via `α : μ ⟶ Θ.locks hΘ`. -/
  | var {Γ n m} (hΓ : PreContext.IsCx Γ m) (μ : n ⟶ m) {φ} (hφ : PreFormula.IsWff φ n)
      {Θ} (hΘ : PreContext.IsExt m Θ n) (α : μ ⟶ Θ.locks hΘ) :
      DerivesIntCl ((Γ.ext μ φ).append Θ) φ n
  /-- Verum introduction. -/
  | top {Γ m} : PreContext.IsCx Γ m → DerivesIntCl Γ .top m
  /-- Falsum elimination. -/
  | botElim {Γ φ m} : DerivesIntCl Γ .bot m → PreFormula.IsWff φ m → DerivesIntCl Γ φ m
  /-- Conjunction introduction. -/
  | conjIntro {Γ φ ψ m} : DerivesIntCl Γ φ m → DerivesIntCl Γ ψ m → DerivesIntCl Γ (.conj φ ψ) m
  /-- Left conjunction elimination. -/
  | conjElimLeft {Γ φ ψ m} : DerivesIntCl Γ (.conj φ ψ) m → DerivesIntCl Γ φ m
  /-- Right conjunction elimination. -/
  | conjElimRight {Γ φ ψ m} : DerivesIntCl Γ (.conj φ ψ) m → DerivesIntCl Γ ψ m
  /-- Left disjunction introduction. -/
  | disjIntroLeft {Γ φ ψ m} :
      DerivesIntCl Γ φ m → PreFormula.IsWff ψ m → DerivesIntCl Γ (.disj φ ψ) m
  /-- Right disjunction introduction. -/
  | disjIntroRight {Γ φ ψ m} :
      PreFormula.IsWff φ m → DerivesIntCl Γ ψ m → DerivesIntCl Γ (.disj φ ψ) m
  /-- Disjunction elimination. -/
  | disjElim {Γ φ ψ C m} : DerivesIntCl Γ (.disj φ ψ) m →
      DerivesIntCl (Γ.ext (𝟙 m) φ) C m → DerivesIntCl (Γ.ext (𝟙 m) ψ) C m → DerivesIntCl Γ C m
  /-- Modal implication introduction. -/
  | impIntro {Γ n m} {μ : n ⟶ m} {φ ψ} :
      DerivesIntCl (Γ.ext μ φ) ψ m → DerivesIntCl Γ (.imp μ φ ψ) m
  /-- Modal implication elimination. -/
  | impElim {Γ n m} {μ : n ⟶ m} {φ ψ} :
      DerivesIntCl Γ (.imp μ φ ψ) m → DerivesIntCl (Γ.lock μ) φ n → DerivesIntCl Γ ψ m
  /-- Modality introduction. -/
  | modIntro {Γ n m} {μ : n ⟶ m} {φ} : DerivesIntCl (Γ.lock μ) φ n → DerivesIntCl Γ (.mod μ φ) m
  /-- Modality elimination. -/
  | modElim {Γ o n m} {ν : o ⟶ n} {μ : n ⟶ m} {φ ψ} :
      DerivesIntCl (Γ.lock μ) (.mod ν φ) n → DerivesIntCl (Γ.ext (ν ≫ μ) φ) ψ m →
      DerivesIntCl Γ ψ m
  /-- Classical Law of Excluded Middle `Γ ⊢ φ ∨ ¬φ @ clMode`, restricted to `IntClMode.clMode`. -/
  | lemCl {Γ φ} : PreContext.IsCx Γ IntClMode.clMode → PreFormula.IsWff φ IntClMode.clMode →
      DerivesIntCl Γ (.disj φ (φ.neg IntClMode.clMode)) IntClMode.clMode

namespace DerivesIntCl
open IntClMode
variable {PropVar : Type u'}

/-- Embedding of intuitionistic multimodal derivations `Derives` into `DerivesIntCl`. -/
theorem of_derives {Γ : PreContext IntClMode PropVar} {φ : PreFormula IntClMode PropVar}
    {m : IntClMode} (h : Derives Γ φ m) : DerivesIntCl Γ φ m := by
  induction h <;> solve
    | exact .conv ‹_› ‹_› | exact .var ‹_› _ ‹_› ‹_› ‹_› | exact .top ‹_› | exact .botElim ‹_› ‹_›
    | exact .conjIntro ‹_› ‹_› | exact .conjElimLeft ‹_› | exact .conjElimRight ‹_›
    | exact .disjIntroLeft ‹_› ‹_› | exact .disjIntroRight ‹_› ‹_› | exact .disjElim ‹_› ‹_› ‹_›
    | exact .impIntro ‹_› | exact .impElim ‹_› ‹_› | exact .modIntro ‹_› | exact .modElim ‹_› ‹_›

/-- Classical decidability of intuitionistic provability: `Γ ⊢ ⟨P | φ⟩ ∨ ¬⟨P | φ⟩ @ clMode`. -/
theorem prov_lem_cl {Γ : PreContext IntClMode PropVar} (hΓ : Γ.IsCx clMode)
    {φ : PreFormula IntClMode PropVar} (hφ : φ.IsWff intMode) :
    DerivesIntCl Γ (.disj (.mod prov φ) ((PreFormula.mod prov φ).neg clMode)) clMode :=
  .lemCl hΓ hφ.mod

/-- Conservativity of `IntClMode.intMode` over pure intuitionistic `Derives`. -/
theorem iff_derives_at_intMode {Γ : PreContext IntClMode PropVar}
    {φ : PreFormula IntClMode PropVar} : DerivesIntCl Γ φ intMode ↔ Derives Γ φ intMode := by
  refine ⟨fun h ↦ ?_, of_derives⟩
  have go {Γ₀ : PreContext IntClMode PropVar} {φ₀ : PreFormula IntClMode PropVar} {m : IntClMode}
      (h₀ : DerivesIntCl Γ₀ φ₀ m) : m = intMode → Derives Γ₀ φ₀ m := by
    induction h₀ with
    | conv heq _ ih => intro hm; exact .conv heq (ih hm)
    | var hΓ μ hφ hΘ α => intro _; exact .var hΓ μ hφ hΘ α
    | top hΓ => intro _; exact .top hΓ
    | botElim _ hφ ih => intro hm; exact .botElim (ih hm) hφ
    | conjIntro _ _ ih₁ ih₂ => intro hm; exact .conjIntro (ih₁ hm) (ih₂ hm)
    | conjElimLeft _ ih => intro hm; exact .conjElimLeft (ih hm)
    | conjElimRight _ ih => intro hm; exact .conjElimRight (ih hm)
    | disjIntroLeft _ hψ ih => intro hm; exact .disjIntroLeft (ih hm) hψ
    | disjIntroRight hφ _ ih => intro hm; exact .disjIntroRight hφ (ih hm)
    | disjElim _ _ _ ihd ihl ihr => intro hm; exact .disjElim (ihd hm) (ihl hm) (ihr hm)
    | impIntro _ ih => intro hm; exact .impIntro (ih hm)
    | @impElim _ _ _ μ _ _ _ _ ih₁ ih₂ =>
      rintro rfl; obtain ⟨rfl, _⟩ := eq_id_of_to_intMode μ; exact .impElim (ih₁ rfl) (ih₂ rfl)
    | @modIntro _ _ _ μ _ _ ih =>
      rintro rfl; obtain ⟨rfl, _⟩ := eq_id_of_to_intMode μ; exact .modIntro (ih rfl)
    | @modElim _ _ _ _ _ μ _ _ _ _ ih₁ ih₂ =>
      rintro rfl; obtain ⟨rfl, _⟩ := eq_id_of_to_intMode μ; exact .modElim (ih₁ rfl) (ih₂ rfl)
    | lemCl _ _ => rintro ⟨⟩
  exact go h rfl

private def evalCl : PreFormula IntClMode PropVar → Prop
  | .var _ | .bot => False | .top => True
  | .disj A B => evalCl A ∨ evalCl B | .conj A B => evalCl A ∧ evalCl B
  | @PreFormula.imp _ _ _ d _ _ A B =>
    (match d.as with | .intMode => Derives .emp A intMode | .clMode => evalCl A) → evalCl B
  | @PreFormula.mod _ _ _ d _ _ A =>
    match d.as with | .intMode => Derives .emp A intMode | .clMode => evalCl A
private def evalAssump {d c : IntClMode} (_ : d ⟶ c) (A : PreFormula IntClMode PropVar) : Prop :=
  match d.as with | .intMode => Derives .emp A intMode | .clMode => evalCl A
private def evalCtx : PreContext IntClMode PropVar → Prop
  | .emp => True | .lock Γ _ => evalCtx Γ | .ext Γ μ A => evalCtx Γ ∧ evalAssump μ A
private theorem evalCtx_append (Γ Θ : PreContext IntClMode PropVar) :
    evalCtx (Γ.append Θ) ↔ evalCtx Γ ∧ evalCtx Θ := by
  induction Θ with
  | emp => simp [evalCtx]
  | ext _ _ _ ih => simp [PreContext.append_ext, evalCtx, ih, and_assoc]
  | lock _ _ ih => simp [PreContext.append_lock, evalCtx, ih]
private theorem evalCtx_eqCx {Γ₁ Γ₂ : PreContext IntClMode PropVar} {m : IntClMode}
    (h : EqCx Γ₁ Γ₂ m) : evalCtx Γ₁ ↔ evalCtx Γ₂ := by
  induction h with
  | refl | lockId | lockComp => exact Iff.rfl
  | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext _ _ _ ih => simp [evalCtx, ih] | lock _ _ ih => exact ih
private theorem strip_cl_lock {Γ : PreContext IntClMode PropVar} {m : IntClMode}
    (hΓ : Γ.IsCx m) (hm : m = clMode) (hE : evalCtx Γ) (μ : intMode ⟶ clMode)
    {A : PreFormula IntClMode PropVar} (hD : Derives (Γ.lock μ) A intMode) :
    Derives .emp A intMode := by
  induction hΓ generalizing A with
  | emp => exact (Derives.emp_lock_iff μ).mp hD
  | @lock _ _ m₀ hΓ₀ ξ ih =>
    subst hm; rcases m₀ with ⟨_ | _⟩
    · exact isEmptyElim ξ
    · have hD' := Derives.conv (EqCx.lockComp hΓ₀ ξ μ) hD
      rw [Subsingleton.elim (μ ≫ ξ) μ] at hD'; exact ih rfl hE hD'
  | @ext Γ₀ d _ hΓ₀ μ₀ B _ ih =>
    subst hm; rcases hE with ⟨hE₀, hB⟩
    have hD' : Derives ((Γ₀.ext μ₀ B).append (PreContext.emp.lock μ)) A intMode := by
      simpa [PreContext.append_lock] using hD
    rcases d with ⟨_ | _⟩
    · have hμ : μ₀ = μ := Subsingleton.elim _ _; subst hμ
      have hCut := Derives.cut (Derives.weaken_emp (hΓ₀.lock μ₀) hB) hD'
      exact ih rfl hE₀ (by simpa [PreContext.append_lock] using hCut)
    · have hStr := Derives.strengthen_unreachable hD'
      exact ih rfl hE₀ (by simpa [PreContext.append_lock] using hStr)
private theorem evalCl_of_derivesIntCl {Γ : PreContext IntClMode PropVar}
    {A : PreFormula IntClMode PropVar} {m : IntClMode}
    (h : DerivesIntCl Γ A m) (hm : m = clMode) (hE : evalCtx Γ) : evalCl A := by
  induction h with
  | conv heq _ ih => exact ih hm ((evalCtx_eqCx heq).mpr hE)
  | var _ _ _ _ _ => subst hm; rw [evalCtx_append] at hE; exact hE.1.2
  | top _ => trivial
  | botElim _ _ ih => exact False.elim (ih hm hE)
  | conjIntro _ _ ih₁ ih₂ => exact ⟨ih₁ hm hE, ih₂ hm hE⟩
  | conjElimLeft _ ih => exact (ih hm hE).1
  | conjElimRight _ ih => exact (ih hm hE).2
  | disjIntroLeft _ _ ih => exact Or.inl (ih hm hE)
  | disjIntroRight _ _ ih => exact Or.inr (ih hm hE)
  | disjElim _ _ _ ihd ihl ihr =>
    subst hm; exact (ihd rfl hE).elim (fun hL ↦ ihl rfl ⟨hE, hL⟩) (fun hR ↦ ihr rfl ⟨hE, hR⟩)
  | @impIntro _ d _ _ _ _ _ ih => subst hm; rcases d with ⟨_ | _⟩ <;> exact fun hA ↦ ih rfl ⟨hE, hA⟩
  | @impElim _ d _ μ _ _ _ harg ih₁ ih₂ =>
    subst hm; rcases d with ⟨_ | _⟩
    · have hArgD := iff_derives_at_intMode.mp harg
      exact (ih₁ rfl hE) (strip_cl_lock (PreContext.isCx_lock_iff.mp hArgD.isCx).2 rfl hE μ hArgD)
    · exact (ih₁ rfl hE) (ih₂ rfl hE)
  | @modIntro _ d _ μ _ hbody ih =>
    subst hm; rcases d with ⟨_ | _⟩
    · have hBodyD := iff_derives_at_intMode.mp hbody
      exact strip_cl_lock (PreContext.isCx_lock_iff.mp hBodyD.isCx).2 rfl hE μ hBodyD
    · exact ih rfl hE
  | @modElim _ o n _ ν μ _ _ hmaj _ ihmaj ihmin =>
    subst hm; refine ihmin rfl ⟨hE, ?_⟩; rcases n with ⟨_ | _⟩
    · obtain ⟨rfl, rfl⟩ := eq_id_of_to_intMode ν
      have hMajD := iff_derives_at_intMode.mp hmaj
      have hMod := strip_cl_lock (PreContext.isCx_lock_iff.mp hMajD.isCx).2 rfl hE μ hMajD
      have hIff := Derives.modal_id_iff ((PreFormula.isWff_mod_iff _ _).mp hMod.isWff).2
      rw [PreFormula.iff_def] at hIff; exact .modusPonens (.conjElimLeft hIff) hMod
    · rcases o with ⟨_ | _⟩ <;> exact ihmaj rfl hE
  | lemCl _ _ => rw [PreFormula.neg_def, PreFormula.plainImp_def]; exact Classical.em _

/-- Reflection under the provability modality `P`: `· ⊢ ⟨P | φ⟩ @ clMode` in the classical mode is
equivalent to intuitionistic provability `· ⊢ φ @ intMode`. -/
theorem mod_prov_iff_derives {φ : PreFormula IntClMode PropVar} :
    DerivesIntCl .emp (.mod prov φ) clMode ↔ Derives .emp φ intMode :=
  ⟨fun h ↦ evalCl_of_derivesIntCl h rfl (by trivial),
   fun h ↦ of_derives (.necessitation prov h)⟩
end DerivesIntCl

end MultimodalLogic
end Papers.arxiv_2211_06217
end
