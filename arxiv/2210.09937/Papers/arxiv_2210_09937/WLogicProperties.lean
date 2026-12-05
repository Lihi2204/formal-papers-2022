module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, "Wijesekera-style
   constructive modal logics", arXiv:2210.09937, https://arxiv.org/abs/2210.09937. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09937.Syntax
public import Papers.arxiv_2210_09937.Propositional
public import Papers.arxiv_2210_09937.ClassicalHilbert
public import Papers.arxiv_2210_09937.ConstructiveHilbert
public import Papers.arxiv_2210_09937.ConstructiveSequent

import Papers.arxiv_2210_09937.ConstructiveSequentEquiv
import Mathlib.Data.Multiset.ZeroCons

/-!
# Proof-Theoretic and Metatheoretic Properties of Wijesekera-Style Modal Logics

Proof-theoretic and algebraic metatheorems for all fourteen Wijesekera-style constructive modal
logics (`WM` through `WKT`) studied in Tiziano Dalmonte, *Wijesekera-style constructive modal
logics* (`arXiv:2210.09937`, Sec. 3, Sec. 3.2, and Sec. 5; see `CraigInterpolation.lean` for
Sec. 3.3 Craig interpolation):

1. Equivalence between the fourteen classical modal logics `ClassicalProvable L` and the axiomatic
   extensions `WLPlusEMDualProvable L` (`WL + (A ∨ ¬A) + (□A ∨ ◇¬A)`).
2. Syntactic sequent inversions establishing consistency of `0 ⇒`, the constructive disjunction
   property `wlProvable_or_iff`, and unprovability of `p ∨ ¬p`, `□p ∨ ◇¬p`, and `C◇`
   (`◇(p ∨ q) → ◇p ∨ ◇q`, for `p ≠ q`) across all fourteen W-logics.
3. Conservativity of all fourteen W-logics over intuitionistic propositional logic (`IPL`) via the
   modal-erasure translation `Form.eraseModal` (Simpson's first requirement).
4. Mutual non-interdefinability of `□` and `◇` and strict weakness of `WL + (A ∨ ¬A)`
   (`WLPlusEMProvable L`) relative to classical `L` via a four-element Boolean modal algebra
   refuting `□p ∨ ◇¬p`, `¬◇¬p → □p`, and `¬□¬p → ◇p` (Simpson's fourth and fifth requirements).

## Main declarations

- `Papers.arxiv_2210_09937.classicalProvable_iff_wlPlusEMDual`: equivalence between
  `ClassicalProvable L A` and `WLPlusEMDualProvable L A`.
- `Papers.arxiv_2210_09937.not_wSeqDeriv_zero_none`: consistency of the empty sequent `0 ⇒`.
- `Papers.arxiv_2210_09937.wSeqProvable_zero_or_iff`: disjunctive inversion on `0 ⇒ A ∨ B`.
- `Papers.arxiv_2210_09937.not_wlProvable_em`,
  `Papers.arxiv_2210_09937.not_wlProvable_dualOr`,
  `Papers.arxiv_2210_09937.not_wSeqProvable_cDia`,
  `Papers.arxiv_2210_09937.not_wlProvable_cDia`: syntactic unprovability of `p ∨ ¬p`,
  `□p ∨ ◇¬p`, and `◇(p ∨ q) → ◇p ∨ ◇q` (`p ≠ q`).
- `Papers.arxiv_2210_09937.wlProvable_or_iff`: disjunction property for `WLProvable L`.
- `Papers.arxiv_2210_09937.Form.isModalFree`, `Papers.arxiv_2210_09937.Form.eraseModal`,
  `Papers.arxiv_2210_09937.WLProvable.iplProves_eraseModal`,
  `Papers.arxiv_2210_09937.wlProvable_iff_iplProves_of_isModalFree`: modal erasure and
  conservativity over `IPL`.
- `Papers.arxiv_2210_09937.WLPlusEMProvable`,
  `Papers.arxiv_2210_09937.not_wlPlusEMProvable_dualOr`,
  `Papers.arxiv_2210_09937.not_wlProvable_box_biimp_neg_dia_neg`,
  `Papers.arxiv_2210_09937.not_wlProvable_dia_biimp_neg_box_neg`,
  `Papers.arxiv_2210_09937.wlPlusEM_strictly_weaker_than_classical`: independence of `□A ∨ ◇¬A`
  over `WL + (A ∨ ¬A)` and non-interdefinability of `□` and `◇`.

## Source correspondence

- Unprovability of `C◇` in `G_{WL}` and `WL` (Sec. 3, Sec. 3.1): `not_wSeqProvable_cDia`,
  `not_wlProvable_cDia`.
- Classical bridge, non-classical separation, and disjunction property (Sec. 3.2):
  `classicalProvable_iff_wlPlusEMDual`, `not_wlProvable_em`, `not_wlProvable_dualOr`,
  `wlProvable_or_iff`.
- Simpson's requirements: conservativity over `IPL`, modality independence, and failure of
  `WL + (A ∨ ¬A) = L` without `□A ∨ ◇¬A` (Sec. 5): `wlProvable_iff_iplProves_of_isModalFree`,
  `not_wlProvable_box_biimp_neg_dia_neg`, `not_wlProvable_dia_biimp_neg_box_neg`,
  `not_wlPlusEMProvable_dualOr`, `wlPlusEM_strictly_weaker_than_classical`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Classical Modal Logics as Extensions of W-Logics -/

section ClassicalBridge

private lemma hasEffectiveP_of_hasAxiomP {L : ModalSystem} (h : L.hasAxiomP = true) :
    L.hasEffectiveP = true := by
  simp only [ModalSystem.hasEffectiveP_def, h, Bool.true_or]

private lemma hasEffectiveP_of_hasDirectP {L : ModalSystem} (h : L.hasDirectP = true) :
    L.hasEffectiveP = true := by
  cases L <;> first | exact absurd h (by decide) | decide

private lemma hasEffectiveD_of_hasD {L : ModalSystem} (h : L.hasD = true) :
    L.hasEffectiveD = true := by
  simp only [ModalSystem.hasEffectiveD_def, h, Bool.true_or]

/-- Equivalence between classical modal Hilbert provability `ClassicalProvable L A` and the
constructive extension `WLPlusEMDualProvable L A` (`WL + (A ∨ ¬A) + (□A ∨ ◇¬A)`). -/
theorem classicalProvable_iff_wlPlusEMDual {Atm : Type u} {L : ModalSystem} {A : Form Atm} :
    ClassicalProvable L A ↔ WLPlusEMDualProvable L A := by
  constructor
  · intro h
    induction h with
    | axI1 a b => exact .axI1 a b
    | axI2 a b c => exact .axI2 a b c
    | axC1 a b => exact .axC1 a b
    | axC2 a b => exact .axC2 a b
    | axC3 a b => exact .axC3 a b
    | axD1 a b => exact .axD1 a b
    | axD2 a b => exact .axD2 a b
    | axD3 a b c => exact .axD3 a b c
    | axEFQ a => exact .axEFQ a
    | axEM a => exact .axEM a
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axDual a => exact WLPlusEMDualProvable.axDual a
    | monBox _ ih => exact .monBox ih
    | monDia _ ih => exact .monDia ih
    | axNBox hN => exact .axNBox hN
    | axCBox hC a b => exact .axCBox hC a b
    | axPBox hP =>
      exact WLPlusEMDualProvable.of_wl (WLProvable.axPBox (hasEffectiveP_of_hasAxiomP hP))
    | axD hD a =>
      exact WLPlusEMDualProvable.of_wl
        (WLProvable.axD_of_hasEffectiveD (hasEffectiveD_of_hasD hD) a)
    | axTBox hT a => exact .axTBox hT a
  · intro h
    induction h with
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | axI1 a b => exact .axI1 a b
    | axI2 a b c => exact .axI2 a b c
    | axC1 a b => exact .axC1 a b
    | axC2 a b => exact .axC2 a b
    | axC3 a b => exact .axC3 a b
    | axD1 a b => exact .axD1 a b
    | axD2 a b => exact .axD2 a b
    | axD3 a b c => exact .axD3 a b c
    | axEFQ a => exact .axEFQ a
    | axDualAnd a => exact ClassicalProvable.axDualAnd a
    | monBox _ ih => exact .monBox ih
    | monDia _ ih => exact .monDia ih
    | axNBox hN => exact .axNBox hN
    | axCBox hC a b => exact .axCBox hC a b
    | axKDia hC a b => exact ClassicalProvable.axKDia hC a b
    | axPDia hP => exact ClassicalProvable.axPDia (hasEffectiveP_of_hasDirectP hP)
    | axD hD a => exact .axD hD a
    | axTBox hT a => exact .axTBox hT a
    | axTDia hT a => exact ClassicalProvable.axTDia hT a
    | axEM a => exact .axEM a
    | axDualOr a => exact ClassicalProvable.axDualOr a

end ClassicalBridge

/-! ### Syntactic Inversions, Separation Results, Disjunction Property, and Unprovability of `C◇` -/

section SyntacticInversions

private lemma mem_zero_eq_absurd {α : Type u} {x : α} {s : Multiset α}
    (h : (0 : Multiset α) = x ::ₘ s) : False := by
  have hx : x ∈ (0 : Multiset α) := h ▸ Multiset.mem_cons_self x s
  exact Multiset.notMem_zero x hx

private lemma eq_zero_of_boxMultiset_add_eq_zero {Atm : Type u} {Λ Γ' : Multiset (Form Atm)}
    (h : (0 : Multiset (Form Atm)) = boxMultiset Λ + Γ') : Λ = 0 := by
  by_contra hΛ
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hΛ
  have hmem : Form.box B ∈ (0 : Multiset (Form Atm)) :=
    h ▸ Multiset.mem_add.mpr (Or.inl (mem_boxMultiset.mpr ⟨B, hB, rfl⟩))
  exact Multiset.notMem_zero (Form.box B) hmem

private lemma eq_of_singleton_eq_cons {α : Type u} {a b : α} {s : Multiset α}
    (h : ({a} : Multiset α) = b ::ₘ s) : b = a ∧ s = 0 := by
  refine ⟨Multiset.mem_singleton.mp (h ▸ Multiset.mem_cons_self b s), ?_⟩
  have hc := congrArg Multiset.card h
  rw [Multiset.card_singleton, Multiset.card_cons] at hc
  exact Multiset.card_eq_zero.mp (by omega)

private lemma singleton_eq_cons_cons_absurd {α : Type u} {a b c : α} {s : Multiset α}
    (h : ({a} : Multiset α) = b ::ₘ c ::ₘ s) : False := by
  have hc := congrArg Multiset.card h
  rw [Multiset.card_singleton, Multiset.card_cons, Multiset.card_cons] at hc
  omega

private lemma eq_zero_of_singleton_eq_boxMultiset_add {Atm : Type u} {M : Form Atm}
    {Λ Γ' : Multiset (Form Atm)} (hnotBox : ∀ B, M ≠ .box B)
    (h : ({M} : Multiset (Form Atm)) = boxMultiset Λ + Γ') : Λ = 0 := by
  by_contra hΛ
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hΛ
  have hmem : Form.box B ∈ ({M} : Multiset (Form Atm)) :=
    h ▸ Multiset.mem_add.mpr (Or.inl (mem_boxMultiset.mpr ⟨B, hB, rfl⟩))
  exact hnotBox B (Multiset.mem_singleton.mp hmem).symm

/-- The empty sequent `0 ⇒` is not derivable in `WSeqDeriv L` for any modal system `L`. -/
theorem not_wSeqDeriv_zero_none {Atm : Type u} {L : ModalSystem} :
    WSeqDeriv L (0 : Multiset (Form Atm)) none → False := by
  intro d
  suffices h : ∀ n : ℕ, ∀ d' : WSeqDeriv L (0 : Multiset (Form Atm)) none,
      d'.height ≤ n → False from h d.height d le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d' hd
    generalize hΓ : (0 : Multiset (Form Atm)) = Γ at d'
    generalize hΔ : (none : Option (Form Atm)) = Δ at d'
    cases d' with
    | init _ _ | impR _ | andR _ | orR₁ _ | orR₂ _ | mBox _ _ _ | mDia _ _ _
    | cBox _ _ _ _ _ | cDia _ _ _ _ _ | kBox _ _ _ _ _ | kDia _ _ _ _ _
    | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
      cases hΔ
    | botL _ _ | impL _ _ | andL _ | orL _ _ | dualAndM _ _ _ _ | dualAndC _ _ _ _ _
    | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
      exact mem_zero_eq_absurd hΓ
    | cdBox _ _ Λ Γ' _ d₀ =>
      simp only [WSeqDeriv.height_cdBox] at hd
      have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
      subst hΛ
      exact ih d₀.height (by omega) d₀ le_rfl

private lemma not_wSeqDeriv_zero_var {Atm : Type u} {L : ModalSystem} (p : Atm) :
    WSeqDeriv L (0 : Multiset (Form Atm)) (some (.var p)) → False := by
  intro d
  generalize hΓ : (0 : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (.var p) : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
    exact mem_zero_eq_absurd hΓ
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mBox _ _ _ | mDia _ _ _
  | kBox _ _ _ _ _ | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _
  | tDia _ _ _ =>
    cases hΔ
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_singleton_var_bot {Atm : Type u} {L : ModalSystem} (p : Atm) :
    WSeqDeriv L ({.var p} : Multiset (Form Atm)) (some .bot) → False := by
  intro d
  generalize hΓ : ({.var p} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (.bot : Form Atm)) = Δ at d
  cases d with
  | init _ _ | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mBox _ _ _ | mDia _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | kBox _ _ _ _ _ | kDia _ _ _ _ _
  | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | botL _ _ | impL _ _ | andL _ | orL _ _ | dualAndM _ _ _ _ | dualAndC _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_zero_neg_var {Atm : Type u} {L : ModalSystem} (p : Atm) :
    WSeqDeriv L (0 : Multiset (Form Atm)) (some (Form.var p).neg) → False := by
  intro d
  generalize hΓ : (0 : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (Form.var p).neg) = Δ at d
  rw [Form.neg_def] at hΔ
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
    exact mem_zero_eq_absurd hΓ
  | andR _ _ | orR₁ _ | orR₂ _ | mBox _ _ _ | mDia _ _ _ | kBox _ _ _ _ _
  | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | impR d₀ =>
    cases hΔ
    rw [← hΓ, Multiset.cons_zero] at d₀
    exact not_wSeqDeriv_singleton_var_bot p d₀
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_zero_box_var {Atm : Type u} {L : ModalSystem} (p : Atm) :
    WSeqDeriv L (0 : Multiset (Form Atm)) (some (Form.box (.var p))) → False := by
  intro d
  generalize hΓ : (0 : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (Form.box (.var p))) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | mBox _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
    exact mem_zero_eq_absurd hΓ
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mDia _ _ _
  | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | kBox _ _ Λ Γ' d₀ =>
    cases hΔ
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_var p d₀
  | nBox _ _ _ d₀ =>
    cases hΔ
    exact not_wSeqDeriv_zero_var p d₀
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_zero_dia_neg_var {Atm : Type u} {L : ModalSystem} (p : Atm) :
    WSeqDeriv L (0 : Multiset (Form Atm)) (some (Form.dia (Form.var p).neg)) → False := by
  intro d
  generalize hΓ : (0 : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (Form.dia (Form.var p).neg)) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | mDia _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dRule _ _ _ _ | dBox _ _ _ _
  | tBox _ _ _ _ =>
    exact mem_zero_eq_absurd hΓ
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mBox _ _ _
  | kBox _ _ _ _ _ | nBox _ _ _ _ =>
    cases hΔ
  | pDia _ _ d₀ =>
    cases hΔ
    exact not_wSeqDeriv_zero_neg_var p d₀
  | cdRule _ _ Λ Γ' d₀ =>
    cases hΔ
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_neg_var p d₀
  | tDia _ _ d₀ =>
    cases hΔ
    rw [← hΓ] at d₀
    exact not_wSeqDeriv_zero_neg_var p d₀
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

/-- Syntactic disjunctive inversion on empty-antecedent sequents `0 ⇒ A ∨ B`. -/
theorem wSeqProvable_zero_or_iff {Atm : Type u} {L : ModalSystem} {A B : Form Atm} :
    WSeqProvable L 0 (some (A.or B)) ↔ WSeqProvable L 0 (some A) ∨ WSeqProvable L 0 (some B) := by
  constructor
  · rintro ⟨d⟩
    generalize hΓ : (0 : Multiset (Form Atm)) = Γ at d
    generalize hΔ : (some (A.or B)) = Δ at d
    cases d with
    | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | dualAndM _ _ _ _
    | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
    | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
      exact absurd (mem_zero_eq_absurd hΓ) False.elim
    | impR _ | andR _ _ | mBox _ _ _ | mDia _ _ _ | kBox _ _ _ _ _
    | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
      cases hΔ
    | orR₁ d₀ =>
      cases hΔ
      exact Or.inl ⟨d₀⟩
    | orR₂ d₀ =>
      cases hΔ
      exact Or.inr ⟨d₀⟩
    | cdBox _ _ Λ Γ' _ d₀ =>
      have hΛ := eq_zero_of_boxMultiset_add_eq_zero hΓ
      subst hΛ
      exact False.elim (not_wSeqDeriv_zero_none d₀)
  · rintro (h | h) <;> obtain ⟨d⟩ := h
    · exact ⟨.orR₁ d⟩
    · exact ⟨.orR₂ d⟩

/-- Excluded middle `p ∨ ¬p` is unprovable in `WLProvable L` for every modal system `L`. -/
theorem not_wlProvable_em {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLProvable L ((Form.var p).or (Form.var p).neg) := by
  intro h
  have hSeq := wSeqProvable_nil_some_iff.mpr h
  rcases wSeqProvable_zero_or_iff.mp hSeq with h' | h' <;> obtain ⟨d⟩ := h'
  · exact not_wSeqDeriv_zero_var p d
  · exact not_wSeqDeriv_zero_neg_var p d

/-- Disjunctive modal duality `□p ∨ ◇¬p` is unprovable in `WLProvable L` for every `L`. -/
theorem not_wlProvable_dualOr {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLProvable L ((Form.box (.var p)).or (Form.dia (Form.var p).neg)) := by
  intro h
  have hSeq := wSeqProvable_nil_some_iff.mpr h
  rcases wSeqProvable_zero_or_iff.mp hSeq with h' | h' <;> obtain ⟨d⟩ := h'
  · exact not_wSeqDeriv_zero_box_var p d
  · exact not_wSeqDeriv_zero_dia_neg_var p d

/-- Disjunction property for `WLProvable L`: `⊢_{WL} A ∨ B` holds iff `⊢_{WL} A` or `⊢_{WL} B`. -/
theorem wlProvable_or_iff {Atm : Type u} {L : ModalSystem} {A B : Form Atm} :
    WLProvable L (A.or B) ↔ WLProvable L A ∨ WLProvable L B := by
  rw [← wSeqProvable_nil_some_iff, ← wSeqProvable_nil_some_iff, ← wSeqProvable_nil_some_iff]
  exact wSeqProvable_zero_or_iff

private lemma not_wSeqDeriv_singleton_var_none {Atm : Type u} {L : ModalSystem} (q : Atm) :
    WSeqDeriv L ({.var q} : Multiset (Form Atm)) none → False := by
  intro d
  generalize hΓ : ({.var q} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (none : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mBox _ _ _ | mDia _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | kBox _ _ _ _ _ | kDia _ _ _ _ _
  | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | botL _ _ | impL _ _ | andL _ | orL _ _ | dualAndM _ _ _ _ | dualAndC _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_singleton_var_var {Atm : Type u} {L : ModalSystem} {q r : Atm}
    (hqr : r ≠ q) : WSeqDeriv L ({.var q} : Multiset (Form Atm)) (some (.var r)) → False := by
  intro d
  generalize hΓ : ({.var q} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (.var r) : Option (Form Atm)) = Δ at d
  cases d with
  | init _ s =>
    cases hΔ
    have hs := Form.var.inj (Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _))
    exact hqr hs
  | botL _ _ | impL _ _ | andL _ | orL _ _ | mBox _ _ _ | mDia _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dRule _ _ _ _ | dBox _ _ _ _
  | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | kBox _ _ _ _ _ | nBox _ _ _ _
  | pDia _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_or_var_none {Atm : Type u} {L : ModalSystem} (p q : Atm) :
    WSeqDeriv L ({(Form.var p).or (.var q)} : Multiset (Form Atm)) none → False := by
  intro d
  generalize hΓ : ({(Form.var p).or (.var q)} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (none : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mBox _ _ _ | mDia _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | kBox _ _ _ _ _ | kDia _ _ _ _ _
  | nBox _ _ _ _ | pDia _ _ _ | dRule _ _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | botL _ _ | impL _ _ | andL _ | dualAndM _ _ _ _ | dualAndC _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dBox _ _ _ _ | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | orL d₁ _ =>
    subst hΔ
    obtain ⟨hEq, h0⟩ := eq_of_singleton_eq_cons hΓ
    obtain ⟨rfl, rfl⟩ := Form.or.inj hEq
    subst h0
    rw [Multiset.cons_zero] at d₁
    exact not_wSeqDeriv_singleton_var_none p d₁
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_or_var_var {Atm : Type u} {L : ModalSystem} {p q r : Atm}
    (hr : r ≠ p ∨ r ≠ q) :
    WSeqDeriv L ({(Form.var p).or (.var q)} : Multiset (Form Atm)) (some (.var r)) → False := by
  intro d
  generalize hΓ : ({(Form.var p).or (.var q)} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (.var r) : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | mBox _ _ _ | mDia _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | cDia _ _ _ _ _ | dualAndC _ _ _ _ _ | kDia _ _ _ _ _
  | dualAndK _ _ _ _ _ | nDia _ _ _ _ | pBox _ _ _ _ | dRule _ _ _ _ | dBox _ _ _ _
  | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | kBox _ _ _ _ _ | nBox _ _ _ _
  | pDia _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | orL d₁ d₂ =>
    cases hΔ
    obtain ⟨hEq, h0⟩ := eq_of_singleton_eq_cons hΓ
    obtain ⟨rfl, rfl⟩ := Form.or.inj hEq
    subst h0
    rw [Multiset.cons_zero] at d₁ d₂
    rcases hr with hrp | hrq
    · exact not_wSeqDeriv_singleton_var_var hrp d₁
    · exact not_wSeqDeriv_singleton_var_var hrq d₂
  | cdBox _ _ Λ Γ' _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_dia_or_boxMultiset_none {Atm : Type u} {L : ModalSystem}
    {p q : Atm} {A : Form Atm} {Λ Γ' : Multiset (Form Atm)}
    (hΓ : ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm)) =
      .dia A ::ₘ (boxMultiset Λ + Γ'))
    (d₀ : WSeqDeriv L (A ::ₘ Λ) none) : False := by
  obtain ⟨hEq, hRest⟩ := eq_of_singleton_eq_cons hΓ
  have hA := Form.dia.inj hEq
  have hΛ := eq_zero_of_boxMultiset_add_eq_zero hRest.symm
  subst hA; subst hΛ
  rw [Multiset.cons_zero] at d₀
  exact not_wSeqDeriv_or_var_none p q d₀

private lemma not_wSeqDeriv_dia_or_cons_none {Atm : Type u} {L : ModalSystem}
    {p q : Atm} {A : Form Atm} {Γ' : Multiset (Form Atm)}
    (hΓ : ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm)) = .dia A ::ₘ Γ')
    (d₀ : WSeqDeriv L {A} none) : False := by
  obtain ⟨hEq, _⟩ := eq_of_singleton_eq_cons hΓ
  have hA := Form.dia.inj hEq
  subst hA
  exact not_wSeqDeriv_or_var_none p q d₀

private lemma not_wSeqDeriv_dia_or_var {Atm : Type u} {L : ModalSystem} (p q r : Atm) :
    WSeqDeriv L ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm)) (some (.var r)) →
      False := by
  intro d
  generalize hΓ : ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (.var r) : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | mBox _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | dualAndC _ _ _ _ _ | pBox _ _ _ _ | dRule _ _ _ _ | dBox _ _ _ _
  | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | mDia _ _ _ | cDia _ _ _ _ _ | kBox _ _ _ _ _
  | kDia _ _ _ _ _ | nBox _ _ _ _ | pDia _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | dualAndK _ _ _ _ _ d₀ => exact not_wSeqDeriv_dia_or_boxMultiset_none hΓ d₀
  | nDia _ _ _ _ d₀ => exact not_wSeqDeriv_dia_or_cons_none hΓ d₀
  | cdBox _ _ Λ _ _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

private lemma not_wSeqDeriv_dia_or_dia_var {Atm : Type u} {L : ModalSystem} {p q r : Atm}
    (hr : r ≠ p ∨ r ≠ q) :
    WSeqDeriv L ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm))
      (some (.dia (.var r))) → False := by
  intro d
  generalize hΓ : ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm)) = Γ at d
  generalize hΔ : (some (.dia (.var r)) : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | mBox _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | dualAndC _ _ _ _ _ | pBox _ _ _ _ | dRule _ _ _ _ | dBox _ _ _ _
  | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | impR _ | andR _ _ | orR₁ _ | orR₂ _ | kBox _ _ _ _ _ | nBox _ _ _ _ =>
    cases hΔ
  | mDia _ _ d₀ =>
    cases hΔ
    obtain ⟨hEq, _⟩ := eq_of_singleton_eq_cons hΓ
    have hA := Form.dia.inj hEq
    subst hA
    exact not_wSeqDeriv_or_var_var hr d₀
  | cDia _ _ Λ _ d₀ | kDia _ _ Λ _ d₀ =>
    cases hΔ
    obtain ⟨hEq, hRest⟩ := eq_of_singleton_eq_cons hΓ
    have hA := Form.dia.inj hEq
    have hΛ := eq_zero_of_boxMultiset_add_eq_zero hRest.symm
    subst hA; subst hΛ
    rw [Multiset.cons_zero] at d₀
    exact not_wSeqDeriv_or_var_var hr d₀
  | dualAndK _ _ _ _ _ d₀ => exact not_wSeqDeriv_dia_or_boxMultiset_none hΓ d₀
  | nDia _ _ _ _ d₀ => exact not_wSeqDeriv_dia_or_cons_none hΓ d₀
  | pDia _ _ d₀ =>
    cases hΔ
    exact not_wSeqDeriv_zero_var r d₀
  | cdRule _ _ Λ _ d₀ =>
    cases hΔ
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_var r d₀
  | tDia _ _ d₀ =>
    cases hΔ
    rw [← hΓ] at d₀
    exact not_wSeqDeriv_dia_or_var p q r d₀
  | cdBox _ _ Λ _ _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

/-- Syntactic unprovability of the `C◇` sequent `◇(p ∨ q) ⇒ ◇p ∨ ◇q` in `WSeqProvable L` for
distinct atoms `p ≠ q` across all fourteen constructive modal systems `L`. -/
theorem not_wSeqProvable_cDia {Atm : Type u} (L : ModalSystem) {p q : Atm} (hpq : p ≠ q) :
    ¬ WSeqProvable L ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm))
      (some ((Form.dia (.var p)).or (Form.dia (.var q)))) := by
  rintro ⟨d⟩
  generalize hΓ : ({.dia ((Form.var p).or (.var q))} : Multiset (Form Atm)) = Γ at d
  generalize hΔ :
    (some ((Form.dia (.var p)).or (Form.dia (.var q))) : Option (Form Atm)) = Δ at d
  cases d with
  | init _ _ | botL _ _ | impL _ _ | andL _ | orL _ _ | mBox _ _ _ | dualAndM _ _ _ _
  | cBox _ _ _ _ _ | dualAndC _ _ _ _ _ | pBox _ _ _ _ | dRule _ _ _ _ | dBox _ _ _ _
  | tBox _ _ _ _ =>
    cases Multiset.mem_singleton.mp (hΓ ▸ Multiset.mem_cons_self _ _)
  | impR _ | andR _ _ | mDia _ _ _ | cDia _ _ _ _ _ | kBox _ _ _ _ _ | kDia _ _ _ _ _
  | nBox _ _ _ _ | pDia _ _ _ | cdRule _ _ _ _ _ | tDia _ _ _ =>
    cases hΔ
  | orR₁ d₀ =>
    cases hΔ
    rw [← hΓ] at d₀
    exact not_wSeqDeriv_dia_or_dia_var (Or.inr hpq) d₀
  | orR₂ d₀ =>
    cases hΔ
    rw [← hΓ] at d₀
    exact not_wSeqDeriv_dia_or_dia_var (Or.inl hpq.symm) d₀
  | dualAndK _ _ _ _ _ d₀ => exact not_wSeqDeriv_dia_or_boxMultiset_none hΓ d₀
  | nDia _ _ _ _ d₀ => exact not_wSeqDeriv_dia_or_cons_none hΓ d₀
  | cdBox _ _ Λ _ _ d₀ =>
    have hΛ := eq_zero_of_singleton_eq_boxMultiset_add (by rintro _ ⟨⟩) hΓ
    subst hΛ
    exact not_wSeqDeriv_zero_none d₀

/-- The distribution axiom `C◇` (`◇(p ∨ q) → ◇p ∨ ◇q`) is unprovable in `WLProvable L` for
distinct atoms `p ≠ q` across all fourteen constructive W-logics `L`. -/
theorem not_wlProvable_cDia {Atm : Type u} (L : ModalSystem) {p q : Atm} (hpq : p ≠ q) :
    ¬ WLProvable L ((Form.dia ((Form.var p).or (Form.var q))).imp
      ((Form.dia (.var p)).or (Form.dia (.var q)))) := by
  intro h
  exact not_wSeqProvable_cDia L hpq (wSeqProvable_singleton_some_iff.mpr h)

end SyntacticInversions

/-! ### Modal Erasure and Conservativity Over Intuitionistic Propositional Logic -/

namespace Form

section ModalErasure

variable {Atm : Type u}

/-- Boolean classifier testing whether a formula contains neither `□` nor `◇` (belonging to the
purely propositional language of `IPL`). -/
def isModalFree : Form Atm → Bool
  | .var _ | .bot => true
  | .and A B | .or A B | .imp A B => A.isModalFree && B.isModalFree
  | .box _ | .dia _ => false

/-- Structural match expansion of `Form.isModalFree`. -/
lemma isModalFree_def (A : Form Atm) :
    A.isModalFree = match A with
      | .var _ | .bot => true
      | .and B C | .or B C | .imp B C => B.isModalFree && C.isModalFree
      | .box _ | .dia _ => false := by
  cases A <;> rfl

@[simp, grind =] theorem isModalFree_var (p : Atm) : (var p).isModalFree = true := by rfl
@[simp, grind =] theorem isModalFree_bot : (bot : Form Atm).isModalFree = true := by rfl
@[simp, grind =] theorem isModalFree_and (A B : Form Atm) :
    (and A B).isModalFree = (A.isModalFree && B.isModalFree) := by rfl
@[simp, grind =] theorem isModalFree_or (A B : Form Atm) :
    (or A B).isModalFree = (A.isModalFree && B.isModalFree) := by rfl
@[simp, grind =] theorem isModalFree_imp (A B : Form Atm) :
    (imp A B).isModalFree = (A.isModalFree && B.isModalFree) := by rfl
@[simp, grind =] theorem isModalFree_box (A : Form Atm) : (box A).isModalFree = false := by rfl
@[simp, grind =] theorem isModalFree_dia (A : Form Atm) : (dia A).isModalFree = false := by rfl
@[simp, grind =] theorem isModalFree_top : (top : Form Atm).isModalFree = true := by rfl
@[simp, grind =] theorem isModalFree_neg (A : Form Atm) :
    A.neg.isModalFree = A.isModalFree := by
  simp [neg_def]
@[simp, grind =] theorem isModalFree_biimp (A B : Form Atm) :
    (A.biimp B).isModalFree = (A.isModalFree && B.isModalFree) := by
  simp only [biimp_def, isModalFree_and, isModalFree_imp]
  cases A.isModalFree <;> cases B.isModalFree <;> rfl

/-- Modal-erasure translation stripping all `□` and `◇` modalities while preserving propositional
connectives and atoms. -/
def eraseModal : Form Atm → Form Atm
  | .var p => .var p
  | .bot => .bot
  | .and A B => .and A.eraseModal B.eraseModal
  | .or A B => .or A.eraseModal B.eraseModal
  | .imp A B => .imp A.eraseModal B.eraseModal
  | .box A | .dia A => A.eraseModal

/-- Structural match expansion of `Form.eraseModal`. -/
lemma eraseModal_def (A : Form Atm) :
    A.eraseModal = match A with
      | .var p => .var p
      | .bot => .bot
      | .and B C => .and B.eraseModal C.eraseModal
      | .or B C => .or B.eraseModal C.eraseModal
      | .imp B C => .imp B.eraseModal C.eraseModal
      | .box B | .dia B => B.eraseModal := by
  cases A <;> rfl

@[simp, grind =] theorem eraseModal_var (p : Atm) : (var p).eraseModal = var p := by rfl
@[simp, grind =] theorem eraseModal_bot : (bot : Form Atm).eraseModal = bot := by rfl
@[simp, grind =] theorem eraseModal_and (A B : Form Atm) :
    (and A B).eraseModal = and A.eraseModal B.eraseModal := by rfl
@[simp, grind =] theorem eraseModal_or (A B : Form Atm) :
    (or A B).eraseModal = or A.eraseModal B.eraseModal := by rfl
@[simp, grind =] theorem eraseModal_imp (A B : Form Atm) :
    (imp A B).eraseModal = imp A.eraseModal B.eraseModal := by rfl
@[simp, grind =] theorem eraseModal_box (A : Form Atm) : (box A).eraseModal = A.eraseModal := by
  rfl
@[simp, grind =] theorem eraseModal_dia (A : Form Atm) : (dia A).eraseModal = A.eraseModal := by
  rfl
@[simp, grind =] theorem eraseModal_top : (top : Form Atm).eraseModal = top := by rfl
@[simp, grind =] theorem eraseModal_neg (A : Form Atm) :
    A.neg.eraseModal = A.eraseModal.neg := by rfl
@[simp, grind =] theorem eraseModal_biimp (A B : Form Atm) :
    (A.biimp B).eraseModal = A.eraseModal.biimp B.eraseModal := by rfl

@[simp, grind =] theorem isModalFree_eraseModal (A : Form Atm) :
    A.eraseModal.isModalFree = true := by
  induction A <;> simp_all

/-- Modal erasure acts as the identity on every modal-free formula. -/
theorem eraseModal_eq_self_of_isModalFree {A : Form Atm} (hA : A.isModalFree = true) :
    A.eraseModal = A := by
  induction A with
  | var _ | bot => rfl
  | and B C ihB ihC =>
    rw [isModalFree_and, Bool.and_eq_true] at hA
    rw [eraseModal_and, ihB hA.1, ihC hA.2]
  | or B C ihB ihC =>
    rw [isModalFree_or, Bool.and_eq_true] at hA
    rw [eraseModal_or, ihB hA.1, ihC hA.2]
  | imp B C ihB ihC =>
    rw [isModalFree_imp, Bool.and_eq_true] at hA
    rw [eraseModal_imp, ihB hA.1, ihC hA.2]
  | box _ _ | dia _ _ => cases hA

end ModalErasure

end Form

/-- Every theorem of `WLProvable L` erases under `Form.eraseModal` to an intuitionistic
propositional theorem (`IPLProves ∅`). -/
theorem WLProvable.iplProves_eraseModal {Atm : Type u} {L : ModalSystem} {A : Form Atm}
    (h : WLProvable L A) : IPLProves ∅ A.eraseModal := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a.eraseModal b.eraseModal
  | axI2 a b c => exact .axI2 a.eraseModal b.eraseModal c.eraseModal
  | axC1 a b => exact .axC1 a.eraseModal b.eraseModal
  | axC2 a b => exact .axC2 a.eraseModal b.eraseModal
  | axC3 a b => exact .axC3 a.eraseModal b.eraseModal
  | axD1 a b => exact .axD1 a.eraseModal b.eraseModal
  | axD2 a b => exact .axD2 a.eraseModal b.eraseModal
  | axD3 a b c => exact .axD3 a.eraseModal b.eraseModal c.eraseModal
  | axEFQ a => exact .axEFQ a.eraseModal
  | axDualAnd a =>
    simp only [Form.eraseModal_neg, Form.eraseModal_and, Form.eraseModal_box, Form.eraseModal_dia]
    rw [Form.neg_def, Form.neg_def, ← IPLProves.deduction]
    have hhyp := IPLProves.hyp (Set.mem_insert (a.eraseModal.and (a.eraseModal.imp .bot)) ∅)
    exact .mp (IPLProves.and_elim_right hhyp) (IPLProves.and_elim_left hhyp)
  | monBox _ ih => exact ih
  | monDia _ ih => exact ih
  | axNBox _ => exact IPLProves.top
  | axCBox _ a b => exact IPLProves.imp_refl (a.eraseModal.and b.eraseModal)
  | axKDia _ a b => exact IPLProves.imp_refl (a.eraseModal.imp b.eraseModal)
  | axPDia _ => exact IPLProves.top
  | axD _ a => exact IPLProves.imp_refl a.eraseModal
  | axTBox _ a => exact IPLProves.imp_refl a.eraseModal
  | axTDia _ a => exact IPLProves.imp_refl a.eraseModal

/-- Conservativity of all fourteen constructive W-logics over intuitionistic propositional logic
(Simpson's first requirement): for any modal-free formula `A`, `⊢_{WL} A` iff `∅ ⊢_{IPL} A`. -/
theorem wlProvable_iff_iplProves_of_isModalFree {Atm : Type u} {L : ModalSystem} {A : Form Atm}
    (hA : A.isModalFree = true) : WLProvable L A ↔ IPLProves ∅ A := by
  refine ⟨fun h ↦ ?_, WLProvable.of_ipl⟩
  have herase := h.iplProves_eraseModal
  rwa [Form.eraseModal_eq_self_of_isModalFree hA] at herase

/-! ### `WL + (A ∨ ¬A)`, Modality Independence, and Failure of Simpson's Fifth Requirement -/

/-- Axiomatic extension `WL + (A ∨ ¬A)` adjoining classical excluded middle (`axEM`) to
`WLProvable L` without disjunctive modal duality `□A ∨ ◇¬A`. -/
inductive WLPlusEMProvable {Atm : Type u} (L : ModalSystem) : Form Atm → Prop where
  | mp {A B : Form Atm} :
      WLPlusEMProvable L (A.imp B) → WLPlusEMProvable L A → WLPlusEMProvable L B
  | axI1 (A B : Form Atm) : WLPlusEMProvable L (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) :
      WLPlusEMProvable L ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : WLPlusEMProvable L ((A.and B).imp A)
  | axC2 (A B : Form Atm) : WLPlusEMProvable L ((A.and B).imp B)
  | axC3 (A B : Form Atm) : WLPlusEMProvable L (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : WLPlusEMProvable L (A.imp (A.or B))
  | axD2 (A B : Form Atm) : WLPlusEMProvable L (B.imp (A.or B))
  | axD3 (A B C : Form Atm) :
      WLPlusEMProvable L ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : WLPlusEMProvable L (Form.bot.imp A)
  | axDualAnd (A : Form Atm) : WLPlusEMProvable L ((Form.box A).and (Form.dia A.neg)).neg
  | monBox {A B : Form Atm} :
      WLPlusEMProvable L (A.imp B) → WLPlusEMProvable L ((Form.box A).imp (Form.box B))
  | monDia {A B : Form Atm} :
      WLPlusEMProvable L (A.imp B) → WLPlusEMProvable L ((Form.dia A).imp (Form.dia B))
  | axNBox (hN : L.hasN = true) : WLPlusEMProvable L (Form.box Form.top)
  | axCBox (hC : L.hasC = true) (A B : Form Atm) :
      WLPlusEMProvable L (((Form.box A).and (Form.box B)).imp (Form.box (A.and B)))
  | axKDia (hC : L.hasC = true) (A B : Form Atm) :
      WLPlusEMProvable L ((Form.box (A.imp B)).imp ((Form.dia A).imp (Form.dia B)))
  | axPDia (hP : L.hasDirectP = true) : WLPlusEMProvable L (Form.dia Form.top)
  | axD (hD : L.hasD = true) (A : Form Atm) :
      WLPlusEMProvable L ((Form.box A).imp (Form.dia A))
  | axTBox (hT : L.hasT = true) (A : Form Atm) : WLPlusEMProvable L ((Form.box A).imp A)
  | axTDia (hT : L.hasT = true) (A : Form Atm) : WLPlusEMProvable L (A.imp (Form.dia A))
  | axEM (A : Form Atm) : WLPlusEMProvable L (A.or A.neg)

namespace WLPlusEMProvable

variable {Atm : Type u} {L : ModalSystem} {Γ : Set (Form Atm)} {A : Form Atm}

/-- Embedding `WLProvable L A` into `WLPlusEMProvable L A`. -/
theorem of_wl (h : WLProvable L A) : WLPlusEMProvable L A := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a
  | axDualAnd a => exact .axDualAnd a
  | monBox _ ih => exact .monBox ih
  | monDia _ ih => exact .monDia ih
  | axNBox hN => exact .axNBox hN
  | axCBox hC a b => exact .axCBox hC a b
  | axKDia hC a b => exact .axKDia hC a b
  | axPDia hP => exact .axPDia hP
  | axD hD a => exact .axD hD a
  | axTBox hT a => exact .axTBox hT a
  | axTDia hT a => exact .axTDia hT a

private lemma liftIPL (h : IPLProves Γ A) (hΓ : ∀ B ∈ Γ, WLPlusEMProvable L B) :
    WLPlusEMProvable L A := by
  induction h with
  | hyp hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a

/-- Lifting a classical propositional derivation `Γ ⊢_CPL A` into `WLPlusEMProvable L` whenever
every assumption in `Γ` is provable in `WLPlusEMProvable L`. -/
theorem liftCPL (h : CPLProves Γ A) (hΓ : ∀ B ∈ Γ, WLPlusEMProvable L B) :
    WLPlusEMProvable L A := by
  rw [cplProves_def] at h
  refine liftIPL h fun B hB ↦ ?_
  rcases hB with hBΓ | hBem
  · exact hΓ B hBΓ
  · obtain ⟨C, rfl⟩ := mem_emSet_iff.mp hBem
    exact .axEM C

/-- Embedding classical propositional theorems (`∅ ⊢_CPL A`) into `WLPlusEMProvable L`. -/
theorem of_cpl (h : CPLProves ∅ A) : WLPlusEMProvable L A :=
  liftCPL h fun _ hm ↦ False.elim (Set.notMem_empty _ hm)

/-- Inclusion of `WLPlusEMProvable L` inside `WLPlusEMDualProvable L`. -/
theorem to_wlPlusEMDual (h : WLPlusEMProvable L A) : WLPlusEMDualProvable L A := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a
  | axDualAnd a => exact .axDualAnd a
  | monBox _ ih => exact .monBox ih
  | monDia _ ih => exact .monDia ih
  | axNBox hN => exact .axNBox hN
  | axCBox hC a b => exact .axCBox hC a b
  | axKDia hC a b => exact .axKDia hC a b
  | axPDia hP => exact .axPDia hP
  | axD hD a => exact .axD hD a
  | axTBox hT a => exact .axTBox hT a
  | axTDia hT a => exact .axTDia hT a
  | axEM a => exact .axEM a

/-- Every theorem of `WLPlusEMProvable L` is derivable in the corresponding classical modal logic
`ClassicalProvable L`. -/
theorem to_classical (h : WLPlusEMProvable L A) : ClassicalProvable L A :=
  classicalProvable_iff_wlPlusEMDual.mpr h.to_wlPlusEMDual

end WLPlusEMProvable

section BoolPairAlgebra

private def evalBoolPair {Atm : Type u} (v : Atm → Bool × Bool) : Form Atm → Bool × Bool
  | .var q => v q
  | .bot => (false, false)
  | .and A B =>
    let x := evalBoolPair v A
    let y := evalBoolPair v B
    (x.1 && y.1, x.2 && y.2)
  | .or A B =>
    let x := evalBoolPair v A
    let y := evalBoolPair v B
    (x.1 || y.1, x.2 || y.2)
  | .imp A B =>
    let x := evalBoolPair v A
    let y := evalBoolPair v B
    (!x.1 || y.1, !x.2 || y.2)
  | .box A =>
    let x := evalBoolPair v A
    (x.1 && x.2, x.2)
  | .dia A => evalBoolPair v A

private lemma evalBoolPair_sound {Atm : Type u} {L : ModalSystem} (v : Atm → Bool × Bool)
    {A : Form Atm} (h : WLPlusEMProvable L A) : evalBoolPair v A = (true, true) := by
  induction h with
  | @mp a b _ _ ih₁ ih₂ =>
    dsimp only [evalBoolPair] at ih₁
    rw [ih₂] at ih₁
    revert ih₁
    rcases evalBoolPair v b with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> intro ih₁ <;> first | rfl | cases ih₁
  | axI1 a b | axC1 a b | axC2 a b | axC3 a b | axD1 a b | axD2 a b =>
    dsimp only [evalBoolPair]
    rcases evalBoolPair v a with ⟨a₁, a₂⟩
    rcases evalBoolPair v b with ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  | axI2 a b c | axD3 a b c =>
    dsimp only [evalBoolPair]
    rcases evalBoolPair v a with ⟨a₁, a₂⟩
    rcases evalBoolPair v b with ⟨b₁, b₂⟩
    rcases evalBoolPair v c with ⟨c₁, c₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
  | axEFQ a | axD _ a | axTBox _ a | axTDia _ a =>
    dsimp only [evalBoolPair]
    rcases evalBoolPair v a with ⟨a₁, a₂⟩
    cases a₁ <;> cases a₂ <;> rfl
  | axDualAnd a | axEM a =>
    simp only [Form.neg_def]
    dsimp only [evalBoolPair]
    rcases evalBoolPair v a with ⟨a₁, a₂⟩
    cases a₁ <;> cases a₂ <;> rfl
  | @monBox a b _ ih =>
    dsimp only [evalBoolPair] at ih ⊢
    revert ih
    rcases evalBoolPair v a with ⟨a₁, a₂⟩
    rcases evalBoolPair v b with ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> intro ih <;> first | rfl | cases ih
  | monDia _ ih => exact ih
  | axNBox _ | axPDia _ => rfl
  | axCBox _ a b | axKDia _ a b =>
    dsimp only [evalBoolPair]
    rcases evalBoolPair v a with ⟨a₁, a₂⟩
    rcases evalBoolPair v b with ⟨b₁, b₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl

/-- Disjunctive modal duality `□p ∨ ◇¬p` is unprovable in `WLPlusEMProvable L` (`WL + (A ∨ ¬A)`)
for every modal system `L`, refuting Simpson's fifth requirement across all fourteen W-logics. -/
theorem not_wlPlusEMProvable_dualOr {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLPlusEMProvable L ((Form.box (.var p)).or (Form.dia (Form.var p).neg)) := by
  intro h
  have hv := evalBoolPair_sound (fun _ : Atm ↦ (true, false)) h
  simp only [Form.neg_def] at hv
  dsimp only [evalBoolPair] at hv
  cases hv

/-- Classical `□`-from-`◇` definability `¬◇¬p → □p` is unprovable in `WLPlusEMProvable L` for
every modal system `L`. -/
theorem not_wlPlusEMProvable_neg_dia_neg_imp_box {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLPlusEMProvable L ((Form.dia (Form.var p).neg).neg.imp (Form.box (.var p))) := by
  intro h
  have hv := evalBoolPair_sound (fun _ : Atm ↦ (true, false)) h
  simp only [Form.neg_def] at hv
  dsimp only [evalBoolPair] at hv
  cases hv

/-- Classical `◇`-from-`□` definability `¬□¬p → ◇p` is unprovable in `WLPlusEMProvable L` for
every modal system `L`. -/
theorem not_wlPlusEMProvable_neg_box_neg_imp_dia {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLPlusEMProvable L ((Form.box (Form.var p).neg).neg.imp (Form.dia (.var p))) := by
  intro h
  have hv := evalBoolPair_sound (fun _ : Atm ↦ (false, true)) h
  simp only [Form.neg_def] at hv
  dsimp only [evalBoolPair] at hv
  cases hv

/-- `□p ↔ ¬◇¬p` is unprovable in `WLProvable L` for every modal system `L` (Simpson's fourth
requirement: `□` is not classically definable from `◇`). -/
theorem not_wlProvable_box_biimp_neg_dia_neg {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLProvable L ((Form.box (.var p)).biimp (Form.dia (Form.var p).neg).neg) := by
  intro h
  exact not_wlPlusEMProvable_neg_dia_neg_imp_box L p
    (.of_wl (.mp (.axC2 _ _) h))

/-- `◇p ↔ ¬□¬p` is unprovable in `WLProvable L` for every modal system `L` (Simpson's fourth
requirement: `◇` is not classically definable from `□`). -/
theorem not_wlProvable_dia_biimp_neg_box_neg {Atm : Type u} (L : ModalSystem) (p : Atm) :
    ¬ WLProvable L ((Form.dia (.var p)).biimp (Form.box (Form.var p).neg).neg) := by
  intro h
  exact not_wlPlusEMProvable_neg_box_neg_imp_dia L p
    (.of_wl (.mp (.axC2 _ _) h))

/-- For every modal system `L` and variable `p : Atm`, `WLPlusEMProvable L` (`WL + (A ∨ ¬A)`) is
strictly weaker than the corresponding classical modal logic `ClassicalProvable L`, witnessed by
`□p ∨ ◇¬p`. -/
theorem wlPlusEM_strictly_weaker_than_classical {Atm : Type u} (L : ModalSystem) (p : Atm) :
    (∀ A : Form Atm, WLPlusEMProvable L A → ClassicalProvable L A) ∧
      ∃ A : Form Atm, ClassicalProvable L A ∧ ¬ WLPlusEMProvable L A :=
  ⟨fun _ h ↦ h.to_classical,
   (Form.box (.var p)).or (Form.dia (Form.var p).neg),
   ClassicalProvable.axDualOr (.var p),
   not_wlPlusEMProvable_dualOr L p⟩

end BoolPairAlgebra

end Papers.arxiv_2210_09937
