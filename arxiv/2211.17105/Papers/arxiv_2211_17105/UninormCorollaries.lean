module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shudi Liang, Xue-ping Wang, "Constructing
   2-uninorms on bounded lattices by using additive generators", arXiv:2211.17105,
   https://arxiv.org/abs/2211.17105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17105.Defs
public import Papers.arxiv_2211_17105.IncreasingGen
public import Papers.arxiv_2211_17105.DecreasingGen

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Additive Generators of Uninorms, Lattice t-Norms, and Lattice t-Conorms (`a = ⊤`)

This module formalizes Corollary 3.1 (vii)–(viii) from Section 3 of Shudi Liang
and Xue-ping Wang, "Constructing 2-uninorms on bounded lattices by using additive generators"
(`arXiv:2211.17105v1`), under standard Lean axioms.

## Main declarations

- **Increasing uninorms (`a = ⊤`)**: `incUninorm`, `incUninorm_eq_incTwoUninorm`,
  `incUninorm_cond_i_iff`, `IsIncUninormGen`, `incUninorm_isUninorm`, `incUninorm_isLatticeTNorm`,
  and `incUninorm_isLatticeSNorm`.
- **Decreasing uninorms (`a = ⊤`)**: `decUninorm`, `decUninorm_eq_decTwoUninorm`,
  `decUninorm_eq_incUninorm_neg`, `decUninorm_cond_i_iff`, `IsDecUninormGen`,
  `IsLiteralDecUninormGen`, `decUninorm_isUninorm`, `decUninorm_isLatticeTNorm`,
  `decUninorm_isLatticeSNorm`, and `exists_literalDecUninorm_not_isUninorm`.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- Corollary 3.1 (vii) and `\label{eq-u}`: `incUninorm`, `IsIncUninormGen`,
  `incUninorm_isUninorm`, `incUninorm_isLatticeTNorm`, `incUninorm_isLatticeSNorm`.
- Corollary 3.1 (viii): `decUninorm`, `IsDecUninormGen`, `IsLiteralDecUninormGen`,
  `decUninorm_isUninorm`, `decUninorm_isLatticeTNorm`, `decUninorm_isLatticeSNorm`,
  `exists_literalDecUninorm_not_isUninorm`.

## Formalization Notes

- **Literal condition (iii) in Corollary 3.1 (viii)**: Inheriting condition (iii) from Theorem
  `\label{thm-2}` uses `e₁ < y` instead of `y < e₁`. Since `f` is antitone with `f e₁ = 0`,
  `e₁ < y` makes `0 < f y` impossible and turns literal (iii) vacuous; monotonicity of
  `decUninorm` fails on the 5-element pentagon lattice `N₅`
  (`exists_literalDecUninorm_not_isUninorm`). Replacing `e₁ < y` by `y < e₁` yields a valid
  generator predicate `IsDecUninormGen`.
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Private EReal and boundary helpers -/

section Helpers

private lemma ereal_neg_nonpos_iff {a : EReal} : -a ≤ 0 ↔ 0 ≤ a := by
  rw [← EReal.neg_nonneg, neg_neg]

private lemma ereal_neg_add_of_nonpos {a b : EReal} (ha : a ≤ 0) (hb : b ≤ 0) :
    -a + -b = -(a + b) := by
  cases a with
  | bot => cases b with | bot => rfl | coe _ => simp | top => simp at hb
  | coe r => cases b with
    | bot => simp
    | coe s => rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_neg, neg_add]
    | top => simp at hb
  | top => simp at ha

private lemma ereal_neg_add_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -a + -b = -(a + b) := by
  cases a with
  | bot => simp at ha
  | coe r => cases b with
    | bot => simp at hb
    | coe s => rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_neg, neg_add]
    | top => simp
  | top => cases b with | bot => simp at hb | coe _ => simp | top => rfl

private lemma ereal_neg_max (a b : EReal) : -(max a b) = min (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (EReal.neg_le_neg_iff.mpr h)]
  · rw [max_eq_left h, min_eq_left (EReal.neg_le_neg_iff.mpr h)]

private lemma ereal_coe_le_zero_iff {r : ℝ} : ((r : ℝ) : EReal) ≤ 0 ↔ r ≤ 0 := by
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]

private lemma ereal_zero_lt_coe_iff {r : ℝ} : 0 < ((r : ℝ) : EReal) ↔ 0 < r := by
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]

private lemma ereal_zero_le_coe_iff {r : ℝ} : 0 ≤ ((r : ℝ) : EReal) ↔ 0 ≤ r := by
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]

private lemma ereal_coe_lt_zero_iff {r : ℝ} : ((r : ℝ) : EReal) < 0 ↔ r < 0 := by
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]

private lemma not_mem_incIncompImage_of_top {L : Type*} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {y : EReal} : y ∉ incIncompImage f (⊤ : L) := by
  rintro ⟨x, hx, _⟩; exact (not_mem_incompSet_of_le (le_top : x ≤ ⊤)) hx

private lemma not_mem_decIncompImage_of_top {L : Type*} [Lattice L] [BoundedOrder L]
    {f : L → EReal} {y : EReal} : y ∉ decIncompImage f (⊤ : L) := by
  rintro ⟨x, hx, _⟩; exact (not_mem_incompSet_of_le (le_top : x ≤ ⊤)) hx

end Helpers

/-! ### Corollary 3.1 (vii)–(viii): Uninorms, t-norms, and t-conorms (`a = ⊤`) -/

section Corollary3_1_Uninorm

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Uninorm induced by an increasing additive generator `f` (`a = e₂ = ⊤`). -/
noncomputable def incUninorm (f : L → EReal) (x y : L) : L := by
  classical
  exact if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) then incPseudoInv f (f x + f y)
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incUninorm`. -/
lemma incUninorm_def (f : L → EReal) (x y : L) :
    incUninorm f x y = (by
      classical
      exact if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) then incPseudoInv f (f x + f y)
      else incPseudoInv f (min (f x) (f y))) := rfl

/-- Equivalence between `incUninorm f` and `incTwoUninorm f ⊤ ⊤` for an injective monotone
function `f`. -/
lemma incUninorm_eq_incTwoUninorm {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (x y : L) :
    incUninorm f x y = incTwoUninorm f ⊤ ⊤ x y := by
  classical
  rw [incUninorm_def, incTwoUninorm_def]
  by_cases h1 : f x ≤ 0 ∧ f y ≤ 0
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 ≤ f x ∧ 0 ≤ f y
    · have h2' : 0 ≤ f x ∧ f x ≤ f ⊤ ∧ 0 ≤ f y ∧ f y ≤ f ⊤ ∧
          x ∉ incompSet (⊤ : L) ∧ y ∉ incompSet (⊤ : L) :=
        ⟨h2.1, hf_mono le_top, h2.2, hf_mono le_top,
          not_mem_incompSet_of_le le_top, not_mem_incompSet_of_le le_top⟩
      rw [ite_eq_left (Or.inr h2), ite_eq_left h2']
      rcases le_or_gt (f x + f y) (f ⊤) with hle | hlt
      · rw [min_eq_left hle]
      · rw [min_eq_right hlt.le, incPseudoInv_apply hf_inj ⊤, incPseudoInv_of_top_lt hf_mono hlt]
    · have h2' : ¬ (0 ≤ f x ∧ f x ≤ f ⊤ ∧ 0 ≤ f y ∧ f y ≤ f ⊤ ∧
          x ∉ incompSet (⊤ : L) ∧ y ∉ incompSet (⊤ : L)) := fun h ↦ h2 ⟨h.1, h.2.2.1⟩
      have h3 : ¬ ((f ⊤ < f x ∧ 0 ≤ f y ∧ f y ≤ f ⊤) ∨ (0 ≤ f x ∧ f x ≤ f ⊤ ∧ f ⊤ < f y) ∨
          (0 ≤ f x ∧ f x ≤ f ⊤ ∧ f y ∈ incIncompImage f (⊤ : L)) ∨
          (f x ∈ incIncompImage f (⊤ : L) ∧ 0 ≤ f y ∧ f y ≤ f ⊤)) := by
        rintro (⟨hx, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hyI⟩ | ⟨hxI, _⟩)
        · exact hx.not_ge (hf_mono le_top)
        · exact hy.not_ge (hf_mono le_top)
        · exact not_mem_incIncompImage_of_top hyI
        · exact not_mem_incIncompImage_of_top hxI
      have h4 : ¬ ((f ⊤ < f x ∧ f ⊤ < f y) ∨ (f ⊤ < f x ∧ f ⊤ < f y ∧ f y ≤ f ⊤) ∨
          (f ⊤ < f x ∧ f x ≤ f ⊤ ∧ f ⊤ < f y)) := by
        rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, hy⟩) <;>
          exact absurd (hf_mono le_top) (by first | exact hx.not_ge | exact hy.not_ge)
      rw [ite_eq_right (by rintro (h | h); exacts [h1 h, h2 h]),
        ite_eq_right h2', ite_eq_right h3, ite_eq_right h4]

/-- Equivalence between condition (i) at `a = ⊤` and membership in
`Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)`. -/
lemma incUninorm_cond_i_iff {f : L → EReal} (hf_mono : Monotone f) :
    (∀ x y, ((0 ≤ f x ∧ f x ≤ f ⊤ ∧ 0 ≤ f y ∧ f y ≤ f ⊤) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f ⊤) ∈ Set.range f ∪ Set.Iio (f ⊥)) ↔
    (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
      f x + f y ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)) := by
  constructor
  · intro h x y hxy
    have hxy' : (0 ≤ f x ∧ f x ≤ f ⊤ ∧ 0 ≤ f y ∧ f y ≤ f ⊤) ∨ (f x ≤ 0 ∧ f y ≤ 0) := by
      rcases hxy with hneg | hpos
      · exact Or.inr hneg
      · exact Or.inl ⟨hpos.1, hf_mono le_top, hpos.2, hf_mono le_top⟩
    rcases le_or_gt (f x + f y) (f ⊤) with hle | hlt
    · rw [← min_eq_left hle]; exact Or.inl (h x y hxy')
    · exact Or.inr hlt
  · intro h x y hxy
    have hxy' : (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) := by
      rcases hxy with hpos | hneg; exacts [Or.inr ⟨hpos.1, hpos.2.2.1⟩, Or.inl hneg]
    rcases le_or_gt (f x + f y) (f ⊤) with hle | hlt
    · rw [min_eq_left hle]
      rcases h x y hxy' with hmem | hgt; exacts [hmem, False.elim (hle.not_gt hgt)]
    · rw [min_eq_right hlt.le]; exact Or.inl ⟨⊤, rfl⟩

/-- Sharp generator conditions for an increasing additive generator of a uninorm with neutral
element `e₁` (permitting `e₁ = ⊥` for t-conorms and `e₁ = ⊤` for t-norms). -/
def IsIncUninormGen (f : L → EReal) (e₁ : L) : Prop :=
  Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
  (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
    f x + f y ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)) ∧
  (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f x < 0 → 0 < f y → x < e₁ → AreComparable x y)

/-- Definitional equality for `IsIncUninormGen`. -/
lemma isIncUninormGen_def (f : L → EReal) (e₁ : L) :
    IsIncUninormGen f e₁ = (Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
        f x + f y ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)) ∧
      (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → x < e₁ → AreComparable x y)) := rfl

/-- Characterization of `IsIncUninormGen`. -/
@[simp, grind =]
lemma isIncUninormGen_iff {f : L → EReal} {e₁ : L} :
    IsIncUninormGen f e₁ ↔ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
        f x + f y ∈ Set.range f ∪ Set.Iio (f ⊥) ∪ Set.Ioi (f ⊤)) ∧
      (∀ x y, (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → x < e₁ → AreComparable x y) := Iff.rfl

/-- Injectivity of `IsIncUninormGen`. -/
lemma IsIncUninormGen.injective {f : L → EReal} {e₁ : L} (h : IsIncUninormGen f e₁) :
    Function.Injective f := h.1

/-- Monotonicity of `IsIncUninormGen`. -/
lemma IsIncUninormGen.monotone {f : L → EReal} {e₁ : L} (h : IsIncUninormGen f e₁) :
    Monotone f := h.2.1

/-- Normalization `f e₁ = 0` of `IsIncUninormGen`. -/
lemma IsIncUninormGen.map_e₁ {f : L → EReal} {e₁ : L} (h : IsIncUninormGen f e₁) :
    f e₁ = 0 := h.2.2.1

/-- Embedding `IsIncUninormGen f e₁` into `IsIncTwoUninormGen f e₁ ⊤ ⊤`, valid even when
`e₁ = ⊤`. -/
lemma IsIncUninormGen.to_isIncTwoUninormGen {f : L → EReal} {e₁ : L}
    (h : IsIncUninormGen f e₁) : IsIncTwoUninormGen f e₁ ⊤ ⊤ := by
  refine ⟨le_top, le_rfl, Or.inr rfl, h.injective, h.monotone, h.map_e₁, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (incUninorm_cond_i_iff h.monotone).mpr h.2.2.2.1
  · rintro x y (hneg | hpos) hs
    · exact h.2.2.2.2.1 x y (Or.inl hneg) hs
    · exact h.2.2.2.2.1 x y (Or.inr ⟨hpos.1, hpos.2.2.1⟩) hs
  · intro x y hx hy _ hxe₁; exact h.2.2.2.2.2 x y hx hy hxe₁
  · intro _ _ hx hxy; exact False.elim (hxy.not_ge ((h.monotone le_top).trans hx))
  · intro x y _ hy
    have hy_top : y = ⊤ := le_antisymm le_top
      (le_of_apply_le_of_areComparable h.injective h.monotone (areComparable_top_right y).symm hy)
    exact hy_top ▸ areComparable_top_right x
  · intro _ _ _ _ _ _ _ _ _; exact areComparable_top_right _

/-- Every generator satisfying `IsIncUninormGen f e₁` induces a uninorm `incUninorm f` with
neutral element `e₁`. -/
theorem incUninorm_isUninorm {f : L → EReal} {e₁ : L} (hf : IsIncUninormGen f e₁) :
    IsUninorm (incUninorm f) e₁ := by
  have hEq : incUninorm f = incTwoUninorm f ⊤ ⊤ :=
    funext fun x ↦ funext fun y ↦ incUninorm_eq_incTwoUninorm hf.injective hf.monotone x y
  rw [hEq]; exact (incTwoUninorm_isTwoUninorm hf.to_isIncTwoUninormGen).isUninorm_of_eq_top rfl

/-- Specializing `e₁ = ⊤` yields a lattice t-norm. -/
theorem incUninorm_isLatticeTNorm {f : L → EReal} (hf : IsIncUninormGen f ⊤) :
    IsLatticeTNorm (incUninorm f) :=
  isLatticeTNorm_iff_isUninorm_top.mpr (incUninorm_isUninorm hf)

/-- Specializing `e₁ = ⊥` yields a lattice t-conorm. -/
theorem incUninorm_isLatticeSNorm {f : L → EReal} (hf : IsIncUninormGen f ⊥) :
    IsLatticeSNorm (incUninorm f) :=
  isLatticeSNorm_iff_isUninorm_bot.mpr (incUninorm_isUninorm hf)

/-- Uninorm induced by a decreasing additive generator `f` (`a = e₂ = ⊤`). -/
noncomputable def decUninorm (f : L → EReal) (x y : L) : L := by
  classical
  exact if (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) then decPseudoInv f (f x + f y)
  else decPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `decUninorm`. -/
lemma decUninorm_def (f : L → EReal) (x y : L) :
    decUninorm f x y = (by
      classical
      exact if (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) then decPseudoInv f (f x + f y)
      else decPseudoInv f (max (f x) (f y))) := rfl

/-- Equivalence between `decUninorm f` and `decTwoUninorm f ⊤ ⊤` for an injective antitone `f`. -/
lemma decUninorm_eq_decTwoUninorm {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) (x y : L) :
    decUninorm f x y = decTwoUninorm f ⊤ ⊤ x y := by
  classical
  rw [decUninorm_def, decTwoUninorm_def]
  by_cases h1 : 0 ≤ f x ∧ 0 ≤ f y
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : f x ≤ 0 ∧ f y ≤ 0
    · have h2' : f ⊤ ≤ f x ∧ f x ≤ 0 ∧ f ⊤ ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet (⊤ : L) ∧ y ∉ incompSet (⊤ : L) :=
        ⟨hf_anti le_top, h2.1, hf_anti le_top, h2.2,
          not_mem_incompSet_of_le le_top, not_mem_incompSet_of_le le_top⟩
      rw [ite_eq_left (Or.inr h2), ite_eq_left h2']
      rcases le_or_gt (f ⊤) (f x + f y) with hle | hlt
      · rw [max_eq_left hle]
      · rw [max_eq_right hlt.le, decPseudoInv_apply hf_inj ⊤, decPseudoInv_of_lt_top hf_anti hlt]
    · have h2' : ¬ (f ⊤ ≤ f x ∧ f x ≤ 0 ∧ f ⊤ ≤ f y ∧ f y ≤ 0 ∧
          x ∉ incompSet (⊤ : L) ∧ y ∉ incompSet (⊤ : L)) := fun h ↦ h2 ⟨h.2.1, h.2.2.2.1⟩
      have h3 : ¬ ((f x < f ⊤ ∧ f ⊤ ≤ f y ∧ f y ≤ 0) ∨ (f ⊤ ≤ f x ∧ f x ≤ 0 ∧ f y < f ⊤) ∨
          (f ⊤ ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f (⊤ : L)) ∨
          (f x ∈ decIncompImage f (⊤ : L) ∧ f ⊤ ≤ f y ∧ f y ≤ 0)) := by
        rintro (⟨hx, _⟩ | ⟨_, _, hy⟩ | ⟨_, _, hyI⟩ | ⟨hxI, _⟩)
        · exact hx.not_ge (hf_anti le_top)
        · exact hy.not_ge (hf_anti le_top)
        · exact not_mem_decIncompImage_of_top hyI
        · exact not_mem_decIncompImage_of_top hxI
      have h4 : ¬ ((f x < f ⊤ ∧ f y < f ⊤) ∨ (f x < f ⊤ ∧ f ⊤ ≤ f y ∧ f y < f ⊤) ∨
          (f ⊤ ≤ f x ∧ f x < f ⊤ ∧ f y < f ⊤)) := by
        rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, hy⟩) <;>
          exact absurd (hf_anti le_top) (by first | exact hx.not_ge | exact hy.not_ge)
      rw [ite_eq_right (by rintro (h | h); exacts [h1 h, h2 h]),
        ite_eq_right h2', ite_eq_right h3, ite_eq_right h4]

/-- Exact duality `decUninorm f x y = incUninorm (fun z ↦ -f z) x y` whenever `f` satisfies the
sum-closure hypothesis (i). -/
lemma decUninorm_eq_incUninorm_neg {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f)
    (hi : ∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
      f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) (x y : L) :
    decUninorm f x y = incUninorm (fun z ↦ -f z) x y := by
  classical
  rw [decUninorm_def, incUninorm_def]
  have hcond : ((0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0)) ↔
      ((-f x ≤ 0 ∧ -f y ≤ 0) ∨ (0 ≤ -f x ∧ 0 ≤ -f y)) := by
    simp only [ereal_neg_nonpos_iff, EReal.neg_nonneg]
  by_cases h1 : (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0)
  · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1),
      decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (hi x y h1)]
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [ereal_neg_add_of_nonneg hx hy]
    · rw [ereal_neg_add_of_nonpos hx hy]
  · rw [ite_eq_right h1, ite_eq_right (mt hcond.mpr h1)]
    have hmax : max (f x) (f y) ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤) := by
      rcases le_total (f x) (f y) with hxy | hyx
      · rw [max_eq_right hxy]; exact Or.inl (Or.inl ⟨y, rfl⟩)
      · rw [max_eq_left hyx]; exact Or.inl (Or.inl ⟨x, rfl⟩)
    rw [decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti hmax, ereal_neg_max]

/-- Equivalence between decreasing condition (i) at `a = ⊤` and membership in
`Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)`. -/
lemma decUninorm_cond_i_iff {f : L → EReal} (hf_anti : Antitone f) :
    (∀ x y, (f ⊤ ≤ f x ∧ f x ≤ 0 ∧ f ⊤ ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) →
      max (f x + f y) (f ⊤) ∈ Set.range f ∪ Set.Ioi (f ⊥)) ↔
    (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
      f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) := by
  constructor
  · intro h x y hxy
    have hxy' : (f ⊤ ≤ f x ∧ f x ≤ 0 ∧ f ⊤ ≤ f y ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ 0 ≤ f y) := by
      rcases hxy with hpos | hneg
      · exact Or.inr hpos
      · exact Or.inl ⟨hf_anti le_top, hneg.1, hf_anti le_top, hneg.2⟩
    rcases le_or_gt (f ⊤) (f x + f y) with hle | hlt
    · rw [← max_eq_left hle]; exact Or.inl (h x y hxy')
    · exact Or.inr hlt
  · intro h x y hxy
    have hxy' : (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) := by
      rcases hxy with hneg | hpos; exacts [Or.inr ⟨hneg.2.1, hneg.2.2.2⟩, Or.inl hpos]
    rcases le_or_gt (f ⊤) (f x + f y) with hle | hlt
    · rw [max_eq_left hle]
      rcases h x y hxy' with hmem | hlt'; exacts [hmem, False.elim (hlt'.not_ge hle)]
    · rw [max_eq_right hlt.le]; exact Or.inl ⟨⊤, rfl⟩

/-- Sharp generator conditions for a decreasing additive generator of a uninorm with neutral
element `e₁` (using repaired cross-zero condition `y < e₁`). -/
def IsDecUninormGen (f : L → EReal) (e₁ : L) : Prop :=
  Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
  (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
    f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) ∧
  (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f x < 0 → 0 < f y → y < e₁ → AreComparable x y)

/-- Definitional equality for `IsDecUninormGen`. -/
lemma isDecUninormGen_def (f : L → EReal) (e₁ : L) :
    IsDecUninormGen f e₁ = (Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → y < e₁ → AreComparable x y)) := rfl

/-- Characterization of `IsDecUninormGen`. -/
@[simp, grind =]
lemma isDecUninormGen_iff {f : L → EReal} {e₁ : L} :
    IsDecUninormGen f e₁ ↔ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → y < e₁ → AreComparable x y) := Iff.rfl

/-- Injectivity of `IsDecUninormGen`. -/
lemma IsDecUninormGen.injective {f : L → EReal} {e₁ : L} (h : IsDecUninormGen f e₁) :
    Function.Injective f := h.1

/-- Antitonicity of `IsDecUninormGen`. -/
lemma IsDecUninormGen.antitone {f : L → EReal} {e₁ : L} (h : IsDecUninormGen f e₁) :
    Antitone f := h.2.1

/-- Normalization `f e₁ = 0` of `IsDecUninormGen`. -/
lemma IsDecUninormGen.map_e₁ {f : L → EReal} {e₁ : L} (h : IsDecUninormGen f e₁) :
    f e₁ = 0 := h.2.2.1

/-- Literal decreasing-generator predicate using `e₁ < y` in condition (iii). -/
def IsLiteralDecUninormGen (f : L → EReal) (e₁ : L) : Prop :=
  Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
  (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
    f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) ∧
  (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
    (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
    AreComparable x y) ∧
  (∀ x y, f x < 0 → 0 < f y → e₁ < y → AreComparable x y)

/-- Definitional equality for `IsLiteralDecUninormGen`. -/
lemma isLiteralDecUninormGen_def (f : L → EReal) (e₁ : L) :
    IsLiteralDecUninormGen f e₁ = (Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → e₁ < y → AreComparable x y)) := rfl

/-- Characterization of `IsLiteralDecUninormGen`. -/
@[simp, grind =]
lemma isLiteralDecUninormGen_iff {f : L → EReal} {e₁ : L} :
    IsLiteralDecUninormGen f e₁ ↔ Function.Injective f ∧ Antitone f ∧ f e₁ = 0 ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        f x + f y ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤)) ∧
      (∀ x y, (0 ≤ f x ∧ 0 ≤ f y) ∨ (f x ≤ 0 ∧ f y ≤ 0) →
        (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
        AreComparable x y) ∧
      (∀ x y, f x < 0 → 0 < f y → e₁ < y → AreComparable x y) := Iff.rfl

/-- Embedding `IsDecUninormGen f e₁` into `IsDecTwoUninormGen f e₁ ⊤ ⊤`, valid even when
`e₁ = ⊤`. -/
lemma IsDecUninormGen.to_isDecTwoUninormGen {f : L → EReal} {e₁ : L}
    (h : IsDecUninormGen f e₁) : IsDecTwoUninormGen f e₁ ⊤ ⊤ := by
  refine ⟨le_top, le_rfl, Or.inr rfl, h.injective, h.antitone, h.map_e₁, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (decUninorm_cond_i_iff h.antitone).mpr h.2.2.2.1
  · rintro x y (hpos | hneg) hs
    · exact h.2.2.2.2.1 x y (Or.inl hpos) hs
    · exact h.2.2.2.2.1 x y (Or.inr ⟨hneg.2.1, hneg.2.2.2.1⟩) hs
  · intro x y _ hx0 hy0 hye₁; exact h.2.2.2.2.2 x y hx0 hy0 hye₁
  · intro _ _ hxy hx; exact False.elim (hxy.not_ge (hx.trans (h.antitone le_top)))
  · intro x y hx _
    have hx_top : x = ⊤ := le_antisymm le_top
      (le_of_apply_le_of_areComparable_antitone h.injective h.antitone
        (areComparable_top_right x).symm hx)
    exact hx_top ▸ (areComparable_top_right y).symm
  · intro _ _ _ _ _ _ _ _ _; exact areComparable_top_right _

/-- Every generator satisfying `IsDecUninormGen f e₁` induces a uninorm `decUninorm f` with
neutral element `e₁`. -/
theorem decUninorm_isUninorm {f : L → EReal} {e₁ : L} (hf : IsDecUninormGen f e₁) :
    IsUninorm (decUninorm f) e₁ := by
  have hEq : decUninorm f = decTwoUninorm f ⊤ ⊤ :=
    funext fun x ↦ funext fun y ↦ decUninorm_eq_decTwoUninorm hf.injective hf.antitone x y
  rw [hEq]; exact (decTwoUninorm_isTwoUninorm hf.to_isDecTwoUninormGen).isUninorm_of_eq_top rfl

/-- Specializing `e₁ = ⊤` yields a lattice t-norm. -/
theorem decUninorm_isLatticeTNorm {f : L → EReal} (hf : IsDecUninormGen f ⊤) :
    IsLatticeTNorm (decUninorm f) :=
  isLatticeTNorm_iff_isUninorm_top.mpr (decUninorm_isUninorm hf)

/-- Specializing `e₁ = ⊥` yields a lattice t-conorm. -/
theorem decUninorm_isLatticeSNorm {f : L → EReal} (hf : IsDecUninormGen f ⊥) :
    IsLatticeSNorm (decUninorm f) :=
  isLatticeSNorm_iff_isUninorm_bot.mpr (decUninorm_isUninorm hf)

private inductive Pentagon5 : Type
  | bot | x | e1 | z | top
  deriving DecidableEq, Repr

private def pentagon5LeBool : Pentagon5 → Pentagon5 → Bool
  | .bot, _ => true | _, .top => true | .x, .x => true | .x, .e1 => true
  | .e1, .e1 => true | .z, .z => true | _, _ => false

private def pentagon5Sup : Pentagon5 → Pentagon5 → Pentagon5
  | .bot, y => y | u, .bot => u | .top, _ => .top | _, .top => .top
  | .x, .x => .x | .x, .e1 => .e1 | .e1, .x => .e1 | .e1, .e1 => .e1
  | .z, .z => .z | _, _ => .top

private def pentagon5Inf : Pentagon5 → Pentagon5 → Pentagon5
  | .top, y => y | u, .top => u | .bot, _ => .bot | _, .bot => .bot
  | .x, .x => .x | .x, .e1 => .x | .e1, .x => .x | .e1, .e1 => .e1
  | .z, .z => .z | _, _ => .bot

private instance : LE Pentagon5 where le a b := pentagon5LeBool a b = true
private instance : DecidableRel (· ≤ · : Pentagon5 → Pentagon5 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (pentagon5LeBool a b = true))
private instance : PartialOrder Pentagon5 where
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
private instance : DecidableRel (· < · : Pentagon5 → Pentagon5 → Prop) := decidableLTOfDecidableLE
private instance : Lattice Pentagon5 where
  sup := pentagon5Sup; inf := pentagon5Inf
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide
private instance : BoundedOrder Pentagon5 where
  top := .top; bot := .bot
  le_top a := by cases a <;> decide
  bot_le a := by cases a <;> decide

/-- Literal decreasing uninorm generator conditions with `e₁ < y` in condition (iii) fail on
the 5-element pentagon lattice `N₅`, violating monotonicity of `decUninorm`. -/
theorem exists_literalDecUninorm_not_isUninorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ : L),
      IsLiteralDecUninormGen f e₁ ∧ ¬ IsUninorm (decUninorm f) e₁ := by
  let f : Pentagon5 → EReal
    | .bot => ((10 : ℝ) : EReal) | .x => ((6 : ℝ) : EReal) | .e1 => ((0 : ℝ) : EReal)
    | .z => ((-1 : ℝ) : EReal) | .top => ((-2 : ℝ) : EReal)
  have hinj : Function.Injective f := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) hEq <;>
      first | rfl | (dsimp only [f] at hEq; simp only [EReal.coe_eq_coe_iff] at hEq; linarith)
  have hanti : Antitone f := by
    intro a b hle
    cases a <;> cases b <;> simp only [LE.le, pentagon5LeBool, Bool.false_eq_true] at hle
    all_goals dsimp only [f]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  refine ⟨Pentagon5, inferInstance, inferInstance, f, .e1, ?_, ?_⟩
  · refine ⟨hinj, hanti, rfl, ?_, ?_, fun u v _ hv0 hve₁ ↦
        False.elim (hv0.not_ge (hanti hve₁.le))⟩
    · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;>
        rcases h with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;> dsimp only [f] at hx0 hy0 ⊢ <;>
        simp only [ereal_coe_le_zero_iff, ereal_zero_le_coe_iff] at hx0 hy0 <;> try linarith
      all_goals
        rw [← EReal.coe_add]
        first
        | (left; left; refine ⟨.e1, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff]; linarith)
        | (left; left; refine ⟨.z, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff]; linarith)
        | (left; left; refine ⟨.top, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff]; linarith)
        | (left; left; refine ⟨.x, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff]; linarith)
        | (left; left; refine ⟨.bot, ?_⟩; dsimp only [f]; rw [EReal.coe_eq_coe_iff]; linarith)
        | (left; right; rw [Set.mem_Ioi, EReal.coe_lt_coe_iff]; linarith)
        | (right; rw [Set.mem_Iio, EReal.coe_lt_coe_iff]; linarith)
    · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h ⟨_, hz₁, hz₂⟩ <;>
        rcases h with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩ <;> dsimp only [f] at hx0 hy0 <;>
        simp only [ereal_coe_le_zero_iff, ereal_zero_le_coe_iff] at hx0 hy0 <;> try linarith
      all_goals
        first
        | exact Or.inl (by decide)
        | exact Or.inr (by decide)
        | exact False.elim (not_isSummand_zero _ _ hz₁)
        | exact False.elim (not_isSummand_zero _ _ hz₂)
  · intro hU
    have hmono := hU.mono_left (show (Pentagon5.x : Pentagon5) ≤ .e1 by decide) .z
    have hL : decUninorm f .x .z = .x := by
      rw [decUninorm_eq_decTwoUninorm hinj hanti]
      exact decTwoUninorm_of_pos_neg hinj (ereal_coe_le_zero_iff.mpr (by linarith)) le_rfl
        (ereal_zero_lt_coe_iff.mpr (by linarith)) (ereal_coe_lt_zero_iff.mpr (by linarith))
    have hR : decUninorm f .e1 .z = .z := by
      rw [decUninorm_eq_decTwoUninorm hinj hanti]
      have htz : f ⊤ ≤ f .z := EReal.coe_le_coe_iff.mpr (by linarith)
      rw [decTwoUninorm_of_nonpos_ge (f := f) (a := ⊤) (e₂ := ⊤) (x := .e1) (y := .z)
          (ereal_coe_le_zero_iff.mpr (by linarith)) (EReal.coe_le_coe_iff.mpr (by linarith))
          le_rfl htz (ereal_coe_lt_zero_iff.mpr (by linarith)).le
          (not_mem_incompSet_of_le le_top) (not_mem_incompSet_of_le le_top),
        show f .e1 + f .z = f .z by dsimp [f]; rw [zero_add], max_eq_left htz]
      exact decPseudoInv_apply hinj .z
    rw [hL, hR] at hmono; exact absurd hmono (by decide)

end Corollary3_1_Uninorm

end Papers.arxiv_2211_17105
