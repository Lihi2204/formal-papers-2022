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

import Papers.arxiv_2211_17105.Remarks
import Mathlib.Tactic.Linarith

/-!
# Alternative Piecewise Representations of Increasing and Decreasing 2-Uninorms

This module formalizes Remark 3.1 (ii) from Section 3 of Shudi Liang and
Xue-ping Wang, "Constructing 2-uninorms on bounded lattices by using additive generators"
(`arXiv:2211.17105v1`), under standard Lean axioms.

## Main declarations

- **Increasing alternative form**: `incTwoUninormAlt`, `incTwoUninormAlt_def`,
  `incTwoUninormAlt_eq_incTwoUninorm`, `incTwoUninormAlt_isTwoUninorm`,
  `incTwoUninormAltLiteral`, `incTwoUninormAltLiteral_def`,
  `incTwoUninormAltLiteral_branch_overlap`, and
  `exists_incTwoUninormAltLiteral_not_isTwoUninorm`.
- **Decreasing alternative form**: `decTwoUninormAlt`, `decTwoUninormAlt_def`,
  `decTwoUninormAlt_eq_incTwoUninormAlt_neg`, `decTwoUninormAlt_eq_decTwoUninorm`,
  `decTwoUninormAlt_isTwoUninorm`, `decTwoUninormAltLiteral`, `decTwoUninormAltLiteral_def`,
  and `exists_decTwoUninormAltLiteral_not_isTwoUninorm`.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- Remark 3.1 (ii) ($\mathbb{U}$ and $\mathbb{U}_d$): `incTwoUninormAlt`,
  `incTwoUninormAlt_eq_incTwoUninorm`, `incTwoUninormAlt_isTwoUninorm`, `decTwoUninormAlt`,
  `decTwoUninormAlt_eq_decTwoUninorm`, `decTwoUninormAlt_isTwoUninorm`.

## Formalization Notes

- **Endpoint and branch typos in `\mathbb{U}` (Remark 3.1 (ii))**: Using closed endpoints creates
  overlapping branches at `(e₂, a)` when `a < e₂` (`incTwoUninormAltLiteral_branch_overlap`), and
  the `[f e₂, +∞] × [f a, f e₂]` clause returns `x` instead of `y`, violating `U e₂ 2 = 2` on
  `Fin 4` (`exists_incTwoUninormAltLiteral_not_isTwoUninorm`).
- **Endpoint, order, and `\mathcal{F}_a` typos in `\mathbb{U}_d` (Remark 3.1 (ii))**: The source
  prints `[f ⊥, +∞)` for `(f ⊥, +∞]`, `[f a, f e₁] × [-∞, f a]` (allowing `f x = f a`),
  `[0, f a]^2` instead of `[f a, 0]^2` with `f x + f y ≤ f a`, `\mathcal{F}_a` instead of
  `\mathcal{G}_a`, closed endpoints `[f e₂, f a] × [-∞, f e₂]`, and `f y ≤ f x` on
  `[-∞, f e₂]^2`; on `Fin 4`, `decTwoUninormAltLiteral` violates `U e₂ 3 = 3`
  (`exists_decTwoUninormAltLiteral_not_isTwoUninorm`).
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Private EReal, branch, and Fin 4 helpers -/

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

private lemma ereal_zero_le_coe_iff {r : ℝ} : 0 ≤ ((r : ℝ) : EReal) ↔ 0 ≤ r := by
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]

private lemma ereal_coe_min (r s : ℝ) :
    min (r : EReal) (s : EReal) = ((min r s : ℝ) : EReal) := by
  rcases le_total r s with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma not_mem_incIncompImage_of_linear {L : Type*} [LinearOrder L]
    {f : L → EReal} {a : L} {y : EReal} : y ∉ incIncompImage f a := by
  rintro ⟨x, hx, _⟩
  exact (not_mem_incompSet_iff_areComparable.mpr (areComparable_of_linear x a)) hx

private lemma mem_range_neg_iff {α : Type*} {f : α → EReal} {y : EReal} :
    -y ∈ Set.range (fun z ↦ -f z) ↔ y ∈ Set.range f :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, neg_injective hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz ▸ rfl⟩⟩

private lemma ite5_congr {α : Type*} {p₁ p₂ p₃ p₄ p₅ q₁ q₂ q₃ q₄ q₅ : Prop}
    {dp₁ : Decidable p₁} {dp₂ : Decidable p₂} {dp₃ : Decidable p₃}
    {dp₄ : Decidable p₄} {dp₅ : Decidable p₅}
    {dq₁ : Decidable q₁} {dq₂ : Decidable q₂} {dq₃ : Decidable q₃}
    {dq₄ : Decidable q₄} {dq₅ : Decidable q₅}
    {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : α}
    (h1 : p₁ ↔ q₁) (h2 : p₂ ↔ q₂) (h3 : p₃ ↔ q₃) (h4 : p₄ ↔ q₄) (h5 : p₅ ↔ q₅)
    (e1 : p₁ → a₁ = b₁) (e2 : a₂ = b₂) (e3 : a₃ = b₃) (e4 : a₄ = b₄)
    (e5 : a₅ = b₅) (e6 : a₆ = b₆) :
    (@ite α p₁ dp₁ a₁ (@ite α p₂ dp₂ a₂ (@ite α p₃ dp₃ a₃
      (@ite α p₄ dp₄ a₄ (@ite α p₅ dp₅ a₅ a₆))))) =
    (@ite α q₁ dq₁ b₁ (@ite α q₂ dq₂ b₂ (@ite α q₃ dq₃ b₃
      (@ite α q₄ dq₄ b₄ (@ite α q₅ dq₅ b₅ b₆))))) := by
  by_cases c1 : p₁
  · rw [ite_eq_left c1, ite_eq_left (h1.mp c1), e1 c1]
  · rw [ite_eq_right c1, ite_eq_right (mt h1.mpr c1)]
    by_cases c2 : p₂
    · rw [ite_eq_left c2, ite_eq_left (h2.mp c2), e2]
    · rw [ite_eq_right c2, ite_eq_right (mt h2.mpr c2)]
      by_cases c3 : p₃
      · rw [ite_eq_left c3, ite_eq_left (h3.mp c3), e3]
      · rw [ite_eq_right c3, ite_eq_right (mt h3.mpr c3)]
        by_cases c4 : p₄
        · rw [ite_eq_left c4, ite_eq_left (h4.mp c4), e4]
        · rw [ite_eq_right c4, ite_eq_right (mt h4.mpr c4)]
          by_cases c5 : p₅
          · rw [ite_eq_left c5, ite_eq_left (h5.mp c5), e5]
          · rw [ite_eq_right c5, ite_eq_right (mt h5.mpr c5), e6]

private noncomputable def fin4IdGen : Fin 4 → EReal := fun k ↦ ((k.val : ℝ) : EReal)

private lemma fin4IdGen_inj : Function.Injective fin4IdGen := fun _ _ h ↦
  Fin.ext (Nat.cast_injective (R := ℝ) (EReal.coe_eq_coe_iff.mp h))

private lemma fin4IdGen_mono : Monotone fin4IdGen := fun _ _ h ↦
  EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr h)

private lemma fin4IdGen_val (k : Fin 4) : fin4IdGen k = ((k.val : ℝ) : EReal) := rfl

private lemma fin4IdGen_isIncTwoUninormGen {e₂ : Fin 4} (he₂ : 1 < e₂) :
    IsIncTwoUninormGen fin4IdGen 0 1 e₂ := by
  refine IsIncTwoUninormGen.of_linearOrder (by decide) he₂.le (Or.inl he₂)
    fin4IdGen_inj fin4IdGen_mono (by simp [fin4IdGen]) ?_
  intro x y h; left
  have hxy : x.val ≤ 1 ∧ y.val ≤ 1 := by
    rcases h with ⟨_, hx, _, hy⟩ | ⟨hx, hy⟩
    · have hx' : (x.val : ℝ) ≤ (1 : ℕ) := by
        simpa [fin4IdGen_val, Fin.val_one, Nat.cast_one] using EReal.coe_le_coe_iff.mp hx
      have hy' : (y.val : ℝ) ≤ (1 : ℕ) := by
        simpa [fin4IdGen_val, Fin.val_one, Nat.cast_one] using EReal.coe_le_coe_iff.mp hy
      exact ⟨Nat.cast_le.mp hx', Nat.cast_le.mp hy'⟩
    · have hx' : (x.val : ℝ) ≤ (0 : ℕ) := by
        simpa [fin4IdGen_val, ereal_coe_le_zero_iff] using hx
      have hy' : (y.val : ℝ) ≤ (0 : ℕ) := by
        simpa [fin4IdGen_val, ereal_coe_le_zero_iff] using hy
      have hx0 : x.val ≤ 0 := Nat.cast_le.mp hx'
      have hy0 : y.val ≤ 0 := Nat.cast_le.mp hy'
      omega
  refine ⟨⟨min (x.val + y.val) 1, by omega⟩, ?_⟩
  simp only [fin4IdGen_val, Fin.val_one, Nat.cast_one]
  rw [← EReal.coe_add, ereal_coe_min, EReal.coe_eq_coe_iff]
  simp only [Nat.cast_min, Nat.cast_add, Nat.cast_one]

end Helpers

/-! ### Remark 3.1 (ii): Alternative piecewise representations of `U` and `U_d` -/

section Remark3_1_AltPiecewise

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Corrected alternative piecewise form of the increasing 2-uninorm `incTwoUninorm`. -/
noncomputable def incTwoUninormAlt (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧ f x + f y ∈ Set.range f ∧
        x ∉ incompSet a ∧ y ∉ incompSet a)) then incPseudoInv f (f x + f y)
  else if f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥ then ⊥
  else if (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y ∧ x ∉ incompSet a ∧
        y ∉ incompSet a) ∨ (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else if (f x < 0 ∧ 0 < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
      (f e₂ < f x ∧ f e₂ < f y ∧ f y ≤ f x) then x
  else if (0 < f x ∧ f y < 0) ∨ (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f y ≤ f x) ∨
      (f e₂ < f x ∧ f e₂ < f y ∧ f x ≤ f y) then y
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incTwoUninormAlt`. -/
lemma incTwoUninormAlt_def (f : L → EReal) (a e₂ : L) (x y : L) :
    incTwoUninormAlt f a e₂ x y = (by
      classical
      exact if ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧
            f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) then
        incPseudoInv f (f x + f y)
      else if f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥ then ⊥
      else if (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y ∧ x ∉ incompSet a ∧
            y ∉ incompSet a) ∨ (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else if (f x < 0 ∧ 0 < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
          (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
          (f e₂ < f x ∧ f e₂ < f y ∧ f y ≤ f x) then x
      else if (0 < f x ∧ f y < 0) ∨ (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) ∨
          (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f y ≤ f x) ∨
          (f e₂ < f x ∧ f e₂ < f y ∧ f x ≤ f y) then y
      else incPseudoInv f (min (f x) (f y))) := rfl

private lemma incTwoUninormAlt_eq_of_pos_le_a {f : L → EReal} {e₁ a e₂ x y : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂)
    (h2 : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a) :
    incTwoUninormAlt f a e₂ x y = incTwoUninorm f a e₂ x y := by
  classical
  have h1_neg : ¬ (f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥) := fun ⟨_, _, hlt⟩ ↦
    hlt.not_ge ((hf.monotone bot_le).trans (hf.map_e₁ ▸ add_nonneg h2.1 h2.2.2.1))
  have hsum_range : min (f x + f y) (f a) ∈ Set.range f := by
    rcases hf.cond_i (Or.inl ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩) with hmem | hlt
    · exact hmem
    · exact False.elim (hlt.not_ge ((hf.monotone bot_le).trans
        (hf.map_e₁ ▸ le_min (add_nonneg h2.1 h2.2.2.1) hf.nonneg_map_a)))
  rw [incTwoUninormAlt_def]
  rcases le_or_gt (f x + f y) (f a) with hle | hgt
  · have hmem : f x + f y ∈ Set.range f := (min_eq_left hle) ▸ hsum_range
    rw [ite_eq_left (Or.inr ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, hle, hmem, h2.2.2.2.2⟩),
      incTwoUninorm_of_nonneg_le hf.nonneg_map_a h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1
        h2.2.2.2.2.2, min_eq_left hle]
  · have h1a : ¬ ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
        (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧
          f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) := by
      rintro (⟨hx0, hy0, _⟩ | ⟨_, _, _, _, hle, _⟩)
      · exact hgt.not_ge ((add_nonpos hx0 hy0).trans hf.nonneg_map_a)
      · exact hgt.not_ge hle
    rw [ite_eq_right h1a, ite_eq_right h1_neg,
      ite_eq_left (Or.inl ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, hgt.le, h2.2.2.2.2⟩),
      incTwoUninorm_of_nonneg_le hf.nonneg_map_a h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1
        h2.2.2.2.2.2, min_eq_right hgt.le, incPseudoInv_apply hf.injective a]

private lemma incTwoUninormAlt_eq_of_gt_a {f : L → EReal} {e₁ a e₂ x y : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) (hxgt : f a < f x) (hygt : f a < f y)
    (h1a : ¬ ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
        (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧
          f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)))
    (h1b : ¬ (f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥))
    (h3' : ¬ ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y ∧
          x ∉ incompSet a ∧ y ∉ incompSet a) ∨
        (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
        (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
        (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a))) :
    incTwoUninormAlt f a e₂ x y = incTwoUninorm f a e₂ x y := by
  classical
  have hfa := hf.nonneg_map_a; have hae₂ := hf.map_a_le_map_e₂
  rw [incTwoUninormAlt_def, ite_eq_right h1a, ite_eq_right h1b, ite_eq_right h3']
  rcases lt_or_ge (f e₂) (f x) with hxe₂ | hxe₂
  · rcases lt_or_ge (f e₂) (f y) with hye₂ | hye₂
    · rw [incTwoUninorm_of_branch_max hfa hae₂ (Or.inl ⟨hxe₂, hye₂⟩)]
      rcases lt_trichotomy (f x) (f y) with hxy | hxy | hyx
      · have h4_neg : ¬ ((f x < 0 ∧ 0 < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
            (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
            (f e₂ < f x ∧ f e₂ < f y ∧ f y ≤ f x)) := by
          rintro (⟨hx0, _⟩ | ⟨_, _, hye⟩ | ⟨_, hxe, _⟩ | ⟨_, _, hyx'⟩)
          · exact hx0.not_ge (hfa.trans_lt hxgt).le
          · exact hye₂.not_ge hye
          · exact hxe₂.not_ge hxe
          · exact hxy.not_ge hyx'
        rw [ite_eq_right h4_neg, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨hxe₂, hye₂, hxy.le⟩))),
          max_eq_right hxy.le, incPseudoInv_apply hf.injective y]
      · obtain rfl := hf.injective hxy
        rw [max_self, incPseudoInv_apply hf.injective x]
        split_ifs <;> first | rfl | rw [min_self, incPseudoInv_apply hf.injective x]
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inr ⟨hxe₂, hye₂, hyx.le⟩))),
          max_eq_left hyx.le, incPseudoInv_apply hf.injective x]
    · rw [incTwoUninorm_of_branch_max hfa hae₂ (Or.inr (Or.inl ⟨hxe₂, hygt, hye₂⟩)),
        ite_eq_left (Or.inr (Or.inl ⟨hxe₂, hygt, hye₂⟩)),
        max_eq_left (hye₂.trans hxe₂.le), incPseudoInv_apply hf.injective x]
  · rcases lt_or_ge (f e₂) (f y) with hye₂ | hye₂
    · rw [incTwoUninorm_of_branch_max hfa hae₂ (Or.inr (Or.inr ⟨hxgt, hxe₂, hye₂⟩))]
      have h4_neg : ¬ ((f x < 0 ∧ 0 < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
            (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
            (f e₂ < f x ∧ f e₂ < f y ∧ f y ≤ f x)) := by
        rintro (⟨hx0, _⟩ | ⟨hxe, _⟩ | ⟨_, _, _, hye, _⟩ | ⟨hxe, _⟩)
        · exact hx0.not_ge (hfa.trans_lt hxgt).le
        · exact hxe.not_ge hxe₂
        · exact hye₂.not_ge hye
        · exact hxe.not_ge hxe₂
      rw [ite_eq_right h4_neg, ite_eq_left (Or.inr (Or.inl ⟨hxgt, hxe₂, hye₂⟩)),
        max_eq_right (hxe₂.trans hye₂.le), incPseudoInv_apply hf.injective y]
    · rw [incTwoUninorm_of_gt_a_le_e₂ hfa hxgt hxe₂ hygt hye₂]
      rcases lt_trichotomy (f x) (f y) with hxy | hxy | hyx
      · rw [ite_eq_left (Or.inr (Or.inr (Or.inl ⟨hxgt, hxe₂, hygt, hye₂, hxy.le⟩))),
          min_eq_left hxy.le, incPseudoInv_apply hf.injective x]
      · obtain rfl := hf.injective hxy
        rw [min_self, incPseudoInv_apply hf.injective x]; split_ifs <;> rfl
      · have h4_neg : ¬ ((f x < 0 ∧ 0 < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
            (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
            (f e₂ < f x ∧ f e₂ < f y ∧ f y ≤ f x)) := by
          rintro (⟨hx0, _⟩ | ⟨hxe, _⟩ | ⟨_, _, _, _, hxy'⟩ | ⟨hxe, _⟩)
          · exact hx0.not_ge (hfa.trans_lt hxgt).le
          · exact hxe.not_ge hxe₂
          · exact hyx.not_ge hxy'
          · exact hxe.not_ge hxe₂
        rw [ite_eq_right h4_neg,
          ite_eq_left (Or.inr (Or.inr (Or.inl ⟨hxgt, hxe₂, hygt, hye₂, hyx.le⟩))),
          min_eq_right hyx.le, incPseudoInv_apply hf.injective y]

/-- Equivalence between `incTwoUninormAlt f a e₂` and `incTwoUninorm f a e₂` under
`IsIncTwoUninormGen f e₁ a e₂`. -/
lemma incTwoUninormAlt_eq_incTwoUninorm {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) (x y : L) :
    incTwoUninormAlt f a e₂ x y = incTwoUninorm f a e₂ x y := by
  classical
  have hfa := hf.nonneg_map_a; have hae₂ := hf.map_a_le_map_e₂
  by_cases h1 : f x ≤ 0 ∧ f y ≤ 0
  · rw [incTwoUninormAlt_def, incTwoUninorm_of_nonpos h1.1 h1.2]
    have hsum := hf.cond_i (Or.inr h1)
    rw [min_eq_left ((add_nonpos h1.1 h1.2).trans hfa)] at hsum
    rcases hsum with hr | hbot
    · rw [ite_eq_left (Or.inl ⟨h1.1, h1.2, hr⟩)]
    · have h1a : ¬ ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧
            f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) := by
        rintro (⟨_, _, ⟨z, hz⟩⟩ | ⟨hx0, _, hy0, _⟩)
        · exact hbot.not_ge (hz ▸ hf.monotone bot_le)
        · exact hbot.not_ge ((hf.monotone bot_le).trans (hf.map_e₁ ▸ add_nonneg hx0 hy0))
      rw [ite_eq_right h1a, ite_eq_left ⟨h1.1, h1.2, hbot⟩, incPseudoInv_of_lt_bot hf.monotone hbot]
  · by_cases h2 : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
        x ∉ incompSet a ∧ y ∉ incompSet a
    · exact incTwoUninormAlt_eq_of_pos_le_a hf h2
    · have h1a : ¬ ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧
            f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) := by
        rintro (⟨hx, hy, _⟩ | ⟨hx0, hxa, hy0, hya, _, _, hxI, hyI⟩)
        · exact h1 ⟨hx, hy⟩
        · exact h2 ⟨hx0, hxa, hy0, hya, hxI, hyI⟩
      have h1b : ¬ (f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥) := fun h ↦ h1 ⟨h.1, h.2.1⟩
      by_cases h3 : (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)
      · rw [incTwoUninormAlt_def, ite_eq_right h1a, ite_eq_right h1b,
          ite_eq_left (Or.inr h3), incTwoUninorm_of_branch_a hf.injective hfa h3]
      · have h3' : ¬ ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y ∧
              x ∉ incompSet a ∧ y ∉ incompSet a) ∨
            (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
            (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
            (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
          rintro (⟨hx0, hxa, hy0, hya, _, hxI, hyI⟩ | h)
          · exact h2 ⟨hx0, hxa, hy0, hya, hxI, hyI⟩
          · exact h3 h
        by_cases hnp : f x < 0 ∧ 0 < f y
        · rw [incTwoUninormAlt_def, ite_eq_right h1a, ite_eq_right h1b, ite_eq_right h3',
            ite_eq_left (Or.inl hnp), incTwoUninorm_of_neg_pos hf.injective hfa hae₂ hnp.1 hnp.2]
        · by_cases hpn : 0 < f x ∧ f y < 0
          · have h4_neg : ¬ ((f x < 0 ∧ 0 < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
                (f a < f x ∧ f x ≤ f e₂ ∧ f a < f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
                (f e₂ < f x ∧ f e₂ < f y ∧ f y ≤ f x)) := by
              rintro (h | ⟨_, hy, _⟩ | ⟨_, _, hy, _⟩ | ⟨_, hy, _⟩)
              · exact hnp h
              · exact hpn.2.not_ge (hfa.trans hy.le)
              · exact hpn.2.not_ge (hfa.trans hy.le)
              · exact hpn.2.not_ge ((hfa.trans hae₂).trans hy.le)
            rw [incTwoUninormAlt_def, ite_eq_right h1a, ite_eq_right h1b, ite_eq_right h3',
              ite_eq_right h4_neg, ite_eq_left (Or.inl hpn),
              incTwoUninorm_of_pos_neg hf.injective hfa hae₂ hpn.1 hpn.2]
          · have hxgt : f a < f x := by
              by_contra! hxa
              have hy0 : 0 ≤ f y := by
                by_contra! hy0
                rcases lt_or_ge (f x) 0 with hx0 | hx0
                · exact h1 ⟨hx0.le, hy0.le⟩
                · exact hpn ⟨lt_of_le_of_ne hx0 fun h0 ↦ h1 ⟨h0.symm.le, hy0.le⟩, hy0⟩
              rcases le_or_gt (f y) (f a) with hya | hay
              · have hx0 : 0 ≤ f x := by
                  by_contra! hx0
                  exact hnp ⟨hx0, lt_of_le_of_ne hy0 fun h0 ↦ h1 ⟨hx0.le, h0.symm.le⟩⟩
                by_cases hxI : x ∈ incompSet a
                · have hxpos : 0 < f x := lt_of_le_of_ne hx0 fun h0 ↦
                    (not_mem_incompSet_of_le hf.e₁_le_a)
                      ((hf.injective (h0.symm.trans hf.map_e₁.symm)) ▸ hxI)
                  have hxlt : f x < f a := lt_of_le_of_ne hxa fun ha ↦
                    not_mem_incompSet_self a ((hf.injective ha) ▸ hxI)
                  exact h3 (Or.inr (Or.inr (Or.inr ⟨(mem_incIncompImage_of_inj hf.injective).mpr
                    ⟨hxI, hxpos, hxlt⟩, hy0, hya⟩)))
                · by_cases hyI : y ∈ incompSet a
                  · have hypos : 0 < f y := lt_of_le_of_ne hy0 fun h0 ↦
                      (not_mem_incompSet_of_le hf.e₁_le_a)
                        ((hf.injective (h0.symm.trans hf.map_e₁.symm)) ▸ hyI)
                    have hylt : f y < f a := lt_of_le_of_ne hya fun ha ↦
                      not_mem_incompSet_self a ((hf.injective ha) ▸ hyI)
                    exact h3 (Or.inr (Or.inr (Or.inl ⟨hx0, hxa,
                      (mem_incIncompImage_of_inj hf.injective).mpr ⟨hyI, hypos, hylt⟩⟩)))
                  · exact h2 ⟨hx0, hxa, hy0, hya, hxI, hyI⟩
              · have hx0 : 0 ≤ f x := by by_contra! hx0; exact hnp ⟨hx0, hfa.trans_lt hay⟩
                exact h3 (Or.inr (Or.inl ⟨hx0, hxa, hay⟩))
            have hygt : f a < f y := by
              by_contra! hya
              have hy0 : 0 ≤ f y := by by_contra! hy0; exact hpn ⟨hfa.trans_lt hxgt, hy0⟩
              exact h3 (Or.inl ⟨hxgt, hy0, hya⟩)
            exact incTwoUninormAlt_eq_of_gt_a hf hxgt hygt h1a h1b h3'

/-- Every generator satisfying `IsIncTwoUninormGen f e₁ a e₂` induces a 2-uninorm via
`incTwoUninormAlt f a e₂`. -/
theorem incTwoUninormAlt_isTwoUninorm {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsIncTwoUninormGen f e₁ a e₂) :
    IsTwoUninorm (incTwoUninormAlt f a e₂) e₁ a e₂ := by
  have hEq : incTwoUninormAlt f a e₂ = incTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦ incTwoUninormAlt_eq_incTwoUninorm hf x y
  rw [hEq]; exact incTwoUninorm_isTwoUninorm hf

/-- Literal alternative piecewise formula for the increasing 2-uninorm using closed intervals as
written in the source text. -/
noncomputable def incTwoUninormAltLiteral (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧ f x + f y ∈ Set.range f ∧
        x ∉ incompSet a ∧ y ∉ incompSet a)) then incPseudoInv f (f x + f y)
  else if f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥ then ⊥
  else if (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y) ∨
      (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
  else if (f x ≤ 0 ∧ 0 ≤ f y) ∨ (f e₂ ≤ f x ∧ f a ≤ f y ∧ f y ≤ f e₂) ∨
      (f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
      (f e₂ ≤ f x ∧ f e₂ ≤ f y ∧ f y ≤ f x) then x
  else y

/-- Definitional expansion of `incTwoUninormAltLiteral`. -/
lemma incTwoUninormAltLiteral_def (f : L → EReal) (a e₂ : L) (x y : L) :
    incTwoUninormAltLiteral f a e₂ x y = (by
      classical
      exact if ((f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y ∈ Set.range f) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f x + f y ≤ f a ∧
            f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) then
        incPseudoInv f (f x + f y)
      else if f x ≤ 0 ∧ f y ≤ 0 ∧ f x + f y < f ⊥ then ⊥
      else if (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y) ∨
          (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a) then a
      else if (f x ≤ 0 ∧ 0 ≤ f y) ∨ (f e₂ ≤ f x ∧ f a ≤ f y ∧ f y ≤ f e₂) ∨
          (f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
          (f e₂ ≤ f x ∧ f e₂ ≤ f y ∧ f y ≤ f x) then x
      else y) := rfl

omit [BoundedOrder L] in
/-- The closed intervals in the literal alternative form overlap on `(e₂, a)` whenever `a < e₂`,
satisfying both the constant-`a` branch and the `x`-branch even though `e₂ ≠ a`. -/
theorem incTwoUninormAltLiteral_branch_overlap {f : L → EReal} {e₁ a e₂ : L}
    (he₁a : e₁ ≤ a) (ha : a < e₂) (hf_mono : Monotone f) (hfe₁ : f e₁ = 0) :
    ∃ (x y : L),
      ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ f a ≤ f x + f y) ∨
        (f a ≤ f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a ≤ f y) ∨
        (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
        (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) ∧
      ((f x ≤ 0 ∧ 0 ≤ f y) ∨ (f e₂ ≤ f x ∧ f a ≤ f y ∧ f y ≤ f e₂) ∨
        (f a ≤ f x ∧ f x ≤ f e₂ ∧ f a ≤ f y ∧ f y ≤ f e₂ ∧ f x ≤ f y) ∨
        (f e₂ ≤ f x ∧ f e₂ ≤ f y ∧ f y ≤ f x)) ∧
      x ≠ a :=
  ⟨e₂, a, Or.inr (Or.inl ⟨hf_mono ha.le, hfe₁ ▸ hf_mono he₁a, le_rfl⟩),
    Or.inr (Or.inl ⟨le_rfl, le_rfl, hf_mono ha.le⟩), ha.ne.symm⟩

/-- On `Fin 4` with `f k = k`, `e₁ = 0`, `a = 1`, `e₂ = 3`, the literal alternative form
`incTwoUninormAltLiteral` violates the neutral-element property `U e₂ 2 = 2` because `(3, 2)` falls
into `[f e₂, +∞] × [f a, f e₂]`, returning `3 ≠ 2`. -/
theorem exists_incTwoUninormAltLiteral_not_isTwoUninorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      IsIncTwoUninormGen f e₁ a e₂ ∧
      ¬ IsTwoUninorm (incTwoUninormAltLiteral f a e₂) e₁ a e₂ := by
  refine ⟨Fin 4, inferInstance, inferInstance, fin4IdGen, 0, 1, 3,
    fin4IdGen_isIncTwoUninormGen (by decide), ?_⟩
  intro hU
  have hneut := hU.neutral_left_of_ge (show (1 : Fin 4) ≤ 2 by decide)
  have hf1 : fin4IdGen 1 = ((1 : ℝ) : EReal) := by
    simp only [fin4IdGen_val, Fin.val_one, Nat.cast_one]
  have hf2 : fin4IdGen 2 = ((2 : ℝ) : EReal) := by
    rw [fin4IdGen_val]; norm_num
  have hf3 : fin4IdGen 3 = ((3 : ℝ) : EReal) := by
    rw [fin4IdGen_val]; norm_num
  have h1a : ¬ ((fin4IdGen 3 ≤ 0 ∧ fin4IdGen 2 ≤ 0 ∧
        fin4IdGen 3 + fin4IdGen 2 ∈ Set.range fin4IdGen) ∨
      (0 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 1 ∧ 0 ≤ fin4IdGen 2 ∧
        fin4IdGen 2 ≤ fin4IdGen 1 ∧ fin4IdGen 3 + fin4IdGen 2 ≤ fin4IdGen 1 ∧
        fin4IdGen 3 + fin4IdGen 2 ∈ Set.range fin4IdGen ∧
        (3 : Fin 4) ∉ incompSet 1 ∧ (2 : Fin 4) ∉ incompSet 1)) := by
    rintro (⟨h, _⟩ | ⟨_, h, _⟩)
    · rw [hf3, ereal_coe_le_zero_iff] at h; linarith
    · rw [hf3, hf1, EReal.coe_le_coe_iff] at h; linarith
  have h1b : ¬ (fin4IdGen 3 ≤ 0 ∧ fin4IdGen 2 ≤ 0 ∧
      fin4IdGen 3 + fin4IdGen 2 < fin4IdGen ⊥) := by
    intro ⟨h, _⟩; rw [hf3, ereal_coe_le_zero_iff] at h; linarith
  have h3 : ¬ ((0 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 1 ∧ 0 ≤ fin4IdGen 2 ∧
        fin4IdGen 2 ≤ fin4IdGen 1 ∧ fin4IdGen 1 ≤ fin4IdGen 3 + fin4IdGen 2) ∨
      (fin4IdGen 1 ≤ fin4IdGen 3 ∧ 0 ≤ fin4IdGen 2 ∧ fin4IdGen 2 ≤ fin4IdGen 1) ∨
      (0 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 1 ∧ fin4IdGen 1 ≤ fin4IdGen 2) ∨
      (0 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 1 ∧
        fin4IdGen 2 ∈ incIncompImage fin4IdGen 1) ∨
      (fin4IdGen 3 ∈ incIncompImage fin4IdGen 1 ∧
        0 ≤ fin4IdGen 2 ∧ fin4IdGen 2 ≤ fin4IdGen 1)) := by
    rintro (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨_, _, hI⟩ | ⟨hI, _⟩)
    · rw [hf3, hf1, EReal.coe_le_coe_iff] at h; linarith
    · rw [hf2, hf1, EReal.coe_le_coe_iff] at h; linarith
    · rw [hf3, hf1, EReal.coe_le_coe_iff] at h; linarith
    · exact not_mem_incIncompImage_of_linear hI
    · exact not_mem_incIncompImage_of_linear hI
  have h4 : (fin4IdGen 3 ≤ 0 ∧ 0 ≤ fin4IdGen 2) ∨
      (fin4IdGen 3 ≤ fin4IdGen 3 ∧ fin4IdGen 1 ≤ fin4IdGen 2 ∧ fin4IdGen 2 ≤ fin4IdGen 3) ∨
      (fin4IdGen 1 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 3 ∧ fin4IdGen 1 ≤ fin4IdGen 2 ∧
        fin4IdGen 2 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 2) ∨
      (fin4IdGen 3 ≤ fin4IdGen 3 ∧ fin4IdGen 3 ≤ fin4IdGen 2 ∧ fin4IdGen 2 ≤ fin4IdGen 3) :=
    Or.inr (Or.inl ⟨le_rfl, fin4IdGen_mono (by decide), fin4IdGen_mono (by decide)⟩)
  have hval : incTwoUninormAltLiteral fin4IdGen 1 3 3 2 = 3 := by
    classical
    rw [incTwoUninormAltLiteral_def, ite_eq_right h1a, ite_eq_right h1b, ite_eq_right h3,
      ite_eq_left h4]
  rw [hval] at hneut; exact absurd hneut (by decide)

/-- Corrected alternative piecewise form of the decreasing 2-uninorm `decTwoUninorm`. -/
noncomputable def decTwoUninormAlt (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if ((0 ≤ f x ∧ 0 ≤ f y ∧ f x + f y ∈ Set.range f) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ f a ≤ f x + f y ∧ f x + f y ∈ Set.range f ∧
        x ∉ incompSet a ∧ y ∉ incompSet a)) then decPseudoInv f (f x + f y)
  else if 0 ≤ f x ∧ 0 ≤ f y ∧ f ⊥ < f x + f y then ⊥
  else if (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ f x + f y ≤ f a ∧ x ∉ incompSet a ∧
        y ∉ incompSet a) ∨ (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
      (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
  else if (0 < f x ∧ f y < 0) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f e₂ ≤ f y ∧ f y < f a ∧ f y ≤ f x) ∨
      (f x < f e₂ ∧ f y < f e₂ ∧ f x ≤ f y) then x
  else if (f x < 0 ∧ 0 < f y) ∨ (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂) ∨
      (f e₂ ≤ f x ∧ f x < f a ∧ f e₂ ≤ f y ∧ f y < f a ∧ f x ≤ f y) ∨
      (f x < f e₂ ∧ f y < f e₂ ∧ f y ≤ f x) then y
  else decPseudoInv f (max (f x) (f y))

/-- Definitional expansion of `decTwoUninormAlt`. -/
lemma decTwoUninormAlt_def (f : L → EReal) (a e₂ : L) (x y : L) :
    decTwoUninormAlt f a e₂ x y = (by
      classical
      exact if ((0 ≤ f x ∧ 0 ≤ f y ∧ f x + f y ∈ Set.range f) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ f a ≤ f x + f y ∧
            f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) then
        decPseudoInv f (f x + f y)
      else if 0 ≤ f x ∧ 0 ≤ f y ∧ f ⊥ < f x + f y then ⊥
      else if (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ f x + f y ≤ f a ∧ x ∉ incompSet a ∧
            y ∉ incompSet a) ∨ (f x < f a ∧ f a ≤ f y ∧ f y ≤ 0) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y < f a) ∨ (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ decIncompImage f a) ∨
          (f x ∈ decIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
      else if (0 < f x ∧ f y < 0) ∨ (f x < f e₂ ∧ f e₂ ≤ f y ∧ f y < f a) ∨
          (f e₂ ≤ f x ∧ f x < f a ∧ f e₂ ≤ f y ∧ f y < f a ∧ f y ≤ f x) ∨
          (f x < f e₂ ∧ f y < f e₂ ∧ f x ≤ f y) then x
      else if (f x < 0 ∧ 0 < f y) ∨ (f e₂ ≤ f x ∧ f x < f a ∧ f y < f e₂) ∨
          (f e₂ ≤ f x ∧ f x < f a ∧ f e₂ ≤ f y ∧ f y < f a ∧ f x ≤ f y) ∨
          (f x < f e₂ ∧ f y < f e₂ ∧ f y ≤ f x) then y
      else decPseudoInv f (max (f x) (f y))) := rfl

/-- Exact duality `decTwoUninormAlt f a e₂ x y = incTwoUninormAlt (fun z ↦ -f z) a e₂ x y`. -/
lemma decTwoUninormAlt_eq_incTwoUninormAlt_neg {f : L → EReal}
    (hf_inj : Function.Injective f) (hf_anti : Antitone f) (a e₂ x y : L) :
    decTwoUninormAlt f a e₂ x y = incTwoUninormAlt (fun z ↦ -f z) a e₂ x y := by
  rw [decTwoUninormAlt_def, incTwoUninormAlt_def]
  apply ite5_congr
  · constructor
    · rintro (⟨hx0, hy0, hr⟩ | ⟨hax, hx0, hay, hy0, hsum, hr, hxI, hyI⟩)
      · exact Or.inl ⟨ereal_neg_nonpos_iff.mpr hx0, ereal_neg_nonpos_iff.mpr hy0,
          (ereal_neg_add_of_nonneg hx0 hy0).symm ▸ mem_range_neg_iff.mpr hr⟩
      · exact Or.inr ⟨EReal.neg_nonneg.mpr hx0, EReal.neg_le_neg_iff.mpr hax,
          EReal.neg_nonneg.mpr hy0, EReal.neg_le_neg_iff.mpr hay,
          (ereal_neg_add_of_nonpos hx0 hy0).symm ▸ EReal.neg_le_neg_iff.mpr hsum,
          (ereal_neg_add_of_nonpos hx0 hy0).symm ▸ mem_range_neg_iff.mpr hr, hxI, hyI⟩
    · rintro (⟨hx0, hy0, hr⟩ | ⟨hx0, hxa, hy0, hya, hsum, hr, hxI, hyI⟩)
      · have hx0' := ereal_neg_nonpos_iff.mp hx0; have hy0' := ereal_neg_nonpos_iff.mp hy0
        exact Or.inl ⟨hx0', hy0', mem_range_neg_iff.mp ((ereal_neg_add_of_nonneg hx0' hy0') ▸ hr)⟩
      · have hx0' := EReal.neg_nonneg.mp hx0; have hy0' := EReal.neg_nonneg.mp hy0
        exact Or.inr ⟨EReal.neg_le_neg_iff.mp hxa, hx0', EReal.neg_le_neg_iff.mp hya, hy0',
          EReal.neg_le_neg_iff.mp ((ereal_neg_add_of_nonpos hx0' hy0') ▸ hsum),
          mem_range_neg_iff.mp ((ereal_neg_add_of_nonpos hx0' hy0') ▸ hr), hxI, hyI⟩
  · constructor
    · rintro ⟨hx0, hy0, hb⟩
      exact ⟨ereal_neg_nonpos_iff.mpr hx0, ereal_neg_nonpos_iff.mpr hy0,
        (ereal_neg_add_of_nonneg hx0 hy0).symm ▸ EReal.neg_lt_neg_iff.mpr hb⟩
    · rintro ⟨hx0, hy0, hb⟩
      have hx0' := ereal_neg_nonpos_iff.mp hx0; have hy0' := ereal_neg_nonpos_iff.mp hy0
      exact ⟨hx0', hy0', EReal.neg_lt_neg_iff.mp ((ereal_neg_add_of_nonneg hx0' hy0') ▸ hb)⟩
  · constructor
    · rintro (⟨hax, hx0, hay, hy0, hs, hxI, hyI⟩ | h | h | h | h)
      · exact Or.inl ⟨EReal.neg_nonneg.mpr hx0, EReal.neg_le_neg_iff.mpr hax,
          EReal.neg_nonneg.mpr hy0, EReal.neg_le_neg_iff.mpr hay,
          (ereal_neg_add_of_nonpos hx0 hy0).symm ▸ EReal.neg_le_neg_iff.mpr hs, hxI, hyI⟩
      · exact Or.inr (Or.inl ⟨EReal.neg_lt_neg_iff.mpr h.1, EReal.neg_nonneg.mpr h.2.2,
          EReal.neg_le_neg_iff.mpr h.2.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨EReal.neg_nonneg.mpr h.2.1, EReal.neg_le_neg_iff.mpr h.1,
          EReal.neg_lt_neg_iff.mpr h.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨EReal.neg_nonneg.mpr h.2.1,
          EReal.neg_le_neg_iff.mpr h.1, decIncompImage_eq_neg_incIncompImage.mp h.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨decIncompImage_eq_neg_incIncompImage.mp h.1,
          EReal.neg_nonneg.mpr h.2.2, EReal.neg_le_neg_iff.mpr h.2.1⟩)))
    · rintro (⟨hx0, hxa, hy0, hya, hs, hxI, hyI⟩ | h | h | h | h)
      · have hx0' := EReal.neg_nonneg.mp hx0; have hy0' := EReal.neg_nonneg.mp hy0
        exact Or.inl ⟨EReal.neg_le_neg_iff.mp hxa, hx0', EReal.neg_le_neg_iff.mp hya, hy0',
          EReal.neg_le_neg_iff.mp ((ereal_neg_add_of_nonpos hx0' hy0') ▸ hs), hxI, hyI⟩
      · exact Or.inr (Or.inl ⟨EReal.neg_lt_neg_iff.mp h.1, EReal.neg_le_neg_iff.mp h.2.2,
          EReal.neg_nonneg.mp h.2.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨EReal.neg_le_neg_iff.mp h.2.1, EReal.neg_nonneg.mp h.1,
          EReal.neg_lt_neg_iff.mp h.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨EReal.neg_le_neg_iff.mp h.2.1,
          EReal.neg_nonneg.mp h.1, decIncompImage_eq_neg_incIncompImage.mpr h.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨decIncompImage_eq_neg_incIncompImage.mpr h.1,
          EReal.neg_le_neg_iff.mp h.2.2, EReal.neg_nonneg.mp h.2.1⟩)))
  · simp only [EReal.neg_lt_neg_iff, EReal.neg_le_neg_iff, EReal.neg_pos, EReal.neg_lt_zero]; tauto
  · simp only [EReal.neg_lt_neg_iff, EReal.neg_le_neg_iff, EReal.neg_pos, EReal.neg_lt_zero]; tauto
  · rintro (⟨hx0, hy0, hr⟩ | ⟨_, hx0, _, hy0, _, hr, _⟩)
    · rw [decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (Or.inl (Or.inl hr)),
        ereal_neg_add_of_nonneg hx0 hy0]
    · rw [decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti (Or.inl (Or.inl hr)),
        ereal_neg_add_of_nonpos hx0 hy0]
  · rfl
  · rfl
  · rfl
  · rfl
  · have hmax : max (f x) (f y) ∈ Set.range f ∪ Set.Ioi (f ⊥) ∪ Set.Iio (f ⊤) := by
      rcases le_total (f x) (f y) with h | h
      · rw [max_eq_right h]; exact Or.inl (Or.inl ⟨y, rfl⟩)
      · rw [max_eq_left h]; exact Or.inl (Or.inl ⟨x, rfl⟩)
    rw [decPseudoInv_eq_incPseudoInv_neg hf_inj hf_anti hmax, ereal_neg_max]

/-- Equivalence between `decTwoUninormAlt f a e₂` and `decTwoUninorm f a e₂` under
`IsDecTwoUninormGen f e₁ a e₂`. -/
lemma decTwoUninormAlt_eq_decTwoUninorm {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsDecTwoUninormGen f e₁ a e₂) (x y : L) :
    decTwoUninormAlt f a e₂ x y = decTwoUninorm f a e₂ x y := by
  rw [decTwoUninormAlt_eq_incTwoUninormAlt_neg hf.injective hf.antitone,
    incTwoUninormAlt_eq_incTwoUninorm hf.neg_isIncTwoUninormGen,
    ← decTwoUninorm_eq_incTwoUninorm_neg hf.injective hf.antitone hf.e₁_le_a hf.map_e₁
      (fun _ _ ↦ hf.cond_i) x y]

/-- Every generator satisfying `IsDecTwoUninormGen f e₁ a e₂` induces a 2-uninorm via
`decTwoUninormAlt f a e₂`. -/
theorem decTwoUninormAlt_isTwoUninorm {f : L → EReal} {e₁ a e₂ : L}
    (hf : IsDecTwoUninormGen f e₁ a e₂) :
    IsTwoUninorm (decTwoUninormAlt f a e₂) e₁ a e₂ := by
  have hEq : decTwoUninormAlt f a e₂ = decTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦ decTwoUninormAlt_eq_decTwoUninorm hf x y
  rw [hEq]; exact decTwoUninorm_isTwoUninorm hf

/-- Literal alternative piecewise form of the decreasing 2-uninorm preserving all source-text
typos (`[f ⊥, +∞)`, `[f a, f e₁] × [-∞, f a]`, `[0, f a]^2`, `incIncompImage`,
`[f e₂, f a] × [-∞, f e₂]`, and `[-∞, f e₂]^2` with `f y ≤ f x`). -/
noncomputable def decTwoUninormAltLiteral (f : L → EReal) (e₁ a e₂ : L) (x y : L) : L := by
  classical
  exact if ((0 ≤ f x ∧ 0 ≤ f y ∧ f x + f y ∈ Set.range f) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ f a ≤ f x + f y ∧ f x + f y ∈ Set.range f ∧
        x ∉ incompSet a ∧ y ∉ incompSet a)) then decPseudoInv f (f x + f y)
  else if 0 ≤ f x ∧ 0 ≤ f y ∧ f ⊥ ≤ f x + f y ∧ f x + f y < ⊤ then ⊥
  else if (f a ≤ f x ∧ f x ≤ f e₁ ∧ f y ≤ f a) ∨ (f x ≤ f a ∧ f a ≤ f y ∧ f y ≤ f e₁) ∨
      (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a) ∨
      (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ incIncompImage f a) ∨
      (f x ∈ incIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
  else if (0 ≤ f x ∧ f y ≤ 0) ∨ (f e₂ ≤ f x ∧ f x ≤ f a ∧ f y ≤ f e₂) ∨
      (f e₂ ≤ f x ∧ f x ≤ f a ∧ f e₂ ≤ f y ∧ f y ≤ f a ∧ f y ≤ f x) ∨
      (f e₂ ≥ f x ∧ f e₂ ≥ f y ∧ f y ≤ f x) then x
  else y

/-- Definitional expansion of `decTwoUninormAltLiteral`. -/
lemma decTwoUninormAltLiteral_def (f : L → EReal) (e₁ a e₂ : L) (x y : L) :
    decTwoUninormAltLiteral f e₁ a e₂ x y = (by
      classical
      exact if ((0 ≤ f x ∧ 0 ≤ f y ∧ f x + f y ∈ Set.range f) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f a ≤ f y ∧ f y ≤ 0 ∧ f a ≤ f x + f y ∧
            f x + f y ∈ Set.range f ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) then
        decPseudoInv f (f x + f y)
      else if 0 ≤ f x ∧ 0 ≤ f y ∧ f ⊥ ≤ f x + f y ∧ f x + f y < ⊤ then ⊥
      else if (f a ≤ f x ∧ f x ≤ f e₁ ∧ f y ≤ f a) ∨ (f x ≤ f a ∧ f a ≤ f y ∧ f y ≤ f e₁) ∨
          (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a) ∨
          (f a ≤ f x ∧ f x ≤ 0 ∧ f y ∈ incIncompImage f a) ∨
          (f x ∈ incIncompImage f a ∧ f a ≤ f y ∧ f y ≤ 0) then a
      else if (0 ≤ f x ∧ f y ≤ 0) ∨ (f e₂ ≤ f x ∧ f x ≤ f a ∧ f y ≤ f e₂) ∨
          (f e₂ ≤ f x ∧ f x ≤ f a ∧ f e₂ ≤ f y ∧ f y ≤ f a ∧ f y ≤ f x) ∨
          (f e₂ ≥ f x ∧ f e₂ ≥ f y ∧ f y ≤ f x) then x
      else y) := rfl

/-- On `Fin 4` with `f k = -k`, `e₁ = 0`, `a = 1`, `e₂ = 2`, the literal decreasing alternative
form violates `U e₂ 3 = 3` because `(2, 3)` falls into `[f e₂, f a] × [-∞, f e₂]`, returning
`2 ≠ 3`. -/
theorem exists_decTwoUninormAltLiteral_not_isTwoUninorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      IsDecTwoUninormGen f e₁ a e₂ ∧
      ¬ IsTwoUninorm (decTwoUninormAltLiteral f e₁ a e₂) e₁ a e₂ := by
  let f : Fin 4 → EReal := fun k ↦ -fin4IdGen k
  have hf_anti : Antitone f := fun _ _ h ↦ EReal.neg_le_neg_iff.mpr (fin4IdGen_mono h)
  refine ⟨Fin 4, inferInstance, inferInstance, f, 0, 1, 2,
    isDecTwoUninormGen_neg_of_linearOrder (fin4IdGen_isIncTwoUninormGen (by decide)), ?_⟩
  intro hU
  have hneut := hU.neutral_left_of_ge (show (1 : Fin 4) ≤ 3 by decide)
  have hf0 : f 0 = ((0 : ℝ) : EReal) := by
    simp only [f, fin4IdGen_val, Fin.val_zero, Nat.cast_zero, EReal.coe_zero, neg_zero]
  have hf1 : f 1 = ((-1 : ℝ) : EReal) := by
    simp only [f, fin4IdGen_val, Fin.val_one, Nat.cast_one, EReal.coe_neg]
  have hf2 : f 2 = ((-2 : ℝ) : EReal) := by
    simp only [f, fin4IdGen_val, ← EReal.coe_neg]; congr 1
  have hf3 : f 3 = ((-3 : ℝ) : EReal) := by
    simp only [f, fin4IdGen_val, ← EReal.coe_neg]; congr 1
  have h1 : ¬ ((0 ≤ f 2 ∧ 0 ≤ f 3 ∧ f 2 + f 3 ∈ Set.range f) ∨
      (f 1 ≤ f 2 ∧ f 2 ≤ 0 ∧ f 1 ≤ f 3 ∧ f 3 ≤ 0 ∧ f 1 ≤ f 2 + f 3 ∧
        f 2 + f 3 ∈ Set.range f ∧ (2 : Fin 4) ∉ incompSet 1 ∧ (3 : Fin 4) ∉ incompSet 1)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · rw [hf2, ereal_zero_le_coe_iff] at h; linarith
    · rw [hf1, hf2, EReal.coe_le_coe_iff] at h; linarith
  have h2 : ¬ (0 ≤ f 2 ∧ 0 ≤ f 3 ∧ f ⊥ ≤ f 2 + f 3 ∧ f 2 + f 3 < ⊤) := by
    intro ⟨h, _⟩; rw [hf2, ereal_zero_le_coe_iff] at h; linarith
  have h3 : ¬ ((f 1 ≤ f 2 ∧ f 2 ≤ f 0 ∧ f 3 ≤ f 1) ∨ (f 2 ≤ f 1 ∧ f 1 ≤ f 3 ∧ f 3 ≤ f 0) ∨
      (0 ≤ f 2 ∧ f 2 ≤ f 1 ∧ 0 ≤ f 3 ∧ f 3 ≤ f 1 ∧
        (2 : Fin 4) ∉ incompSet 1 ∧ (3 : Fin 4) ∉ incompSet 1) ∨
      (f 1 ≤ f 2 ∧ f 2 ≤ 0 ∧ f 3 ∈ incIncompImage f 1) ∨
      (f 2 ∈ incIncompImage f 1 ∧ f 1 ≤ f 3 ∧ f 3 ≤ 0)) := by
    rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, hI⟩ | ⟨hI, _⟩)
    · rw [hf1, hf2, EReal.coe_le_coe_iff] at h; linarith
    · rw [hf1, hf3, EReal.coe_le_coe_iff] at h; linarith
    · rw [hf2, ereal_zero_le_coe_iff] at h; linarith
    · exact not_mem_incIncompImage_of_linear hI
    · exact not_mem_incIncompImage_of_linear hI
  have h4 : (0 ≤ f 2 ∧ f 3 ≤ 0) ∨ (f 2 ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 3 ≤ f 2) ∨
      (f 2 ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 2 ≤ f 3 ∧ f 3 ≤ f 1 ∧ f 3 ≤ f 2) ∨
      (f 2 ≥ f 2 ∧ f 2 ≥ f 3 ∧ f 3 ≤ f 2) :=
    Or.inr (Or.inl ⟨le_rfl, hf_anti (by decide), hf_anti (by decide)⟩)
  have hval : decTwoUninormAltLiteral f 0 1 2 2 3 = 2 := by
    classical
    rw [decTwoUninormAltLiteral_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_left h4]
  rw [hval] at hneut; exact absurd hneut (by decide)

end Remark3_1_AltPiecewise

end Papers.arxiv_2211_17105
