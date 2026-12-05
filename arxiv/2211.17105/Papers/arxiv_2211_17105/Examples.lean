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
public import Papers.arxiv_2211_17105.ExampleLattices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Independence Counterexamples for Increasing Generators

This module formalizes Examples 3.1, 3.2, and 3.3 from Section 3 of Shudi Liang and Xue-ping Wang,
"Constructing 2-uninorms on bounded lattices by using additive generators" (`arXiv:2211.17105v1`),
under standard Lean axioms.

## Main declarations

- **Example 3.1 (`LatticeL1`)**: `eg1Gen_isLiteralIncTwoUninormGen`, `eg1Gen_isIncTwoUninormGen`,
  `incTwoUninorm_eg1Gen_eq_eg1TableOp`, `eg1TableOp_isTwoUninorm`.
- **Example 3.2 (`Example32Lattice`)**: `eg2Gen_isIncTwoUninormGen`, `eg2TwoUninorm_isTwoUninorm`,
  repaired `eg2ExplicitOp` (`eg2ExplicitOp_eq_incTwoUninorm`, `eg2ExplicitOp_isTwoUninorm`), and
  disproofs `eg2Gen_not_literal_cond_ii`, `eg2Gen_not_isLiteralIncTwoUninormGen`,
  `eg2PaperLiteralOp`, `eg2PaperLiteralOp_not_monotone`.
- **Example 3.3 (`LatticeL1`, `LatticeL2`, `PentagonN5`)**: `eg3Gen1`–`eg3Gen5` classifications,
  non-2-uninorms (`eg3Gen1`, `eg3Gen4`, `eg3Gen5`), 2-uninorms (`eg3Gen2_twoUninorm_isTwoUninorm`,
  `eg3Gen3_twoUninorm_isTwoUninorm`), and repaired `eg3Gen2Repaired`,
  `exists_incGen_not_cond_iii_not_isTwoUninorm`.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
Example 3.1, Example 3.2, and Example 3.3
(`\label{TB:5}`–`\label{TB:9}`) correspond respectively to sections `Example3_1`, `Example3_2`, and
`Example3_3`.

## Formalization Notes

- **Example 3.2 literal (ii) (`arXiv:2211.17105v1`, Sec. 3)**: `eg2Gen` fails literal (ii) at
  $(x_{5.6}, x_{6.6})$ with $x_{5.6} \in I_{x_7}$ (`eg2Gen_not_literal_cond_ii`).
- **Example 3.2 explicit formula (`arXiv:2211.17105v1`, Sec. 3)**: Omitting $I_{x_4}$ in the $\min$
  branch (`eg2PaperLiteralOp`) breaks monotonicity at $(x_{2.91}, x_5) \le (x_5, x_5)$
  (`eg2PaperLiteralOp_not_monotone`); `eg2ExplicitOp` restores $I_{x_4}$.
- **Example 3.3(ii) (`arXiv:2211.17105v1`, Sec. 3)**: $e_1 \parallel x_3$ in $L_1$
  (`l1_e1_incomp_x3`) and `eg3Gen2` yields a 2-uninorm (`eg3Gen2_twoUninorm_isTwoUninorm`);
  `eg3Gen2Repaired` repairs the witness.
- **Example 3.3(iii) (`arXiv:2211.17105v1`, Sec. 3)**: $\mathbb{U}(e_1, x_8) = a$
  and `eg3Gen3` yields a 2-uninorm (`eg3Gen3_twoUninorm_isTwoUninorm`);
  `exists_incGen_not_cond_iii_not_isTwoUninorm` repairs the witness on a pentagon lattice.
- **Example 3.3(v) (`arXiv:2211.17105v1`, Sec. 3)**: `eg3Gen5` fails literal (ii)
  at $(x_6, a)$ (`eg3Gen5_not_literal_cond_ii`) while satisfying guarded (ii').
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Finite integer-valued generator reflection and branch evaluation -/

section FiniteIntGen

private lemma ereal_int_le {m n : ℤ} : ((m : ℝ) : EReal) ≤ ((n : ℝ) : EReal) ↔ m ≤ n := by
  rw [EReal.coe_le_coe_iff, Int.cast_le]
private lemma ereal_int_lt {m n : ℤ} : ((m : ℝ) : EReal) < ((n : ℝ) : EReal) ↔ m < n := by
  rw [EReal.coe_lt_coe_iff, Int.cast_lt]
private lemma ereal_int_eq {m n : ℤ} : ((m : ℝ) : EReal) = ((n : ℝ) : EReal) ↔ m = n := by
  rw [EReal.coe_eq_coe_iff, Int.cast_inj]
private lemma ereal_int_zero_le {m : ℤ} : (0 : EReal) ≤ ((m : ℝ) : EReal) ↔ 0 ≤ m := by
  rw [← EReal.coe_zero, ← Int.cast_zero (R := ℝ), ereal_int_le]
private lemma ereal_int_le_zero {m : ℤ} : ((m : ℝ) : EReal) ≤ 0 ↔ m ≤ 0 := by
  rw [← EReal.coe_zero, ← Int.cast_zero (R := ℝ), ereal_int_le]
private lemma ereal_int_zero_lt {m : ℤ} : (0 : EReal) < ((m : ℝ) : EReal) ↔ 0 < m := by
  rw [← EReal.coe_zero, ← Int.cast_zero (R := ℝ), ereal_int_lt]
private lemma ereal_int_lt_zero {m : ℤ} : ((m : ℝ) : EReal) < 0 ↔ m < 0 := by
  rw [← EReal.coe_zero, ← Int.cast_zero (R := ℝ), ereal_int_lt]
private lemma ereal_int_ne_zero {m : ℤ} : ((m : ℝ) : EReal) ≠ 0 ↔ m ≠ 0 := by
  rw [← EReal.coe_zero, ← Int.cast_zero (R := ℝ), ne_eq, ereal_int_eq]
private lemma ereal_int_add {m n : ℤ} :
    ((m : ℝ) : EReal) + ((n : ℝ) : EReal) = (((m + n : ℤ) : ℝ) : EReal) := by
  rw [← EReal.coe_add, Int.cast_add]
private lemma ereal_int_mul {m n : ℤ} :
    ((m : ℝ) : EReal) * ((n : ℝ) : EReal) = (((m * n : ℤ) : ℝ) : EReal) := by
  rw [← EReal.coe_mul, Int.cast_mul]
private lemma ereal_int_min {m n : ℤ} :
    min ((m : ℝ) : EReal) ((n : ℝ) : EReal) = (((min m n : ℤ) : ℝ) : EReal) := by
  rcases le_total m n with h | h <;> simp [h, ereal_int_le.mpr]
private lemma ereal_int_max {m n : ℤ} :
    max ((m : ℝ) : EReal) ((n : ℝ) : EReal) = (((max m n : ℤ) : ℝ) : EReal) := by
  rcases le_total m n with h | h <;> simp [h, ereal_int_le.mpr]
private lemma int_isSummand_iff {L : Type*} {f : L → EReal} {g : L → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) {x z : L} :
    IsSummand (Set.range f) (f x) (f z) ↔
      g x ≠ 0 ∧ g z ≠ 0 ∧ ∃ w : L, g x = g z + g w ∧ 0 ≤ g z * g w := by
  rw [isSummand_iff]; constructor
  · rintro ⟨_, _, hx0, hz0, b, ⟨w, rfl⟩, hadd, hmul⟩; simp only [hfg] at hx0 hz0 hadd hmul
    rw [ereal_int_add, ereal_int_eq] at hadd; rw [ereal_int_mul, ereal_int_zero_le] at hmul
    exact ⟨ereal_int_ne_zero.mp hx0, ereal_int_ne_zero.mp hz0, w, hadd, hmul⟩
  · rintro ⟨hx0, hz0, w, hadd, hmul⟩
    refine ⟨⟨x, rfl⟩, ⟨z, rfl⟩, ?_, ?_, f w, ⟨w, rfl⟩, ?_, ?_⟩
    · rw [hfg x]; exact ereal_int_ne_zero.mpr hx0
    · rw [hfg z]; exact ereal_int_ne_zero.mpr hz0
    · simp only [hfg, ereal_int_add, ereal_int_eq]; exact hadd
    · simp only [hfg, ereal_int_mul, ereal_int_zero_le]; exact hmul
private lemma int_cond_i {L : Type*} [Lattice L] [BoundedOrder L] {f : L → EReal} {g : L → ℤ}
    {a : L} (hfg : ∀ x, f x = ((g x : ℝ) : EReal))
    (hc : ∀ x y : L, ((0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a) ∨ (g x ≤ 0 ∧ g y ≤ 0)) →
      (∃ z : L, g z = min (g x + g y) (g a)) ∨ min (g x + g y) (g a) < g ⊥) :
    ∀ x y : L, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥) := by
  intro x y hxy; simp only [hfg, ereal_int_zero_le, ereal_int_le, ereal_int_le_zero] at hxy
  rw [hfg x, hfg y, hfg a, hfg ⊥, ereal_int_add, ereal_int_min]
  exact (hc x y hxy).elim (fun ⟨z, hz⟩ ↦ Or.inl ⟨z, by rw [hfg z, ereal_int_eq]; exact hz⟩)
    (fun hlt ↦ Or.inr (by rw [Set.mem_Iio, ereal_int_lt]; exact hlt))
private lemma int_cond_ii {L : Type*} [LE L] {f : L → EReal} {g : L → ℤ} {a : L}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal))
    (hc : ∀ x y : L, ((0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a) ∨ (g x ≤ 0 ∧ g y ≤ 0)) →
      (∃ z : L, g x ≠ 0 ∧ g z ≠ 0 ∧ (∃ w : L, g x = g z + g w ∧ 0 ≤ g z * g w) ∧
        g y ≠ 0 ∧ (∃ w : L, g y = g z + g w ∧ 0 ≤ g z * g w)) → x ≤ y ∨ y ≤ x) :
    ∀ x y : L, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
      AreComparable x y := by
  rintro x y hxy ⟨z, hzx, hzy⟩; rw [int_isSummand_iff hfg] at hzx hzy; rw [areComparable_iff]
  simp only [hfg, ereal_int_zero_le, ereal_int_le, ereal_int_le_zero] at hxy
  exact hc x y hxy ⟨z, hzx.1, hzx.2.1, hzx.2.2, hzy.1, hzy.2.2⟩
private lemma int_cond_ii' {L : Type*} [LE L] {f : L → EReal} {g : L → ℤ} {a : L}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal))
    (hc : ∀ x y : L, ((g x ≤ 0 ∧ g y ≤ 0) ∨
        (0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a ∧ (x ≤ a ∨ a ≤ x) ∧ (y ≤ a ∨ a ≤ y))) →
      (∃ z : L, g x ≠ 0 ∧ g z ≠ 0 ∧ (∃ w : L, g x = g z + g w ∧ 0 ≤ g z * g w) ∧
        g y ≠ 0 ∧ (∃ w : L, g y = g z + g w ∧ 0 ≤ g z * g w)) → x ≤ y ∨ y ≤ x) :
    ∀ x y : L, ((f x ≤ 0 ∧ f y ≤ 0) ∨
        (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a)) →
      (∃ z, IsSummand (Set.range f) (f x) (f z) ∧ IsSummand (Set.range f) (f y) (f z)) →
      AreComparable x y := by
  rintro x y hxy ⟨z, hzx, hzy⟩; rw [int_isSummand_iff hfg] at hzx hzy; rw [areComparable_iff]
  simp only [hfg, ereal_int_zero_le, ereal_int_le, ereal_int_le_zero,
    not_mem_incompSet_iff_areComparable, areComparable_iff] at hxy
  exact hc x y hxy ⟨z, hzx.1, hzx.2.1, hzx.2.2, hzy.1, hzy.2.2⟩
private lemma int_cond_iii {L : Type*} [PartialOrder L] {f : L → EReal} {g : L → ℤ} {e₁ a : L}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal))
    (hc : ∀ x y : L, g x < 0 → 0 < g y → g y ≤ g a → x ≤ e₁ → x ≠ e₁ → x ≤ y ∨ y ≤ x) :
    ∀ x y : L, f x < 0 → 0 < f y → f y ≤ f a → x < e₁ → AreComparable x y := by
  intro x y hx hy0 hya hxe
  simp only [hfg, ereal_int_lt_zero, ereal_int_zero_lt, ereal_int_le] at hx hy0 hya
  exact areComparable_iff.mpr (hc x y hx hy0 hya hxe.le hxe.ne)
private lemma int_cond_iv {L : Type*} [LE L] {f : L → EReal} {g : L → ℤ} {a : L}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal))
    (hc1 : ∀ x y : L, g a ≤ g x → g x < g y → x ≤ y ∨ y ≤ x)
    (hc2 : ∀ x y : L, g x < 0 → 0 < g a → g a ≤ g y → x ≤ y ∨ y ≤ x) :
    (∀ x y : L, f a ≤ f x → f x < f y → AreComparable x y) ∧
      (∀ x y : L, f x < 0 → 0 < f a → f a ≤ f y → AreComparable x y) :=
  ⟨fun x y hx hxy ↦ by simp only [hfg, ereal_int_le, ereal_int_lt] at hx hxy
                       exact areComparable_iff.mpr (hc1 x y hx hxy),
   fun x y hx hfa hy ↦ by
     simp only [hfg, ereal_int_lt_zero, ereal_int_zero_lt, ereal_int_le] at hx hfa hy
     exact areComparable_iff.mpr (hc2 x y hx hfa hy)⟩
private lemma int_cond_iv_sharp {L : Type*} [LE L] {f : L → EReal} {g : L → ℤ} {a : L}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hc1 : ∀ x y : L, g a ≤ g x → g x < g y → x ≤ y ∨ y ≤ x)
    (hc2 : ∀ x y : L, g x < 0 → g a ≤ g y → x ≤ y ∨ y ≤ x) :
    (∀ x y : L, f a ≤ f x → f x < f y → AreComparable x y) ∧
      (∀ x y : L, f x < 0 → f a ≤ f y → AreComparable x y) :=
  ⟨(int_cond_iv hfg hc1 fun x y hx _ hy ↦ hc2 x y hx hy).1, fun x y hx hy ↦ by
    simp only [hfg, ereal_int_lt_zero, ereal_int_le] at hx hy
    exact areComparable_iff.mpr (hc2 x y hx hy)⟩
private lemma int_cond_v {L : Type*} [Lattice L] [BoundedOrder L] {f : L → EReal} {g : L → ℤ}
    {a : L} (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hf_inj : Function.Injective f)
    (hc : ∀ x y z : L, 0 < g x → g x < g a → 0 < g y → g y < g a →
      g z = g x + g y → 0 < g z → g z ≤ g a → z ≤ a ∨ a ≤ z) :
    ∀ x y : L, 0 < f x → f x < f a → 0 < f y → f y < f a → f x + f y ∈ Set.range f →
      0 < f x + f y → f x + f y ≤ f a → AreComparable (incPseudoInv f (f x + f y)) a := by
  intro x y hx0 hxa hy0 hya ⟨z, hz⟩ hpos hle
  rw [← hz, incPseudoInv_apply hf_inj z, areComparable_iff]
  simp only [hfg, ereal_int_zero_lt, ereal_int_lt, ereal_int_add, ereal_int_eq,
    ereal_int_le] at hx0 hxa hy0 hya hz hpos hle
  rw [← hz] at hpos hle; exact hc x y z hx0 hxa hy0 hya hz hpos hle
private def intCompOp {L : Type*} [LE L] [DecidableRel (· ≤ · : L → L → Prop)]
    (g : L → ℤ) (lookup : ℤ → L) (a e₂ x y : L) : L :=
  if g x ≤ 0 ∧ g y ≤ 0 then lookup (g x + g y)
  else if 0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a ∧ (x ≤ a ∨ a ≤ x) ∧ (y ≤ a ∨ a ≤ y) then
    lookup (min (g x + g y) (g a))
  else if (g a < g x ∧ 0 ≤ g y ∧ g y ≤ g a) ∨ (0 ≤ g x ∧ g x ≤ g a ∧ g a < g y) ∨
      (0 ≤ g x ∧ g x ≤ g a ∧ ¬ (y ≤ a ∨ a ≤ y) ∧ 0 < g y ∧ g y < g a) ∨
      (¬ (x ≤ a ∨ a ≤ x) ∧ 0 < g x ∧ g x < g a ∧ 0 ≤ g y ∧ g y ≤ g a) then a
  else if (g e₂ < g x ∧ g e₂ < g y) ∨ (g e₂ < g x ∧ g a < g y ∧ g y ≤ g e₂) ∨
      (g a < g x ∧ g x ≤ g e₂ ∧ g e₂ < g y) then if g x ≤ g y then y else x
  else if g x ≤ g y then x else y
private lemma intCompOp_eq_incTwoUninorm {L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableRel (· ≤ · : L → L → Prop)] {f : L → EReal} {g : L → ℤ} (lookup : ℤ → L)
    {a e₂ : L} (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) (hf_inj : Function.Injective f)
    (hf_mono : Monotone f) (hlookup_eq : ∀ z : L, lookup (g z) = z)
    (hlookup_bot : ∀ v : ℤ, v < g ⊥ → lookup v = ⊥)
    (hcond_i : ∀ x y : L, ((0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a) ∨ (g x ≤ 0 ∧ g y ≤ 0)) →
      (∃ z : L, g z = min (g x + g y) (g a)) ∨ min (g x + g y) (g a) < g ⊥)
    (hgbot : g ⊥ ≤ 0) (hga : 0 ≤ g a) (x y : L) :
    incTwoUninorm f a e₂ x y = intCompOp g lookup a e₂ x y := by
  classical
  rw [incTwoUninorm_def]
  change (if f x ≤ 0 ∧ f y ≤ 0 then _ else _) = (if g x ≤ 0 ∧ g y ≤ 0 then _ else _)
  have h2 : (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧ x ∉ incompSet a ∧ y ∉ incompSet a) ↔
      (0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a ∧ (x ≤ a ∨ a ≤ x) ∧ (y ≤ a ∨ a ≤ y)) := by
    simp only [hfg, ereal_int_zero_le, ereal_int_le, not_mem_incompSet_iff_areComparable,
      areComparable_iff]
  have hF : ∀ u, f u ∈ incIncompImage f a ↔ ¬ (u ≤ a ∨ a ≤ u) ∧ 0 < g u ∧ g u < g a := fun u ↦ by
    rw [mem_incIncompImage_of_inj hf_inj, mem_incompSet_iff_not_areComparable, areComparable_iff]
    simp only [hfg, ereal_int_zero_lt, ereal_int_lt]
  have h3 : ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
        (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
        (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) ↔
      ((g a < g x ∧ 0 ≤ g y ∧ g y ≤ g a) ∨ (0 ≤ g x ∧ g x ≤ g a ∧ g a < g y) ∨
        (0 ≤ g x ∧ g x ≤ g a ∧ ¬ (y ≤ a ∨ a ≤ y) ∧ 0 < g y ∧ g y < g a) ∨
        (¬ (x ≤ a ∨ a ≤ x) ∧ 0 < g x ∧ g x < g a ∧ 0 ≤ g y ∧ g y ≤ g a)) := by
    rw [hF x, hF y]; simp only [hfg, ereal_int_lt, ereal_int_zero_le, ereal_int_le, and_assoc]
  by_cases c1 : g x ≤ 0 ∧ g y ≤ 0
  · rw [ite_eq_left (by simp only [hfg, ereal_int_le_zero]; exact c1), ite_eq_left c1]
    have hsum : min (g x + g y) (g a) = g x + g y := min_eq_left ((add_nonpos c1.1 c1.2).trans hga)
    rcases hcond_i x y (Or.inr c1) with ⟨z, hz⟩ | hlt
    · rw [hsum] at hz; rw [hfg x, hfg y, ereal_int_add, ← hz, ← hfg z,
        incPseudoInv_apply hf_inj, hlookup_eq]
    · rw [hsum] at hlt; rw [incPseudoInv_of_lt_bot hf_mono (by
        rw [hfg x, hfg y, hfg ⊥, ereal_int_add, ereal_int_lt]; exact hlt), hlookup_bot _ hlt]
  · rw [ite_eq_right (by simp only [hfg, ereal_int_le_zero]; exact c1), ite_eq_right c1]
    by_cases c2 : 0 ≤ g x ∧ g x ≤ g a ∧ 0 ≤ g y ∧ g y ≤ g a ∧ (x ≤ a ∨ a ≤ x) ∧ (y ≤ a ∨ a ≤ y)
    · rw [ite_eq_left (h2.mpr c2), ite_eq_left c2]
      rcases hcond_i x y (Or.inl ⟨c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1⟩) with ⟨z, hz⟩ | hlt
      · rw [hfg x, hfg y, hfg a, ereal_int_add, ereal_int_min, ← hz, ← hfg z,
          incPseudoInv_apply hf_inj, hlookup_eq]
      · exact False.elim (hlt.not_ge (hgbot.trans (le_min (add_nonneg c2.1 c2.2.2.1) hga)))
    · rw [ite_eq_right (mt h2.mp c2), ite_eq_right c2]
      by_cases c3 : (g a < g x ∧ 0 ≤ g y ∧ g y ≤ g a) ∨ (0 ≤ g x ∧ g x ≤ g a ∧ g a < g y) ∨
          (0 ≤ g x ∧ g x ≤ g a ∧ ¬ (y ≤ a ∨ a ≤ y) ∧ 0 < g y ∧ g y < g a) ∨
          (¬ (x ≤ a ∨ a ≤ x) ∧ 0 < g x ∧ g x < g a ∧ 0 ≤ g y ∧ g y ≤ g a)
      · rw [ite_eq_left (h3.mpr c3), ite_eq_left c3]
      · rw [ite_eq_right (mt h3.mp c3), ite_eq_right c3]
        by_cases c4 : (g e₂ < g x ∧ g e₂ < g y) ∨ (g e₂ < g x ∧ g a < g y ∧ g y ≤ g e₂) ∨
            (g a < g x ∧ g x ≤ g e₂ ∧ g e₂ < g y)
        · rw [ite_eq_left (by simp only [hfg, ereal_int_lt, ereal_int_le]; exact c4),
            ite_eq_left c4]
          rcases le_total (g x) (g y) with h | h
          · rw [ite_eq_left h, hfg x, hfg y, ereal_int_max, max_eq_right h, ← hfg y,
              incPseudoInv_apply hf_inj]
          · rcases eq_or_lt_of_le h with heq | hgt
            · have hxy : x = y := hf_inj (by rw [hfg x, hfg y, heq])
              rw [hxy, ite_eq_left le_rfl, max_self, incPseudoInv_apply hf_inj]
            · rw [ite_eq_right (not_le_of_gt hgt), hfg x, hfg y, ereal_int_max, max_eq_left h,
                ← hfg x, incPseudoInv_apply hf_inj]
        · rw [ite_eq_right (by simp only [hfg, ereal_int_lt, ereal_int_le]; exact c4),
            ite_eq_right c4]
          rcases le_total (g x) (g y) with h | h
          · rw [ite_eq_left h, hfg x, hfg y, ereal_int_min, min_eq_left h, ← hfg x,
              incPseudoInv_apply hf_inj]
          · rcases eq_or_lt_of_le h with heq | hgt
            · have hxy : x = y := hf_inj (by rw [hfg x, hfg y, heq])
              rw [hxy, ite_eq_left le_rfl, min_self, incPseudoInv_apply hf_inj]
            · rw [ite_eq_right (not_le_of_gt hgt), hfg x, hfg y, ereal_int_min, min_eq_right h,
                ← hfg y, incPseudoInv_apply hf_inj]
private lemma isTwoUninorm_of_intCompOp {L : Type*} [Lattice L]
    {U : L → L → L} {e₁ a e₂ : L} (he₁a : e₁ ≤ a) (hae₂ : a ≤ e₂)
    (hcomm : ∀ x y : L, U x y = U y x) (hassoc : ∀ x y z : L, U (U x y) z = U x (U y z))
    (hmono : ∀ x₁ x₂ y : L, x₁ ≤ x₂ → U x₁ y ≤ U x₂ y)
    (hn1 : ∀ x : L, x ≤ a → U e₁ x = x) (hn2 : ∀ x : L, a ≤ x → U e₂ x = x) :
    IsTwoUninorm U e₁ a e₂ := by
  refine ⟨he₁a, hae₂, hcomm, hassoc, fun x₁ x₂ y₁ y₂ hx hy ↦ ?_, hn1, hn2⟩
  calc U x₁ y₁ ≤ U x₂ y₁ := hmono x₁ x₂ y₁ hx
    _ = U y₁ x₂ := hcomm x₂ y₁
    _ ≤ U y₂ x₂ := hmono y₁ y₂ x₂ hy
    _ = U x₂ y₂ := hcomm y₂ x₂
private def listLookup {L : Type*} (elems : List L) (dflt : L) (g : L → ℤ) (v : ℤ) : L :=
  (elems.find? fun z ↦ g z == v).getD dflt
private lemma listLookup_bot {L : Type*} [LE L] [BoundedOrder L] (elems : List L)
    (g : L → ℤ) (hmin : ∀ z ∈ elems, g ⊥ ≤ g z) (v : ℤ) (hv : v < g ⊥) :
    listLookup elems ⊥ g v = ⊥ := by
  have hnone : ∀ z ∈ elems, ¬ (g z == v) = true := by
    intro z hz h; rw [beq_iff_eq] at h; have := hmin z hz; omega
  rw [listLookup, List.find?_eq_none.mpr hnone]; rfl
private def l1Elems : List LatticeL1 :=
  [.zero, .x1, .x2, .e1, .x3, .x4, .x5, .x6, .a, .x7, .x8, .x9, .e2, .x10, .x11, .one]
private def l2Elems : List LatticeL2 :=
  [.zero, .x1, .x2, .e1, .x3, .x4, .x5, .x6, .a, .x7, .x8, .x9, .e2, .x10, .x11, .one]

private lemma l12_ereal_of_cases {L : Type*} {f : L → EReal} {g : L → ℤ}
    (h1 : ∀ z, f z = if g z = -11 then (-11 : EReal) else if g z = -8 then -8 else if g z = -4
      then -4 else if g z = 0 then 0 else if g z = 6 then 6 else if g z = 9 then 9 else if g z = 10
      then 10 else if g z = 11 then 11 else if g z = 12 then 12 else if g z = 13 then 13
      else if g z = 14 then 14 else if g z = 15 then 15 else if g z = 17 then 17
      else if g z = 18 then 18 else if g z = 19 then 19 else if g z = 20 then 20
      else if g z = 22 then 22 else 24)
    (h2 : ∀ z, g z ∈ [-11, -8, -4, 0, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24])
    (x : L) : f x = ((g x : ℝ) : EReal) := by
  have hx := h2 x; rw [h1 x]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> (rw [h]; norm_num); all_goals rfl

end FiniteIntGen

/-! ### First finite example -/

section Example3_1

private def eg1Val : LatticeL1 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 6 | .x4 => 12 | .x5 => 9 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg1Gen_eq (x : LatticeL1) : eg1Gen x = ((eg1Val x : ℝ) : EReal) :=
  l12_ereal_of_cases (fun z ↦ by cases z <;> rfl) (fun z ↦ by cases z <;> decide) x
private lemma eg1_cond_i_int :
    ∀ x y : LatticeL1, ((0 ≤ eg1Val x ∧ eg1Val x ≤ eg1Val .a ∧
        0 ≤ eg1Val y ∧ eg1Val y ≤ eg1Val .a) ∨ (eg1Val x ≤ 0 ∧ eg1Val y ≤ 0)) →
      (∃ z : LatticeL1, eg1Val z = min (eg1Val x + eg1Val y) (eg1Val .a)) ∨
        min (eg1Val x + eg1Val y) (eg1Val .a) < eg1Val (⊥ : LatticeL1) := by
  intro x; cases x <;> decide

/-- The finite additive generator `eg1Gen` satisfies all literal generator hypotheses on
`LatticeL1` with parameters `(.e1, .a, .e2)`. -/
theorem eg1Gen_isLiteralIncTwoUninormGen : IsLiteralIncTwoUninormGen eg1Gen .e1 .a .e2 := by
  refine ⟨LatticeL1.e1_le_a, LatticeL1.a_le_e2, eg1Gen_injective, eg1Gen_monotone, rfl,
    int_cond_i eg1Gen_eq eg1_cond_i_int, int_cond_ii eg1Gen_eq (fun x ↦ by cases x <;> decide),
    int_cond_iii eg1Gen_eq (fun x ↦ by cases x <;> decide),
    int_cond_iv eg1Gen_eq (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide),
    int_cond_v eg1Gen_eq eg1Gen_injective (fun x y ↦ by cases x <;> cases y <;> decide)⟩

/-- The finite additive generator `eg1Gen` satisfies the sharp increasing-generator hypotheses
on `LatticeL1` with parameters `(.e1, .a, .e2)`. -/
theorem eg1Gen_isIncTwoUninormGen : IsIncTwoUninormGen eg1Gen .e1 .a .e2 :=
  eg1Gen_isLiteralIncTwoUninormGen.to_isIncTwoUninormGen LatticeL1.e1_lt_a
    (Or.inl LatticeL1.a_lt_e2)

/-- The 2-uninorm induced by `eg1Gen` on `LatticeL1` coincides pointwise with the explicit
operation table `eg1TableOp`. -/
theorem incTwoUninorm_eg1Gen_eq_eg1TableOp (x y : LatticeL1) :
    incTwoUninorm eg1Gen .a .e2 x y = eg1TableOp x y := by
  refine (intCompOp_eq_incTwoUninorm (listLookup l1Elems ⊥ eg1Val) eg1Gen_eq eg1Gen_injective
    eg1Gen_monotone (fun z ↦ by cases z <;> decide)
    (listLookup_bot l1Elems eg1Val (fun z _ ↦ by cases z <;> decide))
    eg1_cond_i_int (by decide) (by decide) x y).trans ?_
  revert y; cases x <;> decide

/-- The explicit operation table `eg1TableOp` is a 2-uninorm on `LatticeL1` with parameters
`(.e1, .a, .e2)`. -/
theorem eg1TableOp_isTwoUninorm : IsTwoUninorm eg1TableOp .e1 .a .e2 := by
  have h := incTwoUninorm_isTwoUninorm eg1Gen_isIncTwoUninormGen
  rwa [show incTwoUninorm eg1Gen .a .e2 = eg1TableOp from
    funext fun x ↦ funext fun y ↦ incTwoUninorm_eg1Gen_eq_eg1TableOp x y] at h

end Example3_1

/-! ### Infinite real-indexed example -/

section Example3_2

private lemma ereal_coe_min {r s : ℝ} :
    min (r : EReal) (s : EReal) = ((min r s : ℝ) : EReal) := by
  rcases le_total r s with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
private lemma eg2_x0_val : eg2_x0.val = 0 := rfl
private lemma eg2_x291_val : eg2_x291.val = 291 / 100 := rfl
private lemma eg2_x4_val : eg2_x4.val = 4 := rfl
private lemma eg2_x5_val : eg2_x5.val = 5 := rfl
private lemma eg2_x56_val : eg2_x56.val = 56 / 10 := rfl
private lemma eg2_x66_val : eg2_x66.val = 66 / 10 := rfl
private lemma eg2_x7_val : eg2_x7.val = 7 := rfl
private lemma eg2_x9_val : eg2_x9.val = 9 := rfl
private lemma eg2Branch_mem_iff (b : Eg2Branch) (r : ℝ) : b.mem r ↔ match b with
    | .B => 0 ≤ r ∧ r ≤ 2 | .CL => 2 < r ∧ r ≤ 22 / 10 | .LL => 23 / 10 ≤ r ∧ r ≤ 24 / 10
    | .LLi => 24 / 10 < r ∧ r ≤ 249 / 100 | .RL => 25 / 10 ≤ r ∧ r ≤ 271 / 100
    | .RLi => 271 / 100 < r ∧ r ≤ 279 / 100 | .RLo => 28 / 10 ≤ r ∧ r ≤ 29 / 10
    | .LLo => 291 / 100 ≤ r ∧ r ≤ 299 / 100 | .P3 => r = 3 | .P4 => r = 4 | .P5 => r = 5
    | .CU => 5 < r ∧ r ≤ 549 / 100 | .RUo => 551 / 100 ≤ r ∧ r ≤ 56 / 10
    | .LU => 561 / 100 ≤ r ∧ r ≤ 57 / 10 | .P579 => r = 579 / 100
    | .LUo => 58 / 10 ≤ r ∧ r ≤ 59 / 10 | .C69 => 6 ≤ r ∧ r < 9 | .P9 => r = 9
    | .C99 => 9 < r ∧ r < 99 / 10 | .T => 99 / 10 ≤ r ∧ r ≤ 10 := by cases b <;> exact Iff.rfl
private lemma eg2_eq_x4_of_val {x : Example32Lattice} (h : x.val = 4) : x = eg2_x4 :=
  Example32Lattice.ext (h.trans eg2_x4_val.symm)
private lemma eg2_eq_x7_of_val {x : Example32Lattice} (h : x.val = 7) : x = eg2_x7 :=
  Example32Lattice.ext (h.trans eg2_x7_val.symm)
private lemma eg2_eq_x9_of_val {x : Example32Lattice} (h : x.val = 9) : x = eg2_x9 :=
  Example32Lattice.ext (h.trans eg2_x9_val.symm)
private lemma eg2Gen_le_zero {x : Example32Lattice} : eg2Gen x ≤ 0 ↔ x.val ≤ 4 := by
  rw [eg2Gen_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact sub_nonpos
private lemma eg2Gen_lt_zero {x : Example32Lattice} : eg2Gen x < 0 ↔ x.val < 4 := by
  rw [eg2Gen_apply, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact sub_neg
private lemma eg2Gen_zero_le {x : Example32Lattice} : 0 ≤ eg2Gen x ↔ 4 ≤ x.val := by
  rw [eg2Gen_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact sub_nonneg
private lemma eg2Gen_zero_lt {x : Example32Lattice} : 0 < eg2Gen x ↔ 4 < x.val := by
  rw [eg2Gen_apply, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact sub_pos
private lemma eg2Gen_le_x7 {x : Example32Lattice} : eg2Gen x ≤ eg2Gen eg2_x7 ↔ x.val ≤ 7 := by
  rw [eg2Gen_apply, eg2Gen_map_x7, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
private lemma eg2Gen_lt_x7 {x : Example32Lattice} : eg2Gen x < eg2Gen eg2_x7 ↔ x.val < 7 := by
  rw [eg2Gen_apply, eg2Gen_map_x7, EReal.coe_lt_coe_iff]; constructor <;> intro h <;> linarith
private lemma eg2Gen_x7_lt {x : Example32Lattice} : eg2Gen eg2_x7 < eg2Gen x ↔ 7 < x.val := by
  rw [eg2Gen_map_x7, eg2Gen_apply, EReal.coe_lt_coe_iff]; constructor <;> intro h <;> linarith
private lemma eg2Gen_le_x9 {x : Example32Lattice} : eg2Gen x ≤ eg2Gen eg2_x9 ↔ x.val ≤ 9 := by
  rw [eg2Gen_apply, eg2Gen_map_x9, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
private lemma eg2Gen_x9_lt {x : Example32Lattice} : eg2Gen eg2_x9 < eg2Gen x ↔ 9 < x.val := by
  rw [eg2Gen_map_x9, eg2Gen_apply, EReal.coe_lt_coe_iff]; constructor <;> intro h <;> linarith
private lemma branchOf_eg2_x4 : branchOf eg2_x4 = .P4 := by
  rw [branchOf_eq_iff, eg2Branch_mem_iff]; exact eg2_x4_val
private lemma branchOf_eg2_x7 : branchOf eg2_x7 = .C69 := by
  rw [branchOf_eq_iff, eg2Branch_mem_iff]; norm_num [eg2_x7_val]
private lemma branchOf_eg2_x9 : branchOf eg2_x9 = .P9 := by
  rw [branchOf_eq_iff, eg2Branch_mem_iff]; exact eg2_x9_val
private lemma eg2_val_lt_6_and_not_incomp {x : Example32Lattice}
    (hx6 : x.val < 6) (hxI : x ∉ incompSet eg2_x7) : branchOf x < .C69 := by
  rw [eg2_mem_incompSet_x7_iff] at hxI; have hm := branchOf_mem x
  cases hbx : branchOf x
  all_goals
    rw [hbx] at hm
    first | decide | exact absurd (Or.inl hbx) hxI | exact absurd (Or.inr hbx) hxI |
      (rw [eg2Branch_mem_iff] at hm; simp only at hm; linarith)
private lemma eg2_summand_eq_of_val_bounds {u z : Example32Lattice}
    (hs : IsSummand (Set.range eg2Gen) (eg2Gen u) (eg2Gen z)) :
    ∃ w : Example32Lattice,
      u.val - 4 = (z.val - 4) + (w.val - 4) ∧ 0 ≤ (z.val - 4) * (w.val - 4) ∧ z.val - 4 ≠ 0 := by
  rw [isSummand_iff] at hs; rcases hs with ⟨_, _, _, hz0, b, ⟨w, rfl⟩, hadd, hmul⟩
  rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hadd
  rw [eg2Gen_apply, eg2Gen_apply, ← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hmul
  rw [eg2Gen_apply, ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff] at hz0
  exact ⟨w, hadd, hmul, hz0⟩
private lemma eg2_summand_unique_of_2_lt_lt_4 {u z : Example32Lattice}
    (hu2 : 2 < u.val) (hu4 : u.val < 4)
    (hs : IsSummand (Set.range eg2Gen) (eg2Gen u) (eg2Gen z)) : u.val = z.val := by
  obtain ⟨w, hadd, hmul, hz0⟩ := eg2_summand_eq_of_val_bounds hs
  have hzneg : z.val - 4 < 0 ∧ w.val - 4 ≤ 0 := by
    rcases lt_or_gt_of_ne hz0 with hzlt | hzgt
    · exact ⟨hzlt, not_lt.mp fun hwgt ↦ by nlinarith⟩
    · have : 0 ≤ w.val - 4 := not_lt.mp fun hwlt ↦ by nlinarith
      linarith
  have hz3 := eg2_val_le_3_of_val_lt_4 (x := z) (by linarith [hzneg.1])
  have hw4 : w.val = 4 := by
    by_contra hwne
    have := eg2_val_le_3_of_val_lt_4 (x := w) (lt_of_le_of_ne (by linarith [hzneg.2]) hwne)
    linarith
  linarith
private lemma eg2_summand_unique_of_4_lt_lt_6 {u z : Example32Lattice}
    (hu4 : 4 < u.val) (hu6 : u.val < 6)
    (hs : IsSummand (Set.range eg2Gen) (eg2Gen u) (eg2Gen z)) : u.val = z.val := by
  obtain ⟨w, hadd, hmul, hz0⟩ := eg2_summand_eq_of_val_bounds hs
  have hzpos : 0 < z.val - 4 ∧ 0 ≤ w.val - 4 := by
    rcases lt_or_gt_of_ne hz0 with hzlt | hzgt
    · have : w.val - 4 ≤ 0 := not_lt.mp fun hwgt ↦ by nlinarith
      linarith
    · exact ⟨hzgt, not_lt.mp fun hwlt ↦ by nlinarith⟩
  have hz5 := eg2_5_le_val_of_4_lt_val (x := z) (by linarith [hzpos.1])
  have hw4 : w.val = 4 := by
    by_contra hwne
    have := eg2_5_le_val_of_4_lt_val (x := w)
      (lt_of_le_of_ne (by linarith [hzpos.2]) (Ne.symm hwne))
    linarith
  linarith

/-- The real-indexed additive generator `eg2Gen` satisfies the sharp increasing-generator
hypotheses on `Example32Lattice` with parameters `(eg2_x4, eg2_x7, eg2_x9)`. -/
theorem eg2Gen_isIncTwoUninormGen : IsIncTwoUninormGen eg2Gen eg2_x4 eg2_x7 eg2_x9 := by
  refine ⟨eg2_x4_le_x7, eg2_x7_le_x9, Or.inl eg2_x7_lt_x9, eg2Gen_injective, eg2Gen_monotone,
    eg2Gen_map_x4, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro x y (⟨hx0, hxa, hy0, hya⟩ | ⟨hx0, hy0⟩)
    · rw [eg2Gen_zero_le] at hx0 hy0; rw [eg2Gen_le_x7] at hxa hya
      rcases eq_or_lt_of_le hx0 with hx4 | hx4lt
      · exact Or.inl ⟨y, by rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_map_x7, ← EReal.coe_add,
          ← hx4, min_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))]; congr 1; ring⟩
      · rcases eq_or_lt_of_le hy0 with hy4 | hy4lt
        · exact Or.inl ⟨x, by rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_map_x7, ← EReal.coe_add,
            ← hy4, min_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))]; congr 1; ring⟩
        · have := eg2_5_le_val_of_4_lt_val hx4lt; have := eg2_5_le_val_of_4_lt_val hy4lt
          exact Or.inl ⟨⟨min (x.val + y.val - 4) 7, isInEg2Set_of_Icc_6_7
            (le_min (by linarith) (by norm_num)) (min_le_right _ _)⟩, by
            rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_apply, eg2Gen_map_x7, ← EReal.coe_add,
              ereal_coe_min, EReal.coe_eq_coe_iff]; simp [min_def]; split_ifs <;> linarith⟩
    · rw [eg2Gen_le_zero] at hx0 hy0
      rw [min_eq_left (by rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_map_x7, ← EReal.coe_add,
        EReal.coe_le_coe_iff]; linarith)]
      rcases eq_or_lt_of_le hx0 with hx4 | hx4lt
      · exact Or.inl ⟨y, by rw [eg2Gen_apply, eg2Gen_apply, ← hx4, ← EReal.coe_add]; congr 1; ring⟩
      · rcases eq_or_lt_of_le hy0 with hy4 | hy4lt
        · exact Or.inl ⟨x, by
            rw [eg2Gen_apply, eg2Gen_apply, ← hy4, ← EReal.coe_add]; congr 1; ring⟩
        · have := eg2_val_le_3_of_val_lt_4 hx4lt; have := eg2_val_le_3_of_val_lt_4 hy4lt
          rcases lt_or_ge (x.val + y.val - 4) 0 with hs0 | hs0
          · exact Or.inr (by rw [Set.mem_Iio, eg2_bot_eq_x0, eg2Gen_map_x0, eg2Gen_apply,
              eg2Gen_apply, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith)
          · exact Or.inl ⟨⟨x.val + y.val - 4, isInEg2Set_of_Icc_0_2 hs0 (by linarith)⟩, by
              rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_apply, ← EReal.coe_add]; congr 1; ring⟩
  · have hne4 : ∀ u z, IsSummand (Set.range eg2Gen) (eg2Gen u) (eg2Gen z) → u.val ≠ 4 :=
      fun u z h heq ↦ not_isSummand_zero _ _
        ((show eg2Gen u = 0 by rw [eg2Gen_apply, heq, sub_self, EReal.coe_zero]) ▸ h)
    rintro x y (⟨hx0, hy0⟩ | ⟨hx0, hxa, hy0, hya, hxI, hyI⟩) ⟨z, hzx, hzy⟩
    · rw [eg2Gen_le_zero] at hx0 hy0
      have hx4 := lt_of_le_of_ne hx0 (hne4 x z hzx); have hy4 := lt_of_le_of_ne hy0 (hne4 y z hzy)
      rcases le_or_gt x.val 2 with hx2 | hx2
      · exact eg2_areComparable_of_val_le_2 hx2
      · rcases le_or_gt y.val 2 with hy2 | hy2
        · exact (eg2_areComparable_of_val_le_2 hy2).symm
        · exact (Example32Lattice.ext ((eg2_summand_unique_of_2_lt_lt_4 hx2 hx4 hzx).trans
            (eg2_summand_unique_of_2_lt_lt_4 hy2 hy4 hzy).symm)) ▸ AreComparable.refl x
    · rw [eg2Gen_zero_le] at hx0 hy0; rw [eg2Gen_le_x7] at hxa hya
      have hx4 := lt_of_le_of_ne hx0 (hne4 x z hzx).symm
      have hy4 := lt_of_le_of_ne hy0 (hne4 y z hzy).symm
      rcases lt_or_ge x.val 6 with hx6 | hx6
      · rcases lt_or_ge y.val 6 with hy6 | hy6
        · exact (Example32Lattice.ext ((eg2_summand_unique_of_4_lt_lt_6 hx4 hx6 hzx).trans
            (eg2_summand_unique_of_4_lt_lt_6 hy4 hy6 hzy).symm)) ▸ AreComparable.refl x
        · have hby : branchOf y = .C69 := branchOf_eq_iff.mpr ⟨hy6, by linarith⟩
          exact AreComparable.of_le (eg2_le_iff.mpr
            (Or.inl (hby.symm ▸ eg2_val_lt_6_and_not_incomp hx6 hxI)))
      · rcases lt_or_ge y.val 6 with hy6 | hy6
        · have hbx : branchOf x = .C69 := branchOf_eq_iff.mpr ⟨hx6, by linarith⟩
          exact AreComparable.of_ge (eg2_le_iff.mpr
            (Or.inl (hbx.symm ▸ eg2_val_lt_6_and_not_incomp hy6 hyI)))
        · exact eg2_areComparable_of_6_le_le_7 hx6 (by linarith) hy6 (by linarith)
  · intro x y hx hy0 _ _; rw [eg2Gen_lt_zero] at hx; rw [eg2Gen_zero_lt] at hy0
    exact AreComparable.of_le (eg2_lt_of_val_le_3_of_5_le_val
      (eg2_val_le_3_of_val_lt_4 hx) (eg2_5_le_val_of_4_lt_val hy0)).le
  · intro x y hx hxy; rw [eg2Gen_map_x7, eg2Gen_apply, EReal.coe_le_coe_iff] at hx
    rw [eg2Gen_apply, eg2Gen_apply, EReal.coe_lt_coe_iff] at hxy
    exact eg2_areComparable_of_7_le (by linarith) (by linarith)
  · intro x y hx hy; rw [eg2Gen_lt_zero] at hx
    rw [eg2Gen_map_x7, eg2Gen_apply, EReal.coe_le_coe_iff] at hy
    exact AreComparable.of_le (eg2_lt_of_val_le_3_of_5_le_val
      (eg2_val_le_3_of_val_lt_4 hx) (eg2_5_le_val_of_4_lt_val (by linarith))).le
  · intro x y hx0 _ hy0 _ hr _ hle; obtain ⟨z, hz⟩ := hr
    rw [← hz, incPseudoInv_apply eg2Gen_injective z]; rw [eg2Gen_zero_lt] at hx0 hy0
    rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hz
    rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_map_x7, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have := eg2_5_le_val_of_4_lt_val hx0; have := eg2_5_le_val_of_4_lt_val hy0
    exact AreComparable.of_le (eg2_le_x7_of_6_le_le_7 (by linarith) (by linarith))

/-- The operation `incTwoUninorm eg2Gen eg2_x7 eg2_x9` induced by `eg2Gen` is a 2-uninorm on
`Example32Lattice` with parameters `(eg2_x4, eg2_x7, eg2_x9)`. -/
theorem eg2TwoUninorm_isTwoUninorm :
    IsTwoUninorm (incTwoUninorm eg2Gen eg2_x7 eg2_x9) eg2_x4 eg2_x7 eg2_x9 :=
  incTwoUninorm_isTwoUninorm eg2Gen_isIncTwoUninormGen

/-- Membership in `[x₀, x₄] ∪ incompSet x₄` on `Example32Lattice` is equivalent to `x.val ≤ 4`. -/
lemma eg2_val_le_4_iff {x : Example32Lattice} :
    x.val ≤ 4 ↔ x ≤ eg2_x4 ∨ x ∈ incompSet eg2_x4 := by
  rw [eg2_le_iff, branchOf_eg2_x4, eg2_mem_incompSet_x4_iff]; have hm := branchOf_mem x
  cases hbx : branchOf x
  all_goals
    rw [hbx] at hm; rw [eg2Branch_mem_iff] at hm; simp only at hm; constructor
    · intro h; first | exact Or.inl (Or.inl (by decide)) | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact Or.inl (Or.inr ⟨rfl, by rw [eg2_x4_val]; linarith⟩) |
        linarith
    · rintro ((hlt | ⟨heq, _⟩) | (h1 | h2)) <;>
        first | linarith | exact absurd hlt (by decide) | exact absurd heq (by decide) |
          exact absurd h1 (by decide) | exact absurd h2 (by decide)

private lemma eg2_val_lt_4_iff {x : Example32Lattice} :
    x.val < 4 ↔ x < eg2_x4 ∨ x ∈ incompSet eg2_x4 :=
  ⟨fun h ↦ (eg2_val_le_4_iff.mp h.le).imp
    (fun hx ↦ lt_of_le_of_ne hx fun hEq ↦ h.ne (by rw [hEq]; rfl)) id,
   fun h ↦ h.elim eg2_val_lt_of_lt fun hx ↦ lt_of_le_of_ne (eg2_val_le_4_iff.mpr (Or.inr hx))
    fun hEq ↦ not_mem_incompSet_self eg2_x4 (eg2_eq_x4_of_val hEq ▸ hx)⟩

/-- Lower bound `4 ≤ x.val` on `Example32Lattice` is equivalent to `eg2_x4 ≤ x`. -/
lemma eg2_4_le_val_iff {x : Example32Lattice} : 4 ≤ x.val ↔ eg2_x4 ≤ x := by
  rw [eg2_le_iff, branchOf_eg2_x4]; have hm := branchOf_mem x
  cases hbx : branchOf x
  all_goals
    rw [hbx] at hm; rw [eg2Branch_mem_iff] at hm; simp only at hm; constructor
    · intro h
      first | exact Or.inl (by decide) | exact Or.inr ⟨rfl, by rw [eg2_x4_val]; linarith⟩ | linarith
    · rintro (hlt | ⟨heq, _⟩) <;>
        first | linarith | exact absurd hlt (by decide) | exact absurd heq (by decide)

private lemma eg2_le_x7_iff {x : Example32Lattice} :
    x ≤ eg2_x7 ↔ x.val ≤ 7 ∧ x ∉ incompSet eg2_x7 := by
  refine ⟨fun h ↦ ⟨eg2_val_le_of_le h, not_mem_incompSet_of_le h⟩, fun ⟨hx7, hxI⟩ ↦ ?_⟩
  rw [eg2_mem_incompSet_x7_iff] at hxI; rw [eg2_le_iff, branchOf_eg2_x7]
  have hm := branchOf_mem x; cases hbx : branchOf x
  all_goals
    rw [hbx] at hm; rw [eg2Branch_mem_iff] at hm; simp only at hm
    first | exact Or.inl (by decide) | exact absurd (Or.inl hbx) hxI |
      exact absurd (Or.inr hbx) hxI | exact Or.inr ⟨rfl, hx7⟩ | linarith
private lemma eg2_x7_lt_val_le_9_iff {x : Example32Lattice} :
    (7 < x.val ∧ x.val ≤ 9) ↔ eg2_x7 < x ∧ x ≤ eg2_x9 := by
  rw [eg2_lt_iff, eg2_le_iff, branchOf_eg2_x7, branchOf_eg2_x9]; have hm := branchOf_mem x
  cases hbx : branchOf x
  all_goals
    rw [hbx] at hm; rw [eg2Branch_mem_iff] at hm; simp only at hm; constructor
    · rintro ⟨h7, h9⟩; first | exact ⟨Or.inr ⟨rfl, h7⟩, Or.inl (by decide)⟩ |
        exact ⟨Or.inl (by decide), Or.inr ⟨rfl, by rw [eg2_x9_val]; linarith⟩⟩ | linarith
    · rintro ⟨hlt | ⟨heq, hlt⟩, hle | ⟨heq2, hle2⟩⟩ <;>
        first | exact absurd hlt (by decide) | exact absurd hle (by decide) |
          exact absurd heq (by decide) | exact absurd heq2 (by decide) |
          exact ⟨by linarith, by rw [eg2_x9_val] at hle2; linarith⟩ |
          exact ⟨by rw [eg2_x7_val] at hlt; exact hlt, by linarith⟩
private lemma eg2_x7_le_val_le_9_iff {x : Example32Lattice} :
    (7 ≤ x.val ∧ x.val ≤ 9) ↔ eg2_x7 ≤ x ∧ x ≤ eg2_x9 :=
  ⟨fun ⟨hx7, hx9⟩ ↦ (eq_or_lt_of_le hx7).elim
    (fun h ↦ by have h' := eg2_eq_x7_of_val h.symm; rw [h']; exact ⟨le_rfl, eg2_x7_le_x9⟩)
    fun h ↦ let p := eg2_x7_lt_val_le_9_iff.mp ⟨h, hx9⟩; ⟨p.1.le, p.2⟩,
   fun ⟨h7, h9⟩ ↦ ⟨eg2_val_le_of_le h7, eg2_val_le_of_le h9⟩⟩
private lemma eg2_9_lt_val_iff {x : Example32Lattice} : 9 < x.val ↔ eg2_x9 < x := by
  rw [eg2_lt_iff, branchOf_eg2_x9]; have hm := branchOf_mem x; cases hbx : branchOf x
  all_goals
    rw [hbx] at hm; rw [eg2Branch_mem_iff] at hm; simp only at hm; constructor
    · intro h; first | exact Or.inl (by decide) | linarith
    · rintro (hlt | ⟨heq, hlt⟩) <;>
        first | exact absurd hlt (by decide) | exact absurd heq (by decide) |
          (rw [eg2_x9_val] at hlt; linarith) | linarith
private lemma eg2_9_le_val_iff {x : Example32Lattice} : 9 ≤ x.val ↔ eg2_x9 ≤ x :=
  ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun h9 ↦ eg2_eq_x9_of_val h9.symm ▸ le_rfl)
    fun h9 ↦ (eg2_9_lt_val_iff.mp h9).le, eg2_val_le_of_le⟩

/-- Closure of `IsInEg2Set` under `max (x.val + y.val - 4) 0` for `x.val, y.val ≤ 4`. -/
lemma isInEg2Set_max_sub_four {x y : Example32Lattice}
    (hx : x.val ≤ 4) (hy : y.val ≤ 4) : IsInEg2Set (max (x.val + y.val - 4) 0) := by
  have hx0 : 0 ≤ x.val := eg2_val_le_of_le (bot_le : eg2_x0 ≤ x)
  have hy0 : 0 ≤ y.val := eg2_val_le_of_le (bot_le : eg2_x0 ≤ y)
  rcases eq_or_lt_of_le hx with hx4 | hx4
  · rw [show max (x.val + y.val - 4) 0 = y.val by
      rw [hx4, add_sub_cancel_left]; exact max_eq_left hy0]; exact y.mem
  · rcases eq_or_lt_of_le hy with hy4 | hy4
    · rw [show max (x.val + y.val - 4) 0 = x.val by
        rw [hy4, add_sub_cancel_right]; exact max_eq_left hx0]; exact x.mem
    · have := eg2_val_le_3_of_val_lt_4 hx4; have := eg2_val_le_3_of_val_lt_4 hy4
      exact isInEg2Set_of_Icc_0_2 (le_max_right _ _) (max_le (by linarith) (by norm_num))

/-- Closure of `IsInEg2Set` under `min (x.val + y.val - 4) 7` for `4 ≤ x.val, y.val ≤ 7`. -/
lemma isInEg2Set_min_sub_four {x y : Example32Lattice}
    (hx4 : 4 ≤ x.val) (hx7 : x.val ≤ 7) (hy4 : 4 ≤ y.val) (hy7 : y.val ≤ 7) :
    IsInEg2Set (min (x.val + y.val - 4) 7) := by
  rcases eq_or_lt_of_le hx4 with hx4' | hx4lt
  · rw [show min (x.val + y.val - 4) 7 = y.val by
      rw [← hx4', add_sub_cancel_left]; exact min_eq_left hy7]; exact y.mem
  · rcases eq_or_lt_of_le hy4 with hy4' | hy4lt
    · rw [show min (x.val + y.val - 4) 7 = x.val by
        rw [← hy4', add_sub_cancel_right]; exact min_eq_left hx7]; exact x.mem
    · have := eg2_5_le_val_of_4_lt_val hx4lt; have := eg2_5_le_val_of_4_lt_val hy4lt
      exact isInEg2Set_of_Icc_6_7 (le_min (by linarith) (by norm_num)) (min_le_right _ _)

/-- Repaired explicit piecewise formula for the 2-uninorm in the real-indexed example, including
`incompSet eg2_x4` alongside `[x₀, x₄)` in the `min` branch. -/
noncomputable def eg2ExplicitOp (x y : Example32Lattice) : Example32Lattice := by
  classical
  exact if h1 : (x ≤ eg2_x4 ∨ x ∈ incompSet eg2_x4) ∧ (y ≤ eg2_x4 ∨ y ∈ incompSet eg2_x4) then
    ⟨max (x.val + y.val - 4) 0,
      isInEg2Set_max_sub_four (eg2_val_le_4_iff.mpr h1.1) (eg2_val_le_4_iff.mpr h1.2)⟩
  else if h2 : (eg2_x4 ≤ x ∧ x ≤ eg2_x7) ∧ (eg2_x4 ≤ y ∧ y ≤ eg2_x7) then
    ⟨min (x.val + y.val - 4) 7,
      isInEg2Set_min_sub_four (eg2_4_le_val_iff.mpr h2.1.1) (eg2_val_le_of_le h2.1.2)
        (eg2_4_le_val_iff.mpr h2.2.1) (eg2_val_le_of_le h2.2.2)⟩
  else if (eg2_x7 ≤ x ∧ x ≤ eg2_x9 ∧ eg2_x7 ≤ y ∧ y ≤ eg2_x9) ∨
      (((x < eg2_x4 ∨ x ∈ incompSet eg2_x4) ∧ eg2_x4 ≤ y) ∨
        (eg2_x4 ≤ x ∧ (y < eg2_x4 ∨ y ∈ incompSet eg2_x4))) then x ⊓ y
  else if (eg2_x9 ≤ x ∧ eg2_x9 ≤ y) ∨ (eg2_x9 < x ∧ eg2_x7 < y ∧ y ≤ eg2_x9) ∨
      (eg2_x7 < x ∧ x ≤ eg2_x9 ∧ eg2_x9 < y) then x ⊔ y
  else eg2_x7

private lemma eg2_inf_eq_incPseudoInv_min {x y : Example32Lattice}
    (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) :
    x ⊓ y = incPseudoInv eg2Gen (min (eg2Gen x) (eg2Gen y)) := by
  classical
  have hcomp := areComparable_iff.mp (eg2_areComparable_of_7_le hx hy)
  rcases lt_trichotomy x.val y.val with hxy | heq | hyx
  · have hle : eg2Gen x ≤ eg2Gen y := by
      rw [eg2Gen_apply, eg2Gen_apply, EReal.coe_le_coe_iff]; linarith
    rw [inf_eq_left.mpr (hcomp.elim id fun h ↦ absurd hxy (not_lt_of_ge (eg2_val_le_of_le h))),
      min_eq_left hle, incPseudoInv_apply eg2Gen_injective]
  · have hEq := Example32Lattice.ext heq; subst hEq
    rw [inf_idem, min_self, incPseudoInv_apply eg2Gen_injective]
  · have hle : eg2Gen y ≤ eg2Gen x := by
      rw [eg2Gen_apply, eg2Gen_apply, EReal.coe_le_coe_iff]; linarith
    rw [inf_eq_right.mpr (hcomp.elim (fun h ↦ absurd hyx (not_lt_of_ge (eg2_val_le_of_le h))) id),
      min_eq_right hle, incPseudoInv_apply eg2Gen_injective]
private lemma eg2_sup_eq_incPseudoInv_max {x y : Example32Lattice}
    (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) :
    x ⊔ y = incPseudoInv eg2Gen (max (eg2Gen x) (eg2Gen y)) := by
  classical
  have hcomp := areComparable_iff.mp (eg2_areComparable_of_7_le hx hy)
  rcases lt_trichotomy x.val y.val with hxy | heq | hyx
  · have hle : eg2Gen x ≤ eg2Gen y := by
      rw [eg2Gen_apply, eg2Gen_apply, EReal.coe_le_coe_iff]; linarith
    rw [sup_eq_right.mpr (hcomp.elim id fun h ↦ absurd hxy (not_lt_of_ge (eg2_val_le_of_le h))),
      max_eq_right hle, incPseudoInv_apply eg2Gen_injective]
  · have hEq := Example32Lattice.ext heq; subst hEq
    rw [sup_idem, max_self, incPseudoInv_apply eg2Gen_injective]
  · have hle : eg2Gen y ≤ eg2Gen x := by
      rw [eg2Gen_apply, eg2Gen_apply, EReal.coe_le_coe_iff]; linarith
    rw [sup_eq_left.mpr (hcomp.elim (fun h ↦ absurd hyx (not_lt_of_ge (eg2_val_le_of_le h))) id),
      max_eq_left hle, incPseudoInv_apply eg2Gen_injective]
private lemma eg2_incomp_x7_bounds {x : Example32Lattice} (hx4 : 4 ≤ x.val) (hx7 : x.val ≤ 7)
    (hxI : x ∈ incompSet eg2_x7) : 0 < eg2Gen x ∧ eg2Gen x < eg2Gen eg2_x7 :=
  ⟨eg2Gen_zero_lt.mpr (lt_of_le_of_ne hx4 fun h ↦
      not_mem_incompSet_of_le eg2_x4_le_x7 (eg2_eq_x4_of_val h.symm ▸ hxI)),
   eg2Gen_lt_x7.mpr (lt_of_le_of_ne hx7 fun h ↦
      not_mem_incompSet_self eg2_x7 (eg2_eq_x7_of_val h ▸ hxI))⟩

/-- The repaired explicit piecewise operation `eg2ExplicitOp` coincides pointwise with
`incTwoUninorm eg2Gen eg2_x7 eg2_x9`. -/
theorem eg2ExplicitOp_eq_incTwoUninorm (x y : Example32Lattice) :
    eg2ExplicitOp x y = incTwoUninorm eg2Gen eg2_x7 eg2_x9 x y := by
  classical
  have hfa0 : (0 : EReal) ≤ eg2Gen eg2_x7 := by rw [eg2Gen_zero_le]; norm_num [eg2_x7_val]
  have hae₂ : eg2Gen eg2_x7 ≤ eg2Gen eg2_x9 := by
    rw [eg2Gen_map_x7, eg2Gen_map_x9, EReal.coe_le_coe_iff]; norm_num
  by_cases c1 : (x ≤ eg2_x4 ∨ x ∈ incompSet eg2_x4) ∧ (y ≤ eg2_x4 ∨ y ∈ incompSet eg2_x4)
  · simp only [eg2ExplicitOp, dite_eq_left c1]
    have hx4 := eg2_val_le_4_iff.mpr c1.1; have hy4 := eg2_val_le_4_iff.mpr c1.2
    rw [incTwoUninorm_of_nonpos (eg2Gen_le_zero.mpr hx4) (eg2Gen_le_zero.mpr hy4)]
    rcases lt_or_ge (x.val + y.val - 4) 0 with hlt | hge
    · rw [incPseudoInv_of_lt_bot eg2Gen_monotone (by
          rw [eg2_bot_eq_x0, eg2Gen_map_x0, eg2Gen_apply, eg2Gen_apply, ← EReal.coe_add,
            EReal.coe_lt_coe_iff]; linarith), eg2_bot_eq_x0]
      exact Example32Lattice.ext (by simp [eg2_x0_val, max_eq_right hlt.le])
    · let z : Example32Lattice := ⟨max (x.val + y.val - 4) 0, isInEg2Set_max_sub_four hx4 hy4⟩
      rw [show eg2Gen x + eg2Gen y = eg2Gen z by
        rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        simp [z, max_eq_left hge]; ring]
      rw [incPseudoInv_apply eg2Gen_injective]
  · by_cases c2 : (eg2_x4 ≤ x ∧ x ≤ eg2_x7) ∧ (eg2_x4 ≤ y ∧ y ≤ eg2_x7)
    · simp only [eg2ExplicitOp, dite_eq_right c1, dite_eq_left c2]
      have hx4 := eg2_4_le_val_iff.mpr c2.1.1; have hx7 : x.val ≤ 7 := eg2_val_le_of_le c2.1.2
      have hy4 := eg2_4_le_val_iff.mpr c2.2.1; have hy7 : y.val ≤ 7 := eg2_val_le_of_le c2.2.2
      rw [incTwoUninorm_of_nonneg_le hfa0 (eg2Gen_zero_le.mpr hx4) (eg2Gen_le_x7.mpr hx7)
        (eg2Gen_zero_le.mpr hy4) (eg2Gen_le_x7.mpr hy7)
        (not_mem_incompSet_of_le c2.1.2) (not_mem_incompSet_of_le c2.2.2)]
      let z : Example32Lattice :=
        ⟨min (x.val + y.val - 4) 7, isInEg2Set_min_sub_four hx4 hx7 hy4 hy7⟩
      rw [show min (eg2Gen x + eg2Gen y) (eg2Gen eg2_x7) = eg2Gen z by
        rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_map_x7, ← EReal.coe_add, ereal_coe_min,
          eg2Gen_apply, EReal.coe_eq_coe_iff]; simp [z, min_def]; split_ifs <;> linarith]
      rw [incPseudoInv_apply eg2Gen_injective]
    · by_cases c3 : (eg2_x7 ≤ x ∧ x ≤ eg2_x9 ∧ eg2_x7 ≤ y ∧ y ≤ eg2_x9) ∨
          (((x < eg2_x4 ∨ x ∈ incompSet eg2_x4) ∧ eg2_x4 ≤ y) ∨
            (eg2_x4 ≤ x ∧ (y < eg2_x4 ∨ y ∈ incompSet eg2_x4)))
      · simp only [eg2ExplicitOp, dite_eq_right c1, dite_eq_right c2, ite_eq_left c3]
        rcases c3 with ⟨hx7, hx9, hy7, hy9⟩ | (⟨hx4, hy4⟩ | ⟨hx4, hy4⟩)
        · have hx7v : 7 ≤ x.val := eg2_val_le_of_le hx7; have hx9v := eg2_val_le_of_le hx9
          have hy7v : 7 ≤ y.val := eg2_val_le_of_le hy7; have hy9v := eg2_val_le_of_le hy9
          rcases eq_or_lt_of_le hx7v with hx7eq | hx7lt
          · obtain rfl := eg2_eq_x7_of_val hx7eq.symm
            rcases eq_or_lt_of_le hy7v with hy7eq | hy7lt
            · obtain rfl := eg2_eq_x7_of_val hy7eq.symm
              exact False.elim (c2 ⟨⟨eg2_x4_le_x7, le_rfl⟩, ⟨eg2_x4_le_x7, le_rfl⟩⟩)
            · rw [inf_eq_left.mpr hy7, incTwoUninorm_of_nonneg_of_gt_a eg2Gen_injective hfa0
                hfa0 le_rfl (eg2Gen_x7_lt.mpr hy7lt)]
          · rcases eq_or_lt_of_le hy7v with hy7eq | hy7lt
            · obtain rfl := eg2_eq_x7_of_val hy7eq.symm
              rw [inf_eq_right.mpr hx7, incTwoUninorm_of_gt_a_of_nonneg eg2Gen_injective hfa0
                (eg2Gen_x7_lt.mpr hx7lt) hfa0 le_rfl]
            · rw [incTwoUninorm_of_gt_a_le_e₂ hfa0 (eg2Gen_x7_lt.mpr hx7lt)
                (eg2Gen_le_x9.mpr (eg2_x9_val ▸ hx9v)) (eg2Gen_x7_lt.mpr hy7lt)
                (eg2Gen_le_x9.mpr (eg2_x9_val ▸ hy9v)), eg2_inf_eq_incPseudoInv_min hx7v hy7v]
        · have hxlt4 := eg2_val_lt_4_iff.mpr hx4
          have hylt : 4 < y.val := lt_of_le_of_ne (eg2_4_le_val_iff.mpr hy4) fun hEq ↦ c1
            ⟨eg2_val_le_4_iff.mp hxlt4.le, eg2_val_le_4_iff.mp hEq.symm.le⟩
          rw [inf_eq_left.mpr (eg2_lt_of_val_le_3_of_5_le_val (eg2_val_le_3_of_val_lt_4 hxlt4)
            (eg2_5_le_val_of_4_lt_val hylt)).le, incTwoUninorm_of_neg_pos eg2Gen_injective hfa0
            hae₂ (eg2Gen_lt_zero.mpr hxlt4) (eg2Gen_zero_lt.mpr hylt)]
        · have hylt4 := eg2_val_lt_4_iff.mpr hy4
          have hxlt : 4 < x.val := lt_of_le_of_ne (eg2_4_le_val_iff.mpr hx4) fun hEq ↦ c1
            ⟨eg2_val_le_4_iff.mp hEq.symm.le, eg2_val_le_4_iff.mp hylt4.le⟩
          rw [inf_eq_right.mpr (eg2_lt_of_val_le_3_of_5_le_val (eg2_val_le_3_of_val_lt_4 hylt4)
            (eg2_5_le_val_of_4_lt_val hxlt)).le, incTwoUninorm_of_pos_neg eg2Gen_injective hfa0
            hae₂ (eg2Gen_zero_lt.mpr hxlt) (eg2Gen_lt_zero.mpr hylt4)]
      · by_cases c4 : (eg2_x9 ≤ x ∧ eg2_x9 ≤ y) ∨
            (eg2_x9 < x ∧ eg2_x7 < y ∧ y ≤ eg2_x9) ∨ (eg2_x7 < x ∧ x ≤ eg2_x9 ∧ eg2_x9 < y)
        · simp only [eg2ExplicitOp, dite_eq_right c1, dite_eq_right c2, ite_eq_right c3,
            ite_eq_left c4]
          have h7xy : 7 ≤ x.val ∧ 7 ≤ y.val := by
            rcases c4 with ⟨hx9, hy9⟩ | ⟨hx9, hy7, _⟩ | ⟨hx7, _, hy9⟩
            · exact ⟨by linarith [eg2_x9_val ▸ eg2_val_le_of_le hx9],
                by linarith [eg2_x9_val ▸ eg2_val_le_of_le hy9]⟩
            · exact ⟨by linarith [eg2_x9_val ▸ eg2_val_lt_of_lt hx9],
                (eg2_x7_val ▸ eg2_val_lt_of_lt hy7).le⟩
            · exact ⟨(eg2_x7_val ▸ eg2_val_lt_of_lt hx7).le,
                by linarith [eg2_x9_val ▸ eg2_val_lt_of_lt hy9]⟩
          rw [incTwoUninorm_of_branch_max hfa0 hae₂ (by
            rcases c4 with ⟨hx9, hy9⟩ | ⟨hx9, hy7, hy9⟩ | ⟨hx7, hx9, hy9⟩
            · rcases eq_or_lt_of_le (eg2_9_le_val_iff.mpr hx9) with hx9eq | hx9lt <;>
                rcases eq_or_lt_of_le (eg2_9_le_val_iff.mpr hy9) with hy9eq | hy9lt
              · rw [eg2_eq_x9_of_val hx9eq.symm, eg2_eq_x9_of_val hy9eq.symm] at c3
                exact False.elim (c3 (Or.inl ⟨eg2_x7_le_x9, le_rfl, eg2_x7_le_x9, le_rfl⟩))
              · exact Or.inr (Or.inr ⟨eg2Gen_x7_lt.mpr (by linarith),
                  eg2Gen_le_x9.mpr hx9eq.ge, eg2Gen_x9_lt.mpr hy9lt⟩)
              · exact Or.inr (Or.inl ⟨eg2Gen_x9_lt.mpr hx9lt,
                  eg2Gen_x7_lt.mpr (by linarith), eg2Gen_le_x9.mpr hy9eq.ge⟩)
              · exact Or.inl ⟨eg2Gen_x9_lt.mpr hx9lt, eg2Gen_x9_lt.mpr hy9lt⟩
            · exact Or.inr (Or.inl ⟨eg2Gen_strictMono hx9,
                eg2Gen_strictMono hy7, eg2Gen_monotone hy9⟩)
            · exact Or.inr (Or.inr ⟨eg2Gen_strictMono hx7,
                eg2Gen_monotone hx9, eg2Gen_strictMono hy9⟩)),
            eg2_sup_eq_incPseudoInv_max h7xy.1 h7xy.2]
        · simp only [eg2ExplicitOp, dite_eq_right c1, dite_eq_right c2, ite_eq_right c3,
            ite_eq_right c4]
          have hx4v : 4 ≤ x.val := not_lt.mp fun h ↦ (le_or_gt y.val 4).elim
            (fun hy4 ↦ c1 ⟨eg2_val_le_4_iff.mp h.le, eg2_val_le_4_iff.mp hy4⟩)
            (fun hy4 ↦ c3 (Or.inr (Or.inl ⟨eg2_val_lt_4_iff.mp h, eg2_4_le_val_iff.mp hy4.le⟩)))
          have hy4v : 4 ≤ y.val := not_lt.mp fun h ↦
            c3 (Or.inr (Or.inr ⟨eg2_4_le_val_iff.mp hx4v, eg2_val_lt_4_iff.mp h⟩))
          rcases le_or_gt x.val 7 with hx7 | hx7
          · rcases le_or_gt y.val 7 with hy7 | hy7
            · by_cases hxI : x ∈ incompSet eg2_x7
              · have hxB := eg2_incomp_x7_bounds hx4v hx7 hxI
                exact (incTwoUninorm_of_mem_incompSet_of_nonneg eg2Gen_injective hfa0 hxI hxB.1
                  hxB.2 (eg2Gen_zero_le.mpr hy4v) (eg2Gen_le_x7.mpr hy7)).symm
              · have hyI : y ∈ incompSet eg2_x7 := by
                  by_contra hyI'; exact c2 ⟨⟨eg2_4_le_val_iff.mp hx4v,
                    eg2_le_x7_iff.mpr ⟨hx7, hxI⟩⟩, ⟨eg2_4_le_val_iff.mp hy4v,
                    eg2_le_x7_iff.mpr ⟨hy7, hyI'⟩⟩⟩
                have hyB := eg2_incomp_x7_bounds hy4v hy7 hyI
                exact (incTwoUninorm_of_nonneg_of_mem_incompSet eg2Gen_injective hfa0
                  (eg2Gen_zero_le.mpr hx4v) (eg2Gen_le_x7.mpr hx7) hyI hyB.1 hyB.2).symm
            · exact (incTwoUninorm_of_nonneg_of_gt_a eg2Gen_injective hfa0
                (eg2Gen_zero_le.mpr hx4v) (eg2Gen_le_x7.mpr hx7) (eg2Gen_x7_lt.mpr hy7)).symm
          · rcases le_or_gt y.val 7 with hy7 | hy7
            · exact (incTwoUninorm_of_gt_a_of_nonneg eg2Gen_injective hfa0
                (eg2Gen_x7_lt.mpr hx7) (eg2Gen_zero_le.mpr hy4v) (eg2Gen_le_x7.mpr hy7)).symm
            · exfalso; rcases le_or_gt x.val 9 with hx9 | hx9 <;>
                rcases le_or_gt y.val 9 with hy9 | hy9
              · exact c3 (Or.inl ⟨(eg2_x7_le_val_le_9_iff.mp ⟨hx7.le, hx9⟩).1,
                  (eg2_x7_le_val_le_9_iff.mp ⟨hx7.le, hx9⟩).2,
                  (eg2_x7_le_val_le_9_iff.mp ⟨hy7.le, hy9⟩).1,
                  (eg2_x7_le_val_le_9_iff.mp ⟨hy7.le, hy9⟩).2⟩)
              · let p := eg2_x7_lt_val_le_9_iff.mp ⟨hx7, hx9⟩
                exact c4 (Or.inr (Or.inr ⟨p.1, p.2, eg2_9_lt_val_iff.mp hy9⟩))
              · let p := eg2_x7_lt_val_le_9_iff.mp ⟨hy7, hy9⟩
                exact c4 (Or.inr (Or.inl ⟨eg2_9_lt_val_iff.mp hx9, p.1, p.2⟩))
              · exact c4 (Or.inl ⟨eg2_9_le_val_iff.mp hx9.le, eg2_9_le_val_iff.mp hy9.le⟩)

/-- The repaired explicit piecewise formula `eg2ExplicitOp` is a 2-uninorm on
`Example32Lattice` with parameters `(eg2_x4, eg2_x7, eg2_x9)`. -/
theorem eg2ExplicitOp_isTwoUninorm : IsTwoUninorm eg2ExplicitOp eg2_x4 eg2_x7 eg2_x9 := by
  have h := eg2TwoUninorm_isTwoUninorm
  rwa [← show eg2ExplicitOp = incTwoUninorm eg2Gen eg2_x7 eg2_x9 from
    funext fun x ↦ funext fun y ↦ eg2ExplicitOp_eq_incTwoUninorm x y] at h

/-- Literal condition (ii) fails for `eg2Gen` at `(eg2_x56, eg2_x66)` because `eg2Gen eg2_x56`
is a common summand of `eg2Gen eg2_x56` and `eg2Gen eg2_x66`, while `eg2_x56 ∥ eg2_x66`. -/
theorem eg2Gen_not_literal_cond_ii :
    ¬ (∀ x y : Example32Lattice,
        ((0 ≤ eg2Gen x ∧ eg2Gen x ≤ eg2Gen eg2_x7 ∧
          0 ≤ eg2Gen y ∧ eg2Gen y ≤ eg2Gen eg2_x7) ∨ (eg2Gen x ≤ 0 ∧ eg2Gen y ≤ 0)) →
        (∃ z, IsSummand (Set.range eg2Gen) (eg2Gen x) (eg2Gen z) ∧
          IsSummand (Set.range eg2Gen) (eg2Gen y) (eg2Gen z)) → AreComparable x y) := by
  intro h
  have hs1 : IsSummand (Set.range eg2Gen) (eg2Gen eg2_x56) (eg2Gen eg2_x56) :=
    isSummand_self (A := Set.range eg2Gen) ⟨eg2_x4, eg2Gen_map_x4⟩ ⟨eg2_x56, rfl⟩
      (by rw [eg2Gen_apply, ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]; norm_num [eg2_x56_val])
  have hs2 : IsSummand (Set.range eg2Gen) (eg2Gen eg2_x66) (eg2Gen eg2_x56) := by
    have hadd : eg2Gen eg2_x56 + eg2Gen eg2_x5 = eg2Gen eg2_x66 := by
      rw [eg2Gen_apply, eg2Gen_apply, eg2Gen_apply, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      norm_num [eg2_x56_val, eg2_x5_val, eg2_x66_val]
    rw [← hadd]; exact IsSummand.add_left ⟨eg2_x56, rfl⟩ ⟨eg2_x5, rfl⟩ ⟨eg2_x66, by rw [hadd]⟩
      (by rw [eg2Gen_zero_lt]; norm_num [eg2_x56_val])
      (by rw [eg2Gen_zero_lt]; norm_num [eg2_x5_val])
  exact (mem_incompSet_iff_not_areComparable.mp eg2_x56_mem_incompSet_x66) (h eg2_x56 eg2_x66
    (Or.inl ⟨by rw [eg2Gen_zero_le]; norm_num [eg2_x56_val],
      by rw [eg2Gen_le_x7]; norm_num [eg2_x56_val],
      by rw [eg2Gen_zero_le]; norm_num [eg2_x66_val],
      by rw [eg2Gen_le_x7]; norm_num [eg2_x66_val]⟩) ⟨eg2_x56, hs1, hs2⟩)

/-- Consequently, `eg2Gen` does not satisfy the literal predicate `IsLiteralIncTwoUninormGen`. -/
theorem eg2Gen_not_isLiteralIncTwoUninormGen :
    ¬ IsLiteralIncTwoUninormGen eg2Gen eg2_x4 eg2_x7 eg2_x9 :=
  fun h ↦ eg2Gen_not_literal_cond_ii (fun _ _ hxy hs ↦ h.cond_ii hxy hs)

/-- Literal piecewise operation displayed in the source paper for the real-indexed example,
using `[x₀, x₄)` without `incompSet eg2_x4` in the `min` branch. -/
noncomputable def eg2PaperLiteralOp (x y : Example32Lattice) : Example32Lattice := by
  classical
  exact if h1 : (x ≤ eg2_x4 ∨ x ∈ incompSet eg2_x4) ∧ (y ≤ eg2_x4 ∨ y ∈ incompSet eg2_x4) then
    ⟨max (x.val + y.val - 4) 0,
      isInEg2Set_max_sub_four (eg2_val_le_4_iff.mpr h1.1) (eg2_val_le_4_iff.mpr h1.2)⟩
  else if h2 : (eg2_x4 ≤ x ∧ x ≤ eg2_x7) ∧ (eg2_x4 ≤ y ∧ y ≤ eg2_x7) then
    ⟨min (x.val + y.val - 4) 7,
      isInEg2Set_min_sub_four (eg2_4_le_val_iff.mpr h2.1.1) (eg2_val_le_of_le h2.1.2)
        (eg2_4_le_val_iff.mpr h2.2.1) (eg2_val_le_of_le h2.2.2)⟩
  else if (eg2_x7 ≤ x ∧ x ≤ eg2_x9 ∧ eg2_x7 ≤ y ∧ y ≤ eg2_x9) ∨
      ((x < eg2_x4 ∧ eg2_x4 ≤ y) ∨ (eg2_x4 ≤ x ∧ y < eg2_x4)) then x ⊓ y
  else if (eg2_x9 ≤ x ∧ eg2_x9 ≤ y) ∨ (eg2_x9 < x ∧ eg2_x7 < y ∧ y ≤ eg2_x9) ∨
      (eg2_x7 < x ∧ x ≤ eg2_x9 ∧ eg2_x9 < y) then x ⊔ y
  else eg2_x7

/-- The literal displayed operation `eg2PaperLiteralOp` is not monotone on `Example32Lattice`:
`eg2_x291 ≤ eg2_x5`, yet `eg2PaperLiteralOp eg2_x291 eg2_x5 = eg2_x7` while
`eg2PaperLiteralOp eg2_x5 eg2_x5` has index `6 < 7`. -/
theorem eg2PaperLiteralOp_not_monotone :
    ¬ (∀ x₁ x₂ y₁ y₂ : Example32Lattice, x₁ ≤ x₂ → y₁ ≤ y₂ →
        eg2PaperLiteralOp x₁ y₁ ≤ eg2PaperLiteralOp x₂ y₂) := by
  classical
  intro hmono
  have hL : eg2PaperLiteralOp eg2_x291 eg2_x5 = eg2_x7 := by
    have h1 : ¬ ((eg2_x291 ≤ eg2_x4 ∨ eg2_x291 ∈ incompSet eg2_x4) ∧
        (eg2_x5 ≤ eg2_x4 ∨ eg2_x5 ∈ incompSet eg2_x4)) := fun ⟨_, h5⟩ ↦ by
      have := eg2_val_le_4_iff.mpr h5; norm_num [eg2_x5_val] at this
    have h2 : ¬ ((eg2_x4 ≤ eg2_x291 ∧ eg2_x291 ≤ eg2_x7) ∧
        (eg2_x4 ≤ eg2_x5 ∧ eg2_x5 ≤ eg2_x7)) := fun ⟨⟨h4, _⟩, _⟩ ↦ by
      have := eg2_val_le_of_le h4; norm_num [eg2_x4_val, eg2_x291_val] at this
    have h3 : ¬ ((eg2_x7 ≤ eg2_x291 ∧ eg2_x291 ≤ eg2_x9 ∧ eg2_x7 ≤ eg2_x5 ∧ eg2_x5 ≤ eg2_x9) ∨
        ((eg2_x291 < eg2_x4 ∧ eg2_x4 ≤ eg2_x5) ∨ (eg2_x4 ≤ eg2_x291 ∧ eg2_x5 < eg2_x4))) := by
      rintro (⟨h7, _⟩ | ⟨⟨hlt, _⟩ | ⟨h4, _⟩⟩)
      · have := eg2_val_le_of_le h7; norm_num [eg2_x7_val, eg2_x291_val] at this
      · exact (mem_incompSet_iff_not_areComparable.mp eg2_x291_mem_incompSet_x4)
          (AreComparable.of_le hlt.le)
      · have := eg2_val_le_of_le h4; norm_num [eg2_x4_val, eg2_x291_val] at this
    have h4 : ¬ ((eg2_x9 ≤ eg2_x291 ∧ eg2_x9 ≤ eg2_x5) ∨
        (eg2_x9 < eg2_x291 ∧ eg2_x7 < eg2_x5 ∧ eg2_x5 ≤ eg2_x9) ∨
        (eg2_x7 < eg2_x291 ∧ eg2_x291 ≤ eg2_x9 ∧ eg2_x9 < eg2_x5)) := by
      rintro (⟨h9, _⟩ | ⟨h9, _⟩ | ⟨h7, _⟩) <;>
        first | (have := eg2_val_le_of_le h9; norm_num [eg2_x9_val, eg2_x291_val] at this) |
          (have := eg2_val_lt_of_lt h9; norm_num [eg2_x9_val, eg2_x291_val] at this) |
          (have := eg2_val_lt_of_lt h7; norm_num [eg2_x7_val, eg2_x291_val] at this)
    simp only [eg2PaperLiteralOp, dite_eq_right h1, dite_eq_right h2, ite_eq_right h3,
      ite_eq_right h4]
  have hR : (eg2PaperLiteralOp eg2_x5 eg2_x5).val = 6 := by
    have h1 : ¬ ((eg2_x5 ≤ eg2_x4 ∨ eg2_x5 ∈ incompSet eg2_x4) ∧
        (eg2_x5 ≤ eg2_x4 ∨ eg2_x5 ∈ incompSet eg2_x4)) := fun ⟨h5, _⟩ ↦ by
      have := eg2_val_le_4_iff.mpr h5; norm_num [eg2_x5_val] at this
    have h57 : eg2_x5 ≤ eg2_x7 := eg2_le_x7_iff.mpr ⟨by norm_num [eg2_x5_val], by
      rw [eg2_mem_incompSet_x7_iff, show branchOf eg2_x5 = .P5 by
        rw [branchOf_eq_iff, eg2Branch_mem_iff]; exact eg2_x5_val]; decide⟩
    have h2 : (eg2_x4 ≤ eg2_x5 ∧ eg2_x5 ≤ eg2_x7) ∧ (eg2_x4 ≤ eg2_x5 ∧ eg2_x5 ≤ eg2_x7) :=
      let h := ⟨eg2_4_le_val_iff.mp (by norm_num [eg2_x5_val]), h57⟩; ⟨h, h⟩
    simp only [eg2PaperLiteralOp, dite_eq_right h1, dite_eq_left h2]; norm_num [eg2_x5_val]
  have hle := eg2_val_le_of_le (hmono eg2_x291 eg2_x5 eg2_x5 eg2_x5
    (eg2_lt_of_val_le_3_of_5_le_val (by norm_num [eg2_x291_val])
      (by norm_num [eg2_x5_val])).le le_rfl)
  rw [hL, hR] at hle; norm_num [eg2_x7_val] at hle

/-- Consequently, `eg2PaperLiteralOp` is not a 2-uninorm on `Example32Lattice`. -/
theorem eg2PaperLiteralOp_not_isTwoUninorm :
    ¬ IsTwoUninorm eg2PaperLiteralOp eg2_x4 eg2_x7 eg2_x9 :=
  fun h ↦ eg2PaperLiteralOp_not_monotone (fun _ _ _ _ hx hy ↦ h.mono hx hy)

end Example3_2

/-! ### Independence counterexamples for conditions (i)–(v) -/

section Example3_3

private lemma l1_nonneg_le_a_of_int {f : LatticeL1 → EReal} {g : LatticeL1 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) {x : LatticeL1} (h0 : 0 ≤ g x) (ha : g x ≤ g .a) :
    0 ≤ f x ∧ f x ≤ f .a := by
  simp only [hfg, ereal_int_zero_le, ereal_int_le]; exact ⟨h0, ha⟩
private lemma l1_not_incomp_a_of_dec {x : LatticeL1} (h : x ≤ .a ∨ .a ≤ x) :
    x ∉ incompSet (LatticeL1.a : LatticeL1) := by
  rw [not_mem_incompSet_iff_areComparable, areComparable_iff]; exact h
private lemma l1_int_sum_eq {f : LatticeL1 → EReal} {g : LatticeL1 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) {x y z : LatticeL1} (h : g x + g y = g z) :
    f x + f y = f z := by simp only [hfg, ereal_int_add, ereal_int_eq]; exact h
private lemma l1_int_min_sum_eq {f : LatticeL1 → EReal} {g : LatticeL1 → ℤ}
    (hfg : ∀ x, f x = ((g x : ℝ) : EReal)) {x y z : LatticeL1}
    (h : min (g x + g y) (g .a) = g z) : min (f x + f y) (f .a) = f z := by
  simp only [hfg, ereal_int_add, ereal_int_min, ereal_int_eq]; exact h

/-! #### First generator (`eg3Gen1` on `LatticeL1`): fails (i), satisfies (ii)–(v) -/

private def eg3Gen1Val : LatticeL1 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 6 | .x4 => 10 | .x5 => 9 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg3Gen1_eq (x : LatticeL1) : eg3Gen1 x = ((eg3Gen1Val x : ℝ) : EReal) :=
  l12_ereal_of_cases (fun z ↦ by cases z <;> rfl) (fun z ↦ by cases z <;> decide) x

/-- Generator `eg3Gen1` satisfies conditions (ii), (iii), (iv), and (v). -/
theorem eg3Gen1_conds_ii_iii_iv_v :
    (∀ x y : LatticeL1, ((0 ≤ eg3Gen1 x ∧ eg3Gen1 x ≤ eg3Gen1 .a ∧ 0 ≤ eg3Gen1 y ∧
        eg3Gen1 y ≤ eg3Gen1 .a) ∨ (eg3Gen1 x ≤ 0 ∧ eg3Gen1 y ≤ 0)) →
      (∃ z, IsSummand (Set.range eg3Gen1) (eg3Gen1 x) (eg3Gen1 z) ∧
        IsSummand (Set.range eg3Gen1) (eg3Gen1 y) (eg3Gen1 z)) → AreComparable x y) ∧
    (∀ x y : LatticeL1, eg3Gen1 x < 0 → 0 < eg3Gen1 y → eg3Gen1 y ≤ eg3Gen1 .a →
      x < .e1 → AreComparable x y) ∧
    ((∀ x y : LatticeL1, eg3Gen1 .a ≤ eg3Gen1 x → eg3Gen1 x < eg3Gen1 y → AreComparable x y) ∧
      (∀ x y : LatticeL1, eg3Gen1 x < 0 → 0 < eg3Gen1 .a → eg3Gen1 .a ≤ eg3Gen1 y →
        AreComparable x y)) ∧
    (∀ x y : LatticeL1, 0 < eg3Gen1 x → eg3Gen1 x < eg3Gen1 .a → 0 < eg3Gen1 y →
      eg3Gen1 y < eg3Gen1 .a → eg3Gen1 x + eg3Gen1 y ∈ Set.range eg3Gen1 →
      0 < eg3Gen1 x + eg3Gen1 y → eg3Gen1 x + eg3Gen1 y ≤ eg3Gen1 .a →
      AreComparable (incPseudoInv eg3Gen1 (eg3Gen1 x + eg3Gen1 y)) .a) :=
  ⟨int_cond_ii eg3Gen1_eq (fun x ↦ by cases x <;> decide),
    int_cond_iii eg3Gen1_eq (fun x ↦ by cases x <;> decide),
    int_cond_iv eg3Gen1_eq (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide),
    int_cond_v eg3Gen1_eq eg3Gen1_injective (fun x y ↦ by cases x <;> cases y <;> decide)⟩

/-- Condition (i) fails for `eg3Gen1` at `(.x3, .x3)`. -/
theorem eg3Gen1_not_cond_i :
    min (eg3Gen1 .x3 + eg3Gen1 .x3) (eg3Gen1 .a) ∉
      Set.range eg3Gen1 ∪ Set.Iio (eg3Gen1 (⊥ : LatticeL1)) := by
  simp only [eg3Gen1_eq, ereal_int_add, ereal_int_min]
  rintro (⟨z, hz⟩ | hlt)
  · simp only [eg3Gen1_eq, ereal_int_eq] at hz; cases z <;> simp only [eg3Gen1Val] at hz <;> omega
  · rw [Set.mem_Iio, ereal_int_lt] at hlt; exact absurd hlt (by decide)

/-- Generator `eg3Gen1` does not satisfy `IsIncTwoUninormGen` or `IsLiteralIncTwoUninormGen`. -/
theorem eg3Gen1_not_isIncTwoUninormGen :
    ¬ IsIncTwoUninormGen eg3Gen1 .e1 .a .e2 ∧ ¬ IsLiteralIncTwoUninormGen eg3Gen1 .e1 .a .e2 :=
  let h3 := l1_nonneg_le_a_of_int eg3Gen1_eq (x := .x3) (by decide) (by decide)
  ⟨fun h ↦ eg3Gen1_not_cond_i (h.cond_i (Or.inl ⟨h3.1, h3.2, h3.1, h3.2⟩)),
    fun h ↦ eg3Gen1_not_cond_i (h.cond_i (Or.inl ⟨h3.1, h3.2, h3.1, h3.2⟩))⟩

/-- Evaluating `incTwoUninorm eg3Gen1 .a .e2` at `(.x3, .x3)` yields `.e1`. -/
theorem incTwoUninorm_eg3Gen1_x3_x3 : incTwoUninorm eg3Gen1 .a .e2 .x3 .x3 = .e1 := by
  have ha := l1_nonneg_le_a_of_int eg3Gen1_eq (x := .a) (by decide) le_rfl
  have h3 := l1_nonneg_le_a_of_int eg3Gen1_eq (x := .x3) (by decide) (by decide)
  have h3I := l1_not_incomp_a_of_dec (x := .x3) (by decide)
  rw [incTwoUninorm_of_nonneg_le ha.1 h3.1 h3.2 h3.1 h3.2 h3I h3I,
    show min (eg3Gen1 .x3 + eg3Gen1 .x3) (eg3Gen1 .a) = (((12 : ℤ) : ℝ) : EReal) by
      simp only [eg3Gen1_eq, ereal_int_add, ereal_int_min, ereal_int_eq]; decide]
  refine incPseudoInv_eq_of_isGLB (fun ⟨z, hz⟩ ↦ by
    rw [eg3Gen1_eq, ereal_int_eq] at hz; cases z <;> simp only [eg3Gen1Val] at hz <;> omega)
    ⟨fun x hx ↦ by
      rw [Set.mem_ofPred_eq, eg3Gen1_eq, ereal_int_lt] at hx
      cases x <;> first | exact (by decide) | exact False.elim (by revert hx; decide),
    fun z hz ↦ by
      have h6 := hz (a := .x6) (by rw [Set.mem_ofPred_eq, eg3Gen1_eq, ereal_int_lt]; decide)
      have h7 := hz (a := .x7) (by rw [Set.mem_ofPred_eq, eg3Gen1_eq, ereal_int_lt]; decide)
      revert h6 h7; cases z <;> decide⟩

/-- The operation `incTwoUninorm eg3Gen1 .a .e2` is not associative at `(.x3, .x3, .x4)` and
therefore is not a 2-uninorm on `LatticeL1`. -/
theorem eg3Gen1_twoUninorm_not_isTwoUninorm :
    ¬ IsTwoUninorm (incTwoUninorm eg3Gen1 .a .e2) .e1 .a .e2 := by
  intro hU
  have ha := l1_nonneg_le_a_of_int eg3Gen1_eq (x := .a) (by decide) le_rfl
  have h3 := l1_nonneg_le_a_of_int eg3Gen1_eq (x := .x3) (by decide) (by decide)
  have h4 := l1_nonneg_le_a_of_int eg3Gen1_eq (x := .x4) (by decide) (by decide)
  have h3I := l1_not_incomp_a_of_dec (x := .x3) (by decide)
  have hass := hU.assoc .x3 .x3 .x4
  rw [incTwoUninorm_eg3Gen1_x3_x3, hU.neutral_left_of_le (by decide)] at hass
  rw [show incTwoUninorm eg3Gen1 .a .e2 .x3 .x4 = .a by
    rw [incTwoUninorm_of_nonneg_le ha.1 h3.1 h3.2 h4.1 h4.2 h3I (l1_not_incomp_a_of_dec
      (x := .x4) (by decide)), l1_int_min_sum_eq eg3Gen1_eq (z := .a) (by decide),
      incPseudoInv_apply eg3Gen1_injective],
    show incTwoUninorm eg3Gen1 .a .e2 .x3 .a = .a by
      rw [incTwoUninorm_of_nonneg_le ha.1 h3.1 h3.2 ha.1 le_rfl h3I (not_mem_incompSet_self
        (LatticeL1.a : LatticeL1)), l1_int_min_sum_eq eg3Gen1_eq (z := .a) (by decide),
        incPseudoInv_apply eg3Gen1_injective]] at hass
  exact absurd hass (by decide)

/-! #### Second generator (`eg3Gen2` on `LatticeL1`): fails (ii), yet yields a 2-uninorm -/

private def eg3Gen2Val : LatticeL1 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 6 | .x4 => 9 | .x5 => 12 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg3Gen2_eq (x : LatticeL1) : eg3Gen2 x = ((eg3Gen2Val x : ℝ) : EReal) :=
  l12_ereal_of_cases (fun z ↦ by cases z <;> rfl) (fun z ↦ by cases z <;> decide) x
private lemma eg3Gen2_cond_i_int :
    ∀ x y : LatticeL1, ((0 ≤ eg3Gen2Val x ∧ eg3Gen2Val x ≤ eg3Gen2Val .a ∧ 0 ≤ eg3Gen2Val y ∧
        eg3Gen2Val y ≤ eg3Gen2Val .a) ∨ (eg3Gen2Val x ≤ 0 ∧ eg3Gen2Val y ≤ 0)) →
      (∃ z : LatticeL1, eg3Gen2Val z = min (eg3Gen2Val x + eg3Gen2Val y) (eg3Gen2Val .a)) ∨
        min (eg3Gen2Val x + eg3Gen2Val y) (eg3Gen2Val .a) < eg3Gen2Val (⊥ : LatticeL1) := by
  intro x; cases x <;> decide

/-- Generator `eg3Gen2` satisfies conditions (i), (iii), (iv), and (v). -/
theorem eg3Gen2_conds_i_iii_iv_v :
    (∀ x y : LatticeL1, ((0 ≤ eg3Gen2 x ∧ eg3Gen2 x ≤ eg3Gen2 .a ∧ 0 ≤ eg3Gen2 y ∧
        eg3Gen2 y ≤ eg3Gen2 .a) ∨ (eg3Gen2 x ≤ 0 ∧ eg3Gen2 y ≤ 0)) →
        min (eg3Gen2 x + eg3Gen2 y) (eg3Gen2 .a) ∈ Set.range eg3Gen2 ∪ Set.Iio (eg3Gen2 ⊥)) ∧
      (∀ x y : LatticeL1, eg3Gen2 x < 0 → 0 < eg3Gen2 y → eg3Gen2 y ≤ eg3Gen2 .a →
        x < .e1 → AreComparable x y) ∧
      ((∀ x y : LatticeL1, eg3Gen2 .a ≤ eg3Gen2 x → eg3Gen2 x < eg3Gen2 y → AreComparable x y) ∧
        (∀ x y : LatticeL1, eg3Gen2 x < 0 → 0 < eg3Gen2 .a → eg3Gen2 .a ≤ eg3Gen2 y →
          AreComparable x y)) ∧
      (∀ x y : LatticeL1, 0 < eg3Gen2 x → eg3Gen2 x < eg3Gen2 .a → 0 < eg3Gen2 y →
        eg3Gen2 y < eg3Gen2 .a → eg3Gen2 x + eg3Gen2 y ∈ Set.range eg3Gen2 →
        0 < eg3Gen2 x + eg3Gen2 y → eg3Gen2 x + eg3Gen2 y ≤ eg3Gen2 .a →
        AreComparable (incPseudoInv eg3Gen2 (eg3Gen2 x + eg3Gen2 y)) .a) :=
  ⟨int_cond_i eg3Gen2_eq eg3Gen2_cond_i_int,
    int_cond_iii eg3Gen2_eq (fun x ↦ by cases x <;> decide),
    int_cond_iv eg3Gen2_eq (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide),
    int_cond_v eg3Gen2_eq eg3Gen2_injective (fun x y ↦ by cases x <;> cases y <;> decide)⟩

/-- Both literal condition (ii) and guarded condition (ii') fail for `eg3Gen2` at `(.x3, .x5)`
via common summand `eg3Gen2 .x3 = 6`. -/
theorem eg3Gen2_not_cond_ii' :
    ¬ (∀ x y : LatticeL1, ((eg3Gen2 x ≤ 0 ∧ eg3Gen2 y ≤ 0) ∨
        (0 ≤ eg3Gen2 x ∧ eg3Gen2 x ≤ eg3Gen2 .a ∧ 0 ≤ eg3Gen2 y ∧ eg3Gen2 y ≤ eg3Gen2 .a ∧
          x ∉ incompSet .a ∧ y ∉ incompSet .a)) →
        (∃ z, IsSummand (Set.range eg3Gen2) (eg3Gen2 x) (eg3Gen2 z) ∧
          IsSummand (Set.range eg3Gen2) (eg3Gen2 y) (eg3Gen2 z)) → AreComparable x y) := by
  intro h
  have h3 := l1_nonneg_le_a_of_int eg3Gen2_eq (x := .x3) (by decide) (by decide)
  have h5 := l1_nonneg_le_a_of_int eg3Gen2_eq (x := .x5) (by decide) (by decide)
  have hz : (0 : EReal) < eg3Gen2 .x3 := by rw [eg3Gen2_eq, ereal_int_zero_lt]; decide
  have hadd := l1_int_sum_eq eg3Gen2_eq (x := .x3) (y := .x3) (z := .x5) (by decide)
  have hc := h .x3 .x5 (Or.inr ⟨h3.1, h3.2, h5.1, h5.2,
    l1_not_incomp_a_of_dec (x := .x3) (by decide), l1_not_incomp_a_of_dec (x := .x5) (by decide)⟩)
    ⟨.x3, isSummand_self (A := Set.range eg3Gen2) ⟨.e1, rfl⟩ ⟨.x3, rfl⟩ hz.ne',
      hadd ▸ IsSummand.add_left ⟨.x3, rfl⟩ ⟨.x3, rfl⟩ ⟨.x5, by rw [hadd]⟩ hz hz⟩
  exact absurd (areComparable_iff.mp hc) (by decide)

/-- Generator `eg3Gen2` does not satisfy `IsIncTwoUninormGen` or `IsLiteralIncTwoUninormGen`. -/
theorem eg3Gen2_not_isIncTwoUninormGen :
    ¬ IsIncTwoUninormGen eg3Gen2 .e1 .a .e2 ∧ ¬ IsLiteralIncTwoUninormGen eg3Gen2 .e1 .a .e2 :=
  ⟨fun h ↦ eg3Gen2_not_cond_ii' (fun _ _ hxy hs ↦ h.cond_ii' hxy hs),
    fun h ↦ eg3Gen2_not_cond_ii' (fun _ _ hxy hs ↦
      (h.to_isIncTwoUninormGen LatticeL1.e1_lt_a (Or.inl LatticeL1.a_lt_e2)).cond_ii' hxy hs)⟩

/-- In `LatticeL1`, `e1` and `x3` are incomparable (refuting the source assertion `e1 ≤ x3`). -/
theorem l1_e1_incomp_x3 : ¬ (LatticeL1.e1 ≤ .x3) ∧ ¬ (LatticeL1.x3 ≤ .e1) := by decide

private lemma eg3Gen2_op_eq :
    incTwoUninorm eg3Gen2 .a .e2 = intCompOp eg3Gen2Val (listLookup l1Elems ⊥ eg3Gen2Val) .a .e2 :=
  funext fun x ↦ funext fun y ↦ intCompOp_eq_incTwoUninorm (listLookup l1Elems ⊥ eg3Gen2Val)
    eg3Gen2_eq eg3Gen2_injective eg3Gen2_monotone (fun z ↦ by cases z <;> decide)
    (listLookup_bot l1Elems eg3Gen2Val (fun z _ ↦ by cases z <;> decide)) eg3Gen2_cond_i_int
    (by decide) (by decide) x y

/-- Evaluations of `incTwoUninorm eg3Gen2 .a .e2` at `(.x3, .e1)` and `(.x3, .x3)`. -/
theorem incTwoUninorm_eg3Gen2_evals :
    incTwoUninorm eg3Gen2 .a .e2 .x3 .e1 = .x3 ∧
      incTwoUninorm eg3Gen2 .a .e2 .x3 .x3 = .x5 := by
  rw [eg3Gen2_op_eq]; exact ⟨by decide, by decide⟩

/-- Despite failing condition (ii), `incTwoUninorm eg3Gen2 .a .e2` is actually a 2-uninorm on
`LatticeL1` with parameters `(.e1, .a, .e2)`. -/
theorem eg3Gen2_twoUninorm_isTwoUninorm :
    IsTwoUninorm (incTwoUninorm eg3Gen2 .a .e2) .e1 .a .e2 := by
  rw [eg3Gen2_op_eq]; refine isTwoUninorm_of_intCompOp LatticeL1.e1_le_a LatticeL1.a_le_e2
    (fun x y ↦ by revert y; cases x <;> decide)
    (fun x y z ↦ by revert z; cases x <;> cases y <;> decide)
    (fun x₁ x₂ y h ↦ by
      revert y; cases x₁ <;> cases x₂ <;> first | exact absurd h (by decide) | decide)
    (fun x hx ↦ by revert hx; cases x <;> decide) (fun x hx ↦ by revert hx; cases x <;> decide)

/-- Repaired counterexample on `LatticeL1` modifying `eg3Gen2` on `{.x3, .x4, .x5}` to `(4, 8, 12)`
so that `(i)`, `(iii)`, `(iv)`, and `(v)` hold, `(ii')` fails, and monotonicity fails. -/
noncomputable def eg3Gen2Repaired : LatticeL1 → EReal
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 4 | .x4 => 8 | .x5 => 12 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private def eg3Gen2RepairedVal : LatticeL1 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 4 | .x4 => 8 | .x5 => 12 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg3Gen2Repaired_eq (x : LatticeL1) :
    eg3Gen2Repaired x = ((eg3Gen2RepairedVal x : ℝ) : EReal) := by
  cases x <;> simp [eg3Gen2Repaired, eg3Gen2RepairedVal] <;> norm_cast
private lemma eg3Gen2Repaired_inj : Function.Injective eg3Gen2Repaired := by
  intro x y h; simp only [eg3Gen2Repaired_eq, ereal_int_eq] at h; revert y h; cases x <;> decide
private lemma eg3Gen2Repaired_mono : Monotone eg3Gen2Repaired := by
  intro x y h; simp only [eg3Gen2Repaired_eq, ereal_int_le]; revert y h; cases x <;> decide

/-- Repaired generator `eg3Gen2Repaired` satisfies `(i)`, `(iii)`, `(iv)`, and `(v)` while failing
condition `(ii')`, and `incTwoUninorm eg3Gen2Repaired .a .e2` fails monotonicity at `(.x3, .x4)`. -/
theorem eg3Gen2Repaired_not_isTwoUninorm :
    Function.Injective eg3Gen2Repaired ∧ Monotone eg3Gen2Repaired ∧ eg3Gen2Repaired .e1 = 0 ∧
      (∀ x y : LatticeL1, ((0 ≤ eg3Gen2Repaired x ∧ eg3Gen2Repaired x ≤ eg3Gen2Repaired .a ∧
          0 ≤ eg3Gen2Repaired y ∧ eg3Gen2Repaired y ≤ eg3Gen2Repaired .a) ∨
          (eg3Gen2Repaired x ≤ 0 ∧ eg3Gen2Repaired y ≤ 0)) →
          min (eg3Gen2Repaired x + eg3Gen2Repaired y) (eg3Gen2Repaired .a) ∈
            Set.range eg3Gen2Repaired ∪ Set.Iio (eg3Gen2Repaired ⊥)) ∧
      (∀ x y : LatticeL1, eg3Gen2Repaired x < 0 → 0 < eg3Gen2Repaired y →
        eg3Gen2Repaired y ≤ eg3Gen2Repaired .a → x < .e1 → AreComparable x y) ∧
      ((∀ x y : LatticeL1, eg3Gen2Repaired .a ≤ eg3Gen2Repaired x →
          eg3Gen2Repaired x < eg3Gen2Repaired y → AreComparable x y) ∧
        (∀ x y : LatticeL1, eg3Gen2Repaired x < 0 → eg3Gen2Repaired .a ≤ eg3Gen2Repaired y →
          AreComparable x y)) ∧
      (∀ x y : LatticeL1, 0 < eg3Gen2Repaired x → eg3Gen2Repaired x < eg3Gen2Repaired .a →
        0 < eg3Gen2Repaired y → eg3Gen2Repaired y < eg3Gen2Repaired .a →
        eg3Gen2Repaired x + eg3Gen2Repaired y ∈ Set.range eg3Gen2Repaired →
        0 < eg3Gen2Repaired x + eg3Gen2Repaired y →
        eg3Gen2Repaired x + eg3Gen2Repaired y ≤ eg3Gen2Repaired .a →
        AreComparable (incPseudoInv eg3Gen2Repaired (eg3Gen2Repaired x + eg3Gen2Repaired y)) .a) ∧
      ¬ IsTwoUninorm (incTwoUninorm eg3Gen2Repaired .a .e2) .e1 .a .e2 := by
  refine ⟨eg3Gen2Repaired_inj, eg3Gen2Repaired_mono, rfl,
    int_cond_i eg3Gen2Repaired_eq (fun x ↦ by cases x <;> decide),
    int_cond_iii eg3Gen2Repaired_eq (fun x ↦ by cases x <;> decide),
    int_cond_iv_sharp eg3Gen2Repaired_eq (fun x ↦ by cases x <;> decide)
      (fun x ↦ by cases x <;> decide),
    int_cond_v eg3Gen2Repaired_eq eg3Gen2Repaired_inj (fun x y ↦ by cases x <;> cases y <;> decide),
    fun hU ↦ ?_⟩
  have ha := l1_nonneg_le_a_of_int eg3Gen2Repaired_eq (x := .a) (by decide) le_rfl
  have h3 := l1_nonneg_le_a_of_int eg3Gen2Repaired_eq (x := .x3) (by decide) (by decide)
  have h4 := l1_nonneg_le_a_of_int eg3Gen2Repaired_eq (x := .x4) (by decide) (by decide)
  have h3I := l1_not_incomp_a_of_dec (x := .x3) (by decide)
  have hL : incTwoUninorm eg3Gen2Repaired .a .e2 .x3 .x3 = .x4 := by
    rw [incTwoUninorm_of_nonneg_le ha.1 h3.1 h3.2 h3.1 h3.2 h3I h3I,
      l1_int_min_sum_eq eg3Gen2Repaired_eq (z := .x4) (by decide),
      incPseudoInv_apply eg3Gen2Repaired_inj]
  have hR : incTwoUninorm eg3Gen2Repaired .a .e2 .x3 .x4 = .x5 := by
    rw [incTwoUninorm_of_nonneg_le ha.1 h3.1 h3.2 h4.1 h4.2 h3I
      (l1_not_incomp_a_of_dec (x := .x4) (by decide)),
      l1_int_min_sum_eq eg3Gen2Repaired_eq (z := .x5) (by decide),
      incPseudoInv_apply eg3Gen2Repaired_inj]
  have hm := hU.mono_right .x3 (show (LatticeL1.x3 : LatticeL1) ≤ .x4 by decide)
  rw [hL, hR] at hm; exact absurd hm (by decide)

/-! #### Third generator (`eg3Gen3` on `LatticeL2`): fails (iii), yet yields a 2-uninorm -/

private def eg3Gen3Val : LatticeL2 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 6 | .x4 => 12 | .x5 => 9 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg3Gen3_eq (x : LatticeL2) : eg3Gen3 x = ((eg3Gen3Val x : ℝ) : EReal) :=
  l12_ereal_of_cases (fun z ↦ by cases z <;> rfl) (fun z ↦ by cases z <;> decide) x
private lemma eg3Gen3_cond_i_int :
    ∀ x y : LatticeL2, ((0 ≤ eg3Gen3Val x ∧ eg3Gen3Val x ≤ eg3Gen3Val .a ∧ 0 ≤ eg3Gen3Val y ∧
        eg3Gen3Val y ≤ eg3Gen3Val .a) ∨ (eg3Gen3Val x ≤ 0 ∧ eg3Gen3Val y ≤ 0)) →
      (∃ z : LatticeL2, eg3Gen3Val z = min (eg3Gen3Val x + eg3Gen3Val y) (eg3Gen3Val .a)) ∨
        min (eg3Gen3Val x + eg3Gen3Val y) (eg3Gen3Val .a) < eg3Gen3Val (⊥ : LatticeL2) := by
  intro x; cases x <;> decide

/-- Generator `eg3Gen3` satisfies conditions (i), (ii), (iv), and (v) on `LatticeL2`. -/
theorem eg3Gen3_conds_i_ii_iv_v :
    (∀ x y : LatticeL2, ((0 ≤ eg3Gen3 x ∧ eg3Gen3 x ≤ eg3Gen3 .a ∧ 0 ≤ eg3Gen3 y ∧
        eg3Gen3 y ≤ eg3Gen3 .a) ∨ (eg3Gen3 x ≤ 0 ∧ eg3Gen3 y ≤ 0)) →
        min (eg3Gen3 x + eg3Gen3 y) (eg3Gen3 .a) ∈ Set.range eg3Gen3 ∪ Set.Iio (eg3Gen3 ⊥)) ∧
      (∀ x y : LatticeL2, ((0 ≤ eg3Gen3 x ∧ eg3Gen3 x ≤ eg3Gen3 .a ∧ 0 ≤ eg3Gen3 y ∧
          eg3Gen3 y ≤ eg3Gen3 .a) ∨ (eg3Gen3 x ≤ 0 ∧ eg3Gen3 y ≤ 0)) →
        (∃ z, IsSummand (Set.range eg3Gen3) (eg3Gen3 x) (eg3Gen3 z) ∧
          IsSummand (Set.range eg3Gen3) (eg3Gen3 y) (eg3Gen3 z)) → AreComparable x y) ∧
      ((∀ x y : LatticeL2, eg3Gen3 .a ≤ eg3Gen3 x → eg3Gen3 x < eg3Gen3 y → AreComparable x y) ∧
        (∀ x y : LatticeL2, eg3Gen3 x < 0 → 0 < eg3Gen3 .a → eg3Gen3 .a ≤ eg3Gen3 y →
          AreComparable x y)) ∧
      (∀ x y : LatticeL2, 0 < eg3Gen3 x → eg3Gen3 x < eg3Gen3 .a → 0 < eg3Gen3 y →
        eg3Gen3 y < eg3Gen3 .a → eg3Gen3 x + eg3Gen3 y ∈ Set.range eg3Gen3 →
        0 < eg3Gen3 x + eg3Gen3 y → eg3Gen3 x + eg3Gen3 y ≤ eg3Gen3 .a →
        AreComparable (incPseudoInv eg3Gen3 (eg3Gen3 x + eg3Gen3 y)) .a) :=
  ⟨int_cond_i eg3Gen3_eq eg3Gen3_cond_i_int,
    int_cond_ii eg3Gen3_eq (fun x ↦ by cases x <;> decide),
    int_cond_iv eg3Gen3_eq (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide),
    int_cond_v eg3Gen3_eq eg3Gen3_injective (fun x y ↦ by cases x <;> cases y <;> decide)⟩

/-- Condition (iii) fails for `eg3Gen3` on `LatticeL2` at `(.x2, .x8)`. -/
theorem eg3Gen3_not_cond_iii :
    eg3Gen3 .x2 < 0 ∧ 0 < eg3Gen3 .x8 ∧ eg3Gen3 .x8 ≤ eg3Gen3 .a ∧
      (LatticeL2.x2 : LatticeL2) < .e1 ∧ ¬ AreComparable (LatticeL2.x2 : LatticeL2) .x8 :=
  ⟨by rw [eg3Gen3_eq, ereal_int_lt_zero]; decide, by rw [eg3Gen3_eq, ereal_int_zero_lt]; decide,
    by simp only [eg3Gen3_eq, ereal_int_le]; decide, by decide, by rw [areComparable_iff]; decide⟩

/-- Generator `eg3Gen3` does not satisfy `IsIncTwoUninormGen` or `IsLiteralIncTwoUninormGen`. -/
theorem eg3Gen3_not_isIncTwoUninormGen :
    ¬ IsIncTwoUninormGen eg3Gen3 .e1 .a .e2 ∧ ¬ IsLiteralIncTwoUninormGen eg3Gen3 .e1 .a .e2 := by
  obtain ⟨hx2, hx80, hx8a, hlt, hnc⟩ := eg3Gen3_not_cond_iii
  exact ⟨fun h ↦ hnc (h.cond_iii hx2 hx80 hx8a hlt), fun h ↦ hnc (h.cond_iii hx2 hx80 hx8a hlt)⟩

private lemma eg3Gen3_op_eq :
    incTwoUninorm eg3Gen3 .a .e2 = intCompOp eg3Gen3Val (listLookup l2Elems ⊥ eg3Gen3Val) .a .e2 :=
  funext fun x ↦ funext fun y ↦ intCompOp_eq_incTwoUninorm (listLookup l2Elems ⊥ eg3Gen3Val)
    eg3Gen3_eq eg3Gen3_injective eg3Gen3_monotone (fun z ↦ by cases z <;> decide)
    (listLookup_bot l2Elems eg3Gen3Val (fun z _ ↦ by cases z <;> decide)) eg3Gen3_cond_i_int
    (by decide) (by decide) x y

/-- For `eg3Gen3` on `LatticeL2`, evaluating at `(.x2, .x8)` gives `.x2`, while evaluating at
`(.e1, .x8)` gives `.a` (not `.x8`) because `.x8 ∈ incompSet .a`. -/
theorem incTwoUninorm_eg3Gen3_x2_e1_x8 :
    incTwoUninorm eg3Gen3 .a .e2 .x2 .x8 = .x2 ∧
      incTwoUninorm eg3Gen3 .a .e2 .e1 .x8 = .a := by
  rw [eg3Gen3_op_eq]; exact ⟨by decide, by decide⟩

/-- Despite failing condition (iii), `incTwoUninorm eg3Gen3 .a .e2` is actually a 2-uninorm on
`LatticeL2` with parameters `(.e1, .a, .e2)`. -/
theorem eg3Gen3_twoUninorm_isTwoUninorm :
    IsTwoUninorm (incTwoUninorm eg3Gen3 .a .e2) .e1 .a .e2 := by
  rw [eg3Gen3_op_eq]; refine isTwoUninorm_of_intCompOp LatticeL2.e1_le_a LatticeL2.a_le_e2
    (fun x y ↦ by revert y; cases x <;> decide)
    (fun x y z ↦ by revert z; cases x <;> cases y <;> decide)
    (fun x₁ x₂ y h ↦ by
      revert y; cases x₁ <;> cases x₂ <;> first | exact absurd h (by decide) | decide)
    (fun x hx ↦ by revert hx; cases x <;> decide) (fun x hx ↦ by revert hx; cases x <;> decide)

private inductive PentagonN5 : Type | bot | x | e1 | y | top deriving DecidableEq, Repr
private instance : Fintype PentagonN5 := Fintype.ofEquiv (Fin 5)
  { toFun := fun | 0 => .bot | 1 => .x | 2 => .e1 | 3 => .y | 4 => .top
    invFun := fun | .bot => 0 | .x => 1 | .e1 => 2 | .y => 3 | .top => 4
    left_inv := fun i ↦ by rcases i with ⟨_ | _ | _ | _ | _ | k, hk⟩ <;> first | rfl | omega
    right_inv := fun a ↦ by cases a <;> rfl }
private def PentagonN5.ble : PentagonN5 → PentagonN5 → Bool
  | .bot, _ | _, .top | .x, .x | .x, .e1 | .e1, .e1 | .y, .y => true | _, _ => false
private instance : LE PentagonN5 where le a b := PentagonN5.ble a b = true
private instance (a b : PentagonN5) : Decidable (a ≤ b) := Bool.decEq _ _
private def PentagonN5.sup : PentagonN5 → PentagonN5 → PentagonN5
  | .bot, z | z, .bot => z | .top, _ | _, .top => .top
  | .x, .x => .x | .x, .e1 | .e1, .x | .e1, .e1 => .e1 | .y, .y => .y | _, _ => .top
private def PentagonN5.inf : PentagonN5 → PentagonN5 → PentagonN5
  | .top, z | z, .top => z | .bot, _ | _, .bot => .bot
  | .x, .x | .x, .e1 | .e1, .x => .x | .e1, .e1 => .e1 | .y, .y => .y | _, _ => .bot
private instance : PartialOrder PentagonN5 :=
  { le_refl := fun a ↦ by cases a <;> decide
    le_trans := fun a b c h1 h2 ↦ by revert b c h1 h2; cases a <;> decide
    le_antisymm := fun a b h1 h2 ↦ by revert b h1 h2; cases a <;> decide }
private instance : DecidableRel (· < · : PentagonN5 → PentagonN5 → Prop) := decidableLTOfDecidableLE
private instance : Lattice PentagonN5 :=
  { sup := PentagonN5.sup, inf := PentagonN5.inf,
    le_sup_left := fun a b ↦ by revert b; cases a <;> decide,
    le_sup_right := fun a b ↦ by revert b; cases a <;> decide,
    sup_le := fun a b c h1 h2 ↦ by revert b c h1 h2; cases a <;> decide,
    inf_le_left := fun a b ↦ by revert b; cases a <;> decide,
    inf_le_right := fun a b ↦ by revert b; cases a <;> decide,
    le_inf := fun a b c h1 h2 ↦ by revert b c h1 h2; cases a <;> decide }
private instance : BoundedOrder PentagonN5 :=
  { top := .top, bot := .bot,
    le_top := fun a ↦ by cases a <;> decide, bot_le := fun a ↦ by cases a <;> decide }
private noncomputable def pentagonGen : PentagonN5 → EReal
  | .bot => -2 | .x => -1 | .e1 => 0 | .y => 1 | .top => 2
private lemma pentagonGen_eq (z : PentagonN5) : pentagonGen z =
    (((match z with | .bot => -2 | .x => -1 | .e1 => 0 | .y => 1 | .top => 2 : ℤ) : ℝ) :
      EReal) := by cases z <;> simp [pentagonGen] <;> norm_cast

/-- Repaired independence witness on a 5-element pentagon lattice showing that condition (iii)
cannot be omitted in general: `f` satisfies `(i)`, `(ii')`, `(iv)`, and `(v)`, yet `incTwoUninorm`
violates monotonicity. -/
theorem exists_incGen_not_cond_iii_not_isTwoUninorm :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (f : L → EReal) (e₁ a e₂ : L),
      e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ u v, ((0 ≤ f u ∧ f u ≤ f a ∧ 0 ≤ f v ∧ f v ≤ f a) ∨ (f u ≤ 0 ∧ f v ≤ 0)) →
        min (f u + f v) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      (∀ u v, ((f u ≤ 0 ∧ f v ≤ 0) ∨ (0 ≤ f u ∧ f u ≤ f a ∧ 0 ≤ f v ∧ f v ≤ f a ∧
          u ∉ incompSet a ∧ v ∉ incompSet a)) →
        (∃ w, IsSummand (Set.range f) (f u) (f w) ∧ IsSummand (Set.range f) (f v) (f w)) →
        AreComparable u v) ∧
      ((∀ u v, f a ≤ f u → f u < f v → AreComparable u v) ∧
        (∀ u v, f u < 0 → f a ≤ f v → AreComparable u v)) ∧
      (∀ u v, 0 < f u → f u < f a → 0 < f v → f v < f a → f u + f v ∈ Set.range f →
        0 < f u + f v → f u + f v ≤ f a → AreComparable (incPseudoInv f (f u + f v)) a) ∧
      ¬ IsTwoUninorm (incTwoUninorm f a e₂) e₁ a e₂ := by
  have hinj : Function.Injective pentagonGen := fun a b h ↦ by
    simp only [pentagonGen_eq, ereal_int_eq] at h; revert b h; cases a <;> decide
  have hmono : Monotone pentagonGen := fun a b h ↦ by
    simp only [pentagonGen_eq, ereal_int_le]; revert b h; cases a <;> decide
  refine ⟨PentagonN5, inferInstance, inferInstance, pentagonGen, .e1, .top, .top, by decide,
    le_rfl, Or.inr rfl, hinj, hmono, rfl, int_cond_i pentagonGen_eq (fun u ↦ by cases u <;> decide),
    int_cond_ii' pentagonGen_eq (fun u ↦ by cases u <;> decide),
    int_cond_iv_sharp pentagonGen_eq (fun u ↦ by cases u <;> decide)
      (fun u ↦ by cases u <;> decide),
    int_cond_v pentagonGen_eq hinj (fun u v ↦ by cases u <;> cases v <;> decide), fun hU ↦ ?_⟩
  have hm := hU.mono_left (show (PentagonN5.x : PentagonN5) ≤ .e1 by decide) .y
  rw [incTwoUninorm_of_neg_pos hinj (by rw [pentagonGen_eq, ereal_int_zero_le]; decide) le_rfl
    (by rw [pentagonGen_eq, ereal_int_lt_zero]; decide)
    (by rw [pentagonGen_eq, ereal_int_zero_lt]; decide),
    hU.neutral_left_of_le (show (PentagonN5.y : PentagonN5) ≤ .top by decide)] at hm
  exact absurd hm (by decide)

/-! #### Fourth generator (`eg3Gen4` on `LatticeL1`): fails (iv), satisfies (i)–(iii), (v) -/

private def eg3Gen4Val : LatticeL1 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 6 | .x4 => 12 | .x5 => 9 | .x6 => 14
  | .a => 15 | .x7 => 13 | .x8 => 19 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg3Gen4_eq (x : LatticeL1) : eg3Gen4 x = ((eg3Gen4Val x : ℝ) : EReal) :=
  l12_ereal_of_cases (fun z ↦ by cases z <;> rfl) (fun z ↦ by cases z <;> decide) x

/-- Generator `eg3Gen4` satisfies conditions (i), (ii), (iii), and (v). -/
theorem eg3Gen4_conds_i_ii_iii_v :
    (∀ x y : LatticeL1, ((0 ≤ eg3Gen4 x ∧ eg3Gen4 x ≤ eg3Gen4 .a ∧ 0 ≤ eg3Gen4 y ∧
        eg3Gen4 y ≤ eg3Gen4 .a) ∨ (eg3Gen4 x ≤ 0 ∧ eg3Gen4 y ≤ 0)) →
        min (eg3Gen4 x + eg3Gen4 y) (eg3Gen4 .a) ∈ Set.range eg3Gen4 ∪ Set.Iio (eg3Gen4 ⊥)) ∧
      (∀ x y : LatticeL1, ((0 ≤ eg3Gen4 x ∧ eg3Gen4 x ≤ eg3Gen4 .a ∧ 0 ≤ eg3Gen4 y ∧
          eg3Gen4 y ≤ eg3Gen4 .a) ∨ (eg3Gen4 x ≤ 0 ∧ eg3Gen4 y ≤ 0)) →
        (∃ z, IsSummand (Set.range eg3Gen4) (eg3Gen4 x) (eg3Gen4 z) ∧
          IsSummand (Set.range eg3Gen4) (eg3Gen4 y) (eg3Gen4 z)) → AreComparable x y) ∧
      (∀ x y : LatticeL1, eg3Gen4 x < 0 → 0 < eg3Gen4 y → eg3Gen4 y ≤ eg3Gen4 .a →
        x < .e1 → AreComparable x y) ∧
      (∀ x y : LatticeL1, 0 < eg3Gen4 x → eg3Gen4 x < eg3Gen4 .a → 0 < eg3Gen4 y →
        eg3Gen4 y < eg3Gen4 .a → eg3Gen4 x + eg3Gen4 y ∈ Set.range eg3Gen4 →
        0 < eg3Gen4 x + eg3Gen4 y → eg3Gen4 x + eg3Gen4 y ≤ eg3Gen4 .a →
        AreComparable (incPseudoInv eg3Gen4 (eg3Gen4 x + eg3Gen4 y)) .a) :=
  ⟨int_cond_i eg3Gen4_eq (fun x ↦ by cases x <;> decide),
    int_cond_ii eg3Gen4_eq (fun x ↦ by cases x <;> decide),
    int_cond_iii eg3Gen4_eq (fun x ↦ by cases x <;> decide),
    int_cond_v eg3Gen4_eq eg3Gen4_injective (fun x y ↦ by cases x <;> cases y <;> decide)⟩

/-- Condition (iv) fails for `eg3Gen4` at `(.x9, .x8)`. -/
theorem eg3Gen4_not_cond_iv :
    eg3Gen4 .a ≤ eg3Gen4 .x9 ∧ eg3Gen4 .x9 < eg3Gen4 .x8 ∧
      ¬ AreComparable (LatticeL1.x9 : LatticeL1) .x8 :=
  ⟨by simp only [eg3Gen4_eq, ereal_int_le]; decide,
    by simp only [eg3Gen4_eq, ereal_int_lt]; decide, by rw [areComparable_iff]; decide⟩

/-- Generator `eg3Gen4` does not satisfy `IsIncTwoUninormGen` or `IsLiteralIncTwoUninormGen`. -/
theorem eg3Gen4_not_isIncTwoUninormGen :
    ¬ IsIncTwoUninormGen eg3Gen4 .e1 .a .e2 ∧ ¬ IsLiteralIncTwoUninormGen eg3Gen4 .e1 .a .e2 :=
  let ⟨hax, hxy, hnc⟩ := eg3Gen4_not_cond_iv
  ⟨fun h ↦ hnc (h.cond_iv_top hax hxy), fun h ↦ hnc (h.cond_iv_top hax hxy)⟩

/-- For `eg3Gen4`, `incTwoUninorm` evaluates `(.x9, .x8)` to `.x8` and `(.x10, .x8)` to `.x10`,
violating monotonicity since `.x9 ≤ .x10` while `¬ (.x8 ≤ .x10)`. -/
theorem eg3Gen4_twoUninorm_not_isTwoUninorm :
    incTwoUninorm eg3Gen4 .a .e2 .x9 .x8 = .x8 ∧
      incTwoUninorm eg3Gen4 .a .e2 .x10 .x8 = .x10 ∧
      ¬ IsTwoUninorm (incTwoUninorm eg3Gen4 .a .e2) .e1 .a .e2 := by
  have hfa : (0 : EReal) ≤ eg3Gen4 .a := by rw [eg3Gen4_eq, ereal_int_zero_le]; decide
  have hae₂ : eg3Gen4 .a ≤ eg3Gen4 .e2 := by simp only [eg3Gen4_eq, ereal_int_le]; decide
  have hL : incTwoUninorm eg3Gen4 .a .e2 .x9 .x8 = .x8 := by
    rw [incTwoUninorm_of_branch_max hfa hae₂ (Or.inr (Or.inr
      ⟨by simp only [eg3Gen4_eq, ereal_int_lt]; decide,
       by simp only [eg3Gen4_eq, ereal_int_le]; decide,
       by simp only [eg3Gen4_eq, ereal_int_lt]; decide⟩)),
      show max (eg3Gen4 .x9) (eg3Gen4 .x8) = eg3Gen4 .x8 by
        simp only [eg3Gen4_eq, ereal_int_max, ereal_int_eq]; decide,
      incPseudoInv_apply eg3Gen4_injective]
  have hR : incTwoUninorm eg3Gen4 .a .e2 .x10 .x8 = .x10 := by
    rw [incTwoUninorm_of_branch_max hfa hae₂ (Or.inl
        ⟨by simp only [eg3Gen4_eq, ereal_int_lt]; decide,
         by simp only [eg3Gen4_eq, ereal_int_lt]; decide⟩),
      show max (eg3Gen4 .x10) (eg3Gen4 .x8) = eg3Gen4 .x10 by
        simp only [eg3Gen4_eq, ereal_int_max, ereal_int_eq]; decide,
      incPseudoInv_apply eg3Gen4_injective]
  refine ⟨hL, hR, fun hU ↦ absurd ?_ (by decide : ¬ LatticeL1.x8 ≤ .x10)⟩
  have hm := hU.mono_left (show (LatticeL1.x9 : LatticeL1) ≤ .x10 by decide) .x8
  rwa [hL, hR] at hm

/-! #### Fifth generator (`eg3Gen5` on `LatticeL1`): fails (v) and literal (ii) -/

private def eg3Gen5Val : LatticeL1 → ℤ
  | .zero => -11 | .x1 => -8 | .x2 => -4 | .e1 => 0 | .x3 => 9 | .x4 => 13 | .x5 => 6 | .x6 => 12
  | .a => 15 | .x7 => 14 | .x8 => 11 | .x9 => 17 | .e2 => 18 | .x10 => 20 | .x11 => 22 | .one => 24
private lemma eg3Gen5_eq (x : LatticeL1) : eg3Gen5 x = ((eg3Gen5Val x : ℝ) : EReal) :=
  l12_ereal_of_cases (fun z ↦ by cases z <;> rfl) (fun z ↦ by cases z <;> decide) x

/-- Generator `eg3Gen5` satisfies conditions (i), guarded (ii'), (iii), and (iv). -/
theorem eg3Gen5_conds_i_ii'_iii_iv :
    (∀ x y : LatticeL1, ((0 ≤ eg3Gen5 x ∧ eg3Gen5 x ≤ eg3Gen5 .a ∧ 0 ≤ eg3Gen5 y ∧
        eg3Gen5 y ≤ eg3Gen5 .a) ∨ (eg3Gen5 x ≤ 0 ∧ eg3Gen5 y ≤ 0)) →
        min (eg3Gen5 x + eg3Gen5 y) (eg3Gen5 .a) ∈ Set.range eg3Gen5 ∪ Set.Iio (eg3Gen5 ⊥)) ∧
      (∀ x y : LatticeL1, ((eg3Gen5 x ≤ 0 ∧ eg3Gen5 y ≤ 0) ∨
        (0 ≤ eg3Gen5 x ∧ eg3Gen5 x ≤ eg3Gen5 .a ∧ 0 ≤ eg3Gen5 y ∧ eg3Gen5 y ≤ eg3Gen5 .a ∧
          x ∉ incompSet .a ∧ y ∉ incompSet .a)) →
        (∃ z, IsSummand (Set.range eg3Gen5) (eg3Gen5 x) (eg3Gen5 z) ∧
          IsSummand (Set.range eg3Gen5) (eg3Gen5 y) (eg3Gen5 z)) → AreComparable x y) ∧
      (∀ x y : LatticeL1, eg3Gen5 x < 0 → 0 < eg3Gen5 y → eg3Gen5 y ≤ eg3Gen5 .a →
        x < .e1 → AreComparable x y) ∧
      ((∀ x y : LatticeL1, eg3Gen5 .a ≤ eg3Gen5 x → eg3Gen5 x < eg3Gen5 y → AreComparable x y) ∧
        (∀ x y : LatticeL1, eg3Gen5 x < 0 → 0 < eg3Gen5 .a → eg3Gen5 .a ≤ eg3Gen5 y →
          AreComparable x y)) :=
  ⟨int_cond_i eg3Gen5_eq (fun x ↦ by cases x <;> decide),
    int_cond_ii' eg3Gen5_eq (fun x ↦ by cases x <;> decide),
    int_cond_iii eg3Gen5_eq (fun x ↦ by cases x <;> decide),
    int_cond_iv eg3Gen5_eq (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide)⟩

/-- Condition (v) fails for `eg3Gen5` at `(.x5, .x5)` since `eg3Gen5 .x5 + eg3Gen5 .x5` equals
`eg3Gen5 .x6` with `.x6 ∥ .a`. -/
theorem eg3Gen5_not_cond_v :
    0 < eg3Gen5 .x5 ∧ eg3Gen5 .x5 < eg3Gen5 .a ∧
      eg3Gen5 .x5 + eg3Gen5 .x5 ∈ Set.range eg3Gen5 ∧
      0 < eg3Gen5 .x5 + eg3Gen5 .x5 ∧ eg3Gen5 .x5 + eg3Gen5 .x5 ≤ eg3Gen5 .a ∧
      ¬ AreComparable (incPseudoInv eg3Gen5 (eg3Gen5 .x5 + eg3Gen5 .x5)) .a := by
  have hs := l1_int_sum_eq eg3Gen5_eq (x := .x5) (y := .x5) (z := .x6) (by decide)
  refine ⟨by rw [eg3Gen5_eq, ereal_int_zero_lt]; decide,
    by simp only [eg3Gen5_eq, ereal_int_lt]; decide, ⟨.x6, hs.symm⟩,
    by rw [hs, eg3Gen5_eq, ereal_int_zero_lt]; decide,
    by rw [hs]; simp only [eg3Gen5_eq, ereal_int_le]; decide, ?_⟩
  rw [hs, incPseudoInv_apply eg3Gen5_injective, areComparable_iff]; decide

/-- Literal condition (ii) also fails for `eg3Gen5` at `(.x6, .a)` via common summand
`eg3Gen5 .x5 = 6`. -/
theorem eg3Gen5_not_literal_cond_ii :
    ¬ (∀ x y : LatticeL1,
        ((0 ≤ eg3Gen5 x ∧ eg3Gen5 x ≤ eg3Gen5 .a ∧ 0 ≤ eg3Gen5 y ∧ eg3Gen5 y ≤ eg3Gen5 .a) ∨
          (eg3Gen5 x ≤ 0 ∧ eg3Gen5 y ≤ 0)) →
        (∃ z, IsSummand (Set.range eg3Gen5) (eg3Gen5 x) (eg3Gen5 z) ∧
          IsSummand (Set.range eg3Gen5) (eg3Gen5 y) (eg3Gen5 z)) → AreComparable x y) := by
  intro h
  have h6 := l1_nonneg_le_a_of_int eg3Gen5_eq (x := .x6) (by decide) (by decide)
  have ha := l1_nonneg_le_a_of_int eg3Gen5_eq (x := .a) (by decide) le_rfl
  have hz : (0 : EReal) < eg3Gen5 .x5 := by rw [eg3Gen5_eq, ereal_int_zero_lt]; decide
  have hz3 : (0 : EReal) < eg3Gen5 .x3 := by rw [eg3Gen5_eq, ereal_int_zero_lt]; decide
  have h1 := l1_int_sum_eq eg3Gen5_eq (x := .x5) (y := .x5) (z := .x6) (by decide)
  have h2 := l1_int_sum_eq eg3Gen5_eq (x := .x5) (y := .x3) (z := .a) (by decide)
  exact absurd (areComparable_iff.mp (h .x6 .a (Or.inl ⟨h6.1, h6.2, ha.1, le_rfl⟩)
    ⟨.x5, h1 ▸ IsSummand.add_left ⟨.x5, rfl⟩ ⟨.x5, rfl⟩ ⟨.x6, by rw [h1]⟩ hz hz,
      h2 ▸ IsSummand.add_left ⟨.x5, rfl⟩ ⟨.x3, rfl⟩ ⟨.a, by rw [h2]⟩ hz hz3⟩)) (by decide)

/-- Generator `eg3Gen5` does not satisfy `IsIncTwoUninormGen` or `IsLiteralIncTwoUninormGen`. -/
theorem eg3Gen5_not_isIncTwoUninormGen :
    ¬ IsIncTwoUninormGen eg3Gen5 .e1 .a .e2 ∧ ¬ IsLiteralIncTwoUninormGen eg3Gen5 .e1 .a .e2 :=
  let ⟨hx0, hxa, hr, hpos, hle, hnc⟩ := eg3Gen5_not_cond_v
  ⟨fun h ↦ hnc (h.cond_v hx0 hxa hx0 hxa hr hpos hle),
    fun h ↦ hnc (h.cond_v hx0 hxa hx0 hxa hr hpos hle)⟩

/-- For `eg3Gen5`, `incTwoUninorm` evaluates `(.x5, .x5)` to `.x6` and `(.x5, .x6)` to `.a`,
violating monotonicity since `.x5 ≤ .x6` while `¬ (.x6 ≤ .a)`. -/
theorem eg3Gen5_twoUninorm_not_isTwoUninorm :
    incTwoUninorm eg3Gen5 .a .e2 .x5 .x5 = .x6 ∧
      incTwoUninorm eg3Gen5 .a .e2 .x5 .x6 = .a ∧
      ¬ IsTwoUninorm (incTwoUninorm eg3Gen5 .a .e2) .e1 .a .e2 := by
  have ha := l1_nonneg_le_a_of_int eg3Gen5_eq (x := .a) (by decide) le_rfl
  have h5 := l1_nonneg_le_a_of_int eg3Gen5_eq (x := .x5) (by decide) (by decide)
  have hL : incTwoUninorm eg3Gen5 .a .e2 .x5 .x5 = .x6 := by
    rw [incTwoUninorm_of_nonneg_le ha.1 h5.1 h5.2 h5.1 h5.2 (l1_not_incomp_a_of_dec
      (x := .x5) (by decide)) (l1_not_incomp_a_of_dec (x := .x5) (by decide)),
      l1_int_min_sum_eq eg3Gen5_eq (z := .x6) (by decide), incPseudoInv_apply eg3Gen5_injective]
  have hR : incTwoUninorm eg3Gen5 .a .e2 .x5 .x6 = .a :=
    incTwoUninorm_of_nonneg_of_mem_incompSet eg3Gen5_injective ha.1 h5.1 h5.2
      (by rw [mem_incompSet_iff_not_areComparable, areComparable_iff]; decide)
      (by rw [eg3Gen5_eq, ereal_int_zero_lt]; decide)
      (by simp only [eg3Gen5_eq, ereal_int_lt]; decide)
  refine ⟨hL, hR, fun hU ↦ absurd ?_ (by decide : ¬ LatticeL1.x6 ≤ .a)⟩
  have hm := hU.mono_right .x5 (show (LatticeL1.x5 : LatticeL1) ≤ .x6 by decide)
  rwa [hL, hR] at hm

end Example3_3

end Papers.arxiv_2211_17105
