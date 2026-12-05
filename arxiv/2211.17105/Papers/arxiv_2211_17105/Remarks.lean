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
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cardinality Bound and Linear-Order / Unit-Interval Specializations

This module formalizes Remark 3.1 (i) and Remark 3.1 (iii) from Section 3 of
Shudi Liang and Xue-ping Wang, "Constructing 2-uninorms on bounded lattices by using additive
generators" (`arXiv:2211.17105v1`), under standard Lean axioms.

## Main declarations

- **Linear-order generator constructors**: `IsIncTwoUninormGen.of_linearOrder` and
  `isDecTwoUninormGen_neg_of_linearOrder`.
- **Cardinality bound (Remark 3.1 (i))**: `cardinal_mk_ereal`,
  `not_injective_to_ereal_of_continuum_lt`, `not_exists_incTwoUninormGen_of_continuum_lt`,
  `not_exists_decTwoUninormGen_of_continuum_lt`, `not_injective_to_ereal_of_aleph_one_lt_of_ch`,
  and `exists_incGen_on_unitInterval_of_aleph_one_lt_continuum`.
- **Unit interval `[0, 1]` specialization (Remark 3.1 (iii))**: `incTwoUninormUnit`,
  `incTwoUninormUnit_def`, `incTwoUninormUnit_eq_incTwoUninorm`, `IsUnitIntervalIncGen`,
  `isUnitIntervalIncGen_def`, `isUnitIntervalIncGen_iff`,
  `IsUnitIntervalIncGen.to_isIncTwoUninormGen`, `incTwoUninormUnit_isTwoUninorm`,
  `unitInterval_canonicalGen_isTwoUninorm`, and
  `exists_unitIntervalIncGen_a_eq_e₂_not_isTwoUninorm`.

## Source correspondence

From `main.tex` (`arXiv:2211.17105v1`, Section `\label{sec3}`):
- Remark 3.1 (i): `cardinal_mk_ereal`, `not_injective_to_ereal_of_continuum_lt`,
  `not_exists_incTwoUninormGen_of_continuum_lt`, `not_exists_decTwoUninormGen_of_continuum_lt`,
  `not_injective_to_ereal_of_aleph_one_lt_of_ch`,
  `exists_incGen_on_unitInterval_of_aleph_one_lt_continuum`.
- Remark 3.1 (iii): `IsIncTwoUninormGen.of_linearOrder`, `incTwoUninormUnit`,
  `incTwoUninormUnit_eq_incTwoUninorm`, `IsUnitIntervalIncGen`, `incTwoUninormUnit_isTwoUninorm`,
  `unitInterval_canonicalGen_isTwoUninorm`.

## Formalization Notes

- **Overstating `ℵ₁` instead of `𝔠` in Remark 3.1 (i)**: Since `#EReal = 𝔠`, injectivity into
  `EReal` fails only when `#L > 𝔠` (`not_injective_to_ereal_of_continuum_lt`). Under `CH`
  (`Cardinal.ContinuumHypothesis`), `#L > ℵ₁` implies `#L > 𝔠`
  (`not_injective_to_ereal_of_aleph_one_lt_of_ch`); under `¬ CH`, `[0, 1]` has
  `#unitInterval > ℵ₁` yet still admits both increasing and decreasing 2-uninorm generators
  (`exists_incGen_on_unitInterval_of_aleph_one_lt_continuum`).
- **Upper boundary `a = e₂` on `[0, 1]` in Remark 3.1 (iii)**: Omitting the boundary guard
  `a < e₂ ∨ a = ⊤` allows `a = e₂ = 1/2` with `f x = (x : ℝ)`, for which
  `incTwoUninormUnit` evaluates `(a, ⊤)` to `a ≠ ⊤`
  (`exists_unitIntervalIncGen_a_eq_e₂_not_isTwoUninorm`).
-/

@[expose] public section

namespace Papers.arxiv_2211_17105

/-! ### Private EReal and linear-order helpers -/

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

end Helpers

/-! ### Linear-order generator constructors -/

section LinearGenHelpers

/-- Embeds any injective monotone function on a linear bounded order satisfying condition (i)
into `IsIncTwoUninormGen`. -/
lemma IsIncTwoUninormGen.of_linearOrder {L : Type*} [LinearOrder L] [BoundedOrder L]
    {f : L → EReal} {e₁ a e₂ : L} (he₁a : e₁ ≤ a) (hae₂ : a ≤ e₂) (ha_top : a < e₂ ∨ a = ⊤)
    (hf_inj : Function.Injective f) (hf_mono : Monotone f) (hfe₁ : f e₁ = 0)
    (hi : ∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
      min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) :
    IsIncTwoUninormGen f e₁ a e₂ :=
  ⟨he₁a, hae₂, ha_top, hf_inj, hf_mono, hfe₁, hi,
    (fun x y _ _ ↦ areComparable_of_linear x y), (fun x y _ _ _ _ ↦ areComparable_of_linear x y),
    ⟨(fun x y _ _ ↦ areComparable_of_linear x y), (fun x y _ _ ↦ areComparable_of_linear x y)⟩,
    (fun _ _ _ _ _ _ _ _ _ ↦ areComparable_of_linear _ _)⟩

/-- Negation of an increasing additive generator on a linear bounded order satisfies
`IsDecTwoUninormGen`. -/
lemma isDecTwoUninormGen_neg_of_linearOrder {L : Type*} [LinearOrder L] [BoundedOrder L]
    {f : L → EReal} {e₁ a e₂ : L} (hf : IsIncTwoUninormGen f e₁ a e₂) :
    IsDecTwoUninormGen (fun z ↦ -f z) e₁ a e₂ := by
  refine ⟨hf.e₁_le_a, hf.a_le_e₂, hf.a_lt_e₂_or_top, neg_injective.comp hf.injective,
    (fun _ _ h ↦ EReal.neg_le_neg_iff.mpr (hf.monotone h)), by simp [hf.map_e₁],
    ?_, (fun x y _ _ ↦ areComparable_of_linear x y),
    (fun x y _ _ _ _ ↦ areComparable_of_linear x y),
    ⟨(fun x y _ _ ↦ areComparable_of_linear x y), (fun x y _ _ ↦ areComparable_of_linear x y)⟩,
    (fun _ _ _ _ _ _ _ _ _ ↦ areComparable_of_linear _ _)⟩
  intro x y h
  have h' : (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0) := by
    rcases h with ⟨hax, hx0, hay, hy0⟩ | ⟨hx0, hy0⟩
    · exact Or.inl ⟨ereal_neg_nonpos_iff.mp hx0, EReal.neg_le_neg_iff.mp hax,
        ereal_neg_nonpos_iff.mp hy0, EReal.neg_le_neg_iff.mp hay⟩
    · exact Or.inr ⟨EReal.neg_nonneg.mp hx0, EReal.neg_nonneg.mp hy0⟩
  have heq : max (-f x + -f y) (-f a) = -(min (f x + f y) (f a)) := by
    rw [← neg_inj, neg_neg, ereal_neg_max, neg_neg]
    rcases h' with ⟨hx0, _, hy0, _⟩ | ⟨hx0, hy0⟩
    · rw [ereal_neg_add_of_nonneg hx0 hy0, neg_neg]
    · rw [ereal_neg_add_of_nonpos hx0 hy0, neg_neg]
  rw [heq]
  rcases hf.cond_i h' with ⟨z, hz⟩ | hbot
  · exact Or.inl ⟨z, by simp [hz]⟩
  · exact Or.inr (EReal.neg_lt_neg_iff.mpr hbot)

private lemma unitIntervalCanonicalFun_isIncTwoUninormGen :
    IsIncTwoUninormGen (fun x : unitInterval ↦ (((x : ℝ) - 1 / 4 : ℝ) : EReal))
      ⟨1 / 4, by norm_num⟩ ⟨1 / 2, by norm_num⟩ ⟨3 / 4, by norm_num⟩ := by
  refine IsIncTwoUninormGen.of_linearOrder (Subtype.mk_le_mk.mpr (by norm_num))
    (Subtype.mk_le_mk.mpr (by norm_num)) (Or.inl (Subtype.mk_lt_mk.mpr (by norm_num)))
    (fun x y h ↦ by rw [EReal.coe_eq_coe_iff] at h; exact Subtype.ext (by linarith))
    (fun x y hxy ↦ EReal.coe_le_coe_iff.mpr (sub_le_sub_right (show (x : ℝ) ≤ (y : ℝ) from hxy)
      (1 / 4 : ℝ)))
    (by simp only [sub_self, EReal.coe_zero]) ?_
  intro x y h
  have hx0 : (0 : ℝ) ≤ x := x.2.1; have hy0 : (0 : ℝ) ≤ y := y.2.1
  rcases h with ⟨hxl, hxu, hyl, hyu⟩ | ⟨hxu, hyu⟩
  · simp only [ereal_zero_le_coe_iff, EReal.coe_le_coe_iff] at hxl hxu hyl hyu
    let r : ℝ := min ((x : ℝ) + (y : ℝ) - 1 / 4) (1 / 2)
    have hr0 : 0 ≤ r := by dsimp [r]; simp only [le_min_iff]; constructor <;> linarith
    have hr1 : r ≤ 1 := by dsimp [r]; simp only [min_le_iff]; right; norm_num
    left; refine ⟨⟨r, hr0, hr1⟩, ?_⟩
    rw [← EReal.coe_add, ereal_coe_min, EReal.coe_eq_coe_iff]
    dsimp [r]; simp only [min_def]; split_ifs <;> linarith
  · simp only [ereal_coe_le_zero_iff] at hxu hyu
    rw [← EReal.coe_add, ereal_coe_min]
    by_cases hneg : (x : ℝ) + (y : ℝ) - 1 / 4 < 0
    · right
      have hbot_coe : ((⊥ : unitInterval) : ℝ) = 0 := rfl
      rw [Set.mem_Iio, EReal.coe_lt_coe_iff, hbot_coe]; simp only [min_def]; split_ifs <;> linarith
    · push Not at hneg
      left; refine ⟨⟨(x : ℝ) + (y : ℝ) - 1 / 4, hneg, by linarith⟩, ?_⟩
      rw [EReal.coe_eq_coe_iff]; simp only [min_def]; split_ifs <;> linarith

end LinearGenHelpers

/-! ### Remark 3.1 (i): Cardinality bound and continuum-hypothesis dichotomy -/

section Remark3_1_Cardinality

/-- The extended real line `EReal` has cardinality `𝔠 = 2 ^ ℵ₀`. -/
theorem cardinal_mk_ereal : Cardinal.mk EReal = Cardinal.continuum := by
  have heq : EReal ≃ Option (Option ℝ) := Equiv.refl _
  rw [Cardinal.mk_congr heq, Cardinal.mk_option, Cardinal.mk_option, Cardinal.mk_real, add_assoc]
  norm_num

/-- No type of cardinality strictly exceeding the continuum `𝔠` admits an injective map into
`EReal`. -/
theorem not_injective_to_ereal_of_continuum_lt {L : Type*}
    (hcard : Cardinal.continuum < Cardinal.mk L) (f : L → EReal) :
    ¬ Function.Injective f := by
  intro hf
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective hf
  rw [cardinal_mk_ereal, Cardinal.lift_continuum] at hle
  have hlt : Cardinal.continuum < Cardinal.lift (Cardinal.mk L) := by
    simpa only [Cardinal.lift_continuum] using Cardinal.lift_strictMono hcard
  exact hlt.not_ge hle

/-- No bounded lattice with `#L > 𝔠` admits an increasing additive generator of a 2-uninorm. -/
theorem not_exists_incTwoUninormGen_of_continuum_lt {L : Type*} [Lattice L] [BoundedOrder L]
    (hcard : Cardinal.continuum < Cardinal.mk L) :
    ¬ ∃ (f : L → EReal) (e₁ a e₂ : L), IsIncTwoUninormGen f e₁ a e₂ := by
  rintro ⟨f, _, _, _, hf⟩; exact not_injective_to_ereal_of_continuum_lt hcard f hf.injective

/-- No bounded lattice with `#L > 𝔠` admits a decreasing additive generator of a 2-uninorm. -/
theorem not_exists_decTwoUninormGen_of_continuum_lt {L : Type*} [Lattice L] [BoundedOrder L]
    (hcard : Cardinal.continuum < Cardinal.mk L) :
    ¬ ∃ (f : L → EReal) (e₁ a e₂ : L), IsDecTwoUninormGen f e₁ a e₂ := by
  rintro ⟨f, _, _, _, hf⟩; exact not_injective_to_ereal_of_continuum_lt hcard f hf.injective

/-- Under the Continuum Hypothesis, `#L > ℵ₁` implies `#L > 𝔠`, ruling out any injective
generator into `EReal`. -/
theorem not_injective_to_ereal_of_aleph_one_lt_of_ch {L : Type*}
    (hch : Cardinal.ContinuumHypothesis) (hcard : Cardinal.aleph 1 < Cardinal.mk L)
    (f : L → EReal) : ¬ Function.Injective f := by
  have hcont0 : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hch
  have hcont := congrArg Cardinal.lift hcont0
  simp only [Cardinal.lift_continuum, Cardinal.lift_aleph, Ordinal.lift_one] at hcont
  exact not_injective_to_ereal_of_continuum_lt (hcont ▸ hcard) f

/-- Under `¬ CH`, the unit interval satisfies `#unitInterval > ℵ₁` yet admits both increasing
and decreasing additive generators of 2-uninorms (`e₁ < a < e₂`). -/
theorem exists_incGen_on_unitInterval_of_aleph_one_lt_continuum
    (hnch : ¬ Cardinal.ContinuumHypothesis) :
    Cardinal.aleph 1 < Cardinal.mk unitInterval ∧
    ∃ (f : unitInterval → EReal) (e₁ a e₂ : unitInterval),
      e₁ < a ∧ a < e₂ ∧
      IsIncTwoUninormGen f e₁ a e₂ ∧
      IsDecTwoUninormGen (fun x ↦ -f x) e₁ a e₂ := by
  have hne : Cardinal.continuum ≠ Cardinal.aleph 1 :=
    mt Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mpr hnch
  have hlt : Cardinal.aleph 1 < Cardinal.mk unitInterval := by
    rw [Cardinal.mk_unitInterval]
    exact lt_of_le_of_ne Cardinal.aleph_one_le_continuum hne.symm
  exact ⟨hlt, _, ⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨3 / 4, by norm_num⟩,
    Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num),
    unitIntervalCanonicalFun_isIncTwoUninormGen,
    isDecTwoUninormGen_neg_of_linearOrder unitIntervalCanonicalFun_isIncTwoUninormGen⟩

end Remark3_1_Cardinality

/-! ### Remark 3.1 (iii): Linear orders and the unit interval `[0, 1]` -/

section Remark3_1_UnitInterval

/-- Simplified increasing 2-uninorm formula on linear bounded orders (such as `[0, 1]`), where
incomparability sets are empty and the `[0, f a]^2` and `[-∞, 0]^2` formulas unify under `min`. -/
noncomputable def incTwoUninormUnit {L : Type*} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a e₂ : L) (x y : L) : L := by
  classical
  exact if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
    incPseudoInv f (min (f x + f y) (f a))
  else if (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) then a
  else if (f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
      (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) then incPseudoInv f (max (f x) (f y))
  else incPseudoInv f (min (f x) (f y))

/-- Definitional expansion of `incTwoUninormUnit`. -/
lemma incTwoUninormUnit_def {L : Type*} [Lattice L] [BoundedOrder L]
    (f : L → EReal) (a e₂ : L) (x y : L) :
    incTwoUninormUnit f a e₂ x y = (by
      classical
      exact if (f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) then
        incPseudoInv f (min (f x + f y) (f a))
      else if (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) then a
      else if (f e₂ < f x ∧ f e₂ < f y) ∨ (f e₂ < f x ∧ f a < f y ∧ f y ≤ f e₂) ∨
          (f a < f x ∧ f x ≤ f e₂ ∧ f e₂ < f y) then incPseudoInv f (max (f x) (f y))
      else incPseudoInv f (min (f x) (f y))) := rfl

/-- On any linear bounded order, `incTwoUninormUnit f a e₂` agrees everywhere with
`incTwoUninorm f a e₂` when `f` is monotone, `e₁ ≤ a`, and `f e₁ = 0`. -/
lemma incTwoUninormUnit_eq_incTwoUninorm {L : Type*} [LinearOrder L] [BoundedOrder L]
    {f : L → EReal} {e₁ a e₂ : L}
    (hf_mono : Monotone f) (he₁a : e₁ ≤ a) (hfe₁ : f e₁ = 0) (x y : L) :
    incTwoUninormUnit f a e₂ x y = incTwoUninorm f a e₂ x y := by
  classical
  have hfa : 0 ≤ f a := hfe₁ ▸ hf_mono he₁a
  rw [incTwoUninormUnit_def, incTwoUninorm_def]
  by_cases h1 : f x ≤ 0 ∧ f y ≤ 0
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, min_eq_left ((add_nonpos h1.1 h1.2).trans hfa)]
  · rw [ite_eq_right h1]
    by_cases h2 : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a
    · have h2' : 0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a :=
        ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
          not_mem_incompSet_iff_areComparable.mpr (areComparable_of_linear x a),
          not_mem_incompSet_iff_areComparable.mpr (areComparable_of_linear y a)⟩
      rw [ite_eq_left (Or.inr h2), ite_eq_left h2']
    · have h2_neg : ¬ ((f x ≤ 0 ∧ f y ≤ 0) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
        rintro (h | h); exacts [h1 h, h2 h]
      have h2'_neg : ¬ (0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a ∧
          x ∉ incompSet a ∧ y ∉ incompSet a) := fun h ↦ h2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      rw [ite_eq_right h2_neg, ite_eq_right h2'_neg]
      have h3_iff : ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨
            (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y)) ↔
          ((f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y) ∨
            (0 ≤ f x ∧ f x ≤ f a ∧ f y ∈ incIncompImage f a) ∨
            (f x ∈ incIncompImage f a ∧ 0 ≤ f y ∧ f y ≤ f a)) := by
        constructor
        · rintro (h | h); exacts [Or.inl h, Or.inr (Or.inl h)]
        · rintro (h | h | ⟨_, _, hyI⟩ | ⟨hxI, _⟩)
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (not_mem_incIncompImage_of_linear hyI)
          · exact False.elim (not_mem_incIncompImage_of_linear hxI)
      by_cases h3 : (f a < f x ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (0 ≤ f x ∧ f x ≤ f a ∧ f a < f y)
      · rw [ite_eq_left h3, ite_eq_left (h3_iff.mp h3)]
      · rw [ite_eq_right h3, ite_eq_right (mt h3_iff.mpr h3)]

/-- Sharp generator conditions for an increasing additive generator on `unitInterval = [0, 1]`,
requiring `a < e₂ ∨ a = ⊤`. -/
def IsUnitIntervalIncGen (f : unitInterval → EReal) (e₁ a e₂ : unitInterval) : Prop :=
  e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
  (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
    min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥))

/-- Definitional equality for `IsUnitIntervalIncGen`. -/
lemma isUnitIntervalIncGen_def (f : unitInterval → EReal) (e₁ a e₂ : unitInterval) :
    IsUnitIntervalIncGen f e₁ a e₂ = (e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧
      Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥))) := rfl

/-- Characterization of `IsUnitIntervalIncGen`. -/
@[simp, grind =]
lemma isUnitIntervalIncGen_iff {f : unitInterval → EReal} {e₁ a e₂ : unitInterval} :
    IsUnitIntervalIncGen f e₁ a e₂ ↔ e₁ ≤ a ∧ a ≤ e₂ ∧ (a < e₂ ∨ a = ⊤) ∧
      Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) := Iff.rfl

/-- Embedding `IsUnitIntervalIncGen` into `IsIncTwoUninormGen`. -/
lemma IsUnitIntervalIncGen.to_isIncTwoUninormGen
    {f : unitInterval → EReal} {e₁ a e₂ : unitInterval}
    (h : IsUnitIntervalIncGen f e₁ a e₂) : IsIncTwoUninormGen f e₁ a e₂ :=
  IsIncTwoUninormGen.of_linearOrder h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2

/-- Every generator satisfying `IsUnitIntervalIncGen f e₁ a e₂` induces a 2-uninorm
`incTwoUninormUnit f a e₂` on `[0, 1]`. -/
theorem incTwoUninormUnit_isTwoUninorm
    {f : unitInterval → EReal} {e₁ a e₂ : unitInterval}
    (hf : IsUnitIntervalIncGen f e₁ a e₂) :
    IsTwoUninorm (incTwoUninormUnit f a e₂) e₁ a e₂ := by
  have hEq : incTwoUninormUnit f a e₂ = incTwoUninorm f a e₂ :=
    funext fun x ↦ funext fun y ↦
      incTwoUninormUnit_eq_incTwoUninorm hf.2.2.2.2.1 hf.1 hf.2.2.2.2.2.1 x y
  rw [hEq]; exact incTwoUninorm_isTwoUninorm hf.to_isIncTwoUninormGen

/-- Concrete non-degenerate `unitInterval` witness (`e₁ = 1/4 < a = 1/2 < e₂ = 3/4`) with
`f x = (x : ℝ) - 1/4`, yielding a genuine 2-uninorm via `incTwoUninormUnit`. -/
theorem unitInterval_canonicalGen_isTwoUninorm :
    let e₁ : unitInterval := ⟨1 / 4, by norm_num⟩
    let a : unitInterval := ⟨1 / 2, by norm_num⟩
    let e₂ : unitInterval := ⟨3 / 4, by norm_num⟩
    let f : unitInterval → EReal := fun x ↦ (((x : ℝ) - 1 / 4 : ℝ) : EReal)
    IsUnitIntervalIncGen f e₁ a e₂ ∧
    IsTwoUninorm (incTwoUninormUnit f a e₂) e₁ a e₂ := by
  have hgen := unitIntervalCanonicalFun_isIncTwoUninormGen
  have hu : IsUnitIntervalIncGen (fun x : unitInterval ↦ (((x : ℝ) - 1 / 4 : ℝ) : EReal))
      ⟨1 / 4, by norm_num⟩ ⟨1 / 2, by norm_num⟩ ⟨3 / 4, by norm_num⟩ :=
    ⟨hgen.e₁_le_a, hgen.a_le_e₂, hgen.a_lt_e₂_or_top, hgen.injective, hgen.monotone,
      hgen.map_e₁, fun x y h ↦ hgen.cond_i h⟩
  exact ⟨hu, incTwoUninormUnit_isTwoUninorm hu⟩

/-- Omitting the upper-boundary guard `a < e₂ ∨ a = ⊤` on `[0, 1]` fails at `e₁ = 0`,
`a = e₂ = 1/2` with `f x = (x : ℝ)`: all other hypotheses hold, yet `incTwoUninormUnit` evaluates
`(a, ⊤)` to `a ≠ ⊤`, violating the upper neutral-element property. -/
theorem exists_unitIntervalIncGen_a_eq_e₂_not_isTwoUninorm :
    ∃ (f : unitInterval → EReal) (e₁ a : unitInterval),
      e₁ ≤ a ∧ Function.Injective f ∧ Monotone f ∧ f e₁ = 0 ∧
      (∀ x y, ((0 ≤ f x ∧ f x ≤ f a ∧ 0 ≤ f y ∧ f y ≤ f a) ∨ (f x ≤ 0 ∧ f y ≤ 0)) →
        min (f x + f y) (f a) ∈ Set.range f ∪ Set.Iio (f ⊥)) ∧
      ¬ IsTwoUninorm (incTwoUninormUnit f a a) e₁ a a := by
  let f : unitInterval → EReal := fun x ↦ ((x : ℝ) : EReal)
  let a : unitInterval := ⟨1 / 2, by norm_num⟩
  have hf_inj : Function.Injective f := by
    intro x y h; dsimp [f] at h; rw [EReal.coe_eq_coe_iff] at h; exact Subtype.ext h
  have hf_mono : Monotone f := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  refine ⟨f, 0, a, bot_le, hf_inj, hf_mono, by simp [f], ?_, ?_⟩
  · intro x y h
    have hx0 : (0 : ℝ) ≤ x := x.2.1; have hy0 : (0 : ℝ) ≤ y := y.2.1
    rcases h with ⟨_, hxa, _, hya⟩ | ⟨hx, hy⟩
    · dsimp [f] at hxa hya; rw [EReal.coe_le_coe_iff] at hxa hya
      left
      let r : ℝ := min ((x : ℝ) + (y : ℝ)) (1 / 2)
      have hr0 : 0 ≤ r := by
        dsimp [r]; simp only [le_min_iff]; exact ⟨add_nonneg hx0 hy0, by norm_num⟩
      have hr1 : r ≤ 1 := by dsimp [r]; simp only [min_le_iff]; right; norm_num
      refine ⟨⟨r, hr0, hr1⟩, ?_⟩
      dsimp [f, a]; rw [← EReal.coe_add, ereal_coe_min, EReal.coe_eq_coe_iff]
    · dsimp [f] at hx hy; rw [ereal_coe_le_zero_iff] at hx hy
      have hx' : (x : ℝ) = 0 := le_antisymm hx hx0
      have hy' : (y : ℝ) = 0 := le_antisymm hy hy0
      left; refine ⟨0, ?_⟩
      dsimp [f, a]
      rw [hx', hy', EReal.coe_zero, add_zero, min_eq_left (EReal.coe_nonneg.mpr (by norm_num))]
  · intro hU
    have hneut := hU.neutral_left_of_ge (show a ≤ (⊤ : unitInterval) by exact le_top)
    have hval : incTwoUninormUnit f a a a ⊤ = a := by
      classical
      have ha0 : 0 ≤ f a := EReal.coe_nonneg.mpr (by norm_num [a])
      have htop : f a < f (⊤ : unitInterval) := EReal.coe_lt_coe_iff.mpr (by norm_num [a])
      have h1_neg : ¬ ((f a ≤ 0 ∧ f (⊤ : unitInterval) ≤ 0) ∨
          (0 ≤ f a ∧ f a ≤ f a ∧ 0 ≤ f (⊤ : unitInterval) ∧ f (⊤ : unitInterval) ≤ f a)) := by
        rintro (⟨_, h⟩ | ⟨_, _, _, h⟩)
        · exact (ha0.trans_lt htop).not_ge h
        · exact htop.not_ge h
      rw [incTwoUninormUnit_def, ite_eq_right h1_neg, ite_eq_left (Or.inr ⟨ha0, le_rfl, htop⟩)]
    rw [hval] at hneut
    have hne : a ≠ ⊤ := fun hEq ↦ by have hcoe := congrArg Subtype.val hEq; norm_num [a] at hcoe
    exact hne hneut

end Remark3_1_UnitInterval

end Papers.arxiv_2211_17105
