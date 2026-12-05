module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Freedman, Michael Starbird,
   "Shrinking Without Doing Much At All", arXiv:2209.07630 (v2),
   https://arxiv.org/abs/2209.07630, DOI: https://doi.org/10.2140/agt.2025.25.2099. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Real

/-!
# Bing Trees of Functions, Shrinking, and Ancestor Retrace-Wiggle Bounds

This module formalizes the one-dimensional folded-torus model of Bing's decomposition on the unit
interval `[0, 1]`, indexed by finite binary strings `σ : List Bool` (`[]` for the root string,
`σ ++ [false]` for `σ0`, `σ ++ [true]` for `σ1`, and `List.IsPrefix` `τ <+: σ` for ancestor order):

1. **`BingTree`**: binary trees of piecewise-linear slope-`±1` folding maps
   `f σ : [c σ, d σ] → [0, 1]` determined by daughter clasp points `a σ < b σ` in `[c σ, d σ]`,
   together with extensionality (`BingTree.ext`), unique construction from endpoint and clasp trees
   (`BingTree.ofEndpoints`), and a concrete benchmark tree (`BingTree.exampleFig6`).
2. **`BingTree.Shrinks`**: the shrinking predicate requiring `diam (range (f σ)) → 0` as the binary
   string length `σ.length → ∞`.
3. **Lipschitz regularity, range monotonicity, and subset image length**: `1`-Lipschitz continuity
   (`BingTree.lipschitzWith_f`, `BingTree.continuous_f`), range and diameter monotonicity along
   prefixes (`BingTree.range_subset_of_isPrefix`, `BingTree.diam_range_mono`), and Lebesgue length
   bounds on `BingTree.imageSet` (`BingTree.diam_range_eq_volume_real_imageSet`,
   `BingTree.diam_range_le_volume_real_imageSet`, `BingTree.volume_real_imageSet_Icc_le`).
4. **Ancestor retrace and wiggle length bounds**: both closed-interval (`BingTree.ancestorsIcc`,
   `BingTree.retrace_and_wiggle_bounds`) and half-open strict-ancestor (`BingTree.ancestorsIco`,
   `BingTree.strict_retrace_and_wiggle_bounds`, `BingTree.imageSet_eq_on_strict_retrace`) versions
   of the retrace agreement and folded-tail Lebesgue length bounds.

## Main declarations

- `BingTree`: binary tree of domain intervals `[c σ, d σ]`, clasp points `a σ < b σ`, and folded
  maps `f σ : [c σ, d σ] → [0, 1]`.
- `BingTree.ext`, `BingTree.ofEndpoints`: clasp-point extensionality and canonical constructor from
  endpoint/clasp functions.
- `BingTree.exampleFig6`, `BingTree.exampleFig6_daughters`, `BingTree.exampleFig6_imageSet`:
  concrete Bing tree with root clasps `1 / 3` and `3 / 4`, daughter domains `[-1 / 3, 3 / 4]` and
  `[1 / 3, 5 / 4]`, and daughter ranges `[0, 3 / 4]` and `[1 / 3, 1]`.
- `BingTree.Shrinks`, `BingTree.shrinks_def`, `BingTree.shrinks_iff`: shrinking criterion as
  `σ.length → ∞`.
- `BingTree.lipschitzWith_f`, `BingTree.continuous_f`, `BingTree.range_subset_of_isPrefix`,
  `BingTree.diam_range_mono`: `1`-Lipschitz continuity and prefix monotonicity.
- `BingTree.imageSet`, `BingTree.diam_range_eq_volume_real_imageSet`,
  `BingTree.diam_range_le_volume_real_imageSet`, `BingTree.volume_real_imageSet_union_le`,
  `BingTree.volume_real_imageSet_mono`, `BingTree.volume_real_imageSet_Icc_le`: real-valued subset
  images and Lebesgue length estimates.
- `BingTree.ancestorsIcc`, `BingTree.maxLeftClasp`, `BingTree.minRightClasp`,
  `BingTree.retrace_and_wiggle_bounds`, `BingTree.retrace_and_wiggle_bounds_witness`,
  `BingTree.imageSet_eq_on_retrace`: ancestor retrace agreement and wiggle length bounds.
- `BingTree.ancestorsIco`, `BingTree.maxLeftClaspStrict`, `BingTree.minRightClaspStrict`,
  `BingTree.tau_mem_ancestorsIco`, `BingTree.strict_retrace_and_wiggle_bounds`,
  `BingTree.imageSet_eq_on_strict_retrace`, `BingTree.endpoint_le_claspStrict`: strict-ancestor
  retrace and wiggle bounds.

## Source correspondence

- `Shrinking_Without_Doing_Much.tex` (lines 185--205) and
  `Inserts/Fig6.tex`,
  `Inserts/Fig7.tex`:
  Definition 1(1)--(2), `BingTree`, `BingTree.ofEndpoints`, `BingTree.exampleFig6`,
  `BingTree.exampleFig6_daughters`, `BingTree.exampleFig6_imageSet`, `BingTree.Shrinks`.
- Lemma 1 (`Shrinking_Without_Doing_Much.tex`,
  lines 215--225): `BingTree.retrace_and_wiggle_bounds`,
  `BingTree.retrace_and_wiggle_bounds_witness`, `BingTree.strict_retrace_and_wiggle_bounds`,
  `BingTree.imageSet_eq_on_strict_retrace`.
-/

public section

namespace Papers.arxiv_2209_07630

/-- A binary tree of folded interval functions into `[0, 1]` indexed by finite binary strings
`σ : List Bool` (`[]` for the root, `σ ++ [false]` for the left daughter, and `σ ++ [true]` for the
right daughter). Each node `σ` carries domain endpoints `c σ`, `d σ`, distinct daughter clasp points
`a σ < b σ` in `[c σ, d σ]`, and a map `f σ : [c σ, d σ] → [0, 1]` starting with the identity map on
`[0, 1]` at `[]` and satisfying the reflection-retrace recurrences on daughters. -/
structure BingTree where
  /-- Left endpoint `c σ` of the domain interval `[c σ, d σ]` at binary string `σ`. -/
  c : List Bool → ℝ
  /-- Right endpoint `d σ` of the domain interval `[c σ, d σ]` at binary string `σ`. -/
  d : List Bool → ℝ
  /-- Left daughter clasp point `a σ` in `[c σ, d σ]` at binary string `σ`. -/
  a : List Bool → ℝ
  /-- Right daughter clasp point `b σ` in `[c σ, d σ]` at binary string `σ`. -/
  b : List Bool → ℝ
  /-- Folded interval function `f σ : [c σ, d σ] → [0, 1]` at binary string `σ`. -/
  f : ∀ σ : List Bool, Set.Icc (c σ) (d σ) → Set.Icc (0 : ℝ) 1
  /-- The root domain starts at `0`. -/
  c_nil : c [] = 0
  /-- The root domain ends at `1`. -/
  d_nil : d [] = 1
  /-- The left clasp point lies at or to the right of the left domain endpoint. -/
  c_le_a : ∀ σ, c σ ≤ a σ
  /-- The two daughter clasp points are strictly ordered with `a σ < b σ`. -/
  a_lt_b : ∀ σ, a σ < b σ
  /-- The right clasp point lies at or to the left of the right domain endpoint. -/
  b_le_d : ∀ σ, b σ ≤ d σ
  /-- Left domain endpoint recurrence for the left daughter `σ ++ [false]`. -/
  c_snoc_false : ∀ σ, c (σ ++ [false]) = 2 * c σ - a σ
  /-- Right domain endpoint recurrence for the left daughter `σ ++ [false]`. -/
  d_snoc_false : ∀ σ, d (σ ++ [false]) = b σ
  /-- Left domain endpoint recurrence for the right daughter `σ ++ [true]`. -/
  c_snoc_true : ∀ σ, c (σ ++ [true]) = a σ
  /-- Right domain endpoint recurrence for the right daughter `σ ++ [true]`. -/
  d_snoc_true : ∀ σ, d (σ ++ [true]) = 2 * d σ - b σ
  /-- At the root string `[]`, `f []` is the identity map on `[0, 1]`. -/
  f_nil : ∀ x : Set.Icc (c []) (d []), (f [] x : ℝ) = (x : ℝ)
  /-- On `[2 c σ - a σ, c σ]`, `f (σ ++ [false])` retraces `f σ` backwards via `x ↦ -x + 2 c σ`. -/
  f_snoc_false_left :
    ∀ (σ : List Bool) (x : Set.Icc (c (σ ++ [false])) (d (σ ++ [false])))
      (y : Set.Icc (c σ) (d σ)),
      (x : ℝ) ≤ c σ → (y : ℝ) = -(x : ℝ) + 2 * c σ →
        (f (σ ++ [false]) x : ℝ) = (f σ y : ℝ)
  /-- On `[c σ, b σ]`, `f (σ ++ [false])` agrees directly with `f σ`. -/
  f_snoc_false_right :
    ∀ (σ : List Bool) (x : Set.Icc (c (σ ++ [false])) (d (σ ++ [false])))
      (y : Set.Icc (c σ) (d σ)),
      c σ ≤ (x : ℝ) → (y : ℝ) = (x : ℝ) →
        (f (σ ++ [false]) x : ℝ) = (f σ y : ℝ)
  /-- On `[a σ, d σ]`, `f (σ ++ [true])` agrees directly with `f σ`. -/
  f_snoc_true_left :
    ∀ (σ : List Bool) (x : Set.Icc (c (σ ++ [true])) (d (σ ++ [true])))
      (y : Set.Icc (c σ) (d σ)),
      (x : ℝ) ≤ d σ → (y : ℝ) = (x : ℝ) →
        (f (σ ++ [true]) x : ℝ) = (f σ y : ℝ)
  /-- On `[d σ, 2 d σ - b σ]`, `f (σ ++ [true])` retraces `f σ` backwards via `x ↦ -x + 2 d σ`. -/
  f_snoc_true_right :
    ∀ (σ : List Bool) (x : Set.Icc (c (σ ++ [true])) (d (σ ++ [true])))
      (y : Set.Icc (c σ) (d σ)),
      d σ ≤ (x : ℝ) → (y : ℝ) = -(x : ℝ) + 2 * d σ →
        (f (σ ++ [true]) x : ℝ) = (f σ y : ℝ)

namespace BingTree

/-! ### Basic domain inequalities, folding coordinates, and extensionality -/

/-- Every domain interval `[c σ, d σ]` in a `BingTree` has strictly positive length `c σ < d σ`. -/
theorem c_lt_d (T : BingTree) (σ : List Bool) : T.c σ < T.d σ :=
  (T.c_le_a σ).trans_lt ((T.a_lt_b σ).trans_le (T.b_le_d σ))

/-- Left domain endpoints never exceed right domain endpoints in a `BingTree`. -/
theorem c_le_d (T : BingTree) (σ : List Bool) : T.c σ ≤ T.d σ :=
  (T.c_lt_d σ).le

/-- The left clasp point lies strictly left of the right domain endpoint. -/
theorem a_lt_d (T : BingTree) (σ : List Bool) : T.a σ < T.d σ :=
  (T.a_lt_b σ).trans_le (T.b_le_d σ)

/-- The left clasp point lies at or to the left of the right domain endpoint. -/
theorem a_le_d (T : BingTree) (σ : List Bool) : T.a σ ≤ T.d σ :=
  (T.a_lt_d σ).le

/-- The left domain endpoint lies strictly left of the right clasp point. -/
theorem c_lt_b (T : BingTree) (σ : List Bool) : T.c σ < T.b σ :=
  (T.c_le_a σ).trans_lt (T.a_lt_b σ)

/-- The left domain endpoint lies at or to the left of the right clasp point. -/
theorem c_le_b (T : BingTree) (σ : List Bool) : T.c σ ≤ T.b σ :=
  (T.c_lt_b σ).le

/-- Every domain interval `Set.Icc (T.c σ) (T.d σ)` in a `BingTree` is nonempty. -/
theorem nonempty_Icc_domain (T : BingTree) (σ : List Bool) :
    (Set.Icc (T.c σ) (T.d σ)).Nonempty :=
  Set.nonempty_Icc.mpr (T.c_le_d σ)

/-- Folding coordinate map `[c (σ ++ [false]), d (σ ++ [false])] → [c σ, d σ]` given by
`x ↦ |x - c σ| + c σ`. -/
private def foldFalse (T : BingTree) (σ : List Bool)
    (x : Set.Icc (T.c (σ ++ [false])) (T.d (σ ++ [false]))) : Set.Icc (T.c σ) (T.d σ) :=
  ⟨|(x : ℝ) - T.c σ| + T.c σ, by
    have hx₁ : 2 * T.c σ - T.a σ ≤ (x : ℝ) := T.c_snoc_false σ ▸ x.2.1
    have hx₂ : (x : ℝ) ≤ T.b σ := T.d_snoc_false σ ▸ x.2.2
    have ha : T.a σ ≤ T.d σ := T.a_le_d σ
    have hb : T.b σ ≤ T.d σ := T.b_le_d σ
    rcases le_total (x : ℝ) (T.c σ) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; exact ⟨by linarith, by linarith⟩⟩

/-- Folding coordinate map `[c (σ ++ [true]), d (σ ++ [true])] → [c σ, d σ]` given by
`x ↦ d σ - |x - d σ|`. -/
private def foldTrue (T : BingTree) (σ : List Bool)
    (x : Set.Icc (T.c (σ ++ [true])) (T.d (σ ++ [true]))) : Set.Icc (T.c σ) (T.d σ) :=
  ⟨T.d σ - |(x : ℝ) - T.d σ|, by
    have hx₁ : T.a σ ≤ (x : ℝ) := T.c_snoc_true σ ▸ x.2.1
    have hx₂ : (x : ℝ) ≤ 2 * T.d σ - T.b σ := T.d_snoc_true σ ▸ x.2.2
    have hc : T.c σ ≤ T.a σ := T.c_le_a σ
    have hb : T.c σ ≤ T.b σ := T.c_le_b σ
    rcases le_total (x : ℝ) (T.d σ) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; exact ⟨by linarith, by linarith⟩⟩

private lemma f_snoc_false_eq_foldFalse (T : BingTree) (σ : List Bool)
    (x : Set.Icc (T.c (σ ++ [false])) (T.d (σ ++ [false]))) :
    T.f (σ ++ [false]) x = T.f σ (foldFalse T σ x) := by
  apply Subtype.ext
  rcases le_total (x : ℝ) (T.c σ) with hle | hge
  · refine T.f_snoc_false_left σ x (foldFalse T σ x) hle ?_
    change |(x : ℝ) - T.c σ| + T.c σ = -(x : ℝ) + 2 * T.c σ
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · refine T.f_snoc_false_right σ x (foldFalse T σ x) hge ?_
    change |(x : ℝ) - T.c σ| + T.c σ = (x : ℝ)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring

private lemma f_snoc_true_eq_foldTrue (T : BingTree) (σ : List Bool)
    (x : Set.Icc (T.c (σ ++ [true])) (T.d (σ ++ [true]))) :
    T.f (σ ++ [true]) x = T.f σ (foldTrue T σ x) := by
  apply Subtype.ext
  rcases le_total (x : ℝ) (T.d σ) with hle | hge
  · refine T.f_snoc_true_left σ x (foldTrue T σ x) hle ?_
    change T.d σ - |(x : ℝ) - T.d σ| = (x : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · refine T.f_snoc_true_right σ x (foldTrue T σ x) hge ?_
    change T.d σ - |(x : ℝ) - T.d σ| = -(x : ℝ) + 2 * T.d σ
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring

/-- Two `BingTree`s with identical clasp-point functions `a` and `b` are equal. -/
@[ext]
theorem ext {T₁ T₂ : BingTree} (ha : ∀ σ, T₁.a σ = T₂.a σ) (hb : ∀ σ, T₁.b σ = T₂.b σ) :
    T₁ = T₂ := by
  have ha' : T₁.a = T₂.a := funext ha
  have hb' : T₁.b = T₂.b := funext hb
  have hcd : ∀ σ, T₁.c σ = T₂.c σ ∧ T₁.d σ = T₂.d σ := by
    intro σ
    induction σ using List.reverseRecOn with
    | nil => exact ⟨T₁.c_nil.trans T₂.c_nil.symm, T₁.d_nil.trans T₂.d_nil.symm⟩
    | append_singleton σ bit ih =>
      cases bit with
      | false =>
        exact ⟨by rw [T₁.c_snoc_false, T₂.c_snoc_false, ih.1, ha σ],
          by rw [T₁.d_snoc_false, T₂.d_snoc_false, hb σ]⟩
      | true =>
        exact ⟨by rw [T₁.c_snoc_true, T₂.c_snoc_true, ha σ],
          by rw [T₁.d_snoc_true, T₂.d_snoc_true, ih.2, hb σ]⟩
  have hc' : T₁.c = T₂.c := funext fun σ ↦ (hcd σ).1
  have hd' : T₁.d = T₂.d := funext fun σ ↦ (hcd σ).2
  cases T₁ with
  | mk c₁ d₁ a₁ b₁ f₁ c_nil₁ d_nil₁ c_le_a₁ a_lt_b₁ b_le_d₁ c_sf₁ d_sf₁ c_st₁ d_st₁
      f_nil₁ f_sfl₁ f_sfr₁ f_stl₁ f_str₁ =>
    cases T₂ with
    | mk c₂ d₂ a₂ b₂ f₂ c_nil₂ d_nil₂ c_le_a₂ a_lt_b₂ b_le_d₂ c_sf₂ d_sf₂ c_st₂ d_st₂
        f_nil₂ f_sfl₂ f_sfr₂ f_stl₂ f_str₂ =>
      simp only [] at ha' hb' hc' hd'
      subst ha' hb' hc' hd'
      congr
      funext σ x
      apply Subtype.ext
      induction σ using List.reverseRecOn with
      | nil => exact (f_nil₁ x).trans (f_nil₂ x).symm
      | append_singleton σ bit ih =>
        cases bit with
        | false =>
          have hx₁ : 2 * c₁ σ - a₁ σ ≤ (x : ℝ) := c_sf₁ σ ▸ x.2.1
          have hx₂ : (x : ℝ) ≤ b₁ σ := d_sf₁ σ ▸ x.2.2
          have ha_d : a₁ σ ≤ d₁ σ := (a_lt_b₁ σ).le.trans (b_le_d₁ σ)
          have hb_d : b₁ σ ≤ d₁ σ := b_le_d₁ σ
          rcases le_total (x : ℝ) (c₁ σ) with hle | hge
          · let y : Set.Icc (c₁ σ) (d₁ σ) := ⟨-(x : ℝ) + 2 * c₁ σ, by linarith, by linarith⟩
            exact (f_sfl₁ σ x y hle rfl).trans ((ih y).trans (f_sfl₂ σ x y hle rfl).symm)
          · let y : Set.Icc (c₁ σ) (d₁ σ) := ⟨(x : ℝ), hge, by linarith⟩
            exact (f_sfr₁ σ x y hge rfl).trans ((ih y).trans (f_sfr₂ σ x y hge rfl).symm)
        | true =>
          have hx₁ : a₁ σ ≤ (x : ℝ) := c_st₁ σ ▸ x.2.1
          have hx₂ : (x : ℝ) ≤ 2 * d₁ σ - b₁ σ := d_st₁ σ ▸ x.2.2
          have hc_a : c₁ σ ≤ a₁ σ := c_le_a₁ σ
          have hc_b : c₁ σ ≤ b₁ σ := (c_le_a₁ σ).trans (a_lt_b₁ σ).le
          rcases le_total (x : ℝ) (d₁ σ) with hle | hge
          · let y : Set.Icc (c₁ σ) (d₁ σ) := ⟨(x : ℝ), by linarith, hle⟩
            exact (f_stl₁ σ x y hle rfl).trans ((ih y).trans (f_stl₂ σ x y hle rfl).symm)
          · let y : Set.Icc (c₁ σ) (d₁ σ) := ⟨-(x : ℝ) + 2 * d₁ σ, by linarith, by linarith⟩
            exact (f_str₁ σ x y hge rfl).trans ((ih y).trans (f_str₂ σ x y hge rfl).symm)

/-! ### Canonical constructor `ofEndpoints` and benchmark `exampleFig6` -/

/-- Auxiliary raw evaluation on `ℝ` defined by recursion on the reversed binary string. -/
private noncomputable def rawFRev (c d : List Bool → ℝ) : List Bool → ℝ → ℝ
  | [], x => x
  | false :: rev, x =>
      let σ := rev.reverse
      if x ≤ c σ then rawFRev c d rev (-x + 2 * c σ) else rawFRev c d rev x
  | true :: rev, x =>
      let σ := rev.reverse
      if x ≤ d σ then rawFRev c d rev x else rawFRev c d rev (-x + 2 * d σ)

private noncomputable def rawF (c d : List Bool → ℝ) (σ : List Bool) (x : ℝ) : ℝ :=
  rawFRev c d σ.reverse x

private lemma rawF_nil (c d : List Bool → ℝ) (x : ℝ) : rawF c d [] x = x := rfl

private lemma rawF_snoc_false (c d : List Bool → ℝ) (σ : List Bool) (x : ℝ) :
    rawF c d (σ ++ [false]) x =
      if x ≤ c σ then rawF c d σ (-x + 2 * c σ) else rawF c d σ x := by
  simp [rawF, rawFRev]

private lemma rawF_snoc_true (c d : List Bool → ℝ) (σ : List Bool) (x : ℝ) :
    rawF c d (σ ++ [true]) x =
      if x ≤ d σ then rawF c d σ x else rawF c d σ (-x + 2 * d σ) := by
  simp [rawF, rawFRev]

private lemma rawF_mem_Icc {c d a b : List Bool → ℝ}
    (hc0 : c [] = 0) (hd0 : d [] = 1)
    (hca : ∀ σ, c σ ≤ a σ) (hab : ∀ σ, a σ < b σ) (hbd : ∀ σ, b σ ≤ d σ)
    (hcf : ∀ σ, c (σ ++ [false]) = 2 * c σ - a σ)
    (hdf : ∀ σ, d (σ ++ [false]) = b σ)
    (hct : ∀ σ, c (σ ++ [true]) = a σ)
    (hdt : ∀ σ, d (σ ++ [true]) = 2 * d σ - b σ)
    (σ : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (c σ) (d σ)) :
    rawF c d σ x ∈ Set.Icc (0 : ℝ) 1 := by
  induction σ using List.reverseRecOn generalizing x with
  | nil =>
    rw [rawF_nil]
    rwa [hc0, hd0] at hx
  | append_singleton σ bit ih =>
    cases bit with
    | false =>
      rw [rawF_snoc_false]
      have hx₁ : 2 * c σ - a σ ≤ x := hcf σ ▸ hx.1
      have hx₂ : x ≤ b σ := hdf σ ▸ hx.2
      have ha_d : a σ ≤ d σ := (hab σ).le.trans (hbd σ)
      have hb_d : b σ ≤ d σ := hbd σ
      split_ifs with hle
      · exact ih ⟨by linarith, by linarith⟩
      · exact ih ⟨by linarith, by linarith⟩
    | true =>
      rw [rawF_snoc_true]
      have hx₁ : a σ ≤ x := hct σ ▸ hx.1
      have hx₂ : x ≤ 2 * d σ - b σ := hdt σ ▸ hx.2
      have hc_a : c σ ≤ a σ := hca σ
      have hc_b : c σ ≤ b σ := (hca σ).trans (hab σ).le
      split_ifs with hle
      · exact ih ⟨by linarith, hle⟩
      · exact ih ⟨by linarith, by linarith⟩

section OfEndpoints

variable (c d a b : List Bool → ℝ)
  (hc_nil : c [] = 0) (hd_nil : d [] = 1)
  (hc_le_a : ∀ σ, c σ ≤ a σ) (ha_lt_b : ∀ σ, a σ < b σ) (hb_le_d : ∀ σ, b σ ≤ d σ)
  (hc_snoc_false : ∀ σ, c (σ ++ [false]) = 2 * c σ - a σ)
  (hd_snoc_false : ∀ σ, d (σ ++ [false]) = b σ)
  (hc_snoc_true : ∀ σ, c (σ ++ [true]) = a σ)
  (hd_snoc_true : ∀ σ, d (σ ++ [true]) = 2 * d σ - b σ)

/-- Construct the unique `BingTree` determined by endpoint functions `c`, `d` and clasp-point
functions `a`, `b` satisfying the root initial conditions, clasp ordering, and daughter endpoint
recurrences. -/
noncomputable def ofEndpoints : BingTree where
  c := c
  d := d
  a := a
  b := b
  f σ x := ⟨rawF c d σ x.1, rawF_mem_Icc hc_nil hd_nil hc_le_a ha_lt_b hb_le_d
    hc_snoc_false hd_snoc_false hc_snoc_true hd_snoc_true σ x.2⟩
  c_nil := hc_nil
  d_nil := hd_nil
  c_le_a := hc_le_a
  a_lt_b := ha_lt_b
  b_le_d := hb_le_d
  c_snoc_false := hc_snoc_false
  d_snoc_false := hd_snoc_false
  c_snoc_true := hc_snoc_true
  d_snoc_true := hd_snoc_true
  f_nil _ := rfl
  f_snoc_false_left σ x y hle hy := by
    change rawF c d (σ ++ [false]) (x : ℝ) = rawF c d σ (y : ℝ)
    simp only [rawF_snoc_false, hle, ↓reduceIte, hy]
  f_snoc_false_right σ x y hge hy := by
    change rawF c d (σ ++ [false]) (x : ℝ) = rawF c d σ (y : ℝ)
    rw [rawF_snoc_false, hy]
    split_ifs with hle
    · congr 1; linarith
    · rfl
  f_snoc_true_left σ x y hle hy := by
    change rawF c d (σ ++ [true]) (x : ℝ) = rawF c d σ (y : ℝ)
    simp only [rawF_snoc_true, hle, ↓reduceIte, hy]
  f_snoc_true_right σ x y hge hy := by
    change rawF c d (σ ++ [true]) (x : ℝ) = rawF c d σ (y : ℝ)
    rw [rawF_snoc_true, hy]
    split_ifs with hle
    · congr 1; linarith
    · rfl

@[simp]
theorem ofEndpoints_c :
    (ofEndpoints c d a b hc_nil hd_nil hc_le_a ha_lt_b hb_le_d
      hc_snoc_false hd_snoc_false hc_snoc_true hd_snoc_true).c = c := by rfl

@[simp]
theorem ofEndpoints_d :
    (ofEndpoints c d a b hc_nil hd_nil hc_le_a ha_lt_b hb_le_d
      hc_snoc_false hd_snoc_false hc_snoc_true hd_snoc_true).d = d := by rfl

@[simp]
theorem ofEndpoints_a :
    (ofEndpoints c d a b hc_nil hd_nil hc_le_a ha_lt_b hb_le_d
      hc_snoc_false hd_snoc_false hc_snoc_true hd_snoc_true).a = a := by rfl

@[simp]
theorem ofEndpoints_b :
    (ofEndpoints c d a b hc_nil hd_nil hc_le_a ha_lt_b hb_le_d
      hc_snoc_false hd_snoc_false hc_snoc_true hd_snoc_true).b = b := by rfl

end OfEndpoints

private noncomputable def fig6EndpointsRev : List Bool → ℝ × ℝ
  | [] => (0, 1)
  | false :: rev =>
      let p := fig6EndpointsRev rev
      (2 * p.1 - (p.1 + (p.2 - p.1) / 3), p.1 + 3 * (p.2 - p.1) / 4)
  | true :: rev =>
      let p := fig6EndpointsRev rev
      (p.1 + (p.2 - p.1) / 3, 2 * p.2 - (p.1 + 3 * (p.2 - p.1) / 4))

private lemma fig6EndpointsRev_lt : ∀ rev : List Bool,
    (fig6EndpointsRev rev).1 < (fig6EndpointsRev rev).2
  | [] => zero_lt_one
  | false :: rev => by
      have ih := fig6EndpointsRev_lt rev
      dsimp only [fig6EndpointsRev]
      linarith
  | true :: rev => by
      have ih := fig6EndpointsRev_lt rev
      dsimp only [fig6EndpointsRev]
      linarith

/-- Benchmark `BingTree` placing clasp points at relative positions `1 / 3` and `3 / 4` of every
domain interval `[c σ, d σ]`, so at the root `[]` the clasp points are `a [] = 1 / 3` and
`b [] = 3 / 4`. -/
noncomputable def exampleFig6 : BingTree :=
  let c : List Bool → ℝ := fun σ ↦ (fig6EndpointsRev σ.reverse).1
  let d : List Bool → ℝ := fun σ ↦ (fig6EndpointsRev σ.reverse).2
  let a : List Bool → ℝ := fun σ ↦ c σ + (d σ - c σ) / 3
  let b : List Bool → ℝ := fun σ ↦ c σ + 3 * (d σ - c σ) / 4
  ofEndpoints c d a b rfl rfl
    (fun σ ↦ by have := fig6EndpointsRev_lt σ.reverse; dsimp [c, d, a]; linarith)
    (fun σ ↦ by have := fig6EndpointsRev_lt σ.reverse; dsimp [c, d, a, b]; linarith)
    (fun σ ↦ by have := fig6EndpointsRev_lt σ.reverse; dsimp [c, d, b]; linarith)
    (fun σ ↦ by simp [c, d, a, fig6EndpointsRev])
    (fun σ ↦ by simp [c, d, b, fig6EndpointsRev])
    (fun σ ↦ by simp [c, d, a, fig6EndpointsRev])
    (fun σ ↦ by simp [c, d, b, fig6EndpointsRev])

/-- The benchmark tree `exampleFig6` has first-generation daughter domains `[-1 / 3, 3 / 4]` for
`[false]` and `[1 / 3, 5 / 4]` for `[true]`. -/
theorem exampleFig6_daughters :
    exampleFig6.c [false] = -1 / 3 ∧ exampleFig6.d [false] = 3 / 4 ∧
      exampleFig6.c [true] = 1 / 3 ∧ exampleFig6.d [true] = 5 / 4 := by
  have ha0 : exampleFig6.a [] = 1 / 3 := by
    change (0 : ℝ) + (1 - 0) / 3 = 1 / 3
    ring
  have hb0 : exampleFig6.b [] = 3 / 4 := by
    change (0 : ℝ) + 3 * (1 - 0) / 4 = 3 / 4
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := exampleFig6.c_snoc_false []
    rw [List.nil_append, exampleFig6.c_nil, ha0] at h
    linarith
  · have h := exampleFig6.d_snoc_false []
    rwa [List.nil_append, hb0] at h
  · have h := exampleFig6.c_snoc_true []
    rwa [List.nil_append, ha0] at h
  · have h := exampleFig6.d_snoc_true []
    rw [List.nil_append, exampleFig6.d_nil, hb0] at h
    linarith

/-! ### Shrinking criterion -/

/-- A `BingTree` shrinks if `Metric.diam (Set.range (T.f σ)) → 0` as the binary string length
`σ.length → ∞`. -/
def Shrinks (T : BingTree) : Prop :=
  Filter.Tendsto (fun σ : List Bool ↦ Metric.diam (Set.range (T.f σ)))
    (Filter.comap List.length Filter.atTop) (nhds 0)

/-- Definitional unfolding of `BingTree.Shrinks`. -/
theorem shrinks_def (T : BingTree) :
    T.Shrinks = Filter.Tendsto (fun σ : List Bool ↦ Metric.diam (Set.range (T.f σ)))
      (Filter.comap List.length Filter.atTop) (nhds 0) := by
  rfl

@[simp, grind =]
theorem shrinks_iff (T : BingTree) :
    T.Shrinks ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ σ : List Bool, N ≤ σ.length → Metric.diam (Set.range (T.f σ)) < ε := by
  rw [shrinks_def, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    rcases Filter.eventually_atTop.mp (Filter.eventually_comap.mp (h ε hε)) with ⟨N, hN⟩
    refine ⟨N, fun σ hlen ↦ ?_⟩
    have hd : dist (Metric.diam (Set.range (T.f σ))) 0 < ε := hN σ.length hlen σ rfl
    rwa [Real.dist_0_eq_abs, abs_of_nonneg Metric.diam_nonneg] at hd
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hn σ hlen ↦ ?_⟩)
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.diam_nonneg]
    exact hN σ (hlen ▸ hn)

/-! ### Lipschitz continuity, range monotonicity, `imageSet`, and Lebesgue length -/

/-- Every map `T.f σ` in a `BingTree` is `1`-Lipschitz. -/
theorem lipschitzWith_f (T : BingTree) (σ : List Bool) : LipschitzWith 1 (T.f σ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  rw [NNReal.coe_one, one_mul]
  change |(T.f σ x₁ : ℝ) - (T.f σ x₂ : ℝ)| ≤ |(x₁ : ℝ) - (x₂ : ℝ)|
  induction σ using List.reverseRecOn with
  | nil =>
    rw [T.f_nil x₁, T.f_nil x₂]
  | append_singleton σ bit ih =>
    cases bit with
    | false =>
      rw [f_snoc_false_eq_foldFalse, f_snoc_false_eq_foldFalse]
      refine (ih (foldFalse T σ x₁) (foldFalse T σ x₂)).trans ?_
      change |(|(x₁ : ℝ) - T.c σ| + T.c σ) - (|(x₂ : ℝ) - T.c σ| + T.c σ)| ≤
        |(x₁ : ℝ) - (x₂ : ℝ)|
      have hsub :
          (|(x₁ : ℝ) - T.c σ| + T.c σ) - (|(x₂ : ℝ) - T.c σ| + T.c σ) =
            |(x₁ : ℝ) - T.c σ| - |(x₂ : ℝ) - T.c σ| := by ring
      have hsub' : ((x₁ : ℝ) - T.c σ) - ((x₂ : ℝ) - T.c σ) = (x₁ : ℝ) - (x₂ : ℝ) := by ring
      rw [hsub, ← hsub']
      exact abs_abs_sub_abs_le_abs_sub ((x₁ : ℝ) - T.c σ) ((x₂ : ℝ) - T.c σ)
    | true =>
      rw [f_snoc_true_eq_foldTrue, f_snoc_true_eq_foldTrue]
      refine (ih (foldTrue T σ x₁) (foldTrue T σ x₂)).trans ?_
      change |(T.d σ - |(x₁ : ℝ) - T.d σ|) - (T.d σ - |(x₂ : ℝ) - T.d σ|)| ≤
        |(x₁ : ℝ) - (x₂ : ℝ)|
      have hsub :
          (T.d σ - |(x₁ : ℝ) - T.d σ|) - (T.d σ - |(x₂ : ℝ) - T.d σ|) =
            -((|(x₁ : ℝ) - T.d σ|) - (|(x₂ : ℝ) - T.d σ|)) := by ring
      have hsub' : ((x₁ : ℝ) - T.d σ) - ((x₂ : ℝ) - T.d σ) = (x₁ : ℝ) - (x₂ : ℝ) := by ring
      rw [hsub, abs_neg, ← hsub']
      exact abs_abs_sub_abs_le_abs_sub ((x₁ : ℝ) - T.d σ) ((x₂ : ℝ) - T.d σ)

/-- Every map `T.f σ` in a `BingTree` is continuous. -/
theorem continuous_f (T : BingTree) (σ : List Bool) : Continuous (T.f σ) :=
  (T.lipschitzWith_f σ).continuous

/-- Descendant maps in a `BingTree` have ranges contained in the ranges of their ancestors. -/
theorem range_subset_of_isPrefix (T : BingTree) {τ σ : List Bool} (h : τ <+: σ) :
    Set.range (T.f σ) ⊆ Set.range (T.f τ) := by
  rcases h with ⟨δ, rfl⟩
  induction δ using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
  | append_singleton δ bit ih =>
    rw [← List.append_assoc]
    refine Set.Subset.trans ?_ ih
    rintro _ ⟨x, rfl⟩
    cases bit with
    | false => exact ⟨foldFalse T (τ ++ δ) x, (f_snoc_false_eq_foldFalse T (τ ++ δ) x).symm⟩
    | true => exact ⟨foldTrue T (τ ++ δ) x, (f_snoc_true_eq_foldTrue T (τ ++ δ) x).symm⟩

/-- Range diameters in a `BingTree` are nonincreasing along prefix extensions `τ <+: σ`. -/
theorem diam_range_mono (T : BingTree) {τ σ : List Bool} (h : τ <+: σ) :
    Metric.diam (Set.range (T.f σ)) ≤ Metric.diam (Set.range (T.f τ)) := by
  have hbdd : Bornology.IsBounded (Set.range (T.f τ)) := by
    refine Metric.isBounded_iff.mpr ⟨1, fun y₁ _ y₂ _ ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [y₁.2.1, y₂.2.2], by linarith [y₁.2.2, y₂.2.1]⟩
  exact Metric.diam_mono (T.range_subset_of_isPrefix h) hbdd

/-- Real-valued image `(T.f σ) '' (S ∩ [c σ, d σ]) ⊆ [0, 1]` of `S : Set ℝ` under `T.f σ`. -/
def imageSet (T : BingTree) (σ : List Bool) (S : Set ℝ) : Set ℝ :=
  (fun x : Set.Icc (T.c σ) (T.d σ) ↦ (T.f σ x : ℝ)) '' {x | (x : ℝ) ∈ S}

/-- Definitional unfolding of `BingTree.imageSet`. -/
theorem imageSet_def (T : BingTree) (σ : List Bool) (S : Set ℝ) :
    T.imageSet σ S =
      (fun x : Set.Icc (T.c σ) (T.d σ) ↦ (T.f σ x : ℝ)) '' {x | (x : ℝ) ∈ S} := by
  rfl

@[simp, grind =]
theorem mem_imageSet_iff (T : BingTree) (σ : List Bool) (S : Set ℝ) (y : ℝ) :
    y ∈ T.imageSet σ S ↔ ∃ x : Set.Icc (T.c σ) (T.d σ), (x : ℝ) ∈ S ∧ (T.f σ x : ℝ) = y := by
  rfl

@[simp]
theorem imageSet_empty (T : BingTree) (σ : List Bool) : T.imageSet σ ∅ = ∅ := by
  simp [imageSet]

/-- Every `imageSet` of `T.f σ` is contained in `[0, 1]`. -/
theorem imageSet_subset_Icc (T : BingTree) (σ : List Bool) (S : Set ℝ) :
    T.imageSet σ S ⊆ Set.Icc 0 1 := by
  rintro _ ⟨x, -, rfl⟩
  exact (T.f σ x).2

/-- `BingTree.imageSet` is monotone with respect to subset inclusion. -/
theorem imageSet_mono (T : BingTree) (σ : List Bool) {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂) :
    T.imageSet σ S₁ ⊆ T.imageSet σ S₂ := by
  exact Set.image_mono fun _ hx ↦ h hx

@[simp]
theorem imageSet_union (T : BingTree) (σ : List Bool) (S₁ S₂ : Set ℝ) :
    T.imageSet σ (S₁ ∪ S₂) = T.imageSet σ S₁ ∪ T.imageSet σ S₂ := by
  ext y
  simp only [mem_imageSet_iff, Set.mem_union, or_and_right, exists_or]

@[simp]
theorem imageSet_inter_domain (T : BingTree) (σ : List Bool) (S : Set ℝ) :
    T.imageSet σ (S ∩ Set.Icc (T.c σ) (T.d σ)) = T.imageSet σ S := by
  ext y
  simp only [mem_imageSet_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨x, ⟨hx, _⟩, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, ⟨hx, x.2⟩, hy⟩⟩

private lemma coe_image_range_eq_imageSet_domain (T : BingTree) (σ : List Bool) :
    (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) '' Set.range (T.f σ) =
      T.imageSet σ (Set.Icc (T.c σ) (T.d σ)) := by
  ext y
  simp only [Set.mem_image, Set.mem_range, mem_imageSet_iff]
  exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, x.2, hy⟩, fun ⟨x, _, hy⟩ ↦ ⟨T.f σ x, ⟨x, rfl⟩, hy⟩⟩

private lemma volume_imageSet_ne_top (T : BingTree) (σ : List Bool) (S : Set ℝ) :
    MeasureTheory.volume (T.imageSet σ S) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono (T.imageSet_subset_Icc σ S))
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- The metric diameter of `Set.range (T.f σ)` equals the real Lebesgue measure of the full-domain
image `T.imageSet σ (Set.Icc (T.c σ) (T.d σ))`. -/
theorem diam_range_eq_volume_real_imageSet (T : BingTree) (σ : List Bool) :
    Metric.diam (Set.range (T.f σ)) =
      MeasureTheory.volume.real (T.imageSet σ (Set.Icc (T.c σ) (T.d σ))) := by
  let K : Set ℝ := T.imageSet σ (Set.Icc (T.c σ) (T.d σ))
  have hK_univ : K = (fun x : Set.Icc (T.c σ) (T.d σ) ↦ (T.f σ x : ℝ)) '' Set.univ := by
    ext y
    simp only [K, mem_imageSet_iff, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨x, _, hy⟩ ↦ ⟨x, hy⟩, fun ⟨x, hy⟩ ↦ ⟨x, x.2, hy⟩⟩
  have hcont : Continuous (fun x : Set.Icc (T.c σ) (T.d σ) ↦ (T.f σ x : ℝ)) :=
    continuous_subtype_val.comp (T.continuous_f σ)
  have hKne : K.Nonempty := by
    rcases T.nonempty_Icc_domain σ with ⟨x₀, hx₀⟩
    exact ⟨(T.f σ ⟨x₀, hx₀⟩ : ℝ), ⟨x₀, hx₀⟩, hx₀, rfl⟩
  have hKcomp : IsCompact K := by
    have : CompactSpace (Set.Icc (T.c σ) (T.d σ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [hK_univ]
    exact isCompact_univ.image hcont
  have hKconn : IsPreconnected K := by
    have hsub : IsPreconnected (Set.univ : Set (Set.Icc (T.c σ) (T.d σ))) := by
      have : PreconnectedSpace (Set.Icc (T.c σ) (T.d σ)) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      exact isPreconnected_univ
    rw [hK_univ]
    exact hsub.image _ hcont.continuousOn
  have hsInf_mem : sInf K ∈ K := hKcomp.sInf_mem hKne
  have hsSup_mem : sSup K ∈ K := hKcomp.sSup_mem hKne
  have hK_eq_Icc : K = Set.Icc (sInf K) (sSup K) :=
    Set.Subset.antisymm
      (fun y hy ↦ ⟨csInf_le hKcomp.bddBelow hy, le_csSup hKcomp.bddAbove hy⟩)
      (hKconn.Icc_subset hsInf_mem hsSup_mem)
  have hle : sInf K ≤ sSup K := csInf_le hKcomp.bddBelow hsSup_mem
  have hdiam_Icc : Metric.diam (Set.Icc (sInf K) (sSup K)) = sSup K - sInf K := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hle) fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
    · have hdist : sSup K - sInf K = dist (sSup K) (sInf K) := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hdist]
      exact Metric.dist_le_diam_of_mem (Metric.isBounded_Icc _ _) ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
  rw [← isometry_subtype_coe.diam_image, coe_image_range_eq_imageSet_domain]
  change Metric.diam K = MeasureTheory.volume.real K
  rw [hK_eq_Icc, hdiam_Icc, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hle)]

/-- The metric diameter of `Set.range (T.f σ)` is bounded above by the real Lebesgue measure of
`T.imageSet σ (Set.Icc (T.c σ) (T.d σ))`. -/
theorem diam_range_le_volume_real_imageSet (T : BingTree) (σ : List Bool) :
    Metric.diam (Set.range (T.f σ)) ≤
      MeasureTheory.volume.real (T.imageSet σ (Set.Icc (T.c σ) (T.d σ))) :=
  (T.diam_range_eq_volume_real_imageSet σ).le

/-- Finite subadditivity of real Lebesgue measure on `BingTree.imageSet` unions. -/
theorem volume_real_imageSet_union_le (T : BingTree) (σ : List Bool) (S₁ S₂ : Set ℝ) :
    MeasureTheory.volume.real (T.imageSet σ (S₁ ∪ S₂)) ≤
      MeasureTheory.volume.real (T.imageSet σ S₁) +
        MeasureTheory.volume.real (T.imageSet σ S₂) := by
  rw [imageSet_union]
  exact MeasureTheory.measureReal_union_le (T.imageSet σ S₁) (T.imageSet σ S₂)

/-- Monotonicity of real Lebesgue measure on `BingTree.imageSet` with respect to subset
inclusion. -/
theorem volume_real_imageSet_mono (T : BingTree) (σ : List Bool) {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂) :
    MeasureTheory.volume.real (T.imageSet σ S₁) ≤ MeasureTheory.volume.real (T.imageSet σ S₂) :=
  MeasureTheory.measureReal_mono (T.imageSet_mono σ h) (volume_imageSet_ne_top T σ S₂)

/-- The real Lebesgue measure of the image of any closed interval `Set.Icc u v` under `T.f σ` is at
most `max 0 (v - u)`. -/
theorem volume_real_imageSet_Icc_le (T : BingTree) (σ : List Bool) (u v : ℝ) :
    MeasureTheory.volume.real (T.imageSet σ (Set.Icc u v)) ≤ max 0 (v - u) := by
  let K : Set ℝ := T.imageSet σ (Set.Icc u v)
  rcases K.eq_empty_or_nonempty with hK | hKne
  · change T.imageSet σ (Set.Icc u v) = ∅ at hK
    rw [hK, MeasureTheory.measureReal_empty]
    exact le_max_left 0 (v - u)
  · have : CompactSpace (Set.Icc (T.c σ) (T.d σ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hclosed : IsClosed {x : Set.Icc (T.c σ) (T.d σ) | (x : ℝ) ∈ Set.Icc u v} :=
      isClosed_Icc.preimage continuous_subtype_val
    have hKcomp : IsCompact K :=
      hclosed.isCompact.image (continuous_subtype_val.comp (T.continuous_f σ))
    rcases hKcomp.sInf_mem hKne with ⟨x₁, hx₁, hx₁_eq⟩
    rcases hKcomp.sSup_mem hKne with ⟨x₂, hx₂, hx₂_eq⟩
    dsimp only at hx₁_eq hx₂_eq
    have hsub : K ⊆ Set.Icc (sInf K) (sSup K) :=
      fun y hy ↦ ⟨csInf_le hKcomp.bddBelow hy, le_csSup hKcomp.bddAbove hy⟩
    have hvol_le : MeasureTheory.volume.real K ≤
        MeasureTheory.volume.real (Set.Icc (sInf K) (sSup K)) := by
      refine MeasureTheory.measureReal_mono hsub ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hlip : |(T.f σ x₂ : ℝ) - (T.f σ x₁ : ℝ)| ≤ |(x₂ : ℝ) - (x₁ : ℝ)| := by
      have h := (T.lipschitzWith_f σ).dist_le_mul x₂ x₁
      simpa [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using h
    have hx_diff : |(x₂ : ℝ) - (x₁ : ℝ)| ≤ v - u := by
      rw [abs_le]
      exact ⟨by linarith [hx₂.1, hx₁.2], by linarith [hx₂.2, hx₁.1]⟩
    have hbound : sSup K - sInf K ≤ v - u := by
      calc
        sSup K - sInf K = (T.f σ x₂ : ℝ) - (T.f σ x₁ : ℝ) := by rw [← hx₂_eq, ← hx₁_eq]
        _ ≤ |(T.f σ x₂ : ℝ) - (T.f σ x₁ : ℝ)| := le_abs_self _
        _ ≤ |(x₂ : ℝ) - (x₁ : ℝ)| := hlip
        _ ≤ v - u := hx_diff
    rw [Real.volume_real_Icc, max_comm] at hvol_le
    exact hvol_le.trans (max_le_max le_rfl hbound)

/-! ### Ancestor intervals, clasp extrema, and retrace-wiggle bounds -/

/-- Closed prefix interval `{μ | τ <+: μ ∧ μ <+: τ'}` of binary strings between `τ` and `τ'`. -/
def ancestorsIcc (τ τ' : List Bool) : Set (List Bool) :=
  {μ | τ <+: μ ∧ μ <+: τ'}

/-- Definitional unfolding of `BingTree.ancestorsIcc`. -/
theorem ancestorsIcc_def (τ τ' : List Bool) :
    ancestorsIcc τ τ' = {μ | τ <+: μ ∧ μ <+: τ'} := by
  rfl

/-- Half-open prefix interval `{μ | τ <+: μ ∧ μ <+: τ' ∧ μ ≠ τ'}` of strict ancestors of `τ'`
extending `τ`. -/
def ancestorsIco (τ τ' : List Bool) : Set (List Bool) :=
  {μ | τ <+: μ ∧ μ <+: τ' ∧ μ ≠ τ'}

/-- Definitional unfolding of `BingTree.ancestorsIco`. -/
theorem ancestorsIco_def (τ τ' : List Bool) :
    ancestorsIco τ τ' = {μ | τ <+: μ ∧ μ <+: τ' ∧ μ ≠ τ'} := by
  rfl

/-- Maximum left clasp point `max {a μ | τ <+: μ ∧ μ <+: τ'}` along `ancestorsIcc τ τ'`. -/
noncomputable def maxLeftClasp (T : BingTree) (τ τ' : List Bool) : ℝ :=
  sSup (T.a '' ancestorsIcc τ τ')

/-- Definitional unfolding of `BingTree.maxLeftClasp`. -/
theorem maxLeftClasp_def (T : BingTree) (τ τ' : List Bool) :
    T.maxLeftClasp τ τ' = sSup (T.a '' ancestorsIcc τ τ') := by
  rfl

/-- Minimum right clasp point `min {b μ | τ <+: μ ∧ μ <+: τ'}` along `ancestorsIcc τ τ'`. -/
noncomputable def minRightClasp (T : BingTree) (τ τ' : List Bool) : ℝ :=
  sInf (T.b '' ancestorsIcc τ τ')

/-- Definitional unfolding of `BingTree.minRightClasp`. -/
theorem minRightClasp_def (T : BingTree) (τ τ' : List Bool) :
    T.minRightClasp τ τ' = sInf (T.b '' ancestorsIcc τ τ') := by
  rfl

/-- Maximum left clasp point `max {a μ | τ <+: μ ∧ μ <+: τ' ∧ μ ≠ τ'}` along strict ancestors in
`ancestorsIco τ τ'`. -/
noncomputable def maxLeftClaspStrict (T : BingTree) (τ τ' : List Bool) : ℝ :=
  sSup (T.a '' ancestorsIco τ τ')

/-- Definitional unfolding of `BingTree.maxLeftClaspStrict`. -/
theorem maxLeftClaspStrict_def (T : BingTree) (τ τ' : List Bool) :
    T.maxLeftClaspStrict τ τ' = sSup (T.a '' ancestorsIco τ τ') := by
  rfl

/-- Minimum right clasp point `min {b μ | τ <+: μ ∧ μ <+: τ' ∧ μ ≠ τ'}` along strict ancestors in
`ancestorsIco τ τ'`. -/
noncomputable def minRightClaspStrict (T : BingTree) (τ τ' : List Bool) : ℝ :=
  sInf (T.b '' ancestorsIco τ τ')

/-- Definitional unfolding of `BingTree.minRightClaspStrict`. -/
theorem minRightClaspStrict_def (T : BingTree) (τ τ' : List Bool) :
    T.minRightClaspStrict τ τ' = sInf (T.b '' ancestorsIco τ τ') := by
  rfl

@[simp, grind =]
theorem mem_ancestorsIcc_iff {τ τ' μ : List Bool} :
    μ ∈ ancestorsIcc τ τ' ↔ τ <+: μ ∧ μ <+: τ' := by
  rfl

@[simp, grind =]
theorem mem_ancestorsIco_iff {τ τ' μ : List Bool} :
    μ ∈ ancestorsIco τ τ' ↔ τ <+: μ ∧ μ <+: τ' ∧ μ ≠ τ' := by
  rfl

private lemma isPrefix_of_isPrefix_snoc_of_ne {μ ν : List Bool} {bit : Bool}
    (h : μ <+: ν ++ [bit]) (hne : μ ≠ ν ++ [bit]) : μ <+: ν := by
  rcases h with ⟨δ, hδ⟩
  induction δ using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hδ
    exact absurd hδ hne
  | append_singleton δ bit' _ =>
    rw [← List.append_assoc] at hδ
    exact ⟨δ, List.append_inj_left' hδ rfl⟩

private lemma ne_snoc_of_isPrefix {μ σ : List Bool} (h : μ <+: σ) (bit : Bool) :
    μ ≠ σ ++ [bit] := by
  intro heq
  have hlen := h.length_le
  rw [heq, List.length_append, List.length_singleton] at hlen
  omega

@[simp]
theorem ancestorsIco_snoc (τ σ : List Bool) (bit : Bool) :
    ancestorsIco τ (σ ++ [bit]) = ancestorsIcc τ σ := by
  ext μ
  simp only [mem_ancestorsIco_iff, mem_ancestorsIcc_iff]
  exact ⟨fun ⟨hτ, hμ, hne⟩ ↦ ⟨hτ, isPrefix_of_isPrefix_snoc_of_ne hμ hne⟩,
    fun ⟨hτ, hμ⟩ ↦ ⟨hτ, hμ.trans ⟨[bit], rfl⟩, ne_snoc_of_isPrefix hμ bit⟩⟩

/-- The set `ancestorsIcc τ τ'` of prefixes between `τ` and `τ'` is finite. -/
theorem finite_ancestorsIcc (τ τ' : List Bool) : (ancestorsIcc τ τ').Finite := by
  refine ((Finset.range (τ'.length + 1)).finite_toSet.image fun k ↦ τ'.take k).subset ?_
  rintro μ ⟨-, hμ⟩
  refine ⟨μ.length, ?_, ?_⟩
  · simp only [Finset.coe_range, Set.mem_Iio]
    have hlen := hμ.length_le
    omega
  · rcases hμ with ⟨δ, rfl⟩
    exact List.take_left

/-- The set `ancestorsIco τ τ'` of strict prefixes between `τ` and `τ'` is finite. -/
theorem finite_ancestorsIco (τ τ' : List Bool) : (ancestorsIco τ τ').Finite := by
  exact (finite_ancestorsIcc τ τ').subset fun _ h ↦ ⟨h.1, h.2.1⟩

/-- If `τ <+: τ'`, then `ancestorsIcc τ τ'` is nonempty. -/
theorem nonempty_ancestorsIcc {τ τ' : List Bool} (h : τ <+: τ') :
    (ancestorsIcc τ τ').Nonempty := by
  exact ⟨τ, List.prefix_rfl, h⟩

/-- If `τ <+: τ'` and `τ ≠ τ'`, then `ancestorsIco τ τ'` is nonempty. -/
theorem nonempty_ancestorsIco {τ τ' : List Bool} (h : τ <+: τ') (hne : τ ≠ τ') :
    (ancestorsIco τ τ').Nonempty := by
  exact ⟨τ, List.prefix_rfl, h, hne⟩

/-- For a proper descendant `τ'` of `τ`, the root `τ` belongs to `ancestorsIco τ τ'` and its clasps
bound `maxLeftClaspStrict` below and `minRightClaspStrict` above. -/
theorem tau_mem_ancestorsIco (T : BingTree) {τ τ' : List Bool}
    (h : τ <+: τ') (hne : τ ≠ τ') :
    T.a τ ≤ T.maxLeftClaspStrict τ τ' ∧ T.minRightClaspStrict τ τ' ≤ T.b τ := by
  have hmem : τ ∈ ancestorsIco τ τ' := ⟨List.prefix_rfl, h, hne⟩
  exact ⟨le_csSup ((finite_ancestorsIco τ τ').image T.a).bddAbove (Set.mem_image_of_mem T.a hmem),
    csInf_le ((finite_ancestorsIco τ τ').image T.b).bddBelow (Set.mem_image_of_mem T.b hmem)⟩

/-- Left folding inclusion along a prefix chain: if `a μ ≤ Y` for all strict ancestors `μ` of `ν`
extending `τ`, then `f ν '' [c ν, Y] ⊆ f τ '' [c τ, Y]`. -/
private lemma imageSet_Icc_left_subset_of_isPrefix (T : BingTree) {τ ν : List Bool}
    (h : τ <+: ν) {Y : ℝ} (hY : ∀ μ, τ <+: μ → μ <+: ν → μ ≠ ν → T.a μ ≤ Y) :
    T.imageSet ν (Set.Icc (T.c ν) Y) ⊆ T.imageSet τ (Set.Icc (T.c τ) Y) := by
  induction ν using List.reverseRecOn with
  | nil =>
    rcases List.prefix_nil.mp h with rfl
    exact Set.Subset.rfl
  | append_singleton σ bit ih =>
    by_cases hτσ : τ = σ ++ [bit]
    · subst hτσ; exact Set.Subset.rfl
    · have hτ : τ <+: σ := isPrefix_of_isPrefix_snoc_of_ne h hτσ
      have haσ : T.a σ ≤ Y := hY σ hτ ⟨[bit], rfl⟩ (ne_snoc_of_isPrefix List.prefix_rfl bit)
      refine Set.Subset.trans ?_
        (ih hτ fun μ hτμ hμσ _ ↦ hY μ hτμ (hμσ.trans ⟨[bit], rfl⟩) (ne_snoc_of_isPrefix hμσ bit))
      rintro y ⟨x, hxY, rfl⟩
      cases bit with
      | false =>
        refine ⟨foldFalse T σ x, ⟨(foldFalse T σ x).2.1, ?_⟩,
          (congrArg Subtype.val (f_snoc_false_eq_foldFalse T σ x)).symm⟩
        change |(x : ℝ) - T.c σ| + T.c σ ≤ Y
        have hx₁ : 2 * T.c σ - T.a σ ≤ (x : ℝ) := T.c_snoc_false σ ▸ x.2.1
        rcases le_total (x : ℝ) (T.c σ) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hxY.2]
      | true =>
        refine ⟨foldTrue T σ x, ⟨(foldTrue T σ x).2.1, ?_⟩,
          (congrArg Subtype.val (f_snoc_true_eq_foldTrue T σ x)).symm⟩
        change T.d σ - |(x : ℝ) - T.d σ| ≤ Y
        rcases le_total (x : ℝ) (T.d σ) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hxY.2]
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hxY.2]

/-- Right folding inclusion along a prefix chain: if `Z ≤ b μ` for all strict ancestors `μ` of `ν`
extending `τ`, then `f ν '' [Z, d ν] ⊆ f τ '' [Z, d τ]`. -/
private lemma imageSet_Icc_right_subset_of_isPrefix (T : BingTree) {τ ν : List Bool}
    (h : τ <+: ν) {Z : ℝ} (hZ : ∀ μ, τ <+: μ → μ <+: ν → μ ≠ ν → Z ≤ T.b μ) :
    T.imageSet ν (Set.Icc Z (T.d ν)) ⊆ T.imageSet τ (Set.Icc Z (T.d τ)) := by
  induction ν using List.reverseRecOn with
  | nil =>
    rcases List.prefix_nil.mp h with rfl
    exact Set.Subset.rfl
  | append_singleton σ bit ih =>
    by_cases hτσ : τ = σ ++ [bit]
    · subst hτσ; exact Set.Subset.rfl
    · have hτ : τ <+: σ := isPrefix_of_isPrefix_snoc_of_ne h hτσ
      have hbσ : Z ≤ T.b σ := hZ σ hτ ⟨[bit], rfl⟩ (ne_snoc_of_isPrefix List.prefix_rfl bit)
      refine Set.Subset.trans ?_
        (ih hτ fun μ hτμ hμσ _ ↦ hZ μ hτμ (hμσ.trans ⟨[bit], rfl⟩) (ne_snoc_of_isPrefix hμσ bit))
      rintro y ⟨x, hxZ, rfl⟩
      cases bit with
      | false =>
        refine ⟨foldFalse T σ x, ⟨?_, (foldFalse T σ x).2.2⟩,
          (congrArg Subtype.val (f_snoc_false_eq_foldFalse T σ x)).symm⟩
        change Z ≤ |(x : ℝ) - T.c σ| + T.c σ
        rcases le_total (x : ℝ) (T.c σ) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hxZ.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hxZ.1]
      | true =>
        refine ⟨foldTrue T σ x, ⟨?_, (foldTrue T σ x).2.2⟩,
          (congrArg Subtype.val (f_snoc_true_eq_foldTrue T σ x)).symm⟩
        change Z ≤ T.d σ - |(x : ℝ) - T.d σ|
        have hx₂ : (x : ℝ) ≤ 2 * T.d σ - T.b σ := T.d_snoc_true σ ▸ x.2.2
        rcases le_total (x : ℝ) (T.d σ) with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hxZ.1]
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

/-- Middle domain containment and pointwise retrace agreement along a prefix chain. -/
private lemma retrace_agree_of_isPrefix (T : BingTree) {τ ν : List Bool} (h : τ <+: ν)
    {M Z : ℝ} (hcτ : T.c τ ≤ M) (hdτ : Z ≤ T.d τ)
    (hMZ : ∀ μ, τ <+: μ → μ <+: ν → μ ≠ ν → T.a μ ≤ M ∧ Z ≤ T.b μ) :
    T.c ν ≤ M ∧ Z ≤ T.d ν ∧
      ∀ (x : Set.Icc (T.c τ) (T.d τ)) (x' : Set.Icc (T.c ν) (T.d ν)),
        (x : ℝ) ∈ Set.Icc M Z → (x' : ℝ) = (x : ℝ) → T.f ν x' = T.f τ x := by
  induction ν using List.reverseRecOn with
  | nil =>
    rcases List.prefix_nil.mp h with rfl
    exact ⟨hcτ, hdτ, fun x x' _ hxx' ↦ congrArg (T.f []) (Subtype.ext hxx')⟩
  | append_singleton σ bit ih =>
    by_cases hτσ : τ = σ ++ [bit]
    · subst hτσ
      exact ⟨hcτ, hdτ, fun x x' _ hxx' ↦ congrArg (T.f _) (Subtype.ext hxx')⟩
    · have hτ : τ <+: σ := isPrefix_of_isPrefix_snoc_of_ne h hτσ
      obtain ⟨haσ, hbσ⟩ := hMZ σ hτ ⟨[bit], rfl⟩ (ne_snoc_of_isPrefix List.prefix_rfl bit)
      obtain ⟨hcσ, hdσ, hag⟩ := ih hτ fun μ hτμ hμσ _ ↦
        hMZ μ hτμ (hμσ.trans ⟨[bit], rfl⟩) (ne_snoc_of_isPrefix hμσ bit)
      cases bit with
      | false =>
        refine ⟨by rw [T.c_snoc_false]; linarith [T.c_le_a σ],
          by rw [T.d_snoc_false]; exact hbσ, fun x x' hx hxx' ↦ ?_⟩
        let y : Set.Icc (T.c σ) (T.d σ) := ⟨(x : ℝ), hcσ.trans hx.1, hx.2.trans hdσ⟩
        have hf : (T.f (σ ++ [false]) x' : ℝ) = (T.f σ y : ℝ) :=
          T.f_snoc_false_right σ x' y (by rw [hxx']; exact hcσ.trans hx.1) hxx'.symm
        exact (Subtype.ext hf).trans (hag x y hx rfl)
      | true =>
        refine ⟨by rw [T.c_snoc_true]; exact haσ,
          by rw [T.d_snoc_true]; linarith [T.b_le_d σ], fun x x' hx hxx' ↦ ?_⟩
        let y : Set.Icc (T.c σ) (T.d σ) := ⟨(x : ℝ), hcσ.trans hx.1, hx.2.trans hdσ⟩
        have hf : (T.f (σ ++ [true]) x' : ℝ) = (T.f σ y : ℝ) :=
          T.f_snoc_true_left σ x' y (by rw [hxx']; exact hx.2.trans hdσ) hxx'.symm
        exact (Subtype.ext hf).trans (hag x y hx rfl)

private lemma retrace_and_wiggle_bounds_aux (T : BingTree) {τ τ' : List Bool}
    (h : τ <+: τ') {A : Set (List Bool)} (hfin : A.Finite) (hneA : A.Nonempty)
    (hτA : τ ∈ A) (hIco : ancestorsIco τ τ' ⊆ A) (hA_sub : A ⊆ ancestorsIcc τ τ') :
    let M := sSup (T.a '' A)
    let m := sInf (T.b '' A)
    (Set.Icc M m ⊆ Set.Icc (T.c τ) (T.d τ) ∧
      Set.Icc M m ⊆ Set.Icc (T.c τ') (T.d τ') ∧
      ∀ (x : Set.Icc (T.c τ) (T.d τ)) (x' : Set.Icc (T.c τ') (T.d τ')),
        (x : ℝ) ∈ Set.Icc M m → (x' : ℝ) = (x : ℝ) → T.f τ' x' = T.f τ x) ∧
    MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') M)) ≤
      sSup ((fun μ ↦ |T.a μ - T.c μ|) '' A) ∧
    MeasureTheory.volume.real (T.imageSet τ' (Set.Icc m (T.d τ'))) ≤
      sSup ((fun μ ↦ |T.d μ - T.b μ|) '' A) := by
  intro M m
  have ha_le : ∀ μ ∈ A, T.a μ ≤ M :=
    fun μ hμ ↦ le_csSup (hfin.image T.a).bddAbove (Set.mem_image_of_mem T.a hμ)
  have hb_ge : ∀ μ ∈ A, m ≤ T.b μ :=
    fun μ hμ ↦ csInf_le (hfin.image T.b).bddBelow (Set.mem_image_of_mem T.b hμ)
  have hcτ : T.c τ ≤ M := (T.c_le_a τ).trans (ha_le τ hτA)
  have hdτ : m ≤ T.d τ := (hb_ge τ hτA).trans (T.b_le_d τ)
  obtain ⟨hcτ', hdτ', hag⟩ := retrace_agree_of_isPrefix T h hcτ hdτ
    (fun μ hτμ hμτ' hμne ↦ ⟨ha_le μ (hIco ⟨hτμ, hμτ', hμne⟩), hb_ge μ (hIco ⟨hτμ, hμτ', hμne⟩)⟩)
  refine ⟨⟨Set.Icc_subset_Icc hcτ hdτ, Set.Icc_subset_Icc hcτ' hdτ', hag⟩, ?_, ?_⟩
  · rcases (hfin.image T.a).isCompact.sSup_mem (hneA.image T.a) with ⟨ρ, hρ, hρ_eq⟩
    have hρ_icc : ρ ∈ ancestorsIcc τ τ' := hA_sub hρ
    have hsub : T.imageSet τ' (Set.Icc (T.c τ') M) ⊆ T.imageSet ρ (Set.Icc (T.c ρ) (T.a ρ)) := by
      change T.imageSet τ' (Set.Icc (T.c τ') (sSup (T.a '' A))) ⊆ _
      rw [← hρ_eq]
      exact imageSet_Icc_left_subset_of_isPrefix T hρ_icc.2 fun μ hρμ hμτ' hμne ↦ by
        rw [hρ_eq]
        exact ha_le μ (hIco ⟨hρ_icc.1.trans hρμ, hμτ', hμne⟩)
    have hnonneg : 0 ≤ T.a ρ - T.c ρ := sub_nonneg.mpr (T.c_le_a ρ)
    calc
      MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') M))
        ≤ MeasureTheory.volume.real (T.imageSet ρ (Set.Icc (T.c ρ) (T.a ρ))) :=
          MeasureTheory.measureReal_mono hsub (volume_imageSet_ne_top T ρ _)
      _ ≤ max 0 (T.a ρ - T.c ρ) := T.volume_real_imageSet_Icc_le ρ (T.c ρ) (T.a ρ)
      _ = |T.a ρ - T.c ρ| := by rw [max_eq_right hnonneg, abs_of_nonneg hnonneg]
      _ ≤ sSup ((fun μ ↦ |T.a μ - T.c μ|) '' A) :=
          le_csSup (hfin.image fun μ ↦ |T.a μ - T.c μ|).bddAbove (Set.mem_image_of_mem _ hρ)
  · rcases (hfin.image T.b).isCompact.sInf_mem (hneA.image T.b) with ⟨ρ, hρ, hρ_eq⟩
    have hρ_icc : ρ ∈ ancestorsIcc τ τ' := hA_sub hρ
    have hsub : T.imageSet τ' (Set.Icc m (T.d τ')) ⊆ T.imageSet ρ (Set.Icc (T.b ρ) (T.d ρ)) := by
      change T.imageSet τ' (Set.Icc (sInf (T.b '' A)) (T.d τ')) ⊆ _
      rw [← hρ_eq]
      exact imageSet_Icc_right_subset_of_isPrefix T hρ_icc.2 fun μ hρμ hμτ' hμne ↦ by
        rw [hρ_eq]
        exact hb_ge μ (hIco ⟨hρ_icc.1.trans hρμ, hμτ', hμne⟩)
    have hnonneg : 0 ≤ T.d ρ - T.b ρ := sub_nonneg.mpr (T.b_le_d ρ)
    calc
      MeasureTheory.volume.real (T.imageSet τ' (Set.Icc m (T.d τ')))
        ≤ MeasureTheory.volume.real (T.imageSet ρ (Set.Icc (T.b ρ) (T.d ρ))) :=
          MeasureTheory.measureReal_mono hsub (volume_imageSet_ne_top T ρ _)
      _ ≤ max 0 (T.d ρ - T.b ρ) := T.volume_real_imageSet_Icc_le ρ (T.b ρ) (T.d ρ)
      _ = |T.d ρ - T.b ρ| := by rw [max_eq_right hnonneg, abs_of_nonneg hnonneg]
      _ ≤ sSup ((fun μ ↦ |T.d μ - T.b μ|) '' A) :=
          le_csSup (hfin.image fun μ ↦ |T.d μ - T.b μ|).bddAbove (Set.mem_image_of_mem _ hρ)

/-- If `τ <+: τ'` in a `BingTree`, then `f τ'` agrees with `f τ` on the retrace interval
`[maxLeftClasp τ τ', minRightClasp τ τ']` (which lies inside the domains of both `f τ` and `f τ'`),
while the real Lebesgue measures of `f τ' '' [c τ', maxLeftClasp τ τ']` and
`f τ' '' [minRightClasp τ τ', d τ']` are bounded by the maximum left and right clasp displacements
along `ancestorsIcc τ τ'`. -/
theorem retrace_and_wiggle_bounds (T : BingTree) {τ τ' : List Bool} (h : τ <+: τ') :
    (Set.Icc (T.maxLeftClasp τ τ') (T.minRightClasp τ τ') ⊆ Set.Icc (T.c τ) (T.d τ) ∧
      Set.Icc (T.maxLeftClasp τ τ') (T.minRightClasp τ τ') ⊆ Set.Icc (T.c τ') (T.d τ') ∧
      ∀ (x : Set.Icc (T.c τ) (T.d τ)) (x' : Set.Icc (T.c τ') (T.d τ')),
        (x : ℝ) ∈ Set.Icc (T.maxLeftClasp τ τ') (T.minRightClasp τ τ') →
        (x' : ℝ) = (x : ℝ) → T.f τ' x' = T.f τ x) ∧
    MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') (T.maxLeftClasp τ τ'))) ≤
      sSup ((fun μ ↦ |T.a μ - T.c μ|) '' ancestorsIcc τ τ') ∧
    MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.minRightClasp τ τ') (T.d τ'))) ≤
      sSup ((fun μ ↦ |T.d μ - T.b μ|) '' ancestorsIcc τ τ') := by
  exact retrace_and_wiggle_bounds_aux T h (finite_ancestorsIcc τ τ') (nonempty_ancestorsIcc h)
    ⟨List.prefix_rfl, h⟩ (fun _ hμ ↦ ⟨hμ.1, hμ.2.1⟩) Set.Subset.rfl

/-- Strict-ancestor retrace and wiggle bounds: for a proper descendant `τ'` of `τ` (`τ <+: τ'` and
`τ ≠ τ'`), `f τ'` agrees with `f τ` on `[maxLeftClaspStrict τ τ', minRightClaspStrict τ τ']`, while
the real Lebesgue measures of `f τ' '' [c τ', maxLeftClaspStrict τ τ']` and
`f τ' '' [minRightClaspStrict τ τ', d τ']` are bounded by the maximum clasp displacements over
`ancestorsIco τ τ'`. -/
theorem strict_retrace_and_wiggle_bounds (T : BingTree) {τ τ' : List Bool}
    (h : τ <+: τ') (hne : τ ≠ τ') :
    (Set.Icc (T.maxLeftClaspStrict τ τ') (T.minRightClaspStrict τ τ') ⊆
        Set.Icc (T.c τ) (T.d τ) ∧
      Set.Icc (T.maxLeftClaspStrict τ τ') (T.minRightClaspStrict τ τ') ⊆
        Set.Icc (T.c τ') (T.d τ') ∧
      ∀ (x : Set.Icc (T.c τ) (T.d τ)) (x' : Set.Icc (T.c τ') (T.d τ')),
        (x : ℝ) ∈ Set.Icc (T.maxLeftClaspStrict τ τ') (T.minRightClaspStrict τ τ') →
        (x' : ℝ) = (x : ℝ) → T.f τ' x' = T.f τ x) ∧
    MeasureTheory.volume.real
        (T.imageSet τ' (Set.Icc (T.c τ') (T.maxLeftClaspStrict τ τ'))) ≤
      sSup ((fun μ ↦ |T.a μ - T.c μ|) '' ancestorsIco τ τ') ∧
    MeasureTheory.volume.real
        (T.imageSet τ' (Set.Icc (T.minRightClaspStrict τ τ') (T.d τ'))) ≤
      sSup ((fun μ ↦ |T.d μ - T.b μ|) '' ancestorsIco τ τ') := by
  exact retrace_and_wiggle_bounds_aux T h (finite_ancestorsIco τ τ') (nonempty_ancestorsIco h hne)
    ⟨List.prefix_rfl, h, hne⟩ Set.Subset.rfl (fun _ hμ ↦ ⟨hμ.1, hμ.2.1⟩)

/-- On any subset of the strict-ancestor retrace interval
`Set.Icc (T.maxLeftClaspStrict τ τ') (T.minRightClaspStrict τ τ')`, `T.f τ'` and `T.f τ` have
identical `imageSet`s. -/
theorem imageSet_eq_on_strict_retrace (T : BingTree) {τ τ' : List Bool}
    (h : τ <+: τ') (hne : τ ≠ τ') (S : Set ℝ) :
    T.imageSet τ'
        (S ∩ Set.Icc (T.maxLeftClaspStrict τ τ') (T.minRightClaspStrict τ τ')) =
      T.imageSet τ
        (S ∩ Set.Icc (T.maxLeftClaspStrict τ τ') (T.minRightClaspStrict τ τ')) := by
  obtain ⟨⟨hIτ, hIτ', hag⟩, -, -⟩ := T.strict_retrace_and_wiggle_bounds h hne
  ext y
  simp only [mem_imageSet_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨x', ⟨hxS, hxI⟩, rfl⟩
    let x : Set.Icc (T.c τ) (T.d τ) := ⟨(x' : ℝ), hIτ hxI⟩
    exact ⟨x, ⟨hxS, hxI⟩, (congrArg Subtype.val (hag x x' hxI rfl)).symm⟩
  · rintro ⟨x, ⟨hxS, hxI⟩, rfl⟩
    let x' : Set.Icc (T.c τ') (T.d τ') := ⟨(x : ℝ), hIτ' hxI⟩
    exact ⟨x', ⟨hxS, hxI⟩, congrArg Subtype.val (hag x x' hxI rfl)⟩

/-- On any subset of the closed-ancestor retrace interval
`Set.Icc (T.maxLeftClasp τ τ') (T.minRightClasp τ τ')`, `T.f τ'` and `T.f τ` have identical
`imageSet`s. -/
theorem imageSet_eq_on_retrace (T : BingTree) {τ τ' : List Bool}
    (h : τ <+: τ') (S : Set ℝ) :
    T.imageSet τ' (S ∩ Set.Icc (T.maxLeftClasp τ τ') (T.minRightClasp τ τ')) =
      T.imageSet τ (S ∩ Set.Icc (T.maxLeftClasp τ τ') (T.minRightClasp τ τ')) := by
  obtain ⟨⟨hIτ, hIτ', hag⟩, -, -⟩ := T.retrace_and_wiggle_bounds h
  ext y
  simp only [mem_imageSet_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨x', ⟨hxS, hxI⟩, rfl⟩
    let x : Set.Icc (T.c τ) (T.d τ) := ⟨(x' : ℝ), hIτ hxI⟩
    exact ⟨x, ⟨hxS, hxI⟩, (congrArg Subtype.val (hag x x' hxI rfl)).symm⟩
  · rintro ⟨x, ⟨hxS, hxI⟩, rfl⟩
    let x' : Set.Icc (T.c τ') (T.d τ') := ⟨(x : ℝ), hIτ' hxI⟩
    exact ⟨x', ⟨hxS, hxI⟩, congrArg Subtype.val (hag x x' hxI rfl)⟩

/-- For `τ <+: τ'` and `τ ≠ τ'`, the strict clasp extrema satisfy
`T.c τ ≤ T.maxLeftClaspStrict τ τ'`, `T.c τ' ≤ T.maxLeftClaspStrict τ τ'`,
`T.minRightClaspStrict τ τ' ≤ T.d τ`, and `T.minRightClaspStrict τ τ' ≤ T.d τ'` (even when the
retrace interval is empty). -/
theorem endpoint_le_claspStrict (T : BingTree) {τ τ' : List Bool}
    (h : τ <+: τ') (hne : τ ≠ τ') :
    T.c τ ≤ T.maxLeftClaspStrict τ τ' ∧ T.c τ' ≤ T.maxLeftClaspStrict τ τ' ∧
      T.minRightClaspStrict τ τ' ≤ T.d τ ∧ T.minRightClaspStrict τ τ' ≤ T.d τ' := by
  have hfin : (ancestorsIco τ τ').Finite := finite_ancestorsIco τ τ'
  obtain ⟨haτ, hbτ⟩ := T.tau_mem_ancestorsIco h hne
  have hcτ : T.c τ ≤ T.maxLeftClaspStrict τ τ' := (T.c_le_a τ).trans haτ
  have hdτ : T.minRightClaspStrict τ τ' ≤ T.d τ := hbτ.trans (T.b_le_d τ)
  obtain ⟨hcτ', hdτ', -⟩ := retrace_agree_of_isPrefix T h hcτ hdτ
    (fun μ hτμ hμτ' hμne ↦
      ⟨le_csSup (hfin.image T.a).bddAbove (Set.mem_image_of_mem T.a ⟨hτμ, hμτ', hμne⟩),
       csInf_le (hfin.image T.b).bddBelow (Set.mem_image_of_mem T.b ⟨hτμ, hμτ', hμne⟩)⟩)
  exact ⟨hcτ, hcτ', hdτ, hdτ'⟩

/-! ### Benchmark daughter ranges and non-degenerate retrace-wiggle witness -/

/-- The first-generation daughters of `exampleFig6` have full-domain ranges `[0, 3 / 4]` for
`[false]` and `[1 / 3, 1]` for `[true]`. -/
theorem exampleFig6_imageSet :
    exampleFig6.imageSet [false] (Set.Icc (exampleFig6.c [false]) (exampleFig6.d [false])) =
        Set.Icc 0 (3 / 4) ∧
      exampleFig6.imageSet [true] (Set.Icc (exampleFig6.c [true]) (exampleFig6.d [true])) =
        Set.Icc (1 / 3) 1 := by
  obtain ⟨hcF, hdF, hcT, hdT⟩ := exampleFig6_daughters
  have hc0 : exampleFig6.c [] = 0 := exampleFig6.c_nil
  have hd0 : exampleFig6.d [] = 1 := exampleFig6.d_nil
  constructor
  · ext y
    simp only [mem_imageSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨x, -, rfl⟩
      have hfold : (exampleFig6.f [false] x : ℝ) =
          (exampleFig6.f [] (foldFalse exampleFig6 [] x) : ℝ) :=
        congrArg Subtype.val (f_snoc_false_eq_foldFalse exampleFig6 [] x)
      rw [hfold, exampleFig6.f_nil]
      change 0 ≤ |(x : ℝ) - exampleFig6.c []| + exampleFig6.c [] ∧
        |(x : ℝ) - exampleFig6.c []| + exampleFig6.c [] ≤ 3 / 4
      have hx1 : -1 / 3 ≤ (x : ℝ) := hcF ▸ x.2.1
      have hx2 : (x : ℝ) ≤ 3 / 4 := hdF ▸ x.2.2
      rw [hc0, sub_zero, add_zero]
      exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨hy0, hy34⟩
      let x : Set.Icc (exampleFig6.c [false]) (exampleFig6.d [false]) :=
        ⟨y, by rw [hcF]; linarith, by rw [hdF]; linarith⟩
      let x0 : Set.Icc (exampleFig6.c []) (exampleFig6.d []) :=
        ⟨y, by rw [hc0]; linarith, by rw [hd0]; linarith⟩
      refine ⟨x, x.2, ?_⟩
      have hf : (exampleFig6.f [false] x : ℝ) = (exampleFig6.f [] x0 : ℝ) :=
        exampleFig6.f_snoc_false_right [] x x0 (by rw [hc0]; exact hy0) rfl
      rw [hf, exampleFig6.f_nil]
  · ext y
    simp only [mem_imageSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨x, -, rfl⟩
      have hfold : (exampleFig6.f [true] x : ℝ) =
          (exampleFig6.f [] (foldTrue exampleFig6 [] x) : ℝ) :=
        congrArg Subtype.val (f_snoc_true_eq_foldTrue exampleFig6 [] x)
      rw [hfold, exampleFig6.f_nil]
      change 1 / 3 ≤ exampleFig6.d [] - |(x : ℝ) - exampleFig6.d []| ∧
        exampleFig6.d [] - |(x : ℝ) - exampleFig6.d []| ≤ 1
      have hx1 : 1 / 3 ≤ (x : ℝ) := hcT ▸ x.2.1
      have hx2 : (x : ℝ) ≤ 5 / 4 := hdT ▸ x.2.2
      rw [hd0]
      have habs : |(x : ℝ) - 1| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨by linarith, by linarith [abs_nonneg ((x : ℝ) - 1)]⟩
    · rintro ⟨hy13, hy1⟩
      let x : Set.Icc (exampleFig6.c [true]) (exampleFig6.d [true]) :=
        ⟨y, by rw [hcT]; linarith, by rw [hdT]; linarith⟩
      let x0 : Set.Icc (exampleFig6.c []) (exampleFig6.d []) :=
        ⟨y, by rw [hc0]; linarith, by rw [hd0]; linarith⟩
      refine ⟨x, x.2, ?_⟩
      have hf : (exampleFig6.f [true] x : ℝ) = (exampleFig6.f [] x0 : ℝ) :=
        exampleFig6.f_snoc_true_left [] x x0 (by rw [hd0]; exact hy1) rfl
      rw [hf, exampleFig6.f_nil]

/-- Non-degenerate instantiation of `retrace_and_wiggle_bounds` on `exampleFig6` for the root `[]`
and its left daughter `[false]`, showing in addition that the retrace interval
`[maxLeftClasp [] [false], minRightClasp [] [false]] = [1 / 3, 23 / 48]` has strictly positive
length. -/
theorem retrace_and_wiggle_bounds_witness :
    exampleFig6.maxLeftClasp [] [false] < exampleFig6.minRightClasp [] [false] ∧
    (Set.Icc (exampleFig6.maxLeftClasp [] [false]) (exampleFig6.minRightClasp [] [false]) ⊆
        Set.Icc (exampleFig6.c []) (exampleFig6.d []) ∧
      Set.Icc (exampleFig6.maxLeftClasp [] [false]) (exampleFig6.minRightClasp [] [false]) ⊆
        Set.Icc (exampleFig6.c [false]) (exampleFig6.d [false]) ∧
      ∀ (x : Set.Icc (exampleFig6.c []) (exampleFig6.d []))
        (x' : Set.Icc (exampleFig6.c [false]) (exampleFig6.d [false])),
        (x : ℝ) ∈ Set.Icc (exampleFig6.maxLeftClasp [] [false])
          (exampleFig6.minRightClasp [] [false]) →
        (x' : ℝ) = (x : ℝ) → exampleFig6.f [false] x' = exampleFig6.f [] x) ∧
    MeasureTheory.volume.real (exampleFig6.imageSet [false]
        (Set.Icc (exampleFig6.c [false]) (exampleFig6.maxLeftClasp [] [false]))) ≤
      sSup ((fun μ ↦ |exampleFig6.a μ - exampleFig6.c μ|) '' ancestorsIcc [] [false]) ∧
    MeasureTheory.volume.real (exampleFig6.imageSet [false]
        (Set.Icc (exampleFig6.minRightClasp [] [false]) (exampleFig6.d [false]))) ≤
      sSup ((fun μ ↦ |exampleFig6.d μ - exampleFig6.b μ|) '' ancestorsIcc [] [false]) := by
  have hanc : ancestorsIcc [] [false] = {[], [false]} := by
    ext μ
    simp only [mem_ancestorsIcc_iff, List.nil_prefix, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases μ with
    | nil => simp
    | cons b μ' =>
      cases μ' with
      | nil => cases b <;> simp
      | cons b' μ'' =>
        constructor
        · intro h
          have hlen := h.length_le
          simp at hlen
        · rintro (h | h) <;> simp at h
  have ha0 : exampleFig6.a [] = 1 / 3 := by
    change (0 : ℝ) + (1 - 0) / 3 = 1 / 3
    ring
  have hb0 : exampleFig6.b [] = 3 / 4 := by
    change (0 : ℝ) + 3 * (1 - 0) / 4 = 3 / 4
    ring
  obtain ⟨hcF, hdF, -, -⟩ := exampleFig6_daughters
  have haF : exampleFig6.a [false] = 1 / 36 := by
    change exampleFig6.c [false] + (exampleFig6.d [false] - exampleFig6.c [false]) / 3 = 1 / 36
    rw [hcF, hdF]
    norm_num
  have hbF : exampleFig6.b [false] = 23 / 48 := by
    change exampleFig6.c [false] + 3 * (exampleFig6.d [false] - exampleFig6.c [false]) / 4 = 23 / 48
    rw [hcF, hdF]
    norm_num
  have hM : exampleFig6.maxLeftClasp [] [false] = 1 / 3 := by
    rw [maxLeftClasp_def, hanc, Set.image_pair, csSup_pair, ha0, haF]
    norm_num
  have hm : exampleFig6.minRightClasp [] [false] = 23 / 48 := by
    rw [minRightClasp_def, hanc, Set.image_pair, csInf_pair, hb0, hbF]
    norm_num
  exact ⟨by rw [hM, hm]; norm_num, exampleFig6.retrace_and_wiggle_bounds List.nil_prefix⟩

end BingTree

end Papers.arxiv_2209_07630

end
