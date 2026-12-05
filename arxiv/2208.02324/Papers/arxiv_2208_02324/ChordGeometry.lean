module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexPolygonGeometry
public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

/-!
# Planar Half-Plane Separation and Circle Chord Crossings

Develops the oriented affine line functional `lineEval`, strict half-plane separation for
intersecting straight-line segments, the exact interleaving criterion
`inter_segment_unitCirclePoint_iff` for chords of `SimpleGraph.unitCirclePoint`, and existence of
strictly monotone general-position point configurations on `unitCirclePoint` avoiding all triple
chord intersections (`exists_strictMono_generalPosition_unitCircle`).

## Main declarations

- `lineEval`, `lineEval_def`, `lineEval_self_left`, `lineEval_self_right`, `lineEval_lineMap`,
  `lineEval_sub`, `lineEval_eq_zero_of_mem_segment`, `lineEval_mul_lt_zero_of_inter`,
  `inter_openSegment_nonempty_of_lineEval_neg`.
- `cross2D_unitCirclePoint`, `inter_segment_unitCirclePoint_iff`,
  `exists_strictMono_generalPosition_unitCircle`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Lines 109–116 (half-plane separation of non-incident segments across a splitter line) and
  lines 122–128 (perturbing points along a convex circle into general position free of triple
  intersections).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Oriented Line Functional and Half-Plane Segment Crossing -/

section PlanarLine

/-- Oriented affine line functional `cross2D (b - a) (z - a)` vanishing along the line through `a`
and `b` in `ℂ`. -/
def lineEval (a b z : ℂ) : ℝ :=
  cross2D (b - a) (z - a)

/-- Definitional expansion of `lineEval`. -/
theorem lineEval_def (a b z : ℂ) : lineEval a b z = cross2D (b - a) (z - a) := by
  rfl

@[simp]
theorem lineEval_self_left (a b : ℂ) : lineEval a b a = 0 := by
  simp [lineEval]

@[simp]
theorem lineEval_self_right (a b : ℂ) : lineEval a b b = 0 := by
  simp [lineEval]

/-- Affine linearity of `lineEval a b` along `AffineMap.lineMap`. -/
theorem lineEval_lineMap (a b p q : ℂ) (t : ℝ) :
    lineEval a b (AffineMap.lineMap p q t) = (1 - t) * lineEval a b p + t * lineEval a b q := by
  simp only [lineEval_def, AffineMap.lineMap_apply_module]
  have hvec : (1 - t) • p + t • q - a = (1 - t) • (p - a) + t • (q - a) := by module
  rw [hvec, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]

/-- Difference of `lineEval a b` values is `cross2D (b - a) (z₁ - z₂)`. -/
theorem lineEval_sub (a b z₁ z₂ : ℂ) :
    lineEval a b z₁ - lineEval a b z₂ = cross2D (b - a) (z₁ - z₂) := by
  simp only [lineEval_def, ← cross2D_sub_right]
  congr 1
  ring

/-- Any point on `segment ℝ a b` annihilates `lineEval a b`. -/
theorem lineEval_eq_zero_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    lineEval a b z = 0 := by
  obtain ⟨t, -, rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset hz
  rw [lineEval_lineMap, lineEval_self_left, lineEval_self_right, mul_zero, mul_zero, add_zero]

private lemma mem_line_not_mem_segment_iff {a b p : ℂ} (hab : a ≠ b) (hp : lineEval a b p = 0) :
    ∃ r : ℝ, p = a + r • (b - a) ∧ (p ∈ segment ℝ a b ↔ r ∈ Icc (0 : ℝ) 1) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  obtain ⟨r, hr⟩ := (cross2D_eq_zero_iff_exists_smul hba).mp hp
  have hp_eq : p = a + r • (b - a) := by
    calc p = a + (p - a) := (add_sub_cancel a p).symm
      _ = a + r • (b - a) := by rw [hr]
  refine ⟨r, hp_eq, ?_⟩
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, hpt⟩
    dsimp only at hpt
    have hsmul : t • (b - a) = r • (b - a) := by
      calc t • (b - a) = a + t • (b - a) - a := by module
        _ = p - a := by rw [hpt]
        _ = r • (b - a) := hr
    have htr : t = r := by
      have := sub_eq_zero.mpr hsmul
      rw [← sub_smul] at this
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hba)
    exact htr ▸ ht
  · intro hrIcc
    exact ⟨r, hrIcc, hp_eq.symm⟩

/-- Two intersecting segments avoiding all four endpoints lie strictly on opposite sides of each
other's supporting line. -/
theorem lineEval_mul_lt_zero_of_inter {a b p q : ℂ} (hab : a ≠ b)
    (hint : (segment ℝ a b ∩ segment ℝ p q).Nonempty)
    (ha : a ∉ segment ℝ p q) (hb : b ∉ segment ℝ p q)
    (hp : p ∉ segment ℝ a b) (hq : q ∉ segment ℝ a b) :
    lineEval a b p * lineEval a b q < 0 := by
  obtain ⟨z, hzab, hzpq⟩ := hint
  have hzp : lineEval a b z = 0 := lineEval_eq_zero_of_mem_segment hzab
  obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset hzpq
  rw [lineEval_lineMap] at hzp
  have hne_p : lineEval a b p ≠ 0 := by
    intro hp0
    by_cases hq0 : lineEval a b q = 0
    · obtain ⟨rp, hrp, hrp_mem⟩ := mem_line_not_mem_segment_iff hab hp0
      obtain ⟨rq, hrq, hrq_mem⟩ := mem_line_not_mem_segment_iff hab hq0
      have hrp_not : rp ∉ Icc (0 : ℝ) 1 := fun h ↦ hp (hrp_mem.mpr h)
      have hrq_not : rq ∉ Icc (0 : ℝ) 1 := fun h ↦ hq (hrq_mem.mpr h)
      have h0_not : (0 : ℝ) ∉ segment ℝ rp rq := by
        intro h0
        apply ha
        rw [segment_eq_image_lineMap] at h0 ⊢
        obtain ⟨t, ht, ht0⟩ := h0
        refine ⟨t, ht, ?_⟩
        rw [AffineMap.lineMap_apply_module] at ht0 ⊢
        rw [hrp, hrq]
        calc (1 - t) • (a + rp • (b - a)) + t • (a + rq • (b - a))
            = a + ((1 - t) * rp + t * rq) • (b - a) := by module
          _ = a + (0 : ℝ) • (b - a) := by
              rw [show (1 - t) * rp + t * rq = (1 - t) • rp + t • rq from rfl, ht0]
          _ = a := by simp
      have h1_not : (1 : ℝ) ∉ segment ℝ rp rq := by
        intro h1
        apply hb
        rw [segment_eq_image_lineMap] at h1 ⊢
        obtain ⟨t, ht, ht1⟩ := h1
        refine ⟨t, ht, ?_⟩
        rw [AffineMap.lineMap_apply_module] at ht1 ⊢
        rw [hrp, hrq]
        calc (1 - t) • (a + rp • (b - a)) + t • (a + rq • (b - a))
            = a + ((1 - t) * rp + t * rq) • (b - a) := by module
          _ = a + (1 : ℝ) • (b - a) := by
              rw [show (1 - t) * rp + t * rq = (1 - t) • rp + t • rq from rfl, ht1]
          _ = b := by simp
      have hdisj : Disjoint (Icc (0 : ℝ) 1) (segment ℝ rp rq) := by
        rw [_root_.segment_eq_Icc'] at h0_not h1_not ⊢
        rw [mem_Icc, not_and_or, not_le, not_le] at hrp_not hrq_not
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h0_not h1_not
        rw [Set.disjoint_left]
        intro x hx hx'
        rcases le_total rp rq with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hx'
          rcases hrp_not with h | h <;> rcases hrq_not with h' | h'
          · linarith [hx.1, hx'.2]
          · exfalso
            rcases h0_not with h0 | h0 <;> [linarith [min_eq_left hle]; linarith [max_eq_right hle]]
          · linarith
          · linarith [hx.2, hx'.1]
        · rw [min_eq_right hle, max_eq_left hle] at hx'
          rcases hrp_not with h | h <;> rcases hrq_not with h' | h'
          · linarith [hx.1, hx'.2]
          · linarith
          · exfalso
            rcases h0_not with h0 | h0 <;> [linarith [min_eq_right hle]; linarith [max_eq_left hle]]
          · linarith [hx.2, hx'.1]
      obtain ⟨r, hr, hzr⟩ := (segment_eq_image_lineMap ℝ a b).subset hzab
      have hz_line : AffineMap.lineMap a b r = a + r • (b - a) := by
        rw [AffineMap.lineMap_apply_module]; module
      have hlin_s : AffineMap.lineMap p q s = a + ((1 - s) * rp + s * rq) • (b - a) := by
        rw [AffineMap.lineMap_apply_module, hrp, hrq]; module
      have hr_eq : r = (1 - s) * rp + s * rq := by
        have hdiff := congrArg (fun x ↦ x - a) (hz_line.symm.trans (hzr.trans hlin_s))
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        have hsmul : r • (b - a) = ((1 - s) * rp + s * rq) • (b - a) := by
          simpa using hdiff
        have := sub_eq_zero.mpr hsmul
        rw [← sub_smul] at this
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hba)
      have hs_mem : (1 - s) * rp + s * rq ∈ segment ℝ rp rq := by
        rw [segment_eq_image_lineMap]
        exact ⟨s, hs, by rw [AffineMap.lineMap_apply_module]; ring⟩
      exact Set.disjoint_left.mp hdisj hr (hr_eq ▸ hs_mem)
    · have hs0 : s = 0 := by
        rw [hp0, mul_zero, zero_add] at hzp
        exact (mul_eq_zero.mp hzp).resolve_right hq0
      have hzp_eq : AffineMap.lineMap p q s = p := by simp [hs0]
      exact hp (hzp_eq ▸ hzab)
  have hne_q : lineEval a b q ≠ 0 := by
    intro hq0
    have hs1 : s = 1 := by
      rw [hq0, mul_zero, add_zero] at hzp
      have h1s : 1 - s = 0 := (mul_eq_zero.mp hzp).resolve_right hne_p
      linarith
    have hzq_eq : AffineMap.lineMap p q s = q := by simp [hs1]
    exact hq (hzq_eq ▸ hzab)
  rcases lt_or_gt_of_ne hne_p with hp_lt | hp_gt <;>
    rcases lt_or_gt_of_ne hne_q with hq_lt | hq_gt
  · exfalso
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp at hzp; linarith
    · have : (1 - s) * lineEval a b p + s * lineEval a b q < 0 := by nlinarith [hs.1, hs.2]
      linarith
  · exact mul_neg_of_neg_of_pos hp_lt hq_gt
  · exact mul_neg_of_pos_of_neg hp_gt hq_lt
  · exfalso
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp at hzp; linarith
    · have : 0 < (1 - s) * lineEval a b p + s * lineEval a b q := by nlinarith [hs.1, hs.2]
      linarith

/-- If two segments strictly separate each other's endpoints (`lineEval` changes sign across both),
then their open interiors intersect. -/
theorem inter_openSegment_nonempty_of_lineEval_neg {a b p q : ℂ}
    (hab : lineEval a b p * lineEval a b q < 0)
    (hpq : lineEval p q a * lineEval p q b < 0) :
    (openSegment ℝ a b ∩ openSegment ℝ p q).Nonempty := by
  have hdiff1 : lineEval a b p - lineEval a b q ≠ 0 := by
    intro h
    have heq : lineEval a b p = lineEval a b q := sub_eq_zero.mp h
    rw [heq] at hab
    nlinarith [sq_nonneg (lineEval a b q)]
  have hdiff2 : lineEval p q a - lineEval p q b ≠ 0 := by
    intro h
    have heq : lineEval p q a = lineEval p q b := sub_eq_zero.mp h
    rw [heq] at hpq
    nlinarith [sq_nonneg (lineEval p q b)]
  let s : ℝ := lineEval a b p / (lineEval a b p - lineEval a b q)
  let t : ℝ := lineEval p q a / (lineEval p q a - lineEval p q b)
  have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := by
    have hp0 : lineEval a b p ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hab
      exact lt_irrefl 0 hab
    rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
    · have hq_pos : 0 < lineEval a b q := by nlinarith
      have hden_neg : lineEval a b p - lineEval a b q < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg hp_neg hden_neg, ?_⟩
      rw [div_lt_one_of_neg hden_neg]
      linarith
    · have hq_neg : lineEval a b q < 0 := by nlinarith
      have hden_pos : 0 < lineEval a b p - lineEval a b q := by linarith
      refine ⟨div_pos hp_pos hden_pos, ?_⟩
      rw [div_lt_one hden_pos]
      linarith
  have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := by
    have ha0 : lineEval p q a ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hpq
      exact lt_irrefl 0 hpq
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have hb_pos : 0 < lineEval p q b := by nlinarith
      have hden_neg : lineEval p q a - lineEval p q b < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg ha_neg hden_neg, ?_⟩
      rw [div_lt_one_of_neg hden_neg]
      linarith
    · have hb_neg : lineEval p q b < 0 := by nlinarith
      have hden_pos : 0 < lineEval p q a - lineEval p q b := by linarith
      refine ⟨div_pos ha_pos hden_pos, ?_⟩
      rw [div_lt_one hden_pos]
      linarith
  let z := AffineMap.lineMap p q s
  let w := AffineMap.lineMap a b t
  have hzw_eq : z = w := by
    have h1z : cross2D (b - a) (z - a) = 0 := by
      change lineEval a b (AffineMap.lineMap p q s) = 0
      rw [lineEval_lineMap]
      dsimp only [s]
      field_simp [hdiff1]
      ring
    have h1w : cross2D (b - a) (w - a) = 0 := by
      change lineEval a b (AffineMap.lineMap a b t) = 0
      rw [lineEval_lineMap, lineEval_self_left, lineEval_self_right]
      ring
    have h2w : cross2D (q - p) (w - p) = 0 := by
      change lineEval p q (AffineMap.lineMap a b t) = 0
      rw [lineEval_lineMap]
      dsimp only [t]
      field_simp [hdiff2]
      ring
    have h2z : cross2D (q - p) (z - p) = 0 := by
      change lineEval p q (AffineMap.lineMap p q s) = 0
      rw [lineEval_lineMap, lineEval_self_left, lineEval_self_right]
      ring
    have hc1 : cross2D (b - a) (z - w) = 0 := by
      have hvec : z - w = (z - a) - (w - a) := by ring
      rw [hvec, cross2D_sub_right, h1z, h1w, sub_zero]
    have hc2 : cross2D (q - p) (z - w) = 0 := by
      have hvec : z - w = (z - p) - (w - p) := by ring
      rw [hvec, cross2D_sub_right, h2z, h2w, sub_zero]
    have hcross_ne : cross2D (b - a) (q - p) ≠ 0 := by
      rw [← lineEval_sub a b q p]
      exact fun h ↦ hdiff1 (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
    have hcomb := cross2D_linear_comb (u := b - a) (v := q - p) (w := z - w) hcross_ne
    simp only [cross2D_skew (z - w) (q - p), hc2, hc1, neg_zero, zero_div, zero_smul,
      add_zero] at hcomb
    exact sub_eq_zero.mp hcomb
  refine ⟨w, ?_, ?_⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨t, ht_ioo, rfl⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨s, hs_ioo, hzw_eq⟩

end PlanarLine

/-! ### 2. Unit-Circle Chord Crossing Criterion and General-Position Placement -/

section UnitCircleChords

/-- Exact determinant formula for three points on the stereographic unit circle
`SimpleGraph.unitCirclePoint`. -/
theorem cross2D_unitCirclePoint (t₁ t₂ t₃ : ℝ) :
    cross2D (unitCirclePoint t₂ - unitCirclePoint t₁) (unitCirclePoint t₃ - unitCirclePoint t₁) =
      4 * (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) /
        ((1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)) := by
  simp only [cross2D_def, Complex.sub_re, Complex.sub_im, unitCirclePoint_re, unitCirclePoint_im]
  have h1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  have h3 : 1 + t₃ ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  ring

/-- Two disjoint-endpoint chords of `SimpleGraph.unitCirclePoint` placed in strictly increasing
parameter order intersect iff their endpoint indices interleave. -/
theorem inter_segment_unitCirclePoint_iff {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t)
    {a b c d : Fin N} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (segment ℝ (unitCirclePoint (t a)) (unitCirclePoint (t b)) ∩
      segment ℝ (unitCirclePoint (t c)) (unitCirclePoint (t d))).Nonempty ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  let ν : Fin N → ℂ := fun i ↦ unitCirclePoint (t i)
  have hν_inj : Injective ν := fun i j hij ↦ ht.injective (unitCirclePoint_injective hij)
  have hsign : ∀ i j k : Fin N, i < j →
      (lineEval (ν i) (ν j) (ν k) > 0 ↔ k < i ∨ j < k) ∧
      (lineEval (ν i) (ν j) (ν k) < 0 ↔ i < k ∧ k < j) := by
    intro i j k hij
    have hformula : lineEval (ν i) (ν j) (ν k) =
        4 * (t j - t i) * (t k - t i) * (t k - t j) /
          ((1 + t i ^ 2) * (1 + t j ^ 2) * (1 + t k ^ 2)) :=
      cross2D_unitCirclePoint (t i) (t j) (t k)
    have hden : 0 < (1 + t i ^ 2) * (1 + t j ^ 2) * (1 + t k ^ 2) := by positivity
    have hji : 0 < t j - t i := sub_pos.mpr (ht hij)
    simp only [gt_iff_lt]
    rw [hformula, div_pos_iff_of_pos_right hden, div_neg_iff]
    constructor
    · constructor
      · intro hpos
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact Or.inl hki
        · simp at hpos
        · rcases lt_trichotomy k j with hkj | rfl | hjk
          · exfalso
            have : (t k - t i) * (t k - t j) < 0 :=
              mul_neg_of_pos_of_neg (sub_pos.mpr (ht hik)) (sub_neg.mpr (ht hkj))
            nlinarith
          · simp at hpos
          · exact Or.inr hjk
      · rintro (hki | hjk)
        · have : 0 < (t k - t i) * (t k - t j) :=
            mul_pos_of_neg_of_neg (sub_neg.mpr (ht hki)) (sub_neg.mpr (ht (hki.trans hij)))
          nlinarith
        · have : 0 < (t k - t i) * (t k - t j) :=
            mul_pos (sub_pos.mpr (ht (hij.trans hjk))) (sub_pos.mpr (ht hjk))
          nlinarith
    · constructor
      · rintro (⟨_, hden_neg⟩ | ⟨hnum, _⟩)
        · linarith
        · rcases lt_trichotomy k i with hki | rfl | hik
          · exfalso
            have : 0 < (t k - t i) * (t k - t j) :=
              mul_pos_of_neg_of_neg (sub_neg.mpr (ht hki)) (sub_neg.mpr (ht (hki.trans hij)))
            nlinarith
          · simp at hnum
          · rcases lt_trichotomy k j with hkj | rfl | hjk
            · exact ⟨hik, hkj⟩
            · simp at hnum
            · exfalso
              have : 0 < (t k - t i) * (t k - t j) :=
                mul_pos (sub_pos.mpr (ht (hij.trans hjk))) (sub_pos.mpr (ht hjk))
              nlinarith
      · rintro ⟨hik, hkj⟩
        right
        refine ⟨?_, hden⟩
        have : (t k - t i) * (t k - t j) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr (ht hik)) (sub_neg.mpr (ht hkj))
        nlinarith
  have hnot_mem : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z → ν z ∉ segment ℝ (ν x) (ν y) := by
    intro x y z hxy hxz hyz hmem
    have h0 : lineEval (ν x) (ν y) (ν z) = 0 := lineEval_eq_zero_of_mem_segment hmem
    have hformula : lineEval (ν x) (ν y) (ν z) =
        4 * (t y - t x) * (t z - t x) * (t z - t y) /
          ((1 + t x ^ 2) * (1 + t y ^ 2) * (1 + t z ^ 2)) :=
      cross2D_unitCirclePoint (t x) (t y) (t z)
    have hden : (1 + t x ^ 2) * (1 + t y ^ 2) * (1 + t z ^ 2) ≠ 0 := by positivity
    rw [hformula, div_eq_zero_iff] at h0
    rcases h0 with hnum | hden0
    · have htyx : t y - t x ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hxy.symm)
      have htzx : t z - t x ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hxz.symm)
      have htzy : t z - t y ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hyz.symm)
      have hmul : 4 * (t y - t x) * (t z - t x) * (t z - t y) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) htyx) htzx) htzy
      exact hmul hnum
    · exact hden hden0
  constructor
  · intro hint
    have hmul := lineEval_mul_lt_zero_of_inter (hν_inj.ne hab.ne) hint
      (hnot_mem c d a hcd.ne hac.symm had.symm) (hnot_mem c d b hcd.ne hbc.symm hbd.symm)
      (hnot_mem a b c hab.ne hac hbc) (hnot_mem a b d hab.ne had hbd)
    rcases (hsign a b c hab).1 with ⟨hc_pos_mp, _⟩
    rcases (hsign a b c hab).2 with ⟨hc_neg_mp, _⟩
    rcases (hsign a b d hab).1 with ⟨hd_pos_mp, _⟩
    rcases (hsign a b d hab).2 with ⟨hd_neg_mp, _⟩
    rcases lt_trichotomy (lineEval (ν a) (ν b) (ν c)) 0 with hc_lt | hc0 | hc_gt
    · have hd_gt : 0 < lineEval (ν a) (ν b) (ν d) := by nlinarith
      obtain ⟨hac', hcb'⟩ := hc_neg_mp hc_lt
      rcases hd_pos_mp hd_gt with hda' | hbd'
      · exfalso; exact absurd (hda'.trans hac') (lt_asymm hcd)
      · exact Or.inl ⟨hac', hcb', hbd'⟩
    · rw [hc0, zero_mul] at hmul; exact (lt_irrefl 0 hmul).elim
    · have hd_lt : lineEval (ν a) (ν b) (ν d) < 0 := by nlinarith
      obtain ⟨had', hdb'⟩ := hd_neg_mp hd_lt
      rcases hc_pos_mp hc_gt with hca' | hbc'
      · exact Or.inr ⟨hca', had', hdb'⟩
      · exfalso; exact absurd (hdb'.trans hbc') (lt_asymm hcd)
  · rintro (⟨hac', hcb', hbd'⟩ | ⟨hca', had', hdb'⟩)
    · have hc_neg : lineEval (ν a) (ν b) (ν c) < 0 := (hsign a b c hab).2.mpr ⟨hac', hcb'⟩
      have hd_pos : 0 < lineEval (ν a) (ν b) (ν d) := (hsign a b d hab).1.mpr (Or.inr hbd')
      have ha_pos : 0 < lineEval (ν c) (ν d) (ν a) := (hsign c d a hcd).1.mpr (Or.inl hac')
      have hb_neg : lineEval (ν c) (ν d) (ν b) < 0 := (hsign c d b hcd).2.mpr ⟨hcb', hbd'⟩
      obtain ⟨z, hzab, hzcd⟩ := inter_openSegment_nonempty_of_lineEval_neg
        (mul_neg_of_neg_of_pos hc_neg hd_pos) (mul_neg_of_pos_of_neg ha_pos hb_neg)
      exact ⟨z, openSegment_subset_segment ℝ _ _ hzab, openSegment_subset_segment ℝ _ _ hzcd⟩
    · have hc_pos : 0 < lineEval (ν a) (ν b) (ν c) := (hsign a b c hab).1.mpr (Or.inl hca')
      have hd_neg : lineEval (ν a) (ν b) (ν d) < 0 := (hsign a b d hab).2.mpr ⟨had', hdb'⟩
      have ha_neg : lineEval (ν c) (ν d) (ν a) < 0 := (hsign c d a hcd).2.mpr ⟨hca', had'⟩
      have hb_pos : 0 < lineEval (ν c) (ν d) (ν b) := (hsign c d b hcd).1.mpr (Or.inr hdb')
      obtain ⟨z, hzab, hzcd⟩ := inter_openSegment_nonempty_of_lineEval_neg
        (mul_neg_of_pos_of_neg hc_pos hd_neg) (mul_neg_of_neg_of_pos ha_neg hb_pos)
      exact ⟨z, openSegment_subset_segment ℝ _ _ hzab, openSegment_subset_segment ℝ _ _ hzcd⟩

private lemma mem_segment_Ioo_iff (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma norm_sq_affine (p q : ℂ) (t : ℝ) :
    ‖(1 - t) • p + t • q‖ ^ 2 =
      (1 - t) * ‖p‖ ^ 2 + t * ‖q‖ ^ 2 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_lt_one_affine {p q : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - t) • p + t • q‖ < 1 := by
  have hdiff : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hpq)
  have htpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq : ‖(1 - t) • p + t • q‖ ^ 2 < 1 := by rw [norm_sq_affine, hp, hq]; nlinarith
  nlinarith [norm_nonneg ((1 - t) • p + t • q)]

private lemma mem_pair_of_norm_eq_one_affine {p q r : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hpq : p ≠ q)
    (hr_eq : (1 - t) • p + t • q = r) : r = p ∨ r = q := by
  have hdiff : ‖p - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  have hsq : t * (1 - t) * ‖p - q‖ ^ 2 = 0 := by
    have h := norm_sq_affine p q t; rw [hr_eq, hr, hp, hq] at h; linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hdiff) with rfl | h1
  · exact Or.inl (by simpa using hr_eq.symm)
  · exact Or.inr (by simpa [show t = 1 by linarith] using hr_eq.symm)

private lemma subsingleton_inter_unitCircle_Ioo {V : Type*} {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {u₁ v₁ u₂ v₂ : V} (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ((_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1)).Subsingleton := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩; by_contra hxy
  rcases (mem_segment_Ioo_iff (ν u₁) (ν v₁) x).mp hx₁ with ⟨a₁, -, hxa₁⟩
  rcases (mem_segment_Ioo_iff (ν u₁) (ν v₁) y).mp hy₁ with ⟨b₁, -, hyb₁⟩
  rcases (mem_segment_Ioo_iff (ν u₂) (ν v₂) x).mp hx₂ with ⟨a₂, -, hxa₂⟩
  rcases (mem_segment_Ioo_iff (ν u₂) (ν v₂) y).mp hy₂ with ⟨b₂, -, hyb₂⟩
  have hdiff₁ : y - x = (b₁ - a₁) • (ν v₁ - ν u₁) := by rw [← hxa₁, ← hyb₁]; module
  have hdiff₂ : y - x = (b₂ - a₂) • (ν v₂ - ν u₂) := by rw [← hxa₂, ← hyb₂]; module
  have hb₂a₂ : b₂ - a₂ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr (Ne.symm hxy) (by rw [hdiff₂, h0, zero_smul])
  let c : ℝ := (b₂ - a₂)⁻¹ * (b₁ - a₁)
  have hrel : ν v₂ - ν u₂ = c • (ν v₁ - ν u₁) := by
    have hsmul := congrArg (fun z ↦ (b₂ - a₂)⁻¹ • z) (hdiff₂.symm.trans hdiff₁)
    rw [smul_smul, inv_mul_cancel₀ hb₂a₂, one_smul, smul_smul] at hsmul; exact hsmul
  have hp₂ : (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ = ν u₂ := by
    have hx_eq : (1 - a₁) • ν u₁ + a₁ • ν v₁ = ν u₂ + a₂ • (c • (ν v₁ - ν u₁)) := by
      rw [← hrel]
      calc (1 - a₁) • ν u₁ + a₁ • ν v₁ = (1 - a₂) • ν u₂ + a₂ • ν v₂ := hxa₁.trans hxa₂.symm
        _ = ν u₂ + a₂ • (ν v₂ - ν u₂) := by module
    calc (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ =
        ((1 - a₁) • ν u₁ + a₁ • ν v₁) - a₂ • (c • (ν v₁ - ν u₁)) := by module
      _ = ν u₂ := by rw [hx_eq, add_sub_cancel_right]
  have hq₂ : (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ = ν v₂ := by
    calc (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ =
        ((1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁) + c • (ν v₁ - ν u₁) := by module
      _ = ν u₂ + (ν v₂ - ν u₂) := by rw [hp₂, ← hrel]
      _ = ν v₂ := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine (hnorm u₁) (hnorm v₁) (hnorm u₂) (hν.ne huv₁) hp₂ with
    hu₂ | hu₂ <;> rcases mem_pair_of_norm_eq_one_affine (hnorm u₁) (hnorm v₁) (hnorm v₂)
      (hν.ne huv₁) hq₂ with hv₂ | hv₂
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)
  · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨(hν hu₂).symm, (hν hv₂).symm⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨(hν hv₂).symm, (hν hu₂).symm⟩))
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)

private lemma eq_of_same_ray_unitCircle {p x : ℂ} (hp : ‖p‖ = 1) (hx : ‖x‖ < 1)
    {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (heq₁ : (1 - s₁) • p + s₁ • unitCirclePoint t₁ = x)
    (heq₂ : (1 - s₂) • p + s₂ • unitCirclePoint t₂ = x) : t₁ = t₂ := by
  have hpz₂ : p ≠ unitCirclePoint t₂ := fun h ↦ by
    rw [← h, ← add_smul, sub_add_cancel, one_smul] at heq₂
    rw [← heq₂, hp] at hx; exact lt_irrefl 1 hx
  have hz₁ : (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • unitCirclePoint t₂ = unitCirclePoint t₁ := by
    have hsub : s₁ • (unitCirclePoint t₁ - p) = s₂ • (unitCirclePoint t₂ - p) := by
      calc s₁ • (unitCirclePoint t₁ - p) = (1 - s₁) • p + s₁ • unitCirclePoint t₁ - p := by module
        _ = (1 - s₂) • p + s₂ • unitCirclePoint t₂ - p := by rw [heq₁, heq₂]
        _ = s₂ • (unitCirclePoint t₂ - p) := by module
    have hsmul := congrArg (fun z ↦ s₁⁻¹ • z) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs₁.1), one_smul, smul_smul] at hsmul
    calc (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • unitCirclePoint t₂ =
        p + (s₁⁻¹ * s₂) • (unitCirclePoint t₂ - p) := by module
      _ = p + (unitCirclePoint t₁ - p) := by rw [← hsmul]
      _ = unitCirclePoint t₁ := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine hp (norm_unitCirclePoint t₂)
      (norm_unitCirclePoint t₁) hpz₂ hz₁ with htp | htt
  · rw [htp, ← add_smul, sub_add_cancel, one_smul] at heq₁
    rw [← heq₁, hp] at hx; exact (lt_irrefl 1 hx).elim
  · exact unitCirclePoint_injective htt

private def unitCircleBadRay {n : ℕ} (ν₀ : Fin n → ℂ)
    (q : Fin n × Fin n × Fin n × Fin n × Fin n) : Set ℝ :=
  {t : ℝ | q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2.1 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2.1) ∧
    ∃ x ∈ (_root_.Path.segment (ν₀ q.1) (ν₀ q.2.1) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν₀ q.2.2.1) (ν₀ q.2.2.2.1) '' Ioo (0 : I) 1),
      ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) • ν₀ q.2.2.2.2 + s • unitCirclePoint t = x}

private lemma segment_Ioo_symm (p q : ℂ) :
    _root_.Path.segment p q '' Ioo (0 : I) 1 = _root_.Path.segment q p '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_segment_Ioo_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩ <;>
    rwa [sub_sub_cancel, add_comm]

private lemma segment_Ioo_eq_of_mk_eq {V : Type*} {ν : V → ℂ} {u v u' v' : V}
    (heq : s(u, v) = s(u', v')) :
    _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
      _root_.Path.segment (ν u') (ν v') '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_Ioo_symm (ν u) (ν v)

private lemma fin_succ_pair_cases {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b) :
    (∃ i : Fin n, s(a, b) = s(i.castSucc, Fin.last n)) ∨
      ∃ i j : Fin n, i ≠ j ∧ s(a, b) = s(i.castSucc, j.castSucc) := by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  · exact Or.inr ⟨i, j, fun h ↦ hab (congrArg Fin.castSucc h), rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨j, Sym2.eq_swap⟩
  · exact (hab rfl).elim

/-- For every `n : ℕ`, there exists a strictly increasing parameter map `t : Fin n → ℝ` such that
no three distinct chords among `fun i ↦ unitCirclePoint (t i)` share an interior intersection
point. -/
theorem exists_strictMono_generalPosition_unitCircle :
    ∀ n : ℕ, ∃ t : Fin n → ℝ, StrictMono t ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : Fin n⦄, u₁ ≠ v₁ → u₂ ≠ v₂ → u₃ ≠ v₃ →
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (_root_.Path.segment (unitCirclePoint (t u₁)) (unitCirclePoint (t v₁)) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (unitCirclePoint (t u₂)) (unitCirclePoint (t v₂)) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (unitCirclePoint (t u₃)) (unitCirclePoint (t v₃)) '' Ioo (0 : I) 1) =
          ∅
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun u₁ ↦ u₁.elim0⟩
  | n + 1 => by
    obtain ⟨t₀, ht₀_mono, hno3⟩ := exists_strictMono_generalPosition_unitCircle n
    let ν₀ : Fin n → ℂ := fun i ↦ unitCirclePoint (t₀ i)
    have hν₀ : Injective ν₀ := fun i j hij ↦ ht₀_mono.injective (unitCirclePoint_injective hij)
    have hnorm₀ : ∀ i, ‖ν₀ i‖ = 1 := fun i ↦ norm_unitCirclePoint (t₀ i)
    have hbad₁ : (⋃ i : Fin n, {s : ℝ | unitCirclePoint s = ν₀ i}).Finite :=
      Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun _ hs₁ _ hs₂ ↦
        unitCirclePoint_injective (hs₁.trans hs₂.symm)
    have hbad₂ : (⋃ q : Fin n × Fin n × Fin n × Fin n × Fin n, unitCircleBadRay ν₀ q).Finite :=
      Set.finite_iUnion fun ⟨a₁, b₁, a₂, b₂, i⟩ ↦ Set.Subsingleton.finite fun _
          ⟨hab₁, hab₂, hne, x₁, hx₁, s₁, hs₁, heq₁⟩ _ ⟨_, _, _, x₂, hx₂, _, _, heq₂⟩ ↦ by
        rcases (mem_segment_Ioo_iff (ν₀ a₁) (ν₀ b₁) x₁).mp hx₁.1 with ⟨r, hr, rfl⟩
        exact eq_of_same_ray_unitCircle (hnorm₀ i)
          (norm_lt_one_affine (hnorm₀ a₁) (hnorm₀ b₁) (hν₀.ne hab₁) hr) hs₁ heq₁
          (subsingleton_inter_unitCircle_Ioo hν₀ hnorm₀ hab₁ hab₂ hne hx₁ hx₂ ▸ heq₂)
    let bound : ℝ := if h : 0 < n then t₀ ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ else 0
    have hbound : ∀ i : Fin n, t₀ i ≤ bound := by
      intro i
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      simp only [bound, hn, ↓reduceDIte]
      exact ht₀_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
    obtain ⟨s₀, hs₀_gt, hs₀_not⟩ :=
      ((Set.Ioi_infinite bound).sdiff (hbad₁.union hbad₂)).nonempty
    simp only [Set.mem_Ioi] at hs₀_gt
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hs₀_not
    let t : Fin (n + 1) → ℝ := Fin.snoc t₀ s₀
    have ht_mono : StrictMono t := by
      intro a b hab
      rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · simpa [t] using ht₀_mono (by simpa using hab)
      · simp only [t, Fin.snoc_castSucc, Fin.snoc_last]
        exact (hbound i).trans_lt hs₀_gt
      · exact (not_lt_of_ge (Fin.le_last _) hab).elim
      · exact (lt_irrefl _ hab).elim
    let ν : Fin (n + 1) → ℂ := fun i ↦ unitCirclePoint (t i)
    have hν : Injective ν := fun i j hij ↦ ht_mono.injective (unitCirclePoint_injective hij)
    have hnorm : ∀ i, ‖ν i‖ = 1 := fun i ↦ norm_unitCirclePoint (t i)
    have hsc : ∀ i : Fin n, ν i.castSucc = ν₀ i := fun i ↦ by simp [ν, ν₀, t]
    have hsl : ν (Fin.last n) = unitCirclePoint s₀ := by simp [ν, t]
    have h2last : ∀ {a b c d : Fin (n + 1)} {i j : Fin n} {x : ℂ},
        s(a, b) ≠ s(c, d) → s(a, b) = s(i.castSucc, Fin.last n) →
        s(c, d) = s(j.castSucc, Fin.last n) →
        x ∈ (_root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν c) (ν d) '' Ioo (0 : I) 1) → False := by
      intro a b c d i j x hne h1 h2 ⟨hx1, hx2⟩
      rw [segment_Ioo_eq_of_mk_eq h1] at hx1
      rw [segment_Ioo_eq_of_mk_eq h2] at hx2
      have hij : i ≠ j := fun h ↦ hne (h1.trans (h ▸ h2.symm))
      rw [hsc, hsl] at hx1 hx2
      rcases (mem_segment_Ioo_iff (ν₀ i) (unitCirclePoint s₀) x).mp hx1 with ⟨r₁, hr₁, rfl⟩
      rcases (mem_segment_Ioo_iff (ν₀ j) (unitCirclePoint s₀) _).mp hx2 with ⟨r₂, hr₂, heq⟩
      have hsub : (1 - r₁) • (ν₀ i - unitCirclePoint s₀) =
          (1 - r₂) • (ν₀ j - unitCirclePoint s₀) := by
        calc (1 - r₁) • (ν₀ i - unitCirclePoint s₀)
            = (1 - r₁) • ν₀ i + r₁ • unitCirclePoint s₀ - unitCirclePoint s₀ := by module
          _ = (1 - r₂) • ν₀ j + r₂ • unitCirclePoint s₀ - unitCirclePoint s₀ := by rw [heq]
          _ = (1 - r₂) • (ν₀ j - unitCirclePoint s₀) := by module
      have h1r₁ : 1 - r₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr₁.2)
      let α : ℝ := (1 - r₁)⁻¹ * (1 - r₂)
      have hpt : (1 - α) • unitCirclePoint s₀ + α • ν₀ j = ν₀ i := by
        have hsmul := congrArg (fun z ↦ (1 - r₁)⁻¹ • z) hsub
        rw [smul_smul, inv_mul_cancel₀ h1r₁, one_smul, smul_smul] at hsmul
        calc (1 - α) • unitCirclePoint s₀ + α • ν₀ j
            = unitCirclePoint s₀ + α • (ν₀ j - unitCirclePoint s₀) := by module
          _ = unitCirclePoint s₀ + (ν₀ i - unitCirclePoint s₀) := by rw [← hsmul]
          _ = ν₀ i := add_sub_cancel _ _
      have hne_sj : unitCirclePoint s₀ ≠ ν₀ j := fun h ↦ hs₀_not.1 j h
      rcases mem_pair_of_norm_eq_one_affine (norm_unitCirclePoint s₀) (hnorm₀ j) (hnorm₀ i)
          hne_sj hpt with h1' | h2'
      · exact hs₀_not.1 i h1'.symm
      · exact hij (hν₀ h2')
    refine ⟨t, ht_mono, fun u₁ v₁ u₂ v₂ u₃ v₃ huv₁ huv₂ huv₃ h12 h13 h23 ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    change x ∈ _root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1 at hx₁
    change x ∈ _root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1 at hx₂
    change x ∈ _root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1 at hx₃
    have hnot_bad : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : Fin (n + 1)} {i₁ j₁ i₂ j₂ k : Fin n},
        a₁ ≠ b₁ → a₂ ≠ b₂ →
        s(a₁, b₁) ≠ s(a₂, b₂) → s(a₁, b₁) = s(i₁.castSucc, j₁.castSucc) →
        s(a₂, b₂) = s(i₂.castSucc, j₂.castSucc) → s(a₃, b₃) = s(k.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν a₁) (ν b₁) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν a₂) (ν b₂) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν a₃) (ν b₃) '' Ioo (0 : I) 1 → False := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ i₁ j₁ i₂ j₂ k hab₁ hab₂ hne12 he1 he2 he3 hx1 hx2 hx3
      rw [segment_Ioo_eq_of_mk_eq he1, hsc, hsc] at hx1
      rw [segment_Ioo_eq_of_mk_eq he2, hsc, hsc] at hx2
      rw [segment_Ioo_eq_of_mk_eq he3, hsc, hsl] at hx3
      have hij₁ : i₁ ≠ j₁ := fun h ↦ hab₁ (by
        rcases Sym2.eq_iff.mp he1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, h])
      have hij₂ : i₂ ≠ j₂ := fun h ↦ hab₂ (by
        rcases Sym2.eq_iff.mp he2 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2, h])
      have hne_ij : s(i₁, j₁) ≠ s(i₂, j₂) := fun h ↦ hne12 (by
        have h' : s(i₁.castSucc, j₁.castSucc) = s(i₂.castSucc, j₂.castSucc) := by
          rcases Sym2.eq_iff.mp h with ⟨r1, r2⟩ | ⟨r1, r2⟩
          · rw [r1, r2]
          · rw [r1, r2, Sym2.eq_swap]
        exact he1.trans (h'.trans he2.symm))
      rcases (mem_segment_Ioo_iff (ν₀ k) (unitCirclePoint s₀) x).mp hx3 with ⟨s, hs, hxs⟩
      exact hs₀_not.2 ⟨i₁, j₁, i₂, j₂, k⟩ ⟨hij₁, hij₂, hne_ij, x, ⟨hx1, hx2⟩, s, hs, hxs⟩
    rcases fin_succ_pair_cases huv₁ with ⟨k₁, hk₁⟩ | ⟨i₁, j₁, hij₁, he₁⟩ <;>
      rcases fin_succ_pair_cases huv₂ with ⟨k₂, hk₂⟩ | ⟨i₂, j₂, hij₂, he₂⟩ <;>
      rcases fin_succ_pair_cases huv₃ with ⟨k₃, hk₃⟩ | ⟨i₃, j₃, hij₃, he₃⟩
    · exact h2last h12 hk₁ hk₂ ⟨hx₁, hx₂⟩
    · exact h2last h12 hk₁ hk₂ ⟨hx₁, hx₂⟩
    · exact h2last h13 hk₁ hk₃ ⟨hx₁, hx₃⟩
    · exact hnot_bad huv₂ huv₃ h23 he₂ he₃ hk₁ hx₂ hx₃ hx₁
    · exact h2last h23 hk₂ hk₃ ⟨hx₂, hx₃⟩
    · exact hnot_bad huv₁ huv₃ h13 he₁ he₃ hk₂ hx₁ hx₃ hx₂
    · exact hnot_bad huv₁ huv₂ h12 he₁ he₂ hk₃ hx₁ hx₂ hx₃
    · rw [segment_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_Ioo_eq_of_mk_eq he₃, hsc, hsc] at hx₃
      have hne_c : ∀ {a b c d : Fin n},
          s(a.castSucc, b.castSucc) ≠ s(c.castSucc, d.castSucc) → s(a, b) ≠ s(c, d) :=
        fun h h' ↦ h (by rcases Sym2.eq_iff.mp h' with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;>
          [rw [r1, r2]; rw [r1, r2, Sym2.eq_swap]])
      have hemp := hno3 hij₁ hij₂ hij₃
        (hne_c (he₁ ▸ he₂ ▸ h12)) (hne_c (he₁ ▸ he₃ ▸ h13)) (hne_c (he₂ ▸ he₃ ▸ h23))
      have hmem : x ∈ (_root_.Path.segment (ν₀ i₁) (ν₀ j₁) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν₀ i₂) (ν₀ j₂) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν₀ i₃) (ν₀ j₃) '' Ioo (0 : I) 1) := ⟨⟨hx₁, hx₂⟩, hx₃⟩
      rw [hemp] at hmem
      exact hmem

end UnitCircleChords

end Papers.arxiv_2208_02324

end
