module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASCap

/-!
# Canonical Vertex-Slab Boxes and Area Snap-Box Approximation Theorem

This module builds the `T.m + 1` canonical vertex-slab boxes `areaCanonBox T i` determined purely
by nearest strictly lower terrain vertices (`prevLowerIdx`, `nextLowerIdx`), and proves the Area
Snap-Box Approximation Theorem (`exists_area_grid_witness`): snapping any near-optimal `k`-gon
inside one of the `T.m + 1` canonical boxes onto a `(M + 1) × (M + 1)` grid (`M = ⌈900 / ε⌉`,
independent of `k`) preserves `(1 - ε) * maxKGonArea T k` while keeping all snapped points
strictly lexicographically sorted and pairwise visible inside `T.region`.

## Main definitions

* `Papers.arxiv_2206_02396.prevLowerIdx`, `Papers.arxiv_2206_02396.nextLowerIdx`: nearest
  strictly lower terrain vertices left and right of vertex `i`.
* `Papers.arxiv_2206_02396.slabLeftExt`, `Papers.arxiv_2206_02396.slabRightExt`,
  `Papers.arxiv_2206_02396.slabYLo`, `Papers.arxiv_2206_02396.slabYStar`,
  `Papers.arxiv_2206_02396.areaCanonBox`: canonical vertex-slab box for vertex `i`.
* `Papers.arxiv_2206_02396.decodeBoxGridPt`: decode column-major index `idx < (M+1)^2` to a
  grid point in `[X0, X0 + W] × [0, Y1]`.

## Main results

* `Papers.arxiv_2206_02396.slab_segment_in_terrain`: every horizontal segment across the slab
  for `t ∈ [slabYLo T i, T.ys i]` lies inside `T.region`.
* `Papers.arxiv_2206_02396.exists_area_grid_witness`: Area Snap-Box Approximation Theorem.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Nearest Strictly Lower Vertices and Vertex-Slab Extensions -/

/-- Largest vertex index `j < i` with `T.ys j < T.ys i`, or `none` if none exists. -/
@[expose] noncomputable def prevLowerIdx (T : Terrain) (i : Fin (T.m + 1)) :
    Option (Fin (T.m + 1)) :=
  let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦ j.val < i.val ∧ T.ys j < T.ys i
  if h : S.Nonempty then some (S.max' h) else none

/-- Smallest vertex index `j > i` with `T.ys j < T.ys i`, or `none` if none exists. -/
@[expose] noncomputable def nextLowerIdx (T : Terrain) (i : Fin (T.m + 1)) :
    Option (Fin (T.m + 1)) :=
  let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦ i.val < j.val ∧ T.ys j < T.ys i
  if h : S.Nonempty then some (S.min' h) else none

theorem prevLowerIdx_spec {T : Terrain} {i jL : Fin (T.m + 1)}
    (h : prevLowerIdx T i = some jL) :
    jL.val < i.val ∧ T.ys jL < T.ys i ∧
    ∀ k : Fin (T.m + 1), jL.val < k.val → k.val ≤ i.val → T.ys i ≤ T.ys k := by
  unfold prevLowerIdx at h; dsimp only at h; split_ifs at h with hne
  simp only [Option.some.injEq] at h; subst h
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  refine ⟨hmem.2.1, hmem.2.2, fun k hjk hki ↦ ?_⟩
  rcases eq_or_lt_of_le hki with heq | hlt
  · rw [show k = i from Fin.ext heq]
  · by_contra hlt_y; push Not at hlt_y
    exact not_le.mpr hjk
      (Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hlt_y⟩))

theorem prevLowerIdx_none_spec {T : Terrain} {i : Fin (T.m + 1)}
    (h : prevLowerIdx T i = none) :
    ∀ k : Fin (T.m + 1), k.val ≤ i.val → T.ys i ≤ T.ys k := by
  unfold prevLowerIdx at h; dsimp only at h; split_ifs at h with hne
  intro k hki; rcases eq_or_lt_of_le hki with heq | hlt
  · rw [show k = i from Fin.ext heq]
  · by_contra hlt_y; push Not at hlt_y
    exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hlt_y⟩⟩

theorem nextLowerIdx_spec {T : Terrain} {i jR : Fin (T.m + 1)}
    (h : nextLowerIdx T i = some jR) :
    i.val < jR.val ∧ T.ys jR < T.ys i ∧
    ∀ k : Fin (T.m + 1), i.val ≤ k.val → k.val < jR.val → T.ys i ≤ T.ys k := by
  unfold nextLowerIdx at h; dsimp only at h; split_ifs at h with hne
  simp only [Option.some.injEq] at h; subst h
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  refine ⟨hmem.2.1, hmem.2.2, fun k hik hkj ↦ ?_⟩
  rcases eq_or_lt_of_le hik with heq | hlt
  · rw [show k = i from Fin.ext heq.symm]
  · by_contra hlt_y; push Not at hlt_y
    exact not_le.mpr hkj
      (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hlt_y⟩))

theorem nextLowerIdx_none_spec {T : Terrain} {i : Fin (T.m + 1)}
    (h : nextLowerIdx T i = none) :
    ∀ k : Fin (T.m + 1), i.val ≤ k.val → T.ys i ≤ T.ys k := by
  unfold nextLowerIdx at h; dsimp only at h; split_ifs at h with hne
  intro k hik; rcases eq_or_lt_of_le hik with heq | hlt
  · rw [show k = i from Fin.ext heq.symm]
  · by_contra hlt_y; push Not at hlt_y
    exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hlt_y⟩⟩

/-- Bottom height of the left wall of vertex `i`'s slab. -/
@[expose] noncomputable def slabYBotL (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  match prevLowerIdx T i with
  | some jL => T.ys jL
  | none => 0

/-- Bottom height of the right wall of vertex `i`'s slab. -/
@[expose] noncomputable def slabYBotR (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  match nextLowerIdx T i with
  | some jR => T.ys jR
  | none => 0

/-- Floor height of vertex `i`'s extended slab. -/
@[expose] noncomputable def slabYLo (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  max (slabYBotL T i) (slabYBotR T i)

/-- Extended left wall `x`-coordinate at height `t` for vertex `i`. -/
@[expose] noncomputable def slabLeftExt (T : Terrain) (i : Fin (T.m + 1)) (t : ℝ) : ℝ :=
  match prevLowerIdx T i with
  | some jL =>
    if h : jL.val + 1 < T.m + 1 then
      let j1 : Fin (T.m + 1) := ⟨jL.val + 1, h⟩
      T.xs jL + ((t - T.ys jL) / (T.ys j1 - T.ys jL)) * (T.xs j1 - T.xs jL)
    else T.leftX
  | none => T.leftX

/-- Extended right wall `x`-coordinate at height `t` for vertex `i`. -/
@[expose] noncomputable def slabRightExt (T : Terrain) (i : Fin (T.m + 1)) (t : ℝ) : ℝ :=
  match nextLowerIdx T i with
  | some jR =>
    if h : 0 < jR.val then
      let j0 : Fin (T.m + 1) := ⟨jR.val - 1, by omega⟩
      T.xs jR - ((t - T.ys jR) / (T.ys j0 - T.ys jR)) * (T.xs jR - T.xs j0)
    else T.rightX
  | none => T.rightX

/-- Extended horizontal slab width `slabRightExt T i t - slabLeftExt T i t`. -/
@[expose] noncomputable def slabWidth (T : Terrain) (i : Fin (T.m + 1)) (t : ℝ) : ℝ :=
  slabRightExt T i t - slabLeftExt T i t

/-- Rate of inward motion `d(slabLeftExt)/dt ≥ 0` along the left wall. -/
@[expose] noncomputable def slabSlopeL (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  match prevLowerIdx T i with
  | some jL =>
    if h : jL.val + 1 < T.m + 1 then
      let j1 : Fin (T.m + 1) := ⟨jL.val + 1, h⟩
      (T.xs j1 - T.xs jL) / (T.ys j1 - T.ys jL)
    else 0
  | none => 0

/-- Rate of inward motion `-d(slabRightExt)/dt ≥ 0` along the right wall. -/
@[expose] noncomputable def slabSlopeR (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  match nextLowerIdx T i with
  | some jR =>
    if h : 0 < jR.val then
      let j0 : Fin (T.m + 1) := ⟨jR.val - 1, by omega⟩
      (T.xs jR - T.xs j0) / (T.ys j0 - T.ys jR)
    else 0
  | none => 0

/-- Combined inward slope `β = slabSlopeL + slabSlopeR ≥ 0`. -/
@[expose] noncomputable def slabBeta (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  slabSlopeL T i + slabSlopeR T i

/-- Intercept `α = slabWidth T i 0`. -/
@[expose] noncomputable def slabAlpha (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  slabWidth T i 0

/-- Canonical optimal height `y* ∈ [slabYLo T i, T.ys i]` maximizing `slabWidth T i t * t`. -/
@[expose] noncomputable def slabYStar (T : Terrain) (i : Fin (T.m + 1)) : ℝ :=
  if slabBeta T i = 0 then T.ys i
  else max (slabYLo T i) (min (T.ys i) (slabAlpha T i / (2 * slabBeta T i)))

/-- Canonical area bounding box `(X0, W_B, Y1)` representing `[X0, X0 + W_B] × [0, Y1]`. -/
@[expose] noncomputable def areaCanonBox (T : Terrain) (i : Fin (T.m + 1)) : ℝ × ℝ × ℝ :=
  let yS := slabYStar T i
  let wS := slabWidth T i yS
  (slabLeftExt T i yS - 3 * wS, 7 * wS, 4 * yS)

/-- Decode column-major grid index `idx < (M + 1) * (M + 1)` in `[X0, X0 + W] × [0, Y1]`. -/
@[expose] noncomputable def decodeBoxGridPt (X0 W Y1 : ℝ) (M idx : ℕ) : Point :=
  let ix := idx / (M + 1)
  let iy := idx % (M + 1)
  mkPt (X0 + (ix : ℝ) * (W / (M : ℝ))) ((iy : ℝ) * (Y1 / (M : ℝ)))

/-- Left slab quantities when `prevLowerIdx T i = none`. -/
theorem slabLeft_of_prev_none {T : Terrain} {i : Fin (T.m + 1)} (h : prevLowerIdx T i = none) :
    slabYBotL T i = 0 ∧ (∀ t, slabLeftExt T i t = T.leftX) ∧ slabSlopeL T i = 0 := by
  refine ⟨by simp [slabYBotL, h], fun t ↦ by simp [slabLeftExt, h], by simp [slabSlopeL, h]⟩

/-- Left slab quantities when `prevLowerIdx T i = some jL` with `h1 : jL.val + 1 < T.m + 1`. -/
theorem slabLeft_of_prev_some {T : Terrain} {i jL : Fin (T.m + 1)}
    (h : prevLowerIdx T i = some jL) (h1 : jL.val + 1 < T.m + 1) :
    let j1 : Fin (T.m + 1) := ⟨jL.val + 1, h1⟩
    slabYBotL T i = T.ys jL ∧
    (∀ t, slabLeftExt T i t =
      T.xs jL + ((t - T.ys jL) / (T.ys j1 - T.ys jL)) * (T.xs j1 - T.xs jL)) ∧
    slabSlopeL T i = (T.xs j1 - T.xs jL) / (T.ys j1 - T.ys jL) := by
  refine ⟨by simp [slabYBotL, h], fun t ↦ by simp [slabLeftExt, h, h1],
    by simp [slabSlopeL, h, h1]⟩

/-- Right slab quantities when `nextLowerIdx T i = none`. -/
theorem slabRight_of_next_none {T : Terrain} {i : Fin (T.m + 1)} (h : nextLowerIdx T i = none) :
    slabYBotR T i = 0 ∧ (∀ t, slabRightExt T i t = T.rightX) ∧ slabSlopeR T i = 0 := by
  refine ⟨by simp [slabYBotR, h], fun t ↦ by simp [slabRightExt, h], by simp [slabSlopeR, h]⟩

/-- Right slab quantities when `nextLowerIdx T i = some jR` with `h1 : 0 < jR.val`. -/
theorem slabRight_of_next_some {T : Terrain} {i jR : Fin (T.m + 1)}
    (h : nextLowerIdx T i = some jR) (h1 : 0 < jR.val) :
    let j0 : Fin (T.m + 1) := ⟨jR.val - 1, by omega⟩
    slabYBotR T i = T.ys jR ∧
    (∀ t, slabRightExt T i t =
      T.xs jR - ((t - T.ys jR) / (T.ys j0 - T.ys jR)) * (T.xs jR - T.xs j0)) ∧
    slabSlopeR T i = (T.xs jR - T.xs j0) / (T.ys j0 - T.ys jR) := by
  refine ⟨by simp [slabYBotR, h], fun t ↦ by simp [slabRightExt, h, h1],
    by simp [slabSlopeR, h, h1]⟩

theorem slabWidth_eq_sub (T : Terrain) (i : Fin (T.m + 1)) (t : ℝ) :
    slabWidth T i t = slabRightExt T i t - slabLeftExt T i t := rfl

theorem slabBeta_eq_add (T : Terrain) (i : Fin (T.m + 1)) :
    slabBeta T i = slabSlopeL T i + slabSlopeR T i := rfl

theorem slabAlpha_eq_width_zero (T : Terrain) (i : Fin (T.m + 1)) :
    slabAlpha T i = slabWidth T i 0 := rfl

theorem slabYStar_of_beta_zero {T : Terrain} {i : Fin (T.m + 1)} (h : slabBeta T i = 0) :
    slabYStar T i = T.ys i := by simp [slabYStar, h]

theorem slabYStar_of_beta_ne_zero {T : Terrain} {i : Fin (T.m + 1)} (h : slabBeta T i ≠ 0) :
    slabYStar T i = max (slabYLo T i) (min (T.ys i) (slabAlpha T i / (2 * slabBeta T i))) := by
  simp [slabYStar, h]

theorem areaCanonBox_eq (T : Terrain) (i : Fin (T.m + 1)) :
    areaCanonBox T i = (slabLeftExt T i (slabYStar T i) - 3 * slabWidth T i (slabYStar T i),
      7 * slabWidth T i (slabYStar T i), 4 * slabYStar T i) := rfl

@[simp] theorem decodeBoxGridPt_zero (X0 W Y1 : ℝ) (M idx : ℕ) :
    (decodeBoxGridPt X0 W Y1 M idx) 0 = X0 + ((idx / (M + 1) : ℕ) : ℝ) * (W / (M : ℝ)) := rfl

@[simp] theorem decodeBoxGridPt_one (X0 W Y1 : ℝ) (M idx : ℕ) :
    (decodeBoxGridPt X0 W Y1 M idx) 1 = ((idx % (M + 1) : ℕ) : ℝ) * (Y1 / (M : ℝ)) := rfl

theorem slabYLo_le (T : Terrain) (i : Fin (T.m + 1)) :
    0 ≤ slabYLo T i ∧ slabYLo T i ≤ T.ys i := by
  unfold slabYLo slabYBotL slabYBotR
  refine ⟨le_max_of_le_left ?_, max_le ?_ ?_⟩
  · cases h : prevLowerIdx T i with
    | none => exact le_refl _ | some jL => exact T.hys_nonneg jL
  · cases h : prevLowerIdx T i with
    | none => exact T.hys_nonneg i | some jL => exact (prevLowerIdx_spec h).2.1.le
  · cases h : nextLowerIdx T i with
    | none => exact T.hys_nonneg i | some jR => exact (nextLowerIdx_spec h).2.1.le

theorem slabSlopeL_nonneg (T : Terrain) (i : Fin (T.m + 1)) : 0 ≤ slabSlopeL T i := by
  unfold slabSlopeL; cases h : prevLowerIdx T i with
  | none => exact le_refl _
  | some jL =>
    obtain ⟨hj_lt, hj_y, hge⟩ := prevLowerIdx_spec h
    have h1 : jL.val + 1 < T.m + 1 := by have := i.isLt; omega
    simp only [h1, ↓reduceDIte]
    have hx := T.hxs (Fin.lt_def.mpr (show jL.val < (⟨jL.val + 1, h1⟩ : Fin _).val by dsimp; omega))
    have hy : T.ys jL < T.ys ⟨jL.val + 1, h1⟩ :=
      lt_of_lt_of_le hj_y (hge ⟨jL.val + 1, h1⟩ (by dsimp; omega) (by dsimp; omega))
    exact div_nonneg (sub_pos.mpr hx).le (sub_pos.mpr hy).le

theorem slabSlopeR_nonneg (T : Terrain) (i : Fin (T.m + 1)) : 0 ≤ slabSlopeR T i := by
  unfold slabSlopeR; cases h : nextLowerIdx T i with
  | none => exact le_refl _
  | some jR =>
    obtain ⟨hj_gt, hj_y, hge⟩ := nextLowerIdx_spec h
    have h1 : 0 < jR.val := by omega
    simp only [h1, ↓reduceDIte]
    have hx := T.hxs (Fin.lt_def.mpr
      (show (⟨jR.val - 1, by omega⟩ : Fin _).val < jR.val by dsimp; omega))
    have hy : T.ys jR < T.ys ⟨jR.val - 1, by omega⟩ :=
      lt_of_lt_of_le hj_y (hge ⟨jR.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    exact div_nonneg (sub_pos.mpr hx).le (sub_pos.mpr hy).le

theorem slabBeta_nonneg (T : Terrain) (i : Fin (T.m + 1)) : 0 ≤ slabBeta T i :=
  add_nonneg (slabSlopeL_nonneg T i) (slabSlopeR_nonneg T i)

theorem slabLeftExt_affine (T : Terrain) (i : Fin (T.m + 1)) (t₁ t₂ : ℝ) :
    slabLeftExt T i t₂ - slabLeftExt T i t₁ = slabSlopeL T i * (t₂ - t₁) := by
  unfold slabLeftExt slabSlopeL; cases h : prevLowerIdx T i with
  | none => simp
  | some jL =>
    obtain ⟨hj_lt, hj_y, hge⟩ := prevLowerIdx_spec h
    have h1 : jL.val + 1 < T.m + 1 := by have := i.isLt; omega
    simp only [h1, ↓reduceDIte]
    have hy : T.ys jL < T.ys ⟨jL.val + 1, h1⟩ :=
      lt_of_lt_of_le hj_y (hge ⟨jL.val + 1, h1⟩ (by dsimp; omega) (by dsimp; omega))
    field_simp [(sub_pos.mpr hy).ne']; ring

theorem slabRightExt_affine (T : Terrain) (i : Fin (T.m + 1)) (t₁ t₂ : ℝ) :
    slabRightExt T i t₁ - slabRightExt T i t₂ = slabSlopeR T i * (t₂ - t₁) := by
  unfold slabRightExt slabSlopeR; cases h : nextLowerIdx T i with
  | none => simp
  | some jR =>
    obtain ⟨hj_gt, hj_y, hge⟩ := nextLowerIdx_spec h
    have h1 : 0 < jR.val := by omega
    simp only [h1, ↓reduceDIte]
    have hy : T.ys jR < T.ys ⟨jR.val - 1, by omega⟩ :=
      lt_of_lt_of_le hj_y (hge ⟨jR.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    field_simp [(sub_pos.mpr hy).ne']; ring

theorem slabWidth_eq_alpha_sub (T : Terrain) (i : Fin (T.m + 1)) (t : ℝ) :
    slabWidth T i t = slabAlpha T i - slabBeta T i * t := by
  have hL := slabLeftExt_affine T i 0 t; have hR := slabRightExt_affine T i 0 t
  unfold slabAlpha slabBeta slabWidth; linarith

theorem slabLeftExt_mono {T : Terrain} {i : Fin (T.m + 1)} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    slabLeftExt T i t₁ ≤ slabLeftExt T i t₂ := by
  nlinarith [slabLeftExt_affine T i t₁ t₂, slabSlopeL_nonneg T i]

theorem slabRightExt_anti {T : Terrain} {i : Fin (T.m + 1)} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    slabRightExt T i t₂ ≤ slabRightExt T i t₁ := by
  nlinarith [slabRightExt_affine T i t₁ t₂, slabSlopeR_nonneg T i]

theorem slabWidth_anti {T : Terrain} {i : Fin (T.m + 1)} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    slabWidth T i t₂ ≤ slabWidth T i t₁ := by
  unfold slabWidth
  linarith [slabLeftExt_mono (T := T) (i := i) h, slabRightExt_anti (T := T) (i := i) h]

private theorem upperEnv_ge_of_edge_knots {T : Terrain} {e : Fin T.m} {x t : ℝ}
    (hx1 : T.xs ⟨e.val, by omega⟩ ≤ x) (hx2 : x ≤ T.xs ⟨e.val + 1, by omega⟩)
    (hy0 : t ≤ T.ys ⟨e.val, by omega⟩) (hy1 : t ≤ T.ys ⟨e.val + 1, by omega⟩) :
    t ≤ T.upperEnv x := by
  rw [T.upperEnv_on_edge e hx1 hx2]
  have hdx : 0 < T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩ :=
    sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp; omega)))
  set u := (x - T.xs ⟨e.val, by omega⟩) / (T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx1) hdx.le
  have hu1 : u ≤ 1 := (div_le_one hdx).mpr (by linarith)
  have hlin : T.ys ⟨e.val, by omega⟩ + (T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩) * u =
      (1 - u) * T.ys ⟨e.val, by omega⟩ + u * T.ys ⟨e.val + 1, by omega⟩ := by ring
  change t ≤ T.ys ⟨e.val, by omega⟩ + (T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩) * u
  rw [hlin]; nlinarith

/-- Helper: every point on `[slabLeftExt T i t, slabRightExt T i t]` at height
`t ∈ [slabYLo T i, T.ys i]` lies inside `T.region` (specifically `T.leftX ≤ x ≤ T.rightX` and
`t ≤ T.upperEnv x`). -/
theorem slab_segment_in_terrain {T : Terrain} {i : Fin (T.m + 1)} {t : ℝ}
    (ht1 : slabYLo T i ≤ t) (ht2 : t ≤ T.ys i) :
    T.leftX ≤ slabLeftExt T i t ∧
    slabLeftExt T i t ≤ T.xs i ∧
    T.xs i ≤ slabRightExt T i t ∧
    slabRightExt T i t ≤ T.rightX ∧
    ∀ x ∈ Icc (slabLeftExt T i t) (slabRightExt T i t), t ≤ T.upperEnv x := by
  -- Left wall bounds and edge evaluation:
  have hL_bounds : T.leftX ≤ slabLeftExt T i t ∧ slabLeftExt T i t ≤ T.xs i ∧
      ∀ x ∈ Icc (slabLeftExt T i t) (T.xs i), t ≤ T.upperEnv x := by
    unfold slabLeftExt
    cases hL : prevLowerIdx T i with
    | none =>
      have hall := prevLowerIdx_none_spec hL
      refine ⟨le_refl _, T.xs_leftX_le i, fun x hx ↦ ?_⟩
      by_cases hxi : x = T.xs i
      · rw [hxi, T.upperEnv_knot]; exact ht2
      · have hxi_lt : x < T.xs i := lt_of_le_of_ne hx.2 hxi
        obtain ⟨e, hx1, hx2⟩ := T.exists_edge_containing hx.1 (hx.2.trans (T.xs_le_rightX i))
        have hx1' : T.xs ⟨e.val, by omega⟩ ≤ x := hx1
        have hx2' : x ≤ T.xs ⟨e.val + 1, by omega⟩ := hx2
        have he0 : e.val ≤ i.val := by
          by_contra hgt; push Not at hgt
          have := T.hxs (Fin.lt_def.mpr (show i.val < e.val by omega) :
            i < ⟨e.val, by omega⟩)
          linarith
        have he1 : e.val + 1 ≤ i.val := by
          by_contra hgt; push Not at hgt
          have heq : e.val = i.val := by omega
          have : T.xs ⟨e.val, by omega⟩ = T.xs i := congrArg T.xs (Fin.ext heq)
          linarith
        exact upperEnv_ge_of_edge_knots hx1' hx2'
          (ht2.trans (hall ⟨e.val, by omega⟩ he0))
          (ht2.trans (hall ⟨e.val + 1, by omega⟩ he1))
    | some jL =>
      obtain ⟨hj_lt, hj_y, hall⟩ := prevLowerIdx_spec hL
      have h1 : jL.val + 1 < T.m + 1 := by have := i.isLt; omega
      simp only [h1, ↓reduceDIte]
      set j1 : Fin (T.m + 1) := ⟨jL.val + 1, h1⟩
      have hj_lo : T.ys jL ≤ t := (le_max_left _ _).trans ht1 |> fun h ↦ by
        unfold slabYBotL at h; rw [hL] at h; exact h
      have hj1_ge : T.ys i ≤ T.ys j1 := hall j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)
      have hdy : 0 < T.ys j1 - T.ys jL := by linarith
      have hdx : 0 < T.xs j1 - T.xs jL :=
        sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp [j1]; omega)))
      set s := (t - T.ys jL) / (T.ys j1 - T.ys jL)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hj_lo) hdy.le
      have hs1 : s ≤ 1 := (div_le_one hdy).mpr (by linarith)
      set xL := T.xs jL + s * (T.xs j1 - T.xs jL)
      have hxL_ge : T.xs jL ≤ xL := by dsimp only [xL]; nlinarith
      have hxL_le : xL ≤ T.xs j1 := by dsimp only [xL]; nlinarith
      have hj1_le_i : T.xs j1 ≤ T.xs i := by
        rcases eq_or_lt_of_le (show j1.val ≤ i.val by dsimp [j1]; omega) with heq | hlt
        · rw [show j1 = i from Fin.ext heq]
        · exact (T.hxs (Fin.lt_def.mpr hlt)).le
      refine ⟨(T.xs_leftX_le jL).trans hxL_ge, hxL_le.trans hj1_le_i, fun x hx ↦ ?_⟩
      by_cases hx_on_e : x ≤ T.xs j1
      · have he : jL.val < T.m := by omega
        rw [T.upperEnv_on_edge ⟨jL.val, he⟩ (hxL_ge.trans hx.1) hx_on_e]
        have hlin : T.ys jL + (T.ys j1 - T.ys jL) * ((x - T.xs jL) / (T.xs j1 - T.xs jL)) ≥ t := by
          have hx_ge : s * (T.xs j1 - T.xs jL) ≤ x - T.xs jL := by linarith [hx.1]
          have hs_le : s ≤ (x - T.xs jL) / (T.xs j1 - T.xs jL) := (le_div_iff₀ hdx).mpr hx_ge
          have ht_eq : T.ys jL + (T.ys j1 - T.ys jL) * s = t := by
            dsimp only [s]; field_simp [hdy.ne']; ring
          nlinarith
        exact hlin
      · push Not at hx_on_e
        by_cases hxi : x = T.xs i
        · rw [hxi, T.upperEnv_knot]; exact ht2
        · have hxi_lt : x < T.xs i := lt_of_le_of_ne hx.2 hxi
          obtain ⟨e, hx1, hx2⟩ := T.exists_edge_containing ((T.xs_leftX_le jL).trans
            (hxL_ge.trans hx.1)) (hx.2.trans (T.xs_le_rightX i))
          have hx1' : T.xs ⟨e.val, by omega⟩ ≤ x := hx1
          have hx2' : x ≤ T.xs ⟨e.val + 1, by omega⟩ := hx2
          have he_gt : jL.val < e.val := by
            by_contra hle; push Not at hle
            have : T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs j1 := by
              rcases eq_or_lt_of_le (show e.val + 1 ≤ j1.val by dsimp [j1]; omega) with heq | hlt
              · rw [show (⟨e.val + 1, by omega⟩ : Fin (T.m + 1)) = j1 from Fin.ext heq]
              · exact (T.hxs (Fin.lt_def.mpr hlt)).le
            linarith
          have he1 : e.val + 1 ≤ i.val := by
            by_contra hgt; push Not at hgt
            have : T.xs i ≤ T.xs ⟨e.val, by omega⟩ := by
              rcases eq_or_lt_of_le (show i.val ≤ e.val by omega) with heq | hlt
              · rw [show i = ⟨e.val, by omega⟩ from Fin.ext heq]
              · exact (T.hxs (Fin.lt_def.mpr hlt)).le
            linarith
          exact upperEnv_ge_of_edge_knots hx1' hx2'
            (ht2.trans (hall ⟨e.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)))
            (ht2.trans (hall ⟨e.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)))
  -- Right wall bounds and edge evaluation (symmetric):
  have hR_bounds : T.xs i ≤ slabRightExt T i t ∧ slabRightExt T i t ≤ T.rightX ∧
      ∀ x ∈ Icc (T.xs i) (slabRightExt T i t), t ≤ T.upperEnv x := by
    unfold slabRightExt
    cases hR : nextLowerIdx T i with
    | none =>
      have hall := nextLowerIdx_none_spec hR
      refine ⟨T.xs_le_rightX i, le_refl _, fun x hx ↦ ?_⟩
      by_cases hxi : x = T.xs i
      · rw [hxi, T.upperEnv_knot]; exact ht2
      · have hxi_gt : T.xs i < x := lt_of_le_of_ne hx.1 (Ne.symm hxi)
        obtain ⟨e, hx1, hx2⟩ := T.exists_edge_containing ((T.xs_leftX_le i).trans hx.1) hx.2
        have hx1' : T.xs ⟨e.val, by omega⟩ ≤ x := hx1
        have hx2' : x ≤ T.xs ⟨e.val + 1, by omega⟩ := hx2
        have he0 : i.val ≤ e.val := by
          by_contra hlt; push Not at hlt
          have : T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs i := by
            rcases eq_or_lt_of_le (show e.val + 1 ≤ i.val by omega) with heq | hlt'
            · rw [show (⟨e.val + 1, by omega⟩ : Fin (T.m + 1)) = i from Fin.ext heq]
            · exact (T.hxs (Fin.lt_def.mpr hlt')).le
          linarith
        exact upperEnv_ge_of_edge_knots hx1' hx2'
          (ht2.trans (hall ⟨e.val, by omega⟩ he0))
          (ht2.trans (hall ⟨e.val + 1, by omega⟩ (by dsimp; omega)))
    | some jR =>
      obtain ⟨hj_gt, hj_y, hall⟩ := nextLowerIdx_spec hR
      have h1 : 0 < jR.val := by omega
      simp only [h1, ↓reduceDIte]
      set j0 : Fin (T.m + 1) := ⟨jR.val - 1, by omega⟩
      have hj_lo : T.ys jR ≤ t := (le_max_right _ _).trans ht1 |> fun h ↦ by
        unfold slabYBotR at h; rw [hR] at h; exact h
      have hj0_ge : T.ys i ≤ T.ys j0 := hall j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
      have hdy : 0 < T.ys j0 - T.ys jR := by linarith
      have hdx : 0 < T.xs jR - T.xs j0 :=
        sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp [j0]; omega)))
      set s := (t - T.ys jR) / (T.ys j0 - T.ys jR)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hj_lo) hdy.le
      have hs1 : s ≤ 1 := (div_le_one hdy).mpr (by linarith)
      set xR := T.xs jR - s * (T.xs jR - T.xs j0)
      have hxR_ge : T.xs j0 ≤ xR := by dsimp only [xR]; nlinarith
      have hxR_le : xR ≤ T.xs jR := by dsimp only [xR]; nlinarith
      have hi_le_j0 : T.xs i ≤ T.xs j0 := by
        rcases eq_or_lt_of_le (show i.val ≤ j0.val by dsimp [j0]; omega) with heq | hlt
        · rw [show i = j0 from Fin.ext heq]
        · exact (T.hxs (Fin.lt_def.mpr hlt)).le
      refine ⟨hi_le_j0.trans hxR_ge, hxR_le.trans (T.xs_le_rightX jR), fun x hx ↦ ?_⟩
      by_cases hx_on_e : T.xs j0 ≤ x
      · have he : jR.val - 1 < T.m := by have := jR.isLt; omega
        have heq_next : (⟨jR.val - 1 + 1, by omega⟩ : Fin (T.m + 1)) = jR :=
          Fin.ext (by dsimp; omega)
        rw [T.upperEnv_on_edge ⟨jR.val - 1, he⟩ hx_on_e (heq_next.symm ▸ hx.2.trans hxR_le)]
        simp only [heq_next]
        have hx_le : x - T.xs j0 ≤ (1 - s) * (T.xs jR - T.xs j0) := by linarith [hx.2]
        have hu_le : (x - T.xs j0) / (T.xs jR - T.xs j0) ≤ 1 - s := (div_le_iff₀ hdx).mpr hx_le
        have ht_eq : T.ys j0 + (T.ys jR - T.ys j0) * (1 - s) = t := by
          dsimp only [s]; field_simp [hdy.ne']; ring
        change t ≤ T.ys j0 + (T.ys jR - T.ys j0) * ((x - T.xs j0) / (T.xs jR - T.xs j0))
        nlinarith
      · push Not at hx_on_e
        by_cases hxi : x = T.xs i
        · rw [hxi, T.upperEnv_knot]; exact ht2
        · have hxi_gt : T.xs i < x := lt_of_le_of_ne hx.1 (Ne.symm hxi)
          obtain ⟨e, hx1, hx2⟩ := T.exists_edge_containing ((T.xs_leftX_le i).trans hx.1)
            ((hx.2.trans hxR_le).trans (T.xs_le_rightX jR))
          have hx1' : T.xs ⟨e.val, by omega⟩ ≤ x := hx1
          have hx2' : x ≤ T.xs ⟨e.val + 1, by omega⟩ := hx2
          have he0 : i.val ≤ e.val := by
            by_contra hlt; push Not at hlt
            have : T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs i := by
              rcases eq_or_lt_of_le (show e.val + 1 ≤ i.val by omega) with heq | hlt'
              · rw [show (⟨e.val + 1, by omega⟩ : Fin (T.m + 1)) = i from Fin.ext heq]
              · exact (T.hxs (Fin.lt_def.mpr hlt')).le
            linarith
          have he1 : e.val + 1 < jR.val := by
            by_contra hge; push Not at hge
            have : T.xs j0 ≤ T.xs ⟨e.val, by omega⟩ := by
              rcases eq_or_lt_of_le (show j0.val ≤ e.val by dsimp [j0]; omega) with heq | hlt'
              · rw [show j0 = ⟨e.val, by omega⟩ from Fin.ext heq]
              · exact (T.hxs (Fin.lt_def.mpr hlt')).le
            linarith
          exact upperEnv_ge_of_edge_knots hx1' hx2'
            (ht2.trans (hall ⟨e.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)))
            (ht2.trans (hall ⟨e.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)))
  refine ⟨hL_bounds.1, hL_bounds.2.1, hR_bounds.1, hR_bounds.2.1, fun x hx ↦ ?_⟩
  rcases le_total x (T.xs i) with hle | hge
  · exact hL_bounds.2.2 x ⟨hx.1, hle⟩
  · exact hR_bounds.2.2 x ⟨hge, hx.2⟩

theorem slabYStar_mem (T : Terrain) (i : Fin (T.m + 1)) :
    slabYStar T i ∈ Icc (slabYLo T i) (T.ys i) := by
  have ⟨_, hle⟩ := slabYLo_le T i
  unfold slabYStar
  split_ifs with hb
  · exact ⟨hle, le_refl _⟩
  · exact ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

/-- Every valid slab horizontal segment yields a right triangle inside `T.region`, bounding
`slabWidth T i t * t ≤ 2 * maxKGonArea T k` for `k ≥ 3`. -/
theorem slabWidth_mul_le_two_maxArea {T : Terrain} {k : ℕ} (hk : 3 ≤ k)
    {i : Fin (T.m + 1)} {t : ℝ} (ht1 : slabYLo T i ≤ t) (ht2 : t ≤ T.ys i) :
    slabWidth T i t * t ≤ 2 * maxKGonArea T k := by
  have hseg := slab_segment_in_terrain ht1 ht2
  have hw_nn : 0 ≤ slabWidth T i t := by unfold slabWidth; linarith [hseg.2.1, hseg.2.2.1]
  have ht_nn : 0 ≤ t := (slabYLo_le T i).1.trans ht1
  by_cases hzero : slabWidth T i t = 0 ∨ t = 0
  · have hA0 : 0 ≤ maxKGonArea T k := by
      have h0 : polyArea [] = 0 := polyArea_nil
      exact h0 ▸ polyArea_le_maxKGon (k := k) ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩
    rcases hzero with hw | ht
    · rw [hw, zero_mul]; linarith
    · rw [ht, mul_zero]; linarith
  · push Not at hzero
    have hw_pos : 0 < slabWidth T i t := lt_of_le_of_ne hw_nn (Ne.symm hzero.1)
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm hzero.2)
    set xL := slabLeftExt T i t
    set xR := slabRightExt T i t
    let tri := [mkPt xL 0, mkPt xR 0, mkPt xL t]
    have htri_ccw : IsCCWConvex tri := by
      refine Or.inr ⟨by simp [tri], fun a b c hab hbc ↦ ?_⟩
      have ha : a.val = 0 := by
        have := a.isLt; have := b.isLt; have := c.isLt; simp [tri] at *; omega
      have hb : b.val = 1 := by
        have := a.isLt; have := b.isLt; have := c.isLt; simp [tri] at *; omega
      have hc : c.val = 2 := by
        have := a.isLt; have := b.isLt; have := c.isLt; simp [tri] at *; omega
      have : a = ⟨0, by simp [tri]⟩ := Fin.ext ha
      have : b = ⟨1, by simp [tri]⟩ := Fin.ext hb
      have : c = ⟨2, by simp [tri]⟩ := Fin.ext hc
      subst_vars
      simp only [tri, cross2_eq_det, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ, mkPt_zero, mkPt_one]
      unfold slabWidth at hw_pos; nlinarith
    have htri_reg : convexHull ℝ {p | p ∈ tri} ⊆ T.region := by
      have hbox : convexHull ℝ {p | p ∈ tri} ⊆
          {p : Point | xL ≤ p 0 ∧ p 0 ≤ xR ∧ 0 ≤ p 1 ∧ p 1 ≤ t} := by
        refine convexHull_min (fun p hp ↦ ?_) ?_
        · simp only [Set.mem_ofPred_eq, tri, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;>
            exact ⟨by simp only [mkPt_zero]; linarith, by simp only [mkPt_zero]; linarith,
              by simp only [mkPt_one]; linarith, by simp only [mkPt_one]; linarith⟩
        · intro a ha b hb u v hu hv huv
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
          rcases ha with ⟨ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb1, hb2, hb3, hb4⟩
          have h1 : u * xL + v * xL = xL := by rw [← add_mul, huv, one_mul]
          have h2 : u * xR + v * xR = xR := by rw [← add_mul, huv, one_mul]
          have h3 : u * t + v * t = t := by rw [← add_mul, huv, one_mul]
          refine ⟨by linarith [mul_le_mul_of_nonneg_left ha1 hu,
              mul_le_mul_of_nonneg_left hb1 hv],
            by linarith [mul_le_mul_of_nonneg_left ha2 hu, mul_le_mul_of_nonneg_left hb2 hv],
            by nlinarith,
            by linarith [mul_le_mul_of_nonneg_left ha4 hu, mul_le_mul_of_nonneg_left hb4 hv]⟩
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := hbox hp
      exact ⟨hseg.1.trans h1, h2.trans hseg.2.2.2.1, h3, h4.trans (hseg.2.2.2.2 (p 0) ⟨h1, h2⟩)⟩
    have htri_valid : IsConvexPolygonInTerrain T k tri := ⟨by simp [tri]; omega, htri_ccw, htri_reg⟩
    have harea : polyArea tri = slabWidth T i t * t / 2 := by
      dsimp only [tri]
      rw [polyArea_three, triangleArea_eq_half_abs_cross2, cross2_eq_det]
      simp only [mkPt_zero, mkPt_one]
      have heq : (xR - xL) * (t - 0) - (0 - 0) * (xL - xL) = (xR - xL) * t := by ring
      rw [heq, abs_of_pos (mul_pos (show 0 < xR - xL from hw_pos) ht_pos)]; rfl
    have hle := polyArea_le_maxKGon htri_valid
    linarith

/-! ## Section 2: Area Snap-Box Approximation Theorem -/

/-- Superlevel component containment: for any `y ∈ (0, H_Q]` achieved by a polygon `Q ⊆ T.region`,
there is a vertex `i : Fin (T.m + 1)` with `slabYLo T i ≤ y ≤ T.ys i` whose slab `[slabLeftExt,
slabRightExt]` at height `y` contains the entire horizontal slice of `Q` at height `y`. -/
theorem exists_slab_for_slice {T : Terrain} {xL0 xR0 y : ℝ}
    (hx_le : xL0 ≤ xR0) (hleft : T.leftX ≤ xL0) (hright : xR0 ≤ T.rightX)
    (hy_pos : 0 < y) (hseg : ∀ x ∈ Icc xL0 xR0, y ≤ T.upperEnv x) :
    ∃ i : Fin (T.m + 1),
      slabYLo T i ≤ y ∧ y ≤ T.ys i ∧
      slabLeftExt T i y ≤ xL0 ∧ xR0 ≤ slabRightExt T i y := by
  -- Find maximal terrain-vertex index range `[idxL, idxR]` whose `x`-interval covers `[xL0, xR0]`
  -- with `T.upperEnv ≥ y` everywhere on `[xL_max, xR_max]`:
  -- Let `L_bad := {j | T.xs j < xL0 ∧ T.ys j < y}` and `R_bad := {j | xR0 < T.xs j ∧ T.ys j < y}`:
  let Lbad := Finset.univ.filter fun j : Fin (T.m + 1) ↦ T.xs j < xL0 ∧ T.ys j < y
  let Rbad := Finset.univ.filter fun j : Fin (T.m + 1) ↦ xR0 < T.xs j ∧ T.ys j < y
  -- Define `kMin` (first vertex after `Lbad`) and `kMax` (last vertex before `Rbad`):
  let kMin : ℕ := if h : Lbad.Nonempty then (Lbad.max' h).val + 1 else 0
  let kMax : ℕ := if h : Rbad.Nonempty then (Rbad.min' h).val - 1 else T.m
  -- Show `kMin ≤ kMax` (i.e. there is at least one vertex `k ∈ [kMin, kMax]`):
  have hkMin_le : kMin ≤ kMax := by
    by_cases hL : Lbad.Nonempty <;> by_cases hR : Rbad.Nonempty
    · simp only [kMin, kMax, hL, hR, ↓reduceDIte]
      set jL := Lbad.max' hL
      set jR := Rbad.min' hR
      have hjL := (Finset.mem_filter.mp (Lbad.max'_mem hL)).2
      have hjR := (Finset.mem_filter.mp (Rbad.min'_mem hR)).2
      have hlt_LR : jL.val < jR.val := by
        by_contra hge; push Not at hge
        have : T.xs jR ≤ T.xs jL := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [show jR = jL from Fin.ext heq]
          · exact (T.hxs (Fin.lt_def.mpr hlt)).le
        linarith
      -- Cannot have `jR.val = jL.val + 1` (since `[xL0, xR0]` lies inside edge `(jL, jR)` where
      -- both endpoints have `y < y`, contradicting `y ≤ T.upperEnv xL0`!):
      have hne_adj : jL.val + 1 ≠ jR.val := by
        intro hadj
        have he : jL.val < T.m := by have := jR.isLt; omega
        have heq : (⟨jL.val + 1, by omega⟩ : Fin (T.m + 1)) = jR := Fin.ext hadj
        have heval := T.upperEnv_on_edge ⟨jL.val, he⟩ hjL.1.le
          (heq.symm ▸ (hx_le.trans_lt hjR.1).le)
        rw [heq] at heval
        have hdx : 0 < T.xs jR - T.xs jL := sub_pos.mpr (hjL.1.trans (hx_le.trans_lt hjR.1))
        set u := (xL0 - T.xs jL) / (T.xs jR - T.xs jL)
        have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hjL.1.le) hdx.le
        have hu1 : u ≤ 1 := (div_le_one hdx).mpr (by linarith [hjR.1])
        have hlin : T.ys jL + (T.ys jR - T.ys jL) * u = (1 - u) * T.ys jL + u * T.ys jR := by ring
        have hlt_y : T.upperEnv xL0 < y := by
          rw [heval]
          change T.ys jL + (T.ys jR - T.ys jL) * u < y
          rw [hlin]
          by_cases hu : u = 0
          · rw [hu]; linarith [hjL.2]
          · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
            have h1 : (1 - u) * T.ys jL ≤ (1 - u) * y :=
              mul_le_mul_of_nonneg_left hjL.2.le (sub_nonneg.mpr hu1)
            have h2 : u * T.ys jR < u * y := mul_lt_mul_of_pos_left hjR.2 hup
            linarith
        linarith [hseg xL0 ⟨le_refl _, hx_le⟩]
      omega
    · simp only [kMin, kMax, hL, hR, ↓reduceDIte]
      have hjL := (Finset.mem_filter.mp (Lbad.max'_mem hL)).2
      have hlt_m : (Lbad.max' hL).val < T.m := by
        by_contra hge
        have heq : Lbad.max' hL = ⟨T.m, by omega⟩ :=
          Fin.ext (by dsimp; have := (Lbad.max' hL).isLt; omega)
        have : T.xs (Lbad.max' hL) = T.rightX := by rw [heq]; rfl
        linarith [hjL.1, hx_le, hright]
      omega
    · simp only [kMin, kMax, hL, hR, ↓reduceDIte]; omega
    · simp only [kMin, kMax, hL, hR, ↓reduceDIte]; omega
  have hkMax_le : kMax ≤ T.m := by
    dsimp only [kMax]; split_ifs with hR
    · have := (Rbad.min' hR).isLt; omega
    · exact le_refl _
  -- Every vertex `k ∈ [kMin, kMax]` has `y ≤ T.ys k`!
  have hV_ge : ∀ k : Fin (T.m + 1), kMin ≤ k.val → k.val ≤ kMax → y ≤ T.ys k := by
    intro k hk1 hk2
    by_contra hlt; push Not at hlt
    rcases lt_or_ge (T.xs k) xL0 with hkl | hkge
    · have hmem : k ∈ Lbad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hlt⟩
      have hne : Lbad.Nonempty := ⟨k, hmem⟩
      simp only [kMin, hne, ↓reduceDIte] at hk1
      have := Lbad.le_max' k hmem
      exact not_le.mpr (show k.val < (Lbad.max' hne).val + 1 by omega) hk1
    · rcases lt_or_ge xR0 (T.xs k) with hkr | hkle
      · have hmem : k ∈ Rbad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr, hlt⟩
        have hne : Rbad.Nonempty := ⟨k, hmem⟩
        simp only [kMax, hne, ↓reduceDIte] at hk2
        have hmin_le := Rbad.min'_le k hmem
        have hpos : 0 < (Rbad.min' hne).val := by
          by_contra h0
          have heq : Rbad.min' hne = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          have h1 := (Finset.mem_filter.mp (Rbad.min'_mem hne)).2.1
          have hleft_eq : T.leftX = T.xs ⟨0, by omega⟩ := rfl
          rw [heq] at h1; linarith [hleft, hx_le, hleft_eq]
        omega
      · have := hseg (T.xs k) ⟨hkge, hkle⟩
        rw [T.upperEnv_knot] at this; linarith
  -- Pick `i ∈ V := {k | kMin ≤ k ≤ kMax}` minimizing `T.ys i`!
  let V := Finset.univ.filter fun k : Fin (T.m + 1) ↦ kMin ≤ k.val ∧ k.val ≤ kMax
  have hV_ne : V.Nonempty :=
    ⟨⟨kMin, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hkMin_le⟩⟩
  obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image V T.ys hV_ne
  have hi_bounds := (Finset.mem_filter.mp hi_mem).2
  have hy_le_i : y ≤ T.ys i := hV_ge i hi_bounds.1 hi_bounds.2
  -- Show `prevLowerIdx T i`:
  have hL_match : slabYBotL T i ≤ y ∧ slabLeftExt T i y ≤ xL0 := by
    by_cases hL : Lbad.Nonempty
    · set jL := Lbad.max' hL
      have hjL := (Finset.mem_filter.mp (Lbad.max'_mem hL)).2
      have hjL_lt : jL.val < i.val := by
        simp only [kMin, hL, ↓reduceDIte] at hi_bounds; omega
      have hprev : prevLowerIdx T i = some jL := by
        unfold prevLowerIdx; dsimp only
        have hne_p : (Finset.univ.filter fun j : Fin (T.m + 1) ↦
            j.val < i.val ∧ T.ys j < T.ys i).Nonempty :=
          ⟨jL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL_lt, hjL.2.trans_le hy_le_i⟩⟩
        simp only [hne_p, ↓reduceDIte]; congr 1
        refine le_antisymm ?_ (Finset.le_max' _ jL
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL_lt, hjL.2.trans_le hy_le_i⟩))
        refine Finset.max'_le _ _ _ fun k hk ↦ ?_
        obtain ⟨hk_lt, hk_y⟩ := (Finset.mem_filter.mp hk).2
        by_contra hgt; push Not at hgt
        have hk_inV : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [kMin, hL, ↓reduceDIte]; exact hgt, hk_lt.le.trans hi_bounds.2⟩
        linarith [hi_min k hk_inV]
      refine ⟨by unfold slabYBotL; rw [hprev]; exact hjL.2.le, ?_⟩
      unfold slabLeftExt; rw [hprev]
      have h1 : jL.val + 1 < T.m + 1 := by have := i.isLt; omega
      simp only [h1, ↓reduceDIte]
      set j1 : Fin (T.m + 1) := ⟨jL.val + 1, h1⟩
      have hj1_ge : y ≤ T.ys j1 := hV_ge j1 (by simp only [kMin, hL, ↓reduceDIte]; rfl)
        (by dsimp [j1]; omega)
      have hdy : 0 < T.ys j1 - T.ys jL := by linarith [hjL.2]
      by_cases hx1 : T.xs j1 ≤ xL0
      · have hs1 : (y - T.ys jL) / (T.ys j1 - T.ys jL) ≤ 1 :=
          (div_le_one hdy).mpr (by linarith)
        have hdx : 0 < T.xs j1 - T.xs jL :=
          sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp [j1]; omega)))
        nlinarith
      · push Not at hx1
        have he : jL.val < T.m := by omega
        have heval := T.upperEnv_on_edge ⟨jL.val, he⟩ hjL.1.le hx1.le
        have hge := hseg xL0 ⟨le_refl _, hx_le⟩
        rw [heval] at hge
        have hdx : 0 < T.xs j1 - T.xs jL :=
          sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp [j1]; omega)))
        have hmul : (y - T.ys jL) * (T.xs j1 - T.xs jL) ≤
            (T.ys j1 - T.ys jL) * (xL0 - T.xs jL) := by
          have := mul_le_mul_of_nonneg_right hge hdx.le
          have hsimp : (T.ys jL + (T.ys j1 - T.ys jL) * ((xL0 - T.xs jL) / (T.xs j1 - T.xs jL))) *
              (T.xs j1 - T.xs jL) =
              T.ys jL * (T.xs j1 - T.xs jL) + (T.ys j1 - T.ys jL) * (xL0 - T.xs jL) := by
            field_simp [hdx.ne']
          change y * (T.xs j1 - T.xs jL) ≤ _ at this
          rw [hsimp] at this; linarith
        have hdiv : (y - T.ys jL) / (T.ys j1 - T.ys jL) * (T.xs j1 - T.xs jL) ≤ xL0 - T.xs jL := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdy]; linarith
        linarith
    · have hprev : prevLowerIdx T i = none := by
        unfold prevLowerIdx; dsimp only
        rw [dite_eq_right]
        rintro ⟨k, hk⟩
        obtain ⟨hk_lt, hk_y⟩ := (Finset.mem_filter.mp hk).2
        have hk_inV : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp only [kMin, hL, ↓reduceDIte]; exact Nat.zero_le _, hk_lt.le.trans hi_bounds.2⟩
        linarith [hi_min k hk_inV]
      exact ⟨by unfold slabYBotL; rw [hprev]; exact hy_pos.le,
        by unfold slabLeftExt; rw [hprev]; exact hleft⟩
  -- Symmetric right wall match:
  have hR_match : slabYBotR T i ≤ y ∧ xR0 ≤ slabRightExt T i y := by
    by_cases hR : Rbad.Nonempty
    · set jR := Rbad.min' hR
      have hjR := (Finset.mem_filter.mp (Rbad.min'_mem hR)).2
      have hjR_pos : 0 < jR.val := by
        by_contra h0
        have heq : jR = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have h1 : xR0 < T.xs jR := hjR.1
        have hleft_eq : T.leftX = T.xs ⟨0, by omega⟩ := rfl
        rw [heq] at h1; linarith [hleft, hx_le, hleft_eq]
      have hjR_gt : i.val < jR.val := by
        simp only [kMax, hR, ↓reduceDIte] at hi_bounds; omega
      have hnext : nextLowerIdx T i = some jR := by
        unfold nextLowerIdx; dsimp only
        have hne_n : (Finset.univ.filter fun j : Fin (T.m + 1) ↦
            i.val < j.val ∧ T.ys j < T.ys i).Nonempty :=
          ⟨jR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjR_gt, hjR.2.trans_le hy_le_i⟩⟩
        simp only [hne_n, ↓reduceDIte]; congr 1
        refine le_antisymm (Finset.min'_le _ jR
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjR_gt, hjR.2.trans_le hy_le_i⟩)) ?_
        refine Finset.le_min' _ _ _ fun k hk ↦ ?_
        obtain ⟨hk_gt, hk_y⟩ := (Finset.mem_filter.mp hk).2
        by_contra hlt; push Not at hlt
        have hk_inV : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hi_bounds.1.trans hk_gt.le, by simp only [kMax, hR, ↓reduceDIte]; omega⟩
        linarith [hi_min k hk_inV]
      refine ⟨by unfold slabYBotR; rw [hnext]; exact hjR.2.le, ?_⟩
      unfold slabRightExt; rw [hnext]
      simp only [hjR_pos, ↓reduceDIte]
      set j0 : Fin (T.m + 1) := ⟨jR.val - 1, by omega⟩
      have hj0_ge : y ≤ T.ys j0 := hV_ge j0 (by dsimp [j0]; omega)
        (by simp only [kMax, hR, ↓reduceDIte]; rfl)
      have hdy : 0 < T.ys j0 - T.ys jR := by linarith [hjR.2]
      by_cases hx0 : xR0 ≤ T.xs j0
      · have hs1 : (y - T.ys jR) / (T.ys j0 - T.ys jR) ≤ 1 :=
          (div_le_one hdy).mpr (by linarith)
        have hdx : 0 < T.xs jR - T.xs j0 :=
          sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp [j0]; omega)))
        nlinarith
      · push Not at hx0
        have he : jR.val - 1 < T.m := by have := jR.isLt; omega
        have heq_next : (⟨jR.val - 1 + 1, by omega⟩ : Fin (T.m + 1)) = jR :=
          Fin.ext (by dsimp; omega)
        have heval := T.upperEnv_on_edge ⟨jR.val - 1, he⟩ hx0.le (heq_next.symm ▸ hjR.1.le)
        simp only [heq_next] at heval
        have hge := hseg xR0 ⟨hx_le, le_refl _⟩
        rw [heval] at hge
        have hdx : 0 < T.xs jR - T.xs j0 :=
          sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp [j0]; omega)))
        have hmul : (y - T.ys jR) * (T.xs jR - T.xs j0) ≤
            (T.ys j0 - T.ys jR) * (T.xs jR - xR0) := by
          have := mul_le_mul_of_nonneg_right hge hdx.le
          have hsimp : (T.ys j0 + (T.ys jR - T.ys j0) * ((xR0 - T.xs j0) / (T.xs jR - T.xs j0))) *
              (T.xs jR - T.xs j0) =
              T.ys j0 * (T.xs jR - T.xs j0) + (T.ys jR - T.ys j0) * (xR0 - T.xs j0) := by
            field_simp [hdx.ne']
          change y * (T.xs jR - T.xs j0) ≤ _ at this
          rw [hsimp] at this; linarith
        have hdiv : (y - T.ys jR) / (T.ys j0 - T.ys jR) * (T.xs jR - T.xs j0) ≤ T.xs jR - xR0 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdy]; linarith
        linarith
    · have hnext : nextLowerIdx T i = none := by
        unfold nextLowerIdx; dsimp only
        rw [dite_eq_right]
        rintro ⟨k, hk⟩
        obtain ⟨hk_gt, hk_y⟩ := (Finset.mem_filter.mp hk).2
        have hk_inV : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hi_bounds.1.trans hk_gt.le, by simp only [kMax, hR, ↓reduceDIte]; omega⟩
        linarith [hi_min k hk_inV]
      exact ⟨by unfold slabYBotR; rw [hnext]; exact hy_pos.le,
        by unfold slabRightExt; rw [hnext]; exact hright⟩
  exact ⟨i, max_le hL_match.1 hR_match.1, hy_le_i, hL_match.2, hR_match.2⟩

/-- Helper: column-major decoding of strictly increasing indices `idxs` (`< (M+1)^2`) is
`IsLexSorted` whenever `0 < W` and `0 < Y1` and `0 < M`. -/
theorem isLexSorted_map_decodeBoxGridPt {X0 W Y1 : ℝ} {M : ℕ}
    (hW : 0 < W) (hY : 0 < Y1) (hM : 0 < M) {idxs : List ℕ}
    (hsort : idxs.Pairwise (· < ·)) :
    IsLexSorted (idxs.map (decodeBoxGridPt X0 W Y1 M)) := by
  rw [isLexSorted_iff_pairwise]
  rw [List.pairwise_map]
  refine hsort.imp fun {a b} hab ↦ ?_
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdx : 0 < W / (M : ℝ) := div_pos hW hM_pos
  have hdy : 0 < Y1 / (M : ℝ) := div_pos hY hM_pos
  have hdiv_le : a / (M + 1) ≤ b / (M + 1) := Nat.div_le_div_right hab.le
  rcases lt_or_eq_of_le hdiv_le with hlt | heq
  · left
    simp only [decodeBoxGridPt, mkPt_zero]
    have hlt_r : ((a / (M + 1) : ℕ) : ℝ) < ((b / (M + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith
  · right
    have hmod_lt : a % (M + 1) < b % (M + 1) := by
      have ha := Nat.div_add_mod a (M + 1)
      have hb := Nat.div_add_mod b (M + 1)
      rw [heq] at ha; omega
    refine ⟨by simp [decodeBoxGridPt, heq], ?_⟩
    simp only [decodeBoxGridPt, mkPt_one]
    have hlt_r : ((a % (M + 1) : ℕ) : ℝ) < ((b % (M + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hmod_lt
    nlinarith

/-- Deduplicate and sort a list of `ℕ` in strictly increasing order (`Pairwise (· < ·)`). -/
private def natInsertDedup (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a < b then a :: b :: bs else if a = b then b :: bs else b :: natInsertDedup a bs

private def natSortDedup : List ℕ → List ℕ
  | [] => []
  | a :: as => natInsertDedup a (natSortDedup as)

private theorem natInsertDedup_spec (a : ℕ) {bs : List ℕ} (hbs : bs.Pairwise (· < ·)) :
    (natInsertDedup a bs).Pairwise (· < ·) ∧
    (natInsertDedup a bs).length ≤ bs.length + 1 ∧
    ∀ x, x ∈ natInsertDedup a bs ↔ x = a ∨ x ∈ bs := by
  induction bs with
  | nil => exact ⟨by simp [natInsertDedup], by simp [natInsertDedup], by simp [natInsertDedup]⟩
  | cons b rest ih =>
    have hrest := (List.pairwise_cons.mp hbs).2
    have hb_lt := (List.pairwise_cons.mp hbs).1
    unfold natInsertDedup
    split_ifs with hlt heq
    · refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hbs⟩, by simp, fun x ↦ by simp⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hlt
      · exact hlt.trans (hb_lt y hy')
    · subst heq; exact ⟨hbs, by simp, fun x ↦ by simp⟩
    · have hba : b < a := by omega
      obtain ⟨h1, h2, h3⟩ := ih hrest
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, h1⟩, by simp; omega, fun x ↦ ?_⟩
      · rcases (h3 y).mp hy with rfl | hy'
        · exact hba
        · exact hb_lt y hy'
      · simp only [List.mem_cons, h3]; tauto

private theorem natSortDedup_spec (l : List ℕ) :
    (natSortDedup l).Pairwise (· < ·) ∧
    (natSortDedup l).length ≤ l.length ∧
    ∀ x, x ∈ natSortDedup l ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨by simp [natSortDedup], by simp [natSortDedup], by simp [natSortDedup]⟩
  | cons a rest ih =>
    obtain ⟨h1, h2, h3⟩ := natInsertDedup_spec a ih.1
    exact ⟨h1, h2.trans (by simp; omega), fun x ↦ by simp [natSortDedup, h3, ih.2.2]⟩

/-- Canonical-box containment helper for any positive-area convex polygon inside `T`. -/
private theorem exists_area_canonBox_for_poly {T : Terrain} {k k_eff : ℕ}
    (hk : 3 ≤ k) {vs : List Point} (hvs : IsConvexPolygonInTerrain T k_eff vs)
    (hvs_pos : 0 < polyArea vs) :
    ∃ (i : Fin (T.m + 1)) (a b H_Q : ℝ),
      a < b ∧ 0 < H_Q ∧
      (∀ p ∈ vs, a ≤ p 0 ∧ p 0 ≤ b ∧ 0 ≤ p 1 ∧ p 1 ≤ H_Q) ∧
      polyArea vs ≤ (b - a) * H_Q ∧
      mkPt a 0 ∈ downwardClosure (convexHull ℝ {p | p ∈ vs}) ∧
      mkPt b 0 ∈ downwardClosure (convexHull ℝ {p | p ∈ vs}) ∧
      let (X0, W_B, Y1) := areaCanonBox T i
      X0 ≤ a ∧ b ≤ X0 + W_B ∧ H_Q ≤ Y1 ∧ 0 < W_B ∧ 0 < Y1 ∧
      W_B * Y1 ≤ 56 * maxKGonArea T k := by
  set Astar := maxKGonArea T k
  have hv3 : 3 ≤ vs.length := by
    by_contra hlt3
    have hle2 : vs.length ≤ 2 := by omega
    have h0 : polyArea vs = 0 := by
      rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
      · exact polyArea_of_length_lt_two h1
      · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩; exact polyArea_two a b
    linarith
  have hpos_v : 0 < vs.length := by omega
  set a := Finset.univ.inf' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩ (fun r : Fin vs.length ↦ (vs.get r) 0)
  set b := Finset.univ.sup' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩ (fun r : Fin vs.length ↦ (vs.get r) 0)
  set H_Q := Finset.univ.sup' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
    (fun r : Fin vs.length ↦ (vs.get r) 1)
  have hab_le : a ≤ b :=
    (Finset.inf'_le (fun r : Fin vs.length ↦ (vs.get r) 0) (Finset.mem_univ ⟨0, hpos_v⟩)).trans
      (Finset.le_sup' (fun r : Fin vs.length ↦ (vs.get r) 0) (Finset.mem_univ ⟨0, hpos_v⟩))
  have hHQ_nn : 0 ≤ H_Q :=
    ((hvs.2.2 (subset_convexHull ℝ _ (List.get_mem vs ⟨0, hpos_v⟩))).2.2.1).trans
      (Finset.le_sup' (fun r : Fin vs.length ↦ (vs.get r) 1) (Finset.mem_univ ⟨0, hpos_v⟩))
  -- `polyArea vs ≤ (b - a) * H_Q`, so `a < b` and `0 < H_Q`:
  have harea_box : polyArea vs ≤ (b - a) * H_Q := by
    rcases eq_or_lt_of_le hab_le with heq | hlt_ab
    · exfalso
      have hsub : convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ [mkPt a 0, mkPt a H_Q]} := by
        refine convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ _)
        have hbd := mem_convexHull_coord_bounds hpos_v (subset_convexHull ℝ _ hp)
        have hpx : p 0 = a := by linarith
        have hp1_nn : 0 ≤ p 1 := (hvs.2.2 (subset_convexHull ℝ _ hp)).2.2.1
        have hset : ({q | q ∈ ([mkPt a 0, mkPt a H_Q] : List Point)} : Set Point) =
            {mkPt a 0, mkPt a H_Q} := by ext q; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [hset, convexHull_pair]
        rcases eq_or_lt_of_le hHQ_nn with h0 | hposH
        · rw [show p = mkPt a 0 from
            point_ext (by simpa using hpx) (by simp only [mkPt_one]; linarith [hbd.2.2.2])]
          exact left_mem_segment ℝ _ _
        · set u := p 1 / H_Q
          refine ⟨1 - u, u, sub_nonneg.mpr ((div_le_one hposH).mpr hbd.2.2.2),
            div_nonneg hp1_nn hposH.le, by ring, ?_⟩
          apply point_ext
          · simp [hpx]; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
            dsimp only [u]; field_simp [hposH.ne']; ring
      have hle := polyArea_le_of_convexHull_subset hvs.2.1 (Or.inl (by simp)) hsub
      rw [polyArea_two] at hle; linarith
    · rcases eq_or_lt_of_le hHQ_nn with h0 | hposH
      · exfalso
        have hsub : convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ [mkPt a 0, mkPt b 0]} := by
          refine convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ _)
          have hbd := mem_convexHull_coord_bounds hpos_v (subset_convexHull ℝ _ hp)
          have hp1 : p 1 = 0 := le_antisymm (hbd.2.2.2.trans h0.symm.le)
            (hvs.2.2 (subset_convexHull ℝ _ hp)).2.2.1
          have hset : ({q | q ∈ ([mkPt a 0, mkPt b 0] : List Point)} : Set Point) =
              {mkPt a 0, mkPt b 0} := by ext q; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
          rw [hset, convexHull_pair]
          set u := (p 0 - a) / (b - a)
          refine ⟨1 - u, u,
            sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt_ab)).mpr (by linarith [hbd.2.1])),
            div_nonneg (sub_nonneg.mpr hbd.1) (sub_pos.mpr hlt_ab).le, by ring, ?_⟩
          apply point_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
            dsimp only [u]; field_simp [(sub_pos.mpr hlt_ab).ne']; ring
          · simp [hp1]
        have hle := polyArea_le_of_convexHull_subset hvs.2.1 (Or.inl (by simp)) hsub
        rw [polyArea_two] at hle; linarith
      · have hsub : convexHull ℝ {p | p ∈ vs} ⊆
            convexHull ℝ {q | q ∈ ccwRect a 0 (b - a) H_Q} := by
          refine convexHull_min (fun p hp ↦ ?_) (convex_convexHull ℝ _)
          have hbd := mem_convexHull_coord_bounds hpos_v (subset_convexHull ℝ _ hp)
          have hp1_nn : 0 ≤ p 1 := (hvs.2.2 (subset_convexHull ℝ _ hp)).2.2.1
          set tx := (p 0 - a) / (b - a)
          set ty := p 1 / H_Q
          have htx0 : 0 ≤ tx := div_nonneg (sub_nonneg.mpr hbd.1) (sub_pos.mpr hlt_ab).le
          have htx1 : tx ≤ 1 := (div_le_one (sub_pos.mpr hlt_ab)).mpr (by linarith [hbd.2.1])
          have hty0 : 0 ≤ ty := div_nonneg hp1_nn hposH.le
          have hty1 : ty ≤ 1 := (div_le_one hposH).mpr hbd.2.2.2
          have hbot : (1 - tx) • mkPt a 0 + tx • mkPt b 0 ∈
              convexHull ℝ {q | q ∈ ccwRect a 0 (b - a) H_Q} :=
            convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_ccwRect_bl _ _ _ _))
              (subset_convexHull ℝ _ ((show mkPt (a + (b - a)) 0 = mkPt b 0 by
                congr 1; ring) ▸ mem_ccwRect_br a 0 (b - a) H_Q))
              (sub_nonneg.mpr htx1) htx0 (by ring)
          have htop : (1 - tx) • mkPt a H_Q + tx • mkPt b H_Q ∈
              convexHull ℝ {q | q ∈ ccwRect a 0 (b - a) H_Q} :=
            convex_convexHull ℝ _
              (subset_convexHull ℝ _ ((show mkPt a (0 + H_Q) = mkPt a H_Q by
                congr 1; ring) ▸ mem_ccwRect_tl a 0 (b - a) H_Q))
              (subset_convexHull ℝ _ ((show mkPt (a + (b - a)) (0 + H_Q) = mkPt b H_Q by
                congr 1 <;> ring) ▸ mem_ccwRect_tr a 0 (b - a) H_Q))
              (sub_nonneg.mpr htx1) htx0 (by ring)
          have hp_eq : p = (1 - ty) • ((1 - tx) • mkPt a 0 + tx • mkPt b 0) +
              ty • ((1 - tx) • mkPt a H_Q + tx • mkPt b H_Q) := by
            apply point_ext
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
              dsimp only [tx, ty]; field_simp [(sub_pos.mpr hlt_ab).ne']; ring
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
              dsimp only [tx, ty]; field_simp [hposH.ne']; ring
          rw [hp_eq]
          exact convex_convexHull ℝ _ hbot htop (sub_nonneg.mpr hty1) hty0 (by ring)
        have hle := polyArea_le_of_convexHull_subset hvs.2.1
          (isCCWConvex_ccwRect (sub_pos.mpr hlt_ab) hposH) hsub
        rwa [polyArea_ccwRect (sub_pos.mpr hlt_ab).le hposH.le] at hle
  have hab_lt : a < b := by
    by_contra hle; push Not at hle; nlinarith [le_antisymm hab_le hle]
  have hHQ_pos : 0 < H_Q := by
    by_contra hle; push Not at hle; nlinarith [le_antisymm hHQ_nn hle]
  -- Pick vertices achieving `a`, `b`, `H_Q` so `(a, 0)`, `(b, 0)`, `(xP, H_Q) ∈ Q_down`:
  set Q := convexHull ℝ {p | p ∈ vs}
  set Q_down := downwardClosure Q
  have hQd_conv : Convex ℝ Q_down := convex_downwardClosure (convex_convexHull ℝ _)
  have hQd_reg : Q_down ⊆ T.region := downwardClosure_subset_terrain hvs.2.2
  have hQ_nn : ∀ r ∈ Q, 0 ≤ r 1 := fun r hr ↦ (hvs.2.2 hr).2.2.1
  obtain ⟨iA, _, hiA⟩ := Finset.exists_min_image Finset.univ
    (fun r : Fin vs.length ↦ (vs.get r) 0) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
  obtain ⟨iB, _, hiB⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin vs.length ↦ (vs.get r) 0) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
  obtain ⟨iP, _, hiP⟩ := Finset.exists_max_image Finset.univ
    (fun r : Fin vs.length ↦ (vs.get r) 1) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
  have ha_eq : (vs.get iA) 0 = a := le_antisymm
    (Finset.le_inf' _ _ fun j _ ↦ hiA j (Finset.mem_univ _))
    (Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iA))
  have hb_eq : (vs.get iB) 0 = b := le_antisymm
    (Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iB))
    (Finset.sup'_le _ _ fun j _ ↦ hiB j (Finset.mem_univ _))
  have hP_eq : (vs.get iP) 1 = H_Q := le_antisymm
    (Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 1) (Finset.mem_univ iP))
    (Finset.sup'_le _ _ fun j _ ↦ hiP j (Finset.mem_univ _))
  set xP := (vs.get iP) 0
  have hxP_in : a ≤ xP ∧ xP ≤ b :=
    ⟨Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iP),
      Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iP)⟩
  have ha0_Qd : mkPt a 0 ∈ Q_down := by
    refine ⟨vs.get iA, subset_convexHull ℝ _ (List.get_mem vs iA), ?_, by simp, ?_⟩
    · simp only [mkPt_zero]; exact ha_eq.symm
    · simp only [mkPt_one]; exact (hvs.2.2 (subset_convexHull ℝ _ (List.get_mem vs iA))).2.2.1
  have hb0_Qd : mkPt b 0 ∈ Q_down := by
    refine ⟨vs.get iB, subset_convexHull ℝ _ (List.get_mem vs iB), ?_, by simp, ?_⟩
    · simp only [mkPt_zero]; exact hb_eq.symm
    · simp only [mkPt_one]; exact (hvs.2.2 (subset_convexHull ℝ _ (List.get_mem vs iB))).2.2.1
  have hP_Qd : mkPt xP H_Q ∈ Q_down := by
    have hpt : mkPt xP H_Q = vs.get iP := point_ext rfl hP_eq.symm
    rw [hpt]; exact subset_downwardClosure hQ_nn (subset_convexHull ℝ _ (List.get_mem vs iP))
  -- Horizontal slice of `conv{(a,0), (b,0), (xP, H_Q)}` at height `y = H_Q / 2`:
  set yMid := H_Q / 2
  set xL0 := (a + xP) / 2
  set xR0 := (b + xP) / 2
  have hxLR0 : xL0 ≤ xR0 := by dsimp only [xL0, xR0]; linarith
  have hL0_Qd : mkPt xL0 yMid ∈ Q_down := by
    have heq : mkPt xL0 yMid = (1 / 2 : ℝ) • mkPt a 0 + (1 / 2 : ℝ) • mkPt xP H_Q := by
      apply point_ext <;> simp [xL0, yMid] <;> ring
    rw [heq]; exact hQd_conv ha0_Qd hP_Qd (by norm_num) (by norm_num) (by norm_num)
  have hR0_Qd : mkPt xR0 yMid ∈ Q_down := by
    have heq : mkPt xR0 yMid = (1 / 2 : ℝ) • mkPt b 0 + (1 / 2 : ℝ) • mkPt xP H_Q := by
      apply point_ext <;> simp [xR0, yMid] <;> ring
    rw [heq]; exact hQd_conv hb0_Qd hP_Qd (by norm_num) (by norm_num) (by norm_num)
  have hseg_mid : ∀ x ∈ Icc xL0 xR0, yMid ≤ T.upperEnv x := by
    intro x hx
    rcases eq_or_lt_of_le hxLR0 with heq | hlt
    · have hxeq : x = xL0 := le_antisymm (hx.2.trans heq.symm.le) hx.1
      have hmem := hQd_reg hL0_Qd
      rw [hxeq]; simpa using hmem.2.2.2
    · set u := (x - xL0) / (xR0 - xL0)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
      have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hx.2])
      have hpt : mkPt x yMid = (1 - u) • mkPt xL0 yMid + u • mkPt xR0 yMid := by
        apply point_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
          dsimp only [u]; field_simp [(sub_pos.mpr hlt).ne']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]; ring
      have hmem := hQd_reg (hpt ▸ hQd_conv hL0_Qd hR0_Qd (sub_nonneg.mpr hu1) hu0 (by ring))
      simpa using hmem.2.2.2
  have hxL0_left : T.leftX ≤ xL0 := by have := (hQd_reg hL0_Qd).1; simpa using this
  have hxR0_right : xR0 ≤ T.rightX := by have := (hQd_reg hR0_Qd).2.1; simpa using this
  obtain ⟨i, hi_lo, hi_hi, hi_L, hi_R⟩ := exists_slab_for_slice hxLR0 hxL0_left hxR0_right
    (by dsimp only [yMid]; linarith) hseg_mid
  -- Compare `yMid ∈ [slabYLo T i, T.ys i]` against `yS := slabYStar T i`:
  set yS := slabYStar T i
  set wS := slabWidth T i yS
  set wM := slabWidth T i yMid
  have hyS_mem := slabYStar_mem T i
  have hwM_ge : (b - a) / 2 ≤ wM := by
    dsimp only [wM, slabWidth]; dsimp only [xL0, xR0] at hi_L hi_R; linarith
  have hbox_contain : slabLeftExt T i yS - 3 * wS ≤ a ∧ b ≤ slabRightExt T i yS + 3 * wS ∧
      H_Q ≤ 4 * yS := by
    have ha_from_M : slabLeftExt T i yMid - wM ≤ a := by dsimp only [xL0] at hi_L; linarith
    have hb_from_M : b ≤ slabRightExt T i yMid + wM := by dsimp only [xR0] at hi_R; linarith
    have hbeta_nn := slabBeta_nonneg T i
    have hwS_eq := slabWidth_eq_alpha_sub T i yS
    have hwM_eq := slabWidth_eq_alpha_sub T i yMid
    have hwS_nn : 0 ≤ wS := by
      have := slab_segment_in_terrain hyS_mem.1 hyS_mem.2
      dsimp only [wS, slabWidth]; linarith [this.2.1, this.2.2.1]
    rcases le_total yMid yS with hle | hge
    · have hwM_le : wM ≤ 2 * wS := by
        by_cases hb0 : slabBeta T i = 0
        · have hwM_a : wM = slabAlpha T i := by dsimp only [wM]; rw [hwM_eq, hb0]; ring
          have hwS_a : wS = slabAlpha T i := by dsimp only [wS]; rw [hwS_eq, hb0]; ring
          linarith
        · have hb_pos : 0 < slabBeta T i := lt_of_le_of_ne hbeta_nn (Ne.symm hb0)
          rcases le_total (slabAlpha T i / (2 * slabBeta T i)) (slabYLo T i) with h1 | h2
          · have hyS_eq : yS = slabYLo T i := by
              rw [show yS = slabYStar T i from rfl, slabYStar_of_beta_ne_zero hb0]
              exact max_eq_left ((min_le_right _ _).trans h1)
            have hy_eq : yMid = yS := le_antisymm hle (by rw [hyS_eq]; exact hi_lo)
            have hw_eq : wM = wS := by dsimp only [wM, wS]; rw [hy_eq]
            linarith
          · have hyS_le : yS ≤ slabAlpha T i / (2 * slabBeta T i) := by
              rw [show yS = slabYStar T i from rfl, slabYStar_of_beta_ne_zero hb0]
              exact max_le h2 (min_le_right _ _)
            have hby : slabBeta T i * yS ≤ slabAlpha T i / 2 := by
              have := (le_div_iff₀ (by linarith : 0 < 2 * slabBeta T i)).mp hyS_le; linarith
            have hwM_le_a : wM ≤ slabAlpha T i := by
              dsimp only [wM]; rw [hwM_eq]; nlinarith [show 0 ≤ yMid by dsimp only [yMid]; linarith]
            dsimp only [wS] at *; linarith
      have hL_diff : slabLeftExt T i yS - slabLeftExt T i yMid ≤ wM - wS := by
        have := slabRightExt_anti (T := T) (i := i) hle; dsimp only [wM, wS, slabWidth]; linarith
      have hR_diff : slabRightExt T i yMid - slabRightExt T i yS ≤ wM - wS := by
        have := slabLeftExt_mono (T := T) (i := i) hle; dsimp only [wM, wS, slabWidth]; linarith
      exact ⟨by linarith, by linarith, by dsimp only [yMid] at hle; linarith⟩
    · have hyM_le : yMid ≤ 2 * yS := by
        by_cases hbeta0 : slabBeta T i = 0
        · have hyS_eq : yS = T.ys i := slabYStar_of_beta_zero hbeta0
          linarith [hi_hi, (slabYLo_le T i).1.trans hyS_mem.1]
        · have hb_pos : 0 < slabBeta T i := lt_of_le_of_ne hbeta_nn (Ne.symm hbeta0)
          rcases eq_or_lt_of_le hge with heq | hlt
          · linarith [(slabYLo_le T i).1.trans hyS_mem.1]
          · have hyS_ge : slabAlpha T i / (2 * slabBeta T i) ≤ yS := by
              have hdef := slabYStar_of_beta_ne_zero hbeta0
              by_cases hmin : T.ys i ≤ slabAlpha T i / (2 * slabBeta T i)
              · exfalso
                have : yS = T.ys i := by
                  rw [show yS = slabYStar T i from rfl, hdef, min_eq_left hmin,
                    max_eq_right (slabYLo_le T i).2]
                linarith [hi_hi]
              · rw [show yS = slabYStar T i from rfl, hdef, min_eq_right (le_of_not_ge hmin)]
                exact le_max_right _ _
            have hbyS : slabAlpha T i ≤ 2 * slabBeta T i * yS := by
              have := (div_le_iff₀ (by linarith : 0 < 2 * slabBeta T i)).mp hyS_ge; linarith
            have hwM_nn : 0 ≤ wM := by linarith
            dsimp only [wM] at hwM_nn; nlinarith [hwM_eq]
      have hL_le := slabLeftExt_mono (T := T) (i := i) hge
      have hR_le := slabRightExt_anti (T := T) (i := i) hge
      have hw_le := slabWidth_anti (T := T) (i := i) hge
      exact ⟨by linarith, by linarith, by dsimp only [yMid] at hyM_le; linarith⟩
  -- Box dimensions and positivity:
  set X0 := slabLeftExt T i yS - 3 * wS
  set W_B := 7 * wS
  set Y1 := 4 * yS
  have hY1_pos : 0 < Y1 := by linarith [hbox_contain.2.2]
  have hWB_pos : 0 < W_B := by
    have hba_le : b - a ≤ W_B := by
      have h1 := hbox_contain.1; have h2 := hbox_contain.2.1
      dsimp only [X0, W_B, wS, slabWidth] at h1 h2 ⊢; linarith
    linarith
  have hArea_B : W_B * Y1 ≤ 56 * Astar := by
    have h1 := slabWidth_mul_le_two_maxArea hk hyS_mem.1 hyS_mem.2
    dsimp only [W_B, Y1]; linarith
  have hX1_eq : X0 + W_B = slabRightExt T i yS + 3 * wS := by
    dsimp only [X0, W_B, wS, slabWidth]; ring
  refine ⟨i, a, b, H_Q, hab_lt, hHQ_pos, fun p hp ↦ ?_, harea_box, ha0_Qd, hb0_Qd,
    hbox_contain.1, hX1_eq ▸ hbox_contain.2.1, hbox_contain.2.2, hWB_pos, hY1_pos, hArea_B⟩
  have hbd := mem_convexHull_coord_bounds hpos_v (subset_convexHull ℝ _ hp)
  exact ⟨hbd.1, hbd.2.1, (hvs.2.2 (subset_convexHull ℝ _ hp)).2.2.1, hbd.2.2.2⟩

/-- **Area Snap-Box Approximation Theorem**: whenever `0 < maxKGonArea T k` (`3 ≤ k`, `0 < ε ≤ 1`),
there exist a vertex index `i : Fin (T.m + 1)` with `0 < (areaCanonBox T i).2.1` and
`0 < (areaCanonBox T i).2.2`, and a strictly increasing list `idxs` of length `≤ min k (T.m + 3)`
with all entries `< (M + 1) * (M + 1)` (`M = Nat.ceil (900 / ε)`) whose decoded grid points `ps`
are pairwise visible inside `T.region` and satisfy
`(1 - ε) * maxKGonArea T k ≤ polyArea (andrewHull ps)`. -/
theorem exists_area_grid_witness {T : Terrain} {k : ℕ} {ε : ℝ}
    (hk : 3 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hA_pos : 0 < maxKGonArea T k) :
    let k_eff := min k (T.m + 3)
    let M := Nat.ceil (900 / ε)
    ∃ (i : Fin (T.m + 1)) (idxs : List ℕ),
      0 < (areaCanonBox T i).2.1 ∧
      0 < (areaCanonBox T i).2.2 ∧
      idxs.Pairwise (· < ·) ∧
      idxs.length ≤ k_eff ∧
      (∀ idx ∈ idxs, idx < (M + 1) * (M + 1)) ∧
      let (X0, W_B, Y1) := areaCanonBox T i
      let ps := idxs.map (decodeBoxGridPt X0 W_B Y1 M)
      (∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q) ∧
      IsConvexPolygonInTerrain T k_eff (andrewHull ps) ∧
      (1 - ε) * maxKGonArea T k ≤ polyArea (andrewHull ps) := by
  intro k_eff M
  set Astar := maxKGonArea T k
  have hA_eq : maxKGonArea T k_eff = Astar := (maxKGonArea_eq_min T k).symm
  have hlt_sup : (1 - ε / 8) * Astar < maxKGonArea T k_eff := by rw [hA_eq]; nlinarith
  have hne_set : {A : ℝ | ∃ vs, IsConvexPolygonInTerrain T k_eff vs ∧ A = polyArea vs}.Nonempty :=
    ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩, by simp⟩
  obtain ⟨Aval, ⟨vs, hvs, rfl⟩, hvs_gt⟩ := exists_lt_of_lt_csSup hne_set hlt_sup
  have hvs_pos : 0 < polyArea vs := by nlinarith
  obtain ⟨i, a, b, H_Q, hab_lt, hHQ_pos, hvs_bd, harea_box, ha0_Qd, hb0_Qd,
    hX0_le, hb_le, hHQ_le, hWB_pos, hY1_pos, hArea_B⟩ :=
    exists_area_canonBox_for_poly hk hvs hvs_pos
  set X0 := (areaCanonBox T i).1
  set W_B := (areaCanonBox T i).2.1
  set Y1 := (areaCanonBox T i).2.2
  have hX0_eq : slabLeftExt T i (slabYStar T i) - 3 * slabWidth T i (slabYStar T i) = X0 := rfl
  have hWB_eq : 7 * slabWidth T i (slabYStar T i) = W_B := rfl
  have hY1_eq : 4 * slabYStar T i = Y1 := rfl
  rw [hX0_eq] at hX0_le hb_le
  rw [hWB_eq] at hb_le hWB_pos hArea_B
  rw [hY1_eq] at hHQ_le hY1_pos hArea_B
  change W_B * Y1 ≤ 56 * Astar at hArea_B
  set Q := convexHull ℝ {p | p ∈ vs}
  set Q_down := downwardClosure Q
  have hQd_conv : Convex ℝ Q_down := convex_downwardClosure (convex_convexHull ℝ _)
  have hQd_reg : Q_down ⊆ T.region := downwardClosure_subset_terrain hvs.2.2
  have hQ_nn : ∀ r ∈ Q, 0 ≤ r 1 := fun r hr ↦ (hvs.2.2 hr).2.2.1
  -- Lower bound on `b - a` relative to `W_B`:
  have hvs_half : Astar / 2 ≤ polyArea vs := by
    have h1 : (1 / 2 : ℝ) * Astar ≤ (1 - ε / 8) * Astar :=
      mul_le_mul_of_nonneg_right (by linarith) hA_pos.le
    linarith
  have hba_ge : W_B ≤ 112 * (b - a) := by
    have h1 : Astar / 2 ≤ (b - a) * Y1 :=
      hvs_half.trans
        (harea_box.trans (mul_le_mul_of_nonneg_left hHQ_le (sub_pos.mpr hab_lt).le))
    have h2 : W_B * Y1 ≤ 112 * (b - a) * Y1 := by linarith
    exact le_of_mul_le_mul_right h2 hY1_pos
  -- Scale `vs` by `1 - η` (`η = ε / 4`) toward `(xMid, 0)`, then snap onto `(M+1)×(M+1)` grid:
  set η := ε / 4
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  set xMid := (a + b) / 2
  let vs' := vs.map (scaleFromBase xMid (1 - η))
  have hM_ge : 900 / ε ≤ (M : ℝ) := Nat.le_ceil (900 / ε)
  have hM_pos : 0 < M := by
    have hpos_r : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hε) hM_ge
    exact Nat.cast_pos.mp hpos_r
  set Δx := W_B / (M : ℝ)
  set Δy := Y1 / (M : ℝ)
  have hΔx_pos : 0 < Δx := div_pos hWB_pos (Nat.cast_pos.mpr hM_pos)
  have hΔy_pos : 0 < Δy := div_pos hY1_pos (Nat.cast_pos.mpr hM_pos)
  have hΔx_le_eps : Δx ≤ (ε / 900) * W_B := by
    dsimp only [Δx]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : 900 ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp hM_ge
    have h2 := mul_le_mul_of_nonneg_right h1 hWB_pos.le
    linarith
  have hΔy_le_eps : Δy ≤ (ε / 900) * Y1 := by
    dsimp only [Δy]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : 900 ≤ (M : ℝ) * ε := (div_le_iff₀ hε).mp hM_ge
    have h2 := mul_le_mul_of_nonneg_right h1 hY1_pos.le
    linarith
  have hΔx_margin : Δx ≤ η * ((b - a) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hba_ge (div_nonneg hε.le (by norm_num : (0 : ℝ) ≤ 900))
    have h2 : (ε / 900) * (112 * (b - a)) ≤ η * ((b - a) / 2) := by
      have hc : (112 : ℝ) / 900 ≤ 1 / 8 := by norm_num
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc hε.le) (sub_pos.mpr hab_lt).le
      dsimp only [η]; linarith
    linarith [hΔx_le_eps, h1, h2]
  -- Snap function mapping each `p' ∈ vs'` to a grid index `< (M + 1) * (M + 1)`:
  let snapIdx : Point → ℕ := fun p ↦
    let ix := min M (Nat.floor ((p 0 - X0) / Δx))
    let iy := min M (Nat.floor (p 1 / Δy))
    ix * (M + 1) + iy
  let rawIdxs := vs'.map snapIdx
  let idxs := natSortDedup rawIdxs
  have hidxs_spec := natSortDedup_spec rawIdxs
  have hidxs_len : idxs.length ≤ k_eff :=
    hidxs_spec.2.1.trans (by simp only [rawIdxs, vs', List.length_map]; exact hvs.1)
  have hidxs_lt : ∀ idx ∈ idxs, idx < (M + 1) * (M + 1) := by
    intro idx hidx
    have hmem := (hidxs_spec.2.2 idx).mp hidx
    obtain ⟨p', _, rfl⟩ := List.mem_map.mp hmem
    dsimp only [snapIdx]
    have h1 : min M (Nat.floor ((p' 0 - X0) / Δx)) ≤ M := min_le_left _ _
    have h2 : min M (Nat.floor (p' 1 / Δy)) ≤ M := min_le_left _ _
    have h3 : min M (Nat.floor ((p' 0 - X0) / Δx)) * (M + 1) ≤ M * (M + 1) :=
      Nat.mul_le_mul_right (M + 1) h1
    have h4 : M * (M + 1) + M < (M + 1) * (M + 1) := by
      rw [Nat.succ_mul]; omega
    omega
  -- Every `p' ∈ vs'` snaps to `decodeBoxGridPt X0 W_B Y1 M (snapIdx p')` within `Δx × Δy`:
  have hsnap_props : ∀ p ∈ vs,
      let p' := scaleFromBase xMid (1 - η) p
      let q := decodeBoxGridPt X0 W_B Y1 M (snapIdx p')
      |p' 0 - q 0| ≤ Δx ∧ |p' 1 - q 1| ≤ Δy ∧ q ∈ Q_down := by
    intro p hp p' q
    have ⟨hpa, hpb, hp_nn, hpH⟩ := hvs_bd p hp
    have h1η : 0 ≤ 1 - η := by linarith
    have hp'_x1 : a ≤ p' 0 := by
      have hm1 := mul_le_mul_of_nonneg_left (show a - xMid ≤ p 0 - xMid by linarith) h1η
      have hm2 := mul_le_mul_of_nonneg_left (show a ≤ xMid by dsimp only [xMid]; linarith) hη0.le
      simp only [p', scaleFromBase_zero]; linarith
    have hp'_x2 : p' 0 ≤ b := by
      have hm1 := mul_le_mul_of_nonneg_left (show p 0 - xMid ≤ b - xMid by linarith) h1η
      have hm2 := mul_le_mul_of_nonneg_left (show xMid ≤ b by dsimp only [xMid]; linarith) hη0.le
      simp only [p', scaleFromBase_zero]; linarith
    have hp'_y1 : 0 ≤ p' 1 := by
      simp only [p', scaleFromBase_one]; exact mul_nonneg h1η hp_nn
    have hp'_y2 : p' 1 ≤ H_Q := by
      simp only [p', scaleFromBase_one]
      have hm1 := mul_le_mul_of_nonneg_left hpH h1η
      have hm2 := mul_le_mul_of_nonneg_right (show 1 - η ≤ 1 by linarith) hHQ_pos.le
      linarith
    have hp'_inX : X0 ≤ p' 0 ∧ p' 0 ≤ X0 + W_B :=
      ⟨hX0_le.trans hp'_x1, hp'_x2.trans hb_le⟩
    have hp'_inY : 0 ≤ p' 1 ∧ p' 1 ≤ Y1 := ⟨hp'_y1, hp'_y2.trans hHQ_le⟩
    set ix := min M (Nat.floor ((p' 0 - X0) / Δx))
    set iy := min M (Nat.floor (p' 1 / Δy))
    have hix_le : ix ≤ M := min_le_left _ _
    have hiy_le : iy ≤ M := min_le_left _ _
    have hdiv : (ix * (M + 1) + iy) / (M + 1) = ix := by
      rw [mul_comm ix (M + 1), Nat.mul_add_div (Nat.succ_pos M),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (ix * (M + 1) + iy) % (M + 1) = iy := by
      rw [mul_comm ix (M + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hqx : q 0 = X0 + (ix : ℝ) * Δx := by
      dsimp only [q, decodeBoxGridPt, snapIdx]; rw [hdiv]; simp [Δx]
    have hqy : q 1 = (iy : ℝ) * Δy := by
      dsimp only [q, decodeBoxGridPt, snapIdx]; rw [hmod]; simp [Δy]
    have hqx_bd : 0 ≤ p' 0 - q 0 ∧ p' 0 - q 0 ≤ Δx := by
      rw [hqx]
      have hrat_nn : 0 ≤ (p' 0 - X0) / Δx := div_nonneg (sub_nonneg.mpr hp'_inX.1) hΔx_pos.le
      have hrat_le : (p' 0 - X0) / Δx ≤ (M : ℝ) := by
        rw [div_le_iff₀ hΔx_pos]
        have : (M : ℝ) * Δx = W_B := by dsimp only [Δx]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']
        linarith [hp'_inX.2]
      have hfl_le : (Nat.floor ((p' 0 - X0) / Δx) : ℝ) ≤ (p' 0 - X0) / Δx := Nat.floor_le hrat_nn
      have hfl_leM : Nat.floor ((p' 0 - X0) / Δx) ≤ M := Nat.floor_le_of_le hrat_le
      have hix_eq : ix = Nat.floor ((p' 0 - X0) / Δx) := min_eq_right hfl_leM
      rw [hix_eq]
      have hlt_s := Nat.lt_floor_add_one ((p' 0 - X0) / Δx)
      constructor
      · have := (le_div_iff₀ hΔx_pos).mp hfl_le; linarith
      · have := (div_lt_iff₀ hΔx_pos).mp hlt_s; linarith
    have hqy_bd : 0 ≤ p' 1 - q 1 ∧ p' 1 - q 1 ≤ Δy := by
      rw [hqy]
      have hrat_nn : 0 ≤ p' 1 / Δy := div_nonneg hp'_inY.1 hΔy_pos.le
      have hrat_le : p' 1 / Δy ≤ (M : ℝ) := by
        rw [div_le_iff₀ hΔy_pos]
        have : (M : ℝ) * Δy = Y1 := by dsimp only [Δy]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']
        linarith [hp'_inY.2]
      have hfl_le : (Nat.floor (p' 1 / Δy) : ℝ) ≤ p' 1 / Δy := Nat.floor_le hrat_nn
      have hfl_leM : Nat.floor (p' 1 / Δy) ≤ M := Nat.floor_le_of_le hrat_le
      have hiy_eq : iy = Nat.floor (p' 1 / Δy) := min_eq_right hfl_leM
      rw [hiy_eq]
      have hlt_s := Nat.lt_floor_add_one (p' 1 / Δy)
      constructor
      · have := (le_div_iff₀ hΔy_pos).mp hfl_le; linarith
      · have := (div_lt_iff₀ hΔy_pos).mp hlt_s; linarith
    have hq_y_nn : 0 ≤ q 1 := by rw [hqy]; exact mul_nonneg (Nat.cast_nonneg _) hΔy_pos.le
    have hq_Qd : q ∈ Q_down := by
      have hdx_abs : |q 0 - p' 0| ≤ η * ((b - a) / 2) := by
        rw [abs_sub_comm, abs_of_nonneg hqx_bd.1]; exact hqx_bd.2.trans hΔx_margin
      have hbase_in : ∀ dx : ℝ, |dx| ≤ (b - a) / 2 → mkPt (xMid + dx) 0 ∈ Q_down := by
        intro dx hdx_b
        set t := (xMid + dx - a) / (b - a)
        have ht0 : 0 ≤ t := div_nonneg (by dsimp only [xMid]; linarith [(abs_le.mp hdx_b).1])
          (sub_pos.mpr hab_lt).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab_lt)).mpr
          (by dsimp only [xMid]; linarith [(abs_le.mp hdx_b).2])
        have heq : mkPt (xMid + dx) 0 = (1 - t) • mkPt a 0 + t • mkPt b 0 := by
          apply point_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
            dsimp only [t]; field_simp [(sub_pos.mpr hab_lt).ne']; ring
          · simp
        rw [heq]; exact hQd_conv ha0_Qd hb0_Qd (sub_nonneg.mpr ht1) ht0 (by ring)
      set dx := (q 0 - p' 0) / η
      have hdx_le : |dx| ≤ (b - a) / 2 := by
        dsimp only [dx]; rw [abs_div, abs_of_pos hη0, div_le_iff₀ hη0]; linarith
      let rTop := (1 - η) • p + η • mkPt (xMid + dx) 0
      have hrTop_Qd : rTop ∈ Q_down :=
        hQd_conv (subset_downwardClosure hQ_nn (subset_convexHull ℝ _ hp)) (hbase_in dx hdx_le)
          (sub_nonneg.mpr hη1.le) hη0.le (by ring)
      have hrTop_x : rTop 0 = q 0 := by
        simp only [rTop, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
        have hp'x : p' 0 = (1 - (1 - η)) * xMid + (1 - η) * p 0 := scaleFromBase_zero _ _ _
        dsimp only [dx]; field_simp [hη0.ne']; linarith
      have hrTop_y : rTop 1 = p' 1 := by
        simp only [rTop, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, mul_zero, add_zero]
        rfl
      obtain ⟨r0, hr0, hr0x, hr0y0, hr0y⟩ := hrTop_Qd
      exact ⟨r0, hr0, by linarith [hr0x, hrTop_x], hq_y_nn, by linarith⟩
    exact ⟨by rw [abs_of_nonneg hqx_bd.1]; exact hqx_bd.2,
      by rw [abs_of_nonneg hqy_bd.1]; exact hqy_bd.2, hq_Qd⟩
  let ps := idxs.map (decodeBoxGridPt X0 W_B Y1 M)
  have hps_lex : IsLexSorted ps :=
    isLexSorted_map_decodeBoxGridPt hWB_pos hY1_pos hM_pos hidxs_spec.1
  have hps_Qd : ∀ q ∈ ps, q ∈ Q_down := by
    intro q hq; obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hq
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp ((hidxs_spec.2.2 idx).mp hidx)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'; exact (hsnap_props p hp).2.2
  have hps_vis : ∀ p ∈ ps, ∀ q ∈ ps, T.Visible p q := fun p hp q hq ↦
    convexHull_subset_terrain_iff_pairwise_visible.mp
      (show convexHull ℝ {r | r ∈ ps} ⊆ T.region from
        (convexHull_min (fun r hr ↦ hps_Qd r hr) hQd_conv).trans hQd_reg) p hp q hq
  let ws := andrewHull ps
  have hws_valid : IsConvexPolygonInTerrain T k_eff ws :=
    ⟨(andrewHull_length_le hps_lex).trans (by simp only [ps, List.length_map]; exact hidxs_len),
      andrewHull_ccw hps_lex,
      (convexHull_min (fun q hq ↦ hps_Qd q (andrewHull_subset hps_lex q hq))
        hQd_conv).trans hQd_reg⟩
  have hvs'_ccw : IsCCWConvex vs' := isCCWConvex_map_scaleFromBase (by linarith) hvs.2.1
  have hvs'_spanX : ∀ p ∈ vs', ∀ q ∈ vs', p 0 - q 0 ≤ W_B := by
    intro p hp q hq
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp; obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    have hp_bd := hvs_bd p0 hp0; have hq_bd := hvs_bd q0 hq0
    simp only [scaleFromBase_zero]; nlinarith [hp_bd.2.1, hq_bd.1]
  have hws_spanY : ∀ p ∈ ws, ∀ q ∈ ws, p 1 - q 1 ≤ Y1 := by
    intro p hp q hq
    have hp_ps := andrewHull_subset hps_lex p hp; have hq_ps := andrewHull_subset hps_lex q hq
    have hp_y : 0 ≤ p 1 ∧ p 1 ≤ Y1 := by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp_ps
      have h1 : ((idx % (M + 1) : ℕ) : ℝ) ≤ (M : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos M)))
      simp only [decodeBoxGridPt_one]
      have hdiv : 0 ≤ Y1 / (M : ℝ) := div_nonneg hY1_pos.le (Nat.cast_pos.mpr hM_pos).le
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hdiv, ?_⟩
      calc ((idx % (M + 1) : ℕ) : ℝ) * (Y1 / (M : ℝ)) ≤ (M : ℝ) * (Y1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hdiv
        _ = Y1 := by field_simp [(Nat.cast_pos.mpr hM_pos).ne']
    have hq_y : 0 ≤ q 1 := by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hq_ps
      simp only [decodeBoxGridPt_one]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hY1_pos.le (Nat.cast_pos.mpr hM_pos).le)
    linarith
  have hclose_ws : ∀ p' ∈ vs', ∃ q ∈ convexHull ℝ {r | r ∈ ws},
      |p' 0 - q 0| ≤ Δx ∧ |p' 1 - q 1| ≤ Δy := by
    intro p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hidx_in : snapIdx (scaleFromBase xMid (1 - η) p) ∈ idxs :=
      (hidxs_spec.2.2 _).mpr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)
    have hq_in_ps : decodeBoxGridPt X0 W_B Y1 M (snapIdx (scaleFromBase xMid (1 - η) p)) ∈ ps :=
      List.mem_map.mpr ⟨_, hidx_in, rfl⟩
    have ⟨hx, hy, _⟩ := hsnap_props p hp
    exact ⟨_, subset_convexHull_andrewHull hps_lex _ hq_in_ps, hx, hy⟩
  have hpad : polyArea vs' ≤ polyArea ws + 2 * Δx * Y1 + 2 * Δy * W_B :=
    polyArea_le_add_box_pad hvs'_ccw (andrewHull_ccw hps_lex)
      hΔx_pos.le hΔy_pos.le hWB_pos.le hY1_pos.le hvs'_spanX hws_spanY hclose_ws
  have harea_vs' : polyArea vs' = (1 - η) ^ 2 * polyArea vs :=
    polyArea_map_scaleFromBase xMid (1 - η) vs
  have hloss_pad : 2 * Δx * Y1 + 2 * Δy * W_B ≤ (ε / 4) * Astar := by
    have hm1 := mul_le_mul_of_nonneg_right hΔx_le_eps hY1_pos.le
    have hm2 := mul_le_mul_of_nonneg_right hΔy_le_eps hWB_pos.le
    have hm3 := mul_le_mul_of_nonneg_left hArea_B (by positivity : (0 : ℝ) ≤ 4 * ε / 900)
    have h4c : (4 * 56 : ℝ) / 900 ≤ 1 / 4 := by norm_num
    have hm4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4c hε.le) hA_pos.le
    linarith
  have hfinal : (1 - ε) * Astar ≤ polyArea ws := by
    have h1 : 1 - ε / 2 ≤ (1 - η) ^ 2 := by
      have := sq_nonneg η; dsimp only [η] at this ⊢; linarith
    have h2 := mul_le_mul_of_nonneg_left hvs_gt.le (show 0 ≤ 1 - ε / 2 by linarith)
    have h3 := mul_le_mul_of_nonneg_right h1 hvs_pos.le
    have h4 : 1 - 3 * ε / 4 ≤ (1 - ε / 2) * (1 - ε / 8) := by nlinarith [sq_nonneg ε]
    have h5 := mul_le_mul_of_nonneg_right h4 hA_pos.le
    linarith [hpad, harea_vs', hloss_pad]
  exact ⟨i, idxs, hWB_pos, hY1_pos, hidxs_spec.1, hidxs_len, hidxs_lt, hps_vis, hws_valid, hfinal⟩

end Papers.arxiv_2206_02396
