module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.ObliqueTriangleAPI
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic

/-!
# Horizontal-Base Trapezoids and Triangles API

Topological, convex-hull, bounding-line, and oblique-coordinate API for `HorizTrapOrTri` and
`ObliqueTriangle.toHorizTrapOrTri` in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Papers.arxiv_2201_11545

public section

/-- Left first `Ψ`-coordinate of `TΩ : HorizTrapOrTri` as a function of `b`. -/
noncomputable def HorizTrapOrTri.leftA (TΩ : HorizTrapOrTri) (b : ℝ) : ℝ :=
  TΩ.leftX (Real.sqrt 3 * b / 2) - b / 2

/-- Right first `Ψ`-coordinate of `TΩ : HorizTrapOrTri` as a function of `b`. -/
noncomputable def HorizTrapOrTri.rightA (TΩ : HorizTrapOrTri) (b : ℝ) : ℝ :=
  TΩ.rightX (Real.sqrt 3 * b / 2) - b / 2

theorem HorizTrapOrTri.leftA_def (TΩ : HorizTrapOrTri) (b : ℝ) :
    TΩ.leftA b = TΩ.leftX (Real.sqrt 3 * b / 2) - b / 2 := by rfl

theorem HorizTrapOrTri.rightA_def (TΩ : HorizTrapOrTri) (b : ℝ) :
    TΩ.rightA b = TΩ.rightX (Real.sqrt 3 * b / 2) - b / 2 := by rfl

@[simp] theorem HorizTrapOrTri.leftX_yBot (T : HorizTrapOrTri) : T.leftX T.yBot = T.xBotL := by
  rw [HorizTrapOrTri.leftX_def]; simp

@[simp] theorem HorizTrapOrTri.leftX_yTop (T : HorizTrapOrTri) : T.leftX T.yTop = T.xTopL := by
  rw [HorizTrapOrTri.leftX_def]; simp [div_self (sub_ne_zero.mpr T.yBot_lt_yTop.ne')]

@[simp] theorem HorizTrapOrTri.rightX_yBot (T : HorizTrapOrTri) : T.rightX T.yBot = T.xBotR := by
  rw [HorizTrapOrTri.rightX_def]; simp

@[simp] theorem HorizTrapOrTri.rightX_yTop (T : HorizTrapOrTri) : T.rightX T.yTop = T.xTopR := by
  rw [HorizTrapOrTri.rightX_def]; simp [div_self (sub_ne_zero.mpr T.yBot_lt_yTop.ne')]

private lemma rightX_sub_leftX (T : HorizTrapOrTri) (y : ℝ) : T.rightX y - T.leftX y =
    (1 - (y - T.yBot) / (T.yTop - T.yBot)) * (T.xBotR - T.xBotL) +
      ((y - T.yBot) / (T.yTop - T.yBot)) * (T.xTopR - T.xTopL) := by
  rw [HorizTrapOrTri.leftX_def, HorizTrapOrTri.rightX_def]; ring

theorem HorizTrapOrTri.leftX_le_rightX {T : HorizTrapOrTri} {y : ℝ}
    (hy1 : T.yBot ≤ y) (hy2 : y ≤ T.yTop) : T.leftX y ≤ T.rightX y := by
  have hd := sub_pos.mpr T.yBot_lt_yTop
  have h1 : 0 ≤ (y - T.yBot) / (T.yTop - T.yBot) := div_nonneg (sub_nonneg.mpr hy1) hd.le
  have h2 : (y - T.yBot) / (T.yTop - T.yBot) ≤ 1 := (div_le_one hd).mpr (by linarith)
  rw [← sub_nonneg, rightX_sub_leftX]; nlinarith [T.bot_le, T.top_le]

theorem HorizTrapOrTri.leftX_lt_rightX {T : HorizTrapOrTri} {y : ℝ}
    (hy1 : T.yBot < y) (hy2 : y < T.yTop) : T.leftX y < T.rightX y := by
  have hd := sub_pos.mpr T.yBot_lt_yTop; have ht0 := div_pos (sub_pos.mpr hy1) hd
  have ht1 : 0 < 1 - (y - T.yBot) / (T.yTop - T.yBot) := by rw [sub_pos, div_lt_one hd]; linarith
  rw [← sub_pos, rightX_sub_leftX]; rcases T.nondeg with hb | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos ht1 (sub_pos.mpr hb))
      (mul_nonneg ht0.le (sub_nonneg.mpr T.top_le))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1.le (sub_nonneg.mpr T.bot_le))
      (mul_pos ht0 (sub_pos.mpr ht))

/-- Continuity of the left bounding coordinate `T.leftX`. -/
theorem HorizTrapOrTri.continuous_leftX (T : HorizTrapOrTri) : Continuous T.leftX := by
  rw [funext T.leftX_def]; fun_prop

/-- Continuity of the right bounding coordinate `T.rightX`. -/
theorem HorizTrapOrTri.continuous_rightX (T : HorizTrapOrTri) : Continuous T.rightX := by
  rw [funext T.rightX_def]; fun_prop

theorem HorizTrapOrTri.interiorSet_subset_toSet (T : HorizTrapOrTri) :
    T.interiorSet ⊆ T.toSet := by
  intro v hv
  simp only [HorizTrapOrTri.mem_interiorSet, HorizTrapOrTri.mem_toSet] at hv ⊢
  exact ⟨hv.1.le, hv.2.1.le, hv.2.2.1.le, hv.2.2.2.le⟩

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) := PiLp.continuous_apply 2 _ i

theorem HorizTrapOrTri.isClosed_toSet (T : HorizTrapOrTri) : IsClosed T.toSet := by
  simp only [toSet_def, Set.ofPred_and]
  have c1 := continuous_coord 1; have c0 := continuous_coord 0
  exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
    ((isClosed_le (T.continuous_leftX.comp c1) c0).inter
      (isClosed_le c0 (T.continuous_rightX.comp c1))))

theorem HorizTrapOrTri.isOpen_interiorSet (T : HorizTrapOrTri) : IsOpen T.interiorSet := by
  simp only [interiorSet_def, Set.ofPred_and]
  have c1 := continuous_coord 1; have c0 := continuous_coord 0
  exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
    ((isOpen_lt (T.continuous_leftX.comp c1) c0).inter
      (isOpen_lt c0 (T.continuous_rightX.comp c1))))

theorem HorizTrapOrTri.interior_toSet (T : HorizTrapOrTri) : interior T.toSet = T.interiorSet := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_)
    (interior_maximal T.interiorSet_subset_toSet T.isOpen_interiorSet)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  have hpt (dx dy : ℝ) (hlt : dx ^ 2 + dy ^ 2 < r ^ 2) :
      WithLp.toLp 2 ![v 0 + dx, v 1 + dy] ∈ T.toSet := hball (by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simpa [sq_abs, Real.sqrt_lt' hr] using hlt)
  have hb := hpt 0 (-(r / 2)) (by nlinarith); have ht := hpt 0 (r / 2) (by nlinarith)
  have hl := hpt (-(r / 2)) 0 (by nlinarith); have hri := hpt (r / 2) 0 (by nlinarith)
  simp only [mem_toSet, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hb ht hl hri
  rw [HorizTrapOrTri.mem_interiorSet]
  exact ⟨by linarith [hb.1], by linarith [ht.2.1], by linarith [hl.2.2.1], by linarith [hri.2.2.2]⟩

theorem HorizTrapOrTri.frontier_toSet (T : HorizTrapOrTri) :
    frontier T.toSet = T.toSet \ T.interiorSet := by
  rw [frontier, T.isClosed_toSet.closure_eq, T.interior_toSet]

theorem HorizTrapOrTri.toSet_eq_convexHull_corners (T : HorizTrapOrTri) :
    T.toSet = convexHull ℝ
      {WithLp.toLp 2 ![T.xBotL, T.yBot], WithLp.toLp 2 ![T.xBotR, T.yBot],
       WithLp.toLp 2 ![T.xTopL, T.yTop], WithLp.toLp 2 ![T.xTopR, T.yTop]} := by
  let pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {pt T.xBotL T.yBot, pt T.xBotR T.yBot, pt T.xTopL T.yTop, pt T.xTopR T.yTop}
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (convexHull_min ?_ ?_)
  · simp only [mem_toSet] at hv; have hd := sub_pos.mpr T.yBot_lt_yTop
    let t := (v 1 - T.yBot) / (T.yTop - T.yBot); have hc := convex_convexHull ℝ S
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hv.1) hd.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith [hv.2.1]))
    have hseg {x₀ x₁ : ℝ} (h0 : pt x₀ T.yBot ∈ S) (h1 : pt x₁ T.yTop ∈ S) :
        pt (x₀ + t * (x₁ - x₀)) (v 1) ∈ convexHull ℝ S := by
      convert hc (subset_convexHull ℝ S h0) (subset_convexHull ℝ S h1) ht1 ht0 (by ring) using 1
      ext i; fin_cases i <;> [change x₀ + t * (x₁ - x₀) = (1 - t) * x₀ + t * x₁;
        change v 1 = (1 - t) * T.yBot + t * T.yTop] <;> [ring;
        (dsimp [t]; field_simp [hd.ne']; ring)]
    have hpL : pt (T.leftX (v 1)) (v 1) ∈ convexHull ℝ S := by
      rw [T.leftX_def]; exact hseg (by simp [S]) (by simp [S])
    have hpR : pt (T.rightX (v 1)) (v 1) ∈ convexHull ℝ S := by
      rw [T.rightX_def]; exact hseg (by simp [S]) (by simp [S])
    rcases eq_or_lt_of_le (T.leftX_le_rightX hv.1 hv.2.1) with hLR | hLR
    · convert hpL using 1; ext i; fin_cases i <;>
        [change v 0 = T.leftX (v 1); change v 1 = v 1] <;> [linarith [hv.2.2.1, hv.2.2.2]; rfl]
    · have hdf := sub_pos.mpr hLR
      let s := (v 0 - T.leftX (v 1)) / (T.rightX (v 1) - T.leftX (v 1))
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hv.2.2.1) hdf.le
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hdf).mpr (by linarith [hv.2.2.2]))
      convert hc hpL hpR hs1 hs0 (by ring) using 1; ext i; fin_cases i <;>
        [change v 0 = (1 - s) * T.leftX (v 1) + s * T.rightX (v 1);
         change v 1 = (1 - s) * v 1 + s * v 1] <;>
        [(dsimp [s]; field_simp [hdf.ne']; ring); ring]
  · rintro p (rfl | rfl | rfl | rfl) <;> simp [T.yBot_lt_yTop.le, T.bot_le, T.top_le]
  · intro x hx y hy a b ha hb hab
    simp only [mem_toSet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, leftX_def,
      rightX_def] at hx hy ⊢
    have hlin (c₀ c₁ : ℝ) : c₀ + (a * x 1 + b * y 1 - T.yBot) / (T.yTop - T.yBot) * (c₁ - c₀) =
        a * (c₀ + (x 1 - T.yBot) / (T.yTop - T.yBot) * (c₁ - c₀)) +
        b * (c₀ + (y 1 - T.yBot) / (T.yTop - T.yBot) * (c₁ - c₀)) := by
      linear_combination -(c₀ - T.yBot / (T.yTop - T.yBot) * (c₁ - c₀)) * hab
    have hyb : T.yBot = a * T.yBot + b * T.yBot := by linear_combination -T.yBot * hab
    have hyt : T.yTop = a * T.yTop + b * T.yTop := by linear_combination -T.yTop * hab
    exact ⟨by nlinarith [hx.1, hy.1, hyb], by nlinarith [hx.2.1, hy.2.1, hyt],
      by rw [hlin]; nlinarith [hx.2.2.1, hy.2.2.1], by rw [hlin]; nlinarith [hx.2.2.2, hy.2.2.2]⟩

/-- Embed an `ObliqueTriangle` as a `HorizTrapOrTri`. -/
noncomputable def ObliqueTriangle.toHorizTrapOrTri (T : ObliqueTriangle) : HorizTrapOrTri where
  yBot := Real.sqrt 3 * min T.y (T.y + T.side) / 2
  yTop := Real.sqrt 3 * max T.y (T.y + T.side) / 2
  xBotL := if 0 < T.side then T.x + T.y / 2 else T.x + (T.y + T.side) / 2
  xBotR := if 0 < T.side then T.x + T.side + T.y / 2 else T.x + (T.y + T.side) / 2
  xTopL := if 0 < T.side then T.x + (T.y + T.side) / 2 else T.x + T.side + T.y / 2
  xTopR := if 0 < T.side then T.x + (T.y + T.side) / 2 else T.x + T.y / 2
  yBot_lt_yTop := by
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rcases lt_or_gt_of_ne T.side_ne_zero with h | h <;>
      [rw [min_eq_right (by linarith), max_eq_left (by linarith)];
       rw [min_eq_left (by linarith), max_eq_right (by linarith)]] <;> nlinarith
  bot_le := by split_ifs <;> linarith
  top_le := by
    have hs := T.side_ne_zero
    split_ifs with h <;> [linarith; linarith [lt_of_le_of_ne (not_lt.mp h) hs]]
  nondeg := by
    have hs := T.side_ne_zero
    split_ifs with h <;> [exact Or.inl (by linarith);
      exact Or.inr (by linarith [lt_of_le_of_ne (not_lt.mp h) hs])]

@[simp] theorem ObliqueTriangle.toHorizTrapOrTri_yBot (T : ObliqueTriangle) :
    T.toHorizTrapOrTri.yBot = Real.sqrt 3 * min T.y (T.y + T.side) / 2 := by rfl

@[simp] theorem ObliqueTriangle.toHorizTrapOrTri_yTop (T : ObliqueTriangle) :
    T.toHorizTrapOrTri.yTop = Real.sqrt 3 * max T.y (T.y + T.side) / 2 := by rfl

private lemma toHorizTrapOrTri_lr (T : ObliqueTriangle) (b : ℝ) :
    (0 < T.side → T.toHorizTrapOrTri.leftX (Real.sqrt 3 * b / 2) = T.x + b / 2 ∧
      T.toHorizTrapOrTri.rightX (Real.sqrt 3 * b / 2) = T.x + T.side + T.y - b / 2) ∧
    (T.side < 0 → T.toHorizTrapOrTri.leftX (Real.sqrt 3 * b / 2) = T.x + T.y + T.side - b / 2 ∧
      T.toHorizTrapOrTri.rightX (Real.sqrt 3 * b / 2) = T.x + b / 2) := by
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [HorizTrapOrTri.leftX_def,
      HorizTrapOrTri.rightX_def, ObliqueTriangle.toHorizTrapOrTri, h, not_lt.mpr h.le, ↓reduceIte]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> field_simp [h3, h.ne'] <;> ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> field_simp [h3, h.ne] <;> ring

@[simp] theorem ObliqueTriangle.toHorizTrapOrTri_toSet (T : ObliqueTriangle) :
    T.toHorizTrapOrTri.toSet = T.toSet := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [T.mem_toSet_iff, LinearEquiv.symm_apply_apply]
  simp only [HorizTrapOrTri.mem_toSet, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
    toHorizTrapOrTri_yBot, toHorizTrapOrTri_yTop]
  have hlr := toHorizTrapOrTri_lr T p.2; rcases lt_or_gt_of_ne T.side_ne_zero with h | h <;>
    [rw [T.coordsSet_neg h, (hlr.2 h).1, (hlr.2 h).2, min_eq_right (by linarith),
      max_eq_left (by linarith)]; rw [T.coordsSet_pos h, (hlr.1 h).1, (hlr.1 h).2,
      min_eq_left (by linarith), max_eq_right (by linarith)]] <;>
    exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by nlinarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩⟩

@[simp] theorem ObliqueTriangle.toHorizTrapOrTri_interiorSet (T : ObliqueTriangle) :
    T.toHorizTrapOrTri.interiorSet = T.interiorSet := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [T.mem_interiorSet_iff, LinearEquiv.symm_apply_apply]
  simp only [HorizTrapOrTri.mem_interiorSet, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
    toHorizTrapOrTri_yBot, toHorizTrapOrTri_yTop]
  have hlr := toHorizTrapOrTri_lr T p.2; rcases lt_or_gt_of_ne T.side_ne_zero with h | h <;>
    [rw [T.interiorCoordsSet_neg h, (hlr.2 h).1, (hlr.2 h).2, min_eq_right (by linarith),
      max_eq_left (by linarith)]; rw [T.interiorCoordsSet_pos h, (hlr.1 h).1, (hlr.1 h).2,
      min_eq_left (by linarith), max_eq_right (by linarith)]] <;>
    exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨by linarith, by nlinarith, by linarith⟩,
      fun ⟨_, _, _⟩ ↦ ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩⟩

/-- The four bounding lines (top horizontal, bottom horizontal, left slant, right slant) of a
`HorizTrapOrTri`. -/
noncomputable def HorizTrapOrTri.boundingLines (S : HorizTrapOrTri) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact {{v | v 1 = S.yTop}, {v | v 1 = S.yBot},
    {v | v 0 = S.leftX (v 1)}, {v | v 0 = S.rightX (v 1)}}

@[simp] theorem HorizTrapOrTri.mem_boundingLines {S : HorizTrapOrTri}
    {ℓ : Set (EuclideanSpace ℝ (Fin 2))} : ℓ ∈ S.boundingLines ↔ ℓ = {v | v 1 = S.yTop} ∨
      ℓ = {v | v 1 = S.yBot} ∨ ℓ = {v | v 0 = S.leftX (v 1)} ∨
      ℓ = {v | v 0 = S.rightX (v 1)} := by
  classical simp [HorizTrapOrTri.boundingLines]

theorem HorizTrapOrTri.mem_oblique_toSet_iff {TΩ : HorizTrapOrTri} {bMin bMax : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    (a b : ℝ) : obliqueEquiv (a, b) ∈ TΩ.toSet ↔
      bMin ≤ b ∧ b ≤ bMax ∧ TΩ.leftA b ≤ a ∧ a ≤ TΩ.rightA b := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [HorizTrapOrTri.mem_toSet, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
    hBot, hTop, HorizTrapOrTri.leftA_def, HorizTrapOrTri.rightA_def]
  exact ⟨fun ⟨_, _, _, _⟩ ↦ ⟨(mul_le_mul_iff_right₀ h3).mp (by linarith),
    (mul_le_mul_iff_right₀ h3).mp (by linarith), by linarith, by linarith⟩,
    fun ⟨_, _, _, _⟩ ↦ ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩⟩

theorem HorizTrapOrTri.leftA_lt_rightA {TΩ : HorizTrapOrTri} {bMin bMax : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    {b : ℝ} (hb1 : bMin < b) (hb2 : b < bMax) : TΩ.leftA b < TΩ.rightA b := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have := TΩ.leftX_lt_rightX (y := Real.sqrt 3 * b / 2) (by rw [hBot]; nlinarith)
    (by rw [hTop]; nlinarith)
  simp only [HorizTrapOrTri.leftA_def, HorizTrapOrTri.rightA_def]; linarith

theorem ObliqueTriangle.mem_toSet_oblique {T : ObliqueTriangle} {p : ℝ × ℝ} :
    obliqueEquiv p ∈ T.toSet ↔ p ∈ T.coordsSet := by
  rw [T.mem_toSet_iff, LinearEquiv.symm_apply_apply]

theorem ObliqueTriangle.mem_interiorSet_oblique {T : ObliqueTriangle} {p : ℝ × ℝ} :
    obliqueEquiv p ∈ T.interiorSet ↔ p ∈ T.interiorCoordsSet := by
  rw [T.mem_interiorSet_iff, LinearEquiv.symm_apply_apply]

theorem ObliqueTriangle.interiorSet_subset_toSet (T : ObliqueTriangle) :
    T.interiorSet ⊆ T.toSet := by
  rw [← T.toHorizTrapOrTri_interiorSet, ← T.toHorizTrapOrTri_toSet]
  exact T.toHorizTrapOrTri.interiorSet_subset_toSet

theorem ObliqueTriangle.corners_mem_coordsSet (T : ObliqueTriangle) :
    (T.x, T.y) ∈ T.coordsSet ∧ (T.x + T.side, T.y) ∈ T.coordsSet ∧
      (T.x, T.y + T.side) ∈ T.coordsSet := by
  rcases lt_or_gt_of_ne T.side_ne_zero with h | h <;> [rw [T.coordsSet_neg h];
    rw [T.coordsSet_pos h]] <;> exact ⟨⟨le_rfl, le_rfl, by linarith⟩,
    ⟨by linarith, le_rfl, by linarith⟩, ⟨le_rfl, by linarith, by linarith⟩⟩

/-- Every `Ψ`-coordinate pair in a tile `T ∈ tiles` lies inside the oblique trapezoid bounds
of `TΩ`. -/
theorem ObliqueTriangle.coords_mem_trap_bounds {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles)
    {TΩ : HorizTrapOrTri} (hTΩ : TΩ.toSet = Ω) {bMin bMax : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    {T : ObliqueTriangle} (hT : T ∈ tiles) {a b : ℝ} (hab : (a, b) ∈ T.coordsSet) :
    bMin ≤ b ∧ b ≤ bMax ∧ TΩ.leftA b ≤ a ∧ a ≤ TΩ.rightA b := by
  rw [← TΩ.mem_oblique_toSet_iff hBot hTop, hTΩ, ← ((isEquilateralTiling_def Ω tiles).mp htil).1]
  exact Set.mem_iUnion₂.mpr ⟨T, hT, ObliqueTriangle.mem_toSet_oblique.mpr hab⟩

end

end Papers.arxiv_2201_11545
