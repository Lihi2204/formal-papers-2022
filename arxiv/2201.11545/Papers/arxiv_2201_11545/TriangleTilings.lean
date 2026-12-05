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

public import Papers.arxiv_2201_11545.TriangleGridCounting
public import Papers.arxiv_2201_11545.TrapezoidCoordBound
import Mathlib.Tactic

/-!
# Equilateral Triangle Tilings: Rescaling Bound

Formalization of the main equilateral-triangle rescaling theorem (`Theorem t:intro_strongt` /
`Theorem t:strongt`) of `arXiv:2201.11545` under standard Lean axioms, re-exporting the
grid-counting results of `TriangleGridCounting`.

## Main declarations

- `ObliqueTriangle.toHorizTrapOrTri_injective`: injectivity of the embedding of
  `ObliqueTriangle` into `HorizTrapOrTri`.
- `equilateral_triangle_tiling_rescale` (`Theorem t:intro_strongt` / `Theorem t:strongt`):
  rescaling bound `4 ^ ((2 * n - 2) / 3)` for equilateral triangle tilings with `n` tiles.

## Source correspondence

- Section `s:triangles`: `Theorem t:strongt` (`main.tex:1495-1505`) and `Theorem t:intro_strongt`
  (`main.tex:291-294`).
-/

namespace Papers.arxiv_2201_11545

public section

/-! ### Coordinate Transport Infrastructure -/

private lemma mem_coordsSet_iff_div {T : ObliqueTriangle} {p : ℝ × ℝ} :
    p ∈ T.coordsSet ↔ 0 ≤ (p.1 - T.x) / T.side ∧ 0 ≤ (p.2 - T.y) / T.side ∧
      (p.1 - T.x) / T.side + (p.2 - T.y) / T.side ≤ 1 := by
  rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
  · rw [T.coordsSet_neg hn, Set.mem_ofPred_eq, le_div_iff_of_neg hn, le_div_iff_of_neg hn,
      ← add_div, div_le_iff_of_neg hn]
    constructor <;> exact fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩
  · rw [T.coordsSet_pos hp, Set.mem_ofPred_eq, le_div_iff₀ hp, le_div_iff₀ hp, ← add_div,
      div_le_iff₀ hp]
    constructor <;> exact fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩

private lemma mem_interiorCoordsSet_iff_div {T : ObliqueTriangle} {p : ℝ × ℝ} :
    p ∈ T.interiorCoordsSet ↔ 0 < (p.1 - T.x) / T.side ∧ 0 < (p.2 - T.y) / T.side ∧
      (p.1 - T.x) / T.side + (p.2 - T.y) / T.side < 1 := by
  rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
  · rw [T.interiorCoordsSet_neg hn, Set.mem_ofPred_eq, lt_div_iff_of_neg hn,
      lt_div_iff_of_neg hn, ← add_div, div_lt_iff_of_neg hn]
    constructor <;> exact fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩
  · rw [T.interiorCoordsSet_pos hp, Set.mem_ofPred_eq, lt_div_iff₀ hp, lt_div_iff₀ hp,
      ← add_div, div_lt_iff₀ hp]
    constructor <;> exact fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩

private noncomputable def planeEquivOfCoords (e : ℝ × ℝ ≃ ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
  obliqueEquiv.toEquiv.symm.trans (e.trans obliqueEquiv.toEquiv)

private lemma planeEquivOfCoords_mem_image (e : ℝ × ℝ ≃ ℝ × ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) :
    obliqueEquiv p ∈ planeEquivOfCoords e '' S ↔ obliqueEquiv (e.symm p) ∈ S :=
  ⟨fun ⟨w, hw, hwe⟩ ↦ by
    rwa [← show w = obliqueEquiv (e.symm p) by
      simpa [planeEquivOfCoords] using congr_arg (planeEquivOfCoords e).symm hwe],
   fun hp ↦ ⟨obliqueEquiv (e.symm p), hp, by simp [planeEquivOfCoords]⟩⟩

private lemma toSet_eq_image_of_coordsEquiv {e : ℝ × ℝ ≃ ℝ × ℝ}
    {fT : ObliqueTriangle → ObliqueTriangle}
    (hc : ∀ T p, p ∈ (fT T).coordsSet ↔ e.symm p ∈ T.coordsSet) (T : ObliqueTriangle) :
    (fT T).toSet = planeEquivOfCoords e '' T.toSet := by
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [planeEquivOfCoords_mem_image, ObliqueTriangle.mem_toSet_oblique,
    ObliqueTriangle.mem_toSet_oblique, hc]

private lemma interiorSet_eq_image_of_coordsEquiv {e : ℝ × ℝ ≃ ℝ × ℝ}
    {fT : ObliqueTriangle → ObliqueTriangle}
    (hi : ∀ T p, p ∈ (fT T).interiorCoordsSet ↔ e.symm p ∈ T.interiorCoordsSet)
    (T : ObliqueTriangle) :
    (fT T).interiorSet = planeEquivOfCoords e '' T.interiorSet := by
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [planeEquivOfCoords_mem_image, ObliqueTriangle.mem_interiorSet_oblique,
    ObliqueTriangle.mem_interiorSet_oblique, hi]

private lemma isEquilateralTiling_of_coordsEquiv [DecidableEq ObliqueTriangle]
    {e : ℝ × ℝ ≃ ℝ × ℝ} {fT : ObliqueTriangle → ObliqueTriangle}
    (hc : ∀ T p, p ∈ (fT T).coordsSet ↔ e.symm p ∈ T.coordsSet)
    (hi : ∀ T p, p ∈ (fT T).interiorCoordsSet ↔ e.symm p ∈ T.interiorCoordsSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {tiles : Finset ObliqueTriangle}
    (htil : IsEquilateralTiling Ω tiles) :
    IsEquilateralTiling (planeEquivOfCoords e '' Ω) (tiles.image fT) := by
  obtain ⟨hcov, hdisj⟩ := (isEquilateralTiling_def Ω tiles).mp htil
  rw [isEquilateralTiling_def]
  refine ⟨?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
    refine ⟨by rintro ⟨_, ⟨T, hT, rfl⟩, hv⟩
               rw [toSet_eq_image_of_coordsEquiv hc] at hv; rcases hv with ⟨w, hw, rfl⟩
               exact ⟨w, hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, hw⟩, rfl⟩,
      by rintro ⟨w, hw, hwe⟩; rcases Set.mem_iUnion₂.mp (hcov.symm ▸ hw) with ⟨T, hT, hwT⟩
         exact ⟨fT T, ⟨T, hT, rfl⟩, (toSet_eq_image_of_coordsEquiv hc T).symm ▸ ⟨w, hwT, hwe⟩⟩⟩
  · rcases Finset.mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨T₂, hT₂, rfl⟩
    rw [Function.onFun, interiorSet_eq_image_of_coordsEquiv hi,
      interiorSet_eq_image_of_coordsEquiv hi]
    exact Set.disjoint_left.mpr fun _ ⟨x, hx, hxv⟩ ⟨y, hy, hyx⟩ ↦
      (Set.disjoint_left.mp (hdisj hT₁ hT₂ (fun h ↦ hne (congr_arg fT h)))) hx
        ((planeEquivOfCoords e).injective (hyx.trans hxv.symm) ▸ hy)

private noncomputable def affineCoordsEquiv (cx cy c : ℝ) (hc : c ≠ 0) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun p := (cx + c * p.1, cy + c * p.2)
  invFun p := ((p.1 - cx) / c, (p.2 - cy) / c)
  left_inv p := by ext <;> simp [hc]
  right_inv p := by ext <;> simp [mul_div_cancel₀ _ hc]

private def affineTri (cx cy c : ℝ) (hc : c ≠ 0) (T : ObliqueTriangle) : ObliqueTriangle :=
  ⟨cx + c * T.x, cy + c * T.y, c * T.side, mul_ne_zero hc T.side_ne_zero⟩

private lemma affineTri_inj (cx cy c : ℝ) (hc : c ≠ 0) :
    Function.Injective (affineTri cx cy c hc) := fun T₁ T₂ h ↦ by
  rcases T₁ with ⟨x₁, y₁, s₁, _⟩; rcases T₂ with ⟨x₂, y₂, s₂, _⟩
  simp only [affineTri, ObliqueTriangle.mk.injEq] at h
  ext
  · exact mul_left_cancel₀ hc (add_left_cancel h.1)
  · exact mul_left_cancel₀ hc (add_left_cancel h.2.1)
  · exact mul_left_cancel₀ hc h.2.2

private lemma affine_div_eq {a cx c x s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) :
    ((a - cx) / c - x) / s = (a - (cx + c * x)) / (c * s) := by
  field_simp [hc, hs]; ring

private lemma affineTri_coords (cx cy c : ℝ) (hc : c ≠ 0) (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ (affineTri cx cy c hc T).coordsSet ↔
      (affineCoordsEquiv cx cy c hc).symm p ∈ T.coordsSet := by
  simp only [mem_coordsSet_iff_div, affineCoordsEquiv, Equiv.coe_fn_symm_mk, affineTri,
    affine_div_eq hc T.side_ne_zero]

private lemma affineTri_interiorCoords (cx cy c : ℝ) (hc : c ≠ 0) (T : ObliqueTriangle)
    (p : ℝ × ℝ) : p ∈ (affineTri cx cy c hc T).interiorCoordsSet ↔
      (affineCoordsEquiv cx cy c hc).symm p ∈ T.interiorCoordsSet := by
  simp only [mem_interiorCoordsSet_iff_div, affineCoordsEquiv, Equiv.coe_fn_symm_mk, affineTri,
    affine_div_eq hc T.side_ne_zero]

/-! ### `HorizTrapOrTri` Recovery and Injectivity -/

private lemma interval_eq_of_iff {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h : ∀ x, a₁ ≤ x ∧ x ≤ a₂ ↔ b₁ ≤ x ∧ x ≤ b₂) : a₁ = b₁ ∧ a₂ = b₂ := by
  have p1 : a₁ ≤ b₁ ∧ b₁ ≤ a₂ := (h b₁).mpr ⟨le_rfl, hb⟩
  have p2 : b₁ ≤ a₁ ∧ a₁ ≤ b₂ := (h a₁).mp ⟨le_rfl, ha⟩
  have p3 : b₁ ≤ a₂ ∧ a₂ ≤ b₂ := (h a₂).mp ⟨ha, le_rfl⟩
  have p4 : a₁ ≤ b₂ ∧ b₂ ≤ a₂ := (h b₂).mpr ⟨hb, le_rfl⟩
  exact ⟨le_antisymm p1.1 p2.1, le_antisymm p3.2 p4.2⟩

private lemma toHorizTrapOrTri_corners (T : ObliqueTriangle) :
    (0 < T.side →
      T.toHorizTrapOrTri.xBotL = T.x + T.y / 2 ∧
      T.toHorizTrapOrTri.xBotR = T.x + T.side + T.y / 2 ∧
      T.toHorizTrapOrTri.xTopL = T.x + (T.y + T.side) / 2 ∧
      T.toHorizTrapOrTri.xTopR = T.x + (T.y + T.side) / 2) ∧
    (T.side < 0 →
      T.toHorizTrapOrTri.xBotL = T.x + (T.y + T.side) / 2 ∧
      T.toHorizTrapOrTri.xBotR = T.x + (T.y + T.side) / 2 ∧
      T.toHorizTrapOrTri.xTopL = T.x + T.side + T.y / 2 ∧
      T.toHorizTrapOrTri.xTopR = T.x + T.y / 2) := by
  have hle := T.toHorizTrapOrTri.yBot_lt_yTop.le
  have hbot (b₀ x : ℝ) (hb : T.toHorizTrapOrTri.yBot = Real.sqrt 3 * b₀ / 2) :
      T.toHorizTrapOrTri.xBotL ≤ x ∧ x ≤ T.toHorizTrapOrTri.xBotR ↔
        (x - b₀ / 2, b₀) ∈ T.coordsSet := by
    rw [← T.mem_toSet_oblique, ← T.toHorizTrapOrTri_toSet, HorizTrapOrTri.mem_toSet,
      obliqueEquiv_apply_zero, obliqueEquiv_apply_one, ← hb,
      T.toHorizTrapOrTri.leftX_yBot, T.toHorizTrapOrTri.rightX_yBot]
    simp only [sub_add_cancel, le_rfl, hle, true_and]
  have htop (b₀ x : ℝ) (ht : T.toHorizTrapOrTri.yTop = Real.sqrt 3 * b₀ / 2) :
      T.toHorizTrapOrTri.xTopL ≤ x ∧ x ≤ T.toHorizTrapOrTri.xTopR ↔
        (x - b₀ / 2, b₀) ∈ T.coordsSet := by
    rw [← T.mem_toSet_oblique, ← T.toHorizTrapOrTri_toSet, HorizTrapOrTri.mem_toSet,
      obliqueEquiv_apply_zero, obliqueEquiv_apply_one, ← ht,
      T.toHorizTrapOrTri.leftX_yTop, T.toHorizTrapOrTri.rightX_yTop]
    simp only [sub_add_cancel, le_rfl, hle, true_and]
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
  · have p1 := interval_eq_of_iff T.toHorizTrapOrTri.bot_le
      (by linarith : T.x + T.y / 2 ≤ T.x + T.side + T.y / 2) fun x ↦ by
        rw [hbot T.y x (by rw [T.toHorizTrapOrTri_yBot, min_eq_left (by linarith)]),
          T.coordsSet_pos hp, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨by linarith, le_rfl, by linarith⟩⟩
    have p2 := interval_eq_of_iff T.toHorizTrapOrTri.top_le
      (le_rfl : T.x + (T.y + T.side) / 2 ≤ T.x + (T.y + T.side) / 2) fun x ↦ by
        rw [htop (T.y + T.side) x (by rw [T.toHorizTrapOrTri_yTop, max_eq_right (by linarith)]),
          T.coordsSet_pos hp, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    exact ⟨p1.1, p1.2, p2.1, p2.2⟩
  · have p1 := interval_eq_of_iff T.toHorizTrapOrTri.bot_le
      (le_rfl : T.x + (T.y + T.side) / 2 ≤ T.x + (T.y + T.side) / 2) fun x ↦ by
        rw [hbot (T.y + T.side) x (by rw [T.toHorizTrapOrTri_yBot, min_eq_right (by linarith)]),
          T.coordsSet_neg hn, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    have p2 := interval_eq_of_iff T.toHorizTrapOrTri.top_le
      (by linarith : T.x + T.side + T.y / 2 ≤ T.x + T.y / 2) fun x ↦ by
        rw [htop T.y x (by rw [T.toHorizTrapOrTri_yTop, max_eq_left (by linarith)]),
          T.coordsSet_neg hn, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨by linarith, le_rfl, by linarith⟩⟩
    exact ⟨p1.1, p1.2, p2.1, p2.2⟩

/-- Injectivity of the embedding `ObliqueTriangle.toHorizTrapOrTri`. -/
theorem ObliqueTriangle.toHorizTrapOrTri_injective :
    Function.Injective ObliqueTriangle.toHorizTrapOrTri := by
  have hrec (T : ObliqueTriangle) :
      (T.toHorizTrapOrTri.xBotR - T.toHorizTrapOrTri.xBotL) -
        (T.toHorizTrapOrTri.xTopR - T.toHorizTrapOrTri.xTopL) = T.side ∧
      T.toHorizTrapOrTri.yBot + T.toHorizTrapOrTri.yTop = Real.sqrt 3 * (2 * T.y + T.side) / 2 ∧
      T.toHorizTrapOrTri.xBotL + T.toHorizTrapOrTri.xBotR +
        T.toHorizTrapOrTri.xTopL + T.toHorizTrapOrTri.xTopR = 4 * T.x + 2 * T.y + 2 * T.side := by
    have hc := toHorizTrapOrTri_corners T
    rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
    · obtain ⟨h1, h2, h3, h4⟩ := hc.2 hn
      rw [T.toHorizTrapOrTri_yBot, T.toHorizTrapOrTri_yTop, min_eq_right (by linarith),
        max_eq_left (by linarith), h1, h2, h3, h4]
      exact ⟨by ring, by ring, by ring⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hc.1 hp
      rw [T.toHorizTrapOrTri_yBot, T.toHorizTrapOrTri_yTop, min_eq_left (by linarith),
        max_eq_right (by linarith), h1, h2, h3, h4]
      exact ⟨by ring, by ring, by ring⟩
  intro T₁ T₂ heq
  have h1 := hrec T₁; have h2 := hrec T₂; rw [heq] at h1
  have hs : T₁.side = T₂.side := by linarith [h1.1, h2.1]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hy : T₁.y = T₂.y := by
    have := mul_left_cancel₀ h3 (by linarith [h1.2.1, h2.2.1] :
      Real.sqrt 3 * (2 * T₁.y + T₁.side) = Real.sqrt 3 * (2 * T₂.y + T₂.side))
    linarith
  have hx : T₁.x = T₂.x := by linarith [h1.2.2, h2.2.2]
  ext <;> assumption

private lemma toHorizTrapOrTri_leftX_rightX (T : ObliqueTriangle) (b : ℝ) :
    (0 < T.side →
      T.toHorizTrapOrTri.leftX (Real.sqrt 3 * b / 2) = T.x + b / 2 ∧
      T.toHorizTrapOrTri.rightX (Real.sqrt 3 * b / 2) = T.x + T.side + T.y - b / 2) ∧
    (T.side < 0 →
      T.toHorizTrapOrTri.leftX (Real.sqrt 3 * b / 2) = T.x + T.y + T.side - b / 2 ∧
      T.toHorizTrapOrTri.rightX (Real.sqrt 3 * b / 2) = T.x + b / 2) := by
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc := toHorizTrapOrTri_corners T
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩ <;>
    simp only [HorizTrapOrTri.leftX_def, HorizTrapOrTri.rightX_def,
      T.toHorizTrapOrTri_yBot, T.toHorizTrapOrTri_yTop]
  · obtain ⟨h1, h2, h3c, h4⟩ := hc.1 hp
    rw [min_eq_left (by linarith), max_eq_right (by linarith), h1, h2, h3c, h4]
    constructor <;> field_simp [h3, hp.ne'] <;> ring
  · obtain ⟨h1, h2, h3c, h4⟩ := hc.2 hn
    rw [min_eq_right (by linarith), max_eq_left (by linarith), h1, h2, h3c, h4]
    constructor <;> field_simp [h3, hn.ne] <;> ring

/-! ### Rescaling of Equilateral Triangle Tilings -/

private noncomputable def lineA (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (obliqueEquiv.symm v).1 = c}

private noncomputable def lineB (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (obliqueEquiv.symm v).2 = c}

private noncomputable def lineAB (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (obliqueEquiv.symm v).1 + (obliqueEquiv.symm v).2 = c}

private lemma lineA_inj : Function.Injective lineA := fun a₁ a₂ h ↦ by
  have h1 : obliqueEquiv (a₁, 0) ∈ lineA a₁ := by simp [lineA]
  rw [h] at h1; simpa [lineA] using h1

private lemma lineB_inj : Function.Injective lineB := fun b₁ b₂ h ↦ by
  have h1 : obliqueEquiv (0, b₁) ∈ lineB b₁ := by simp [lineB]
  rw [h] at h1; simpa [lineB] using h1

private lemma lineA_ne_lineB (c₁ c₂ : ℝ) : lineA c₁ ≠ lineB c₂ := fun h ↦ by
  have h1 : obliqueEquiv (c₁, c₂ + 1) ∈ lineA c₁ := by simp [lineA]
  rw [h] at h1; simp [lineB] at h1

private lemma lineA_ne_lineAB (c₁ c₂ : ℝ) : lineA c₁ ≠ lineAB c₂ := fun h ↦ by
  have h1 : obliqueEquiv (c₁, c₂ - c₁ + 1) ∈ lineA c₁ := by simp [lineA]
  rw [h] at h1; simp only [lineAB, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] at h1
  linarith

private lemma lineB_ne_lineAB (c₁ c₂ : ℝ) : lineB c₁ ≠ lineAB c₂ := fun h ↦ by
  have h1 : obliqueEquiv (c₂ - c₁ + 1, c₁) ∈ lineB c₁ := by simp [lineB]
  rw [h] at h1; simp only [lineAB, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] at h1
  linarith

private lemma boundingLines_subset_three_families (T : ObliqueTriangle)
    {ℓ : Set (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ∈ T.toHorizTrapOrTri.boundingLines) :
    (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlr := toHorizTrapOrTri_leftX_rightX T
  have heqB (c : ℝ) : {v : EuclideanSpace ℝ (Fin 2) | v 1 = Real.sqrt 3 * c / 2} = lineB c := by
    ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
    simp only [Set.mem_ofPred_eq, obliqueEquiv_apply_one, lineB, LinearEquiv.symm_apply_apply]
    exact ⟨fun h ↦ mul_left_cancel₀ h3.ne' (by linarith), fun h ↦ by rw [h]⟩
  have heqA (g : ℝ → ℝ) (hg : ∀ b, g (Real.sqrt 3 * b / 2) = T.x + b / 2) :
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = g (v 1)} = lineA T.x := by
    ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
    simp only [Set.mem_ofPred_eq, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
      hg p.2, lineA, LinearEquiv.symm_apply_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heqAB (g : ℝ → ℝ) (hg : ∀ b, g (Real.sqrt 3 * b / 2) = T.x + T.y + T.side - b / 2) :
      {v : EuclideanSpace ℝ (Fin 2) | v 0 = g (v 1)} = lineAB (T.x + T.y + T.side) := by
    ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
    simp only [Set.mem_ofPred_eq, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
      hg p.2, lineAB, LinearEquiv.symm_apply_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [HorizTrapOrTri.mem_boundingLines] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨_, T.toHorizTrapOrTri_yTop ▸ heqB _⟩)
  · exact Or.inr (Or.inl ⟨_, T.toHorizTrapOrTri_yBot ▸ heqB _⟩)
  · rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
    · exact Or.inr (Or.inr ⟨_, heqAB _ (fun b ↦ ((hlr b).2 hn).1)⟩)
    · exact Or.inl ⟨_, heqA _ (fun b ↦ ((hlr b).1 hp).1)⟩
  · rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
    · exact Or.inl ⟨_, heqA _ (fun b ↦ ((hlr b).2 hn).2)⟩
    · exact Or.inr (Or.inr ⟨_, heqAB _ (fun b ↦ by rw [((hlr b).1 hp).2]; ring)⟩)

private lemma triangle_frontier (T : ObliqueTriangle) :
    frontier T.toSet = T.toSet \ T.interiorSet := by
  rw [← T.toHorizTrapOrTri_toSet, T.toHorizTrapOrTri.frontier_toSet,
    T.toHorizTrapOrTri_toSet, T.toHorizTrapOrTri_interiorSet]

private noncomputable def unitTri : ObliqueTriangle := ⟨0, 0, 1, one_ne_zero⟩

private def rot120CoordsEquiv : ℝ × ℝ ≃ ℝ × ℝ where
  toFun p := (1 - p.1 - p.2, p.1)
  invFun p := (p.2, 1 - p.1 - p.2)
  left_inv p := by ext <;> [rfl; (dsimp; ring)]
  right_inv p := by ext <;> [(dsimp; ring); rfl]

private noncomputable def rot120Plane : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
  planeEquivOfCoords rot120CoordsEquiv

private def rot120 (T : ObliqueTriangle) : ObliqueTriangle :=
  ⟨1 - T.x - T.y - T.side, T.x, T.side, T.side_ne_zero⟩

private lemma rot120_div_eq {a b x y s : ℝ} (hs : s ≠ 0) :
    (1 - a - b - y) / s = 1 - (a - (1 - x - y - s)) / s - (b - x) / s := by
  field_simp [hs]; ring

private lemma rot120_coords (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ (rot120 T).coordsSet ↔ rot120CoordsEquiv.symm p ∈ T.coordsSet := by
  simp only [mem_coordsSet_iff_div, rot120, rot120CoordsEquiv, Equiv.coe_fn_symm_mk]
  rw [rot120_div_eq (x := T.x) T.side_ne_zero]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by assumption, by linarith, by linarith⟩,
    fun ⟨_, _, _⟩ ↦ ⟨by linarith, by assumption, by linarith⟩⟩

private lemma rot120_interiorCoords (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ (rot120 T).interiorCoordsSet ↔ rot120CoordsEquiv.symm p ∈ T.interiorCoordsSet := by
  simp only [mem_interiorCoordsSet_iff_div, rot120, rot120CoordsEquiv, Equiv.coe_fn_symm_mk]
  rw [rot120_div_eq (x := T.x) T.side_ne_zero]
  exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by assumption, by linarith, by linarith⟩,
    fun ⟨_, _, _⟩ ↦ ⟨by linarith, by assumption, by linarith⟩⟩

private lemma rot120_toSet (T : ObliqueTriangle) : (rot120 T).toSet = rot120Plane '' T.toSet :=
  toSet_eq_image_of_coordsEquiv rot120_coords T

private lemma rot120_interiorSet (T : ObliqueTriangle) :
    (rot120 T).interiorSet = rot120Plane '' T.interiorSet :=
  interiorSet_eq_image_of_coordsEquiv rot120_interiorCoords T

private lemma rot120_unitTri : rot120 unitTri = unitTri := by ext <;> simp [rot120, unitTri]

private lemma rot120Plane_lineA (c : ℝ) : rot120Plane '' lineA c = lineB c := by
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [rot120Plane, planeEquivOfCoords_mem_image]; simp [lineA, lineB, rot120CoordsEquiv]

private lemma rot120Plane_lineB (c : ℝ) : rot120Plane '' lineB c = lineAB (1 - c) := by
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [rot120Plane, planeEquivOfCoords_mem_image]
  simp only [lineB, lineAB, rot120CoordsEquiv, Equiv.coe_fn_symm_mk,
    LinearEquiv.symm_apply_apply, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma rot120Plane_lineAB (c : ℝ) : rot120Plane '' lineAB c = lineA (1 - c) := by
  ext v; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective v
  rw [rot120Plane, planeEquivOfCoords_mem_image]
  simp only [lineAB, lineA, rot120CoordsEquiv, Equiv.coe_fn_symm_mk,
    LinearEquiv.symm_apply_apply, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private noncomputable def linesFamily (L : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (f : ℝ → Set (EuclideanSpace ℝ (Fin 2))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact L.filter (fun ℓ ↦ ∃ c, ℓ = f c)

private lemma mem_linesFamily {L : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    {f : ℝ → Set (EuclideanSpace ℝ (Fin 2))} {ℓ : Set (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ linesFamily L f ↔ ℓ ∈ L ∧ ∃ c, ℓ = f c := by
  classical
  simp [linesFamily]

private lemma linesFamily_one_sub (L : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (f : ℝ → Set (EuclideanSpace ℝ (Fin 2))) :
    linesFamily L (fun c ↦ f (1 - c)) = linesFamily L f := by
  ext ℓ; simp only [mem_linesFamily]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨c, h⟩ ↦ ⟨1 - c, h⟩, fun ⟨c, h⟩ ↦ ⟨1 - c, by rw [sub_sub_cancel]; exact h⟩⟩

private lemma lines_card_sum {L : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hlines : ∀ ℓ ∈ L, (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c)) :
    (linesFamily L lineA).card + (linesFamily L lineB).card + (linesFamily L lineAB).card =
      L.card := by
  classical
  have hd {f g : ℝ → Set (EuclideanSpace ℝ (Fin 2))} (hfg : ∀ c₁ c₂, f c₁ ≠ g c₂) :
      Disjoint (linesFamily L f) (linesFamily L g) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨_, _, e1⟩ := mem_linesFamily.mp h1; let ⟨_, _, e2⟩ := mem_linesFamily.mp h2
    hfg _ _ (e1.symm.trans e2)
  have hun : linesFamily L lineA ∪ linesFamily L lineB ∪ linesFamily L lineAB = L := by
    ext ℓ; simp only [Finset.mem_union, mem_linesFamily]
    exact ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun h ↦
      (hlines ℓ h).elim (fun hA ↦ Or.inl (Or.inl ⟨h, hA⟩))
        (fun h2 ↦ h2.elim (fun hB ↦ Or.inl (Or.inr ⟨h, hB⟩)) (fun hAB ↦ Or.inr ⟨h, hAB⟩))⟩
  conv_rhs => rw [← hun]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd lineA_ne_lineAB, hd lineB_ne_lineAB⟩),
    Finset.card_union_of_disjoint (hd lineA_ne_lineB)]

private noncomputable def rotLines (L : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact L.image (fun ℓ ↦ rot120Plane '' ℓ)

private lemma filter_rotLines (L : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    {f g : ℝ → Set (EuclideanSpace ℝ (Fin 2))} (himg : ∀ c, rot120Plane '' f c = g c) :
    linesFamily (rotLines L) g = (linesFamily L f).image (fun ℓ ↦ rot120Plane '' ℓ) := by
  classical
  have hinj := Set.image_injective.mpr rot120Plane.injective
  ext ℓ'; simp only [mem_linesFamily, rotLines, Finset.mem_image]
  exact ⟨by rintro ⟨⟨ℓ, hℓ, rfl⟩, c, hc⟩; exact ⟨ℓ, ⟨hℓ, c, hinj (hc.trans (himg c).symm)⟩, rfl⟩,
    by rintro ⟨ℓ, ⟨hℓ, c, rfl⟩, rfl⟩; exact ⟨⟨f c, hℓ, rfl⟩, c, himg c⟩⟩

private lemma rotLines_props {L : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hlines : ∀ ℓ ∈ L, (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c)) :
    (∀ ℓ ∈ rotLines L, (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c)) ∧
      (linesFamily (rotLines L) lineA).card = (linesFamily L lineAB).card ∧
      (linesFamily (rotLines L) lineB).card = (linesFamily L lineA).card ∧
      (linesFamily (rotLines L) lineAB).card = (linesFamily L lineB).card := by
  classical
  have hinj : Function.Injective (fun ℓ : Set (EuclideanSpace ℝ (Fin 2)) ↦ rot120Plane '' ℓ) :=
    Set.image_injective.mpr rot120Plane.injective
  refine ⟨fun ℓ' hℓ' ↦ ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp hℓ' with ⟨ℓ, hℓ, rfl⟩
    rcases hlines ℓ hℓ with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inr (Or.inl ⟨c, rot120Plane_lineA c⟩)
    · exact Or.inr (Or.inr ⟨1 - c, rot120Plane_lineB c⟩)
    · exact Or.inl ⟨1 - c, rot120Plane_lineAB c⟩
  · rw [filter_rotLines L (f := fun c ↦ lineAB (1 - c))
        fun c ↦ by rw [rot120Plane_lineAB]; ring_nf,
      linesFamily_one_sub, Finset.card_image_of_injective _ hinj]
  · rw [filter_rotLines L rot120Plane_lineA, Finset.card_image_of_injective _ hinj]
  · rw [filter_rotLines L (f := fun c ↦ lineB (1 - c))
        fun c ↦ by rw [rot120Plane_lineB]; ring_nf,
      linesFamily_one_sub, Finset.card_image_of_injective _ hinj]

private lemma rot120_frontier_cov [DecidableEq ObliqueTriangle] {tiles : Finset ObliqueTriangle}
    {L : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hcov : (unitTri.interiorSet ∩ ⋃ T ∈ tiles, frontier T.toSet) ⊆ ⋃ ℓ ∈ L, ℓ) :
    (unitTri.interiorSet ∩ ⋃ T ∈ tiles.image rot120, frontier T.toSet) ⊆
      ⋃ ℓ ∈ rotLines L, ℓ := by
  classical
  intro v ⟨hv_int, hv_f⟩
  have hv_int0 : rot120Plane.symm v ∈ unitTri.interiorSet := by
    have h1 : rot120Plane '' unitTri.interiorSet = unitTri.interiorSet := by
      rw [← rot120_interiorSet unitTri, rot120_unitTri]
    rw [← h1] at hv_int; rcases hv_int with ⟨w, hw, rfl⟩; simpa using hw
  rcases Set.mem_iUnion₂.mp hv_f with ⟨T', hT', hv_fT⟩
  rcases Finset.mem_image.mp hT' with ⟨T, hT, rfl⟩
  rw [triangle_frontier, rot120_toSet, rot120_interiorSet, ← Set.image_sdiff rot120Plane.injective,
    ← triangle_frontier] at hv_fT
  rcases hv_fT with ⟨w, hw, rfl⟩
  rcases Set.mem_iUnion₂.mp (hcov ⟨by simpa using hv_int0,
    Set.mem_iUnion₂.mpr ⟨T, hT, hw⟩⟩) with ⟨ℓ, hℓ, hwℓ⟩
  exact Set.mem_iUnion₂.mpr ⟨rot120Plane '' ℓ, Finset.mem_image_of_mem _ hℓ, ⟨w, hwℓ, rfl⟩⟩

private lemma convex_pos_of_ne {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (ht0 : 0 < t) (ht1 : t < 1) : 0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · exact add_pos_of_nonneg_of_pos (by simp) (mul_pos ht0 (lt_of_le_of_ne hb hab))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) ha') (mul_nonneg ht0.le hb)

private lemma mem_lineB_of_mem_y_coords {tiles : Finset ObliqueTriangle}
    (htil : IsEquilateralTiling unitTri.toSet tiles)
    {L : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hlines : ∀ ℓ ∈ L, (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c))
    (hcov : (unitTri.interiorSet ∩ ⋃ T ∈ tiles, frontier T.toSet) ⊆ ⋃ ℓ ∈ L, ℓ)
    {b : ℝ} (hb : b ∈ (tiles.image (·.y) ∪ tiles.image (fun T ↦ T.y + T.side)) \ {0, 1}) :
    lineB b ∈ L := by
  classical
  rw [Finset.mem_sdiff, Finset.mem_union] at hb
  have hb_ne : b ≠ 0 ∧ b ≠ 1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hb.2
  have hbot : unitTri.toHorizTrapOrTri.yBot = Real.sqrt 3 * 0 / 2 := by simp [unitTri]
  have htop : unitTri.toHorizTrapOrTri.yTop = Real.sqrt 3 * 1 / 2 := by simp [unitTri]
  have hb_range : 0 ≤ b ∧ b ≤ 1 := by
    rcases hb.1 with h | h <;> rcases Finset.mem_image.mp h with ⟨T, hT, rfl⟩
    · exact (ObliqueTriangle.coords_mem_trap_bounds htil unitTri.toHorizTrapOrTri_toSet hbot htop
        hT T.corners_mem_coordsSet.1).imp id And.left
    · exact (ObliqueTriangle.coords_mem_trap_bounds htil unitTri.toHorizTrapOrTri_toSet hbot htop
        hT T.corners_mem_coordsSet.2.2).imp id And.left
  have hb_oo : 0 < b ∧ b < 1 :=
    ⟨lt_of_le_of_ne hb_range.1 (Ne.symm hb_ne.1), lt_of_le_of_ne hb_range.2 hb_ne.2⟩
  obtain ⟨T, hT, hTy⟩ : ∃ T ∈ tiles, T.y = b := by
    rcases hb.1 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨T, hT, rfl⟩; exact ⟨T, hT, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨T, hT, hTs⟩
      have hpos : 0 < (tiles.filter (fun S ↦ S.y = b)).card := by
        rw [oblique_tiling_card_y_eq_card_y_add_side htil unitTri.toHorizTrapOrTri_toSet
          hbot htop hb_oo.1 hb_oo.2]
        exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hTs⟩⟩
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
      exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
  have hT_sub : T.toSet ⊆ unitTri.toSet :=
    ((isEquilateralTiling_def _ _).mp htil).1 ▸ Set.subset_biUnion_of_mem hT
  have hc1 : (T.x, b) ∈ unitTri.coordsSet := by
    rw [← ObliqueTriangle.mem_toSet_oblique, ← hTy]
    exact hT_sub (ObliqueTriangle.mem_toSet_oblique.mpr T.corners_mem_coordsSet.1)
  have hc2 : (T.x + T.side, b) ∈ unitTri.coordsSet := by
    rw [← ObliqueTriangle.mem_toSet_oblique, ← hTy]
    exact hT_sub (ObliqueTriangle.mem_toSet_oblique.mpr T.corners_mem_coordsSet.2.1)
  rw [unitTri.coordsSet_pos zero_lt_one] at hc1 hc2
  dsimp only [Set.mem_ofPred_eq, unitTri] at hc1 hc2
  have ha_cov : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ℓ ∈ L, obliqueEquiv (T.x + t * T.side, b) ∈ ℓ :=
    fun t ht ↦ by
      have h0 : 0 < T.x + t * T.side := by
        simpa [show (1 - t) * T.x + t * (T.x + T.side) = T.x + t * T.side by ring] using
          convex_pos_of_ne hc1.1 hc2.1 (fun h ↦ T.side_ne_zero (by linarith)) ht.1 ht.2
      have h1 : T.x + t * T.side + b < 1 := by
        have hpos := convex_pos_of_ne (by linarith [hc1.2.2] : 0 ≤ 1 - (T.x + b))
          (by linarith [hc2.2.2] : 0 ≤ 1 - (T.x + T.side + b))
          (fun h ↦ T.side_ne_zero (by linarith)) ht.1 ht.2
        linarith
      have ha_int : obliqueEquiv (T.x + t * T.side, b) ∈ unitTri.interiorSet := by
        rw [ObliqueTriangle.mem_interiorSet_oblique, unitTri.interiorCoordsSet_pos zero_lt_one]
        exact ⟨h0, hb_oo.1, by dsimp [unitTri]; linarith⟩
      have ha_T : obliqueEquiv (T.x + t * T.side, b) ∈ T.toSet := by
        rw [ObliqueTriangle.mem_toSet_oblique, mem_coordsSet_iff_div,
          show (T.x + t * T.side - T.x) / T.side = t by field_simp [T.side_ne_zero]; ring,
          show (b - T.y) / T.side = 0 by simp [hTy]]
        exact ⟨ht.1.le, le_rfl, by linarith [ht.2]⟩
      have ha_nint : obliqueEquiv (T.x + t * T.side, b) ∉ T.interiorSet := by
        rw [ObliqueTriangle.mem_interiorSet_oblique, mem_interiorCoordsSet_iff_div]; simp [hTy]
      obtain ⟨ℓ, hℓ, hm⟩ := Set.mem_iUnion₂.mp (hcov ⟨ha_int,
        Set.mem_iUnion₂.mpr ⟨T, hT, triangle_frontier T ▸ ⟨ha_T, ha_nint⟩⟩⟩)
      exact ⟨ℓ, hℓ, hm⟩
  choose f hfL hfm using fun t : Set.Ioo (0 : ℝ) 1 ↦ ha_cov t.1 t.2
  obtain ⟨ℓ₀, hinf⟩ := @Finite.exists_infinite_fiber _ L
    (Set.infinite_coe_iff.mpr (Set.Ioo_infinite zero_lt_one)) _
    (fun t : Set.Ioo (0 : ℝ) 1 ↦ (⟨f t, hfL t⟩ : L))
  have hinf' : ((fun t : Set.Ioo (0 : ℝ) 1 ↦ (⟨f t, hfL t⟩ : L)) ⁻¹' {ℓ₀}).Infinite :=
    Set.infinite_coe_iff.mp hinf
  obtain ⟨t₁, ht₁⟩ := hinf'.nonempty
  obtain ⟨t₂, ht₂, hne⟩ := (hinf'.sdiff (Set.finite_singleton t₁)).nonempty
  have hm₁ : obliqueEquiv (T.x + t₁.1 * T.side, b) ∈ ℓ₀.1 := congr_arg Subtype.val ht₁ ▸ hfm t₁
  have hm₂ : obliqueEquiv (T.x + t₂.1 * T.side, b) ∈ ℓ₀.1 := congr_arg Subtype.val ht₂ ▸ hfm t₂
  have hne12 : T.x + t₁.1 * T.side ≠ T.x + t₂.1 * T.side := fun h ↦
    hne (Set.mem_singleton_iff.mpr
      (Subtype.ext (mul_right_cancel₀ T.side_ne_zero (by linarith))).symm)
  rcases hlines ℓ₀.1 ℓ₀.2 with ⟨c, hℓ⟩ | ⟨c, hℓ⟩ | ⟨c, hℓ⟩ <;> rw [hℓ] at hm₁ hm₂
  · simp only [lineA, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] at hm₁ hm₂
    exact absurd (hm₁.trans hm₂.symm) hne12
  · simp only [lineB, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] at hm₁
    exact (by rw [hm₁, hℓ] : lineB b = ℓ₀.1) ▸ ℓ₀.2
  · simp only [lineAB, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] at hm₁ hm₂
    exact absurd (by linarith) hne12

private lemma unit_triangle_tiling_rescale {tiles : Finset ObliqueTriangle}
    (htil : IsEquilateralTiling unitTri.toSet tiles) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (4 : ℝ) ^ ((2 * tiles.card - 2) / 3) ∧
      (q : ℝ) ≤ (4 : ℝ) ^ ((2 * (tiles.card : ℝ) - 2) / 3) ∧
      ∀ T ∈ tiles, ∃ k : ℕ, 0 < k ∧ (q : ℝ) * |T.side| = (k : ℝ) := by
  classical
  have hne_tiles : 1 ≤ tiles.card := Finset.card_pos.mpr <| by
    have hmem : obliqueEquiv (0, 0) ∈ unitTri.toSet :=
      ObliqueTriangle.mem_toSet_oblique.mpr unitTri.corners_mem_coordsSet.1
    rw [← ((isEquilateralTiling_def _ _).mp htil).1] at hmem
    obtain ⟨T, hT, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨T, hT⟩
  have htil_ht : IsHorizTrapOrTriTiling unitTri.toHorizTrapOrTri.toSet
      (tiles.image ObliqueTriangle.toHorizTrapOrTri) := by
    obtain ⟨hcov, hdisj⟩ := (isEquilateralTiling_def _ _).mp htil
    rw [isHorizTrapOrTriTiling_def]
    refine ⟨?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
    · ext v; simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
      exact ⟨fun ⟨_, ⟨T, hT, rfl⟩, hv⟩ ↦ unitTri.toHorizTrapOrTri_toSet ▸ hcov ▸
          Set.mem_iUnion₂.mpr ⟨T, hT, T.toHorizTrapOrTri_toSet ▸ hv⟩,
        fun hv ↦ by
          obtain ⟨T, hT, hvT⟩ := Set.mem_iUnion₂.mp
            (hcov.symm ▸ unitTri.toHorizTrapOrTri_toSet ▸ hv)
          exact ⟨T.toHorizTrapOrTri, ⟨T, hT, rfl⟩, T.toHorizTrapOrTri_toSet.symm ▸ hvT⟩⟩
    · rcases Finset.mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨T₂, hT₂, rfl⟩
      rw [Function.onFun, T₁.toHorizTrapOrTri_interiorSet, T₂.toHorizTrapOrTri_interiorSet]
      exact hdisj hT₁ hT₂ (fun h ↦ hne (congr_arg _ h))
  obtain ⟨L₀, hL₀_card, hL₀_bdry, hL₀_cov⟩ :=
    horizTrapOrTri_tiling_interior_lines unitTri.toHorizTrapOrTri _ htil_ht
  have hL₀_card' : L₀.card ≤ tiles.card - 1 :=
    hL₀_card.trans (Nat.sub_le_sub_right Finset.card_image_le 1)
  have hL₀_lines : ∀ ℓ ∈ L₀, (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c) :=
    fun ℓ hℓ ↦ by
      obtain ⟨S, hS, hSℓ⟩ := hL₀_bdry ℓ hℓ
      rcases Finset.mem_image.mp hS with ⟨T, _, rfl⟩
      exact boundingLines_subset_three_families T hSℓ
  have hL₀_cov' : (unitTri.interiorSet ∩ ⋃ T ∈ tiles, frontier T.toSet) ⊆ ⋃ ℓ ∈ L₀, ℓ :=
    fun v ⟨hv1, hv2⟩ ↦ by
      rcases Set.mem_iUnion₂.mp hv2 with ⟨T, hT, hvT⟩
      exact hL₀_cov ⟨by rwa [unitTri.toHorizTrapOrTri_interiorSet], Set.mem_iUnion₂.mpr
        ⟨T.toHorizTrapOrTri, Finset.mem_image_of_mem _ hT, by rwa [T.toHorizTrapOrTri_toSet]⟩⟩
  have hrot_til : ∀ {s : Finset ObliqueTriangle}, IsEquilateralTiling unitTri.toSet s →
      IsEquilateralTiling unitTri.toSet (s.image rot120) := fun {s} hs ↦ by
    have hs' := isEquilateralTiling_of_coordsEquiv rot120_coords rot120_interiorCoords hs
    change IsEquilateralTiling (rot120Plane '' unitTri.toSet) (s.image rot120) at hs'
    rwa [← rot120_toSet, rot120_unitTri] at hs'
  have hsum := lines_card_sum hL₀_lines
  obtain ⟨tiles', L', htil', hL'_lines, hL'_cov, hside_corr, hL'_bound⟩ :
      ∃ (tiles' : Finset ObliqueTriangle) (L' : Finset (Set (EuclideanSpace ℝ (Fin 2)))),
        IsEquilateralTiling unitTri.toSet tiles' ∧
        (∀ ℓ ∈ L', (∃ c, ℓ = lineA c) ∨ (∃ c, ℓ = lineB c) ∨ (∃ c, ℓ = lineAB c)) ∧
        (unitTri.interiorSet ∩ ⋃ T ∈ tiles', frontier T.toSet) ⊆ ⋃ ℓ ∈ L', ℓ ∧
        (∀ T ∈ tiles, ∃ T' ∈ tiles', |T'.side| = |T.side|) ∧
        3 * ((linesFamily L' lineA).card + (linesFamily L' lineB).card) ≤ 2 * tiles.card - 2 := by
    have hL₁ := rotLines_props hL₀_lines; have hL₂ := rotLines_props hL₁.1
    by_cases h0 : 3 * ((linesFamily L₀ lineA).card + (linesFamily L₀ lineB).card) ≤
        2 * tiles.card - 2
    · exact ⟨tiles, L₀, htil, hL₀_lines, hL₀_cov', fun T hT ↦ ⟨T, hT, rfl⟩, h0⟩
    · by_cases h1 : 3 * ((linesFamily (rotLines L₀) lineA).card +
          (linesFamily (rotLines L₀) lineB).card) ≤ 2 * tiles.card - 2
      · exact ⟨tiles.image rot120, rotLines L₀, hrot_til htil, hL₁.1, rot120_frontier_cov hL₀_cov',
          fun T hT ↦ ⟨rot120 T, Finset.mem_image_of_mem _ hT, rfl⟩, h1⟩
      · exact ⟨(tiles.image rot120).image rot120, rotLines (rotLines L₀),
          hrot_til (hrot_til htil), hL₂.1, rot120_frontier_cov (rot120_frontier_cov hL₀_cov'),
          fun T hT ↦ ⟨rot120 (rot120 T),
            Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hT), rfl⟩, by omega⟩
  let X' := (tiles'.image (·.x) ∪ tiles'.image (fun T ↦ T.x + T.side)) \ {0, 1}
  let Y' := (tiles'.image (·.y) ∪ tiles'.image (fun T ↦ T.y + T.side)) \ {0, 1}
  have hY'_sub : ∀ b ∈ Y', lineB b ∈ linesFamily L' lineB := fun b hb ↦
    mem_linesFamily.mpr ⟨mem_lineB_of_mem_y_coords htil' hL'_lines hL'_cov hb, b, rfl⟩
  have hX'_sub : ∀ a ∈ X', lineA a ∈ linesFamily L' lineA := fun a ha ↦ by
    have ha_rot : a ∈ ((tiles'.image rot120).image (·.y) ∪
        (tiles'.image rot120).image (fun T ↦ T.y + T.side)) \ {0, 1} := by
      rw [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
      refine ⟨ha.1.elim (fun h ↦ Or.inl ?_) (fun h ↦ Or.inr ?_), ha.2⟩ <;>
        · rcases Finset.mem_image.mp h with ⟨T, hT, rfl⟩
          exact Finset.mem_image.mpr ⟨rot120 T, Finset.mem_image_of_mem _ hT, rfl⟩
    have hlineB := mem_lineB_of_mem_y_coords (hrot_til htil') (rotLines_props hL'_lines).1
      (rot120_frontier_cov hL'_cov) ha_rot
    rcases Finset.mem_image.mp hlineB with ⟨ℓ, hℓ, hℓeq⟩
    exact mem_linesFamily.mpr ⟨(Set.image_injective.mpr rot120Plane.injective
      (hℓeq.trans (rot120Plane_lineA a).symm)) ▸ hℓ, a, rfl⟩
  have hX'_card : X'.card ≤ (linesFamily L' lineA).card :=
    Finset.card_le_card_of_injOn lineA hX'_sub fun _ _ _ _ h ↦ lineA_inj h
  have hY'_card : Y'.card ≤ (linesFamily L' lineB).card :=
    Finset.card_le_card_of_injOn lineB hY'_sub fun _ _ _ _ h ↦ lineB_inj h
  let S : Finset ℝ := X' ∪ Y'
  have hS_le : S.card ≤ X'.card + Y'.card := Finset.card_union_le X' Y'
  have hS_card : 3 * S.card ≤ 2 * tiles.card - 2 := by omega
  obtain ⟨q, hq1, hq2, hqdist⟩ := dirichlet_simultaneous S (N := 4) (by norm_num)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let scTri := affineTri 0 0 (q : ℝ) hqpos.ne'
  have htil_q : IsEquilateralTiling (scTri unitTri).toSet (tiles'.image scTri) := by
    rw [toSet_eq_image_of_coordsEquiv (affineTri_coords 0 0 (q : ℝ) hqpos.ne')]
    exact isEquilateralTiling_of_coordsEquiv (affineTri_coords 0 0 (q : ℝ) hqpos.ne')
      (affineTri_interiorCoords 0 0 (q : ℝ) hqpos.ne') htil'
  have hbdry_q : (∃ m n : ℤ, (scTri unitTri).x = m ∧ (scTri unitTri).x + (scTri unitTri).side = n) ∨
      (∃ m n : ℤ, (scTri unitTri).y = m ∧ (scTri unitTri).y + (scTri unitTri).side = n) :=
    Or.inr ⟨0, (q : ℤ), by simp [scTri, affineTri, unitTri], by simp [scTri, affineTri, unitTri]⟩
  have hdc {U₀ : Finset ℝ} (hU₀ : U₀ \ {0, 1} ⊆ S) (c : ℝ) (hc : c ∈ U₀) :
      Real.distToInt ((q : ℝ) * c) < 1 / 4 := by
    by_cases h01 : c = 0 ∨ c = 1
    · rcases h01 with rfl | rfl
      · simp
      · rw [mul_one, ← Int.cast_natCast q, Real.distToInt_intCast]; norm_num
    · exact hqdist c (hU₀ (Finset.mem_sdiff.mpr ⟨hc, by simpa using h01⟩))
  have hdist_q : ∀ T ∈ tiles'.image scTri,
      Real.distToInt T.x < 1 / 4 ∧ Real.distToInt (T.x + T.side) < 1 / 4 ∧
      Real.distToInt T.y < 1 / 4 ∧ Real.distToInt (T.y + T.side) < 1 / 4 := fun T hT ↦ by
    rcases Finset.mem_image.mp hT with ⟨U, hU, rfl⟩
    have hl := hdc (Finset.subset_union_left (s₁ := X') (s₂ := Y'))
    have hr := hdc (Finset.subset_union_right (s₁ := X') (s₂ := Y'))
    dsimp only [scTri, affineTri]; simp only [zero_add, ← mul_add]
    exact ⟨hl U.x (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hU)),
      hl (U.x + U.side) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU)),
      hr U.y (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hU)),
      hr (U.y + U.side) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU))⟩
  have hint_q :=
    oblique_triangle_tiling_integer_sides_of_distToInt_lt_quarter htil_q hbdry_q hdist_q
  have hq_nat : (q : ℝ) ≤ (4 : ℝ) ^ ((2 * tiles.card - 2) / 3) :=
    (show (q : ℝ) ≤ (4 : ℝ) ^ S.card by exact_mod_cast hq2).trans
      (pow_le_pow_right₀ (by norm_num) ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)))
  have hq_real : (q : ℝ) ≤ (4 : ℝ) ^ ((2 * (tiles.card : ℝ) - 2) / 3) := by
    have h32 : (3 : ℝ) * S.card + 2 ≤ 2 * tiles.card := by
      exact_mod_cast (show 3 * S.card + 2 ≤ 2 * tiles.card by omega)
    exact (show (q : ℝ) ≤ (4 : ℝ) ^ (S.card : ℝ) by
      rw [Real.rpow_natCast]; exact_mod_cast hq2).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  refine ⟨q, hq1, hq_nat, hq_real, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hT'_side⟩ := hside_corr T hT
  obtain ⟨k, hk, hside_k⟩ := hint_q (scTri T') (Finset.mem_image_of_mem _ hT')
  rw [show (scTri T').side = (q : ℝ) * T'.side from rfl, abs_mul, abs_of_pos hqpos, hT'_side]
    at hside_k
  exact ⟨k, hk, hside_k⟩

/-- **Theorem `t:intro_strongt` / `Theorem t:strongt`** (`main.tex:291-294, 1495-1505`):
for any tiling of an equilateral triangle `T₀` by `n` equilateral triangles (`tiles`), there
exists a scaling factor `t > 0` such that the rescaled ambient triangle has side length
`t * |T₀.side| ≤ 4 ^ ((2 * n - 2) / 3)` (in both natural and real exponent forms) and every
rescaled tile has positive integer side length `t * |T.side|`. -/
theorem equilateral_triangle_tiling_rescale {T₀ : ObliqueTriangle}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling T₀.toSet tiles) :
    ∃ t : ℝ, 0 < t ∧
      t * |T₀.side| ≤ (4 : ℝ) ^ ((2 * tiles.card - 2) / 3) ∧
      t * |T₀.side| ≤ (4 : ℝ) ^ ((2 * (tiles.card : ℝ) - 2) / 3) ∧
      ∀ T ∈ tiles, ∃ k : ℕ, 0 < k ∧ t * |T.side| = (k : ℝ) := by
  classical
  let hi := inv_ne_zero T₀.side_ne_zero
  let normTri := affineTri (-T₀.x / T₀.side) (-T₀.y / T₀.side) T₀.side⁻¹ hi
  have hnorm_unit : normTri T₀ = unitTri := by
    ext <;> dsimp [normTri, affineTri, unitTri] <;> field_simp [T₀.side_ne_zero] <;> ring
  have htil_u : IsEquilateralTiling unitTri.toSet (tiles.image normTri) := by
    rw [← hnorm_unit, toSet_eq_image_of_coordsEquiv (affineTri_coords _ _ _ hi)]
    exact isEquilateralTiling_of_coordsEquiv
      (affineTri_coords _ _ _ hi) (affineTri_interiorCoords _ _ _ hi) htil
  obtain ⟨q, hq1, hq_nat, hq_real, hq_tiles⟩ := unit_triangle_tiling_rescale htil_u
  rw [Finset.card_image_of_injective _ (affineTri_inj _ _ _ hi)] at hq_nat hq_real
  have hs0_pos : 0 < |T₀.side| := abs_pos.mpr T₀.side_ne_zero
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨(q : ℝ) / |T₀.side|, div_pos hqpos hs0_pos, ?_, ?_, fun T hT ↦ ?_⟩
  · rwa [div_mul_cancel₀ _ hs0_pos.ne']
  · rwa [div_mul_cancel₀ _ hs0_pos.ne']
  · obtain ⟨k, hk, hk_eq⟩ := hq_tiles (normTri T) (Finset.mem_image_of_mem _ hT)
    refine ⟨k, hk, ?_⟩
    rw [← hk_eq, show (normTri T).side = T₀.side⁻¹ * T.side from rfl, abs_mul, abs_inv]
    ring

end

end Papers.arxiv_2201_11545
