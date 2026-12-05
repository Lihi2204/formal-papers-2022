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

public import Papers.arxiv_2201_11545.TriangleTilings
import Mathlib.Tactic

/-!
# Equilateral Triangle Tilings: Isosceles Trapezoid and Parallelogram Corollaries

Formalization of the final rescaling corollaries of `arXiv:2201.11545` under standard Lean axioms,
extending `equilateral_triangle_tiling_rescale` to `60°`-isosceles trapezoids (`4 ^ (2 * n / 3)`)
and parallelograms (`4 ^ ((2 * n + 2) / 3)`) in arbitrary `60°`-orientations and translations.

## Main declarations

- `rot60Coords`, `rot60Equiv`, `ObliqueTriangle.rot60`: clockwise `60°` rotation in
  `Ψ`-coordinates, in `EuclideanSpace ℝ (Fin 2)`, and on `ObliqueTriangle`.
- `obliqueTrapSet`, `obliqueParaSet`: canonical `60°`-isosceles trapezoid and `60°`-parallelogram
  domains in `EuclideanSpace ℝ (Fin 2)`.
- `isosceles_trapezoid_triangle_tiling_rescale`, `parallelogram_triangle_tiling_rescale`: final
  rescaling bounds for equilateral triangle tilings of isosceles trapezoids and parallelograms.

## Source correspondence

- Section `s:triangles`: final `Corollary` (`main.tex:1516-1525`).
-/

namespace Papers.arxiv_2201_11545

public section

private lemma mem_coordsSet_iff_div {T : ObliqueTriangle} {p : ℝ × ℝ} :
    p ∈ T.coordsSet ↔ 0 ≤ (p.1 - T.x) / T.side ∧ 0 ≤ (p.2 - T.y) / T.side ∧
      (p.1 - T.x) / T.side + (p.2 - T.y) / T.side ≤ 1 := by
  rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
  · rw [T.coordsSet_neg hn, Set.mem_ofPred_eq, le_div_iff_of_neg hn, le_div_iff_of_neg hn,
      ← add_div, div_le_iff_of_neg hn]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [T.coordsSet_pos hp, Set.mem_ofPred_eq, le_div_iff₀ hp, le_div_iff₀ hp, ← add_div,
      div_le_iff₀ hp]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma mem_interiorCoordsSet_iff_div {T : ObliqueTriangle} {p : ℝ × ℝ} :
    p ∈ T.interiorCoordsSet ↔ 0 < (p.1 - T.x) / T.side ∧ 0 < (p.2 - T.y) / T.side ∧
      (p.1 - T.x) / T.side + (p.2 - T.y) / T.side < 1 := by
  rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
  · rw [T.interiorCoordsSet_neg hn, Set.mem_ofPred_eq, lt_div_iff_of_neg hn,
      lt_div_iff_of_neg hn, ← add_div, div_lt_iff_of_neg hn]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
  · rw [T.interiorCoordsSet_pos hp, Set.mem_ofPred_eq, lt_div_iff₀ hp, lt_div_iff₀ hp,
      ← add_div, div_lt_iff₀ hp]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma simplex_perm_le {u v : ℝ} :
    (0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1) ↔ (0 ≤ v ∧ 0 ≤ 1 - u - v ∧ v + (1 - u - v) ≤ 1) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, h1, by linarith⟩⟩

private lemma simplex_perm_lt {u v : ℝ} :
    (0 < u ∧ 0 < v ∧ u + v < 1) ↔ (0 < v ∧ 0 < 1 - u - v ∧ v + (1 - u - v) < 1) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, h1, by linarith⟩⟩

private noncomputable def planeEquivOfCoords (e : ℝ × ℝ ≃ ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
  obliqueEquiv.toEquiv.symm.trans (e.trans obliqueEquiv.toEquiv)

private lemma planeEquivOfCoords_oblique (e : ℝ × ℝ ≃ ℝ × ℝ) (p : ℝ × ℝ) :
    planeEquivOfCoords e (obliqueEquiv p) = obliqueEquiv (e p) := by
  simp [planeEquivOfCoords]

private lemma planeEquivOfCoords_symm_oblique (e : ℝ × ℝ ≃ ℝ × ℝ) (p : ℝ × ℝ) :
    (planeEquivOfCoords e).symm (obliqueEquiv p) = obliqueEquiv (e.symm p) := by
  simp [planeEquivOfCoords]

private lemma planeEquivOfCoords_mem_image (e : ℝ × ℝ ≃ ℝ × ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) :
    obliqueEquiv p ∈ planeEquivOfCoords e '' S ↔ obliqueEquiv (e.symm p) ∈ S :=
  ⟨fun ⟨w, hw, hwe⟩ ↦ by
    have hw' : w = (planeEquivOfCoords e).symm (obliqueEquiv p) := by
      rw [← hwe, Equiv.symm_apply_apply]
    rwa [hw', planeEquivOfCoords_symm_oblique] at hw,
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
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨T', ⟨T, hT, rfl⟩, hv⟩
      rw [toSet_eq_image_of_coordsEquiv hc] at hv
      rcases hv with ⟨w, hw, rfl⟩
      exact ⟨w, hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, hw⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rcases Set.mem_iUnion₂.mp (hcov.symm ▸ hw) with ⟨T, hT, hwT⟩
      exact ⟨fT T, ⟨T, hT, rfl⟩,
        (toSet_eq_image_of_coordsEquiv hc T).symm ▸ ⟨w, hwT, rfl⟩⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨T₂, hT₂, rfl⟩
    rw [Function.onFun, interiorSet_eq_image_of_coordsEquiv hi,
      interiorSet_eq_image_of_coordsEquiv hi, Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hw₁₂⟩
    exact Set.disjoint_left.mp (hdisj hT₁ hT₂ (fun h ↦ hne (congr_arg fT h))) hw₁
      ((planeEquivOfCoords e).injective hw₁₂ ▸ hw₂)

/-- Clockwise `60°` rotation in `Ψ`-coordinates: `(a, b) ↦ (a + b, -a)`. -/
def rot60Coords (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, -p.1)

theorem rot60Coords_def (p : ℝ × ℝ) : rot60Coords p = (p.1 + p.2, -p.1) := by rfl

private def rot60CoordsEquiv : ℝ × ℝ ≃ ℝ × ℝ where
  toFun := rot60Coords
  invFun p := (-p.2, p.1 + p.2)
  left_inv p := by ext <;> simp [rot60Coords]
  right_inv p := by ext <;> simp [rot60Coords]

/-- Clockwise `60°` rotation around the origin in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot60Equiv : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
  planeEquivOfCoords rot60CoordsEquiv

theorem rot60Equiv_obliqueEquiv (p : ℝ × ℝ) :
    rot60Equiv (obliqueEquiv p) = obliqueEquiv (rot60Coords p) :=
  planeEquivOfCoords_oblique rot60CoordsEquiv p

theorem rot60Equiv_symm_obliqueEquiv (p : ℝ × ℝ) :
    rot60Equiv.symm (obliqueEquiv p) = obliqueEquiv (-p.2, p.1 + p.2) :=
  planeEquivOfCoords_symm_oblique rot60CoordsEquiv p

/-- Clockwise `60°` rotation of an `ObliqueTriangle` around the origin in `Ψ`-coordinates:
`T(x, y, s) ↦ T(x + y + s, -x, -s)`. -/
def ObliqueTriangle.rot60 (T : ObliqueTriangle) : ObliqueTriangle where
  x := T.x + T.y + T.side
  y := -T.x
  side := -T.side
  side_ne_zero := neg_ne_zero.mpr T.side_ne_zero

@[simp] theorem ObliqueTriangle.rot60_x (T : ObliqueTriangle) :
    T.rot60.x = T.x + T.y + T.side := by rfl

@[simp] theorem ObliqueTriangle.rot60_y (T : ObliqueTriangle) :
    T.rot60.y = -T.x := by rfl

@[simp] theorem ObliqueTriangle.rot60_side (T : ObliqueTriangle) :
    T.rot60.side = -T.side := by rfl

private lemma rot60_coords (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ T.rot60.coordsSet ↔ rot60CoordsEquiv.symm p ∈ T.coordsSet := by
  simp only [mem_coordsSet_iff_div, rot60CoordsEquiv, Equiv.coe_fn_symm_mk,
    ObliqueTriangle.rot60_x, ObliqueTriangle.rot60_y, ObliqueTriangle.rot60_side]
  have h1 : (-p.2 - T.x) / T.side = (p.2 - (-T.x)) / (-T.side) := by ring
  have h2 : (p.1 + p.2 - T.y) / T.side =
      1 - (p.1 - (T.x + T.y + T.side)) / (-T.side) - (p.2 - (-T.x)) / (-T.side) := by
    field_simp [T.side_ne_zero]; ring
  rw [h1, h2]; exact simplex_perm_le

private lemma rot60_interiorCoords (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ T.rot60.interiorCoordsSet ↔ rot60CoordsEquiv.symm p ∈ T.interiorCoordsSet := by
  simp only [mem_interiorCoordsSet_iff_div, rot60CoordsEquiv, Equiv.coe_fn_symm_mk,
    ObliqueTriangle.rot60_x, ObliqueTriangle.rot60_y, ObliqueTriangle.rot60_side]
  have h1 : (-p.2 - T.x) / T.side = (p.2 - (-T.x)) / (-T.side) := by ring
  have h2 : (p.1 + p.2 - T.y) / T.side =
      1 - (p.1 - (T.x + T.y + T.side)) / (-T.side) - (p.2 - (-T.x)) / (-T.side) := by
    field_simp [T.side_ne_zero]; ring
  rw [h1, h2]; exact simplex_perm_lt

theorem ObliqueTriangle.rot60_toSet (T : ObliqueTriangle) :
    T.rot60.toSet = rot60Equiv '' T.toSet :=
  toSet_eq_image_of_coordsEquiv rot60_coords T

theorem ObliqueTriangle.rot60_interiorSet (T : ObliqueTriangle) :
    T.rot60.interiorSet = rot60Equiv '' T.interiorSet :=
  interiorSet_eq_image_of_coordsEquiv rot60_interiorCoords T

/-- Canonical `60°`-isosceles trapezoid in `EuclideanSpace ℝ (Fin 2)` with bottom base length `L`
and leg length `h` (`0 < h < L`). -/
noncomputable def obliqueTrapSet (L h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  obliqueEquiv '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h ∧ p.1 + p.2 ≤ L}

theorem obliqueTrapSet_def (L h : ℝ) :
    obliqueTrapSet L h = obliqueEquiv '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h ∧ p.1 + p.2 ≤ L} := by
  rfl

@[simp]
theorem mem_obliqueTrapSet_iff {L h : ℝ} {p : ℝ × ℝ} :
    obliqueEquiv p ∈ obliqueTrapSet L h ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ h ∧ p.1 + p.2 ≤ L := by
  rw [obliqueTrapSet_def, Set.mem_image]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ obliqueEquiv.injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- Canonical `60°`-parallelogram in `EuclideanSpace ℝ (Fin 2)` with side lengths `a` and `b`. -/
noncomputable def obliqueParaSet (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  obliqueEquiv '' {p | 0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ b}

theorem obliqueParaSet_def (a b : ℝ) :
    obliqueParaSet a b = obliqueEquiv '' {p | 0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ b} := by
  rfl

@[simp]
theorem mem_obliqueParaSet_iff {a b : ℝ} {p : ℝ × ℝ} :
    obliqueEquiv p ∈ obliqueParaSet a b ↔ 0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ b := by
  rw [obliqueParaSet_def, Set.mem_image]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ obliqueEquiv.injective hqp ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

private lemma pullback_translate_rot60 {Ω₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (htil : IsEquilateralTiling ((v + ·) '' (rot60Equiv^[k] '' Ω₀)) tiles) :
    ∃ tiles' : Finset ObliqueTriangle, IsEquilateralTiling Ω₀ tiles' ∧
      tiles'.card = tiles.card ∧ ∀ T ∈ tiles, ∃ T' ∈ tiles', |T'.side| = |T.side| := by
  classical
  let w := obliqueEquiv.symm (-v)
  let eTrans : ℝ × ℝ ≃ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 + w.1, p.2 + w.2)
      invFun := fun p ↦ (p.1 - w.1, p.2 - w.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  let transTri : ObliqueTriangle → ObliqueTriangle := fun T ↦
    ⟨T.x + w.1, T.y + w.2, T.side, T.side_ne_zero⟩
  have htrans_inj : Function.Injective transTri := fun T₁ T₂ h ↦ by
    rcases T₁ with ⟨x₁, y₁, s₁, _⟩; rcases T₂ with ⟨x₂, y₂, s₂, _⟩
    simp only [transTri, ObliqueTriangle.mk.injEq] at h
    ext <;> linarith [h.1, h.2.1, h.2.2]
  have hc_tr : ∀ T p, p ∈ (transTri T).coordsSet ↔ eTrans.symm p ∈ T.coordsSet := fun T p ↦ by
    simp only [mem_coordsSet_iff_div, eTrans, Equiv.coe_fn_symm_mk, transTri, sub_sub,
      add_comm w.1 T.x, add_comm w.2 T.y]
  have hi_tr : ∀ T p, p ∈ (transTri T).interiorCoordsSet ↔ eTrans.symm p ∈ T.interiorCoordsSet :=
    fun T p ↦ by
      simp only [mem_interiorCoordsSet_iff_div, eTrans, Equiv.coe_fn_symm_mk, transTri, sub_sub,
        add_comm w.1 T.x, add_comm w.2 T.y]
  have hpe_tr : ∀ x, planeEquivOfCoords eTrans x = -v + x := fun x ↦ by
    obtain ⟨p, rfl⟩ := obliqueEquiv.surjective x
    rw [planeEquivOfCoords_oblique, ← obliqueEquiv.apply_symm_apply (-v), ← map_add]
    congr 1; ext <;> simp [eTrans, w] <;> ring
  have hΩ_tr : planeEquivOfCoords eTrans '' ((v + ·) '' (rot60Equiv^[k] '' Ω₀)) =
      rot60Equiv^[k] '' Ω₀ := by
    ext x; simp only [Set.mem_image, hpe_tr]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨v + x, ⟨x, hx, rfl⟩, by simp⟩⟩
  have htil0 : IsEquilateralTiling (rot60Equiv^[k] '' Ω₀) (tiles.image transTri) :=
    hΩ_tr ▸ isEquilateralTiling_of_coordsEquiv hc_tr hi_tr htil
  let invRot60 : ObliqueTriangle → ObliqueTriangle := fun T ↦
    ⟨-T.y, T.x + T.y + T.side, -T.side, neg_ne_zero.mpr T.side_ne_zero⟩
  have hinv_inj : Function.Injective invRot60 := fun T₁ T₂ h ↦ by
    rcases T₁ with ⟨x₁, y₁, s₁, _⟩; rcases T₂ with ⟨x₂, y₂, s₂, _⟩
    simp only [invRot60, ObliqueTriangle.mk.injEq] at h
    ext <;> linarith [h.1, h.2.1, h.2.2]
  have hc_ir : ∀ T p, p ∈ (invRot60 T).coordsSet ↔
      rot60CoordsEquiv.symm.symm p ∈ T.coordsSet := fun T p ↦ by
    simp only [mem_coordsSet_iff_div, Equiv.symm_symm, rot60CoordsEquiv, rot60Coords,
      Equiv.coe_fn_mk, invRot60]
    have h1 : (p.1 + p.2 - T.x) / T.side =
        1 - (p.1 - (-T.y)) / (-T.side) - (p.2 - (T.x + T.y + T.side)) / (-T.side) := by
      field_simp [T.side_ne_zero]; ring
    have h2 : (-p.1 - T.y) / T.side = (p.1 - (-T.y)) / (-T.side) := by ring
    rw [h1, h2]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, a, by linarith⟩,
      fun ⟨a, b, c⟩ ↦ ⟨b, by linarith, by linarith⟩⟩
  have hi_ir : ∀ T p, p ∈ (invRot60 T).interiorCoordsSet ↔
      rot60CoordsEquiv.symm.symm p ∈ T.interiorCoordsSet := fun T p ↦ by
    simp only [mem_interiorCoordsSet_iff_div, Equiv.symm_symm, rot60CoordsEquiv, rot60Coords,
      Equiv.coe_fn_mk, invRot60]
    have h1 : (p.1 + p.2 - T.x) / T.side =
        1 - (p.1 - (-T.y)) / (-T.side) - (p.2 - (T.x + T.y + T.side)) / (-T.side) := by
      field_simp [T.side_ne_zero]; ring
    have h2 : (-p.1 - T.y) / T.side = (p.1 - (-T.y)) / (-T.side) := by ring
    rw [h1, h2]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, a, by linarith⟩,
      fun ⟨a, b, c⟩ ↦ ⟨b, by linarith, by linarith⟩⟩
  have hpe_ir : planeEquivOfCoords rot60CoordsEquiv.symm = rot60Equiv.symm := rfl
  have hstep : ∀ n : ℕ, ∀ s : Finset ObliqueTriangle,
      IsEquilateralTiling (rot60Equiv^[n] '' Ω₀) s →
      ∃ s' : Finset ObliqueTriangle, IsEquilateralTiling Ω₀ s' ∧
        s'.card = s.card ∧ ∀ T ∈ s, ∃ T' ∈ s', |T'.side| = |T.side| := fun n ↦ by
    induction n with
    | zero => exact fun s hs ↦ ⟨s, by simpa using hs, rfl, fun T hT ↦ ⟨T, hT, rfl⟩⟩
    | succ m ih =>
      intro s hs
      have hs' := isEquilateralTiling_of_coordsEquiv hc_ir hi_ir hs
      have himg : planeEquivOfCoords rot60CoordsEquiv.symm '' (rot60Equiv^[m + 1] '' Ω₀) =
          rot60Equiv^[m] '' Ω₀ := by
        rw [hpe_ir]; ext x; simp only [Set.mem_image, Function.iterate_succ_apply']
        exact ⟨by
          rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, (rot60Equiv.symm_apply_apply _).symm⟩,
          by rintro ⟨y, hy, rfl⟩
             exact ⟨rot60Equiv (rot60Equiv^[m] y), ⟨y, hy, rfl⟩,
               rot60Equiv.symm_apply_apply _⟩⟩
      rw [himg] at hs'
      obtain ⟨s', hs'_til, hs'_card, hs'_side⟩ := ih _ hs'
      refine ⟨s', hs'_til, hs'_card.trans (Finset.card_image_of_injective _ hinv_inj),
        fun T hT ↦ ?_⟩
      obtain ⟨T', hT', hT'_side⟩ := hs'_side (invRot60 T) (Finset.mem_image_of_mem _ hT)
      exact ⟨T', hT', by simpa [invRot60] using hT'_side⟩
  obtain ⟨tiles', htil', hcard', hside'⟩ := hstep k _ htil0
  refine ⟨tiles', htil', hcard'.trans (Finset.card_image_of_injective _ htrans_inj),
    fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hT'_side⟩ := hside' (transTri T) (Finset.mem_image_of_mem _ hT)
  exact ⟨T', hT', by simpa [transTri] using hT'_side⟩

/-- **Final Corollary (Isosceles Trapezoid)** (`main.tex:1516-1525`): for any congruent,
`60°`-oriented, translated copy of `obliqueTrapSet L h` (`0 < h < L`, longest side `L`) tiled by
`n` equilateral triangles, there exists a scaling factor `t > 0` such that `t * L ≤ 4 ^ (2 * n / 3)`
(in both natural and real exponent forms) and every rescaled tile has positive integer side
length. -/
theorem isosceles_trapezoid_triangle_tiling_rescale {L h : ℝ} (hh : 0 < h) (hL : h < L)
    (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {tiles : Finset ObliqueTriangle}
    (htil : IsEquilateralTiling ((v + ·) '' (rot60Equiv^[k] '' obliqueTrapSet L h)) tiles) :
    ∃ t : ℝ, 0 < t ∧
      t * L ≤ (4 : ℝ) ^ (2 * tiles.card / 3) ∧
      t * L ≤ (4 : ℝ) ^ (2 * (tiles.card : ℝ) / 3) ∧
      ∀ T ∈ tiles, ∃ m : ℕ, 0 < m ∧ t * |T.side| = (m : ℝ) := by
  classical
  obtain ⟨tiles', htil', hcard', hside'⟩ := pullback_translate_rot60 v k htil
  obtain ⟨hcov, hdisj⟩ := (isEquilateralTiling_def _ _).mp htil'
  let T₀ : ObliqueTriangle := ⟨0, 0, L, (lt_trans hh hL).ne'⟩
  let T_top : ObliqueTriangle := ⟨0, h, L - h, sub_ne_zero.mpr hL.ne'⟩
  have hT_top_nmem : T_top ∉ tiles' := fun hmem ↦ by
    have hv : obliqueEquiv (0, L) ∈ T_top.toSet := by
      rw [ObliqueTriangle.mem_toSet_oblique, T_top.coordsSet_pos (sub_pos.mpr hL)]
      exact ⟨le_rfl, by dsimp [T_top]; linarith, by dsimp [T_top]; linarith⟩
    have hv' := (mem_obliqueTrapSet_iff.mp (hcov ▸ Set.mem_iUnion₂.mpr ⟨T_top, hmem, hv⟩))
    linarith [hv'.2.2.1]
  have htil_full : IsEquilateralTiling T₀.toSet (insert T_top tiles') := by
    rw [isEquilateralTiling_def]
    refine ⟨?_, ?_⟩
    · ext u; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective u
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
      refine ⟨?_, fun hu ↦ ?_⟩
      · rintro ⟨T, rfl | hT, hu⟩
        · rw [ObliqueTriangle.mem_toSet_oblique, T_top.coordsSet_pos (sub_pos.mpr hL)] at hu
          rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (lt_trans hh hL)]
          exact ⟨hu.1, by dsimp [T_top] at hu; linarith [hu.2.1],
            by dsimp [T₀, T_top] at hu ⊢; linarith [hu.2.2]⟩
        · have hu' := mem_obliqueTrapSet_iff.mp (hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, hu⟩)
          rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (lt_trans hh hL)]
          exact ⟨hu'.1, hu'.2.1, by dsimp [T₀]; linarith [hu'.2.2.2]⟩
      · rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (lt_trans hh hL)] at hu
        dsimp [T₀] at hu
        by_cases hp2 : p.2 ≤ h
        · have hv : obliqueEquiv p ∈ obliqueTrapSet L h :=
            mem_obliqueTrapSet_iff.mpr ⟨hu.1, hu.2.1, hp2, by linarith [hu.2.2]⟩
          rw [← hcov] at hv
          rcases Set.mem_iUnion₂.mp hv with ⟨T, hT, hvT⟩
          exact ⟨T, Or.inr hT, hvT⟩
        · push Not at hp2; refine ⟨T_top, Or.inl rfl, ?_⟩
          rw [ObliqueTriangle.mem_toSet_oblique, T_top.coordsSet_pos (sub_pos.mpr hL)]
          exact ⟨hu.1, hp2.le, by dsimp [T_top]; linarith [hu.2.2]⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hdisj, fun T hT _ ↦ ?_⟩
      have hdisjT : Disjoint T_top.interiorSet T.interiorSet := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        obtain ⟨p, rfl⟩ := obliqueEquiv.surjective u
        have h1 := ObliqueTriangle.mem_interiorSet_oblique.mp hu1
        rw [T_top.interiorCoordsSet_pos (sub_pos.mpr hL)] at h1
        have h2 := mem_obliqueTrapSet_iff.mp
          (hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, T.interiorSet_subset_toSet hu2⟩)
        dsimp [T_top] at h1; linarith [h1.2.1, h2.2.2.1]
      exact ⟨hdisjT, hdisjT.symm⟩
  obtain ⟨t, ht, ht_nat, ht_real, ht_tiles⟩ := equilateral_triangle_tiling_rescale htil_full
  have hcard_ins : (insert T_top tiles').card = tiles.card + 1 := by
    rw [Finset.card_insert_of_notMem hT_top_nmem, hcard']
  rw [hcard_ins, abs_of_pos (lt_trans hh hL)] at ht_nat ht_real
  rw [show 2 * (tiles.card + 1) - 2 = 2 * tiles.card by omega] at ht_nat
  rw [show (2 * ((tiles.card + 1 : ℕ) : ℝ) - 2) / 3 = 2 * (tiles.card : ℝ) / 3 by
    push_cast; ring] at ht_real
  refine ⟨t, ht, ht_nat, ht_real, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hT'_side⟩ := hside' T hT
  obtain ⟨m, hm, hm_eq⟩ := ht_tiles T' (Finset.mem_insert_of_mem hT')
  exact ⟨m, hm, by rwa [← hT'_side]⟩

/-- **Final Corollary (Parallelogram)** (`main.tex:1516-1525`): for any congruent,
`60°`-oriented, translated copy of `obliqueParaSet a b` (`0 < a`, `0 < b`, longest side
`max a b`) tiled by `n` equilateral triangles, there exists a scaling factor `t > 0` such that
`t * max a b ≤ 4 ^ ((2 * n + 2) / 3)` (in both natural and real exponent forms) and every rescaled
tile has positive integer side length. -/
theorem parallelogram_triangle_tiling_rescale {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {tiles : Finset ObliqueTriangle}
    (htil : IsEquilateralTiling ((v + ·) '' (rot60Equiv^[k] '' obliqueParaSet a b)) tiles) :
    ∃ t : ℝ, 0 < t ∧
      t * max a b ≤ (4 : ℝ) ^ ((2 * tiles.card + 2) / 3) ∧
      t * max a b ≤ (4 : ℝ) ^ ((2 * (tiles.card : ℝ) + 2) / 3) ∧
      ∀ T ∈ tiles, ∃ m : ℕ, 0 < m ∧ t * |T.side| = (m : ℝ) := by
  classical
  obtain ⟨tiles', htil', hcard', hside'⟩ := pullback_translate_rot60 v k htil
  obtain ⟨hcov, hdisj⟩ := (isEquilateralTiling_def _ _).mp htil'
  let T₀ : ObliqueTriangle := ⟨0, 0, a + b, (add_pos ha hb).ne'⟩
  let T₁ : ObliqueTriangle := ⟨a, 0, b, hb.ne'⟩
  let T₂ : ObliqueTriangle := ⟨0, b, a, ha.ne'⟩
  have hT₁_ne_T₂ : T₁ ≠ T₂ := fun h ↦ by linarith [congr_arg ObliqueTriangle.x h]
  have hT₁_nmem : T₁ ∉ tiles' := fun hmem ↦ by
    have hv : obliqueEquiv (a + b, 0) ∈ T₁.toSet := by
      rw [ObliqueTriangle.mem_toSet_oblique, T₁.coordsSet_pos hb]
      exact ⟨by dsimp [T₁]; linarith, le_rfl, by dsimp [T₁]; linarith⟩
    have hv' := mem_obliqueParaSet_iff.mp (hcov ▸ Set.mem_iUnion₂.mpr ⟨T₁, hmem, hv⟩)
    linarith [hv'.2.1]
  have hT₂_nmem : T₂ ∉ tiles' := fun hmem ↦ by
    have hv : obliqueEquiv (0, a + b) ∈ T₂.toSet := by
      rw [ObliqueTriangle.mem_toSet_oblique, T₂.coordsSet_pos ha]
      exact ⟨le_rfl, by dsimp [T₂]; linarith, by dsimp [T₂]; linarith⟩
    have hv' := mem_obliqueParaSet_iff.mp (hcov ▸ Set.mem_iUnion₂.mpr ⟨T₂, hmem, hv⟩)
    linarith [hv'.2.2.2]
  have htil_full : IsEquilateralTiling T₀.toSet (insert T₁ (insert T₂ tiles')) := by
    rw [isEquilateralTiling_def]
    refine ⟨?_, ?_⟩
    · ext u; obtain ⟨p, rfl⟩ := obliqueEquiv.surjective u
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
      refine ⟨?_, fun hu ↦ ?_⟩
      · rintro ⟨T, rfl | rfl | hT, hu⟩
        · rw [ObliqueTriangle.mem_toSet_oblique, T₁.coordsSet_pos hb] at hu
          rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (add_pos ha hb)]
          exact ⟨by dsimp [T₁] at hu; linarith [hu.1], hu.2.1,
            by dsimp [T₀, T₁] at hu ⊢; linarith [hu.2.2]⟩
        · rw [ObliqueTriangle.mem_toSet_oblique, T₂.coordsSet_pos ha] at hu
          rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (add_pos ha hb)]
          exact ⟨hu.1, by dsimp [T₂] at hu; linarith [hu.2.1],
            by dsimp [T₀, T₂] at hu ⊢; linarith [hu.2.2]⟩
        · have hu' := mem_obliqueParaSet_iff.mp (hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, hu⟩)
          rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (add_pos ha hb)]
          exact ⟨hu'.1, hu'.2.2.1, by dsimp [T₀]; linarith [hu'.2.1, hu'.2.2.2]⟩
      · rw [ObliqueTriangle.mem_toSet_oblique, T₀.coordsSet_pos (add_pos ha hb)] at hu
        dsimp [T₀] at hu
        by_cases hpa : p.1 ≤ a
        · by_cases hpb : p.2 ≤ b
          · have hv : obliqueEquiv p ∈ obliqueParaSet a b :=
              mem_obliqueParaSet_iff.mpr ⟨hu.1, hpa, hu.2.1, hpb⟩
            rw [← hcov] at hv
            rcases Set.mem_iUnion₂.mp hv with ⟨T, hT, hvT⟩
            exact ⟨T, Or.inr (Or.inr hT), hvT⟩
          · push Not at hpb; refine ⟨T₂, Or.inr (Or.inl rfl), ?_⟩
            rw [ObliqueTriangle.mem_toSet_oblique, T₂.coordsSet_pos ha]
            exact ⟨hu.1, hpb.le, by dsimp [T₂]; linarith [hu.2.2]⟩
        · push Not at hpa; refine ⟨T₁, Or.inl rfl, ?_⟩
          rw [ObliqueTriangle.mem_toSet_oblique, T₁.coordsSet_pos hb]
          exact ⟨hpa.le, hu.2.1, by dsimp [T₁]; linarith [hu.2.2]⟩
    · rw [Finset.coe_insert, Finset.coe_insert, Set.pairwise_insert, Set.pairwise_insert]
      refine ⟨⟨hdisj, fun T hT _ ↦ ?_⟩, fun T hT _ ↦ ?_⟩
      · have hdisj2 : Disjoint T₂.interiorSet T.interiorSet := by
          rw [Set.disjoint_left]; intro u hu1 hu2
          obtain ⟨p, rfl⟩ := obliqueEquiv.surjective u
          have h1 := ObliqueTriangle.mem_interiorSet_oblique.mp hu1
          rw [T₂.interiorCoordsSet_pos ha] at h1
          have h2 := mem_obliqueParaSet_iff.mp
            (hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, T.interiorSet_subset_toSet hu2⟩)
          dsimp [T₂] at h1; linarith [h1.2.1, h2.2.2.2]
        exact ⟨hdisj2, hdisj2.symm⟩
      · rcases hT with rfl | hT'
        · have hdisj12 : Disjoint T₁.interiorSet T₂.interiorSet := by
            rw [Set.disjoint_left]; intro u hu1 hu2
            obtain ⟨p, rfl⟩ := obliqueEquiv.surjective u
            rw [ObliqueTriangle.mem_interiorSet_oblique, T₁.interiorCoordsSet_pos hb] at hu1
            rw [ObliqueTriangle.mem_interiorSet_oblique, T₂.interiorCoordsSet_pos ha] at hu2
            dsimp [T₁, T₂] at hu1 hu2; linarith [hu1.1, hu2.2.1, hu1.2.2]
          exact ⟨hdisj12, hdisj12.symm⟩
        · have hdisj1 : Disjoint T₁.interiorSet T.interiorSet := by
            rw [Set.disjoint_left]; intro u hu1 hu2
            obtain ⟨p, rfl⟩ := obliqueEquiv.surjective u
            have h1 := ObliqueTriangle.mem_interiorSet_oblique.mp hu1
            rw [T₁.interiorCoordsSet_pos hb] at h1
            have h2 := mem_obliqueParaSet_iff.mp
              (hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT', T.interiorSet_subset_toSet hu2⟩)
            dsimp [T₁] at h1; linarith [h1.1, h2.2.1]
          exact ⟨hdisj1, hdisj1.symm⟩
  obtain ⟨t, ht, ht_nat, ht_real, ht_tiles⟩ := equilateral_triangle_tiling_rescale htil_full
  have hcard_ins : (insert T₁ (insert T₂ tiles')).card = tiles.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hT₁_ne_T₂, hT₁_nmem]),
      Finset.card_insert_of_notMem hT₂_nmem, hcard']
  rw [hcard_ins, abs_of_pos (add_pos ha hb)] at ht_nat ht_real
  rw [show 2 * (tiles.card + 2) - 2 = 2 * tiles.card + 2 by omega] at ht_nat
  rw [show (2 * ((tiles.card + 2 : ℕ) : ℝ) - 2) / 3 = (2 * (tiles.card : ℝ) + 2) / 3 by
    push_cast; ring] at ht_real
  have hmax_le : t * max a b ≤ t * (a + b) :=
    mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) ht.le
  refine ⟨t, ht, hmax_le.trans ht_nat, hmax_le.trans ht_real, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hT'_side⟩ := hside' T hT
  obtain ⟨m, hm, hm_eq⟩ := ht_tiles T' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hT'))
  exact ⟨m, hm, by rwa [← hT'_side]⟩

end

end Papers.arxiv_2201_11545
