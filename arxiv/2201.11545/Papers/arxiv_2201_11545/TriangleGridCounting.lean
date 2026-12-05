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

public import Papers.arxiv_2201_11545.TrianglePotential
public import Papers.arxiv_2201_11545.GridAndDirichlet
import Mathlib.Tactic

/-!
# Equilateral Triangle Tilings: Grid Counting and Almost-Integer Criterion

Formalization of `Theorem triangtheorem`, `Observation obstriangle`, and `Corollary triangcorollary`
of `arXiv:2201.11545` under standard Lean axioms.

## Main declarations

- `halfShiftedDiagLine`, `halfShiftedHorizPsiLine`, `halfShiftedDiagCount`,
  `halfShiftedHorizPsiCount`: `1/2`-shifted `60°`-diagonal and horizontal grid lines in
  `Ψ`-coordinates and their intersection counts on an `ObliqueTriangle`.
- `oblique_triangle_tiling_side_eq_halfGrid` (`Theorem triangtheorem`): equality of side lengths
  and grid counts when diagonal and horizontal grid counts match and no vertex has fractional
  part `1 / 2`.
- `oblique_triangle_halfGrid_count_eq_of_distToInt_lt_quarter` (`Observation obstriangle`):
  equality of diagonal and horizontal grid counts when coordinates are within `1 / 4` of integers.
- `oblique_triangle_tiling_integer_sides_of_distToInt_lt_quarter` (`Corollary triangcorollary`):
  almost-integer equilateral triangle tilings have positive integer side lengths.

## Source correspondence

- Section `s:triangles`: `Theorem triangtheorem`, `Observation obstriangle`, and
  `Corollary triangcorollary` (`main.tex:1456-1488`).
-/

namespace Papers.arxiv_2201_11545

public section

/-! ### Half-Shifted `Ψ`-Grid Lines and Counting -/

/-- A `1/2`-shifted `60°`-diagonal grid line `Ψ({k + 1/2} × ℝ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def halfShiftedDiagLine (k : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (obliqueEquiv.symm v).1 = (k : ℝ) + 1 / 2}

/-- A `1/2`-shifted horizontal grid line `Ψ(ℝ × {k + 1/2})` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def halfShiftedHorizPsiLine (k : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | (obliqueEquiv.symm v).2 = (k : ℝ) + 1 / 2}

theorem halfShiftedDiagLine_def (k : ℤ) :
    halfShiftedDiagLine k = {v | (obliqueEquiv.symm v).1 = (k : ℝ) + 1 / 2} := by
  rfl

theorem halfShiftedHorizPsiLine_def (k : ℤ) :
    halfShiftedHorizPsiLine k = {v | (obliqueEquiv.symm v).2 = (k : ℝ) + 1 / 2} := by
  rfl

@[simp]
theorem mem_halfShiftedDiagLine {k : ℤ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ halfShiftedDiagLine k ↔ (obliqueEquiv.symm v).1 = (k : ℝ) + 1 / 2 := by
  rfl

@[simp]
theorem mem_halfShiftedHorizPsiLine {k : ℤ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ halfShiftedHorizPsiLine k ↔ (obliqueEquiv.symm v).2 = (k : ℝ) + 1 / 2 := by
  rfl

/-- Number of `1/2`-shifted `60°`-diagonal grid lines meeting `T.toSet`. -/
noncomputable def halfShiftedDiagCount (T : ObliqueTriangle) : ℕ :=
  {k : ℤ | (halfShiftedDiagLine k ∩ T.toSet).Nonempty}.ncard

/-- Number of `1/2`-shifted horizontal grid lines meeting `T.toSet`. -/
noncomputable def halfShiftedHorizPsiCount (T : ObliqueTriangle) : ℕ :=
  {k : ℤ | (halfShiftedHorizPsiLine k ∩ T.toSet).Nonempty}.ncard

theorem halfShiftedDiagCount_def (T : ObliqueTriangle) :
    halfShiftedDiagCount T = {k : ℤ | (halfShiftedDiagLine k ∩ T.toSet).Nonempty}.ncard := by
  rfl

theorem halfShiftedHorizPsiCount_def (T : ObliqueTriangle) :
    halfShiftedHorizPsiCount T =
      {k : ℤ | (halfShiftedHorizPsiLine k ∩ T.toSet).Nonempty}.ncard := by
  rfl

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

private lemma div_unit_iff_mem_min_max {a s c : ℝ} (hs : s ≠ 0) :
    (0 ≤ (c - a) / s ∧ (c - a) / s ≤ 1) ↔ min a (a + s) ≤ c ∧ c ≤ max a (a + s) := by
  rcases lt_or_gt_of_ne hs with hn | hp
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), le_div_iff_of_neg hn,
      div_le_iff_of_neg hn]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), le_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma diag_nonempty_iff_mem_halfIntClosedSet (T : ObliqueTriangle) (k : ℤ) :
    (halfShiftedDiagLine k ∩ T.toSet).Nonempty ↔
      k ∈ halfIntClosedSet (min T.x (T.x + T.side)) (max T.x (T.x + T.side)) := by
  rw [mem_halfIntClosedSet, ← div_unit_iff_mem_min_max T.side_ne_zero]
  refine ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦
    ⟨obliqueEquiv ((k : ℝ) + 1 / 2, T.y), by simp, T.mem_toSet_oblique.mpr
      (mem_coordsSet_iff_div.mpr ⟨h1, by simp, by simpa using h2⟩)⟩⟩
  rw [mem_halfShiftedDiagLine] at hv₁
  rw [T.mem_toSet_iff, mem_coordsSet_iff_div] at hv₂
  rw [← hv₁]; exact ⟨hv₂.1, by linarith [hv₂.2.1, hv₂.2.2]⟩

private lemma horizPsi_nonempty_iff_mem_halfIntClosedSet (T : ObliqueTriangle) (k : ℤ) :
    (halfShiftedHorizPsiLine k ∩ T.toSet).Nonempty ↔
      k ∈ halfIntClosedSet (min T.y (T.y + T.side)) (max T.y (T.y + T.side)) := by
  rw [mem_halfIntClosedSet, ← div_unit_iff_mem_min_max T.side_ne_zero]
  refine ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦
    ⟨obliqueEquiv (T.x, (k : ℝ) + 1 / 2), by simp, T.mem_toSet_oblique.mpr
      (mem_coordsSet_iff_div.mpr ⟨by simp, h1, by simpa using h2⟩)⟩⟩
  rw [mem_halfShiftedHorizPsiLine] at hv₁
  rw [T.mem_toSet_iff, mem_coordsSet_iff_div] at hv₂
  rw [← hv₁]; exact ⟨hv₂.2.1, by linarith [hv₂.1, hv₂.2.2]⟩

/-- Expresses `halfShiftedDiagCount T` via `halfIntClosedCount` on the `x`-projection of `T`. -/
theorem halfShiftedDiagCount_eq_halfIntClosedCount (T : ObliqueTriangle) :
    halfShiftedDiagCount T =
      halfIntClosedCount (min T.x (T.x + T.side)) (max T.x (T.x + T.side)) := by
  rw [halfShiftedDiagCount_def, halfIntClosedCount_def]
  congr 1; ext k; exact diag_nonempty_iff_mem_halfIntClosedSet T k

/-- Expresses `halfShiftedHorizPsiCount T` via `halfIntClosedCount` on the `y`-projection of
`T`. -/
theorem halfShiftedHorizPsiCount_eq_halfIntClosedCount (T : ObliqueTriangle) :
    halfShiftedHorizPsiCount T =
      halfIntClosedCount (min T.y (T.y + T.side)) (max T.y (T.y + T.side)) := by
  rw [halfShiftedHorizPsiCount_def, halfIntClosedCount_def]
  congr 1; ext k; exact horizPsi_nonempty_iff_mem_halfIntClosedSet T k

private lemma halfIntClosedCount_round_sub {a s : ℝ}
    (h1 : Int.fract a ≠ 1 / 2) (h2 : Int.fract (a + s) ≠ 1 / 2) :
    (0 < s → (halfIntClosedCount (min a (a + s)) (max a (a + s)) : ℤ) =
      round (a + s) - round a) ∧
    (s < 0 → (halfIntClosedCount (min a (a + s)) (max a (a + s)) : ℤ) =
      round a - round (a + s)) := by
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
  · have hc := halfIntClosedCount_eq_round_sub (by linarith : a ≤ a + s) h1 h2
    rwa [min_eq_left (by linarith), max_eq_right (by linarith)]
  · have hc := halfIntClosedCount_eq_round_sub (by linarith : a + s ≤ a) h2 h1
    rwa [min_eq_right (by linarith), max_eq_left (by linarith)]

/-! ### Grid-Count Side-Length Theorem and Almost-Integer Tilings -/

/-- **Theorem `triangtheorem`** (`main.tex:1459-1469`): if an equilateral triangle `T₀` with
integer second `Ψ`-coordinates is tiled by equilateral triangles whose vertices have no
`Ψ`-coordinate with fractional part `1 / 2`, and each tile meets equal numbers of `1 / 2`-shifted
`60°`-diagonal and horizontal grid lines, then each tile has side length equal to this count
(and in particular a positive integer). -/
theorem oblique_triangle_tiling_side_eq_halfGrid {T₀ : ObliqueTriangle}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling T₀.toSet tiles)
    (hy : ∃ m n : ℤ, T₀.y = m ∧ T₀.y + T₀.side = n)
    (hnohalf : ∀ T ∈ tiles, Int.fract T.x ≠ 1 / 2 ∧ Int.fract (T.x + T.side) ≠ 1 / 2 ∧
      Int.fract T.y ≠ 1 / 2 ∧ Int.fract (T.y + T.side) ≠ 1 / 2)
    (hequal : ∀ T ∈ tiles, halfShiftedDiagCount T = halfShiftedHorizPsiCount T) :
    ∀ T ∈ tiles, |T.side| = (halfShiftedDiagCount T : ℝ) ∧ ∃ k : ℕ, 0 < k ∧ |T.side| = (k : ℝ) := by
  let r : ℝ → ℝ := fun x ↦ (round x : ℝ)
  rcases hy with ⟨m, n, hm, hn⟩
  have hcond : ∀ T ∈ tiles, r (T.x + T.side) - r T.x = r (T.y + T.side) - r T.y := fun T hT ↦ by
    obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := hnohalf T hT
    have hd := halfIntClosedCount_round_sub hx₁ hx₂
    have hh := halfIntClosedCount_round_sub hy₁ hy₂
    rw [← halfShiftedDiagCount_eq_halfIntClosedCount] at hd
    rw [← halfShiftedHorizPsiCount_eq_halfIntClosedCount] at hh
    have heq : (halfShiftedDiagCount T : ℤ) = (halfShiftedHorizPsiCount T : ℤ) :=
      congr_arg Nat.cast (hequal T hT)
    have hround : round (T.x + T.side) - round T.x = round (T.y + T.side) - round T.y := by
      rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
      · linarith [hd.2 hn, hh.2 hn, heq]
      · linarith [hd.1 hp, hh.1 hp, heq]
    simpa [r] using congr_arg (Int.cast : ℤ → ℝ) hround
  have hpot := oblique_triangle_tiling_potential_eq_on_b htil r
    (by simp [r, hm]) (by simp [r, hn]) hcond
  intro T hT
  obtain ⟨_, _, hy₁, hy₂⟩ := hnohalf T hT
  have hh := halfIntClosedCount_round_sub hy₁ hy₂
  rw [← halfShiftedHorizPsiCount_eq_halfIntClosedCount] at hh
  obtain ⟨hpy₁, hpy₂⟩ := hpot T hT
  have heq_abs : |T.side| = (halfShiftedDiagCount T : ℝ) := by
    rw [hequal T hT]
    rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp
    · have hz := congr_arg (Int.cast : ℤ → ℝ) (hh.2 hn)
      simp only [Int.cast_natCast, Int.cast_sub] at hz
      dsimp [r] at hpy₁ hpy₂; rw [abs_of_neg hn]; linarith
    · have hz := congr_arg (Int.cast : ℤ → ℝ) (hh.1 hp)
      simp only [Int.cast_natCast, Int.cast_sub] at hz
      dsimp [r] at hpy₁ hpy₂; rw [abs_of_pos hp]; linarith
  exact ⟨heq_abs, halfShiftedDiagCount T,
    Nat.cast_pos.mp (heq_abs ▸ abs_pos.mpr T.side_ne_zero), heq_abs⟩

/-- **Observation `obstriangle`** (`main.tex:1473-1475`, signed version): if `a₁, a₂, a₃, a₄` each
lie within distance strictly less than `1 / 4` of an integer, `a₂ - a₁ = a₄ - a₃`, and
`a₂ - a₁ ≠ 0`, then `T(a₁, a₃, a₂ - a₁)` meets equal numbers of `1/2`-shifted `60°`-diagonal and
horizontal grid lines. -/
theorem oblique_triangle_halfGrid_count_eq_of_distToInt_lt_quarter {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : Real.distToInt a₁ < 1 / 4) (h₂ : Real.distToInt a₂ < 1 / 4)
    (h₃ : Real.distToInt a₃ < 1 / 4) (h₄ : Real.distToInt a₄ < 1 / 4)
    (heq : a₂ - a₁ = a₄ - a₃) (hne : a₂ - a₁ ≠ 0) :
    halfShiftedDiagCount ⟨a₁, a₃, a₂ - a₁, hne⟩ =
      halfShiftedHorizPsiCount ⟨a₁, a₃, a₂ - a₁, hne⟩ := by
  let T : ObliqueTriangle := ⟨a₁, a₃, a₂ - a₁, hne⟩
  have hx₁ : Int.fract a₁ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith [h₁])
  have hx₂ : Int.fract a₂ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith [h₂])
  have hy₁ : Int.fract a₃ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith [h₃])
  have hy₂ : Int.fract a₄ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith [h₄])
  have hd := halfIntClosedCount_round_sub hx₁
    (by rw [show a₁ + (a₂ - a₁) = a₂ by ring]; exact hx₂)
  have hh := halfIntClosedCount_round_sub hy₁
    (by rw [show a₃ + (a₂ - a₁) = a₄ by linarith]; exact hy₂)
  rw [← show halfShiftedDiagCount T = _ from halfShiftedDiagCount_eq_halfIntClosedCount T] at hd
  rw [← show halfShiftedHorizPsiCount T = _ from halfShiftedHorizPsiCount_eq_halfIntClosedCount T]
    at hh
  rw [show a₁ + (a₂ - a₁) = a₂ by ring] at hd
  rw [show a₃ + (a₂ - a₁) = a₄ by linarith] at hh
  have hround := round_sub_eq_of_distToInt_lt_quarter h₁ h₂ h₃ h₄ heq
  exact Nat.cast_inj (R := ℤ) |>.mp (by
    rcases lt_or_gt_of_ne hne with hn | hp
    · linarith [hd.2 hn, hh.2 hn]
    · linarith [hd.1 hp, hh.1 hp])

/-- **Observation `obstriangle`** (`main.tex:1473-1475`, positive-side specialization). -/
theorem oblique_triangle_halfGrid_count_eq_of_distToInt_lt_quarter_pos {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : Real.distToInt a₁ < 1 / 4) (h₂ : Real.distToInt a₂ < 1 / 4)
    (h₃ : Real.distToInt a₃ < 1 / 4) (h₄ : Real.distToInt a₄ < 1 / 4)
    (heq : a₂ - a₁ = a₄ - a₃) (hpos : 0 < a₂ - a₁) :
    halfShiftedDiagCount ⟨a₁, a₃, a₂ - a₁, hpos.ne'⟩ =
      halfShiftedHorizPsiCount ⟨a₁, a₃, a₂ - a₁, hpos.ne'⟩ :=
  oblique_triangle_halfGrid_count_eq_of_distToInt_lt_quarter h₁ h₂ h₃ h₄ heq hpos.ne'

private noncomputable def planeEquivOfCoords (e : ℝ × ℝ ≃ ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) :=
  obliqueEquiv.toEquiv.symm.trans (e.trans obliqueEquiv.toEquiv)

private lemma planeEquivOfCoords_mem_image (e : ℝ × ℝ ≃ ℝ × ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (p : ℝ × ℝ) :
    obliqueEquiv p ∈ planeEquivOfCoords e '' S ↔ obliqueEquiv (e.symm p) ∈ S :=
  ⟨fun ⟨w, hw, hwe⟩ ↦ by
    have hw' : w = obliqueEquiv (e.symm p) := by
      have := congr_arg (planeEquivOfCoords e).symm hwe
      simpa [planeEquivOfCoords] using this
    rwa [← hw'],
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
  · ext v; simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
    refine ⟨by rintro ⟨_, ⟨T, hT, rfl⟩, hv⟩
               rw [toSet_eq_image_of_coordsEquiv hc] at hv
               rcases hv with ⟨w, hw, rfl⟩
               exact ⟨w, hcov ▸ Set.mem_iUnion₂.mpr ⟨T, hT, hw⟩, rfl⟩,
      by rintro ⟨w, hw, hwe⟩
         rcases Set.mem_iUnion₂.mp (hcov.symm ▸ hw) with ⟨T, hT, hwT⟩
         exact ⟨fT T, ⟨T, hT, rfl⟩, (toSet_eq_image_of_coordsEquiv hc T).symm ▸ ⟨w, hwT, hwe⟩⟩⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨T₂, hT₂, rfl⟩
    rw [Function.onFun, interiorSet_eq_image_of_coordsEquiv hi,
      interiorSet_eq_image_of_coordsEquiv hi]
    exact Set.disjoint_left.mpr fun _ ⟨x, hx, hxv⟩ ⟨y, hy, hyx⟩ ↦
      (Set.disjoint_left.mp (hdisj hT₁ hT₂ (fun h ↦ hne (congr_arg fT h)))) hx
        ((planeEquivOfCoords e).injective (hyx.trans hxv.symm) ▸ hy)

private def swapTri (T : ObliqueTriangle) : ObliqueTriangle :=
  ⟨T.y, T.x, T.side, T.side_ne_zero⟩

private lemma swapTri_coords (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ (swapTri T).coordsSet ↔ (Equiv.prodComm ℝ ℝ).symm p ∈ T.coordsSet := by
  simp only [mem_coordsSet_iff_div, Equiv.prodComm_symm, Equiv.coe_prodComm, Prod.fst_swap,
    Prod.snd_swap, swapTri]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩⟩

private lemma swapTri_interiorCoords (T : ObliqueTriangle) (p : ℝ × ℝ) :
    p ∈ (swapTri T).interiorCoordsSet ↔ (Equiv.prodComm ℝ ℝ).symm p ∈ T.interiorCoordsSet := by
  simp only [mem_interiorCoordsSet_iff_div, Equiv.prodComm_symm, Equiv.coe_prodComm, Prod.fst_swap,
    Prod.snd_swap, swapTri]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩⟩

/-- **Corollary `triangcorollary`** (`main.tex:1478-1488`, repaired with boundary integrality):
if an equilateral triangle `T₀` with either integer first or integer second `Ψ`-coordinates is
tiled by equilateral triangles whose vertices have all `Ψ`-coordinates within distance `< 1 / 4`
of an integer, then every tile has positive integer side length. -/
theorem oblique_triangle_tiling_integer_sides_of_distToInt_lt_quarter
    {T₀ : ObliqueTriangle} {tiles : Finset ObliqueTriangle}
    (htil : IsEquilateralTiling T₀.toSet tiles)
    (hbdry : (∃ m n : ℤ, T₀.x = m ∧ T₀.x + T₀.side = n) ∨
      (∃ m n : ℤ, T₀.y = m ∧ T₀.y + T₀.side = n))
    (hdist : ∀ T ∈ tiles, Real.distToInt T.x < 1 / 4 ∧ Real.distToInt (T.x + T.side) < 1 / 4 ∧
      Real.distToInt T.y < 1 / 4 ∧ Real.distToInt (T.y + T.side) < 1 / 4) :
    ∀ T ∈ tiles, ∃ k : ℕ, 0 < k ∧ |T.side| = (k : ℝ) := by
  have aux : ∀ {T' : ObliqueTriangle} {tiles' : Finset ObliqueTriangle},
      IsEquilateralTiling T'.toSet tiles' → (∃ m n : ℤ, T'.y = m ∧ T'.y + T'.side = n) →
      (∀ T ∈ tiles', Real.distToInt T.x < 1 / 4 ∧ Real.distToInt (T.x + T.side) < 1 / 4 ∧
        Real.distToInt T.y < 1 / 4 ∧ Real.distToInt (T.y + T.side) < 1 / 4) →
      ∀ T ∈ tiles', ∃ k : ℕ, 0 < k ∧ |T.side| = (k : ℝ) := by
    intro T' tiles' htil' hy' hdist' T hT
    have hnohalf : ∀ S ∈ tiles', Int.fract S.x ≠ 1 / 2 ∧ Int.fract (S.x + S.side) ≠ 1 / 2 ∧
        Int.fract S.y ≠ 1 / 2 ∧ Int.fract (S.y + S.side) ≠ 1 / 2 := fun S hS ↦ by
      obtain ⟨d1, d2, d3, d4⟩ := hdist' S hS
      exact ⟨fract_ne_half_of_distToInt_lt_half (by linarith),
        fract_ne_half_of_distToInt_lt_half (by linarith),
        fract_ne_half_of_distToInt_lt_half (by linarith),
        fract_ne_half_of_distToInt_lt_half (by linarith)⟩
    have hequal : ∀ S ∈ tiles', halfShiftedDiagCount S = halfShiftedHorizPsiCount S := fun S hS ↦ by
      obtain ⟨d1, d2, d3, d4⟩ := hdist' S hS
      have hne : (S.x + S.side) - S.x ≠ 0 := by simpa using S.side_ne_zero
      have hcnt := oblique_triangle_halfGrid_count_eq_of_distToInt_lt_quarter
        d1 d2 d3 d4 (by ring) hne
      rwa [show (⟨S.x, S.y, (S.x + S.side) - S.x, hne⟩ : ObliqueTriangle) = S by ext <;> simp]
        at hcnt
    exact (oblique_triangle_tiling_side_eq_halfGrid htil' hy' hnohalf hequal T hT).2
  rcases hbdry with hx | hy
  · classical
    intro T hT
    have htil_s : IsEquilateralTiling (swapTri T₀).toSet (tiles.image swapTri) := by
      rw [toSet_eq_image_of_coordsEquiv swapTri_coords]
      exact isEquilateralTiling_of_coordsEquiv swapTri_coords swapTri_interiorCoords htil
    have hdist_s : ∀ S ∈ tiles.image swapTri, Real.distToInt S.x < 1 / 4 ∧
        Real.distToInt (S.x + S.side) < 1 / 4 ∧ Real.distToInt S.y < 1 / 4 ∧
        Real.distToInt (S.y + S.side) < 1 / 4 := fun S hS ↦ by
      rcases Finset.mem_image.mp hS with ⟨U, hU, rfl⟩
      obtain ⟨d1, d2, d3, d4⟩ := hdist U hU; exact ⟨d3, d4, d1, d2⟩
    exact aux htil_s hx hdist_s (swapTri T) (Finset.mem_image_of_mem _ hT)
  · exact aux htil hy hdist

end

end Papers.arxiv_2201_11545
