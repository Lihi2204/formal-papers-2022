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

public import Papers.arxiv_2201_11545.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic

/-!
# Oblique `60°` Coordinates and Equilateral Triangle Geometry API

Metric, affine-simplex (`Affine.Triangle`, `Equilateral`), and convex-hull characterizations of
`ObliqueTriangle` and `obliqueEquiv`.
-/

namespace Papers.arxiv_2201_11545

public section

@[simp] theorem ObliqueTriangle.scale_x (t : ℝ) (ht : 0 < t) (T : ObliqueTriangle) :
    (T.scale t ht).x = t * T.x := rfl

@[simp] theorem ObliqueTriangle.scale_y (t : ℝ) (ht : 0 < t) (T : ObliqueTriangle) :
    (T.scale t ht).y = t * T.y := rfl

@[simp] theorem ObliqueTriangle.scale_side (t : ℝ) (ht : 0 < t) (T : ObliqueTriangle) :
    (T.scale t ht).side = t * T.side := rfl

/-- Euclidean distance formula in `Ψ`-coordinates:
`dist (Ψ(a₁, b₁)) (Ψ(a₂, b₂)) = √((a₁ - a₂)² + (a₁ - a₂)(b₁ - b₂) + (b₁ - b₂)²)`. -/
theorem dist_obliqueEquiv (p q : ℝ × ℝ) :
    dist (obliqueEquiv p) (obliqueEquiv q) =
      Real.sqrt ((p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Real.dist_eq, sq_abs]
  change ((obliqueEquiv p) 0 - (obliqueEquiv q) 0) ^ 2 +
      ((obliqueEquiv p) 1 - (obliqueEquiv q) 1) ^ 2 = _
  rw [obliqueEquiv_apply_zero, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
    obliqueEquiv_apply_one]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- The Euclidean distance between any two distinct vertices of `T : ObliqueTriangle` equals
`|T.side|`. -/
theorem ObliqueTriangle.dist_vertices (T : ObliqueTriangle) {i j : Fin 3} (hij : i ≠ j) :
    dist (T.vertices i) (T.vertices j) = |T.side| := by
  rw [← Real.sqrt_sq_eq_abs]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one, ObliqueTriangle.vertices_zero,
      ObliqueTriangle.vertices_one, dist_obliqueEquiv]; congr 1; ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, ObliqueTriangle.vertices_zero,
      ObliqueTriangle.vertices_two, dist_obliqueEquiv]; congr 1; ring
  · simp only [Fin.mk_one, Fin.zero_eta, ObliqueTriangle.vertices_one,
      ObliqueTriangle.vertices_zero, dist_obliqueEquiv]; congr 1; ring
  · simp only [Fin.mk_one, Fin.reduceFinMk, ObliqueTriangle.vertices_one,
      ObliqueTriangle.vertices_two, dist_obliqueEquiv]; congr 1; ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, ObliqueTriangle.vertices_two,
      ObliqueTriangle.vertices_zero, dist_obliqueEquiv]; congr 1; ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, ObliqueTriangle.vertices_two,
      ObliqueTriangle.vertices_one, dist_obliqueEquiv]; congr 1; ring

/-- The canonical `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` determined by `T`. -/
noncomputable def ObliqueTriangle.toAffineTriangle (T : ObliqueTriangle) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := T.vertices
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ T.vertices 0]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∑ j : {x : Fin 3 // x ≠ 0}, g j • (T.vertices j - T.vertices 0) = 0 := hg
    let j1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let j2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {j1, j2} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hsum
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (obliqueEquiv.symm v).1) hsum
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (obliqueEquiv.symm v).2) hsum
    simp only [map_add, map_smul, map_sub, map_zero, ObliqueTriangle.vertices_zero,
      ObliqueTriangle.vertices_one, ObliqueTriangle.vertices_two, LinearEquiv.symm_apply_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul, add_sub_cancel_left, sub_self, mul_zero,
      add_zero, zero_add, j1, j2] at h0 h1
    have hg1 : g j1 = 0 := (mul_eq_zero.mp h0).resolve_right T.side_ne_zero
    have hg2 : g j2 = 0 := (mul_eq_zero.mp h1).resolve_right T.side_ne_zero
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hg1
    · exact hg2

/-- Every `ObliqueTriangle` is genuinely equilateral in the Euclidean metric. -/
theorem ObliqueTriangle.toAffineTriangle_equilateral (T : ObliqueTriangle) :
    T.toAffineTriangle.Equilateral := by
  rw [Affine.Triangle.equilateral_iff_dist_eq_and_dist_eq (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)]
  change dist (T.vertices 0) (T.vertices 1) = dist (T.vertices 0) (T.vertices 2) ∧
    dist (T.vertices 0) (T.vertices 1) = dist (T.vertices 1) (T.vertices 2)
  rw [T.dist_vertices (by decide), T.dist_vertices (by decide), T.dist_vertices (by decide)]
  exact ⟨rfl, rfl⟩

theorem ObliqueTriangle.coordsSet_pos {T : ObliqueTriangle} (h : 0 < T.side) :
    T.coordsSet = {p | T.x ≤ p.1 ∧ T.y ≤ p.2 ∧ p.1 + p.2 ≤ T.x + T.y + T.side} := by
  rw [ObliqueTriangle.coordsSet_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

theorem ObliqueTriangle.coordsSet_neg {T : ObliqueTriangle} (h : T.side < 0) :
    T.coordsSet = {p | p.1 ≤ T.x ∧ p.2 ≤ T.y ∧ T.x + T.y + T.side ≤ p.1 + p.2} := by
  rw [ObliqueTriangle.coordsSet_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr h.le)]

theorem ObliqueTriangle.interiorCoordsSet_pos {T : ObliqueTriangle} (h : 0 < T.side) :
    T.interiorCoordsSet = {p | T.x < p.1 ∧ T.y < p.2 ∧ p.1 + p.2 < T.x + T.y + T.side} := by
  rw [ObliqueTriangle.interiorCoordsSet_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

theorem ObliqueTriangle.interiorCoordsSet_neg {T : ObliqueTriangle} (h : T.side < 0) :
    T.interiorCoordsSet = {p | p.1 < T.x ∧ p.2 < T.y ∧ T.x + T.y + T.side < p.1 + p.2} := by
  rw [ObliqueTriangle.interiorCoordsSet_def,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr h.le)]

theorem ObliqueTriangle.mem_toSet_iff {T : ObliqueTriangle} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ T.toSet ↔ obliqueEquiv.symm v ∈ T.coordsSet := by
  rw [ObliqueTriangle.toSet_def]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro hv; exact ⟨obliqueEquiv.symm v, hv, obliqueEquiv.apply_symm_apply v⟩

theorem ObliqueTriangle.mem_interiorSet_iff {T : ObliqueTriangle} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ T.interiorSet ↔ obliqueEquiv.symm v ∈ T.interiorCoordsSet := by
  rw [ObliqueTriangle.interiorSet_def]
  constructor
  · rintro ⟨p, hp, rfl⟩; simpa using hp
  · intro hv; exact ⟨obliqueEquiv.symm v, hv, obliqueEquiv.apply_symm_apply v⟩

/-- The closed set `T.toSet` is exactly the convex hull of the three vertices of `T` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem ObliqueTriangle.toSet_eq_convexHull (T : ObliqueTriangle) :
    T.toSet = convexHull ℝ (Set.range T.vertices) := by
  have hrange : Set.range T.vertices =
      obliqueEquiv.toLinearMap '' {(T.x, T.y), (T.x + T.side, T.y), (T.x, T.y + T.side)} := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨(T.x, T.y), by simp, by simp⟩
      · exact ⟨(T.x + T.side, T.y), by simp, by simp⟩
      · exact ⟨(T.x, T.y + T.side), by simp, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  rw [hrange, ← LinearMap.image_convexHull (f := obliqueEquiv.toLinearMap),
    ObliqueTriangle.toSet_def]
  change obliqueEquiv.toLinearMap '' T.coordsSet = _
  congr 1
  let p₀ : ℝ × ℝ := (T.x, T.y)
  let p₁ : ℝ × ℝ := (T.x + T.side, T.y)
  let p₂ : ℝ × ℝ := (T.x, T.y + T.side)
  apply Set.Subset.antisymm
  · rintro ⟨u, v⟩ hp
    let s₁ : ℝ := (u - T.x) / T.side
    let s₂ : ℝ := (v - T.y) / T.side
    let s₀ : ℝ := 1 - s₁ - s₂
    have hbounds : 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₀ := by
      rcases lt_or_gt_of_ne T.side_ne_zero with hneg | hpos
      · rw [T.coordsSet_neg hneg] at hp
        refine ⟨div_nonneg_of_nonpos (by linarith [hp.1]) hneg.le,
          div_nonneg_of_nonpos (by linarith [hp.2.1]) hneg.le, ?_⟩
        have hsum : s₁ + s₂ = ((u - T.x) + (v - T.y)) / T.side := by ring
        have hle1 : s₁ + s₂ ≤ 1 := by
          rw [hsum, div_le_iff_of_neg hneg]; linarith [hp.2.2]
        linarith
      · rw [T.coordsSet_pos hpos] at hp
        refine ⟨div_nonneg (by linarith [hp.1]) hpos.le,
          div_nonneg (by linarith [hp.2.1]) hpos.le, ?_⟩
        have hsum : s₁ + s₂ = ((u - T.x) + (v - T.y)) / T.side := by ring
        have hle1 : s₁ + s₂ ≤ 1 := by
          rw [hsum, div_le_iff₀ hpos]; linarith [hp.2.2]
        linarith
    have hp₀ : p₀ ∈ convexHull ℝ {p₀, p₁, p₂} := subset_convexHull ℝ _ (by simp)
    have hp₁ : p₁ ∈ convexHull ℝ {p₀, p₁, p₂} := subset_convexHull ℝ _ (by simp)
    have hp₂ : p₂ ∈ convexHull ℝ {p₀, p₁, p₂} := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ {p₀, p₁, p₂}) := convex_convexHull ℝ _
    by_cases h12 : s₁ + s₂ = 0
    · have hs₁ : s₁ = 0 := by linarith [hbounds.1, hbounds.2.1]
      have hs₂ : s₂ = 0 := by linarith [hbounds.1, hbounds.2.1]
      have hu : u = T.x := by
        have := (div_eq_zero_iff.mp hs₁).resolve_right T.side_ne_zero
        linarith
      have hv : v = T.y := by
        have := (div_eq_zero_iff.mp hs₂).resolve_right T.side_ne_zero
        linarith
      simpa [p₀, hu, hv] using hp₀
    · have hpos12 : 0 < s₁ + s₂ :=
        lt_of_le_of_ne (by linarith [hbounds.1, hbounds.2.1]) (Ne.symm h12)
      have hq : (s₁ / (s₁ + s₂)) • p₁ + (s₂ / (s₁ + s₂)) • p₂ ∈ convexHull ℝ {p₀, p₁, p₂} :=
        hconv hp₁ hp₂ (div_nonneg hbounds.1 hpos12.le) (div_nonneg hbounds.2.1 hpos12.le)
          (by field_simp [h12])
      have hcomb : s₀ • p₀ + (s₁ + s₂) • ((s₁ / (s₁ + s₂)) • p₁ + (s₂ / (s₁ + s₂)) • p₂) ∈
          convexHull ℝ {p₀, p₁, p₂} :=
        hconv hp₀ hq hbounds.2.2 hpos12.le (by ring)
      have heq :
          s₀ • p₀ + (s₁ + s₂) • ((s₁ / (s₁ + s₂)) • p₁ + (s₂ / (s₁ + s₂)) • p₂) = (u, v) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
        ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, p₀, p₁, p₂, s₀, s₁, s₂]
          field_simp [T.side_ne_zero]; ring
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, p₀, p₁, p₂, s₀, s₁, s₂]
          field_simp [T.side_ne_zero]; ring
      rwa [heq] at hcomb
  · refine convexHull_min ?_ ?_
    · rintro p (rfl | rfl | rfl)
      all_goals
        rcases lt_or_gt_of_ne T.side_ne_zero with hneg | hpos
        · rw [T.coordsSet_neg hneg]; exact ⟨by linarith, by linarith, by linarith⟩
        · rw [T.coordsSet_pos hpos]; exact ⟨by linarith, by linarith, by linarith⟩
    · intro x hx y hy a b ha hb hab
      have hle : ∀ u v c : ℝ, u ≤ c → v ≤ c → a * u + b * v ≤ c := fun u v c hu hv ↦ by
        calc a * u + b * v ≤ a * c + b * c :=
              add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
      have hge : ∀ u v c : ℝ, c ≤ u → c ≤ v → c ≤ a * u + b * v := fun u v c hu hv ↦ by
        calc c = (a + b) * c := by rw [hab, one_mul]
          _ = a * c + b * c := by ring
          _ ≤ a * u + b * v :=
              add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      rcases lt_or_gt_of_ne T.side_ne_zero with hneg | hpos
      · rw [T.coordsSet_neg hneg] at hx hy ⊢
        rcases hx with ⟨hx1, hx2, hx3⟩
        rcases hy with ⟨hy1, hy2, hy3⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [smul_eq_mul] using hle x.1 y.1 T.x hx1 hy1
        · simpa [smul_eq_mul] using hle x.2 y.2 T.y hx2 hy2
        · have := hge (x.1 + x.2) (y.1 + y.2) (T.x + T.y + T.side) hx3 hy3
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          linarith
      · rw [T.coordsSet_pos hpos] at hx hy ⊢
        rcases hx with ⟨hx1, hx2, hx3⟩
        rcases hy with ⟨hy1, hy2, hy3⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [smul_eq_mul] using hge x.1 y.1 T.x hx1 hy1
        · simpa [smul_eq_mul] using hge x.2 y.2 T.y hx2 hy2
        · have := hle (x.1 + x.2) (y.1 + y.2) (T.x + T.y + T.side) hx3 hy3
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          linarith

theorem ObliqueTriangle.scale_injective (t : ℝ) (ht : 0 < t) :
    Function.Injective (ObliqueTriangle.scale t ht) := by
  intro T₁ T₂ h
  ext
  · exact mul_left_cancel₀ ht.ne' (congr_arg ObliqueTriangle.x h)
  · exact mul_left_cancel₀ ht.ne' (congr_arg ObliqueTriangle.y h)
  · exact mul_left_cancel₀ ht.ne' (congr_arg ObliqueTriangle.side h)

end

end Papers.arxiv_2201_11545
