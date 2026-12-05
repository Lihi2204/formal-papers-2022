module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.Structure

/-!
# Half-Guard Visibility Lemmas on `$x$-Monotone` Polygons (`arXiv:2204.13143`)

Formalizes Lemma 1 (`floorBlocker`), Corollary 2 (`cor:noRight`), and Lemma 3 (`noSeeMiddle`) of
Section 2.1 of `arXiv:2204.13143`, together with the closedness of visibility regions, the
Crossing Lemma for interior completion, and the exact vertical-line visibility interval
`[visLowerBound, visUpperBound]` used in the sliding and approximation analyses.

## Main definitions

* `Papers.arxiv_2204_13143.rayHeightAt`: height at vertical line `x = xp` of the line through
  two points `q` and `w`.
* `Papers.arxiv_2204_13143.visLowerBound`, `Papers.arxiv_2204_13143.visUpperBound`: exact
  lower and upper `y`-bounds on vertical line `x = xp` for seeing a target `q` to the right.

## Main results

* `Papers.arxiv_2204_13143.floorBlocker_ceiling`,
  `Papers.arxiv_2204_13143.floorBlocker_floor`: **Lemma 1**.
* `Papers.arxiv_2204_13143.cor_noRight_floor`,
  `Papers.arxiv_2204_13143.cor_noRight_ceiling`: **Corollary 2**.
* `Papers.arxiv_2204_13143.noSeeMiddle_floor`,
  `Papers.arxiv_2204_13143.noSeeMiddle_ceiling`: **Lemma 3**.
* `Papers.arxiv_2204_13143.halfSees_of_above_and_below`: Crossing Lemma for interior completion.
* `Papers.arxiv_2204_13143.halfSees_vertical_interval_iff`: exact interval characterization of
  vertical-line visibility.
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology

/-! ### Basic Visibility Properties and Chain Transfer -/

theorem halfSees_self {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ polygonRegion P) :
    HalfSees P p p := by
  rw [halfSees_iff]
  refine ⟨hp, hp, le_rfl, ?_⟩
  rw [segment_same]
  exact singleton_subset_iff.mpr hp

theorem halfSees_same_x {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion P) (hq : q ∈ polygonRegion P) (hx : p 0 = q 0) :
    HalfSees P p q := by
  rw [halfSees_iff_region_bounds hM hp hq]
  exact ⟨hx.le, fun hlt ↦ absurd hx hlt.ne⟩

theorem halfSees_iff_chainsOf {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {p q : EuclideanSpace ℝ (Fin 2)} :
    HalfSees P p q ↔ HalfSees (chainsOf P hM).toSimplePolygon p q := by
  have hreg : polygonRegion P = polygonRegion (chainsOf P hM).toSimplePolygon := by
    rw [chainsOf_region P hM, (chainsOf P hM).polygonRegion_toSimplePolygon]
  rw [halfSees_iff, halfSees_iff, hreg]

theorem halfSees_chainsOf_vertices {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ polygonRegion P) (hq : q ∈ polygonRegion P) (hlt : p 0 < q 0) :
    HalfSees P p q ↔
      (∀ v ∈ (chainsOf P hM).floor, p 0 < v.1 → v.1 < q 0 → v.2 ≤ lineHeight p q v.1) ∧
      (∀ u ∈ (chainsOf P hM).ceil, p 0 < u.1 → u.1 < q 0 → lineHeight p q u.1 ≤ u.2) := by
  rw [halfSees_iff_chainsOf hM]
  rw [chainsOf_region P hM] at hp hq
  exact halfSees_iff_vertices (chainsOf P hM) hp hq hlt

theorem isCeilingPoint_mem_region {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {p : EuclideanSpace ℝ (Fin 2)} (hp : IsCeilingPoint P hM p) :
    p ∈ polygonRegion P := by
  rw [isCeilingPoint_iff] at hp
  rw [chainsOf_region P hM, XMonotoneChains.mem_region_iff]
  exact ⟨hp.1, hp.2.1, hp.2.2 ▸ (chainsOf P hM).floorFun_le_ceilFun hp.1 hp.2.1, hp.2.2.le⟩

theorem isFloorPoint_mem_region {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {p : EuclideanSpace ℝ (Fin 2)} (hp : IsFloorPoint P hM p) :
    p ∈ polygonRegion P := by
  rw [isFloorPoint_iff] at hp
  rw [chainsOf_region P hM, XMonotoneChains.mem_region_iff]
  exact ⟨hp.1, hp.2.1, hp.2.2.ge, hp.2.2 ▸ (chainsOf P hM).floorFun_le_ceilFun hp.1 hp.2.1⟩

theorem halfSees_reflectY_iff (C : XMonotoneChains) {p q : EuclideanSpace ℝ (Fin 2)} :
    HalfSees C.reflect.toSimplePolygon (reflectY p) (reflectY q) ↔
      HalfSees C.toSimplePolygon p q := by
  have hreg1 := C.reflect.polygonRegion_toSimplePolygon
  have hreg2 := C.polygonRegion_toSimplePolygon
  have hmem : ∀ r, reflectY r ∈ C.reflect.region ↔ r ∈ C.region := fun r ↦ by
    rw [C.mem_reflect_region_iff, reflectY_reflectY]
  rw [halfSees_iff, halfSees_iff, hreg1, hreg2, hmem, hmem, reflectY_zero, reflectY_zero]
  constructor
  · rintro ⟨hp, hq, hle, hseg⟩
    refine ⟨hp, hq, hle, fun r hr ↦ ?_⟩
    have hrmem : reflectY r ∈ segment ℝ (reflectY p) (reflectY q) := by
      rcases hr with ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a, b, ha, hb, hab, by rw [map_add, map_smul, map_smul]⟩
    exact (hmem r).mp (hseg hrmem)
  · rintro ⟨hp, hq, hle, hseg⟩
    refine ⟨hp, hq, hle, fun r hr ↦ ?_⟩
    have hr' : reflectY r ∈ segment ℝ p q := by
      rcases hr with ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a, b, ha, hb, hab, by
        rw [map_add, map_smul, map_smul, reflectY_reflectY, reflectY_reflectY]⟩
    rw [C.mem_reflect_region_iff]
    exact hseg hr'

/-! ### Linear Interpolation Comparison Helpers -/

private theorem lineHeight_le_of_le_at {g p f : EuclideanSpace ℝ (Fin 2)}
    (hgp : g 0 < p 0) (hpf : p 0 ≤ f 0) {t : ℝ} (ht1 : g 0 ≤ t)
    (hle : lineHeight g f (p 0) ≤ p 1) :
    lineHeight g f t ≤ lineHeight g p t := by
  have hgp' : 0 < p 0 - g 0 := sub_pos.mpr hgp
  have hgf' : 0 < f 0 - g 0 := sub_pos.mpr (lt_of_lt_of_le hgp hpf)
  have ht_nonneg : 0 ≤ t - g 0 := sub_nonneg.mpr ht1
  have hslope : (f 1 - g 1) / (f 0 - g 0) ≤ (p 1 - g 1) / (p 0 - g 0) := by
    simp only [lineHeight_eq] at hle
    have h1 : (f 1 - g 1) * ((p 0 - g 0) / (f 0 - g 0)) ≤ p 1 - g 1 := by linarith
    have h2 : (f 1 - g 1) / (f 0 - g 0) * (p 0 - g 0) ≤ p 1 - g 1 := by
      have heq : (f 1 - g 1) / (f 0 - g 0) * (p 0 - g 0) =
          (f 1 - g 1) * ((p 0 - g 0) / (f 0 - g 0)) := by ring
      linarith
    exact (le_div_iff₀ hgp').mpr h2
  simp only [lineHeight_eq]
  have hmul : (f 1 - g 1) / (f 0 - g 0) * (t - g 0) ≤ (p 1 - g 1) / (p 0 - g 0) * (t - g 0) :=
    mul_le_mul_of_nonneg_right hslope ht_nonneg
  have eq1 : (f 1 - g 1) * ((t - g 0) / (f 0 - g 0)) = (f 1 - g 1) / (f 0 - g 0) * (t - g 0) := by
    ring
  have eq2 : (p 1 - g 1) * ((t - g 0) / (p 0 - g 0)) = (p 1 - g 1) / (p 0 - g 0) * (t - g 0) := by
    ring
  linarith

private theorem lineHeight_ge_of_ge_at {g p f : EuclideanSpace ℝ (Fin 2)}
    (hgp : g 0 < p 0) (hpf : p 0 ≤ f 0) {t : ℝ} (ht1 : g 0 ≤ t)
    (hge : p 1 ≤ lineHeight g f (p 0)) :
    lineHeight g p t ≤ lineHeight g f t := by
  have hgp' : 0 < p 0 - g 0 := sub_pos.mpr hgp
  have hgf' : 0 < f 0 - g 0 := sub_pos.mpr (lt_of_lt_of_le hgp hpf)
  have ht_nonneg : 0 ≤ t - g 0 := sub_nonneg.mpr ht1
  have hslope : (p 1 - g 1) / (p 0 - g 0) ≤ (f 1 - g 1) / (f 0 - g 0) := by
    simp only [lineHeight_eq] at hge
    have h1 : p 1 - g 1 ≤ (f 1 - g 1) * ((p 0 - g 0) / (f 0 - g 0)) := by linarith
    have h2 : p 1 - g 1 ≤ (f 1 - g 1) / (f 0 - g 0) * (p 0 - g 0) := by
      have heq : (f 1 - g 1) / (f 0 - g 0) * (p 0 - g 0) =
          (f 1 - g 1) * ((p 0 - g 0) / (f 0 - g 0)) := by ring
      linarith
    exact (div_le_iff₀ hgp').mpr h2
  simp only [lineHeight_eq]
  have hmul : (p 1 - g 1) / (p 0 - g 0) * (t - g 0) ≤ (f 1 - g 1) / (f 0 - g 0) * (t - g 0) :=
    mul_le_mul_of_nonneg_right hslope ht_nonneg
  have eq1 : (f 1 - g 1) * ((t - g 0) / (f 0 - g 0)) = (f 1 - g 1) / (f 0 - g 0) * (t - g 0) := by
    ring
  have eq2 : (p 1 - g 1) * ((t - g 0) / (p 0 - g 0)) = (p 1 - g 1) / (p 0 - g 0) * (t - g 0) := by
    ring
  linarith

/-! ### Lemma 1 (`floorBlocker`) and Corollary 2 (`cor:noRight`) -/

/-- **Lemma 1 (ceiling variant, )**: If `g 0 < f 0` and `g` sees `f` in an
`$x$-monotone` polygon `P`, then the floor cannot block `g` from seeing any ceiling point `p` with
`g 0 < p 0 < f 0`. -/
theorem floorBlocker_ceiling {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {g f p : EuclideanSpace ℝ (Fin 2)}
    (hsees : HalfSees P g f) (hp : IsCeilingPoint P hM p) (hgp : g 0 < p 0) (hpf : p 0 < f 0) :
    ¬ BlockedByFloor P hM g p := by
  intro hblock
  rw [blockedByFloor_iff] at hblock
  obtain ⟨-, t, ⟨ht1, ht2⟩, hlt⟩ := hblock
  have hgf : g 0 < f 0 := hgp.trans hpf
  have hg : g ∈ polygonRegion P := ((halfSees_iff P g f).mp hsees).1
  have hf : f ∈ polygonRegion P := ((halfSees_iff P g f).mp hsees).2.1
  have hbnd := ((halfSees_iff_region_bounds hM hg hf).mp hsees).2 hgf
  have hp_ceil : lineHeight g f (p 0) ≤ p 1 := by
    have := (hbnd (p 0) ⟨hgp, hpf⟩).2
    rw [isCeilingPoint_iff] at hp
    rwa [hp.2.2]
  have ht_floor : (chainsOf P hM).floorFun t ≤ lineHeight g f t :=
    (hbnd t ⟨ht1, ht2.trans hpf⟩).1
  have hle := lineHeight_le_of_le_at hgp hpf.le ht1.le hp_ceil
  linarith

/-- **Lemma 1 (floor variant, )**: If `g 0 < f 0` and `g` sees `f` in an
`$x$-monotone` polygon `P`, then the ceiling cannot block `g` from seeing any floor point `p` with
`g 0 < p 0 < f 0`. -/
theorem floorBlocker_floor {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {g f p : EuclideanSpace ℝ (Fin 2)}
    (hsees : HalfSees P g f) (hp : IsFloorPoint P hM p) (hgp : g 0 < p 0) (hpf : p 0 < f 0) :
    ¬ BlockedByCeiling P hM g p := by
  intro hblock
  rw [blockedByCeiling_iff] at hblock
  obtain ⟨-, t, ⟨ht1, ht2⟩, hlt⟩ := hblock
  have hgf : g 0 < f 0 := hgp.trans hpf
  have hg : g ∈ polygonRegion P := ((halfSees_iff P g f).mp hsees).1
  have hf : f ∈ polygonRegion P := ((halfSees_iff P g f).mp hsees).2.1
  have hbnd := ((halfSees_iff_region_bounds hM hg hf).mp hsees).2 hgf
  have hp_floor : p 1 ≤ lineHeight g f (p 0) := by
    have := (hbnd (p 0) ⟨hgp, hpf⟩).1
    rw [isFloorPoint_iff] at hp
    rwa [hp.2.2]
  have ht_ceil : lineHeight g f t ≤ (chainsOf P hM).ceilFun t :=
    (hbnd t ⟨ht1, ht2.trans hpf⟩).2
  have hge := lineHeight_ge_of_ge_at hgp hpf.le ht1.le hp_floor
  linarith

/-- **Corollary 2 (ceiling/floor-blocker variant, )**: If the floor blocks `g`
from seeing a ceiling point `p`, then `g` sees no point `q` strictly to the right of `p`. -/
theorem cor_noRight_floor {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {g p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsCeilingPoint P hM p) (hblock : BlockedByFloor P hM g p) :
    ∀ q : EuclideanSpace ℝ (Fin 2), p 0 < q 0 → ¬ HalfSees P g q := by
  intro q hq hsees
  exact floorBlocker_ceiling hM hsees hp ((blockedByFloor_iff P hM g p).mp hblock).1 hq hblock

/-- **Corollary 2 (floor/ceiling-blocker variant, )**: If the ceiling blocks
`g` from seeing a floor point `p`, then `g` sees no point `q` strictly to the right of `p`. -/
theorem cor_noRight_ceiling {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {g p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsFloorPoint P hM p) (hblock : BlockedByCeiling P hM g p) :
    ∀ q : EuclideanSpace ℝ (Fin 2), p 0 < q 0 → ¬ HalfSees P g q := by
  intro q hq hsees
  exact floorBlocker_floor hM hsees hp ((blockedByCeiling_iff P hM g p).mp hblock).1 hq hblock

/-! ### Lemma 3 (`noSeeMiddle`) and Vertical Convexity -/

/-- Monotonicity of floor blocking downwards along a vertical line. -/
theorem blockedByFloor_of_below {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {x y q : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = y 0) (hy : x 1 ≤ y 1) (hblock : BlockedByFloor P hM y q) :
    BlockedByFloor P hM x q := by
  rw [blockedByFloor_iff] at hblock ⊢
  obtain ⟨hlt, t, ⟨ht1, ht2⟩, hfl⟩ := hblock
  refine ⟨by rwa [hx], t, ⟨by rwa [hx], ht2⟩, ?_⟩
  have h1 := lineHeight_eq_convex x q t
  have h2 := lineHeight_eq_convex y q t
  dsimp only at h1 h2
  rw [hx] at h1
  set lam := (t - y 0) / (q 0 - y 0)
  have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hlt)).mpr (sub_lt_sub_right ht2 (y 0))
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hle : lineHeight x q t ≤ lineHeight y q t := by
    rw [h1, h2]
    nlinarith
  exact lt_of_le_of_lt hle hfl

/-- Monotonicity of ceiling blocking upwards along a vertical line. -/
theorem blockedByCeiling_of_above {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {x y q : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = y 0) (hy : y 1 ≤ x 1) (hblock : BlockedByCeiling P hM y q) :
    BlockedByCeiling P hM x q := by
  rw [blockedByCeiling_iff] at hblock ⊢
  obtain ⟨hlt, t, ⟨ht1, ht2⟩, hcl⟩ := hblock
  refine ⟨by rwa [hx], t, ⟨by rwa [hx], ht2⟩, ?_⟩
  have h1 := lineHeight_eq_convex x q t
  have h2 := lineHeight_eq_convex y q t
  dsimp only at h1 h2
  rw [hx] at h1
  set lam := (t - y 0) / (q 0 - y 0)
  have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hlt)).mpr (sub_lt_sub_right ht2 (y 0))
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hle : lineHeight y q t ≤ lineHeight x q t := by
    rw [h1, h2]
    nlinarith
  exact lt_of_lt_of_le hcl hle

/-- **Lemma 3 (floor-blocker variant, )**: If `x` lies strictly below `y` on
the same vertical line, `q` lies strictly to their right, and the floor blocks `y` from `q`, then
`x` does not see `q`. -/
theorem noSeeMiddle_floor {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {x y q : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = y 0) (hy : x 1 < y 1) (_hq : y 0 < q 0) (hblock : BlockedByFloor P hM y q) :
    ¬ HalfSees P x q := by
  intro hsees
  have hxp : x ∈ polygonRegion P := ((halfSees_iff P x q).mp hsees).1
  have hqp : q ∈ polygonRegion P := ((halfSees_iff P x q).mp hsees).2.1
  have hnb := ((halfSees_iff_not_blocked hM hxp hqp).mp hsees).2.1
  exact hnb (blockedByFloor_of_below hM hx hy.le hblock)

/-- **Lemma 3 (ceiling-blocker variant, )**: If `x` lies strictly above `y` on
the same vertical line, `q` lies strictly to their right, and the ceiling blocks `y` from `q`, then
`x` does not see `q`. -/
theorem noSeeMiddle_ceiling {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {x y q : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = y 0) (hy : y 1 < x 1) (_hq : y 0 < q 0) (hblock : BlockedByCeiling P hM y q) :
    ¬ HalfSees P x q := by
  intro hsees
  have hxp : x ∈ polygonRegion P := ((halfSees_iff P x q).mp hsees).1
  have hqp : q ∈ polygonRegion P := ((halfSees_iff P x q).mp hsees).2.1
  have hnb := ((halfSees_iff_not_blocked hM hxp hqp).mp hsees).2.2
  exact hnb (blockedByCeiling_of_above hM hx hy.le hblock)

/-- **Vertical convexity of visibility**: if `g₁` and `g₂` on a vertical line both see `q`, then
every point `g` vertically between `g₁` and `g₂` also sees `q`. -/
theorem halfSees_vertical_between {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {g₁ g g₂ q : EuclideanSpace ℝ (Fin 2)}
    (hx1 : g₁ 0 = g 0) (hx2 : g₂ 0 = g 0) (hy1 : g₁ 1 ≤ g 1) (hy2 : g 1 ≤ g₂ 1)
    (h1 : HalfSees P g₁ q) (h2 : HalfSees P g₂ q) :
    HalfSees P g q := by
  have hg1 := ((halfSees_iff P g₁ q).mp h1).1
  have hg2 := ((halfSees_iff P g₂ q).mp h2).1
  have hq := ((halfSees_iff P g₁ q).mp h1).2.1
  have hle : g 0 ≤ q 0 := hx1 ▸ ((halfSees_iff P g₁ q).mp h1).2.2.1
  have hg : g ∈ polygonRegion P := by
    rw [chainsOf_region P hM, XMonotoneChains.mem_region_iff] at hg1 hg2 ⊢
    rw [hx1] at hg1
    rw [hx2] at hg2
    exact ⟨hg1.1, hg1.2.1, hg1.2.2.1.trans hy1, hy2.trans hg2.2.2.2⟩
  rw [halfSees_iff_not_blocked hM hg hq]
  refine ⟨hle, fun hbf ↦ ?_, fun hbc ↦ ?_⟩
  · exact ((halfSees_iff_not_blocked hM hg1 hq).mp h1).2.1 (blockedByFloor_of_below hM hx1 hy1 hbf)
  · exact ((halfSees_iff_not_blocked hM hg2 hq).mp h2).2.2
      (blockedByCeiling_of_above hM hx2 hy2 hbc)

/-! ### Crossing Lemma and Closedness of Visibility Regions -/

/-- **Crossing Lemma**: if a guard `g` sees two points `b₁, b₂` at or to the right of `q` such that
the line `g b₁` passes at or above `q` and the line `g b₂` passes at or below `q`, then `g` sees
`q`. -/
theorem halfSees_of_above_and_below {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) {g q b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ polygonRegion P) (hgq : g 0 < q 0)
    (hb1x : q 0 ≤ b₁ 0) (hb2x : q 0 ≤ b₂ 0)
    (hsees1 : HalfSees P g b₁) (hsees2 : HalfSees P g b₂)
    (habove : q 1 ≤ lineHeight g b₁ (q 0)) (hbelow : lineHeight g b₂ (q 0) ≤ q 1) :
    HalfSees P g q := by
  have hg := ((halfSees_iff P g b₁).mp hsees1).1
  have hb1 := ((halfSees_iff P g b₁).mp hsees1).2.1
  have hb2 := ((halfSees_iff P g b₂).mp hsees2).2.1
  have hbnd1 := ((halfSees_iff_region_bounds hM hg hb1).mp hsees1).2 (lt_of_lt_of_le hgq hb1x)
  have hbnd2 := ((halfSees_iff_region_bounds hM hg hb2).mp hsees2).2 (lt_of_lt_of_le hgq hb2x)
  rw [halfSees_iff_region_bounds hM hg hq]
  refine ⟨hgq.le, fun _ t ⟨ht1, ht2⟩ ↦ ⟨?_, ?_⟩⟩
  · have h1 := (hbnd2 t ⟨ht1, lt_of_lt_of_le ht2 hb2x⟩).1
    have h2 := lineHeight_le_of_le_at hgq hb2x ht1.le hbelow
    exact h1.trans h2
  · have h1 := (hbnd1 t ⟨ht1, lt_of_lt_of_le ht2 hb1x⟩).2
    have h2 := lineHeight_ge_of_ge_at hgq hb1x ht1.le habove
    exact h2.trans h1

/-- The set of points seen by a fixed guard `g` in an `$x$-monotone` polygon `P` is closed. -/
theorem isClosed_halfSees_right {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) (g : EuclideanSpace ℝ (Fin 2)) :
    IsClosed {q : EuclideanSpace ℝ (Fin 2) | HalfSees P g q} := by
  by_cases hg : g ∈ polygonRegion P
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro q hq
    simp only [mem_compl_iff, mem_ofPred_eq] at hq
    by_cases hqr : q ∈ polygonRegion P
    · by_cases hgx : g 0 ≤ q 0
      · rw [halfSees_iff_region_bounds hM hg hqr] at hq
        push Not at hq
        obtain ⟨hgq, t, ⟨ht1, ht2⟩, hbad⟩ := hq hgx
        have hcont_lh : ContinuousAt (fun r : EuclideanSpace ℝ (Fin 2) ↦ lineHeight g r t) q := by
          simp only [lineHeight_eq]
          have hne : q 0 - g 0 ≠ 0 := sub_ne_zero.mpr hgq.ne'
          have h0 : ContinuousAt (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 0) q :=
            (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt
          have h1 : ContinuousAt (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 1) q :=
            (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt
          fun_prop (disch := exact hne)
        have hopen_x : {r : EuclideanSpace ℝ (Fin 2) | t < r 0} ∈ 𝓝 q :=
          (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).mem_nhds ht2
        have hopen_y : {r : EuclideanSpace ℝ (Fin 2) |
            lineHeight g r t < (chainsOf P hM).floorFun t ∨
            (chainsOf P hM).ceilFun t < lineHeight g r t} ∈ 𝓝 q := by
          by_cases hfl : (chainsOf P hM).floorFun t ≤ lineHeight g q t
          · have hcl : (chainsOf P hM).ceilFun t < lineHeight g q t := hbad hfl
            filter_upwards [hcont_lh.eventually (Ioi_mem_nhds hcl)] with r hr
            exact .inr hr
          · have hfl' : lineHeight g q t < (chainsOf P hM).floorFun t := lt_of_not_ge hfl
            filter_upwards [hcont_lh.eventually (Iio_mem_nhds hfl')] with r hr
            exact .inl hr
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hopen_x hopen_y)
        refine ⟨ε, hε, fun r hr hsees ↦ ?_⟩
        obtain ⟨hrx, hry⟩ := hball hr
        have hrr := ((halfSees_iff P g r).mp hsees).2.1
        have hbnd := ((halfSees_iff_region_bounds hM hg hrr).mp hsees).2 (ht1.trans hrx) t
          ⟨ht1, hrx⟩
        rcases hry with hlt | hlt <;> linarith [hbnd.1, hbnd.2]
      · have hopen : IsOpen {r : EuclideanSpace ℝ (Fin 2) | r 0 < g 0} :=
          isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen q (lt_of_not_ge hgx)
        refine ⟨ε, hε, fun r hr hsees ↦ ?_⟩
        have hle := ((halfSees_iff P g r).mp hsees).2.2.1
        have hlt : r 0 < g 0 := hball hr
        linarith
    · have hclosed : IsClosed (polygonRegion P) := by
        rw [chainsOf_region P hM]
        exact (chainsOf P hM).isClosed_region
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl q hqr
      refine ⟨ε, hε, fun r hr hsees ↦ hball hr ((halfSees_iff P g r).mp hsees).2.1⟩
  · have hempty : {q : EuclideanSpace ℝ (Fin 2) | HalfSees P g q} = ∅ := by
      ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hs; exact hg ((halfSees_iff P g q).mp hs).1
    rw [hempty]
    exact isClosed_empty

/-- The set of points seen by a finite guard set `S` is closed. -/
theorem isClosed_seenBy_finset {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    (hM : IsXMonotone P) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsClosed {q : EuclideanSpace ℝ (Fin 2) | ∃ g ∈ S, HalfSees P g q} := by
  have heq : {q : EuclideanSpace ℝ (Fin 2) | ∃ g ∈ S, HalfSees P g q} =
      ⋃ g ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), {q | HalfSees P g q} := by
    ext q; simp
  rw [heq]
  exact S.finite_toSet.isClosed_biUnion fun g _ ↦ isClosed_halfSees_right hM g

/-! ### Exact Vertical-Line Visibility Bounds `[visLowerBound, visUpperBound]` -/

/-- Height at `x = xp` of the line passing through `q` and `w` (for `w.1 ≠ q.1`). -/
@[expose] noncomputable def rayHeightAt (xp : ℝ) (q w : ℝ × ℝ) : ℝ :=
  q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1))

theorem rayHeightAt_eq (xp : ℝ) (q w : ℝ × ℝ) :
    rayHeightAt xp q w = q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1)) := rfl

theorem rayHeightAt_le_iff {xp y : ℝ} {q w : ℝ × ℝ} (hxw : xp < w.1) (hwq : w.1 < q.1) :
    rayHeightAt xp q w ≤ y ↔ w.2 ≤ lineHeight (mkPlane xp y) (mkPlane q.1 q.2) w.1 := by
  have h1 : 0 < q.1 - w.1 := sub_pos.mpr hwq
  have h2 : 0 < q.1 - xp := sub_pos.mpr (hxw.trans hwq)
  simp only [rayHeightAt_eq, lineHeight_eq, mkPlane_zero, mkPlane_one]
  constructor
  · intro h
    have hmul : (q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1))) * (q.1 - w.1) ≤
        y * (q.1 - w.1) := mul_le_mul_of_nonneg_right h h1.le
    have hsimp : (q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1))) * (q.1 - w.1) =
        q.2 * (q.1 - w.1) - (q.2 - w.2) * (q.1 - xp) := by
      field_simp
    rw [hsimp] at hmul
    have hnum : w.2 * (q.1 - xp) ≤ y * (q.1 - xp) + (q.2 - y) * (w.1 - xp) := by linarith
    have hdiv := (le_div_iff₀ h2).mpr hnum
    have hrhs : (y * (q.1 - xp) + (q.2 - y) * (w.1 - xp)) / (q.1 - xp) =
        y + (q.2 - y) * ((w.1 - xp) / (q.1 - xp)) := by
      field_simp
    linarith
  · intro h
    have hmul : w.2 * (q.1 - xp) ≤ (y + (q.2 - y) * ((w.1 - xp) / (q.1 - xp))) * (q.1 - xp) :=
      mul_le_mul_of_nonneg_right h h2.le
    have hsimp : (y + (q.2 - y) * ((w.1 - xp) / (q.1 - xp))) * (q.1 - xp) =
        y * (q.1 - xp) + (q.2 - y) * (w.1 - xp) := by
      field_simp
    rw [hsimp] at hmul
    have hnum : q.2 * (q.1 - w.1) - (q.2 - w.2) * (q.1 - xp) ≤ y * (q.1 - w.1) := by linarith
    have hdiv := (div_le_iff₀ h1).mpr hnum
    have hlhs : (q.2 * (q.1 - w.1) - (q.2 - w.2) * (q.1 - xp)) / (q.1 - w.1) =
        q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1)) := by
      field_simp
    linarith

theorem le_rayHeightAt_iff {xp y : ℝ} {q w : ℝ × ℝ} (hxw : xp < w.1) (hwq : w.1 < q.1) :
    y ≤ rayHeightAt xp q w ↔ lineHeight (mkPlane xp y) (mkPlane q.1 q.2) w.1 ≤ w.2 := by
  have h1 : 0 < q.1 - w.1 := sub_pos.mpr hwq
  have h2 : 0 < q.1 - xp := sub_pos.mpr (hxw.trans hwq)
  simp only [rayHeightAt_eq, lineHeight_eq, mkPlane_zero, mkPlane_one]
  constructor
  · intro h
    have hmul : y * (q.1 - w.1) ≤
        (q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1))) * (q.1 - w.1) :=
      mul_le_mul_of_nonneg_right h h1.le
    have hsimp : (q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1))) * (q.1 - w.1) =
        q.2 * (q.1 - w.1) - (q.2 - w.2) * (q.1 - xp) := by
      field_simp
    rw [hsimp] at hmul
    have hnum : y * (q.1 - xp) + (q.2 - y) * (w.1 - xp) ≤ w.2 * (q.1 - xp) := by linarith
    have hdiv := (div_le_iff₀ h2).mpr hnum
    have hlhs : (y * (q.1 - xp) + (q.2 - y) * (w.1 - xp)) / (q.1 - xp) =
        y + (q.2 - y) * ((w.1 - xp) / (q.1 - xp)) := by
      field_simp
    linarith
  · intro h
    have hmul : (y + (q.2 - y) * ((w.1 - xp) / (q.1 - xp))) * (q.1 - xp) ≤ w.2 * (q.1 - xp) :=
      mul_le_mul_of_nonneg_right h h2.le
    have hsimp : (y + (q.2 - y) * ((w.1 - xp) / (q.1 - xp))) * (q.1 - xp) =
        y * (q.1 - xp) + (q.2 - y) * (w.1 - xp) := by
      field_simp
    rw [hsimp] at hmul
    have hnum : y * (q.1 - w.1) ≤ q.2 * (q.1 - w.1) - (q.2 - w.2) * (q.1 - xp) := by linarith
    have hdiv := (le_div_iff₀ h1).mpr hnum
    have hrhs : (q.2 * (q.1 - w.1) - (q.2 - w.2) * (q.1 - xp)) / (q.1 - w.1) =
        q.2 - (q.2 - w.2) * ((q.1 - xp) / (q.1 - w.1)) := by
      field_simp
    linarith

/-- Lower `y`-bound on vertical line `x = xp` for a guard `(xp, y)` to clear the floor and see
`q`. -/
@[expose] noncomputable def visLowerBound (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) : ℝ :=
  C.floor.foldl
    (fun acc v ↦ if xp < v.1 ∧ v.1 < q.1 then max acc (rayHeightAt xp q v) else acc)
    (C.floorFun xp)

/-- Upper `y`-bound on vertical line `x = xp` for a guard `(xp, y)` to stay below the ceiling and
see `q`. -/
@[expose] noncomputable def visUpperBound (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) : ℝ :=
  C.ceil.foldl
    (fun acc u ↦ if xp < u.1 ∧ u.1 < q.1 then min acc (rayHeightAt xp q u) else acc)
    (C.ceilFun xp)

theorem visLowerBound_eq (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    visLowerBound C xp q =
      C.floor.foldl
        (fun acc v ↦ if xp < v.1 ∧ v.1 < q.1 then max acc (rayHeightAt xp q v) else acc)
        (C.floorFun xp) := rfl

theorem visUpperBound_eq (C : XMonotoneChains) (xp : ℝ) (q : ℝ × ℝ) :
    visUpperBound C xp q =
      C.ceil.foldl
        (fun acc u ↦ if xp < u.1 ∧ u.1 < q.1 then min acc (rayHeightAt xp q u) else acc)
        (C.ceilFun xp) := rfl

private theorem foldl_max_le_iff {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (init y : ℝ) :
    l.foldl (fun acc a ↦ if P a then max acc (f a) else acc) init ≤ y ↔
      init ≤ y ∧ ∀ a ∈ l, P a → f a ≤ y := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, max_le_iff, true_implies]
      tauto
    · simp only [ha, ↓reduceIte, false_implies, true_and]

private theorem le_foldl_min_iff {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (init y : ℝ) :
    y ≤ l.foldl (fun acc a ↦ if P a then min acc (f a) else acc) init ↔
      y ≤ init ∧ ∀ a ∈ l, P a → y ≤ f a := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, le_min_iff, true_implies]
      tauto
    · simp only [ha, ↓reduceIte, false_implies, true_and]

theorem visLowerBound_le_iff (C : XMonotoneChains) (xp y : ℝ) (q : ℝ × ℝ) :
    visLowerBound C xp q ≤ y ↔
      C.floorFun xp ≤ y ∧ ∀ v ∈ C.floor, xp < v.1 → v.1 < q.1 → rayHeightAt xp q v ≤ y := by
  classical
  simpa [visLowerBound] using foldl_max_le_iff C.floor (fun v ↦ xp < v.1 ∧ v.1 < q.1)
    (rayHeightAt xp q) (C.floorFun xp) y

theorem le_visUpperBound_iff (C : XMonotoneChains) (xp y : ℝ) (q : ℝ × ℝ) :
    y ≤ visUpperBound C xp q ↔
      y ≤ C.ceilFun xp ∧ ∀ u ∈ C.ceil, xp < u.1 → u.1 < q.1 → y ≤ rayHeightAt xp q u := by
  classical
  simpa [visUpperBound] using le_foldl_min_iff C.ceil (fun u ↦ xp < u.1 ∧ u.1 < q.1)
    (rayHeightAt xp q) (C.ceilFun xp) y

/-- Exact vertical-line visibility interval: for `xp ∈ [C.xL, C.xR]` and `q ∈ C.region` with
`xp < q.1`, a point `(xp, y)` sees `q` iff `visLowerBound C xp q ≤ y ≤ visUpperBound C xp q`. -/
theorem halfSees_vertical_interval_iff (C : XMonotoneChains) {xp y : ℝ}
    (hxp1 : C.xL ≤ xp) (hxp2 : xp ≤ C.xR) {q : ℝ × ℝ}
    (hq : mkPlane q.1 q.2 ∈ C.region) (hlt : xp < q.1) :
    HalfSees C.toSimplePolygon (mkPlane xp y) (mkPlane q.1 q.2) ↔
      visLowerBound C xp q ≤ y ∧ y ≤ visUpperBound C xp q := by
  rw [visLowerBound_le_iff, le_visUpperBound_iff]
  constructor
  · intro hsees
    have hp : mkPlane xp y ∈ C.region := by
      rw [← C.polygonRegion_toSimplePolygon]
      exact ((halfSees_iff _ _ _).mp hsees).1
    have hv := (halfSees_iff_vertices C hp hq (by simpa using hlt)).mp hsees
    rw [C.mem_region_iff] at hp
    refine ⟨⟨by simpa using hp.2.2.1, fun v hvf h1 h2 ↦ ?_⟩,
      ⟨by simpa using hp.2.2.2, fun u huc h1 h2 ↦ ?_⟩⟩
    · exact (rayHeightAt_le_iff h1 h2).mpr (hv.1 v hvf (by simpa using h1) (by simpa using h2))
    · exact (le_rayHeightAt_iff h1 h2).mpr (hv.2 u huc (by simpa using h1) (by simpa using h2))
  · rintro ⟨⟨hfl, hfv⟩, ⟨hcl, hcv⟩⟩
    have hp : mkPlane xp y ∈ C.region :=
      C.mem_region_iff.mpr ⟨by simpa using hxp1, by simpa using hxp2,
        by simpa using hfl, by simpa using hcl⟩
    refine (halfSees_iff_vertices C hp hq (by simpa using hlt)).mpr ⟨?_, ?_⟩
    · intro v hvf h1 h2
      simp only [mkPlane_zero] at h1 h2
      exact (rayHeightAt_le_iff h1 h2).mp (hfv v hvf h1 h2)
    · intro u huc h1 h2
      simp only [mkPlane_zero] at h1 h2
      exact (le_rayHeightAt_iff h1 h2).mp (hcv u huc h1 h2)

/-- The ray projection `x ↦ rayHeightAt xp (x, m * x + c) w` along a line of slope `m` is an
affine function of `1 / (x - w.1)`, hence monotone on `{x | w.1 < x}`. -/
theorem rayHeightAt_on_line_eq (xp m c : ℝ) (w : ℝ × ℝ) {x : ℝ} (hx : w.1 < x) :
    rayHeightAt xp (x, m * x + c) w =
      (m * xp + c) + (w.2 - (m * w.1 + c)) * ((w.1 - xp) / (x - w.1) + 1) := by
  have hne : x - w.1 ≠ 0 := (sub_pos.mpr hx).ne'
  dsimp only [rayHeightAt]
  field_simp
  ring

theorem rayHeightAt_on_line_monotone_or_antitone (xp m c : ℝ) (w : ℝ × ℝ) (hxw : xp < w.1) :
    (∀ x₁ x₂, w.1 < x₁ → x₁ ≤ x₂ →
      rayHeightAt xp (x₁, m * x₁ + c) w ≤ rayHeightAt xp (x₂, m * x₂ + c) w) ∨
    (∀ x₁ x₂, w.1 < x₁ → x₁ ≤ x₂ →
      rayHeightAt xp (x₂, m * x₂ + c) w ≤ rayHeightAt xp (x₁, m * x₁ + c) w) := by
  have hpos : 0 < w.1 - xp := sub_pos.mpr hxw
  rcases le_total (w.2 - (m * w.1 + c)) 0 with hneg | hnn
  · left
    intro x₁ x₂ h1 h12
    rw [rayHeightAt_on_line_eq xp m c w h1, rayHeightAt_on_line_eq xp m c w (lt_of_lt_of_le h1 h12)]
    have hdiv : (w.1 - xp) / (x₂ - w.1) ≤ (w.1 - xp) / (x₁ - w.1) :=
      div_le_div_of_nonneg_left hpos.le (sub_pos.mpr h1) (sub_le_sub_right h12 w.1)
    nlinarith
  · right
    intro x₁ x₂ h1 h12
    rw [rayHeightAt_on_line_eq xp m c w h1, rayHeightAt_on_line_eq xp m c w (lt_of_lt_of_le h1 h12)]
    have hdiv : (w.1 - xp) / (x₂ - w.1) ≤ (w.1 - xp) / (x₁ - w.1) :=
      div_le_div_of_nonneg_left hpos.le (sub_pos.mpr h1) (sub_le_sub_right h12 w.1)
    nlinarith

end Papers.arxiv_2204_13143
