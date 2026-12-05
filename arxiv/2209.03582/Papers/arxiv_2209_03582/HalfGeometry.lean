module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Daniel Nieves Roldán,
   "On the relationship between Lozi maps and max-type difference equations", arXiv:2209.03582
   (v1), https://arxiv.org/abs/2209.03582, DOI: https://doi.org/10.1080/10236198.2022.2120393.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2209_03582.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Combination
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Geometry and Neighborhoods for the Boundary Lozi Map ($a = 1/2$)

Formalization of the first half of Subsection 4.1 (Lemmas 4–11 and Proposition 5) of Antonio
Linero Bas and Daniel Nieves Roldán, *On the relationship between Lozi maps and max-type
difference equations* (`arXiv:2209.03582v1`).

## Main declarations

- `loziHalfMap_isFixedPt_iff`, `loziHalfMap_isPeriodicPt_two_iff`,
  `loziHalfMap_minimalPeriod_two_iff`: fixed points and 2-periodic orbits of `loziHalfMap`.
- `loziHalfUpperAffine`, `loziHalfLowerAffine`, `loziHalfUpperAffine_iterate`: half-plane affine
  equivalences and closed-form iterates of the upper branch.
- `loziHalfMap_mapsTo_lowerTri`, `loziHalfMap_mapsTo_upperTri`,
  `loziHalfMap_mapsTo_gridSquare_zero`, `prop_triangles_asymptoticallyTwoPeriodic`,
  `loziHalfMap_iterate_zero`, `loziHalfMap_zero_asymptoticallyTwoPeriodic`: triangle invariance,
  asymptotic 2-periodicity on $\Delta_\ell \cup \Delta_u$, and the orbit of $(0, 0)$.
- `gridSquareVertices`, `gridSquare_eq_convexHull`, `loziHalfMap_image_gridSquare_eq_convexHull`,
  `volume_loziHalfMap_image_of_subset_upper`, `volume_loziHalfMap_image_of_subset_lower`,
  `volume_loziHalfMap_image_gridSquare`: convex-hull preservation and area halving.
- `segZero`, `segTwo`, `nbhdQ1`–`nbhdQ3`, `nbhdW1`–`nbhdW3`, `lemma_S1`, `lemma_S2`,
  `lemma_S3_a1`–`lemma_S3_b3`, `lemma_S3`: segment entry into $C_{0,0}$ and corner neighborhoods.
-/

namespace Papers.arxiv_2209_03582

open Filter Function MeasureTheory Set Topology

public section

/-! ### Equilibria and 2-periodic orbits -/

/-- The unique fixed point of `loziHalfMap` is `(1, 1)`. -/
theorem loziHalfMap_isFixedPt_iff {p : ℝ × ℝ} :
    IsFixedPt loziHalfMap p ↔ p = (1, 1) := by
  rcases p with ⟨x, y⟩
  simp only [IsFixedPt, loziHalfMap_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hy] at h; linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- A point `(x, y)` has period dividing `2` under `loziHalfMap` if and only if
`0 ≤ x, y ≤ 2` and `x + y = 2`. -/
theorem loziHalfMap_isPeriodicPt_two_iff {p : ℝ × ℝ} :
    IsPeriodicPt loziHalfMap 2 p ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ p.1 + p.2 = 2 := by
  rcases p with ⟨x, y⟩
  simp only [IsPeriodicPt, IsFixedPt, iterate_succ_apply', iterate_zero_apply, loziHalfMap_apply,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    have hdiff : x - y = |x| - |y| := by linarith
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · simp only [abs_of_nonneg hx, abs_of_nonneg hy] at h1 h2
      exact ⟨hx, by linarith, hy, by linarith, by linarith⟩
    · simp only [abs_of_nonneg hx, abs_of_nonpos hy] at h1 h2 hdiff
      exact ⟨hx, by linarith, by linarith, by linarith, by linarith⟩
    · simp only [abs_of_nonpos hx, abs_of_nonneg hy] at h1 h2 hdiff
      exact ⟨by linarith, by linarith, hy, by linarith, by linarith⟩
    · simp only [abs_of_nonpos hx, abs_of_nonpos hy] at h1 h2 hdiff; linarith
  · rintro ⟨hx0, _, hy0, _, hsum⟩
    rw [abs_of_nonneg hy0, show 1 - 1 / 2 * y + 1 / 2 * x = x by linarith, abs_of_nonneg hx0]
    exact ⟨rfl, by linarith⟩

/-- On the 2-periodic segment `x + y = 2` (`0 ≤ x, y ≤ 2`), `loziHalfMap` swaps coordinates. -/
theorem loziHalfMap_eq_swap_of_isPeriodicPt_two {p : ℝ × ℝ}
    (hp : IsPeriodicPt loziHalfMap 2 p) : loziHalfMap p = (p.2, p.1) := by
  rcases p with ⟨x, y⟩
  rcases loziHalfMap_isPeriodicPt_two_iff.mp hp with ⟨_, _, hy0, _, hsum⟩
  rw [loziHalfMap_apply, abs_of_nonneg hy0]; exact Prod.ext rfl (by linarith)

/-- A point `(x, y)` has minimal period `2` under `loziHalfMap` if and only if
`0 ≤ x, y ≤ 2`, `x + y = 2`, and `x ≠ y`. -/
theorem loziHalfMap_minimalPeriod_two_iff {p : ℝ × ℝ} :
    minimalPeriod loziHalfMap p = 2 ↔
      0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ p.1 + p.2 = 2 ∧ p.1 ≠ p.2 := by
  constructor
  · intro hmin
    have hc := loziHalfMap_isPeriodicPt_two_iff.mp
      (hmin ▸ isPeriodicPt_minimalPeriod loziHalfMap p)
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, fun heq ↦ ?_⟩
    have hfix : IsFixedPt loziHalfMap p :=
      loziHalfMap_isFixedPt_iff.mpr (Prod.ext (by linarith) (by linarith))
    have h1 : minimalPeriod loziHalfMap p = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    omega
  · rintro ⟨hx0, hx2, hy0, hy2, hsum, hne⟩
    have hper : IsPeriodicPt loziHalfMap 2 p :=
      loziHalfMap_isPeriodicPt_two_iff.mpr ⟨hx0, hx2, hy0, hy2, hsum⟩
    have hpos : 0 < minimalPeriod loziHalfMap p := hper.minimalPeriod_pos (by decide)
    have hle : minimalPeriod loziHalfMap p ≤ 2 := Nat.le_of_dvd (by decide) hper.minimalPeriod_dvd
    have hne1 : minimalPeriod loziHalfMap p ≠ 1 := fun h1 ↦ by
      have hp11 := loziHalfMap_isFixedPt_iff.mp (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
      exact hne (by simp [hp11])
    omega

/-! ### Half-plane affine equivalences and closed-form iterates -/

/-- Affine equivalence representing `loziHalfMap` on the closed upper half-plane $H_u$:
`(x, y) ↦ (y, 1 - (1 / 2) * y + (1 / 2) * x)`. -/
noncomputable def loziHalfUpperAffine : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := (p.2, 1 - 1 / 2 * p.2 + 1 / 2 * p.1)
  invFun q := (2 * q.2 + q.1 - 2, q.1)
  left_inv p := Prod.ext (by ring) rfl
  right_inv q := Prod.ext rfl (by ring)
  linear :=
    { toFun := fun p ↦ (p.2, -(1 / 2) * p.2 + 1 / 2 * p.1)
      invFun := fun q ↦ (2 * q.2 + q.1, q.1)
      left_inv := fun p ↦ Prod.ext (by ring) rfl
      right_inv := fun q ↦ Prod.ext rfl (by ring)
      map_add' := fun p q ↦ Prod.ext rfl (by simp; ring)
      map_smul' := fun c p ↦ Prod.ext rfl (by simp; ring) }
  map_vadd' p v := Prod.ext rfl (by simp; ring)

/-- Affine equivalence representing `loziHalfMap` on the closed lower half-plane $H_\ell$:
`(x, y) ↦ (y, 1 + (1 / 2) * y + (1 / 2) * x)`. -/
noncomputable def loziHalfLowerAffine : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := (p.2, 1 + 1 / 2 * p.2 + 1 / 2 * p.1)
  invFun q := (2 * q.2 - q.1 - 2, q.1)
  left_inv p := Prod.ext (by ring) rfl
  right_inv q := Prod.ext rfl (by ring)
  linear :=
    { toFun := fun p ↦ (p.2, 1 / 2 * p.2 + 1 / 2 * p.1)
      invFun := fun q ↦ (2 * q.2 - q.1, q.1)
      left_inv := fun p ↦ Prod.ext (by ring) rfl
      right_inv := fun q ↦ Prod.ext rfl (by ring)
      map_add' := fun p q ↦ Prod.ext rfl (by simp; ring)
      map_smul' := fun c p ↦ Prod.ext rfl (by simp; ring) }
  map_vadd' p v := Prod.ext rfl (by simp; ring)

@[simp] theorem loziHalfUpperAffine_apply (x y : ℝ) :
    loziHalfUpperAffine (x, y) = (y, 1 - 1 / 2 * y + 1 / 2 * x) := by rfl
@[simp] theorem loziHalfUpperAffine_symm_apply (x y : ℝ) :
    loziHalfUpperAffine.symm (x, y) = (2 * y + x - 2, x) := by rfl
@[simp] theorem loziHalfUpperAffine_linear_apply (x y : ℝ) :
    loziHalfUpperAffine.linear (x, y) = (y, -(1 / 2) * y + 1 / 2 * x) := by rfl
@[simp] theorem loziHalfLowerAffine_apply (x y : ℝ) :
    loziHalfLowerAffine (x, y) = (y, 1 + 1 / 2 * y + 1 / 2 * x) := by rfl
@[simp] theorem loziHalfLowerAffine_symm_apply (x y : ℝ) :
    loziHalfLowerAffine.symm (x, y) = (2 * y - x - 2, x) := by rfl
@[simp] theorem loziHalfLowerAffine_linear_apply (x y : ℝ) :
    loziHalfLowerAffine.linear (x, y) = (y, 1 / 2 * y + 1 / 2 * x) := by rfl

/-- On the upper half-plane $H_u$, `loziHalfMap` agrees with `loziHalfUpperAffine`. -/
theorem loziHalfMap_eq_upperAffine {p : ℝ × ℝ} (hp : p ∈ upperHalfPlane) :
    loziHalfMap p = loziHalfUpperAffine p := by
  rcases p with ⟨x, y⟩; rw [mem_upperHalfPlane_iff] at hp
  rw [loziHalfMap_apply, loziHalfUpperAffine_apply, abs_of_nonneg hp]

/-- On the lower half-plane $H_\ell$, `loziHalfMap` agrees with `loziHalfLowerAffine`. -/
theorem loziHalfMap_eq_lowerAffine {p : ℝ × ℝ} (hp : p ∈ lowerHalfPlane) :
    loziHalfMap p = loziHalfLowerAffine p := by
  rcases p with ⟨x, y⟩; rw [mem_lowerHalfPlane_iff] at hp
  rw [loziHalfMap_apply, loziHalfLowerAffine_apply, abs_of_nonpos hp]
  exact Prod.ext rfl (by ring)

/-- If the first `n` iterates of `p` under `loziHalfMap` remain in the upper half-plane, then the
`n`-th iterate agrees with that of `loziHalfUpperAffine`. -/
theorem loziHalfMap_iterate_eq_upperAffine {p : ℝ × ℝ} {n : ℕ}
    (h : ∀ k < n, loziHalfMap^[k] p ∈ upperHalfPlane) :
    loziHalfMap^[n] p = loziHalfUpperAffine^[n] p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply',
      loziHalfMap_eq_upperAffine (h k (Nat.lt_succ_self k)),
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

/-- Exact closed-form expression for all iterates of `loziHalfUpperAffine` on $\mathbb{R}^2$. -/
theorem loziHalfUpperAffine_iterate (x y : ℝ) (n : ℕ) :
    loziHalfUpperAffine^[n] (x, y) =
      (1 + (-1 : ℝ) ^ n * (x - 2 * y + 1) / 3 + 2 * (1 / 2 : ℝ) ^ n * (x + y - 2) / 3,
       1 - (-1 : ℝ) ^ n * (x - 2 * y + 1) / 3 + (1 / 2 : ℝ) ^ n * (x + y - 2) / 3) := by
  induction n with
  | zero =>
    simp only [iterate_zero_apply, pow_zero, one_mul, mul_one]
    exact Prod.ext (by ring) (by ring)
  | succ k ih =>
    rw [iterate_succ_apply', ih, loziHalfUpperAffine_apply]
    exact Prod.ext (by ring) (by ring)

/-! ### Invariant triangles, convergence on $\Delta_\ell \cup \Delta_u$, and `(0, 0)` -/

/-- The lower triangle $\Delta_\ell$ is forward-invariant under `loziHalfMap`. -/
theorem loziHalfMap_mapsTo_lowerTri : MapsTo loziHalfMap lowerTri lowerTri := by
  rintro ⟨x, y⟩ hp; rw [mem_lowerTri_iff] at hp ⊢
  rcases hp with ⟨hx0, hx2, hy0, hy2, hsum⟩
  rw [loziHalfMap_apply, abs_of_nonneg hy0]
  exact ⟨hy0, hy2, by linarith, by linarith, by linarith⟩

/-- The upper triangle $\Delta_u$ is forward-invariant under `loziHalfMap`. -/
theorem loziHalfMap_mapsTo_upperTri : MapsTo loziHalfMap upperTri upperTri := by
  rintro ⟨x, y⟩ hp; rw [mem_upperTri_iff] at hp ⊢
  rcases hp with ⟨hx0, hx2, hy0, hy2, hsum⟩
  rw [loziHalfMap_apply, abs_of_nonneg hy0]
  exact ⟨hy0, hy2, by linarith, by linarith, by linarith⟩

/-- The fundamental square $C_{0,0}$ is forward-invariant under `loziHalfMap`. -/
theorem loziHalfMap_mapsTo_gridSquare_zero :
    MapsTo loziHalfMap (gridSquare 0 0) (gridSquare 0 0) := by
  rw [← lowerTri_union_upperTri]
  exact loziHalfMap_mapsTo_lowerTri.union_union loziHalfMap_mapsTo_upperTri

/-- Every point of $\Delta_\ell \cup \Delta_u$ is asymptotically 2-periodic under `loziHalfMap`
to the explicit limit point `((x - 2y + 4) / 3, (-x + 2y + 2) / 3)`. -/
theorem prop_triangles_asymptoticallyTwoPeriodic {p : ℝ × ℝ} (hp : p ∈ lowerTri ∪ upperTri) :
    IsAsymptoticallyTwoPeriodic loziHalfMap p
      ((p.1 - 2 * p.2 + 4) / 3, (-p.1 + 2 * p.2 + 2) / 3) := by
  have hp0 : p ∈ gridSquare 0 0 := by rwa [← lowerTri_union_upperTri]
  have hiter : ∀ k : ℕ, loziHalfMap^[k] p = loziHalfUpperAffine^[k] p := fun k ↦
    loziHalfMap_iterate_eq_upperAffine fun j _ ↦
      gridSquare_subset_upperHalfPlane le_rfl (loziHalfMap_mapsTo_gridSquare_zero.iterate j hp0)
  rcases p with ⟨x, y⟩
  have hbox : 0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ 2 := by simpa [mem_gridSquare_iff] using hp0
  let q : ℝ × ℝ := ((x - 2 * y + 4) / 3, (-x + 2 * y + 2) / 3)
  have hqper : IsPeriodicPt loziHalfMap 2 q := by
    rw [loziHalfMap_isPeriodicPt_two_iff]; dsimp only [q]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : ∀ {g : ℕ → ℕ}, Tendsto g atTop atTop → ∀ (a b c : ℝ),
      Tendsto (fun n ↦ (a + 2 * (1 / 2 : ℝ) ^ (g n) * c / 3, b + (1 / 2 : ℝ) ^ (g n) * c / 3))
        atTop (𝓝 (a, b)) := fun {g} hg a b c ↦ by
    have h0 : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ (g n)) atTop (𝓝 0) := hhalf.comp hg
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := a)).add (((h0.const_mul 2).mul_const c).div_const 3)
    · simpa using (tendsto_const_nhds (x := b)).add ((h0.mul_const c).div_const 3)
  rw [isAsymptoticallyTwoPeriodic_iff]
  refine ⟨hqper, ?_, ?_⟩
  · have hfn : (fun n : ℕ ↦ loziHalfMap^[2 * n] (x, y)) = fun n ↦
        (q.1 + 2 * (1 / 2 : ℝ) ^ (2 * n) * (x + y - 2) / 3,
         q.2 + (1 / 2 : ℝ) ^ (2 * n) * (x + y - 2) / 3) := by
      funext n; rw [hiter (2 * n), loziHalfUpperAffine_iterate]
      have h1 : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
      exact Prod.ext (by simp only [h1, q]; ring) (by simp only [h1, q]; ring)
    rw [hfn]; exact hlim (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2 * n by omega) tendsto_id) _ _ _
  · change Tendsto (fun n ↦ loziHalfMap^[2 * n + 1] (x, y)) atTop (𝓝 (loziHalfMap q))
    rw [loziHalfMap_eq_swap_of_isPeriodicPt_two hqper]
    have hfn : (fun n : ℕ ↦ loziHalfMap^[2 * n + 1] (x, y)) = fun n ↦
        (q.2 + 2 * (1 / 2 : ℝ) ^ (2 * n + 1) * (x + y - 2) / 3,
         q.1 + (1 / 2 : ℝ) ^ (2 * n + 1) * (x + y - 2) / 3) := by
      funext n; rw [hiter (2 * n + 1), loziHalfUpperAffine_iterate]
      have h1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
      exact Prod.ext (by simp only [h1, q]; ring) (by simp only [h1, q]; ring)
    rw [hfn]
    exact hlim (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2 * n + 1 by omega) tendsto_id) _ _ _

/-- Existential form of asymptotic 2-periodicity on $\Delta_\ell \cup \Delta_u$, locating the
limit point in $C_{0,0}$ on the diagonal `x + y = 2`. -/
theorem prop_triangles_asymptoticallyTwoPeriodic_exists {p : ℝ × ℝ}
    (hp : p ∈ lowerTri ∪ upperTri) :
    ∃ q, q ∈ gridSquare 0 0 ∧ q.1 + q.2 = 2 ∧
      IsPeriodicPt loziHalfMap 2 q ∧ IsAsymptoticallyTwoPeriodic loziHalfMap p q := by
  have hasymp := prop_triangles_asymptoticallyTwoPeriodic hp
  have hper := (isAsymptoticallyTwoPeriodic_iff.mp hasymp).1
  have hc := loziHalfMap_isPeriodicPt_two_iff.mp hper
  exact ⟨_, by simpa [mem_gridSquare_iff] using ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩,
    hc.2.2.2.2, hper, hasymp⟩

/-- Exact closed form of the orbit of `(0, 0)` under `loziHalfMap`. -/
theorem loziHalfMap_iterate_zero (n : ℕ) :
    loziHalfMap^[n] (0, 0) =
      (1 / 3 * (-1 : ℝ) ^ n - 4 / 3 * (1 / 2 : ℝ) ^ n + 1,
       1 / 3 * (-1 : ℝ) ^ (n + 1) - 4 / 3 * (1 / 2 : ℝ) ^ (n + 1) + 1) := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ gridSquare 0 0 := by simp [mem_gridSquare_iff]
  have hiter := loziHalfMap_iterate_eq_upperAffine (p := (0, 0)) (n := n) fun k _ ↦
    gridSquare_subset_upperHalfPlane le_rfl (loziHalfMap_mapsTo_gridSquare_zero.iterate k h0)
  rw [hiter, loziHalfUpperAffine_iterate]
  exact Prod.ext (by ring) (by rw [pow_succ, pow_succ]; ring)

/-- The orbit of `(0, 0)` under `loziHalfMap` is asymptotically 2-periodic to `(4 / 3, 2 / 3)`. -/
theorem loziHalfMap_zero_asymptoticallyTwoPeriodic :
    IsAsymptoticallyTwoPeriodic loziHalfMap (0, 0) (4 / 3, 2 / 3) := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ lowerTri ∪ upperTri := Or.inl (by simp [mem_lowerTri_iff])
  simpa [show ((0 : ℝ) - 2 * 0 + 4) / 3 = 4 / 3 by norm_num,
    show (-(0 : ℝ) + 2 * 0 + 2) / 3 = 2 / 3 by norm_num] using
    prop_triangles_asymptoticallyTwoPeriodic h0

/-! ### Affine parallelograms and area halving -/

/-- The closed upper half-plane $H_u$ is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := by
  intro p hp q hq a b ha hb _; rw [mem_upperHalfPlane_iff] at hp hq ⊢
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; positivity

/-- The closed lower half-plane $H_\ell$ is convex. -/
theorem convex_lowerHalfPlane : Convex ℝ lowerHalfPlane := by
  intro p hp q hq a b ha hb _; rw [mem_lowerHalfPlane_iff] at hp hq ⊢
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp) (mul_nonpos_of_nonneg_of_nonpos hb hq)

/-- A closed coordinate rectangle `[a, b] × [c, d]` equals the convex hull of its four corners. -/
theorem Icc_prod_Icc_eq_convexHull {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b ×ˢ Icc c d = convexHull ℝ {(a, c), (b, c), (a, d), (b, d)} := by
  have hprod : ({a, b} : Set ℝ) ×ˢ ({c, d} : Set ℝ) = {(a, c), (b, c), (a, d), (b, d)} := by
    ext ⟨x, y⟩; simp only [mem_prod, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]; tauto
  rw [← hprod, convexHull_prod, convexHull_pair, convexHull_pair,
    segment_eq_Icc hab, segment_eq_Icc hcd]

/-- The four vertices of the grid square $C_{m,n} = [2m, 2m + 2] \times [2n, 2n + 2]$. -/
def gridSquareVertices (m n : ℤ) : Set (ℝ × ℝ) :=
  {(2 * (m : ℝ), 2 * (n : ℝ)), (2 * (m : ℝ) + 2, 2 * (n : ℝ)),
   (2 * (m : ℝ), 2 * (n : ℝ) + 2), (2 * (m : ℝ) + 2, 2 * (n : ℝ) + 2)}

theorem gridSquareVertices_def (m n : ℤ) :
    gridSquareVertices m n =
      {(2 * (m : ℝ), 2 * (n : ℝ)), (2 * (m : ℝ) + 2, 2 * (n : ℝ)),
       (2 * (m : ℝ), 2 * (n : ℝ) + 2), (2 * (m : ℝ) + 2, 2 * (n : ℝ) + 2)} := by rfl

/-- Each grid square $C_{m,n}$ is the convex hull of its four vertices. -/
theorem gridSquare_eq_convexHull (m n : ℤ) :
    gridSquare m n = convexHull ℝ (gridSquareVertices m n) := by
  have hrect : gridSquare m n =
      Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 2) ×ˢ Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 2) := by
    ext ⟨x, y⟩; simp only [mem_gridSquare_iff, mem_prod, mem_Icc]; tauto
  rw [hrect, gridSquareVertices_def]; exact Icc_prod_Icc_eq_convexHull (by linarith) (by linarith)

/-- Every grid square $C_{m,n}$ is convex. -/
theorem convex_gridSquare (m n : ℤ) : Convex ℝ (gridSquare m n) := by
  rw [gridSquare_eq_convexHull]; exact convex_convexHull ℝ _

/-- When `convexHull ℝ V ⊆ upperHalfPlane`, `loziHalfMap` commutes with `convexHull ℝ`. -/
theorem loziHalfMap_image_convexHull_of_subset_upper {V : Set (ℝ × ℝ)}
    (hV : convexHull ℝ V ⊆ upperHalfPlane) :
    loziHalfMap '' convexHull ℝ V = convexHull ℝ (loziHalfMap '' V) :=
  Set.EqOn.image_convexHull (g := loziHalfUpperAffine.toAffineMap) fun _ hp ↦
    loziHalfMap_eq_upperAffine (hV hp)

/-- When `convexHull ℝ V ⊆ lowerHalfPlane`, `loziHalfMap` commutes with `convexHull ℝ`. -/
theorem loziHalfMap_image_convexHull_of_subset_lower {V : Set (ℝ × ℝ)}
    (hV : convexHull ℝ V ⊆ lowerHalfPlane) :
    loziHalfMap '' convexHull ℝ V = convexHull ℝ (loziHalfMap '' V) :=
  Set.EqOn.image_convexHull (g := loziHalfLowerAffine.toAffineMap) fun _ hp ↦
    loziHalfMap_eq_lowerAffine (hV hp)

/-- The image of every grid square $C_{m,n}$ under `loziHalfMap` is the convex hull of the images
of its four vertices. -/
theorem loziHalfMap_image_gridSquare_eq_convexHull (m n : ℤ) :
    loziHalfMap '' gridSquare m n = convexHull ℝ (loziHalfMap '' gridSquareVertices m n) := by
  rw [gridSquare_eq_convexHull]
  rcases le_or_gt 0 n with hn | hn
  · exact loziHalfMap_image_convexHull_of_subset_upper <| by
      rw [← gridSquare_eq_convexHull]; exact gridSquare_subset_upperHalfPlane hn
  · exact loziHalfMap_image_convexHull_of_subset_lower <| by
      rw [← gridSquare_eq_convexHull]; exact gridSquare_subset_lowerHalfPlane (by omega)

private lemma det_prod_linear (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by simp [b, LinearEquiv.finTwoArrow, Pi.basisFun_apply]
  have hr : ∀ p : ℝ × ℝ, b.repr p 0 = p.1 ∧ b.repr p 1 = p.2 := fun ⟨_, _⟩ ↦ by
    simp [b, LinearEquiv.finTwoArrow]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, (hr _).1, (hr _).2]

/-- The linear part of `loziHalfUpperAffine` has determinant `-1 / 2`. -/
theorem det_loziHalfUpperAffine_linear :
    LinearMap.det (loziHalfUpperAffine.linear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -(1 / 2) := by
  rw [det_prod_linear]; simp only [LinearEquiv.coe_coe, loziHalfUpperAffine_linear_apply]; ring

/-- The linear part of `loziHalfLowerAffine` has determinant `-1 / 2`. -/
theorem det_loziHalfLowerAffine_linear :
    LinearMap.det (loziHalfLowerAffine.linear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -(1 / 2) := by
  rw [det_prod_linear]; simp only [LinearEquiv.coe_coe, loziHalfLowerAffine_linear_apply]; ring

/-- On any subset of the upper half-plane $H_u$, `loziHalfMap` halves Lebesgue area. -/
theorem volume_loziHalfMap_image_of_subset_upper {S : Set (ℝ × ℝ)} (hS : S ⊆ upperHalfPlane) :
    volume (loziHalfMap '' S) = ENNReal.ofReal (1 / 2) * volume S := by
  have heq : loziHalfMap '' S = loziHalfUpperAffine '' S :=
    Set.image_congr fun _ hp ↦ loziHalfMap_eq_upperAffine (hS hp)
  rw [heq, Measure.volume_eq_prod ℝ ℝ,
    Measure.addHaar_image_affineEquiv (volume.prod volume) loziHalfUpperAffine S,
    det_loziHalfUpperAffine_linear, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- On any subset of the lower half-plane $H_\ell$, `loziHalfMap` halves Lebesgue area. -/
theorem volume_loziHalfMap_image_of_subset_lower {S : Set (ℝ × ℝ)} (hS : S ⊆ lowerHalfPlane) :
    volume (loziHalfMap '' S) = ENNReal.ofReal (1 / 2) * volume S := by
  have heq : loziHalfMap '' S = loziHalfLowerAffine '' S :=
    Set.image_congr fun _ hp ↦ loziHalfMap_eq_lowerAffine (hS hp)
  rw [heq, Measure.volume_eq_prod ℝ ℝ,
    Measure.addHaar_image_affineEquiv (volume.prod volume) loziHalfLowerAffine S,
    det_loziHalfLowerAffine_linear, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- `loziHalfMap` halves the Lebesgue area of every grid square $C_{m,n}$. -/
theorem volume_loziHalfMap_image_gridSquare (m n : ℤ) :
    volume (loziHalfMap '' gridSquare m n) = ENNReal.ofReal (1 / 2) * volume (gridSquare m n) := by
  rcases le_or_gt 0 n with hn | hn
  · exact volume_loziHalfMap_image_of_subset_upper (gridSquare_subset_upperHalfPlane hn)
  · exact volume_loziHalfMap_image_of_subset_lower (gridSquare_subset_lowerHalfPlane (by omega))

/-! ### Segments $S_{\varepsilon, 0}, S_{\varepsilon, 2}$ and corner neighborhoods -/

/-- Horizontal segment $S_{\varepsilon, 0} = \{(x, 0) : 2 \le x \le 2 + \varepsilon\}$. -/
def segZero (ε : ℝ) : Set (ℝ × ℝ) := {p | 2 ≤ p.1 ∧ p.1 ≤ 2 + ε ∧ p.2 = 0}
/-- Horizontal segment $S_{\varepsilon, 2} = \{(x, 2) : -\varepsilon \le x \le 0\}$. -/
def segTwo (ε : ℝ) : Set (ℝ × ℝ) := {p | -ε ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = 2}
/-- Corner neighborhood $Q_{1,\varepsilon} = [2, 2 + \varepsilon] \times [0, \varepsilon]$. -/
def nbhdQ1 (ε : ℝ) : Set (ℝ × ℝ) := Icc 2 (2 + ε) ×ˢ Icc 0 ε
/-- Corner neighborhood $Q_{2,\varepsilon} = [2, 2 + \varepsilon] \times [-\varepsilon, 0]$. -/
def nbhdQ2 (ε : ℝ) : Set (ℝ × ℝ) := Icc 2 (2 + ε) ×ˢ Icc (-ε) 0
/-- Corner neighborhood $Q_{3,\varepsilon} = [2 - \varepsilon, 2] \times [-\varepsilon, 0]$. -/
def nbhdQ3 (ε : ℝ) : Set (ℝ × ℝ) := Icc (2 - ε) 2 ×ˢ Icc (-ε) 0
/-- Corner neighborhood $W_{1,\varepsilon} = [-\varepsilon, 0] \times [2, 2 + \varepsilon]$. -/
def nbhdW1 (ε : ℝ) : Set (ℝ × ℝ) := Icc (-ε) 0 ×ˢ Icc 2 (2 + ε)
/-- Corner neighborhood $W_{2,\varepsilon} = [-\varepsilon, 0] \times [2 - \varepsilon, 2]$. -/
def nbhdW2 (ε : ℝ) : Set (ℝ × ℝ) := Icc (-ε) 0 ×ˢ Icc (2 - ε) 2
/-- Corner neighborhood $W_{3,\varepsilon} = [0, \varepsilon] \times [2, 2 + \varepsilon]$. -/
def nbhdW3 (ε : ℝ) : Set (ℝ × ℝ) := Icc 0 ε ×ˢ Icc 2 (2 + ε)

theorem segZero_def (ε : ℝ) : segZero ε = {p | 2 ≤ p.1 ∧ p.1 ≤ 2 + ε ∧ p.2 = 0} := by rfl
theorem segTwo_def (ε : ℝ) : segTwo ε = {p | -ε ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = 2} := by rfl
theorem nbhdQ1_def (ε : ℝ) : nbhdQ1 ε = Icc 2 (2 + ε) ×ˢ Icc 0 ε := by rfl
theorem nbhdQ2_def (ε : ℝ) : nbhdQ2 ε = Icc 2 (2 + ε) ×ˢ Icc (-ε) 0 := by rfl
theorem nbhdQ3_def (ε : ℝ) : nbhdQ3 ε = Icc (2 - ε) 2 ×ˢ Icc (-ε) 0 := by rfl
theorem nbhdW1_def (ε : ℝ) : nbhdW1 ε = Icc (-ε) 0 ×ˢ Icc 2 (2 + ε) := by rfl
theorem nbhdW2_def (ε : ℝ) : nbhdW2 ε = Icc (-ε) 0 ×ˢ Icc (2 - ε) 2 := by rfl
theorem nbhdW3_def (ε : ℝ) : nbhdW3 ε = Icc 0 ε ×ˢ Icc 2 (2 + ε) := by rfl

private lemma mem_Icc_prod_Icc {a b c d : ℝ} {p : ℝ × ℝ} :
    p ∈ Icc a b ×ˢ Icc c d ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 ≤ d := by
  simp only [mem_prod, mem_Icc, and_assoc]

@[simp] theorem mem_segZero_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ segZero ε ↔ 2 ≤ p.1 ∧ p.1 ≤ 2 + ε ∧ p.2 = 0 := by rfl
@[simp] theorem mem_segTwo_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ segTwo ε ↔ -ε ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = 2 := by rfl
@[simp] theorem mem_nbhdQ1_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ nbhdQ1 ε ↔ 2 ≤ p.1 ∧ p.1 ≤ 2 + ε ∧ 0 ≤ p.2 ∧ p.2 ≤ ε := mem_Icc_prod_Icc
@[simp] theorem mem_nbhdQ2_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ nbhdQ2 ε ↔ 2 ≤ p.1 ∧ p.1 ≤ 2 + ε ∧ -ε ≤ p.2 ∧ p.2 ≤ 0 := mem_Icc_prod_Icc
@[simp] theorem mem_nbhdQ3_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ nbhdQ3 ε ↔ 2 - ε ≤ p.1 ∧ p.1 ≤ 2 ∧ -ε ≤ p.2 ∧ p.2 ≤ 0 := mem_Icc_prod_Icc
@[simp] theorem mem_nbhdW1_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ nbhdW1 ε ↔ -ε ≤ p.1 ∧ p.1 ≤ 0 ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 + ε := mem_Icc_prod_Icc
@[simp] theorem mem_nbhdW2_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ nbhdW2 ε ↔ -ε ≤ p.1 ∧ p.1 ≤ 0 ∧ 2 - ε ≤ p.2 ∧ p.2 ≤ 2 := mem_Icc_prod_Icc
@[simp] theorem mem_nbhdW3_iff {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ nbhdW3 ε ↔ 0 ≤ p.1 ∧ p.1 ≤ ε ∧ 2 ≤ p.2 ∧ p.2 ≤ 2 + ε := mem_Icc_prod_Icc

private lemma horiz_seg_eq_convexHull {a b c : ℝ} (hab : a ≤ b) :
    {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = c} = convexHull ℝ {(a, c), (b, c)} := by
  have h1 : {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = c} = Icc a b ×ˢ Icc c c := by
    ext ⟨x, y⟩; simp [le_antisymm_iff, and_assoc]
  rw [h1, Icc_prod_Icc_eq_convexHull hab le_rfl]
  congr 1; ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- The segment `segZero ε` is the convex hull of its endpoints `(2, 0)` and `(2 + ε, 0)`. -/
theorem segZero_eq_convexHull {ε : ℝ} (hε : 0 ≤ ε) :
    segZero ε = convexHull ℝ {(2, 0), (2 + ε, 0)} := horiz_seg_eq_convexHull (by linarith)

/-- The segment `segTwo ε` is the convex hull of its endpoints `(-ε, 2)` and `(0, 2)`. -/
theorem segTwo_eq_convexHull {ε : ℝ} (hε : 0 ≤ ε) :
    segTwo ε = convexHull ℝ {(-ε, 2), (0, 2)} := horiz_seg_eq_convexHull (by linarith)

private lemma step_upper {x y v : ℝ} (hy : 0 ≤ y) (hv : 1 - 1 / 2 * y + 1 / 2 * x = v) :
    loziHalfMap (x, y) = (y, v) := by rw [loziHalfMap_apply, abs_of_nonneg hy, hv]

private lemma step_lower {x y v : ℝ} (hy : y ≤ 0) (hv : 1 + 1 / 2 * y + 1 / 2 * x = v) :
    loziHalfMap (x, y) = (y, v) := by
  rw [loziHalfMap_apply, abs_of_nonpos hy]; exact Prod.ext rfl (by linarith)

private lemma image_pair_upper {p q : ℝ × ℝ} (hp : p ∈ upperHalfPlane) (hq : q ∈ upperHalfPlane) :
    loziHalfMap '' convexHull ℝ {p, q} = convexHull ℝ {loziHalfMap p, loziHalfMap q} := by
  rw [loziHalfMap_image_convexHull_of_subset_upper
    (convexHull_min (pair_subset hp hq) convex_upperHalfPlane), image_pair]

private lemma image_pair_lower {p q : ℝ × ℝ} (hp : p ∈ lowerHalfPlane) (hq : q ∈ lowerHalfPlane) :
    loziHalfMap '' convexHull ℝ {p, q} = convexHull ℝ {loziHalfMap p, loziHalfMap q} := by
  rw [loziHalfMap_image_convexHull_of_subset_lower
    (convexHull_min (pair_subset hp hq) convex_lowerHalfPlane), image_pair]

private lemma loziHalfMap_two_zero : loziHalfMap (2, 0) = (0, 2) := by
  rw [loziHalfMap_apply]; norm_num
private lemma loziHalfMap_zero_two : loziHalfMap (0, 2) = (2, 0) := by
  rw [loziHalfMap_apply]; norm_num
private lemma image_iterate_succ (k : ℕ) (S : Set (ℝ × ℝ)) :
    loziHalfMap^[k + 1] '' S = loziHalfMap '' (loziHalfMap^[k] '' S) := by
  rw [iterate_succ', image_comp]

private lemma segZero_orbit_steps {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    loziHalfMap (2 + t, 0) = (0, 2 + t / 2) ∧
    loziHalfMap (0, 2 + t / 2) = (2 + t / 2, -(t / 4)) ∧
    loziHalfMap (2 + t / 2, -(t / 4)) = (-(t / 4), 2 + t / 8) ∧
    loziHalfMap (-(t / 4), 2 + t / 8) = (2 + t / 8, -(3 / 16 * t)) ∧
    loziHalfMap (2 + t / 8, -(3 / 16 * t)) = (-(3 / 16 * t), 2 - t / 32) ∧
    loziHalfMap (-(3 / 16 * t), 2 - t / 32) = (2 - t / 32, -(5 / 64 * t)) ∧
    loziHalfMap (2 - t / 32, -(5 / 64 * t)) = (-(5 / 64 * t), 2 - 7 / 128 * t) ∧
    loziHalfMap (-(5 / 64 * t), 2 - 7 / 128 * t) = (2 - 7 / 128 * t, -(3 / 256 * t)) ∧
    loziHalfMap (2 - 7 / 128 * t, -(3 / 256 * t)) = (-(3 / 256 * t), 2 - 17 / 512 * t) ∧
    loziHalfMap (-(3 / 256 * t), 2 - 17 / 512 * t) = (2 - 17 / 512 * t, 11 / 1024 * t) :=
  ⟨step_upper le_rfl (by ring), step_upper (by linarith) (by ring),
   step_lower (by linarith) (by ring), step_upper (by linarith) (by ring),
   step_lower (by linarith) (by ring), step_upper (by linarith) (by ring),
   step_lower (by linarith) (by ring), step_upper (by linarith) (by ring),
   step_lower (by linarith) (by ring), step_upper (by linarith) (by ring)⟩

/-- Explicit 10th iterate of `(2 + t, 0)` under `loziHalfMap` for `0 ≤ t ≤ 1`. -/
theorem loziHalfMap_iterate_ten_segZero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    loziHalfMap^[10] (2 + t, 0) = (2 - 17 / 512 * t, 11 / 1024 * t) := by
  rcases segZero_orbit_steps ht0 ht1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  simp only [iterate_succ_apply, iterate_zero_apply]; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- For `0 ≤ ε ≤ 1`, the 10th iterate of the segment $S_{\varepsilon, 0}$ lies inside $C_{0,0}$. -/
theorem lemma_S1 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loziHalfMap^[10] '' segZero ε ⊆ gridSquare 0 0 := by
  rw [segZero_eq_convexHull hε0]
  rcases segZero_orbit_steps hε0 hε1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  simp only [image_iterate_succ, iterate_zero, image_id]
  rw [image_pair_upper (by simp) (by simp), loziHalfMap_two_zero, h1,
    image_pair_upper (by simp) (by simp; linarith), loziHalfMap_zero_two, h2,
    image_pair_lower (by simp) (by simp; linarith), loziHalfMap_two_zero, h3,
    image_pair_upper (by simp) (by simp; linarith), loziHalfMap_zero_two, h4,
    image_pair_lower (by simp) (by simp; linarith), loziHalfMap_two_zero, h5,
    image_pair_upper (by simp) (by simp; linarith), loziHalfMap_zero_two, h6,
    image_pair_lower (by simp) (by simp; linarith), loziHalfMap_two_zero, h7,
    image_pair_upper (by simp) (by simp; linarith), loziHalfMap_zero_two, h8,
    image_pair_lower (by simp) (by simp; linarith), loziHalfMap_two_zero, h9,
    image_pair_upper (by simp) (by simp; linarith), loziHalfMap_zero_two, h10]
  refine convexHull_min (pair_subset (by simp [mem_gridSquare_iff]) ?_) (convex_gridSquare 0 0)
  simp only [mem_gridSquare_iff, Int.cast_zero, mul_zero, zero_add]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Existential form: for `0 ≤ ε ≤ 1`, some iterate of $S_{\varepsilon, 0}$ enters $C_{0,0}$. -/
theorem lemma_S1_exists {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, loziHalfMap^[N] '' segZero ε ⊆ gridSquare 0 0 := ⟨10, lemma_S1 hε0 hε1⟩

private lemma segTwo_orbit_steps {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    loziHalfMap (-t, 2) = (2, -(t / 2)) ∧
    loziHalfMap (2, -(t / 2)) = (-(t / 2), 2 - t / 4) ∧
    loziHalfMap (-(t / 2), 2 - t / 4) = (2 - t / 4, -(t / 8)) ∧
    loziHalfMap (2 - t / 4, -(t / 8)) = (-(t / 8), 2 - 3 / 16 * t) ∧
    loziHalfMap (-(t / 8), 2 - 3 / 16 * t) = (2 - 3 / 16 * t, 1 / 32 * t) :=
  ⟨step_upper (by norm_num) (by ring), step_lower (by linarith) (by ring),
   step_upper (by linarith) (by ring), step_lower (by linarith) (by ring),
   step_upper (by linarith) (by ring)⟩

/-- Explicit 5th iterate of `(-t, 2)` under `loziHalfMap` for `0 ≤ t ≤ 1`. -/
theorem loziHalfMap_iterate_five_segTwo {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    loziHalfMap^[5] (-t, 2) = (2 - 3 / 16 * t, 1 / 32 * t) := by
  rcases segTwo_orbit_steps ht0 ht1 with ⟨h1, h2, h3, h4, h5⟩
  simp only [iterate_succ_apply, iterate_zero_apply]; rw [h1, h2, h3, h4, h5]

/-- For `0 ≤ ε ≤ 1`, the 5th iterate of the segment $S_{\varepsilon, 2}$ lies inside $C_{0,0}$. -/
theorem lemma_S2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loziHalfMap^[5] '' segTwo ε ⊆ gridSquare 0 0 := by
  rw [segTwo_eq_convexHull hε0]
  rcases segTwo_orbit_steps hε0 hε1 with ⟨h1, h2, h3, h4, h5⟩
  simp only [image_iterate_succ, iterate_zero, image_id]
  rw [image_pair_upper (by simp) (by simp), loziHalfMap_zero_two, h1,
    image_pair_lower (by simp; linarith) (by simp), loziHalfMap_two_zero, h2,
    image_pair_upper (by simp; linarith) (by simp), loziHalfMap_zero_two, h3,
    image_pair_lower (by simp; linarith) (by simp), loziHalfMap_two_zero, h4,
    image_pair_upper (by simp; linarith) (by simp), loziHalfMap_zero_two, h5]
  refine convexHull_min (pair_subset ?_ (by simp [mem_gridSquare_iff])) (convex_gridSquare 0 0)
  simp only [mem_gridSquare_iff, Int.cast_zero, mul_zero, zero_add]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Existential form: for `0 ≤ ε ≤ 1`, some iterate of $S_{\varepsilon, 2}$ enters $C_{0,0}$. -/
theorem lemma_S2_exists {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, loziHalfMap^[N] '' segTwo ε ⊆ gridSquare 0 0 := ⟨5, lemma_S2 hε0 hε1⟩

private lemma mem_convexHull_triple {p a b c : ℝ × ℝ} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hp : α • a + β • b + γ • c = p) : p ∈ convexHull ℝ {a, b, c} := by
  have hcvx : Convex ℝ (convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) := convex_convexHull ℝ _
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | hpos
  · rw [← hp, show α = 0 by linarith, show β = 0 by linarith, show γ = 1 by linarith]
    simpa using hc
  · have hd := hcvx (subset_convexHull ℝ _ (by simp : a ∈ ({a, b, c} : Set (ℝ × ℝ))))
      (subset_convexHull ℝ _ (by simp : b ∈ ({a, b, c} : Set (ℝ × ℝ))))
      (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) (by rw [← add_div, div_self hpos.ne'])
    have hmem := hcvx hd hc hpos.le hγ (by linarith)
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel₀ _ hpos.ne', hp] at hmem

private lemma image_rect_upper {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) :
    loziHalfMap '' (Icc a b ×ˢ Icc c d) =
      convexHull ℝ {(c, 1 - 1 / 2 * c + 1 / 2 * a), (c, 1 - 1 / 2 * c + 1 / 2 * b),
        (d, 1 - 1 / 2 * d + 1 / 2 * a), (d, 1 - 1 / 2 * d + 1 / 2 * b)} := by
  have hsub : convexHull ℝ {(a, c), (b, c), (a, d), (b, d)} ⊆ upperHalfPlane := by
    rw [← Icc_prod_Icc_eq_convexHull hab hcd]
    rintro ⟨_, y⟩ hp; rw [mem_upperHalfPlane_iff]; exact le_trans hc hp.2.1
  rw [Icc_prod_Icc_eq_convexHull hab hcd, loziHalfMap_image_convexHull_of_subset_upper hsub]
  simp only [image_insert_eq, image_singleton, loziHalfMap_apply,
    abs_of_nonneg hc, abs_of_nonneg (le_trans hc hcd)]

private lemma image_rect_lower {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hd : d ≤ 0) :
    loziHalfMap '' (Icc a b ×ˢ Icc c d) =
      convexHull ℝ {(c, 1 + 1 / 2 * c + 1 / 2 * a), (c, 1 + 1 / 2 * c + 1 / 2 * b),
        (d, 1 + 1 / 2 * d + 1 / 2 * a), (d, 1 + 1 / 2 * d + 1 / 2 * b)} := by
  have hsub : convexHull ℝ {(a, c), (b, c), (a, d), (b, d)} ⊆ lowerHalfPlane := by
    rw [← Icc_prod_Icc_eq_convexHull hab hcd]
    rintro ⟨_, y⟩ hp; rw [mem_lowerHalfPlane_iff]; exact le_trans hp.2.2 hd
  rw [Icc_prod_Icc_eq_convexHull hab hcd, loziHalfMap_image_convexHull_of_subset_lower hsub]
  simp only [image_insert_eq, image_singleton, step_lower (le_trans hcd hd) rfl,
    step_lower hd rfl]

/-- Image of $Q_{1,\varepsilon}$ is contained in $C_{0,0}$ union the triangle
$\mathrm{conv}\{(0, 2), (0, 2 + \varepsilon/2), (\varepsilon, 2)\}$. -/
theorem lemma_S3_a1 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loziHalfMap '' nbhdQ1 ε ⊆
      gridSquare 0 0 ∪ convexHull ℝ {(0, 2), (0, 2 + ε / 2), (ε, 2)} := by
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩; simp only [mem_nbhdQ1_iff] at hp
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  rw [loziHalfMap_apply, abs_of_nonneg hy1]
  let v : ℝ := 1 - 1 / 2 * y + 1 / 2 * x; change (y, v) ∈ _
  rcases le_total v 2 with hv | hv
  · left; simp only [mem_gridSquare_iff, Int.cast_zero, mul_zero, zero_add]
    exact ⟨hy1, by linarith, by dsimp [v]; linarith, hv⟩
  · right
    rcases hε0.eq_or_lt with rfl | hεpos
    · rw [show y = 0 by linarith, show v = 2 by dsimp [v]; linarith]
      exact subset_convexHull ℝ _ (by simp)
    · refine mem_convexHull_triple
        (α := (ε - y - 2 * (v - 2)) / ε) (β := 2 * (v - 2) / ε) (γ := y / ε)
        (div_nonneg (by dsimp [v]; linarith) hεpos.le) (div_nonneg (by linarith) hεpos.le)
        (div_nonneg hy1 hεpos.le) (by field_simp [hεpos.ne']; ring) ?_
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; field_simp [hεpos.ne']; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; field_simp [hεpos.ne']; ring

/-- Image of $Q_{2,\varepsilon}$ is the parallelogram with vertices
`(0, 2)`, `(0, 2 + ε / 2)`, `(-ε, 2)`, `(-ε, 2 - ε / 2)`. -/
theorem lemma_S3_a2 {ε : ℝ} (hε0 : 0 ≤ ε) :
    loziHalfMap '' nbhdQ2 ε =
      convexHull ℝ {(0, 2), (0, 2 + ε / 2), (-ε, 2), (-ε, 2 - ε / 2)} := by
  rw [nbhdQ2_def, image_rect_lower (by linarith) (by linarith) le_rfl]
  congr 1; ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 1 + 1 / 2 * -ε + 1 / 2 * 2 = 2 - ε / 2 by ring,
    show 1 + 1 / 2 * -ε + 1 / 2 * (2 + ε) = 2 by ring,
    show 1 + 1 / 2 * (0 : ℝ) + 1 / 2 * 2 = 2 by ring,
    show 1 + 1 / 2 * (0 : ℝ) + 1 / 2 * (2 + ε) = 2 + ε / 2 by ring]; tauto

/-- Image of $Q_{3,\varepsilon}$ is the parallelogram with vertices
`(0, 2)`, `(0, 2 - ε / 2)`, `(-ε, 2 - ε / 2)`, `(-ε, 2 - ε)`. -/
theorem lemma_S3_a3 {ε : ℝ} (hε0 : 0 ≤ ε) :
    loziHalfMap '' nbhdQ3 ε =
      convexHull ℝ {(0, 2), (0, 2 - ε / 2), (-ε, 2 - ε / 2), (-ε, 2 - ε)} := by
  rw [nbhdQ3_def, image_rect_lower (by linarith) (by linarith) le_rfl]
  congr 1; ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 1 + 1 / 2 * -ε + 1 / 2 * (2 - ε) = 2 - ε by ring,
    show 1 + 1 / 2 * -ε + 1 / 2 * 2 = 2 - ε / 2 by ring,
    show 1 + 1 / 2 * (0 : ℝ) + 1 / 2 * (2 - ε) = 2 - ε / 2 by ring,
    show 1 + 1 / 2 * (0 : ℝ) + 1 / 2 * 2 = 2 by ring]; tauto

/-- Image of $W_{1,\varepsilon}$ is the parallelogram with vertices
`(2, 0)`, `(2, -ε / 2)`, `(2 + ε, -ε)`, `(2 + ε, -ε / 2)`. -/
theorem lemma_S3_b1 {ε : ℝ} (hε0 : 0 ≤ ε) :
    loziHalfMap '' nbhdW1 ε =
      convexHull ℝ {(2, 0), (2, -ε / 2), (2 + ε, -ε), (2 + ε, -ε / 2)} := by
  rw [nbhdW1_def, image_rect_upper (by linarith) (by linarith) (by norm_num)]
  congr 1; ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 1 - 1 / 2 * (2 : ℝ) + 1 / 2 * -ε = -ε / 2 by ring,
    show 1 - 1 / 2 * (2 : ℝ) + 1 / 2 * 0 = 0 by ring,
    show 1 - 1 / 2 * (2 + ε) + 1 / 2 * -ε = -ε by ring,
    show 1 - 1 / 2 * (2 + ε) + 1 / 2 * 0 = -ε / 2 by ring]; tauto

/-- Image of $W_{2,\varepsilon}$ is contained in $C_{0,0}$ union the triangle
$\mathrm{conv}\{(2 - \varepsilon, 0), (2, 0), (2, -\varepsilon/2)\}$. -/
theorem lemma_S3_b2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loziHalfMap '' nbhdW2 ε ⊆
      gridSquare 0 0 ∪ convexHull ℝ {(2 - ε, 0), (2, 0), (2, -ε / 2)} := by
  rintro _ ⟨⟨x, y⟩, hp, rfl⟩; simp only [mem_nbhdW2_iff] at hp
  rcases hp with ⟨hx1, hx2, hy1, hy2⟩
  rw [loziHalfMap_apply, abs_of_nonneg (by linarith : 0 ≤ y)]
  let v : ℝ := 1 - 1 / 2 * y + 1 / 2 * x; change (y, v) ∈ _
  rcases le_total 0 v with hv | hv
  · left; simp only [mem_gridSquare_iff, Int.cast_zero, mul_zero, zero_add]
    exact ⟨by linarith, hy2, hv, by dsimp [v]; linarith⟩
  · right
    rcases hε0.eq_or_lt with rfl | hεpos
    · rw [show y = 2 by linarith, show v = 0 by dsimp [v]; linarith]
      exact subset_convexHull ℝ _ (by simp)
    · refine mem_convexHull_triple
        (α := (2 - y) / ε) (β := (ε - (2 - y) + 2 * v) / ε) (γ := (-2 * v) / ε)
        (div_nonneg (by linarith) hεpos.le) (div_nonneg (by dsimp [v]; linarith) hεpos.le)
        (div_nonneg (by linarith) hεpos.le) (by field_simp [hεpos.ne']; ring) ?_
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; field_simp [hεpos.ne']; ring
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; field_simp [hεpos.ne']; ring

/-- Image of $W_{3,\varepsilon}$ is the parallelogram with vertices
`(2, 0)`, `(2, ε / 2)`, `(2 + ε, 0)`, `(2 + ε, -ε / 2)`. -/
theorem lemma_S3_b3 {ε : ℝ} (hε0 : 0 ≤ ε) :
    loziHalfMap '' nbhdW3 ε =
      convexHull ℝ {(2, 0), (2, ε / 2), (2 + ε, 0), (2 + ε, -ε / 2)} := by
  rw [nbhdW3_def, image_rect_upper hε0 (by linarith) (by norm_num)]
  congr 1; ext ⟨u, v⟩; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [show 1 - 1 / 2 * (2 : ℝ) + 1 / 2 * 0 = 0 by ring,
    show 1 - 1 / 2 * (2 : ℝ) + 1 / 2 * ε = ε / 2 by ring,
    show 1 - 1 / 2 * (2 + ε) + 1 / 2 * 0 = -ε / 2 by ring,
    show 1 - 1 / 2 * (2 + ε) + 1 / 2 * ε = 0 by ring]; tauto

/-- Combined neighborhood-image lemma for the six corner squares around `(2, 0)` and `(0, 2)`. -/
theorem lemma_S3 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    loziHalfMap '' nbhdQ1 ε ⊆ gridSquare 0 0 ∪ convexHull ℝ {(0, 2), (0, 2 + ε / 2), (ε, 2)} ∧
    loziHalfMap '' nbhdQ2 ε = convexHull ℝ {(0, 2), (0, 2 + ε / 2), (-ε, 2), (-ε, 2 - ε / 2)} ∧
    loziHalfMap '' nbhdQ3 ε = convexHull ℝ {(0, 2), (0, 2 - ε / 2), (-ε, 2 - ε / 2), (-ε, 2 - ε)} ∧
    loziHalfMap '' nbhdW1 ε = convexHull ℝ {(2, 0), (2, -ε / 2), (2 + ε, -ε), (2 + ε, -ε / 2)} ∧
    loziHalfMap '' nbhdW2 ε ⊆ gridSquare 0 0 ∪ convexHull ℝ {(2 - ε, 0), (2, 0), (2, -ε / 2)} ∧
    loziHalfMap '' nbhdW3 ε = convexHull ℝ {(2, 0), (2, ε / 2), (2 + ε, 0), (2 + ε, -ε / 2)} :=
  ⟨lemma_S3_a1 hε0 hε1, lemma_S3_a2 hε0, lemma_S3_a3 hε0,
   lemma_S3_b1 hε0, lemma_S3_b2 hε0 hε1, lemma_S3_b3 hε0⟩

end

end Papers.arxiv_2209_03582
