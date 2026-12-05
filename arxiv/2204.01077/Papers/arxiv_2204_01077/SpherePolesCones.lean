module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Sphere Slicing, Poles, Nearby Integer Points, and Directional Cones

Formalization of the iterated sphere-slicing radius estimates, sphere poles, constructive nearby
integer lattice point lemma, directional cones, and hemisphere-cap separation for the standard
integer lattice `ℤᵈ` (`ZLattice.stdEuclideanLattice d`) in `EuclideanSpace ℝ (Fin d)`:

1. **Iterated sphere-slicing radii (`iteratedSliceRadius`)**: recurrence `ρ₀ = R`,
   `ρ_{i+1} = √(2 c ρᵢ - c²)`, range bounds `c ≤ ρᵢ ≤ R`, power-mean bound
   `ρᵢ ≤ (2 c)^(1 - 1 / 2^i) R^(1 / 2^i)`, and boundary-distance bounds
   `R - √(R² - ρᵢ²) ≤ ρᵢ² / R ≤ 2 c (2 c / R)^(1 - 1 / 2^(i - 1))` for `1 ≤ i`.
2. **Sphere poles & nearby integer points (`spherePole`, `IsSpherePole`, `nearbySphereIntPoint`)**:
   axis-extremal pole equivalence `IsSpherePole y R b ↔ ∃ i sgn, b = spherePole y R i sgn`,
   exact pole cardinality `2 * d` (`0 < R`), coordinate-by-coordinate slicing construction
   `nearbySphereIntPoint`, and all bounds of the nearby integer points lemma.
3. **Directional cones, poles-and-cones, & hemisphere separation (`directionalCone`)**: angle-based
   cones, cosine inner-product characterization, `poles_and_cones` (`(18 d - 1 / 2) √d ≤ R`,
   `θ₀ = arccos (1 / (3 √d))`), and strict hemisphere-cap ball separation.

## Main declarations

In `Papers.arxiv_2204_01077`:
- `iteratedSliceRadius`, `le_iteratedSliceRadius`, `iteratedSliceRadius_le`,
  `iteratedSliceRadius_le_rpow`, `sub_sqrt_sq_sub_iteratedSliceRadius_sq_le`,
  `iteratedSliceRadius_sq_div_le`, `sub_sqrt_sq_sub_iteratedSliceRadius_sq_le_rpow`
- `spherePole`, `IsSpherePole`, `isSpherePole_iff_exists_spherePole`, `ncard_isSpherePole`
- `nearbySphereIntPoint`, `nearbySphereIntPoint_mem_lattice`, `dist_nearbySphereIntPoint_le`,
  `sub_sqrt_le_signed_coord_nearbySphereIntPoint`, `dist_nearbySphereIntPoint_spherePole_le`,
  `sub_dist_nearbySphereIntPoint_le`, `infDist_nearbySphereIntPoint_sphere_le`,
  `exists_mem_sphere_dist_nearbySphereIntPoint_le`, `nearby_integer_points`
- `directionalCone`, `mem_directionalCone_iff_cos_le_inner`, `poles_and_cones`,
  `poles_and_cones_of_mem_sphere`, `hemisphere_cap_dist_gt`, `hemisphere_cap_notMem_closedBall`

## Source correspondence

Corresponds to `Brillouin_20240318.tex`, Section 6.1:
- Iterated slicing bounds (lines 972–995, , ):
  `iteratedSliceRadius`.
- Sphere poles (lines 1000–1001): `spherePole`, `IsSpherePole`, `ncard_isSpherePole`.
- Nearby Integer Points (, lines 1009–1029):
  `nearbySphereIntPoint`, `nearby_integer_points`.
- Hemisphere Cap Separation (lines 1031–1042): `hemisphere_cap_dist_gt`,
  `hemisphere_cap_notMem_closedBall`.
- Cones (`directionalCone`, lines 1053–1059) and Poles and Cones (,
  lines 1060–1082): `poles_and_cones`, `poles_and_cones_of_mem_sphere`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Iterated Sphere-Slicing Radii and Distance Bounds -/

/-- Iterated sphere-slicing radius recurrence `ρ₀ = R` and `ρ_{i+1} = √(2 c ρᵢ - c²)`. -/
@[expose] noncomputable def iteratedSliceRadius (c R : ℝ) : ℕ → ℝ
  | 0 => R
  | i + 1 => Real.sqrt (2 * c * iteratedSliceRadius c R i - c ^ 2)

/-- Base case `iteratedSliceRadius c R 0 = R`. -/
@[simp, grind =]
theorem iteratedSliceRadius_zero (c R : ℝ) : iteratedSliceRadius c R 0 = R := rfl

/-- Step recurrence `iteratedSliceRadius c R (i + 1) = √(2 c ρᵢ - c²)`. -/
@[simp, grind =]
theorem iteratedSliceRadius_succ (c R : ℝ) (i : ℕ) :
    iteratedSliceRadius c R (i + 1) = Real.sqrt (2 * c * iteratedSliceRadius c R i - c ^ 2) := rfl

/-- Lower bound `c ≤ iteratedSliceRadius c R i` for `0 < c ≤ R`. -/
theorem le_iteratedSliceRadius {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) :
    ∀ i : ℕ, c ≤ iteratedSliceRadius c R i
  | 0 => hcR
  | i + 1 => by
    have hi := le_iteratedSliceRadius hc hcR i
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc.le).symm
      _ ≤ Real.sqrt (2 * c * iteratedSliceRadius c R i - c ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

/-- Upper bound `iteratedSliceRadius c R i ≤ R` for `0 < c ≤ R`. -/
theorem iteratedSliceRadius_le {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) :
    ∀ i : ℕ, iteratedSliceRadius c R i ≤ R
  | 0 => le_rfl
  | i + 1 => by
    have hlo := le_iteratedSliceRadius hc hcR i; have hhi := iteratedSliceRadius_le hc hcR i
    calc iteratedSliceRadius c R (i + 1)
        = Real.sqrt (2 * c * iteratedSliceRadius c R i - c ^ 2) := rfl
      _ ≤ Real.sqrt (R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (iteratedSliceRadius c R i - c)])
      _ = R := Real.sqrt_sq (hc.le.trans hcR)

/-- Squared step recurrence `iteratedSliceRadius c R (i + 1) ^ 2 = 2 c ρᵢ - c²` for `0 < c ≤ R`. -/
theorem iteratedSliceRadius_sq {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) (i : ℕ) :
    iteratedSliceRadius c R (i + 1) ^ 2 = 2 * c * iteratedSliceRadius c R i - c ^ 2 := by
  have hi := le_iteratedSliceRadius hc hcR i
  rw [iteratedSliceRadius_succ, Real.sq_sqrt (by nlinarith)]

/-- Power-mean upper bound `iteratedSliceRadius c R i ≤ (2 c)^(1 - 1 / 2^i) * R^(1 / 2^i)` for
`0 < c ≤ R`. -/
theorem iteratedSliceRadius_le_rpow {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) :
    ∀ i : ℕ, iteratedSliceRadius c R i ≤ (2 * c) ^ (1 - (1 : ℝ) / 2 ^ i) * R ^ ((1 : ℝ) / 2 ^ i)
  | 0 => by simp
  | i + 1 => by
    have hR : 0 < R := hc.trans_le hcR; have h2c : 0 < 2 * c := by positivity
    have hri := hc.le.trans (le_iteratedSliceRadius hc hcR i)
    have hrpow := Real.rpow_le_rpow hri (iteratedSliceRadius_le_rpow hc hcR i)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc iteratedSliceRadius c R (i + 1)
        ≤ Real.sqrt (2 * c * iteratedSliceRadius c R i) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
      _ = (2 * c) ^ (1 / 2 : ℝ) * (iteratedSliceRadius c R i) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.mul_rpow h2c.le hri]
      _ ≤ (2 * c) ^ (1 / 2 : ℝ) *
            ((2 * c) ^ (1 - (1 : ℝ) / 2 ^ i) * R ^ ((1 : ℝ) / 2 ^ i)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg h2c.le _)
      _ = (2 * c) ^ (1 / 2 + (1 - (1 : ℝ) / 2 ^ i) * (1 / 2 : ℝ)) *
            R ^ (((1 : ℝ) / 2 ^ i) * (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg h2c.le _) (Real.rpow_nonneg hR.le _),
            ← Real.rpow_mul h2c.le, ← Real.rpow_mul hR.le, ← mul_assoc, ← Real.rpow_add h2c]
      _ = (2 * c) ^ (1 - (1 : ℝ) / 2 ^ (i + 1)) * R ^ ((1 : ℝ) / 2 ^ (i + 1)) := by
          congr 1 <;> [congr 1; congr 1] <;> ring

/-- Sphere-distance gap bound `R - √(R² - ρᵢ²) ≤ ρᵢ² / R` for `0 < c ≤ R`. -/
theorem sub_sqrt_sq_sub_iteratedSliceRadius_sq_le {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) (i : ℕ) :
    R - Real.sqrt (R ^ 2 - iteratedSliceRadius c R i ^ 2) ≤ iteratedSliceRadius c R i ^ 2 / R := by
  have hR : 0 < R := hc.trans_le hcR
  have hlo := hc.le.trans (le_iteratedSliceRadius hc hcR i)
  have hhi := iteratedSliceRadius_le hc hcR i; set ρ := iteratedSliceRadius c R i
  have hs_le : Real.sqrt (R ^ 2 - ρ ^ 2) ≤ R :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ρ])).trans_eq (Real.sqrt_sq hR.le)
  have hs_sq := Real.sq_sqrt (by nlinarith : 0 ≤ R ^ 2 - ρ ^ 2)
  rw [le_div_iff₀ hR]; nlinarith [Real.sqrt_nonneg (R ^ 2 - ρ ^ 2)]

/-- Iterated slicing bound `ρᵢ² / R ≤ 2 c (2 c / R)^(1 - 1 / 2^(i - 1))` for `0 < c ≤ R` and
`1 ≤ i`. -/
theorem iteratedSliceRadius_sq_div_le {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R) {i : ℕ} (hi : 1 ≤ i) :
    iteratedSliceRadius c R i ^ 2 / R ≤ 2 * c * (2 * c / R) ^ (1 - (1 : ℝ) / 2 ^ (i - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp only [Nat.add_sub_cancel]
  have hR : 0 < R := hc.trans_le hcR
  have h2c : 0 < 2 * c := by positivity
  have hj_sq : iteratedSliceRadius c R (j + 1) ^ 2 ≤ 2 * c * iteratedSliceRadius c R j := by
    rw [iteratedSliceRadius_sq hc hcR j]; linarith [sq_nonneg c]
  have hdivR : R ^ ((1 : ℝ) / 2 ^ j) / R = (R⁻¹) ^ (1 - (1 : ℝ) / 2 ^ j) := calc
    R ^ ((1 : ℝ) / 2 ^ j) / R = R ^ ((1 : ℝ) / 2 ^ j) * R ^ (-1 : ℝ) := by
      rw [div_eq_mul_inv, Real.rpow_neg_one]
    _ = R ^ (-(1 - (1 : ℝ) / 2 ^ j)) := by rw [← Real.rpow_add hR]; congr 1; ring
    _ = (R⁻¹) ^ (1 - (1 : ℝ) / 2 ^ j) := by rw [Real.rpow_neg hR.le, ← Real.inv_rpow hR.le]
  calc iteratedSliceRadius c R (j + 1) ^ 2 / R
      ≤ 2 * c * iteratedSliceRadius c R j / R := div_le_div_of_nonneg_right hj_sq hR.le
    _ ≤ 2 * c * ((2 * c) ^ (1 - (1 : ℝ) / 2 ^ j) * R ^ ((1 : ℝ) / 2 ^ j)) / R := by
        have := iteratedSliceRadius_le_rpow hc hcR j; gcongr
    _ = 2 * c * ((2 * c) ^ (1 - (1 : ℝ) / 2 ^ j) * (R⁻¹) ^ (1 - (1 : ℝ) / 2 ^ j)) := by
        rw [← hdivR]; ring
    _ = 2 * c * (2 * c / R) ^ (1 - (1 : ℝ) / 2 ^ j) := by
        rw [← Real.mul_rpow h2c.le (inv_nonneg.mpr hR.le), ← div_eq_mul_inv]

/-- Combined boundary-distance bound `R - √(R² - ρᵢ²) ≤ 2 c (2 c / R)^(1 - 1 / 2^(i - 1))` for
`0 < c ≤ R` and `1 ≤ i`. -/
theorem sub_sqrt_sq_sub_iteratedSliceRadius_sq_le_rpow {c R : ℝ} (hc : 0 < c) (hcR : c ≤ R)
    {i : ℕ} (hi : 1 ≤ i) :
    R - Real.sqrt (R ^ 2 - iteratedSliceRadius c R i ^ 2) ≤
      2 * c * (2 * c / R) ^ (1 - (1 : ℝ) / 2 ^ (i - 1)) :=
  (sub_sqrt_sq_sub_iteratedSliceRadius_sq_le hc hcR i).trans
    (iteratedSliceRadius_sq_div_le hc hcR hi)

/-! ### Sphere Poles and Constructive Nearby Integer Point -/

/-- The `(i, sgn)`-pole `y ± R eᵢ` of the sphere centered at `y` of radius `R`. -/
@[expose] noncomputable def spherePole {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) : EuclideanSpace ℝ (Fin d) :=
  y + (if sgn then R else -R) • EuclideanSpace.single i 1

/-- Definitional formula for `spherePole`. -/
theorem spherePole_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) (i : Fin d) (sgn : Bool) :
    spherePole y R i sgn = y + (if sgn then R else -R) • EuclideanSpace.single i 1 := rfl

/-- Coordinate evaluation of `spherePole`. -/
@[simp, grind =]
theorem spherePole_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ) (i : Fin d)
    (sgn : Bool) (j : Fin d) :
    spherePole y R i sgn j = y j + if j = i then (if sgn then R else -R) else 0 := by
  rw [spherePole_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Every `spherePole y R i sgn` lies on `Metric.sphere y R` when `0 ≤ R`. -/
theorem spherePole_mem_sphere {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R)
    (i : Fin d) (sgn : Bool) : spherePole y R i sgn ∈ Metric.sphere y R := by
  rw [Metric.mem_sphere, dist_eq_norm, spherePole_def, add_sub_cancel_left, norm_smul,
    PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
  cases sgn <;> simp [abs_of_nonneg hR]

/-- Injectivity of `(i, sgn) ↦ spherePole y R i sgn` when `0 < R`. -/
theorem spherePole_inj {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {i₁ i₂ : Fin d} {sgn₁ sgn₂ : Bool} :
    spherePole y R i₁ sgn₁ = spherePole y R i₂ sgn₂ ↔ i₁ = i₂ ∧ sgn₁ = sgn₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hi : i₁ = i₂ := by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) h
    simp only [spherePole_apply, ↓reduceIte, add_right_inj] at hc
    by_contra hne; simp only [hne, ↓reduceIte] at hc; cases sgn₁ <;> simp at hc <;> linarith
  subst hi
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i₁) h
  simp only [spherePole_apply, ↓reduceIte, add_right_inj] at hc
  refine ⟨rfl, ?_⟩; cases sgn₁ <;> cases sgn₂ <;> simp at hc ⊢ <;> linarith

/-- A point `b` is a pole of `Metric.sphere y R` if `b ∈ Metric.sphere y R` and `b` attains the
minimum or maximum `i`-th coordinate on `Metric.sphere y R` for some `i : Fin d`. -/
@[expose] def IsSpherePole {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : Prop :=
  b ∈ Metric.sphere y R ∧
    ∃ i : Fin d, (∀ x ∈ Metric.sphere y R, b i ≤ x i) ∨ (∀ x ∈ Metric.sphere y R, x i ≤ b i)

/-- Definitional formula for `IsSpherePole`. -/
theorem isSpherePole_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    IsSpherePole y R b = (b ∈ Metric.sphere y R ∧ ∃ i : Fin d,
      (∀ x ∈ Metric.sphere y R, b i ≤ x i) ∨ (∀ x ∈ Metric.sphere y R, x i ≤ b i)) := rfl

/-- Membership characterization of `IsSpherePole`. -/
@[simp, grind =]
theorem isSpherePole_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {b : EuclideanSpace ℝ (Fin d)} :
    IsSpherePole y R b ↔ b ∈ Metric.sphere y R ∧
      ∃ i : Fin d, (∀ x ∈ Metric.sphere y R, b i ≤ x i) ∨ (∀ x ∈ Metric.sphere y R, x i ≤ b i) :=
  Iff.rfl

private lemma sum_sq_sub_eq_of_mem_sphere {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hx : x ∈ Metric.sphere y R) : ∑ j : Fin d, (x j - y j) ^ 2 = R ^ 2 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  simpa only [PiLp.sub_apply] using (EuclideanSpace.real_norm_sq_eq (x - y)).symm.trans (by rw [hx])

private lemma eq_spherePole_of_coord_eq {d : ℕ} {y b : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hb : b ∈ Metric.sphere y R) {i : Fin d} {sgn : Bool}
    (hcoord : b i - y i = if sgn then R else -R) : b = spherePole y R i sgn := by
  have hnorm_sq := sum_sq_sub_eq_of_mem_sphere hb
  have hi_sq : (b i - y i) ^ 2 = R ^ 2 := by rw [hcoord]; cases sgn <;> simp
  have hsum_rest : ∑ j ∈ Finset.univ.erase i, (b j - y j) ^ 2 = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun j ↦ (b j - y j) ^ 2) (Finset.mem_univ i); linarith
  ext j; rw [spherePole_apply]
  by_cases hj : j = i
  · subst hj; simp [← hcoord]
  · simp only [hj, ↓reduceIte, add_zero]
    have hj_le := Finset.single_le_sum (f := fun k ↦ (b k - y k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hj_le.trans_eq hsum_rest) (sq_nonneg _)))

/-- Equivalence between `IsSpherePole y R b` and `∃ i sgn, b = spherePole y R i sgn` for
`0 < R`. -/
theorem isSpherePole_iff_exists_spherePole {d : ℕ} {y b : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) :
    IsSpherePole y R b ↔ ∃ (i : Fin d) (sgn : Bool), b = spherePole y R i sgn := by
  have hcoord_le : ∀ x ∈ Metric.sphere y R, ∀ i : Fin d, (x i - y i) ^ 2 ≤ R ^ 2 := fun x hx i ↦
    (sum_sq_sub_eq_of_mem_sphere hx) ▸ Finset.single_le_sum (f := fun j ↦ (x j - y j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  refine ⟨?_, ?_⟩
  · rintro ⟨hb, i, hmin | hmax⟩
    · refine ⟨i, false, eq_spherePole_of_coord_eq hb (sgn := false) ?_⟩
      have hp := hmin (spherePole y R i false) (spherePole_mem_sphere y hR.le i false)
      simp only [spherePole_apply, ↓reduceIte, Bool.false_eq_true] at hp ⊢
      nlinarith [hcoord_le b hb i]
    · refine ⟨i, true, eq_spherePole_of_coord_eq hb (sgn := true) ?_⟩
      have hp := hmax (spherePole y R i true) (spherePole_mem_sphere y hR.le i true)
      simp only [spherePole_apply, ↓reduceIte] at hp ⊢; nlinarith [hcoord_le b hb i]
  · rintro ⟨i, sgn, rfl⟩
    refine ⟨spherePole_mem_sphere y hR.le i sgn, i, ?_⟩
    have hbound : ∀ x ∈ Metric.sphere y R, |x i - y i| ≤ R := fun x hx ↦ by
      have hi_le := hcoord_le x hx i; rw [← sq_abs] at hi_le; nlinarith [abs_nonneg (x i - y i)]
    cases sgn
    · left; intro x hx; have hx' := (abs_le.mp (hbound x hx)).1
      simp only [spherePole_apply, ↓reduceIte, Bool.false_eq_true]; linarith
    · right; intro x hx; have hx' := (abs_le.mp (hbound x hx)).2
      simp only [spherePole_apply, ↓reduceIte]; linarith

/-- A sphere of positive radius `R > 0` in `ℝᵈ` has exact cardinality `2 * d` of poles. -/
theorem ncard_isSpherePole {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    {b | IsSpherePole y R b}.ncard = 2 * d := by
  have hset : {b | IsSpherePole y R b} =
      Set.range (fun p : Fin d × Bool ↦ spherePole y R p.1 p.2) := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists,
      isSpherePole_iff_exists_spherePole hR, eq_comm]
  have hinj : Function.Injective (fun p : Fin d × Bool ↦ spherePole y R p.1 p.2) := by
    intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h; obtain ⟨rfl, rfl⟩ := (spherePole_inj hR).mp h; rfl
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

private noncomputable def chooseSliceCoord {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (j : Fin d) (sgn : Bool) : ℤ := by
  classical
  exact if h : ∃ m : ℤ, (∃ x ∈ S, x j = (m : ℝ)) ∧
      ∀ x ∈ S, (if sgn then 1 else -1 : ℝ) * x j ≤ (if sgn then 1 else -1 : ℝ) * (m : ℝ)
    then Classical.choose h else 0

private noncomputable def slicePerm {d : ℕ} (i : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.swap ⟨0, i.pos⟩ i

private noncomputable def sliceCoords {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) : ℕ → (Fin d → ℤ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
    if hk : k < d then
      let prev := sliceCoords y R i sgn k
      let S := Metric.closedBall y R ∩
        {x : EuclideanSpace ℝ (Fin d) | x ∈ ZLattice.stdEuclideanLattice d ∧
          ∀ t : Fin d, (t : ℕ) < k → x (slicePerm i t) = (prev (slicePerm i t) : ℝ)}
      Function.update prev (slicePerm i ⟨k, hk⟩) (chooseSliceCoord S (slicePerm i ⟨k, hk⟩) sgn)
    else sliceCoords y R i sgn k

/-- Canonical constructive integer lattice point near the `(i, sgn)`-pole of `Metric.closedBall y R`
obtained by greedy coordinate-by-coordinate slicing starting at coordinate `i`. -/
noncomputable def nearbySphereIntPoint {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ (sliceCoords y R i sgn d j : ℝ))

private lemma nearbySphereIntPoint_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) (j : Fin d) :
    nearbySphereIntPoint y R i sgn j = (sliceCoords y R i sgn d j : ℝ) := rfl

/-- `nearbySphereIntPoint y R i sgn` always belongs to `ℤᵈ`. -/
theorem nearbySphereIntPoint_mem_lattice {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) :
    nearbySphereIntPoint y R i sgn ∈
      (ZLattice.stdEuclideanLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [SetLike.mem_coe, ZLattice.mem_stdEuclideanLattice_iff]
  exact fun j ↦ ⟨sliceCoords y R i sgn d j, rfl⟩

private lemma chooseSliceCoord_spec {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ Metric.closedBall y R ∩
      (ZLattice.stdEuclideanLattice d : Set (EuclideanSpace ℝ (Fin d))))
    (hSne : S.Nonempty) (j : Fin d) (sgn : Bool) :
    (∃ x ∈ S, x j = (chooseSliceCoord S j sgn : ℝ)) ∧
      ∀ x ∈ S, (if sgn then 1 else -1 : ℝ) * x j ≤
        (if sgn then 1 else -1 : ℝ) * (chooseSliceCoord S j sgn : ℝ) := by
  classical
  have hdisc : DiscreteTopology (ZLattice.stdEuclideanLattice d).toAddSubgroup :=
    ZLattice.instDiscreteTopologyStdEuclideanLattice d
  have hfin : S.Finite := ((ZLattice.stdEuclideanLattice d).toAddSubgroup.finite_inter
    Metric.isBounded_closedBall).subset hS
  obtain ⟨x₀, hx₀S, hx₀max⟩ := Set.exists_max_image S
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (if sgn then 1 else -1 : ℝ) * x j) hfin hSne
  obtain ⟨m₀, hm₀⟩ := (ZLattice.mem_stdEuclideanLattice_iff.mp (hS hx₀S).2) j
  have hex : ∃ m : ℤ, (∃ x ∈ S, x j = (m : ℝ)) ∧
      ∀ x ∈ S, (if sgn then 1 else -1 : ℝ) * x j ≤ (if sgn then 1 else -1 : ℝ) * (m : ℝ) :=
    ⟨m₀, ⟨x₀, hx₀S, hm₀⟩, fun x hx ↦ by rw [← hm₀]; exact hx₀max x hx⟩
  rw [chooseSliceCoord, dite_eq_left hex]; exact Classical.choose_spec hex

private noncomputable def slicePrefixSet {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall y R ∩ {x : EuclideanSpace ℝ (Fin d) | x ∈ ZLattice.stdEuclideanLattice d ∧
    ∀ t : Fin d, (t : ℕ) < k → x (slicePerm i t) = (sliceCoords y R i sgn k (slicePerm i t) : ℝ)}

private lemma slicePrefixSet_subset {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) (k : ℕ) :
    slicePrefixSet y R i sgn k ⊆
      Metric.closedBall y R ∩ (ZLattice.stdEuclideanLattice d : Set (EuclideanSpace ℝ (Fin d))) :=
  fun _ hx ↦ ⟨hx.1, hx.2.1⟩

private lemma sliceCoords_succ_of_lt {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) {k : ℕ} (hk : k < d) :
    sliceCoords y R i sgn (k + 1) =
      Function.update (sliceCoords y R i sgn k) (slicePerm i ⟨k, hk⟩)
        (chooseSliceCoord (slicePrefixSet y R i sgn k) (slicePerm i ⟨k, hk⟩) sgn) := by
  rw [sliceCoords, dite_eq_left hk]; rfl

private lemma sliceCoords_eq_of_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) {k m : ℕ} (hkm : k ≤ m) {t : Fin d} (ht : (t : ℕ) < k) :
    sliceCoords y R i sgn m (slicePerm i t) = sliceCoords y R i sgn k (slicePerm i t) := by
  induction m with
  | zero => have hk0 : k = 0 := Nat.le_zero.mp hkm; subst hk0; exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · have hkm' := Nat.lt_succ_iff.mp hlt
      by_cases hm : m < d
      · rw [sliceCoords_succ_of_lt y R i sgn hm]
        have hne : slicePerm i t ≠ slicePerm i ⟨m, hm⟩ := fun h ↦ by
          have : (t : ℕ) = m := congrArg Fin.val ((slicePerm i).injective h); omega
        rw [Function.update_of_ne hne, ih hkm']
      · rw [sliceCoords, dite_eq_right hm, ih hkm']

private noncomputable def prefixCoordSqSum {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (k : ℕ) (p0 : Fin d → ℤ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin d ↦ (t : ℕ) < k),
    ((p0 (slicePerm i t) : ℝ) - y (slicePerm i t)) ^ 2

private lemma rounding_witness_exists {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR_nonneg : 0 ≤ R) (i : Fin d) (sgn : Bool) (k : ℕ) (hk : k < d) (p0 : Fin d → ℤ)
    (hr_sq : (d : ℝ) ≤ R ^ 2 - prefixCoordSqSum y i k p0) :
    ∃ x : EuclideanSpace ℝ (Fin d),
      x ∈ ZLattice.stdEuclideanLattice d ∧ dist x y ≤ R ∧
      (∀ t : Fin d, (t : ℕ) < k → x (slicePerm i t) = (p0 (slicePerm i t) : ℝ)) ∧
      Real.sqrt (R ^ 2 - prefixCoordSqSum y i k p0) - Real.sqrt d ≤
        (if sgn then 1 else -1 : ℝ) * (x (slicePerm i ⟨k, hk⟩) - y (slicePerm i ⟨k, hk⟩)) := by
  set rk : ℝ := Real.sqrt (R ^ 2 - prefixCoordSqSum y i k p0); set m : ℕ := d - k
  have hm_pos : 1 ≤ m := Nat.sub_pos_of_lt hk
  have hsm_ge : 1 ≤ Real.sqrt m := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast hm_pos)
  have hsm_le : Real.sqrt m ≤ Real.sqrt d := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d k)
  have hsd_rk : Real.sqrt d ≤ rk :=
    (Real.le_sqrt (Real.sqrt_nonneg d) (by linarith [Nat.cast_nonneg (α := ℝ) d])).mpr
      ((Real.sq_sqrt (Nat.cast_nonneg d)).symm ▸ hr_sq)
  have hrk_sq := Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d] :
    0 ≤ R ^ 2 - prefixCoordSqSum y i k p0)
  set s : ℝ := if sgn then 1 else -1
  have hs_sq : s ^ 2 = 1 := by cases sgn <;> simp [s]
  have hs_abs : |s| = 1 := by cases sgn <;> simp [s]
  let w : Fin d → ℝ := fun t ↦
    if (t : ℕ) = k then y (slicePerm i t) + s * (rk - Real.sqrt m / 2) else y (slicePerm i t)
  let q : Fin d → ℤ := fun t ↦ if (t : ℕ) < k then p0 (slicePerm i t) else ⌊w t + 1 / 2⌋
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ (q ((slicePerm i).symm j) : ℝ))
  have hx_perm : ∀ t : Fin d, x (slicePerm i t) = (q t : ℝ) := fun t ↦ by
    change (q ((slicePerm i).symm (slicePerm i t)) : ℝ) = (q t : ℝ); rw [Equiv.symm_apply_apply]
  have hprev : ∀ t : Fin d, (t : ℕ) < k → x (slicePerm i t) = (p0 (slicePerm i t) : ℝ) :=
    fun t ht ↦ by rw [hx_perm t]; simp [q, ht]
  have herr : ∀ t : Fin d, k ≤ (t : ℕ) → |(q t : ℝ) - w t| ≤ 1 / 2 := fun t ht ↦ by
    simp only [q, Nat.not_lt.mpr ht, ↓reduceIte]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (w t + 1 / 2)],
      by linarith [Int.floor_le (w t + 1 / 2)]⟩
  let tailFilter := Finset.univ.filter (fun t : Fin d ↦ k ≤ (t : ℕ))
  have hk_mem : (⟨k, hk⟩ : Fin d) ∈ tailFilter := by simp [tailFilter]
  have hbij : tailFilter.card = (Finset.Ico k d).card := Finset.card_bij (fun t _ ↦ (t : ℕ))
    (fun t ht ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
      by simp [tailFilter, (Finset.mem_Ico.mp hn).1], rfl⟩)
  have hcard_ge : tailFilter.card = m := hbij.trans (Nat.card_Ico k d)
  have hsum_tail : ∑ t ∈ tailFilter, (x (slicePerm i t) - y (slicePerm i t)) ^ 2 ≤ rk ^ 2 := by
    have hsplit := Finset.add_sum_erase tailFilter
      (fun t ↦ (x (slicePerm i t) - y (slicePerm i t)) ^ 2) hk_mem
    have hhead : (x (slicePerm i ⟨k, hk⟩) - y (slicePerm i ⟨k, hk⟩)) ^ 2 ≤
        (rk - Real.sqrt m / 2 + 1 / 2) ^ 2 := by
      rw [hx_perm ⟨k, hk⟩, ← sq_abs]
      have hdiff : (q ⟨k, hk⟩ : ℝ) - y (slicePerm i ⟨k, hk⟩) =
          ((q ⟨k, hk⟩ : ℝ) - w ⟨k, hk⟩) + s * (rk - Real.sqrt m / 2) := by
        simp only [w, ↓reduceIte]; ring
      have habs_s : |s * (rk - Real.sqrt m / 2)| = rk - Real.sqrt m / 2 := by
        rw [abs_mul, hs_abs, one_mul, abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (hdiff ▸ (abs_add_le _ _).trans (by linarith [herr ⟨k, hk⟩ le_rfl, habs_s])) 2
    have hterm : ∀ t ∈ tailFilter.erase ⟨k, hk⟩,
        (x (slicePerm i t) - y (slicePerm i t)) ^ 2 ≤ 1 / 4 := fun t ht ↦ by
      obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
      have hwt : w t = y (slicePerm i t) := by
        simp [w, show (t : ℕ) ≠ k from fun h ↦ hne (Fin.ext h)]
      rw [hx_perm t, ← hwt, ← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (herr t (Finset.mem_filter.mp ht').2) 2; linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_erase_of_mem hk_mem, hcard_ge, nsmul_eq_mul,
      Nat.cast_sub hm_pos, Nat.cast_one] at hsum_le
    have hident : (rk - Real.sqrt m / 2 + 1 / 2) ^ 2 + ((m : ℝ) - 1) / 4 =
        rk ^ 2 - (Real.sqrt m - 1) * (rk - Real.sqrt m / 2) := by
      linear_combination -(1 / 4 : ℝ) * Real.sq_sqrt (Nat.cast_nonneg m)
    have hprod := mul_nonneg (by linarith : 0 ≤ Real.sqrt m - 1)
      (by linarith : 0 ≤ rk - Real.sqrt m / 2)
    linarith
  have hdist : dist x y ≤ R := by
    have hnorm_sq : ‖x - y‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]
      rw [(Equiv.sum_comp (slicePerm i) (fun j ↦ (x j - y j) ^ 2)).symm,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin d ↦ (t : ℕ) < k)]
      have hhead : ∑ t ∈ Finset.univ.filter (fun t : Fin d ↦ (t : ℕ) < k),
            (x (slicePerm i t) - y (slicePerm i t)) ^ 2 = prefixCoordSqSum y i k p0 :=
        Finset.sum_congr rfl fun t ht ↦ by rw [hprev t (Finset.mem_filter.mp ht).2]
      rw [hhead, show Finset.univ.filter (fun t : Fin d ↦ ¬ (t : ℕ) < k) = tailFilter by
        ext t; simp [tailFilter]]; linarith
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_sq hR_nonneg]
    exact Real.sqrt_le_sqrt hnorm_sq
  have hcoord : rk - Real.sqrt d ≤ s * (x (slicePerm i ⟨k, hk⟩) - y (slicePerm i ⟨k, hk⟩)) := by
    rw [hx_perm ⟨k, hk⟩]; have herrk := abs_le.mp (herr ⟨k, hk⟩ le_rfl)
    have hprod_err : -1 / 2 ≤ s * ((q ⟨k, hk⟩ : ℝ) - w ⟨k, hk⟩) := by
      cases sgn <;> simp only [s, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] <;> linarith
    have hs_diff : s * ((q ⟨k, hk⟩ : ℝ) - y (slicePerm i ⟨k, hk⟩)) =
        s * ((q ⟨k, hk⟩ : ℝ) - w ⟨k, hk⟩) + (rk - Real.sqrt m / 2) := by
      simp only [w, ↓reduceIte]; linear_combination (rk - Real.sqrt m / 2) * hs_sq
    have := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast i.pos : (1 : ℝ) ≤ d)
    linarith
  exact ⟨x, ZLattice.mem_stdEuclideanLattice_iff.mpr fun j ↦ ⟨q ((slicePerm i).symm j), rfl⟩,
    hdist, hprev, hcoord⟩

private lemma slicePrefixSet_nonempty {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    ∀ k : ℕ, k ≤ d → (slicePrefixSet y R i sgn k).Nonempty
  | 0, _ => by
    have hr_sq : (d : ℝ) ≤ R ^ 2 - prefixCoordSqSum y i 0 (fun _ ↦ 0) := by
      simp only [prefixCoordSqSum, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, sub_zero]
      exact (Real.sq_sqrt (Nat.cast_nonneg d)).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg d) hR 2
    obtain ⟨x, hxL, hdist, _, _⟩ :=
      rounding_witness_exists y ((Real.sqrt_nonneg d).trans hR) i sgn 0 i.pos (fun _ ↦ 0) hr_sq
    exact ⟨x, Metric.mem_closedBall.mpr hdist, hxL, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    have hk_lt : k < d := hk
    obtain ⟨x, hxS, hxj⟩ := (chooseSliceCoord_spec (slicePrefixSet_subset y R i sgn k)
      (slicePrefixSet_nonempty y hR i sgn k hk_lt.le) (slicePerm i ⟨k, hk_lt⟩) sgn).1
    refine ⟨x, hxS.1, hxS.2.1, fun t ht ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht_lt | ht_eq
    · rw [sliceCoords_eq_of_le y R i sgn (Nat.le_succ k) ht_lt]; exact hxS.2.2 t ht_lt
    · have ht' : t = ⟨k, hk_lt⟩ := Fin.ext ht_eq; subst ht'
      rw [sliceCoords_succ_of_lt y R i sgn hk_lt, Function.update_self]; exact hxj

/-- Distance from `nearbySphereIntPoint y R i sgn` to the center `y` is at most `R` when
`√d ≤ R`. -/
theorem dist_nearbySphereIntPoint_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    dist (nearbySphereIntPoint y R i sgn) y ≤ R := by
  obtain ⟨x, hxS⟩ := slicePrefixSet_nonempty y hR i sgn d le_rfl
  have heq : nearbySphereIntPoint y R i sgn = x := by
    ext j; have hj := hxS.2.2 ((slicePerm i).symm j) (by simp)
    rw [Equiv.apply_symm_apply] at hj; exact hj.symm
  exact heq ▸ Metric.mem_closedBall.mp hxS.1

private noncomputable def residualSq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (i : Fin d) (sgn : Bool) (k : ℕ) : ℝ :=
  R ^ 2 - prefixCoordSqSum y i k (sliceCoords y R i sgn d)

private lemma residualSq_nonneg {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) (k : ℕ) :
    0 ≤ residualSq y R i sgn k := by
  have hnorm_sq : ‖nearbySphereIntPoint y R i sgn - y‖ ^ 2 ≤ R ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (dist_nearbySphereIntPoint_le y hR i sgn) 2
  have hsum_le : prefixCoordSqSum y i k (sliceCoords y R i sgn d) ≤
      ‖nearbySphereIntPoint y R i sgn - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]
    rw [(Equiv.sum_comp (slicePerm i) (fun j ↦ (nearbySphereIntPoint y R i sgn j - y j) ^ 2)).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  rw [residualSq]; linarith

private lemma slice_step_coord_ge {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) {k : ℕ} (hk : k < d)
    (hdsq : (d : ℝ) ≤ residualSq y R i sgn k) :
    Real.sqrt (residualSq y R i sgn k) - Real.sqrt d ≤ (if sgn then 1 else -1 : ℝ) *
      (nearbySphereIntPoint y R i sgn (slicePerm i ⟨k, hk⟩) - y (slicePerm i ⟨k, hk⟩)) := by
  obtain ⟨x, hxL, hdist, hprev, hcoord⟩ := rounding_witness_exists y
    ((Real.sqrt_nonneg d).trans hR) i sgn k hk (sliceCoords y R i sgn d) hdsq
  have hx_mem : x ∈ slicePrefixSet y R i sgn k := ⟨Metric.mem_closedBall.mpr hdist, hxL,
    fun t ht ↦ by rw [hprev t ht, sliceCoords_eq_of_le y R i sgn hk.le ht]⟩
  have hmax := (chooseSliceCoord_spec (slicePrefixSet_subset y R i sgn k)
    (slicePrefixSet_nonempty y hR i sgn k hk.le) (slicePerm i ⟨k, hk⟩) sgn).2 x hx_mem
  have hp_eq : nearbySphereIntPoint y R i sgn (slicePerm i ⟨k, hk⟩) =
      (chooseSliceCoord (slicePrefixSet y R i sgn k) (slicePerm i ⟨k, hk⟩) sgn : ℝ) := by
    rw [nearbySphereIntPoint_apply, sliceCoords_eq_of_le y R i sgn (Nat.succ_le_of_lt hk)
      (Nat.lt_succ_self k), sliceCoords_succ_of_lt y R i sgn hk, Function.update_self]
  rw [residualSq, hp_eq]
  have hs_eq : (if sgn then 1 else -1 : ℝ) * (x (slicePerm i ⟨k, hk⟩) - y (slicePerm i ⟨k, hk⟩)) ≤
      (if sgn then 1 else -1 : ℝ) *
        ((chooseSliceCoord (slicePrefixSet y R i sgn k) (slicePerm i ⟨k, hk⟩) sgn : ℝ) -
          y (slicePerm i ⟨k, hk⟩)) := by rw [mul_sub, mul_sub]; linarith
  exact hcoord.trans hs_eq

private lemma slice_rad_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    ∀ k : ℕ, k ≤ d → Real.sqrt (residualSq y R i sgn k) ≤ iteratedSliceRadius (Real.sqrt d) R k
  | 0, _ => by simp [residualSq, prefixCoordSqSum, Real.sqrt_sq ((Real.sqrt_nonneg d).trans hR)]
  | k + 1, hk_le => by
    have hk_lt : k < d := hk_le; have ih_rad := slice_rad_le y hR i sgn k hk_lt.le
    have hc_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr i.pos)
    have hfilter : Finset.univ.filter (fun t : Fin d ↦ (t : ℕ) < k + 1) =
        insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun t : Fin d ↦ (t : ℕ) < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hres_succ : residualSq y R i sgn (k + 1) = residualSq y R i sgn k -
        (nearbySphereIntPoint y R i sgn (slicePerm i ⟨k, hk_lt⟩) -
          y (slicePerm i ⟨k, hk_lt⟩)) ^ 2 := by
      rw [residualSq, residualSq, prefixCoordSqSum, prefixCoordSqSum, hfilter,
        Finset.sum_insert (by simp)]; simp_rw [← nearbySphereIntPoint_apply]; ring
    rw [Real.sqrt_le_left (hc_pos.le.trans (le_iteratedSliceRadius hc_pos hR (k + 1)))]
    by_cases hdsq : (d : ℝ) ≤ residualSq y R i sgn k
    · have hcoord_k := slice_step_coord_ge y hR i sgn hk_lt hdsq
      set rk := Real.sqrt (residualSq y R i sgn k)
      have hrk_ge := (Real.le_sqrt (Real.sqrt_nonneg d) (residualSq_nonneg y hR i sgn k)).mpr
        ((Real.sq_sqrt (Nat.cast_nonneg d)).symm ▸ hdsq)
      have hrk_sq := Real.sq_sqrt (residualSq_nonneg y hR i sgn k)
      set s : ℝ := if sgn then 1 else -1; have hs_sq : s ^ 2 = 1 := by cases sgn <;> simp [s]
      have hdiff_sq : (rk - Real.sqrt d) ^ 2 ≤ (nearbySphereIntPoint y R i sgn
          (slicePerm i ⟨k, hk_lt⟩) - y (slicePerm i ⟨k, hk_lt⟩)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by linarith) hcoord_k 2; rwa [mul_pow, hs_sq, one_mul] at h1
      rw [iteratedSliceRadius_sq hc_pos hR k, Real.sq_sqrt (Nat.cast_nonneg d)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), hc_pos.le]
    · push Not at hdsq
      have hle_d : residualSq y R i sgn (k + 1) ≤ (d : ℝ) := by
        rw [hres_succ]; linarith [sq_nonneg (nearbySphereIntPoint y R i sgn
          (slicePerm i ⟨k, hk_lt⟩) - y (slicePerm i ⟨k, hk_lt⟩))]
      calc residualSq y R i sgn (k + 1) ≤ (d : ℝ) := hle_d
        _ = Real.sqrt d ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg d)).symm
        _ ≤ iteratedSliceRadius (Real.sqrt d) R (k + 1) ^ 2 :=
          pow_le_pow_left₀ hc_pos.le (le_iteratedSliceRadius hc_pos hR (k + 1)) 2

/-- The `i`-th coordinate of `nearbySphereIntPoint y R i sgn` satisfies
`R - √d ≤ ±(pᵢ - yᵢ)` when `√d ≤ R`. -/
theorem sub_sqrt_le_signed_coord_nearbySphereIntPoint {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    R - Real.sqrt d ≤
      (if sgn then 1 else -1 : ℝ) * (nearbySphereIntPoint y R i sgn i - y i) := by
  have hdsq : (d : ℝ) ≤ residualSq y R i sgn 0 := by
    simp only [residualSq, prefixCoordSqSum, Nat.not_lt_zero, Finset.filter_false,
      Finset.sum_empty, sub_zero]
    exact (Real.sq_sqrt (Nat.cast_nonneg d)).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg d) hR 2
  have hres0 : Real.sqrt (residualSq y R i sgn 0) = R := by
    simp [residualSq, prefixCoordSqSum, Real.sqrt_sq ((Real.sqrt_nonneg d).trans hR)]
  have hcoord := slice_step_coord_ge y hR i sgn i.pos hdsq
  rwa [hres0, show slicePerm i ⟨0, i.pos⟩ = i by simp [slicePerm]] at hcoord

/-- Distance from `nearbySphereIntPoint y R i sgn` to `spherePole y R i sgn` is at most
`√(2 √d R)` when `√d ≤ R`. -/
theorem dist_nearbySphereIntPoint_spherePole_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    dist (nearbySphereIntPoint y R i sgn) (spherePole y R i sgn) ≤
      Real.sqrt (2 * Real.sqrt d * R) := by
  set p := nearbySphereIntPoint y R i sgn; have hR_nonneg : 0 ≤ R := (Real.sqrt_nonneg d).trans hR
  have hp_coord := sub_sqrt_le_signed_coord_nearbySphereIntPoint y hR i sgn
  have hnorm_sq : ‖p - y‖ ^ 2 ≤ R ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (dist_nearbySphereIntPoint_le y hR i sgn) 2
  set s : ℝ := if sgn then 1 else -1; have hs_sq : s ^ 2 = 1 := by cases sgn <;> simp [s]
  have hs_mul_R : s * R = if sgn then R else -R := by cases sgn <;> simp [s]
  have hdiff_sq :
      ‖p - spherePole y R i sgn‖ ^ 2 = ‖p - y‖ ^ 2 + R ^ 2 - 2 * R * (s * (p i - y i)) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun j ↦ (p j - spherePole y R i sgn j) ^ 2) (Finset.mem_univ i)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun j ↦ (p j - y j) ^ 2) (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, (p j - spherePole y R i sgn j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (p j - y j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    have hi_term : (p i - spherePole y R i sgn i) ^ 2 =
        (p i - y i) ^ 2 + R ^ 2 - 2 * R * (s * (p i - y i)) := by
      simp only [spherePole_apply, ↓reduceIte]; rw [← hs_mul_R]; linear_combination R ^ 2 * hs_sq
    linarith
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [hdiff_sq]; nlinarith)

/-- Gap bound `R - dist (nearbySphereIntPoint y R i sgn) y ≤ 2 √d (2 √d / R)^(1 - 1 / 2^(d - 1))`
when `√d ≤ R`. -/
theorem sub_dist_nearbySphereIntPoint_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    R - dist (nearbySphereIntPoint y R i sgn) y ≤
      2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) := by
  have hc_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr i.pos)
  have hres_eq : residualSq y R i sgn d = R ^ 2 - dist (nearbySphereIntPoint y R i sgn) y ^ 2 := by
    rw [residualSq, prefixCoordSqSum, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply]; simp_rw [← nearbySphereIntPoint_apply]
    rw [show Finset.univ.filter (fun t : Fin d ↦ (t : ℕ) < d) = Finset.univ by ext t; simp,
      (Equiv.sum_comp (slicePerm i) (fun j ↦ (nearbySphereIntPoint y R i sgn j - y j) ^ 2)).symm]
  have hres_sq_le : R ^ 2 - dist (nearbySphereIntPoint y R i sgn) y ^ 2 ≤
      iteratedSliceRadius (Real.sqrt d) R d ^ 2 := hres_eq ▸
    (Real.sqrt_le_left (hc_pos.le.trans (le_iteratedSliceRadius hc_pos hR d))).mp
      (slice_rad_le y hR i sgn d le_rfl)
  have hdist_ge : Real.sqrt (R ^ 2 - iteratedSliceRadius (Real.sqrt d) R d ^ 2) ≤
      dist (nearbySphereIntPoint y R i sgn) y := by
    rw [← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt (by linarith)
  linarith [sub_sqrt_sq_sub_iteratedSliceRadius_sq_le_rpow hc_pos hR i.pos]

/-- Distance from `nearbySphereIntPoint y R i sgn` to `Metric.sphere y R` is at most
`2 √d (2 √d / R)^(1 - 1 / 2^(d - 1))` when `√d ≤ R`. -/
theorem exists_mem_sphere_dist_nearbySphereIntPoint_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    ∃ q ∈ Metric.sphere y R, dist (nearbySphereIntPoint y R i sgn) q ≤
      2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) := by
  set p := nearbySphereIntPoint y R i sgn; have hR_nonneg : 0 ≤ R := (Real.sqrt_nonneg d).trans hR
  have hdist_le := dist_nearbySphereIntPoint_le y hR i sgn
  have hgap := sub_dist_nearbySphereIntPoint_le y hR i sgn
  by_cases hpy : p = y
  · refine ⟨spherePole y R i sgn, spherePole_mem_sphere y hR_nonneg i sgn, ?_⟩
    rw [hpy, dist_comm, Metric.mem_sphere.mp (spherePole_mem_sphere y hR_nonneg i sgn)]
    have hgap' : R - dist p y ≤ _ := hgap; rwa [hpy, dist_self, sub_zero] at hgap'
  · have hpos : 0 < dist p y := dist_pos.mpr hpy
    let q : EuclideanSpace ℝ (Fin d) := y + (R / dist p y) • (p - y)
    have hq_mem : q ∈ Metric.sphere y R := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hR_nonneg hpos.le), ← dist_eq_norm, div_mul_cancel₀ _ hpos.ne']
    have hpq : dist p q = R - dist p y := by
      rw [dist_eq_norm, show p - q = (1 - R / dist p y) • (p - y) by simp only [q]; module,
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm,
        abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hpos).mpr (by linarith)))]
      calc -(1 - R / dist p y) * dist p y = R / dist p y * dist p y - dist p y := by ring
        _ = R - dist p y := by rw [div_mul_cancel₀ _ hpos.ne']
    exact ⟨q, hq_mem, hpq.symm ▸ hgap⟩

/-- `Metric.infDist (nearbySphereIntPoint y R i sgn) (Metric.sphere y R)` is at most
`2 √d (2 √d / R)^(1 - 1 / 2^(d - 1))` when `√d ≤ R`. -/
theorem infDist_nearbySphereIntPoint_sphere_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d ≤ R) (i : Fin d) (sgn : Bool) :
    Metric.infDist (nearbySphereIntPoint y R i sgn) (Metric.sphere y R) ≤
      2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) := by
  obtain ⟨q, hq_mem, hq_dist⟩ := exists_mem_sphere_dist_nearbySphereIntPoint_le y hR i sgn
  exact (Metric.infDist_le_dist_of_mem hq_mem).trans hq_dist

/-- **Nearby Integer Points**: for `1 ≤ d`, `√d ≤ R`,
and every pole `b` of `Metric.sphere y R`, there exists an integer lattice point `p ∈ ℤᵈ` at
distance at most `R` from `y`, at most `√(2 √d R)` from `b`, and at most
`2 √d (2 √d / R)^(1 - 1 / 2^(d - 1))` from the sphere `Metric.sphere y R`. -/
theorem nearby_integer_points {d : ℕ} (hd : 1 ≤ d) {y b : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : Real.sqrt d ≤ R) (hb : IsSpherePole y R b) :
    ∃ p ∈ (ZLattice.stdEuclideanLattice d : Set (EuclideanSpace ℝ (Fin d))),
      dist p y ≤ R ∧ dist p b ≤ Real.sqrt (2 * Real.sqrt d * R) ∧
      R - dist p y ≤ 2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) ∧
      Metric.infDist p (Metric.sphere y R) ≤
        2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) ∧
      ∃ q ∈ Metric.sphere y R,
        dist p q ≤ 2 * Real.sqrt d * (2 * Real.sqrt d / R) ^ (1 - (1 : ℝ) / 2 ^ (d - 1)) := by
  have hR_pos : 0 < R := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).trans_le hR
  obtain ⟨i, sgn, rfl⟩ := (isSpherePole_iff_exists_spherePole hR_pos).mp hb
  exact ⟨nearbySphereIntPoint y R i sgn, nearbySphereIntPoint_mem_lattice y R i sgn,
    dist_nearbySphereIntPoint_le y hR i sgn, dist_nearbySphereIntPoint_spherePole_le y hR i sgn,
    sub_dist_nearbySphereIntPoint_le y hR i sgn, infDist_nearbySphereIntPoint_sphere_le y hR i sgn,
    exists_mem_sphere_dist_nearbySphereIntPoint_le y hR i sgn⟩

/-! ### Directional Cones, Poles and Cones, and Hemisphere Separation -/

/-- The directional cone with apex `y`, direction `dir`, and half-angle `θ₀`: the set of points
`v` such that the unoriented angle between `v - y` and `dir` is at most `θ₀`. -/
@[expose] noncomputable def directionalCone {d : ℕ} (y dir : EuclideanSpace ℝ (Fin d))
    (θ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | InnerProductGeometry.angle (v - y) dir ≤ θ₀}

/-- Definitional formula for `directionalCone`. -/
theorem directionalCone_def {d : ℕ} (y dir : EuclideanSpace ℝ (Fin d)) (θ₀ : ℝ) :
    directionalCone y dir θ₀ = {v | InnerProductGeometry.angle (v - y) dir ≤ θ₀} := rfl

/-- Membership characterization of `directionalCone`. -/
@[simp, grind =]
theorem mem_directionalCone_iff {d : ℕ} {y dir v : EuclideanSpace ℝ (Fin d)} {θ₀ : ℝ} :
    v ∈ directionalCone y dir θ₀ ↔ InnerProductGeometry.angle (v - y) dir ≤ θ₀ := Iff.rfl

/-- Cosine inner-product characterization of `directionalCone` for nonzero vectors and
`0 ≤ θ₀ ≤ π`. -/
theorem mem_directionalCone_iff_cos_le_inner {d : ℕ} {y dir v : EuclideanSpace ℝ (Fin d)} {θ₀ : ℝ}
    (hv : v ≠ y) (hdir : dir ≠ 0) (hθ₀ : 0 ≤ θ₀) (hθπ : θ₀ ≤ Real.pi) :
    v ∈ directionalCone y dir θ₀ ↔ Real.cos θ₀ * ‖v - y‖ * ‖dir‖ ≤ inner ℝ (v - y) dir := by
  have hprod_pos : 0 < ‖v - y‖ * ‖dir‖ :=
    mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) (norm_pos_iff.mpr hdir)
  rw [mem_directionalCone_iff,
    (Real.strictAntiOn_cos.le_iff_ge ⟨hθ₀, hθπ⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).symm,
    InnerProductGeometry.cos_angle, le_div_iff₀ hprod_pos, mul_assoc]

/-- When `√d < R`, `nearbySphereIntPoint y R i sgn` is distinct from the sphere center `y`. -/
theorem nearbySphereIntPoint_ne_center {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : Real.sqrt d < R) (i : Fin d) (sgn : Bool) :
    nearbySphereIntPoint y R i sgn ≠ y := fun heq ↦ by
  have hcoord := sub_sqrt_le_signed_coord_nearbySphereIntPoint y hR.le i sgn
  rw [heq, sub_self, mul_zero] at hcoord; linarith

private lemma cos_arccos_one_div_three_sqrt {d : ℕ} (hd : 1 ≤ d) :
    Real.cos (Real.arccos (1 / (3 * Real.sqrt d))) = 1 / (3 * Real.sqrt d) := by
  have hsd : 1 ≤ Real.sqrt d := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hc0 : 0 ≤ 1 / (3 * Real.sqrt d) := by positivity
  exact Real.cos_arccos (by linarith) ((div_le_one (by positivity)).mpr (by linarith))

private lemma signed_dir_coord_eq_abs {d : ℕ} (dir : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (if decide (0 ≤ dir i) then 1 else -1 : ℝ) * dir i = |dir i| := by
  by_cases h0 : 0 ≤ dir i <;> [simp [h0, abs_of_nonneg h0];
    simp [h0, abs_of_neg (lt_of_not_ge h0)]]

private lemma spherePole_mem_cone_of_max {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR_pos : 0 < R) {dir : EuclideanSpace ℝ (Fin d)} (hdir : dir ≠ 0) {i : Fin d}
    (hdir_abs_ge : ‖dir‖ / Real.sqrt d ≤ |dir i|) :
    let sgn := decide (0 ≤ dir i)
    spherePole y R i sgn ∈ directionalCone y dir (Real.arccos (1 / (3 * Real.sqrt d))) := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr i.pos)
  set sgn : Bool := decide (0 ≤ dir i); set s : ℝ := if sgn then 1 else -1
  have hpole_ne : spherePole y R i sgn ≠ y := by
    rw [← dist_pos, Metric.mem_sphere.mp (spherePole_mem_sphere y hR_pos.le i sgn)]; exact hR_pos
  rw [mem_directionalCone_iff_cos_le_inner hpole_ne hdir (Real.arccos_nonneg _)
      (Real.arccos_le_pi _), cos_arccos_one_div_three_sqrt i.pos]
  have hpole_norm : ‖spherePole y R i sgn - y‖ = R := by
    rw [← dist_eq_norm]; exact Metric.mem_sphere.mp (spherePole_mem_sphere y hR_pos.le i sgn)
  have hpole_inner : inner ℝ (spherePole y R i sgn - y) dir = R * |dir i| := by
    rw [spherePole_def, add_sub_cancel_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
      show (if sgn then R else -R) = s * R by by_cases h : sgn <;> simp [s, h]]
    calc s * R * dir i = R * (s * dir i) := by ring
      _ = R * |dir i| := by rw [signed_dir_coord_eq_abs dir i]
  rw [hpole_norm, hpole_inner]
  calc 1 / (3 * Real.sqrt d) * R * ‖dir‖ = (1 / 3) * (R * (‖dir‖ / Real.sqrt d)) := by ring
    _ ≤ 1 * (R * (‖dir‖ / Real.sqrt d)) := mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg hR_pos.le (div_nonneg (norm_nonneg _) hsd_pos.le))
    _ ≤ R * |dir i| := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hdir_abs_ge hR_pos.le

private lemma nearbySphereIntPoint_mem_cone_of_max {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : (18 * (d : ℝ) - 1 / 2) * Real.sqrt d ≤ R) {dir : EuclideanSpace ℝ (Fin d)}
    (hdir : dir ≠ 0) {i : Fin d} (hdir_abs_ge : ‖dir‖ / Real.sqrt d ≤ |dir i|) :
    let sgn := decide (0 ≤ dir i)
    nearbySphereIntPoint y R i sgn ∈
      directionalCone y dir (Real.arccos (1 / (3 * Real.sqrt d))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr i.pos
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsd_ge_one : 1 ≤ Real.sqrt d :=
    Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by exact_mod_cast i.pos)
  have hd_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have hR_gt_sd : Real.sqrt d < R :=
    (by nlinarith : Real.sqrt d < (18 * (d : ℝ) - 1 / 2) * Real.sqrt d).trans_le hR
  set sgn : Bool := decide (0 ≤ dir i); set s : ℝ := if sgn then 1 else -1
  set p := nearbySphereIntPoint y R i sgn
  rw [mem_directionalCone_iff_cos_le_inner (nearbySphereIntPoint_ne_center y hR_gt_sd i sgn) hdir
      (Real.arccos_nonneg _) (Real.arccos_le_pi _), cos_arccos_one_div_three_sqrt i.pos]
  let e : EuclideanSpace ℝ (Fin d) := s • EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
    by_cases h : sgn <;> simp [s, h]
  have he_inner : ∀ v : EuclideanSpace ℝ (Fin d), inner ℝ v e = s * v i := fun v ↦ by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  set t : ℝ := inner ℝ (p - y) e; set vPerp : EuclideanSpace ℝ (Fin d) := (p - y) - t • e
  have ht_ge : R - Real.sqrt d ≤ t := by
    rw [show t = s * (p i - y i) by simpa [t] using he_inner (p - y)]
    exact sub_sqrt_le_signed_coord_nearbySphereIntPoint y hR_gt_sd.le i sgn
  have ht_pos : 0 < t := by linarith
  have hv_orth : inner ℝ vPerp e = 0 := by
    simp only [vPerp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm,
      one_pow, mul_one, t]; ring
  have hpyth : ‖p - y‖ ^ 2 = t ^ 2 + ‖vPerp‖ ^ 2 := by
    rw [show p - y = t • e + vPerp by simp [vPerp], norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      he_norm, mul_one, sq_abs, real_inner_smul_left, real_inner_comm, hv_orth, mul_zero,
      mul_zero, add_zero]
  have hp_dist : ‖p - y‖ ^ 2 ≤ R ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (dist_nearbySphereIntPoint_le y hR_gt_sd.le i sgn) 2
  have hv_sq_le : ‖vPerp‖ ^ 2 ≤ 2 * Real.sqrt d * R - d := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ R - Real.sqrt d) ht_ge 2
    nlinarith [Real.sq_sqrt hd_pos.le]
  have hquad_margin : 4 * (d : ℝ) * (2 * Real.sqrt d * R - d) ≤ (R - Real.sqrt d) ^ 2 := by
    set Δ : ℝ := R - (18 * (d : ℝ) - 1 / 2) * Real.sqrt d
    have hΔ : 0 ≤ Δ := sub_nonneg.mpr hR
    have hsd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
    have hident : (R - Real.sqrt d) ^ 2 - 4 * (d : ℝ) * (2 * Real.sqrt d * R - d) = Δ ^ 2 +
        (28 * (d : ℝ) - 3) * Real.sqrt d * Δ +
        (180 * (d : ℝ) ^ 3 - 46 * (d : ℝ) ^ 2 + 9 / 4 * (d : ℝ)) := by
      rw [show R = (18 * (d : ℝ) - 1 / 2) * Real.sqrt d + Δ by ring]
      calc ((18 * (d : ℝ) - 1 / 2) * Real.sqrt d + Δ - Real.sqrt d) ^ 2 -
            4 * (d : ℝ) * (2 * Real.sqrt d * ((18 * (d : ℝ) - 1 / 2) * Real.sqrt d + Δ) - d)
          = Δ ^ 2 + (28 * (d : ℝ) - 3) * Real.sqrt d * Δ + (180 * (d : ℝ) ^ 2 - 50 * (d : ℝ) +
              9 / 4) * Real.sqrt d ^ 2 + 4 * (d : ℝ) ^ 2 := by ring
        _ = _ := by rw [hsd_sq]; ring
    have ht1 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 28 * (d : ℝ) - 3) hsd_pos.le) hΔ
    have ht2 : 0 ≤ 180 * (d : ℝ) ^ 3 - 46 * (d : ℝ) ^ 2 + 9 / 4 * (d : ℝ) := by nlinarith
    linarith [sq_nonneg Δ]
  have hv_bound : 2 * Real.sqrt d * ‖vPerp‖ ≤ t := by
    have hsq_le : (2 * Real.sqrt d * ‖vPerp‖) ^ 2 ≤ t ^ 2 := calc
      (2 * Real.sqrt d * ‖vPerp‖) ^ 2 = 4 * Real.sqrt d ^ 2 * ‖vPerp‖ ^ 2 := by ring
      _ = 4 * (d : ℝ) * ‖vPerp‖ ^ 2 := by rw [Real.sq_sqrt hd_pos.le]
      _ ≤ 4 * (d : ℝ) * (2 * Real.sqrt d * R - d) := by gcongr
      _ ≤ (R - Real.sqrt d) ^ 2 := hquad_margin
      _ ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht_ge 2
    rw [← Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg vPerp)), ← Real.sqrt_sq ht_pos.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hnorm_le_add : ‖p - y‖ ≤ t + ‖vPerp‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (p - y)),
      ← Real.sqrt_sq (add_nonneg ht_pos.le (norm_nonneg vPerp))]
    exact Real.sqrt_le_sqrt (by rw [hpyth]; nlinarith [norm_nonneg vPerp])
  have h3t : ‖p - y‖ + 3 * Real.sqrt d * ‖vPerp‖ ≤ 3 * t := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 3 * Real.sqrt d + 1 ≤ 4 * Real.sqrt d)
      (norm_nonneg vPerp)]
  have hcoeff : 1 / (3 * Real.sqrt d) * ‖p - y‖ ≤ t / Real.sqrt d - ‖vPerp‖ := by
    have hdiv := div_le_div_of_nonneg_right h3t (by positivity : 0 ≤ 3 * Real.sqrt d)
    have hLHS : (‖p - y‖ + 3 * Real.sqrt d * ‖vPerp‖) / (3 * Real.sqrt d) =
        1 / (3 * Real.sqrt d) * ‖p - y‖ + ‖vPerp‖ := by field_simp
    have hRHS : (3 * t) / (3 * Real.sqrt d) = t / Real.sqrt d := by field_simp
    linarith
  have he_dir : inner ℝ e dir = |dir i| := by
    rw [real_inner_comm, he_inner dir, signed_dir_coord_eq_abs dir i]
  have hinner_decomp : inner ℝ (p - y) dir = t * |dir i| + inner ℝ vPerp dir := by
    rw [show p - y = t • e + vPerp by simp [vPerp], inner_add_left, real_inner_smul_left, he_dir]
  have hcs := (abs_le.mp (abs_real_inner_le_norm vPerp dir)).1
  calc 1 / (3 * Real.sqrt d) * ‖p - y‖ * ‖dir‖
      ≤ (t / Real.sqrt d - ‖vPerp‖) * ‖dir‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ = t * (‖dir‖ / Real.sqrt d) - ‖vPerp‖ * ‖dir‖ := by ring
    _ ≤ t * |dir i| + inner ℝ vPerp dir := by
        linarith [mul_le_mul_of_nonneg_left hdir_abs_ge ht_pos.le]
    _ = inner ℝ (p - y) dir := hinner_decomp.symm

/-- **Poles and Cones**: for `1 ≤ d`,
`(18 d - 1 / 2) √d ≤ R`, center `y`, and nonzero direction `dir`, the cone with apex `y`,
direction `dir`, and half-angle `arccos (1 / (3 √d))` contains both a pole `spherePole y R i sgn`
and its constructive nearby integer point `nearbySphereIntPoint y R i sgn`. -/
theorem poles_and_cones {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : (18 * (d : ℝ) - 1 / 2) * Real.sqrt d ≤ R)
    {dir : EuclideanSpace ℝ (Fin d)} (hdir : dir ≠ 0) :
    ∃ (i : Fin d) (sgn : Bool),
      spherePole y R i sgn ∈ directionalCone y dir (Real.arccos (1 / (3 * Real.sqrt d))) ∧
      nearbySphereIntPoint y R i sgn ∈
        directionalCone y dir (Real.arccos (1 / (3 * Real.sqrt d))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (by nlinarith : 0 < (18 * (d : ℝ) - 1 / 2) * Real.sqrt d).trans_le hR
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun j ↦ |dir j|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdir_sq : ‖dir‖ ^ 2 ≤ d * |dir i| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin d, (dir j) ^ 2
        ≤ ∑ _j : Fin d, |dir i| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (dir j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (himax j (Finset.mem_univ j)) 2
      _ = d * |dir i| ^ 2 := by simp
  have hdir_abs_ge : ‖dir‖ / Real.sqrt d ≤ |dir i| := by
    rw [div_le_iff₀ hsd_pos, ← Real.sqrt_sq (norm_nonneg dir),
      ← Real.sqrt_sq (mul_nonneg (abs_nonneg _) hsd_pos.le)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith)
  exact ⟨i, decide (0 ≤ dir i), spherePole_mem_cone_of_max y hR_pos hdir hdir_abs_ge,
    nearbySphereIntPoint_mem_cone_of_max y hR hdir hdir_abs_ge⟩

/-- Sphere-point specialization of `poles_and_cones` for `z ∈ Metric.sphere y R` (`dir = z - y`). -/
theorem poles_and_cones_of_mem_sphere {d : ℕ} (hd : 1 ≤ d) {y z : EuclideanSpace ℝ (Fin d)}
    {R : ℝ} (hR : (18 * (d : ℝ) - 1 / 2) * Real.sqrt d ≤ R) (hz : z ∈ Metric.sphere y R) :
    ∃ (i : Fin d) (sgn : Bool),
      spherePole y R i sgn ∈ directionalCone y (z - y) (Real.arccos (1 / (3 * Real.sqrt d))) ∧
      nearbySphereIntPoint y R i sgn ∈
        directionalCone y (z - y) (Real.arccos (1 / (3 * Real.sqrt d))) := by
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (by nlinarith : 0 < (18 * (d : ℝ) - 1 / 2) * Real.sqrt d).trans_le hR
  exact poles_and_cones hd y hR
    (by rw [sub_ne_zero, ← dist_pos, Metric.mem_sphere.mp hz]; exact hR_pos)

/-- **Hemisphere Cap Separation**: any point `p ≠ y` inside the cone of apex `y`, direction
`y - x`, and half-angle `θ₀ ∈ [0, π / 2)` satisfying `R - dist p y < dist x y * cos θ₀` and
`r ≤ R` satisfies `r < dist p x`. -/
theorem hemisphere_cap_dist_gt {d : ℕ} {x y p : EuclideanSpace ℝ (Fin d)} {r R θ₀ : ℝ}
    (hrR : r ≤ R) (hxy : x ≠ y) (hpy : p ≠ y) (hp_cone : p ∈ directionalCone y (y - x) θ₀)
    (hθ₀_nonneg : 0 ≤ θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hgap : R - dist p y < dist x y * Real.cos θ₀) : r < dist p x := by
  have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩
  have hinner : Real.cos θ₀ * ‖p - y‖ * ‖y - x‖ ≤ inner ℝ (p - y) (y - x) :=
    (mem_directionalCone_iff_cos_le_inner hpy (sub_ne_zero.mpr hxy.symm) hθ₀_nonneg
      (by linarith [Real.pi_pos])).mp hp_cone
  have hcos_sq_le : Real.cos θ₀ ^ 2 ≤ 1 := by
    rw [← sq_abs (Real.cos θ₀), ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one θ₀) 2
  have hdist_xy : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
  have hdist_py : ‖p - y‖ = dist p y := (dist_eq_norm p y).symm
  rw [hdist_py, hdist_xy] at hinner
  have hsq_ge : (dist p y + dist x y * Real.cos θ₀) ^ 2 ≤ dist p x ^ 2 := by
    rw [dist_eq_norm p x, show p - x = (p - y) + (y - x) by abel,
      norm_add_sq_real, hdist_py, hdist_xy]
    nlinarith [sq_nonneg (dist x y)]
  have hsum_nonneg : 0 ≤ dist p y + dist x y * Real.cos θ₀ :=
    add_nonneg dist_nonneg (mul_nonneg dist_nonneg hcos_pos.le)
  have hdist_ge : dist p y + dist x y * Real.cos θ₀ ≤ dist p x := calc
    dist p y + dist x y * Real.cos θ₀
        = Real.sqrt ((dist p y + dist x y * Real.cos θ₀) ^ 2) := (Real.sqrt_sq hsum_nonneg).symm
    _ ≤ Real.sqrt (dist p x ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = dist p x := Real.sqrt_sq dist_nonneg
  linarith

/-- Corollary of `hemisphere_cap_dist_gt`: under the same hypotheses,
`p ∉ Metric.closedBall x r`. -/
theorem hemisphere_cap_notMem_closedBall {d : ℕ} {x y p : EuclideanSpace ℝ (Fin d)} {r R θ₀ : ℝ}
    (hrR : r ≤ R) (hxy : x ≠ y) (hpy : p ≠ y) (hp_cone : p ∈ directionalCone y (y - x) θ₀)
    (hθ₀_nonneg : 0 ≤ θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hgap : R - dist p y < dist x y * Real.cos θ₀) : p ∉ Metric.closedBall x r :=
  mt Metric.mem_closedBall.mp
    (not_le.mpr (hemisphere_cap_dist_gt hrR hxy hpy hp_cone hθ₀_nonneg hθ₀_lt hgap))

end Papers.arxiv_2204_01077

end
