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

import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Integer Points on Circles and Cramer Circumcenter Arithmetic

Formalization of the integer circle lattice-point bound and exact rational circumcenter
bit-width bounds for the 2D integer lattice `ℤ²` (`ZLattice.stdEuclideanLattice 2`):

1. **Cramer's rule circumcenter & bit-width bounds**:
   - `cramerDet`, `cramerNum0`, `cramerNum1`, `cramerCenter`: determinant and numerators of the
     2×2 linear system `2 a₁ x₁ + 2 a₂ x₂ = a₁² + a₂²`, `2 b₁ x₁ + 2 b₂ x₂ = b₁² + b₂²` for
     integer vectors `a, b : Fin 2 → ℤ`.
   - Uniqueness and exact equidistance characterization (`existsUnique_dist_eq_cramerCenter`,
     `eq_cramerCenter_of_dist_eq`, `cramerDet_ne_zero_of_dist_eq`).
   - Integer magnitude and bit-width bounds (`abs_cramerDet_le`, `abs_cramerNum0_le`,
     `abs_cramerNum1_le`, `abs_cramerDet_lt_pow_twelve`, `abs_cramerNum0_lt_pow_twelve`,
     `abs_cramerNum1_lt_pow_twelve`, and their perturbed lattice counterparts up to `< 2 ^ 53`).
2. **Integer points on a circle**:
   - Uniform finiteness and small-radius separation (`finite_sphere_inter_stdEuclideanLattice`,
     `ncard_sphere_inter_stdEuclideanLattice_le_one`,
     `bddAbove_ncard_sphere_inter_stdEuclideanLattice`).
   - Extremal count `maxCircleIntPoints`, origin-centered circle bound
     (`exists_ncard_normSq_inter_stdEuclideanLattice_le_rpow`), uniform general circle bound
     (`exists_card_sphere_inter_stdEuclideanLattice_le_rpow`), and the canonical `=O` bound
     (`integer_points_on_circle`).

## Main declarations

- `cramerDet`, `cramerNum0`, `cramerNum1`, `cramerCenter`
- `existsUnique_dist_eq_cramerCenter`, `abs_cramerDet_le`, `abs_cramerNum0_le`,
  `abs_cramerNum1_le`, `abs_cramerDet_perturbed_le`, `abs_cramerNum0_perturbed_le`,
  `abs_cramerNum1_perturbed_le`
- `maxCircleIntPoints`, `finite_sphere_inter_stdEuclideanLattice`,
  `ncard_sphere_inter_stdEuclideanLattice_le_one`,
  `exists_ncard_normSq_inter_stdEuclideanLattice_le_rpow`,
  `exists_card_sphere_inter_stdEuclideanLattice_le_rpow`, `integer_points_on_circle`

## Source correspondence

Corresponds to `Brillouin_20240318.tex`:
- Section 5.1 (, ,
  , lines 799–824):
  `exists_card_sphere_inter_stdEuclideanLattice_le_rpow`, `integer_points_on_circle`.
- Appendix A (lines 1436–1458): `cramerDet`, `cramerNum0`, `cramerNum1`, `cramerCenter`,
  and the bit-width bounds `abs_cramer*`.

## Formalization Notes

- Appendix A (line 1447) writes `\Delta_1 = (a_1^2 + a_2^2) b_2 - (b_1^2 + b_2^2) a_1` with a
  prose index typo `a_1` in place of `a_2`. `cramerNum0` uses the
  true Cramer numerator `(a 0 ^ 2 + a 1 ^ 2) * b 1 - (b 0 ^ 2 + b 1 ^ 2) * a 1` so that
  `cramerCenter` solves the circumcenter linear system.
- Section 5.1 (line 821) bounds `|\Delta| \le 16 R^2`; by Lagrange's identity the sharp bound
  `|\Delta| \le 8 R^2` holds (yielding `N \le 64 R^6` for the scaled integer circle).
-/

@[expose] public section

namespace Papers.arxiv_2204_01077

open scoped Asymptotics

/-! ### Cramer's Rule Circumcenter and Exact Rational System -/

/-- Determinant `Δ = 2 (a₀ b₁ - b₀ a₁)` of the circumcenter linear system for `0`, `a`, `b` in
`ℤ²`. -/
def cramerDet (a b : Fin 2 → ℤ) : ℤ :=
  2 * (a 0 * b 1 - b 0 * a 1)

/-- First numerator `Δ₀ = (a₀² + a₁²) b₁ - (b₀² + b₁²) a₁` of the circumcenter linear system for
`0`, `a`, `b` in `ℤ²`. -/
def cramerNum0 (a b : Fin 2 → ℤ) : ℤ :=
  (a 0 ^ 2 + a 1 ^ 2) * b 1 - (b 0 ^ 2 + b 1 ^ 2) * a 1

/-- Second numerator `Δ₁ = a₀ (b₀² + b₁²) - b₀ (a₀² + a₁²)` of the circumcenter linear system for
`0`, `a`, `b` in `ℤ²`. -/
def cramerNum1 (a b : Fin 2 → ℤ) : ℤ :=
  a 0 * (b 0 ^ 2 + b 1 ^ 2) - b 0 * (a 0 ^ 2 + a 1 ^ 2)

/-- Circumcenter `(Δ₀ / Δ, Δ₁ / Δ) ∈ ℝ²` of `0`, `a`, `b` computed via Cramer's rule. -/
noncomputable def cramerCenter (a b : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(cramerNum0 a b : ℝ) / (cramerDet a b : ℝ), (cramerNum1 a b : ℝ) / (cramerDet a b : ℝ)]

/-- Definitional formula for `cramerDet`. -/
theorem cramerDet_def (a b : Fin 2 → ℤ) :
    cramerDet a b = 2 * (a 0 * b 1 - b 0 * a 1) := rfl

/-- Definitional formula for `cramerNum0`. -/
theorem cramerNum0_def (a b : Fin 2 → ℤ) :
    cramerNum0 a b = (a 0 ^ 2 + a 1 ^ 2) * b 1 - (b 0 ^ 2 + b 1 ^ 2) * a 1 := rfl

/-- Definitional formula for `cramerNum1`. -/
theorem cramerNum1_def (a b : Fin 2 → ℤ) :
    cramerNum1 a b = a 0 * (b 0 ^ 2 + b 1 ^ 2) - b 0 * (a 0 ^ 2 + a 1 ^ 2) := rfl

/-- Definitional formula for `cramerCenter`. -/
theorem cramerCenter_def (a b : Fin 2 → ℤ) :
    cramerCenter a b = WithLp.toLp 2
      ![(cramerNum0 a b : ℝ) / (cramerDet a b : ℝ), (cramerNum1 a b : ℝ) / (cramerDet a b : ℝ)] :=
  rfl

/-- First coordinate of `cramerCenter`. -/
@[simp, grind =]
theorem cramerCenter_apply_zero (a b : Fin 2 → ℤ) :
    cramerCenter a b 0 = (cramerNum0 a b : ℝ) / (cramerDet a b : ℝ) := rfl

/-- Second coordinate of `cramerCenter`. -/
@[simp, grind =]
theorem cramerCenter_apply_one (a b : Fin 2 → ℤ) :
    cramerCenter a b 1 = (cramerNum1 a b : ℝ) / (cramerDet a b : ℝ) := rfl

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma dist_zero_eq_dist_intVec_iff (a : Fin 2 → ℤ) (c : EuclideanSpace ℝ (Fin 2)) :
    dist c 0 = dist c (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]) ↔
      2 * (a 0 : ℝ) * c 0 + 2 * (a 1 : ℝ) * c 1 = (a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2 := by
  let aVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]
  change dist c 0 = dist c aVec ↔ _
  have hc0 : 0 ≤ dist c 0 := dist_nonneg
  have hca : 0 ≤ dist c aVec := dist_nonneg
  have hsq : dist c 0 = dist c aVec ↔ dist c 0 ^ 2 = dist c aVec ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩
  rw [hsq, dist_eq_norm, sub_zero, dist_eq_norm, norm_sq_euclid2, norm_sq_euclid2]
  have h0 : (c - aVec) 0 = c 0 - (a 0 : ℝ) := rfl
  have h1 : (c - aVec) 1 = c 1 - (a 1 : ℝ) := rfl
  rw [h0, h1]
  constructor <;> intro h <;> linarith

/-- Equidistance of `c` from `0`, `a`, and `b` is equivalent to the 2×2 circumcenter linear
system. -/
theorem dist_eq_iff_linearSystem (a b : Fin 2 → ℤ) (c : EuclideanSpace ℝ (Fin 2)) :
    (dist c 0 = dist c (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]) ∧
        dist c 0 = dist c (WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)])) ↔
      (2 * (a 0 : ℝ) * c 0 + 2 * (a 1 : ℝ) * c 1 = (a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2 ∧
        2 * (b 0 : ℝ) * c 0 + 2 * (b 1 : ℝ) * c 1 = (b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2) :=
  and_congr (dist_zero_eq_dist_intVec_iff a c) (dist_zero_eq_dist_intVec_iff b c)

private lemma cramer_mul_eq_num (a b : Fin 2 → ℤ) {c : EuclideanSpace ℝ (Fin 2)}
    (ha : 2 * (a 0 : ℝ) * c 0 + 2 * (a 1 : ℝ) * c 1 = (a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2)
    (hb : 2 * (b 0 : ℝ) * c 0 + 2 * (b 1 : ℝ) * c 1 = (b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2) :
    (cramerDet a b : ℝ) * c 0 = (cramerNum0 a b : ℝ) ∧
      (cramerDet a b : ℝ) * c 1 = (cramerNum1 a b : ℝ) := by
  rw [cramerDet_def, cramerNum0_def, cramerNum1_def]
  push_cast
  constructor
  · linear_combination (b 1 : ℝ) * ha - (a 1 : ℝ) * hb
  · linear_combination (a 0 : ℝ) * hb - (b 0 : ℝ) * ha

/-- When `cramerDet a b ≠ 0`, `cramerCenter a b` solves the 2×2 circumcenter linear system. -/
theorem cramerCenter_linearSystem {a b : Fin 2 → ℤ} (hΔ : cramerDet a b ≠ 0) :
    2 * (a 0 : ℝ) * cramerCenter a b 0 + 2 * (a 1 : ℝ) * cramerCenter a b 1 =
        (a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2 ∧
      2 * (b 0 : ℝ) * cramerCenter a b 0 + 2 * (b 1 : ℝ) * cramerCenter a b 1 =
        (b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2 := by
  have hΔR : (cramerDet a b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [cramerCenter_apply_zero, cramerCenter_apply_one]
  have hid1 : (cramerDet a b : ℝ) * (2 * (a 0 : ℝ) * ((cramerNum0 a b : ℝ) / (cramerDet a b : ℝ)) +
      2 * (a 1 : ℝ) * ((cramerNum1 a b : ℝ) / (cramerDet a b : ℝ)) -
      ((a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2)) = 0 := by
    field_simp [hΔR]; rw [cramerDet_def, cramerNum0_def, cramerNum1_def]; push_cast; ring
  have hid2 : (cramerDet a b : ℝ) * (2 * (b 0 : ℝ) * ((cramerNum0 a b : ℝ) / (cramerDet a b : ℝ)) +
      2 * (b 1 : ℝ) * ((cramerNum1 a b : ℝ) / (cramerDet a b : ℝ)) -
      ((b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2)) = 0 := by
    field_simp [hΔR]; rw [cramerDet_def, cramerNum0_def, cramerNum1_def]; push_cast; ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hid1).resolve_left hΔR),
    sub_eq_zero.mp ((mul_eq_zero.mp hid2).resolve_left hΔR)⟩

/-- When `cramerDet a b ≠ 0`, any solution `c` to the 2×2 circumcenter linear system equals
`cramerCenter a b`. -/
theorem eq_cramerCenter_of_linearSystem {a b : Fin 2 → ℤ} (hΔ : cramerDet a b ≠ 0)
    {c : EuclideanSpace ℝ (Fin 2)}
    (ha : 2 * (a 0 : ℝ) * c 0 + 2 * (a 1 : ℝ) * c 1 = (a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2)
    (hb : 2 * (b 0 : ℝ) * c 0 + 2 * (b 1 : ℝ) * c 1 = (b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2) :
    c = cramerCenter a b := by
  have hΔR : (cramerDet a b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  obtain ⟨h0, h1⟩ := cramer_mul_eq_num a b ha hb
  ext i
  fin_cases i
  · change c 0 = cramerCenter a b 0
    rw [cramerCenter_apply_zero]
    exact (eq_div_iff_mul_eq hΔR).mpr (by linarith)
  · change c 1 = cramerCenter a b 1
    rw [cramerCenter_apply_one]
    exact (eq_div_iff_mul_eq hΔR).mpr (by linarith)

/-- When `cramerDet a b ≠ 0`, `cramerCenter a b` is equidistant from `0`, `a`, and `b`. -/
theorem dist_cramerCenter_eq {a b : Fin 2 → ℤ} (hΔ : cramerDet a b ≠ 0) :
    dist (cramerCenter a b) 0 = dist (cramerCenter a b) (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]) ∧
      dist (cramerCenter a b) 0 = dist (cramerCenter a b) (WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)]) :=
  (dist_eq_iff_linearSystem a b (cramerCenter a b)).mpr (cramerCenter_linearSystem hΔ)

/-- When `cramerDet a b ≠ 0`, any point equidistant from `0`, `a`, and `b` equals
`cramerCenter a b`. -/
theorem eq_cramerCenter_of_dist_eq {a b : Fin 2 → ℤ} (hΔ : cramerDet a b ≠ 0)
    {c : EuclideanSpace ℝ (Fin 2)}
    (ha : dist c 0 = dist c (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]))
    (hb : dist c 0 = dist c (WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)])) :
    c = cramerCenter a b := by
  obtain ⟨ha', hb'⟩ := (dist_eq_iff_linearSystem a b c).mp ⟨ha, hb⟩
  exact eq_cramerCenter_of_linearSystem hΔ ha' hb'

/-- When `cramerDet a b ≠ 0`, there is a unique point equidistant from `0`, `a`, and `b`. -/
theorem existsUnique_dist_eq_cramerCenter {a b : Fin 2 → ℤ} (hΔ : cramerDet a b ≠ 0) :
    ∃! c : EuclideanSpace ℝ (Fin 2),
      dist c 0 = dist c (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]) ∧
        dist c 0 = dist c (WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)]) :=
  ⟨cramerCenter a b, dist_cramerCenter_eq hΔ, fun _ ⟨ha, hb⟩ ↦ eq_cramerCenter_of_dist_eq hΔ ha hb⟩

private lemma int_sq_add_sq_pos_of_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra hle
  have hle' : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := not_lt.mp hle
  have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact hv (funext fun i ↦ by
    fin_cases i <;> [exact sq_eq_zero_iff.mp h0; exact sq_eq_zero_iff.mp h1])

/-- If `0`, `a`, `b` are three distinct integer points equidistant from some `c : ℝ²`, then
`cramerDet a b ≠ 0`. -/
theorem cramerDet_ne_zero_of_dist_eq {a b : Fin 2 → ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    {c : EuclideanSpace ℝ (Fin 2)}
    (ha : dist c 0 = dist c (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]))
    (hb : dist c 0 = dist c (WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)])) :
    cramerDet a b ≠ 0 := by
  intro hΔ
  obtain ⟨ha', hb'⟩ := (dist_eq_iff_linearSystem a b c).mp ⟨ha, hb⟩
  obtain ⟨h0, h1⟩ := cramer_mul_eq_num a b ha' hb'
  rw [hΔ, Int.cast_zero, zero_mul] at h0 h1
  have hn0 : cramerNum0 a b = 0 := by exact_mod_cast h0.symm
  have hn1 : cramerNum1 a b = 0 := by exact_mod_cast h1.symm
  rw [cramerNum0_def, sub_eq_zero] at hn0
  rw [cramerNum1_def, sub_eq_zero] at hn1
  set A : ℤ := a 0 ^ 2 + a 1 ^ 2
  set B : ℤ := b 0 ^ 2 + b 1 ^ 2
  have h0' : b 1 * A = a 1 * B := by linarith
  have h1' : b 0 * A = a 0 * B := by linarith
  have hA : 0 < A := int_sq_add_sq_pos_of_ne_zero ha0
  have hB : 0 < B := int_sq_add_sq_pos_of_ne_zero hb0
  have hAB : A * B * (A - B) = 0 := by
    calc A * B * (A - B) = B * A ^ 2 - A * B ^ 2 := by ring
      _ = (b 0 * A) ^ 2 + (b 1 * A) ^ 2 - ((a 0 * B) ^ 2 + (a 1 * B) ^ 2) := by ring
      _ = 0 := by rw [h1', h0']; ring
  have hAeqB : A = B :=
    sub_eq_zero.mp ((mul_eq_zero.mp hAB).resolve_left (mul_pos hA hB).ne')
  have heq0 : a 0 = b 0 := sub_eq_zero.mp ((mul_eq_zero.mp (show (a 0 - b 0) * B = 0 by
    calc (a 0 - b 0) * B = a 0 * B - b 0 * B := by ring
      _ = b 0 * A - b 0 * B := by rw [h1']
      _ = 0 := by rw [hAeqB]; ring)).resolve_right hB.ne')
  have heq1 : a 1 = b 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show (a 1 - b 1) * B = 0 by
    calc (a 1 - b 1) * B = a 1 * B - b 1 * B := by ring
      _ = b 1 * A - b 1 * B := by rw [h0']
      _ = 0 := by rw [hAeqB]; ring)).resolve_right hB.ne')
  exact hab (funext fun i ↦ by fin_cases i <;> [exact heq0; exact heq1])

/-! ### Appendix A Bit-Width Bounds -/

/-- Coordinate-bound estimate `|cramerDet a b| ≤ 4 * m ^ 3` when `|a i|, |b i| ≤ m`. -/
theorem abs_cramerDet_le {a b : Fin 2 → ℤ} {m : ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m) :
    |cramerDet a b| ≤ 4 * m ^ 3 := by
  have hm : 0 ≤ m := (abs_nonneg (a 0)).trans (ha 0)
  rw [cramerDet_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  have hsub : |a 0 * b 1 - b 0 * a 1| ≤ 2 * m ^ 2 := by
    calc |a 0 * b 1 - b 0 * a 1| ≤ |a 0 * b 1| + |b 0 * a 1| := abs_sub _ _
      _ = |a 0| * |b 1| + |b 0| * |a 1| := by rw [abs_mul, abs_mul]
      _ ≤ m * m + m * m := add_le_add (mul_le_mul (ha 0) (hb 1) (abs_nonneg _) hm)
            (mul_le_mul (hb 0) (ha 1) (abs_nonneg _) hm)
      _ = 2 * m ^ 2 := by ring
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · have : |a 0 * b 1 - b 0 * a 1| ≤ 0 := by simpa using hsub
    linarith
  · calc 2 * |a 0 * b 1 - b 0 * a 1| ≤ 2 * (2 * m ^ 2) := by gcongr
      _ = 4 * m ^ 2 := by ring
      _ ≤ 4 * (m ^ 2 * m) := by gcongr; exact le_mul_of_one_le_right (sq_nonneg m) hm_pos
      _ = 4 * m ^ 3 := by ring

/-- Coordinate-bound estimate `|cramerNum0 a b| ≤ 4 * m ^ 3` when `|a i|, |b i| ≤ m`. -/
theorem abs_cramerNum0_le {a b : Fin 2 → ℤ} {m : ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m) :
    |cramerNum0 a b| ≤ 4 * m ^ 3 := by
  have hm : 0 ≤ m := (abs_nonneg (a 0)).trans (ha 0)
  have hsq (x : ℤ) (hx : |x| ≤ m) : x ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have ha_nn : 0 ≤ a 0 ^ 2 + a 1 ^ 2 := by positivity
  have hb_nn : 0 ≤ b 0 ^ 2 + b 1 ^ 2 := by positivity
  rw [cramerNum0_def]
  calc |(a 0 ^ 2 + a 1 ^ 2) * b 1 - (b 0 ^ 2 + b 1 ^ 2) * a 1|
      ≤ |(a 0 ^ 2 + a 1 ^ 2) * b 1| + |(b 0 ^ 2 + b 1 ^ 2) * a 1| := abs_sub _ _
    _ = (a 0 ^ 2 + a 1 ^ 2) * |b 1| + (b 0 ^ 2 + b 1 ^ 2) * |a 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
    _ ≤ (m ^ 2 + m ^ 2) * m + (m ^ 2 + m ^ 2) * m := by
        exact add_le_add
          (mul_le_mul (add_le_add (hsq _ (ha 0)) (hsq _ (ha 1))) (hb 1) (abs_nonneg _)
            (by positivity))
          (mul_le_mul (add_le_add (hsq _ (hb 0)) (hsq _ (hb 1))) (ha 1) (abs_nonneg _)
            (by positivity))
    _ = 4 * m ^ 3 := by ring

/-- Coordinate-bound estimate `|cramerNum1 a b| ≤ 4 * m ^ 3` when `|a i|, |b i| ≤ m`. -/
theorem abs_cramerNum1_le {a b : Fin 2 → ℤ} {m : ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m) :
    |cramerNum1 a b| ≤ 4 * m ^ 3 := by
  have hm : 0 ≤ m := (abs_nonneg (a 0)).trans (ha 0)
  have hsq (x : ℤ) (hx : |x| ≤ m) : x ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have ha_nn : 0 ≤ a 0 ^ 2 + a 1 ^ 2 := by positivity
  have hb_nn : 0 ≤ b 0 ^ 2 + b 1 ^ 2 := by positivity
  rw [cramerNum1_def]
  calc |a 0 * (b 0 ^ 2 + b 1 ^ 2) - b 0 * (a 0 ^ 2 + a 1 ^ 2)|
      ≤ |a 0 * (b 0 ^ 2 + b 1 ^ 2)| + |b 0 * (a 0 ^ 2 + a 1 ^ 2)| := abs_sub _ _
    _ = |a 0| * (b 0 ^ 2 + b 1 ^ 2) + |b 0| * (a 0 ^ 2 + a 1 ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb_nn, abs_of_nonneg ha_nn]
    _ ≤ m * (m ^ 2 + m ^ 2) + m * (m ^ 2 + m ^ 2) := by
        exact add_le_add
          (mul_le_mul (ha 0) (add_le_add (hsq _ (hb 0)) (hsq _ (hb 1))) hb_nn hm)
          (mul_le_mul (hb 0) (add_le_add (hsq _ (ha 0)) (hsq _ (ha 1))) ha_nn hm)
    _ = 4 * m ^ 3 := by ring

private lemma four_mul_cube_lt_pow_twelve {m : ℤ} (hm0 : 0 ≤ m) (hm : m ≤ 9) :
    4 * m ^ 3 < 2 ^ 12 := by
  have hpow : m ^ 3 ≤ 9 ^ 3 := pow_le_pow_left₀ hm0 hm 3
  linarith [hpow, (by norm_num : (4 : ℤ) * 9 ^ 3 < 2 ^ 12)]

/-- For `m ≤ 9`, `|cramerDet a b| < 2 ^ 12` (13 signed/magnitude bits). -/
theorem abs_cramerDet_lt_pow_twelve {a b : Fin 2 → ℤ} {m : ℤ} (hm : m ≤ 9)
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m) :
    |cramerDet a b| < 2 ^ 12 :=
  (abs_cramerDet_le ha hb).trans_lt
    (four_mul_cube_lt_pow_twelve ((abs_nonneg (a 0)).trans (ha 0)) hm)

/-- For `m ≤ 9`, `|cramerNum0 a b| < 2 ^ 12` (13 signed/magnitude bits). -/
theorem abs_cramerNum0_lt_pow_twelve {a b : Fin 2 → ℤ} {m : ℤ} (hm : m ≤ 9)
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m) :
    |cramerNum0 a b| < 2 ^ 12 :=
  (abs_cramerNum0_le ha hb).trans_lt
    (four_mul_cube_lt_pow_twelve ((abs_nonneg (a 0)).trans (ha 0)) hm)

/-- For `m ≤ 9`, `|cramerNum1 a b| < 2 ^ 12` (13 signed/magnitude bits). -/
theorem abs_cramerNum1_lt_pow_twelve {a b : Fin 2 → ℤ} {m : ℤ} (hm : m ≤ 9)
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m) :
    |cramerNum1 a b| < 2 ^ 12 :=
  (abs_cramerNum1_le ha hb).trans_lt
    (four_mul_cube_lt_pow_twelve ((abs_nonneg (a 0)).trans (ha 0)) hm)

/-- Coordinate bound `|a' i| ≤ p * m + q` for scaled perturbed points
`a' ∈ p • a + [-q, q]²`. -/
theorem abs_perturbed_coord_le {p q m : ℤ} (hp : 0 ≤ p) {a a' : Fin 2 → ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (ha' : ∀ i : Fin 2, |a' i - p * a i| ≤ q) (i : Fin 2) :
    |a' i| ≤ p * m + q := by
  calc |a' i| = |(a' i - p * a i) + p * a i| := by ring_nf
    _ ≤ |a' i - p * a i| + |p * a i| := abs_add_le _ _
    _ = |a' i - p * a i| + p * |a i| := by rw [abs_mul, abs_of_nonneg hp]
    _ ≤ q + p * m := add_le_add (ha' i) (mul_le_mul_of_nonneg_left (ha i) hp)
    _ = p * m + q := add_comm q (p * m)

/-- Perturbed determinant bound `|cramerDet a' b'| ≤ 4 * (p * m + q) ^ 3`. -/
theorem abs_cramerDet_perturbed_le {p q m : ℤ} (hp : 0 ≤ p) {a b a' b' : Fin 2 → ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m)
    (ha' : ∀ i : Fin 2, |a' i - p * a i| ≤ q) (hb' : ∀ i : Fin 2, |b' i - p * b i| ≤ q) :
    |cramerDet a' b'| ≤ 4 * (p * m + q) ^ 3 :=
  abs_cramerDet_le (abs_perturbed_coord_le hp ha ha') (abs_perturbed_coord_le hp hb hb')

/-- Perturbed numerator bound `|cramerNum0 a' b'| ≤ 4 * (p * m + q) ^ 3`. -/
theorem abs_cramerNum0_perturbed_le {p q m : ℤ} (hp : 0 ≤ p) {a b a' b' : Fin 2 → ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m)
    (ha' : ∀ i : Fin 2, |a' i - p * a i| ≤ q) (hb' : ∀ i : Fin 2, |b' i - p * b i| ≤ q) :
    |cramerNum0 a' b'| ≤ 4 * (p * m + q) ^ 3 :=
  abs_cramerNum0_le (abs_perturbed_coord_le hp ha ha') (abs_perturbed_coord_le hp hb hb')

/-- Perturbed numerator bound `|cramerNum1 a' b'| ≤ 4 * (p * m + q) ^ 3`. -/
theorem abs_cramerNum1_perturbed_le {p q m : ℤ} (hp : 0 ≤ p) {a b a' b' : Fin 2 → ℤ}
    (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m)
    (ha' : ∀ i : Fin 2, |a' i - p * a i| ≤ q) (hb' : ∀ i : Fin 2, |b' i - p * b i| ≤ q) :
    |cramerNum1 a' b'| ≤ 4 * (p * m + q) ^ 3 :=
  abs_cramerNum1_le (abs_perturbed_coord_le hp ha ha') (abs_perturbed_coord_le hp hb hb')

private lemma four_mul_perturbed_cube_lt_pow_fiftyThree {q m : ℤ}
    (hm0 : 0 ≤ m) (hq0 : 0 ≤ q) (hm : m ≤ 9) (hq : q ≤ 5000) :
    4 * (10000 * m + q) ^ 3 < 2 ^ 53 := by
  have hbound : 10000 * m + q ≤ 95000 := by linarith
  have hnonneg : 0 ≤ 10000 * m + q := by linarith
  have hpow : (10000 * m + q) ^ 3 ≤ 95000 ^ 3 := pow_le_pow_left₀ hnonneg hbound 3
  linarith [hpow, (by norm_num : (4 : ℤ) * 95000 ^ 3 < 2 ^ 53)]

/-- For `p = 10000`, `m ≤ 9`, `q ≤ 5000`, the perturbed determinant satisfies
`|cramerDet a' b'| < 2 ^ 53`. -/
theorem abs_cramerDet_perturbed_lt_pow_fiftyThree {q m : ℤ} (hm : m ≤ 9) (hq : q ≤ 5000)
    {a b a' b' : Fin 2 → ℤ} (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m)
    (ha' : ∀ i : Fin 2, |a' i - 10000 * a i| ≤ q) (hb' : ∀ i : Fin 2, |b' i - 10000 * b i| ≤ q) :
    |cramerDet a' b'| < 2 ^ 53 :=
  (abs_cramerDet_perturbed_le (by norm_num) ha hb ha' hb').trans_lt
    (four_mul_perturbed_cube_lt_pow_fiftyThree
      ((abs_nonneg (a 0)).trans (ha 0)) ((abs_nonneg (a' 0 - 10000 * a 0)).trans (ha' 0)) hm hq)

/-- For `p = 10000`, `m ≤ 9`, `q ≤ 5000`, the perturbed first numerator satisfies
`|cramerNum0 a' b'| < 2 ^ 53`. -/
theorem abs_cramerNum0_perturbed_lt_pow_fiftyThree {q m : ℤ} (hm : m ≤ 9) (hq : q ≤ 5000)
    {a b a' b' : Fin 2 → ℤ} (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m)
    (ha' : ∀ i : Fin 2, |a' i - 10000 * a i| ≤ q) (hb' : ∀ i : Fin 2, |b' i - 10000 * b i| ≤ q) :
    |cramerNum0 a' b'| < 2 ^ 53 :=
  (abs_cramerNum0_perturbed_le (by norm_num) ha hb ha' hb').trans_lt
    (four_mul_perturbed_cube_lt_pow_fiftyThree
      ((abs_nonneg (a 0)).trans (ha 0)) ((abs_nonneg (a' 0 - 10000 * a 0)).trans (ha' 0)) hm hq)

/-- For `p = 10000`, `m ≤ 9`, `q ≤ 5000`, the perturbed second numerator satisfies
`|cramerNum1 a' b'| < 2 ^ 53`. -/
theorem abs_cramerNum1_perturbed_lt_pow_fiftyThree {q m : ℤ} (hm : m ≤ 9) (hq : q ≤ 5000)
    {a b a' b' : Fin 2 → ℤ} (ha : ∀ i : Fin 2, |a i| ≤ m) (hb : ∀ i : Fin 2, |b i| ≤ m)
    (ha' : ∀ i : Fin 2, |a' i - 10000 * a i| ≤ q) (hb' : ∀ i : Fin 2, |b' i - 10000 * b i| ≤ q) :
    |cramerNum1 a' b'| < 2 ^ 53 :=
  (abs_cramerNum1_perturbed_le (by norm_num) ha hb ha' hb').trans_lt
    (four_mul_perturbed_cube_lt_pow_fiftyThree
      ((abs_nonneg (a 0)).trans (ha 0)) ((abs_nonneg (a' 0 - 10000 * a 0)).trans (ha' 0)) hm hq)

/-! ### Finiteness, Small-Radius Separation, and Uniform Boundedness -/

/-- Every circle in `ℝ²` intersects the integer lattice `ℤ²` in a finite set. -/
theorem finite_sphere_inter_stdEuclideanLattice (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (Metric.sphere c R ∩
      (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
  have hdisc : DiscreteTopology (ZLattice.stdEuclideanLattice 2).toAddSubgroup :=
    ZLattice.instDiscreteTopologyStdEuclideanLattice 2
  exact (ZLattice.stdEuclideanLattice 2).toAddSubgroup.finite_inter
    (Metric.isBounded_closedBall.subset Metric.sphere_subset_closedBall)

/-- Every circle of radius `R < 1 / 2` contains at most one integer lattice point. -/
theorem ncard_sphere_inter_stdEuclideanLattice_le_one {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hR : R < 1 / 2) :
    (Metric.sphere c R ∩
      (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ 1 := by
  refine (Set.ncard_le_one (finite_sphere_inter_stdEuclideanLattice c R)).mpr fun x hx y hy ↦ ?_
  by_contra hxy
  have hadm := (ZLattice.isAdmissible_iff).mp ZLattice.isAdmissible_stdPlanarLattice_unitBall
    (x - y) ((ZLattice.stdEuclideanLattice 2).sub_mem hx.2 hy.2) (sub_ne_zero.mpr hxy)
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hadm
  have hdist : dist x y ≤ 2 * R := by
    calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
      _ = R + R := by rw [Metric.mem_sphere.mp hx.1, dist_comm, Metric.mem_sphere.mp hy.1]
      _ = 2 * R := by ring
  rw [dist_eq_norm] at hdist
  linarith

/-- For fixed radius `R`, the number of integer lattice points on `Metric.sphere c R` is
uniformly bounded above over all centers `c : EuclideanSpace ℝ (Fin 2)`. -/
theorem bddAbove_ncard_sphere_inter_stdEuclideanLattice (R : ℝ) :
    BddAbove ((fun c : EuclideanSpace ℝ (Fin 2) ↦
      (Metric.sphere c R ∩
        (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard) '' Set.univ) := by
  have hdisc : DiscreteTopology (ZLattice.stdEuclideanLattice 2).toAddSubgroup :=
    ZLattice.instDiscreteTopologyStdEuclideanLattice 2
  refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) ∩
    (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard, ?_⟩
  rintro _ ⟨c, -, rfl⟩
  refine AddSubgroup.ncard_inter_le_ncard_closedBall_inter
    (ZLattice.stdEuclideanLattice 2).toAddSubgroup fun x hx y hy ↦ ?_
  rw [Metric.mem_sphere] at hx hy
  calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
    _ = R + R := by rw [hx, dist_comm, hy]
    _ = 2 * R := by ring

/-- Maximum number of integer lattice points on any circle of radius `R` in `ℝ²`. -/
noncomputable def maxCircleIntPoints (R : ℝ) : ℕ :=
  sSup ((fun c : EuclideanSpace ℝ (Fin 2) ↦
    (Metric.sphere c R ∩
      (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard) '' Set.univ)

/-- Definitional formula for `maxCircleIntPoints`. -/
theorem maxCircleIntPoints_def (R : ℝ) :
    maxCircleIntPoints R = sSup ((fun c : EuclideanSpace ℝ (Fin 2) ↦
      (Metric.sphere c R ∩
        (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard) '' Set.univ) :=
  rfl

/-- Every circle of radius `R` contains at most `maxCircleIntPoints R` integer lattice points. -/
theorem card_sphere_inter_stdEuclideanLattice_le_maxCircleIntPoints
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (Metric.sphere c R ∩
      (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤
      maxCircleIntPoints R :=
  le_csSup (bddAbove_ncard_sphere_inter_stdEuclideanLattice R) ⟨c, Set.mem_univ c, rfl⟩

/-- For every radius `R`, some center `c` attains `maxCircleIntPoints R`. -/
theorem exists_ncard_sphere_inter_stdEuclideanLattice_eq_maxCircleIntPoints (R : ℝ) :
    ∃ c : EuclideanSpace ℝ (Fin 2),
      (Metric.sphere c R ∩
        (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard =
        maxCircleIntPoints R := by
  have hmem := Nat.sSup_mem
    (Set.univ_nonempty.image (fun c : EuclideanSpace ℝ (Fin 2) ↦
      (Metric.sphere c R ∩
        (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard))
    (bddAbove_ncard_sphere_inter_stdEuclideanLattice R)
  obtain ⟨c, -, hc⟩ := hmem
  exact ⟨c, hc⟩

/-- For `R < 1 / 2`, `maxCircleIntPoints R ≤ 1`. -/
theorem maxCircleIntPoints_le_one {R : ℝ} (hR : R < 1 / 2) : maxCircleIntPoints R ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_ncard_sphere_inter_stdEuclideanLattice_eq_maxCircleIntPoints R
  exact hc ▸ ncard_sphere_inter_stdEuclideanLattice_le_one hR

/-! ### Origin-Centered and General Circle Bounds -/

private lemma normSq_intVec (a b : ℤ) :
    ‖WithLp.toLp 2 ![(a : ℝ), (b : ℝ)]‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [norm_sq_euclid2]
  change (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = _
  push_cast; ring

private lemma mem_stdEuclideanLattice_toLp_int (a b : ℤ) :
    WithLp.toLp 2 ![(a : ℝ), (b : ℝ)] ∈ ZLattice.stdEuclideanLattice 2 := by
  rw [ZLattice.mem_stdEuclideanLattice_iff]
  intro i; fin_cases i <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩]

private lemma ncard_normSq_inter_stdEuclideanLattice_eq (N : ℕ) :
    {x : EuclideanSpace ℝ (Fin 2) |
      x ∈ (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ‖x‖ ^ 2 = (N : ℝ)}.ncard =
      (GaussianInt.normShellFinset N).card := by
  rw [← Set.ncard_coe_finset]
  symm
  let f : GaussianInt → EuclideanSpace ℝ (Fin 2) :=
    fun n ↦ WithLp.toLp 2 ![(n.re : ℝ), (n.im : ℝ)]
  refine Set.BijOn.ncard_eq (f := f) ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_coe, GaussianInt.mem_normShellFinset] at hn
    refine ⟨mem_stdEuclideanLattice_toLp_int n.re n.im, ?_⟩
    change ‖WithLp.toLp 2 ![(n.re : ℝ), (n.im : ℝ)]‖ ^ 2 = (N : ℝ)
    rw [normSq_intVec]
    have hnorm : n.re ^ 2 + n.im ^ 2 = (N : ℤ) := by
      have := Zsqrtd.norm_def (d := -1) n; linarith
    exact_mod_cast hnorm
  · intro n₁ _ n₂ _ h
    have h0 : (n₁.re : ℝ) = (n₂.re : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : (n₁.im : ℝ) = (n₂.im : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    exact Zsqrtd.ext (Int.cast_injective h0) (Int.cast_injective h1)
  · intro x ⟨hxL, hxn⟩
    obtain ⟨a, ha⟩ := (ZLattice.mem_stdEuclideanLattice_iff.mp hxL) 0
    obtain ⟨b, hb⟩ := (ZLattice.mem_stdEuclideanLattice_iff.mp hxL) 1
    have hx_eq : f ⟨a, b⟩ = x := by ext i; fin_cases i <;> [exact ha.symm; exact hb.symm]
    refine ⟨⟨a, b⟩, ?_, hx_eq⟩
    rw [Finset.mem_coe, GaussianInt.mem_normShellFinset]
    have hnd : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
      have := Zsqrtd.norm_def (d := -1) ⟨a, b⟩; linarith
    have hxsq : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = ((N : ℤ) : ℝ) := by
      rw [← normSq_intVec a b]; change ‖f ⟨a, b⟩‖ ^ 2 = (N : ℝ); rw [hx_eq, hxn]
    exact hnd.trans (Int.cast_injective hxsq)

/-- Origin-centered circle bound: for every `ε > 0`, there is `C > 0` such that for all `N ≥ 1`,
the number of integer lattice points `x ∈ ℤ²` with `‖x‖² = N` is at most `C * N ^ (ε / 2)`. -/
theorem exists_ncard_normSq_inter_stdEuclideanLattice_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ({x : EuclideanSpace ℝ (Fin 2) |
        x ∈ (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
          ‖x‖ ^ 2 = (N : ℝ)}.ncard : ℝ) ≤ C * (N : ℝ) ^ (ε / 2) := by
  obtain ⟨C₁, hC₁, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
  refine ⟨4 * C₁, by positivity, fun N hN ↦ ?_⟩
  rw [ncard_normSq_inter_stdEuclideanLattice_eq N]
  have h1 : ((GaussianInt.normShellFinset N).card : ℝ) ≤ 4 * ((Nat.divisors N).card : ℝ) := by
    exact_mod_cast GaussianInt.card_normShellFinset_le_four_mul_divisors (Nat.pos_iff_ne_zero.mp hN)
  calc ((GaussianInt.normShellFinset N).card : ℝ)
      ≤ 4 * ((Nat.divisors N).card : ℝ) := h1
    _ ≤ 4 * (C₁ * (N : ℝ) ^ (ε / 2)) := by gcongr; exact hdiv N
    _ = 4 * C₁ * (N : ℝ) ^ (ε / 2) := by ring

private lemma cramerNum_sq_pos_of_cramerDet_ne_zero {a b : Fin 2 → ℤ} (hΔ : cramerDet a b ≠ 0) :
    0 < (cramerNum0 a b).natAbs ^ 2 + (cramerNum1 a b).natAbs ^ 2 := by
  by_contra hle
  have h0 : cramerNum0 a b = 0 ∧ cramerNum1 a b = 0 := by
    have hle' : (cramerNum0 a b).natAbs ^ 2 + (cramerNum1 a b).natAbs ^ 2 = 0 := by omega
    exact ⟨Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp (by omega)),
      Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp (by omega))⟩
  have hid : (a 0 ^ 2 + a 1 ^ 2) * cramerDet a b =
      2 * a 0 * cramerNum0 a b + 2 * a 1 * cramerNum1 a b := by
    rw [cramerDet_def, cramerNum0_def, cramerNum1_def]; ring
  rw [h0.1, h0.2, mul_zero, mul_zero, add_zero, mul_eq_zero] at hid
  rcases hid with ha0 | hΔ0
  · have h0a : a 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)])
    have h1a : a 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)])
    exact hΔ (by rw [cramerDet_def, h0a, h1a]; ring)
  · exact hΔ hΔ0

private lemma intVec_sq_le_four_mul_sq_of_mem_sphere {c p₀ p : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp₀ : p₀ ∈ Metric.sphere c R) (hp : p ∈ Metric.sphere c R) {v : Fin 2 → ℤ}
    (hv : p - p₀ = WithLp.toLp 2 ![(v 0 : ℝ), (v 1 : ℝ)]) :
    (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 ≤ 4 * R ^ 2 := by
  have hdist : ‖p - p₀‖ ≤ 2 * R := by
    rw [← dist_eq_norm]
    calc dist p p₀ ≤ dist p c + dist c p₀ := dist_triangle p c p₀
      _ = R + R := by rw [Metric.mem_sphere.mp hp, dist_comm, Metric.mem_sphere.mp hp₀]
      _ = 2 * R := by ring
  have hsq : ‖p - p₀‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [hv, normSq_intVec] at hsq
  push_cast at hsq
  linarith

private lemma cramerDet_sq_le_of_mem_sphere {c p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp₀ : p₀ ∈ Metric.sphere c R) (hp₁ : p₁ ∈ Metric.sphere c R) (hp₂ : p₂ ∈ Metric.sphere c R)
    {a b : Fin 2 → ℤ} (ha : p₁ - p₀ = WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)])
    (hb : p₂ - p₀ = WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)]) :
    (cramerDet a b : ℝ) ^ 2 ≤ 64 * R ^ 4 := by
  have ha_sq := intVec_sq_le_four_mul_sq_of_mem_sphere hp₀ hp₁ ha
  have hb_sq := intVec_sq_le_four_mul_sq_of_mem_sphere hp₀ hp₂ hb
  have hlag : ((a 0 : ℝ) * b 1 - b 0 * a 1) ^ 2 ≤
      ((a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2) * ((b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((a 0 : ℝ) * b 0 + (a 1 : ℝ) * b 1)]
  have hprod : ((a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2) * ((b 0 : ℝ) ^ 2 + (b 1 : ℝ) ^ 2) ≤
      16 * R ^ 4 := by
    have h1 := mul_le_mul ha_sq hb_sq (by positivity) (by positivity)
    linarith
  have hΔ_sq : (cramerDet a b : ℝ) ^ 2 = 4 * ((a 0 : ℝ) * b 1 - b 0 * a 1) ^ 2 := by
    rw [cramerDet_def]; push_cast; ring
  nlinarith

private lemma finite_normSq_inter_stdEuclideanLattice (N : ℕ) :
    {w : EuclideanSpace ℝ (Fin 2) |
      w ∈ (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ‖w‖ ^ 2 = (N : ℝ)}.Finite := by
  have hdisc : DiscreteTopology (ZLattice.stdEuclideanLattice 2).toAddSubgroup :=
    ZLattice.instDiscreteTopologyStdEuclideanLattice 2
  refine ((ZLattice.stdEuclideanLattice 2).toAddSubgroup.finite_inter
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := Real.sqrt N))).subset fun w hw ↦ ⟨?_, hw.1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le hw.2.le

private lemma exists_intVec_sub_of_mem_stdEuclideanLattice {p₀ p : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ ZLattice.stdEuclideanLattice 2) (hp : p ∈ ZLattice.stdEuclideanLattice 2) :
    ∃ v : Fin 2 → ℤ, p - p₀ = WithLp.toLp 2 ![(v 0 : ℝ), (v 1 : ℝ)] := by
  have hL : p - p₀ ∈ ZLattice.stdEuclideanLattice 2 :=
    (ZLattice.stdEuclideanLattice 2).sub_mem hp hp₀
  obtain ⟨v₀, hv₀⟩ := (ZLattice.mem_stdEuclideanLattice_iff.mp hL) 0
  obtain ⟨v₁, hv₁⟩ := (ZLattice.mem_stdEuclideanLattice_iff.mp hL) 1
  exact ⟨![v₀, v₁], by ext i; fin_cases i <;> [exact hv₀; exact hv₁]⟩

/-- General circle bound: for every `ε > 0`, there is `C > 0` such that every circle of radius
`R ≥ 1 / 2` in `ℝ²` passes through at most `C * R ^ ε` integer lattice points. -/
theorem exists_card_sphere_inter_stdEuclideanLattice_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ R : ℝ, 1 / 2 ≤ R → ∀ c : EuclideanSpace ℝ (Fin 2),
      ((Metric.sphere c R ∩
        (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) ≤
        C * R ^ ε := by
  obtain ⟨C₀, hC₀, hOrigin⟩ := exists_ncard_normSq_inter_stdEuclideanLattice_le_rpow
    (show (0 : ℝ) < ε / 3 by positivity)
  refine ⟨max (2 * (2 : ℝ) ^ ε) (C₀ * (64 : ℝ) ^ (ε / 6)), by positivity, fun R hR c ↦ ?_⟩
  set S := Metric.sphere c R ∩ (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))
  have hR_pos : 0 < R := by linarith
  by_cases hcard : S.ncard ≤ 2
  · have h2 : (S.ncard : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hpow : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ ε * R ^ ε := by
      have hhalf : (1 / 2 : ℝ) ^ ε ≤ R ^ ε := Real.rpow_le_rpow (by positivity) hR hε.le
      have hprod : (2 : ℝ) ^ ε * (1 / 2 : ℝ) ^ ε = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
      calc (2 : ℝ) = 2 * ((2 : ℝ) ^ ε * (1 / 2 : ℝ) ^ ε) := by rw [hprod, mul_one]
        _ = 2 * (2 : ℝ) ^ ε * (1 / 2 : ℝ) ^ ε := by ring
        _ ≤ 2 * (2 : ℝ) ^ ε * R ^ ε := by gcongr
    exact h2.trans (hpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hgt : 2 < S.ncard := Nat.lt_of_not_le hcard
    obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, hp₀₁, hp₀₂, hp₁₂⟩ :=
      (Set.two_lt_ncard (finite_sphere_inter_stdEuclideanLattice c R)).mp hgt
    obtain ⟨a, haVec⟩ := exists_intVec_sub_of_mem_stdEuclideanLattice hp₀.2 hp₁.2
    obtain ⟨b, hbVec⟩ := exists_intVec_sub_of_mem_stdEuclideanLattice hp₀.2 hp₂.2
    have ha0 : a ≠ 0 := fun h ↦ hp₀₁.symm (sub_eq_zero.mp (by
      rw [haVec, h]; ext i; fin_cases i <;> simp))
    have hb0 : b ≠ 0 := fun h ↦ hp₀₂.symm (sub_eq_zero.mp (by
      rw [hbVec, h]; ext i; fin_cases i <;> simp))
    have hab : a ≠ b := fun h ↦ hp₁₂ (sub_left_inj.mp (by rw [haVec, hbVec, h]))
    let c' := c - p₀
    have hc'0 : dist c' 0 = R := by
      have h := Metric.mem_sphere.mp hp₀.1; rw [dist_comm] at h
      simpa [c', dist_eq_norm] using h
    have hc'a : dist c' (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]) = R := by
      have h := Metric.mem_sphere.mp hp₁.1; rw [dist_comm, ← haVec]
      simpa [c', dist_eq_norm, dist_comm] using h
    have hc'b : dist c' (WithLp.toLp 2 ![(b 0 : ℝ), (b 1 : ℝ)]) = R := by
      have h := Metric.mem_sphere.mp hp₂.1; rw [dist_comm, ← hbVec]
      simpa [c', dist_eq_norm, dist_comm] using h
    have hΔ : cramerDet a b ≠ 0 :=
      cramerDet_ne_zero_of_dist_eq ha0 hb0 hab (hc'0.trans hc'a.symm) (hc'0.trans hc'b.symm)
    have hc'_eq : c' = cramerCenter a b :=
      eq_cramerCenter_of_dist_eq hΔ (hc'0.trans hc'a.symm) (hc'0.trans hc'b.symm)
    let Δ := cramerDet a b
    have hΔR : (Δ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
    let N : ℕ := (cramerNum0 a b).natAbs ^ 2 + (cramerNum1 a b).natAbs ^ 2
    have hN_pos : 1 ≤ N := cramerNum_sq_pos_of_cramerDet_ne_zero hΔ
    have hN_cast : (N : ℝ) = (cramerNum0 a b : ℝ) ^ 2 + (cramerNum1 a b : ℝ) ^ 2 := by
      have hZ : (N : ℤ) = cramerNum0 a b ^ 2 + cramerNum1 a b ^ 2 := by
        simp only [N, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
      exact_mod_cast hZ
    have hΔc'_eq :
        (Δ : ℝ) • c' = WithLp.toLp 2 ![(cramerNum0 a b : ℝ), (cramerNum1 a b : ℝ)] := by
      rw [hc'_eq]; ext i; fin_cases i <;> simp [Δ, mul_div_cancel₀ _ hΔR]
    have hΔc'_norm : ‖(Δ : ℝ) • c'‖ ^ 2 = (N : ℝ) := by
      rw [hΔc'_eq, normSq_intVec]; push_cast; rw [hN_cast]
    have hΔR_sq : (Δ : ℝ) ^ 2 * R ^ 2 = (N : ℝ) := by
      have hc'_norm : ‖c'‖ = R := by simpa [dist_zero_right] using hc'0
      rw [← hΔc'_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc'_norm]
    have hΔ_sq_le : (Δ : ℝ) ^ 2 ≤ 64 * R ^ 4 :=
      cramerDet_sq_le_of_mem_sphere hp₀.1 hp₁.1 hp₂.1 haVec hbVec
    have hN_le : (N : ℝ) ≤ 64 * R ^ 6 := by
      rw [← hΔR_sq]
      calc (Δ : ℝ) ^ 2 * R ^ 2 ≤ (64 * R ^ 4) * R ^ 2 := by gcongr
        _ = 64 * R ^ 6 := by ring
    let T : Set (EuclideanSpace ℝ (Fin 2)) :=
      {w | w ∈ (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ‖w‖ ^ 2 = (N : ℝ)}
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (Δ : ℝ) • (z - p₀) - (Δ : ℝ) • c'
    have hfz_eq (z : EuclideanSpace ℝ (Fin 2)) : f z = (Δ : ℝ) • (z - c) := by
      simp only [f, c']; module
    have hf_maps : ∀ z ∈ S, f z ∈ T := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have hzL : z - p₀ ∈ ZLattice.stdEuclideanLattice 2 :=
          (ZLattice.stdEuclideanLattice 2).sub_mem hz.2 hp₀.2
        have h1 : (Δ : ℝ) • (z - p₀) ∈ ZLattice.stdEuclideanLattice 2 := by
          simpa [Int.cast_smul_eq_zsmul] using (ZLattice.stdEuclideanLattice 2).smul_mem Δ hzL
        have h2 : (Δ : ℝ) • c' ∈ ZLattice.stdEuclideanLattice 2 := by
          rw [hΔc'_eq]; exact mem_stdEuclideanLattice_toLp_int _ _
        exact (ZLattice.stdEuclideanLattice 2).sub_mem h1 h2
      · have hzc : ‖z - c‖ = R := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hz.1
        rw [hfz_eq z, norm_smul, Real.norm_eq_abs, hzc, mul_pow, sq_abs, hΔR_sq]
    have hf_inj : Set.InjOn f S := by
      intro z₁ _ z₂ _ heq
      rw [hfz_eq z₁, hfz_eq z₂] at heq
      exact sub_left_inj.mp ((smul_right_inj hΔR).mp heq)
    have hcard_le : S.ncard ≤ T.ncard :=
      Set.ncard_le_ncard_of_injOn f hf_maps hf_inj (finite_normSq_inter_stdEuclideanLattice N)
    have hT_bound : (T.ncard : ℝ) ≤ C₀ * (N : ℝ) ^ (ε / 6) := by
      have hO := hOrigin N hN_pos; rw [show (ε / 3) / 2 = ε / 6 by ring] at hO; exact hO
    have hN_rpow : (N : ℝ) ^ (ε / 6) ≤ (64 : ℝ) ^ (ε / 6) * R ^ ε := by
      calc (N : ℝ) ^ (ε / 6) ≤ (64 * R ^ 6) ^ (ε / 6) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity)
        _ = (64 : ℝ) ^ (ε / 6) * (R ^ 6) ^ (ε / 6) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (64 : ℝ) ^ (ε / 6) * R ^ ε := by
            rw [← Real.rpow_natCast R 6, ← Real.rpow_mul hR_pos.le]; congr 2; norm_num; ring
    calc (S.ncard : ℝ) ≤ (T.ncard : ℝ) := by exact_mod_cast hcard_le
      _ ≤ C₀ * (N : ℝ) ^ (ε / 6) := hT_bound
      _ ≤ C₀ * ((64 : ℝ) ^ (ε / 6) * R ^ ε) := by gcongr
      _ = C₀ * (64 : ℝ) ^ (ε / 6) * R ^ ε := by ring
      _ ≤ max (2 * (2 : ℝ) ^ ε) (C₀ * (64 : ℝ) ^ (ε / 6)) * R ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Every circle of radius `R` in `ℝ²` passes through at most `O(R ^ ε)` integer lattice points
as `R → ∞`, for every `ε > 0`. -/
theorem integer_points_on_circle {ε : ℝ} (hε : 0 < ε) :
    (fun R : ℝ ↦ (maxCircleIntPoints R : ℝ)) =O[Filter.atTop] (fun R : ℝ ↦ R ^ ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_card_sphere_inter_stdEuclideanLattice_le_rpow hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, (Filter.eventually_ge_atTop (1 / 2 : ℝ)).mono fun R hR ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_ncard_sphere_inter_stdEuclideanLattice_eq_maxCircleIntPoints R
  have hR0 : 0 ≤ R := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hR0 _), ← hc]
  exact hbound R hR c

/-- Non-vacuity witness: for every `R ≥ 0`, `1 ≤ maxCircleIntPoints R`. -/
theorem one_le_maxCircleIntPoints {R : ℝ} (hR : 0 ≤ R) : 1 ≤ maxCircleIntPoints R := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere c R ∩ (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨?_, (ZLattice.stdEuclideanLattice 2).zero_mem⟩
    rw [Metric.mem_sphere, dist_zero_left]
    have hsq : ‖c‖ ^ 2 = R ^ 2 := by
      rw [norm_sq_euclid2]; change R ^ 2 + 0 ^ 2 = R ^ 2; ring
    nlinarith [norm_nonneg c]
  have hpos : 0 < (Metric.sphere c R ∩
      (ZLattice.stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard :=
    (Set.ncard_pos (finite_sphere_inter_stdEuclideanLattice c R)).mpr ⟨0, h0_mem⟩
  exact hpos.trans_le (card_sphere_inter_stdEuclideanLattice_le_maxCircleIntPoints c R)

/-- Source erratum witness (Appendix A, line 1447): for the linearly independent integer vectors
`a = ![1, 0]` and `b = ![1, 1]` (`cramerDet a b = 2 ≠ 0`), the printed formula
`(a₀² + a₁²) b₁ - (b₀² + b₁²) a₀` evaluates to `-1 ≠ 1 = cramerNum0 a b`, and the resulting point
`(-1/2, 1/2)` is not equidistant from `0` and `a`. -/
theorem cramerNum0_printed_typo_ne :
    let a : Fin 2 → ℤ := ![1, 0]
    let b : Fin 2 → ℤ := ![1, 1]
    let printedNum0 := (a 0 ^ 2 + a 1 ^ 2) * b 1 - (b 0 ^ 2 + b 1 ^ 2) * a 0
    let printedCenter : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(printedNum0 : ℝ) / (cramerDet a b : ℝ),
        (cramerNum1 a b : ℝ) / (cramerDet a b : ℝ)]
    cramerDet a b ≠ 0 ∧ printedNum0 ≠ cramerNum0 a b ∧
      dist printedCenter 0 ≠ dist printedCenter (WithLp.toLp 2 ![(a 0 : ℝ), (a 1 : ℝ)]) := by
  intro a b printedNum0 printedCenter
  have hΔ : cramerDet a b = 2 := by decide
  have hpr : printedNum0 = -1 := by decide
  have htrue : cramerNum0 a b = 1 := by decide
  have h1 : cramerNum1 a b = 1 := by decide
  refine ⟨by omega, by omega, ?_⟩
  intro heq
  have hsys := (dist_zero_eq_dist_intVec_iff a printedCenter).mp heq
  have h0 : printedCenter 0 = (-1 : ℝ) / 2 := by simp [printedCenter, hpr, hΔ]
  have h1c : printedCenter 1 = (1 : ℝ) / 2 := by simp [printedCenter, h1, hΔ]
  rw [h0, h1c] at hsys
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one] at hsys
  norm_num at hsys

end Papers.arxiv_2204_01077

end
