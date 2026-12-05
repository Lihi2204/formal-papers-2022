module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.TwoStateCombinatorial
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Complex.Exponential

/-!
# Two-State Markov Chain Model: Complex Contour Integral and Residue Analysis

Formalizes the complex contour integral and residue evaluation of the two-state Markov chain
cycle and path moment generating functions from Section 4.2 of `arXiv:2201.00582v1` under
standard Lean axioms:

* `kroneckerDelta_eq_circleIntegral`: Kronecker delta contour integral.
* `twoStateZ1`, `twoStateZ2`, `twoStateTiltedNegDet`: inverse-eigenvalue poles `z*_1 = Λ_-⁻¹`,
  `z*_2 = Λ_+⁻¹`, and `-det(Π_s)`.
* `twoStateCyclesContour`, `twoStatePathsContour`, `twoStateCyclesRes`, `twoStatePathsRes`:
  contour integral and explicit residue representations.
* `twoStateCyclesContour_eq_res`, `twoStatePathsContour_eq_res`, `exists_contour_radius`:
  contour-to-residue evaluations on small circles avoiding `z*_1, z*_2, (1 - p)⁻¹`.
* `twoStatePathsRes_eq_twoStatePathsMGF`, `twoStateCyclesRes_eq_twoStateCyclesMGF`,
  `twoStateCyclesRes_add_twoStatePathsRes_eq_spectral`,
  `twoStateCyclesContour_add_twoStatePathsContour_eq_spectral`: equivalence with the
  combinatorial and spectral moment generating functions.

## Source correspondence

* `arXiv:2201.00582v1` (`Main_Combinatorial.tex`), Section 4.2: `eq:2StateCyclesC`,
  `eq:2StatePathsC`, `eq:z1*`, `eq:z2*`, `eq:2StateCyclesR`, `eq:2StatePathsR`,
  `eq:2StateCyclesFin`, `eq:2StatePathsFin`, and lines 505–550.
-/

namespace Papers.arxiv_2201_00582

open Complex Finset Metric Real

public section

section KroneckerDelta

/-- Contour integral representation of the Kronecker delta `(2 π i)⁻¹ ∮_{|z|=R} z^{i-j-1} dz`
for any nonzero radius `R : ℝ`. -/
theorem kroneckerDelta_eq_circleIntegral (i j : ℤ) {R : ℝ} (hR : R ≠ 0) :
    ((2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(0, R), (z : ℂ) ^ (i - j - 1)) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show i - i - 1 = (-1 : ℤ) by ring,
      show (fun z : ℂ ↦ z ^ (-1 : ℤ)) = fun z : ℂ ↦ (z - 0)⁻¹ by ext z; rw [zpow_neg_one, sub_zero],
      circleIntegral.integral_sub_center_inv 0 hR, inv_mul_cancel₀ h2piI]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      show (∮ z in C((0 : ℂ), R), (z : ℂ) ^ (i - j - 1)) = 0 by
        simpa only [sub_zero] using
          circleIntegral.integral_sub_zpow_of_ne (by omega : i - j - 1 ≠ -1) 0 0 R,
      mul_zero]

end KroneckerDelta

section InverseEigenvalues

/-- First inverse-eigenvalue pole `z*_1 = 2 / (2 - p - q - √Δ)`. -/
@[expose] noncomputable def twoStateZ1 (p q s : ℝ) : ℝ :=
  2 / (2 - p - q - Real.sqrt (twoStateDiscriminant p q s))

theorem twoStateZ1_def (p q s : ℝ) :
    twoStateZ1 p q s = 2 / (2 - p - q - Real.sqrt (twoStateDiscriminant p q s)) := rfl

/-- Second inverse-eigenvalue pole `z*_2 = 2 / (2 - p - q + √Δ)`. -/
@[expose] noncomputable def twoStateZ2 (p q s : ℝ) : ℝ :=
  2 / (2 - p - q + Real.sqrt (twoStateDiscriminant p q s))

theorem twoStateZ2_def (p q s : ℝ) :
    twoStateZ2 p q s = 2 / (2 - p - q + Real.sqrt (twoStateDiscriminant p q s)) := rfl

/-- Negated determinant `-det(Π_s) = e^s p q - p q + q + p - 1`. -/
@[expose] noncomputable def twoStateTiltedNegDet (p q s : ℝ) : ℝ :=
  Real.exp s * p * q - p * q + q + p - 1

theorem twoStateTiltedNegDet_def (p q s : ℝ) :
    twoStateTiltedNegDet p q s = Real.exp s * p * q - p * q + q + p - 1 := rfl

/-- Relation `twoStateTiltedNegDet p q s = -(Λ_+ Λ_-)`. -/
theorem twoStateTiltedNegDet_eq_neg_lambdaMul {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) :
    twoStateTiltedNegDet p q s = -(twoStateLambdaPlus p q s * twoStateLambdaMinus p q s) := by
  rw [twoStateTiltedNegDet_def, twoStateLambdaPlus_mul_twoStateLambdaMinus hΔ]; ring

/-- When `Δ ≥ 0` and `twoStateTiltedNegDet p q s ≠ 0`, `Λ_+ ≠ 0`. -/
theorem twoStateLambdaPlus_ne_zero {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) : twoStateLambdaPlus p q s ≠ 0 := fun h0 ↦ by
  have h := twoStateTiltedNegDet_eq_neg_lambdaMul hΔ; rw [h0, zero_mul, neg_zero] at h; exact hD h

/-- When `Δ ≥ 0` and `twoStateTiltedNegDet p q s ≠ 0`, `Λ_- ≠ 0`. -/
theorem twoStateLambdaMinus_ne_zero {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) : twoStateLambdaMinus p q s ≠ 0 := fun h0 ↦ by
  have h := twoStateTiltedNegDet_eq_neg_lambdaMul hΔ; rw [h0, mul_zero, neg_zero] at h; exact hD h

/-- Identification `z*_1 = Λ_-⁻¹` whenever `Λ_- ≠ 0`. -/
theorem twoStateZ1_eq_inv_lambdaMinus {p q s : ℝ} (h : twoStateLambdaMinus p q s ≠ 0) :
    twoStateZ1 p q s = (twoStateLambdaMinus p q s)⁻¹ := by
  have hden : 2 - p - q - Real.sqrt (twoStateDiscriminant p q s) ≠ 0 := fun h0 ↦
    h (by rw [twoStateLambdaMinus_def, h0, zero_div])
  rw [twoStateZ1_def, twoStateLambdaMinus_def]; field_simp [hden]

/-- Identification `z*_2 = Λ_+⁻¹` whenever `Λ_+ ≠ 0`. -/
theorem twoStateZ2_eq_inv_lambdaPlus {p q s : ℝ} (h : twoStateLambdaPlus p q s ≠ 0) :
    twoStateZ2 p q s = (twoStateLambdaPlus p q s)⁻¹ := by
  have hden : 2 - p - q + Real.sqrt (twoStateDiscriminant p q s) ≠ 0 := fun h0 ↦
    h (by rw [twoStateLambdaPlus_def, h0, zero_div])
  rw [twoStateZ2_def, twoStateLambdaPlus_def]; field_simp [hden]

/-- When `Δ ≥ 0` and `twoStateTiltedNegDet p q s ≠ 0`, `z*_1 ≠ 0`. -/
theorem twoStateZ1_ne_zero {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) : twoStateZ1 p q s ≠ 0 := by
  have hm := twoStateLambdaMinus_ne_zero hΔ hD
  rw [twoStateZ1_eq_inv_lambdaMinus hm]; exact inv_ne_zero hm

/-- When `Δ ≥ 0` and `twoStateTiltedNegDet p q s ≠ 0`, `z*_2 ≠ 0`. -/
theorem twoStateZ2_ne_zero {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) : twoStateZ2 p q s ≠ 0 := by
  have hp := twoStateLambdaPlus_ne_zero hΔ hD
  rw [twoStateZ2_eq_inv_lambdaPlus hp]; exact inv_ne_zero hp

/-- Product identity `z*_1 * z*_2 = -(twoStateTiltedNegDet p q s)⁻¹`. -/
theorem twoStateZ1_mul_twoStateZ2 {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) :
    twoStateZ1 p q s * twoStateZ2 p q s = -(twoStateTiltedNegDet p q s)⁻¹ := by
  rw [twoStateZ1_eq_inv_lambdaMinus (twoStateLambdaMinus_ne_zero hΔ hD),
    twoStateZ2_eq_inv_lambdaPlus (twoStateLambdaPlus_ne_zero hΔ hD),
    twoStateTiltedNegDet_eq_neg_lambdaMul hΔ, ← mul_inv, mul_comm, inv_neg, neg_neg]

/-- Sum identity `z*_1 + z*_2 = -(2 - p - q) / twoStateTiltedNegDet p q s`. -/
theorem twoStateZ1_add_twoStateZ2 {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) :
    twoStateZ1 p q s + twoStateZ2 p q s = -(2 - p - q) / twoStateTiltedNegDet p q s := by
  have hp := twoStateLambdaPlus_ne_zero hΔ hD; have hm := twoStateLambdaMinus_ne_zero hΔ hD
  rw [twoStateZ1_eq_inv_lambdaMinus hm, twoStateZ2_eq_inv_lambdaPlus hp,
    twoStateTiltedNegDet_eq_neg_lambdaMul hΔ]
  have hsum := twoStateLambdaPlus_add_twoStateLambdaMinus p q s
  field_simp [hp, hm]; linarith

/-- Difference identity `z*_1 - z*_2 = -√Δ / twoStateTiltedNegDet p q s`. -/
theorem twoStateZ1_sub_twoStateZ2 {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) :
    twoStateZ1 p q s - twoStateZ2 p q s =
      -Real.sqrt (twoStateDiscriminant p q s) / twoStateTiltedNegDet p q s := by
  have hp := twoStateLambdaPlus_ne_zero hΔ hD; have hm := twoStateLambdaMinus_ne_zero hΔ hD
  rw [twoStateZ1_eq_inv_lambdaMinus hm, twoStateZ2_eq_inv_lambdaPlus hp,
    twoStateTiltedNegDet_eq_neg_lambdaMul hΔ]
  have hdiff : twoStateLambdaPlus p q s - twoStateLambdaMinus p q s =
      Real.sqrt (twoStateDiscriminant p q s) := by
    rw [twoStateLambdaPlus_def, twoStateLambdaMinus_def]; ring
  field_simp [hp, hm]; linarith

/-- Distinctness of the poles `z*_1 ≠ z*_2` whenever `Δ > 0` and `twoStateTiltedNegDet ≠ 0`. -/
theorem twoStateZ1_ne_twoStateZ2 {p q s : ℝ} (hΔ : 0 < twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) : twoStateZ1 p q s ≠ twoStateZ2 p q s := fun heq ↦ by
  have hsub := twoStateZ1_sub_twoStateZ2 hΔ.le hD
  rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hsub
  rcases hsub with hsqrt | hdet
  · linarith [Real.sqrt_pos.mpr hΔ]
  · exact hD hdet

private lemma twoStateTiltedNegDet_mul_prod {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) :
    twoStateTiltedNegDet p q s * (twoStateZ1 p q s * twoStateZ2 p q s) = -1 := by
  rw [twoStateZ1_mul_twoStateZ2 hΔ hD, mul_neg, mul_inv_cancel₀ hD]

private lemma twoStateTiltedNegDet_mul_sum {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) :
    twoStateTiltedNegDet p q s * (twoStateZ1 p q s + twoStateZ2 p q s) = -(2 - p - q) := by
  rw [twoStateZ1_add_twoStateZ2 hΔ hD, mul_div_cancel₀ _ hD]

/-- Quadratic denominator factorization identity in `ℝ`. -/
theorem twoStateTiltedNegDet_mul_sub_z1_z2 {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) (z : ℝ) :
    twoStateTiltedNegDet p q s * (z - twoStateZ1 p q s) * (z - twoStateZ2 p q s) =
      -((z * (1 - p) - 1) * (z * (1 - q) - 1) - Real.exp s * p * q * z ^ 2) := by
  linear_combination -z * twoStateTiltedNegDet_mul_sum hΔ hD +
    twoStateTiltedNegDet_mul_prod hΔ hD + z ^ 2 * twoStateTiltedNegDet_def p q s

/-- Quadratic denominator factorization identity in `ℂ`. -/
theorem twoStateTiltedNegDet_mul_sub_z1_z2_complex {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) (z : ℂ) :
    (twoStateTiltedNegDet p q s : ℂ) * (z - twoStateZ1 p q s) * (z - twoStateZ2 p q s) =
      -((z * (1 - p) - 1) * (z * (1 - q) - 1) - Complex.exp s * p * q * z ^ 2) := by
  have hmul : (twoStateTiltedNegDet p q s : ℂ) * (twoStateZ1 p q s * twoStateZ2 p q s) = -1 := by
    exact_mod_cast twoStateTiltedNegDet_mul_prod hΔ hD
  have hadd : (twoStateTiltedNegDet p q s : ℂ) * (twoStateZ1 p q s + twoStateZ2 p q s) =
      -(2 - (p : ℂ) - q) := by exact_mod_cast twoStateTiltedNegDet_mul_sum hΔ hD
  have hdet : (twoStateTiltedNegDet p q s : ℂ) = Complex.exp s * p * q - p * q + q + p - 1 := by
    rw [twoStateTiltedNegDet_def]; push_cast; rfl
  linear_combination -z * hadd + hmul + z ^ 2 * hdet

/-- Key residue identity relating `(1 + (-1 + p) z*_1) (1 + (-1 + p) z*_2)` to `e^s p q`. -/
theorem twoStateTiltedNegDet_mul_poleFactors {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) :
    twoStateTiltedNegDet p q s * (1 + (-1 + p) * twoStateZ1 p q s) *
        (1 + (-1 + p) * twoStateZ2 p q s) = Real.exp s * p * q := by
  linear_combination twoStateTiltedNegDet_def p q s +
    (-1 + p) * twoStateTiltedNegDet_mul_sum hΔ hD +
    (-1 + p) ^ 2 * twoStateTiltedNegDet_mul_prod hΔ hD

end InverseEigenvalues

section ContourIntegralsAndResidues

/-- Contour integral formula for `Z_{2,n}^{Cycles}(s)`, written with `(z : ℂ) ^ (1 - (n : ℤ))`
to represent all `n : ℕ` uniformly. -/
@[expose] noncomputable def twoStateCyclesContour (p q s : ℝ) (ε : ℝ) (n : ℕ) : ℂ :=
  (1 - (p : ℂ)) ^ n +
    ((twoStateTiltedNegDet p q s : ℂ)⁻¹ * (2 * ↑Real.pi * Complex.I)⁻¹) *
      ∮ z in C(0, ε),
        (z : ℂ) ^ (1 - (n : ℤ)) *
          ((Complex.exp s * p * q) /
            ((z * (1 - p) - 1) * (z - twoStateZ1 p q s) * (z - twoStateZ2 p q s)))

theorem twoStateCyclesContour_def (p q s : ℝ) (ε : ℝ) (n : ℕ) :
    twoStateCyclesContour p q s ε n =
      (1 - (p : ℂ)) ^ n +
        ((twoStateTiltedNegDet p q s : ℂ)⁻¹ * (2 * ↑Real.pi * Complex.I)⁻¹) *
          ∮ z in C(0, ε),
            (z : ℂ) ^ (1 - (n : ℤ)) *
              ((Complex.exp s * p * q) /
                ((z * (1 - p) - 1) * (z - twoStateZ1 p q s) * (z - twoStateZ2 p q s))) := rfl

/-- Contour integral formula for `Z_{2,n}^{Paths}(s)`. -/
@[expose] noncomputable def twoStatePathsContour (p q s : ℝ) (ε : ℝ) (n : ℕ) : ℂ :=
  -((twoStateTiltedNegDet p q s : ℂ)⁻¹ * (2 * ↑Real.pi * Complex.I)⁻¹) *
    ∮ z in C(0, ε),
      (z : ℂ) ^ (-(n : ℤ)) *
        ((Complex.exp s * p) / ((z - twoStateZ1 p q s) * (z - twoStateZ2 p q s)))

theorem twoStatePathsContour_def (p q s : ℝ) (ε : ℝ) (n : ℕ) :
    twoStatePathsContour p q s ε n =
      -((twoStateTiltedNegDet p q s : ℂ)⁻¹ * (2 * ↑Real.pi * Complex.I)⁻¹) *
        ∮ z in C(0, ε),
          (z : ℂ) ^ (-(n : ℤ)) *
            ((Complex.exp s * p) / ((z - twoStateZ1 p q s) * (z - twoStateZ2 p q s))) := rfl

/-- Explicit residue evaluation of `Z_{2,n}^{Cycles}(s)`. -/
@[expose] noncomputable def twoStateCyclesRes (p q s : ℝ) (n : ℕ) : ℝ :=
  let z1 := twoStateZ1 p q s; let z2 := twoStateZ2 p q s
  (1 - p) ^ n +
    (Real.exp s * p * q * (z2 ^ (-(n : ℤ))) *
      (z1 * ((z2 / z1) ^ n - (z2 - p * z2) ^ n) +
        z2 * (-1 + (z2 - p * z2) ^ n + (-1 + p) * z1 * (-1 + (z2 / z1) ^ n)))) /
      (twoStateTiltedNegDet p q s *
        ((1 + (-1 + p) * z1) * (z1 - z2) * (1 + (-1 + p) * z2)))

theorem twoStateCyclesRes_def (p q s : ℝ) (n : ℕ) :
    twoStateCyclesRes p q s n =
      let z1 := twoStateZ1 p q s; let z2 := twoStateZ2 p q s
      (1 - p) ^ n +
        (Real.exp s * p * q * (z2 ^ (-(n : ℤ))) *
          (z1 * ((z2 / z1) ^ n - (z2 - p * z2) ^ n) +
            z2 * (-1 + (z2 - p * z2) ^ n + (-1 + p) * z1 * (-1 + (z2 / z1) ^ n)))) /
          (twoStateTiltedNegDet p q s *
            ((1 + (-1 + p) * z1) * (z1 - z2) * (1 + (-1 + p) * z2))) := rfl

/-- Explicit residue evaluation of `Z_{2,n}^{Paths}(s)`. -/
@[expose] noncomputable def twoStatePathsRes (p q s : ℝ) (n : ℕ) : ℝ :=
  let z1 := twoStateZ1 p q s; let z2 := twoStateZ2 p q s
  (Real.exp s * p * (z2 ^ (-(n : ℤ))) * (-1 + (z2 / z1) ^ n)) /
    (twoStateTiltedNegDet p q s * (z1 - z2))

theorem twoStatePathsRes_def (p q s : ℝ) (n : ℕ) :
    twoStatePathsRes p q s n =
      let z1 := twoStateZ1 p q s; let z2 := twoStateZ2 p q s
      (Real.exp s * p * (z2 ^ (-(n : ℤ))) * (-1 + (z2 / z1) ^ n)) /
        (twoStateTiltedNegDet p q s * (z1 - z2)) := rfl

/-- Existence of a small positive contour radius `ε` avoiding `z*_1`, `z*_2`, and `(1 - p)⁻¹`. -/
theorem exists_contour_radius {p q s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < |twoStateZ1 p q s| ∧ ε < |twoStateZ2 p q s| ∧
      ε * |1 - p| < 1 := by
  have hΔ := (twoStateDiscriminant_pos hp0 hq0 s).le
  have h1p : 0 < |1 - p| := abs_pos.mpr (sub_ne_zero.mpr hp1.ne')
  let M : ℝ := min |twoStateZ1 p q s| (min |twoStateZ2 p q s| |1 - p|⁻¹)
  have hM : 0 < M := lt_min (abs_pos.mpr (twoStateZ1_ne_zero hΔ hD))
    (lt_min (abs_pos.mpr (twoStateZ2_ne_zero hΔ hD)) (inv_pos.mpr h1p))
  refine ⟨M / 2, half_pos hM, (half_lt_self hM).trans_le (min_le_left _ _),
    (half_lt_self hM).trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  have hlt : M / 2 < |1 - p|⁻¹ :=
    (half_lt_self hM).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  simpa [inv_mul_cancel₀ h1p.ne'] using mul_lt_mul_of_pos_right hlt h1p

private lemma sphere_ne_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ z ∈ sphere (0 : ℂ) ε, z ≠ 0 := fun z hz h0 ↦ by
  have h := mem_sphere_zero_iff_norm.mp hz; rw [h0, norm_zero] at h; linarith

private lemma sphere_sub_ne_zero {ε : ℝ} {w : ℂ} (hw : ε < ‖w‖) :
    ∀ z ∈ sphere (0 : ℂ) ε, z - w ≠ 0 := fun z hz h0 ↦ by
  have h := mem_sphere_zero_iff_norm.mp hz; rw [sub_eq_zero.mp h0] at h; linarith

private lemma circleIntegrable_zpow_div_sub {ε : ℝ} (hε : 0 < ε) {w : ℂ}
    (hw : ε < ‖w‖) (c : ℂ) (r : ℤ) :
    CircleIntegrable (fun z : ℂ ↦ c * (z ^ r / (z - w))) 0 ε :=
  (continuousOn_const.mul ((continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl
    (sphere_ne_zero hε z hz)).div (continuousOn_id.sub continuousOn_const)
      (sphere_sub_ne_zero hw))).circleIntegrable hε.le

private lemma twoState_poleFactors_ne_zero {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) :
    1 + (-1 + p) * twoStateZ1 p q s ≠ 0 ∧ 1 + (-1 + p) * twoStateZ2 p q s ≠ 0 := by
  have hprod := twoStateTiltedNegDet_mul_poleFactors (twoStateDiscriminant_pos hp hq s).le hD
  have hexp : Real.exp s * p * q ≠ 0 := by positivity
  exact ⟨fun h0 ↦ by rw [h0, mul_zero, zero_mul] at hprod; exact hexp hprod.symm,
    fun h0 ↦ by rw [h0, mul_zero] at hprod; exact hexp hprod.symm⟩

private lemma geom_sum_sub_mul_eq (z w : ℂ) (hw0 : w ≠ 0) (m : ℕ) :
    (w - z) * ∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * z ^ k = 1 - z ^ m / w ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    field_simp [pow_ne_zero (m + 1) hw0, pow_ne_zero m hw0]; ring

private lemma zpow_neg_div_sub_eq {z w : ℂ} (hz0 : z ≠ 0) (hw0 : w ≠ 0) (hzw : z ≠ w)
    (m : ℕ) :
    z ^ (-(m : ℤ)) / (z - w) =
      -(∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * z ^ ((k : ℤ) - (m : ℤ))) +
        (w ^ m * (z - w))⁻¹ := by
  have hzw' := sub_ne_zero.mpr hzw; have hwm := pow_ne_zero m hw0
  refine (eq_div_of_mul_eq hzw' ?_).symm
  have hpow : ∀ k : ℕ, (w ^ (k + 1))⁻¹ * z ^ ((k : ℤ) - (m : ℤ)) =
      z ^ (-(m : ℤ)) * ((w ^ (k + 1))⁻¹ * z ^ k) := fun k ↦ by
    rw [sub_eq_add_neg, zpow_add₀ hz0, zpow_natCast]; ring
  simp_rw [hpow, ← Finset.mul_sum]
  have hzm : z ^ (-(m : ℤ)) * z ^ m = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hz0)]
  calc (-(z ^ (-(m : ℤ)) * ∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * z ^ k) +
          (w ^ m * (z - w))⁻¹) * (z - w)
      = z ^ (-(m : ℤ)) * ((w - z) * ∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * z ^ k) +
          (w ^ m * (z - w))⁻¹ * (z - w) := by ring
    _ = z ^ (-(m : ℤ)) * (1 - z ^ m / w ^ m) + (w ^ m)⁻¹ := by
        rw [geom_sum_sub_mul_eq z w hw0 m]; congr 1; field_simp [hwm, hzw']
    _ = z ^ (-(m : ℤ)) := by rw [mul_sub, mul_one, mul_div_assoc', hzm, one_div]; ring

private lemma circleIntegral_zpow_div_sub {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε < ‖w‖)
    (r : ℤ) :
    ((2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(0, ε), (z : ℂ) ^ r / (z - w)) =
      if r < 0 then -w ^ r else 0 := by
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  have hzw_cl : ∀ z ∈ closedBall (0 : ℂ) ε, z - w ≠ 0 := fun z hz hsub ↦ by
    have hzle := mem_closedBall_zero_iff.mp hz; rw [sub_eq_zero.mp hsub] at hzle; linarith
  have hzw_sp := sphere_sub_ne_zero hw; have hz0_sp := sphere_ne_zero hε
  by_cases hr : r < 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    set m : ℕ := (-r).toNat; have hm_pos : 0 < m := by omega
    rw [show r = -(m : ℤ) by omega]
    have hcongr : (∮ z in C(0, ε), (z : ℂ) ^ (-(m : ℤ)) / (z - w)) = ∮ z in C(0, ε),
        (-(∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * (z : ℂ) ^ ((k : ℤ) - (m : ℤ))) +
          (w ^ m * (z - w))⁻¹) :=
      circleIntegral.integral_congr hε.le fun z hz ↦
        zpow_neg_div_sub_eq (hz0_sp z hz) hw0 (sub_ne_zero.mp (hzw_sp z hz)) m
    have hint1 : CircleIntegrable (fun z : ℂ ↦
        -(∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * z ^ ((k : ℤ) - (m : ℤ)))) 0 ε := by
      refine (ContinuousOn.neg ?_).circleIntegrable hε.le
      induction Finset.range m using Finset.induction with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuousOn_const.mul
          (continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (hz0_sp z hz))).add ih
    have hint2 : CircleIntegrable (fun z : ℂ ↦ (w ^ m * (z - w))⁻¹) 0 ε :=
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).inv₀
        fun z hz ↦ mul_ne_zero (pow_ne_zero m hw0) (hzw_sp z hz)).circleIntegrable hε.le
    have hzero : (∮ z in C((0 : ℂ), ε), (w ^ m * (z - w))⁻¹) = 0 :=
      (((differentiableOn_const (w ^ m)).mul
        (differentiableOn_id.sub (differentiableOn_const w))).inv
          fun z hz ↦ mul_ne_zero (pow_ne_zero m hw0) (hzw_cl z hz)).mono
            closure_ball_subset_closedBall |>.diffContOnCl.circleIntegral_eq_zero hε.le
    have hsum_int : (∮ z in C((0 : ℂ), ε),
          -(∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * (z : ℂ) ^ ((k : ℤ) - (m : ℤ)))) =
        -∑ k ∈ Finset.range m,
          (w ^ (k + 1))⁻¹ * ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ ((k : ℤ) - (m : ℤ)) := by
      rw [show (∮ z in C((0 : ℂ), ε),
            -(∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * (z : ℂ) ^ ((k : ℤ) - (m : ℤ)))) =
          (-1 : ℂ) * ∮ z in C((0 : ℂ), ε),
            ∑ k ∈ Finset.range m, (w ^ (k + 1))⁻¹ * (z : ℂ) ^ ((k : ℤ) - (m : ℤ)) by
          rw [← circleIntegral.integral_const_mul]; congr 1; ext z; ring,
        circleIntegral.integral_fun_sum]
      · simp_rw [circleIntegral.integral_const_mul, neg_one_mul]
      · exact fun k _ ↦ (continuousOn_const.mul
          (continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (hz0_sp z hz))).circleIntegrable hε.le
    have hterm_sum : (∑ k ∈ Finset.range m,
          (w ^ (k + 1))⁻¹ * ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ ((k : ℤ) - (m : ℤ))) =
        (w ^ m)⁻¹ * (2 * ↑Real.pi * Complex.I) := by
      rw [Finset.sum_eq_single (m - 1)]
      · rw [Nat.sub_add_cancel hm_pos, show ((m - 1 : ℕ) : ℤ) - (m : ℤ) = -1 by omega,
          show (fun z : ℂ ↦ z ^ (-1 : ℤ)) = fun z : ℂ ↦ (z - 0)⁻¹ by
            ext z; rw [zpow_neg_one, sub_zero],
          circleIntegral.integral_sub_center_inv 0 hε.ne']
      · intro k hk hne
        have hklt : k < m := Finset.mem_range.mp hk
        rw [show (∮ z in C((0 : ℂ), ε), (z : ℂ) ^ ((k : ℤ) - (m : ℤ))) = 0 by
          simpa only [sub_zero] using
            circleIntegral.integral_sub_zpow_of_ne (by omega : (k : ℤ) - (m : ℤ) ≠ -1) 0 0 ε,
          mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.sub_lt hm_pos Nat.one_pos)) hmem
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hcongr, circleIntegral.integral_add hint1 hint2, hzero, add_zero, hsum_int, hterm_sum,
      zpow_neg, zpow_natCast]
    field_simp [h2piI, pow_ne_zero m hw0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
    set k : ℕ := r.toNat
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k / (z - w)) (closedBall (0 : ℂ) ε) :=
      (differentiableOn_id.pow k).div (differentiableOn_id.sub (differentiableOn_const w)) hzw_cl
    have hzero : (∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (k : ℤ) / (z - w)) = 0 := by
      simpa only [zpow_natCast] using
        (hdiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hε.le
    rw [show r = (k : ℤ) by omega, hzero, mul_zero]

private lemma zpow_neg_mul_div_pow {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    b ^ (-(n : ℤ)) * (b / a) ^ n = a ^ (-(n : ℤ)) := by
  rw [div_pow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp [pow_ne_zero n ha, pow_ne_zero n hb]

private lemma twoStateZ1_zpow_neg {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (k : ℕ) :
    twoStateZ1 p q s ^ (-(k : ℤ)) = twoStateLambdaMinus p q s ^ k := by
  rw [twoStateZ1_eq_inv_lambdaMinus (twoStateLambdaMinus_ne_zero hΔ hD),
    zpow_neg, zpow_natCast, inv_pow, inv_inv]

private lemma twoStateZ2_zpow_neg {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (k : ℕ) :
    twoStateZ2 p q s ^ (-(k : ℤ)) = twoStateLambdaPlus p q s ^ k := by
  rw [twoStateZ2_eq_inv_lambdaPlus (twoStateLambdaPlus_ne_zero hΔ hD),
    zpow_neg, zpow_natCast, inv_pow, inv_inv]

private lemma twoStatePathsRes_eq_simplified {p q s : ℝ}
    (hΔ : 0 < twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    twoStatePathsRes p q s n =
      (Real.exp s * p / (twoStateTiltedNegDet p q s * (twoStateZ1 p q s - twoStateZ2 p q s))) *
        (twoStateZ1 p q s ^ (-(n : ℤ)) - twoStateZ2 p q s ^ (-(n : ℤ))) := by
  have hr := zpow_neg_mul_div_pow (twoStateZ1_ne_zero hΔ.le hD) (twoStateZ2_ne_zero hΔ.le hD) n
  rw [twoStatePathsRes_def, show (Real.exp s * p * (twoStateZ2 p q s ^ (-(n : ℤ))) *
      (-1 + (twoStateZ2 p q s / twoStateZ1 p q s) ^ n)) /
      (twoStateTiltedNegDet p q s * (twoStateZ1 p q s - twoStateZ2 p q s)) =
    (Real.exp s * p / (twoStateTiltedNegDet p q s * (twoStateZ1 p q s - twoStateZ2 p q s))) *
      (twoStateZ2 p q s ^ (-(n : ℤ)) * (twoStateZ2 p q s / twoStateZ1 p q s) ^ n -
        twoStateZ2 p q s ^ (-(n : ℤ))) by ring, hr]

private lemma twoStateCyclesRes_eq_simplified {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    let z1 := twoStateZ1 p q s; let z2 := twoStateZ2 p q s
    twoStateCyclesRes p q s n =
      (Real.exp s * p * q / (twoStateTiltedNegDet p q s * (z1 - z2))) *
        (z1 ^ (1 - (n : ℤ)) / (1 + (-1 + p) * z1) -
          z2 ^ (1 - (n : ℤ)) / (1 + (-1 + p) * z2)) := by
  intro z1 z2
  have hΔ := twoStateDiscriminant_pos hp hq s
  have hz1 : z1 ≠ 0 := twoStateZ1_ne_zero hΔ.le hD
  have hz2 : z2 ≠ 0 := twoStateZ2_ne_zero hΔ.le hD
  have h12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr (twoStateZ1_ne_twoStateZ2 hΔ hD)
  have hprod := twoStateTiltedNegDet_mul_poleFactors hΔ.le hD
  obtain ⟨hf1, hf2⟩ := twoState_poleFactors_ne_zero hp hq hD
  let F1 : ℝ := 1 + (-1 + p) * z1; let F2 : ℝ := 1 + (-1 + p) * z2; let Z12 : ℝ := z1 - z2
  change F1 ≠ 0 at hf1; change F2 ≠ 0 at hf2; change Z12 ≠ 0 at h12
  change twoStateTiltedNegDet p q s * F1 * F2 = Real.exp s * p * q at hprod
  have hr1 := zpow_neg_mul_div_pow hz1 hz2 n
  have hr2 : z2 ^ (-(n : ℤ)) * (z2 - p * z2) ^ n = (1 - p) ^ n := by
    rw [show z2 - p * z2 = (1 - p) * z2 by ring, mul_pow, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero n hz2]
  have hzp1 : z1 * z1 ^ (-(n : ℤ)) = z1 ^ (1 - (n : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ hz1, zpow_one]
  have hzp2 : z2 * z2 ^ (-(n : ℤ)) = z2 ^ (1 - (n : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ hz2, zpow_one]
  rw [twoStateCyclesRes_def]
  change (1 - p) ^ n + (Real.exp s * p * q * z2 ^ (-(n : ℤ)) *
      (z1 * ((z2 / z1) ^ n - (z2 - p * z2) ^ n) +
        z2 * (-1 + (z2 - p * z2) ^ n + (-1 + p) * z1 * (-1 + (z2 / z1) ^ n)))) /
      (twoStateTiltedNegDet p q s * (F1 * Z12 * F2)) =
    (Real.exp s * p * q / (twoStateTiltedNegDet p q s * Z12)) *
      (z1 ^ (1 - (n : ℤ)) / F1 - z2 ^ (1 - (n : ℤ)) / F2)
  field_simp [hD, hf1, hf2, h12]
  have hnum : z2 ^ (-(n : ℤ)) * (z1 * ((z2 / z1) ^ n - (z2 - p * z2) ^ n) +
        z2 * (-1 + (z2 - p * z2) ^ n + (-1 + p) * z1 * (-1 + (z2 / z1) ^ n))) =
      z1 ^ (1 - (n : ℤ)) * F2 - z2 ^ (1 - (n : ℤ)) * F1 - Z12 * (1 - p) ^ n := by
    dsimp only [F1, F2, Z12]
    calc z2 ^ (-(n : ℤ)) * (z1 * ((z2 / z1) ^ n - (z2 - p * z2) ^ n) +
          z2 * (-1 + (z2 - p * z2) ^ n + (-1 + p) * z1 * (-1 + (z2 / z1) ^ n)))
        = z1 * (z2 ^ (-(n : ℤ)) * (z2 / z1) ^ n) * (1 + (-1 + p) * z2) -
            z2 * z2 ^ (-(n : ℤ)) * (1 + (-1 + p) * z1) -
            (z1 - z2) * (z2 ^ (-(n : ℤ)) * (z2 - p * z2) ^ n) := by ring
      _ = _ := by rw [hr1, hr2, hzp1, hzp2]
  linear_combination (Real.exp s * p * q) * hnum + ((1 - p) ^ n * Z12) * hprod

private lemma twoStateCyclesRes_zero (p q s : ℝ) : twoStateCyclesRes p q s 0 = 1 := by
  rw [twoStateCyclesRes_def]; simp

private lemma twoStateCyclesRes_one {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) : twoStateCyclesRes p q s 1 = 1 - p := by
  have hz1 := twoStateZ1_ne_zero (twoStateDiscriminant_pos hp hq s).le hD
  rw [twoStateCyclesRes_def]; dsimp only; simp only [pow_one]
  have h0 : twoStateZ1 p q s * (twoStateZ2 p q s / twoStateZ1 p q s -
        (twoStateZ2 p q s - p * twoStateZ2 p q s)) +
      twoStateZ2 p q s * (-1 + (twoStateZ2 p q s - p * twoStateZ2 p q s) +
        (-1 + p) * twoStateZ1 p q s * (-1 + twoStateZ2 p q s / twoStateZ1 p q s)) = 0 := by
    field_simp [hz1]; ring
  rw [h0, mul_zero, zero_div, add_zero]

private lemma three_pole_partial_fraction {z z0 z1 z2 c : ℂ}
    (hc : c ≠ 0) (hz0 : z - z0 ≠ 0) (hz1 : z - z1 ≠ 0) (hz2 : z - z2 ≠ 0)
    (h01 : z0 - z1 ≠ 0) (h02 : z0 - z2 ≠ 0) (h12 : z1 - z2 ≠ 0) :
    1 / (c * (z - z0) * (z - z1) * (z - z2)) =
      (c * (z0 - z1) * (z0 - z2))⁻¹ / (z - z0) +
      (c * (z1 - z0) * (z1 - z2))⁻¹ / (z - z1) +
      (c * (z2 - z0) * (z2 - z1))⁻¹ / (z - z2) := by
  have h10 := sub_ne_zero.mpr (ne_comm.mp (sub_ne_zero.mp h01))
  have h20 := sub_ne_zero.mpr (ne_comm.mp (sub_ne_zero.mp h02))
  have h21 := sub_ne_zero.mpr (ne_comm.mp (sub_ne_zero.mp h12))
  refine (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hz0) hz1) hz2)).mpr ?_
  field_simp [hc, hz0, hz1, hz2, h01, h02, h12, h10, h20, h21]; ring

/-- Evaluation of `twoStatePathsContour` to `twoStatePathsRes` on any small circle avoiding
`z*_1, z*_2`. -/
theorem twoStatePathsContour_eq_res {p q s ε : ℝ} (hΔ : 0 < twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (hε0 : 0 < ε) (hε1 : ε < |twoStateZ1 p q s|)
    (hε2 : ε < |twoStateZ2 p q s|) (n : ℕ) :
    twoStatePathsContour p q s ε n = (twoStatePathsRes p q s n : ℂ) := by
  let z1 : ℝ := twoStateZ1 p q s; let z2 : ℝ := twoStateZ2 p q s
  have h12C : (z1 : ℂ) - z2 ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (twoStateZ1_ne_twoStateZ2 hΔ hD)
  have hw1 : ε < ‖(z1 : ℂ)‖ := by simpa [Complex.norm_real] using hε1
  have hw2 : ε < ‖(z2 : ℂ)‖ := by simpa [Complex.norm_real] using hε2
  have hcongr : (∮ z in C((0 : ℂ), ε),
        (z : ℂ) ^ (-(n : ℤ)) * ((Complex.exp s * p) / ((z - z1) * (z - z2)))) =
      ((Complex.exp s * p) / ((z1 : ℂ) - z2)) * ∮ z in C((0 : ℂ), ε),
        ((z : ℂ) ^ (-(n : ℤ)) / (z - z1) - (z : ℂ) ^ (-(n : ℤ)) / (z - z2)) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hε0.le fun z hz ↦ ?_
    field_simp [sphere_sub_ne_zero hw1 z hz, sphere_sub_ne_zero hw2 z hz, h12C]; ring
  rw [twoStatePathsContour_def, hcongr, circleIntegral.integral_sub
    (by simpa only [one_mul] using circleIntegrable_zpow_div_sub hε0 hw1 1 (-(n : ℤ)))
    (by simpa only [one_mul] using circleIntegrable_zpow_div_sub hε0 hw2 1 (-(n : ℤ)))]
  set I1 := ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (-(n : ℤ)) / (z - z1)
  set I2 := ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (-(n : ℤ)) / (z - z2)
  rw [show -((twoStateTiltedNegDet p q s : ℂ)⁻¹ * (2 * ↑Real.pi * Complex.I)⁻¹) *
        (((Complex.exp s * p) / ((z1 : ℂ) - z2)) * (I1 - I2)) =
      -((twoStateTiltedNegDet p q s : ℂ)⁻¹ * ((Complex.exp s * p) / ((z1 : ℂ) - z2))) *
        ((2 * ↑Real.pi * Complex.I)⁻¹ * I1 - (2 * ↑Real.pi * Complex.I)⁻¹ * I2) by ring]
  dsimp only [I1, I2]
  rw [circleIntegral_zpow_div_sub hε0 hw1, circleIntegral_zpow_div_sub hε0 hw2,
    twoStatePathsRes_eq_simplified hΔ hD n]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [show (-(n : ℤ)) < 0 by omega, ↓reduceIte]
    dsimp only [z1, z2]; push_cast
    field_simp [(by exact_mod_cast hD : (twoStateTiltedNegDet p q s : ℂ) ≠ 0), h12C]; ring

/-- Evaluation of `twoStateCyclesContour` to `twoStateCyclesRes` on any small circle avoiding
`z*_1, z*_2, (1 - p)⁻¹`. -/
theorem twoStateCyclesContour_eq_res {p q s ε : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hq0 : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (hε0 : 0 < ε) (hε1 : ε < |twoStateZ1 p q s|)
    (hε2 : ε < |twoStateZ2 p q s|) (hεp : ε * |1 - p| < 1) (n : ℕ) :
    twoStateCyclesContour p q s ε n = (twoStateCyclesRes p q s n : ℂ) := by
  let z0 : ℝ := (1 - p)⁻¹; let z1 : ℝ := twoStateZ1 p q s; let z2 : ℝ := twoStateZ2 p q s
  have hΔ := twoStateDiscriminant_pos hp0 hq0 s; have h1mp : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hprod := twoStateTiltedNegDet_mul_poleFactors hΔ.le hD
  obtain ⟨hf1, hf2⟩ := twoState_poleFactors_ne_zero hp0 hq0 hD
  have hw0 : ε < ‖(z0 : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv]
    have h1p : 0 < |1 - p| := abs_pos.mpr h1mp
    exact lt_of_mul_lt_mul_right (by rwa [inv_mul_cancel₀ h1p.ne']) h1p.le
  have hw1 : ε < ‖(z1 : ℂ)‖ := by simpa [Complex.norm_real] using hε1
  have hw2 : ε < ‖(z2 : ℂ)‖ := by simpa [Complex.norm_real] using hε2
  have h1mpC : (1 - (p : ℂ)) ≠ 0 := by exact_mod_cast h1mp
  let F1 : ℂ := 1 + (-1 + (p : ℂ)) * z1; let F2 : ℂ := 1 + (-1 + (p : ℂ)) * z2
  let F : ℂ := F1 * F2; let Z12 : ℂ := (z1 : ℂ) - z2
  have hf1C : F1 ≠ 0 := by dsimp only [F1]; exact_mod_cast hf1
  have hf2C : F2 ≠ 0 := by dsimp only [F2]; exact_mod_cast hf2
  have hFC : F ≠ 0 := mul_ne_zero hf1C hf2C
  have h12C : Z12 ≠ 0 := by
    dsimp only [Z12]; exact_mod_cast sub_ne_zero.mpr (twoStateZ1_ne_twoStateZ2 hΔ hD)
  have hDC : (twoStateTiltedNegDet p q s : ℂ) ≠ 0 := by exact_mod_cast hD
  have hz0_mul : (1 - (p : ℂ)) * (z0 : ℂ) = 1 := by
    simp only [z0, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]
    exact mul_inv_cancel₀ h1mpC
  have hz01 : (1 - (p : ℂ)) * ((z0 : ℂ) - z1) = F1 := by dsimp only [F1]; linear_combination hz0_mul
  have hz02 : (1 - (p : ℂ)) * ((z0 : ℂ) - z2) = F2 := by dsimp only [F2]; linear_combination hz0_mul
  have h01C : (z0 : ℂ) - z1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hz01; exact hf1C hz01.symm
  have h02C : (z0 : ℂ) - z2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hz02; exact hf2C hz02.symm
  let A0 : ℂ := ((1 - (p : ℂ)) * ((z0 : ℂ) - z1) * ((z0 : ℂ) - z2))⁻¹
  let A1 : ℂ := ((1 - (p : ℂ)) * ((z1 : ℂ) - z0) * ((z1 : ℂ) - z2))⁻¹
  let A2 : ℂ := ((1 - (p : ℂ)) * ((z2 : ℂ) - z0) * ((z2 : ℂ) - z1))⁻¹
  have hA0_eq : A0 = (1 - (p : ℂ)) / F := by
    have hD0 : (1 - (p : ℂ)) * ((z0 : ℂ) - z1) * ((z0 : ℂ) - z2) = F / (1 - (p : ℂ)) := by
      rw [eq_div_iff h1mpC]; dsimp only [F]
      linear_combination ((1 - (p : ℂ)) * ((z0 : ℂ) - z2)) * hz01 + F1 * hz02
    dsimp only [A0]; rw [hD0, inv_div]
  have hA1_eq : A1 = -1 / (F1 * Z12) := by
    dsimp only [A1]
    rw [show (1 - (p : ℂ)) * ((z1 : ℂ) - z0) * ((z1 : ℂ) - z2) = -(F1 * Z12) by
      dsimp only [Z12]; linear_combination -((z1 : ℂ) - z2) * hz01, inv_neg, ← one_div, ← neg_div]
  have hA2_eq : A2 = 1 / (F2 * Z12) := by
    dsimp only [A2]
    rw [show (1 - (p : ℂ)) * ((z2 : ℂ) - z0) * ((z2 : ℂ) - z1) = F2 * Z12 by
      dsimp only [Z12]; linear_combination ((z1 : ℂ) - z2) * hz02, one_div]
  have hcongr : (∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (1 - (n : ℤ)) *
        ((Complex.exp s * p * q) / ((z * (1 - p) - 1) * (z - z1) * (z - z2)))) =
      (Complex.exp s * p * q) * ∮ z in C((0 : ℂ), ε),
        (A0 * ((z : ℂ) ^ (1 - (n : ℤ)) / (z - z0)) +
          (A1 * ((z : ℂ) ^ (1 - (n : ℤ)) / (z - z1)) +
            A2 * ((z : ℂ) ^ (1 - (n : ℤ)) / (z - z2)))) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hε0.le fun z hz ↦ ?_
    have hpf : 1 / ((z * (1 - (p : ℂ)) - 1) * (z - z1) * (z - z2)) =
        A0 / (z - z0) + A1 / (z - z1) + A2 / (z - z2) := by
      rw [show z * (1 - (p : ℂ)) - 1 = (1 - (p : ℂ)) * (z - z0) by linear_combination hz0_mul]
      exact three_pole_partial_fraction h1mpC (sphere_sub_ne_zero hw0 z hz)
        (sphere_sub_ne_zero hw1 z hz) (sphere_sub_ne_zero hw2 z hz) h01C h02C h12C
    rw [show (z : ℂ) ^ (1 - (n : ℤ)) *
          ((Complex.exp s * p * q) / ((z * (1 - p) - 1) * (z - z1) * (z - z2))) =
        (Complex.exp s * p * q) *
          ((z : ℂ) ^ (1 - (n : ℤ)) * (1 / ((z * (1 - (p : ℂ)) - 1) * (z - z1) * (z - z2)))) by
      ring, hpf]; ring
  have hint0 := circleIntegrable_zpow_div_sub hε0 hw0 A0 (1 - (n : ℤ))
  have hint1 := circleIntegrable_zpow_div_sub hε0 hw1 A1 (1 - (n : ℤ))
  have hint2 := circleIntegrable_zpow_div_sub hε0 hw2 A2 (1 - (n : ℤ))
  have hint12 : CircleIntegrable (fun z : ℂ ↦
      A1 * (z ^ (1 - (n : ℤ)) / (z - z1)) + A2 * (z ^ (1 - (n : ℤ)) / (z - z2))) 0 ε :=
    hint1.add hint2
  rw [twoStateCyclesContour_def, hcongr, circleIntegral.integral_add hint0 hint12,
    circleIntegral.integral_add hint1 hint2, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
  set I0 := ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (1 - (n : ℤ)) / (z - z0)
  set I1 := ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (1 - (n : ℤ)) / (z - z1)
  set I2 := ∮ z in C((0 : ℂ), ε), (z : ℂ) ^ (1 - (n : ℤ)) / (z - z2)
  rw [show (1 - (p : ℂ)) ^ n +
        ((twoStateTiltedNegDet p q s : ℂ)⁻¹ * (2 * ↑Real.pi * Complex.I)⁻¹) *
          ((Complex.exp s * p * q) * (A0 * I0 + (A1 * I1 + A2 * I2))) =
      (1 - (p : ℂ)) ^ n + ((Complex.exp s * p * q) / (twoStateTiltedNegDet p q s : ℂ)) *
        (A0 * ((2 * ↑Real.pi * Complex.I)⁻¹ * I0) +
         A1 * ((2 * ↑Real.pi * Complex.I)⁻¹ * I1) +
         A2 * ((2 * ↑Real.pi * Complex.I)⁻¹ * I2)) by ring]
  dsimp only [I0, I1, I2]
  rw [circleIntegral_zpow_div_sub hε0 hw0, circleIntegral_zpow_div_sub hε0 hw1,
    circleIntegral_zpow_div_sub hε0 hw2]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn0' : n = 0 := by omega
    subst hn0'
    simp only [show ¬ ((1 - ((0 : ℕ) : ℤ)) < 0) by omega, ↓reduceIte, mul_zero, add_zero, pow_zero]
    exact_mod_cast (twoStateCyclesRes_zero p q s).symm
  · simp only [show ¬ ((1 - ((1 : ℕ) : ℤ)) < 0) by omega, ↓reduceIte, mul_zero, add_zero, pow_one]
    exact_mod_cast (twoStateCyclesRes_one hp0 hq0 hD).symm
  · simp only [show (1 - (n : ℤ)) < 0 by omega, ↓reduceIte]
    have hz0pow : ((z0 : ℂ)) ^ (1 - (n : ℤ)) = (1 - (p : ℂ)) ^ (n - 1) := by
      simp only [z0, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        show 1 - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow, inv_inv]
    have hprodC : (twoStateTiltedNegDet p q s : ℂ) * F = Complex.exp s * p * q := by
      dsimp only [F, F1, F2, z1, z2]
      exact_mod_cast (by simpa only [mul_assoc] using hprod :
        twoStateTiltedNegDet p q s *
          ((1 + (-1 + p) * twoStateZ1 p q s) * (1 + (-1 + p) * twoStateZ2 p q s)) =
          Real.exp s * p * q)
    have hA0term : ((Complex.exp s * p * q) / (twoStateTiltedNegDet p q s : ℂ)) *
        (A0 * (-(1 - (p : ℂ)) ^ (n - 1))) = -(1 - (p : ℂ)) ^ n := by
      rw [hA0_eq, ← hprodC]
      calc ((twoStateTiltedNegDet p q s : ℂ) * F / (twoStateTiltedNegDet p q s : ℂ)) *
            ((1 - (p : ℂ)) / F * -(1 - (p : ℂ)) ^ (n - 1))
          = -((1 - (p : ℂ)) * (1 - (p : ℂ)) ^ (n - 1)) := by field_simp [hDC, hFC]
        _ = -(1 - (p : ℂ)) ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hA12term : ((Complex.exp s * p * q) / (twoStateTiltedNegDet p q s : ℂ)) *
        (A1 * -((z1 : ℂ) ^ (1 - (n : ℤ))) + A2 * -((z2 : ℂ) ^ (1 - (n : ℤ)))) =
        ((Complex.exp s * p * q / ((twoStateTiltedNegDet p q s : ℂ) * Z12)) *
          ((z1 : ℂ) ^ (1 - (n : ℤ)) / F1 - (z2 : ℂ) ^ (1 - (n : ℤ)) / F2)) := by
      rw [hA1_eq, hA2_eq]; field_simp [hDC, hf1C, hf2C, h12C]; ring
    dsimp only [F1, F2, Z12] at hA12term
    rw [twoStateCyclesRes_eq_simplified hp0 hq0 hD n]
    dsimp only [z1, z2] at hA0term hA12term ⊢; push_cast; rw [hz0pow]
    linear_combination hA0term + hA12term

end ContourIntegralsAndResidues

section EquivalenceWithMGFAndSpectral

private lemma sum_traj_prod_eq_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (i j : Fin 2) :
    (∑ X ∈ Finset.univ.filter
        (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = i ∧ X (Fin.last n) = j),
      ∏ ℓ : Fin n, M (X ℓ.castSucc) (X ℓ.succ)) = (M ^ n) i j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij
      rw [show (Finset.univ.filter
          (fun X : Fin 1 → Fin 2 ↦ X 0 = i ∧ X (Fin.last 0) = i)) = {fun _ ↦ i} by
        ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h0, _⟩ ↦ funext fun x ↦ by fin_cases x; exact h0,
          fun h ↦ ⟨congrFun h 0, congrFun h 0⟩⟩]; simp
    · rw [show (Finset.univ.filter
          (fun X : Fin 1 → Fin 2 ↦ X 0 = i ∧ X (Fin.last 0) = j)) = ∅ by
        ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨h0, hj⟩; exact hij (h0.symm.trans hj)]; simp [hij]
  | succ n ih =>
    let splitFn : (Fin (n + 2) → Fin 2) → (Fin (n + 1) → Fin 2) × Fin 2 :=
      fun X ↦ (fun ℓ ↦ X ℓ.castSucc, X (Fin.last (n + 1)))
    have hsum_equiv : (∑ X ∈ Finset.univ.filter
          (fun X : Fin (n + 2) → Fin 2 ↦ X 0 = i ∧ X (Fin.last (n + 1)) = j),
        ∏ ℓ : Fin (n + 1), M (X ℓ.castSucc) (X ℓ.succ)) =
      ∑ p' ∈ Finset.univ.filter
          (fun p' : (Fin (n + 1) → Fin 2) × Fin 2 ↦ p'.1 0 = i ∧ p'.2 = j),
        (∏ ℓ : Fin n, M (p'.1 ℓ.castSucc) (p'.1 ℓ.succ)) * M (p'.1 (Fin.last n)) p'.2 := by
      refine Finset.sum_nbij splitFn (fun X hX ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun p' hp' ↦ ?_) (fun X _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFn] at hX ⊢; exact hX
      · exact funext fun ℓ ↦ Fin.lastCases (Prod.ext_iff.mp h).2
          (fun r ↦ congrFun (Prod.ext_iff.mp h).1 r) ℓ
      · refine ⟨@Fin.snoc (n + 1) (fun _ ↦ Fin 2) p'.1 p'.2, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            (@Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) p'.2 p'.1).trans hp'.2⟩
          change @Fin.snoc (n + 1) (fun _ ↦ Fin 2) p'.1 p'.2 (0 : Fin (n + 1)).castSucc = i
          rw [@Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2)]; exact hp'.1
        · exact Prod.ext (funext fun r ↦ @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) p'.2 p'.1 r)
            (@Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) p'.2 p'.1)
      · rw [Fin.prod_univ_castSucc]; rfl
    rw [hsum_equiv, show (Finset.univ.filter
          (fun p' : (Fin (n + 1) → Fin 2) × Fin 2 ↦ p'.1 0 = i ∧ p'.2 = j)) =
        (Finset.univ.filter (fun X' : Fin (n + 1) → Fin 2 ↦ X' 0 = i)) ×ˢ {j} by
      ext ⟨X', y⟩; simp [eq_comm], Finset.sum_product]
    simp_rw [Finset.sum_singleton]
    rw [show (Finset.univ.filter (fun X' : Fin (n + 1) → Fin 2 ↦ X' 0 = i)) =
        Finset.univ.biUnion (fun k : Fin 2 ↦
          Finset.univ.filter (fun X' : Fin (n + 1) → Fin 2 ↦ X' 0 = i ∧ X' (Fin.last n) = k)) by
      ext X'; simp, Finset.sum_biUnion]
    · rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ih k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X' hX' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX'; rw [hX'.2]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun X' h1 h2 ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2.symm.trans h2.2

private lemma twoStatePathsMGF_eq_pow (p q s : ℝ) (n : ℕ) :
    twoStatePathsMGF p q s n = ((tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) ^ n) 0 1 := by
  rw [twoStatePathsMGF_eq_sum_paths, ← sum_traj_prod_eq_pow]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
  rw [pathProb_def, twoStateInit0_apply, hX.1]; simp

private lemma twoStatePathsMGF_recurrence (p q s : ℝ) (n : ℕ) :
    twoStatePathsMGF p q s (n + 2) =
      (2 - p - q) * twoStatePathsMGF p q s (n + 1) -
        (1 - p - q + p * q - p * q * Real.exp s) * twoStatePathsMGF p q s n := by
  let M := tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)
  have hsq : M ^ 2 = (2 - p - q) • M -
      (1 - p - q + p * q - p * q * Real.exp s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [M, pow_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, twoState_tiltedMatrix_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul] <;> ring
  have hrec : M ^ (n + 2) = (2 - p - q) • M ^ (n + 1) -
      (1 - p - q + p * q - p * q * Real.exp s) • M ^ n := by
    rw [show M ^ (n + 2) = M ^ 2 * M ^ n by rw [← pow_add, add_comm 2 n], hsq, sub_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_succ']
  rw [twoStatePathsMGF_eq_pow, twoStatePathsMGF_eq_pow, twoStatePathsMGF_eq_pow]
  simpa only [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) hrec

private lemma linearComb_lambda_recurrence {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) (a b : ℝ) (n : ℕ) :
    a * twoStateLambdaMinus p q s ^ (n + 2) + b * twoStateLambdaPlus p q s ^ (n + 2) =
      (2 - p - q) *
          (a * twoStateLambdaMinus p q s ^ (n + 1) + b * twoStateLambdaPlus p q s ^ (n + 1)) -
        (1 - p - q + p * q - p * q * Real.exp s) *
          (a * twoStateLambdaMinus p q s ^ n + b * twoStateLambdaPlus p q s ^ n) := by
  simp_rw [pow_add, pow_one, twoStateLambdaPlus_sq hΔ, twoStateLambdaMinus_sq hΔ]; ring

private lemma twoStatePathsRes_recurrence {p q s : ℝ} (hΔ : 0 < twoStateDiscriminant p q s)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    twoStatePathsRes p q s (n + 2) =
      (2 - p - q) * twoStatePathsRes p q s (n + 1) -
        (1 - p - q + p * q - p * q * Real.exp s) * twoStatePathsRes p q s n := by
  let C : ℝ :=
    Real.exp s * p / (twoStateTiltedNegDet p q s * (twoStateZ1 p q s - twoStateZ2 p q s))
  have hrew : ∀ k : ℕ, twoStatePathsRes p q s k =
      C * twoStateLambdaMinus p q s ^ k + (-C) * twoStateLambdaPlus p q s ^ k := fun k ↦ by
    rw [twoStatePathsRes_eq_simplified hΔ hD k, twoStateZ1_zpow_neg hΔ.le hD,
      twoStateZ2_zpow_neg hΔ.le hD]
    dsimp only [C]; ring
  rw [hrew (n + 2), hrew (n + 1), hrew n]
  exact linearComb_lambda_recurrence hΔ.le C (-C) n

private lemma twoStateCyclesRes_recurrence {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    twoStateCyclesRes p q s (n + 2) =
      (2 - p - q) * twoStateCyclesRes p q s (n + 1) -
        (1 - p - q + p * q - p * q * Real.exp s) * twoStateCyclesRes p q s n := by
  have hΔ := twoStateDiscriminant_pos hp hq s
  have hz1 := twoStateZ1_ne_zero hΔ.le hD; have hz2 := twoStateZ2_ne_zero hΔ.le hD
  let z1 := twoStateZ1 p q s; let z2 := twoStateZ2 p q s
  let C : ℝ := Real.exp s * p * q / (twoStateTiltedNegDet p q s * (z1 - z2))
  let c1 : ℝ := C * z1 / (1 + (-1 + p) * z1); let c2 : ℝ := -(C * z2 / (1 + (-1 + p) * z2))
  have hrew : ∀ k : ℕ, twoStateCyclesRes p q s k =
      c1 * twoStateLambdaMinus p q s ^ k + c2 * twoStateLambdaPlus p q s ^ k := fun k ↦ by
    rw [twoStateCyclesRes_eq_simplified hp hq hD k,
      show z1 ^ (1 - (k : ℤ)) = z1 * twoStateLambdaMinus p q s ^ k by
        rw [sub_eq_add_neg, zpow_add₀ hz1, zpow_one]
        exact congrArg (z1 * ·) (twoStateZ1_zpow_neg hΔ.le hD k),
      show z2 ^ (1 - (k : ℤ)) = z2 * twoStateLambdaPlus p q s ^ k by
        rw [sub_eq_add_neg, zpow_add₀ hz2, zpow_one]
        exact congrArg (z2 * ·) (twoStateZ2_zpow_neg hΔ.le hD k)]
    dsimp only [C, c1, c2, z1, z2]; ring
  rw [hrew (n + 2), hrew (n + 1), hrew n]
  exact linearComb_lambda_recurrence hΔ.le c1 c2 n

/-- Agreement of `twoStatePathsRes` with `twoStatePathsMGF` for all `n : ℕ`. -/
theorem twoStatePathsRes_eq_twoStatePathsMGF {p q s : ℝ}
    (hΔ : 0 < twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    twoStatePathsRes p q s n = twoStatePathsMGF p q s n := by
  have hz1 := twoStateZ1_ne_zero hΔ.le hD; have hz2 := twoStateZ2_ne_zero hΔ.le hD
  have h12 := sub_ne_zero.mpr (twoStateZ1_ne_twoStateZ2 hΔ hD)
  induction n using Nat.twoStepInduction with
  | zero => rw [twoStatePathsRes_eq_simplified hΔ hD 0, twoStatePathsMGF_eq_pow, pow_zero]; simp
  | one =>
    rw [twoStatePathsRes_eq_simplified hΔ hD 1, twoStatePathsMGF_eq_pow, pow_one,
      twoState_tiltedMatrix_apply]
    simp only [↓reduceIte, one_ne_zero, Nat.cast_one, zpow_neg_one]
    rw [← one_div, ← one_div, div_sub_div _ _ hz1 hz2, mul_one, one_mul, div_mul_div_comm]
    have hden : twoStateTiltedNegDet p q s * (twoStateZ1 p q s - twoStateZ2 p q s) *
        (twoStateZ1 p q s * twoStateZ2 p q s) = -(twoStateZ1 p q s - twoStateZ2 p q s) := by
      linear_combination (twoStateZ1 p q s - twoStateZ2 p q s) *
        twoStateTiltedNegDet_mul_prod hΔ.le hD
    rw [hden, show Real.exp s * p * (twoStateZ2 p q s - twoStateZ1 p q s) =
        p * Real.exp s * -(twoStateZ1 p q s - twoStateZ2 p q s) by ring,
      mul_div_assoc, div_self (neg_ne_zero.mpr h12), mul_one]
  | more n ih0 ih1 =>
    rw [twoStatePathsRes_recurrence hΔ hD n, twoStatePathsMGF_recurrence p q s n, ih0, ih1]

/-- Agreement of `twoStateCyclesRes + twoStatePathsRes` with `twoStateSpectralMGF`. -/
theorem twoStateCyclesRes_add_twoStatePathsRes_eq_spectral {p q s : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    twoStateCyclesRes p q s n + twoStatePathsRes p q s n = twoStateSpectralMGF p q s n := by
  have hΔ := twoStateDiscriminant_pos hp hq s
  have hsqrt : Real.sqrt (twoStateDiscriminant p q s) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [twoStateCyclesRes_zero, twoStatePathsRes_eq_simplified hΔ hD 0, twoStateSpectralMGF_def]
    simp only [Nat.cast_zero, neg_zero, zpow_zero, sub_self, mul_zero, pow_zero, zero_add,
      add_zero]
    rw [pow_one]; field_simp [hsqrt]; ring
  | one =>
    rw [twoStateCyclesRes_one hp hq hD, twoStatePathsRes_eq_twoStatePathsMGF hΔ hD 1,
      twoStatePathsMGF_eq_pow, pow_one, twoState_tiltedMatrix_apply, twoStateSpectralMGF_def]
    simp only [↓reduceIte, one_ne_zero, pow_one]
    rw [show (2 : ℝ) ^ (1 + 1) = 4 by norm_num]; field_simp [hsqrt]; ring
  | more n ih0 ih1 =>
    rw [twoStateCyclesRes_recurrence hp hq hD n, twoStatePathsRes_recurrence hΔ hD n,
      twoStateSpectralMGF_recurrence hΔ n, ← ih0, ← ih1]; ring

/-- Agreement of `twoStateCyclesRes` with `twoStateCyclesMGF` for all `n : ℕ`. -/
theorem twoStateCyclesRes_eq_twoStateCyclesMGF {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hD : twoStateTiltedNegDet p q s ≠ 0) (n : ℕ) :
    twoStateCyclesRes p q s n = twoStateCyclesMGF p q s n := by
  have hΔ := twoStateDiscriminant_pos hp hq s
  linarith [twoStateCyclesMGF_add_twoStatePathsMGF_eq_spectral hΔ n,
    twoStateCyclesRes_add_twoStatePathsRes_eq_spectral hp hq hD n,
    twoStatePathsRes_eq_twoStatePathsMGF hΔ hD n]

/-- Agreement of `twoStateCyclesContour + twoStatePathsContour` with `twoStateSpectralMGF`
on any small circle avoiding `z*_1, z*_2, (1 - p)⁻¹`. -/
theorem twoStateCyclesContour_add_twoStatePathsContour_eq_spectral {p q s ε : ℝ}
    (hp0 : 0 < p) (hp1 : p ≠ 1) (hq0 : 0 < q) (hD : twoStateTiltedNegDet p q s ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < |twoStateZ1 p q s|) (hε2 : ε < |twoStateZ2 p q s|)
    (hεp : ε * |1 - p| < 1) (n : ℕ) :
    twoStateCyclesContour p q s ε n + twoStatePathsContour p q s ε n =
      (twoStateSpectralMGF p q s n : ℂ) := by
  rw [twoStateCyclesContour_eq_res hp0 hp1 hq0 hD hε0 hε1 hε2 hεp n,
    twoStatePathsContour_eq_res (twoStateDiscriminant_pos hp0 hq0 s) hD hε0 hε1 hε2 n]
  exact_mod_cast twoStateCyclesRes_add_twoStatePathsRes_eq_spectral hp0 hq0 hD n

/-- Agreement of `twoStatePathsContour` with `twoStatePathsMGF` on any small circle avoiding
`z*_1, z*_2`. -/
theorem twoStatePathsContour_eq_twoStatePathsMGF {p q s ε : ℝ}
    (hΔ : 0 < twoStateDiscriminant p q s) (hD : twoStateTiltedNegDet p q s ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < |twoStateZ1 p q s|) (hε2 : ε < |twoStateZ2 p q s|) (n : ℕ) :
    twoStatePathsContour p q s ε n = (twoStatePathsMGF p q s n : ℂ) := by
  rw [twoStatePathsContour_eq_res hΔ hD hε0 hε1 hε2 n]
  exact_mod_cast twoStatePathsRes_eq_twoStatePathsMGF hΔ hD n

/-- Agreement of `twoStateCyclesContour` with `twoStateCyclesMGF` on any small circle avoiding
`z*_1, z*_2, (1 - p)⁻¹`. -/
theorem twoStateCyclesContour_eq_twoStateCyclesMGF {p q s ε : ℝ}
    (hp0 : 0 < p) (hp1 : p ≠ 1) (hq0 : 0 < q) (hD : twoStateTiltedNegDet p q s ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε < |twoStateZ1 p q s|) (hε2 : ε < |twoStateZ2 p q s|)
    (hεp : ε * |1 - p| < 1) (n : ℕ) :
    twoStateCyclesContour p q s ε n = (twoStateCyclesMGF p q s n : ℂ) := by
  rw [twoStateCyclesContour_eq_res hp0 hp1 hq0 hD hε0 hε1 hε2 hεp n]
  exact_mod_cast twoStateCyclesRes_eq_twoStateCyclesMGF hp0 hq0 hD n

end EquivalenceWithMGFAndSpectral

end

end Papers.arxiv_2201_00582
