module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.Preliminaries
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spin-$S$ Coherent States, Spherical Frame Potentials, and Spherical $t$-Designs

This module formalizes the single-spin coherent state foundations and spherical $t$-design moment
theory used in Section 5 and Appendix C
of Zhu, Li, and Chen (`arXiv:2206.15292v1`) under standard Lean axioms.

## Main declarations

- `Sphere3`, `spinHalfPlus`, `spinHalfMinus`, `spinCoherentPlus`, `spinCoherentMinus`,
  `spinOpDir`: explicit spin-1/2 and spin-$S$ coherent states, directional spin operators
  `r · S`, and exact overlap identities.
- `spinSymLift_exists`, `pauliSpinHalfEquiv`, `householderEquiv`, `isHouseholderGenerated_all`:
  symmetric-power unitary lifts and Householder reflections on `S²`.
- `isotropicSphereMeasure`, `symmetrizeSphereMeasure`, `sphereFramePotential`,
  `IsSphericalDesign`, `sphereMomentTensor`: center-symmetrized sphere distributions, spherical
  frame potentials `F_t(μ)`, and spherical $t$-designs on `S²`.
- `sphereFramePotential_even_ge`, `sphereFramePotential_even_eq_iff`,
  `isSphericalDesign_symmetrize_iff_even_framePotential`,
  `isSphericalDesign_symmetrize_iff_even_part`: the sharp lower bound `1 / (2j + 1) ≤ F_{2j}(μ)`
  and its saturation iff the `2j`-th moment tensors coincide with the isotropic distribution
  `uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))`.

## Source correspondence

- `\label{sec:AKLT}`, `\label{eq:pmer}` (`EVGS.tex`): `Sphere3`,
  `spinCoherentPlus`, `spinCoherentMinus`, `spinOpDir`, `spinOpDir_spinCoherentPlus`,
  `spinOpDir_spinCoherentMinus`, `symmetrizeSphereMeasure`, `IsSphericalDesign`,
  `isSphericalDesign_symmetrize_iff_even_part`.
- `\label{app:lem:trOmegamu2LBproof}`, `\label{eq:f2jmudesign}`
  (`EVGS.tex`): `norm_inner_spinCoherentPlus_sq`,
  `norm_inner_spinCoherentPlus_spinCoherentMinus_sq`, `sphereFramePotential`,
  `sphereFramePotential_even_symmetrize`, `sphereFramePotential_even_ge`,
  `sphereFramePotential_even_eq_iff`, `isSphericalDesign_symmetrize_iff_even_framePotential`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex InnerProductSpace
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2206_15292

/-! ### Unit Sphere `S²`, Spin-1/2 Spinors, and Spin-$S$ Coherent States -/

/-- The unit sphere `S²` in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`). -/
abbrev Sphere3 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Two-dimensional complex spin-1/2 Hilbert space `ℂ × ℂ` equipped with the `L²` inner product. -/
abbrev SpinHalfSpace : Type :=
  WithLp 2 (ℂ × ℂ)

/-- Coordinate sum-of-squares identity `x² + y² + z² = 1` for `r ∈ S²`. -/
theorem sphere3_norm_sq (r : Sphere3) :
    (r.1 0) ^ 2 + (r.1 1) ^ 2 + (r.1 2) ^ 2 = 1 := by
  have h1 : ‖r.1‖ = 1 := by simp
  have h2 : ‖r.1‖ ^ 2 = ∑ i : Fin 3, ‖r.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq r.1
  rw [h1, one_pow, Fin.sum_univ_three] at h2
  simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h2.symm

/-- Coordinate dot-product formula for `r, s ∈ S²`. -/
theorem sphere3_inner_eq (r s : Sphere3) :
    inner ℝ r.1 s.1 = r.1 0 * s.1 0 + r.1 1 * s.1 1 + r.1 2 * s.1 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Explicit normalized spin-1/2 `+1/2` eigenstate along direction `r ∈ S²`, branched on
`0 ≤ r.1 2` so denominators never vanish on either hemisphere. -/
noncomputable def spinHalfPlus (r : Sphere3) : SpinHalfSpace :=
  WithLp.toLp 2 <|
    if 0 ≤ r.1 2 then
      (((Real.sqrt ((1 + r.1 2) / 2) : ℝ) : ℂ),
        ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / (2 * ((Real.sqrt ((1 + r.1 2) / 2) : ℝ) : ℂ)))
    else
      (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / (2 * ((Real.sqrt ((1 - r.1 2) / 2) : ℝ) : ℂ)),
        ((Real.sqrt ((1 - r.1 2) / 2) : ℝ) : ℂ))

/-- Definitional unfolding of `spinHalfPlus`. -/
theorem spinHalfPlus_def (r : Sphere3) :
    spinHalfPlus r = WithLp.toLp 2 (
      if 0 ≤ r.1 2 then
        (((Real.sqrt ((1 + r.1 2) / 2) : ℝ) : ℂ),
          ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / (2 * ((Real.sqrt ((1 + r.1 2) / 2) : ℝ) : ℂ)))
      else
        (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / (2 * ((Real.sqrt ((1 - r.1 2) / 2) : ℝ) : ℂ)),
          ((Real.sqrt ((1 - r.1 2) / 2) : ℝ) : ℂ))) := by
  rfl

/-- Explicit normalized spin-1/2 `-1/2` eigenstate along direction `r ∈ S²`, given by the `+1/2`
eigenstate along the antipodal direction `-r`. -/
noncomputable def spinHalfMinus (r : Sphere3) : SpinHalfSpace :=
  spinHalfPlus (-r)

/-- Definitional unfolding of `spinHalfMinus`. -/
theorem spinHalfMinus_def (r : Sphere3) : spinHalfMinus r = spinHalfPlus (-r) := by
  rfl

/-- Antipodal relation between `spinHalfPlus` and `spinHalfMinus`. -/
@[simp]
theorem spinHalfPlus_neg (r : Sphere3) : spinHalfPlus (-r) = spinHalfMinus r := by
  rfl

/-- Antipodal relation sending `spinHalfMinus (-r)` to `spinHalfPlus r`. -/
@[simp]
theorem spinHalfMinus_neg (r : Sphere3) : spinHalfMinus (-r) = spinHalfPlus r := by
  rw [spinHalfMinus_def, neg_neg]

/-- Bilinear outer-product entries of `spinHalfPlus r` (`|u₊⟩⟨u₊| = (I + r · σ) / 2`). -/
theorem spinHalfPlus_entries_bilin (r : Sphere3) :
    let u := (spinHalfPlus r).ofLp
    star u.1 * u.1 = (((1 + r.1 2) / 2 : ℝ) : ℂ) ∧
    star u.2 * u.2 = (((1 - r.1 2) / 2 : ℝ) : ℂ) ∧
    u.1 * star u.2 = ((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / 2 ∧
    star u.1 * u.2 = ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / 2 := by
  have hsq := sphere3_norm_sq r
  have hxy : ((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) * ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) =
      (1 - (r.1 2 : ℂ)) * (1 + (r.1 2 : ℂ)) := by
    have h1 : (r.1 0 : ℂ) ^ 2 + (r.1 1 : ℂ) ^ 2 = 1 - (r.1 2 : ℂ) ^ 2 := by
      have h2 : ((r.1 0) ^ 2 + (r.1 1) ^ 2 : ℝ) = 1 - (r.1 2) ^ 2 := by linarith
      exact_mod_cast h2
    linear_combination h1 - (r.1 1 : ℂ) ^ 2 * I_sq
  dsimp only [spinHalfPlus]
  split_ifs with hz
  · set a : ℝ := Real.sqrt ((1 + r.1 2) / 2)
    have ha_pos : 0 < (1 + r.1 2) / 2 := by linarith
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne'
    have ha_sq : (a : ℂ) ^ 2 = (((1 + r.1 2) / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt ha_pos.le
    have h1z : (1 + (r.1 2 : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + r.1 2 : ℝ) ≠ 0)
    simp only [Complex.star_def, map_div₀, map_mul, map_add, map_ofNat, conj_ofReal, conj_I]
    refine ⟨by linear_combination ha_sq, ?_, by field_simp [ha_ne]; ring, by field_simp [ha_ne]⟩
    calc
      ((r.1 0 : ℂ) + -I * (r.1 1 : ℂ)) / (2 * (a : ℂ)) *
          (((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / (2 * (a : ℂ)))
          = (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) * ((r.1 0 : ℂ) + I * (r.1 1 : ℂ))) /
            (4 * (a : ℂ) ^ 2) := by ring
      _ = ((1 - (r.1 2 : ℂ)) * (1 + (r.1 2 : ℂ))) / (2 * (1 + (r.1 2 : ℂ))) := by
        rw [hxy, ha_sq]; push_cast; ring_nf
      _ = (((1 - r.1 2) / 2 : ℝ) : ℂ) := by push_cast; field_simp [h1z]
  · have hzn : r.1 2 < 0 := lt_of_not_ge hz
    set b : ℝ := Real.sqrt ((1 - r.1 2) / 2)
    have hb_pos : 0 < (1 - r.1 2) / 2 := by linarith
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb_pos).ne'
    have hb_sq : (b : ℂ) ^ 2 = (((1 - r.1 2) / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hb_pos.le
    have h1z : (1 - (r.1 2 : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 - r.1 2 : ℝ) ≠ 0)
    simp only [Complex.star_def, map_div₀, map_mul, map_sub, map_ofNat, conj_ofReal, conj_I]
    refine ⟨?_, by linear_combination hb_sq, by field_simp [hb_ne], by field_simp [hb_ne]; ring⟩
    calc
      ((r.1 0 : ℂ) - -I * (r.1 1 : ℂ)) / (2 * (b : ℂ)) *
          (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / (2 * (b : ℂ)))
          = (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) * ((r.1 0 : ℂ) + I * (r.1 1 : ℂ))) /
            (4 * (b : ℂ) ^ 2) := by ring
      _ = ((1 - (r.1 2 : ℂ)) * (1 + (r.1 2 : ℂ))) / (2 * (1 - (r.1 2 : ℂ))) := by
        rw [hxy, hb_sq]; push_cast; ring_nf
      _ = (((1 + r.1 2) / 2 : ℝ) : ℂ) := by push_cast; field_simp [h1z]

/-- Squared overlap between two `+1/2` spinors: `‖⟪u_+(r), u_+(s)⟫‖² = (1 + r · s) / 2`. -/
theorem norm_inner_spinHalfPlus_sq (r s : Sphere3) :
    ‖inner ℂ (spinHalfPlus r) (spinHalfPlus s)‖ ^ 2 = (1 + inner ℝ r.1 s.1) / 2 := by
  obtain ⟨hr1, hr2, hr12, hr21⟩ := spinHalfPlus_entries_bilin r
  obtain ⟨hs1, hs2, hs12, hs21⟩ := spinHalfPlus_entries_bilin s
  set ur := (spinHalfPlus r).ofLp
  set us := (spinHalfPlus s).ofLp
  have hinner :
      inner ℂ (spinHalfPlus r) (spinHalfPlus s) = star ur.1 * us.1 + star ur.2 * us.2 := by
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, Complex.star_def]; ring
  have hnorm_sq : ((‖inner ℂ (spinHalfPlus r) (spinHalfPlus s)‖ ^ 2 : ℝ) : ℂ) =
      star (inner ℂ (spinHalfPlus r) (spinHalfPlus s)) *
        inner ℂ (spinHalfPlus r) (spinHalfPlus s) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcalc : star (inner ℂ (spinHalfPlus r) (spinHalfPlus s)) *
      inner ℂ (spinHalfPlus r) (spinHalfPlus s) =
      (((1 + inner ℝ r.1 s.1) / 2 : ℝ) : ℂ) := by
    rw [hinner, star_add, star_mul, star_mul, star_star, star_star]
    calc
      (star us.1 * ur.1 + star us.2 * ur.2) * (star ur.1 * us.1 + star ur.2 * us.2)
          = (star ur.1 * ur.1) * (star us.1 * us.1) +
            (star ur.2 * ur.2) * (star us.2 * us.2) +
            (ur.1 * star ur.2) * (star us.1 * us.2) +
            (star ur.1 * ur.2) * (us.1 * star us.2) := by ring
      _ = (((1 + r.1 2) / 2 : ℝ) : ℂ) * (((1 + s.1 2) / 2 : ℝ) : ℂ) +
            (((1 - r.1 2) / 2 : ℝ) : ℂ) * (((1 - s.1 2) / 2 : ℝ) : ℂ) +
            (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / 2) * (((s.1 0 : ℂ) + I * (s.1 1 : ℂ)) / 2) +
            (((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / 2) * (((s.1 0 : ℂ) - I * (s.1 1 : ℂ)) / 2) := by
        rw [hr1, hr2, hr12, hr21, hs1, hs2, hs12, hs21]
      _ = (((1 + inner ℝ r.1 s.1) / 2 : ℝ) : ℂ) := by
        rw [sphere3_inner_eq]; push_cast
        linear_combination -(r.1 1 : ℂ) * (s.1 1 : ℂ) * I_sq / 2
  exact Complex.ofReal_injective (hnorm_sq.trans hcalc)

/-- Squared overlap between `+1/2` and `-1/2` spinors: `‖⟪u_+(r), u_-(s)⟫‖² = (1 - r · s) / 2`. -/
theorem norm_inner_spinHalfPlus_spinHalfMinus_sq (r s : Sphere3) :
    ‖inner ℂ (spinHalfPlus r) (spinHalfMinus s)‖ ^ 2 = (1 - inner ℝ r.1 s.1) / 2 := by
  rw [spinHalfMinus_def, norm_inner_spinHalfPlus_sq]
  change (1 + inner ℝ r.1 (-s.1)) / 2 = (1 - inner ℝ r.1 s.1) / 2
  rw [inner_neg_right]; ring

/-- Squared overlap between two `-1/2` spinors: `‖⟪u_-(r), u_-(s)⟫‖² = (1 + r · s) / 2`. -/
theorem norm_inner_spinHalfMinus_sq (r s : Sphere3) :
    ‖inner ℂ (spinHalfMinus r) (spinHalfMinus s)‖ ^ 2 = (1 + inner ℝ r.1 s.1) / 2 := by
  rw [spinHalfMinus_def, spinHalfMinus_def, norm_inner_spinHalfPlus_sq]
  change (1 + inner ℝ (-r.1) (-s.1)) / 2 = (1 + inner ℝ r.1 s.1) / 2
  rw [inner_neg_left, inner_neg_right, neg_neg]

/-- Every `spinHalfPlus r` is normalized (`‖spinHalfPlus r‖ = 1`). -/
@[simp]
theorem norm_spinHalfPlus (r : Sphere3) : ‖spinHalfPlus r‖ = 1 := by
  have h1 := norm_inner_spinHalfPlus_sq r r
  have hr : inner ℝ r.1 r.1 = 1 := by
    rw [real_inner_self_eq_norm_sq]; have hn : ‖r.1‖ = 1 := by simp
    rw [hn, one_pow]
  rw [inner_self_eq_norm_sq_to_K, hr, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  have h2 : ‖spinHalfPlus r‖ ^ 2 = 1 := by nlinarith [sq_nonneg (‖spinHalfPlus r‖ ^ 2)]
  nlinarith [norm_nonneg (spinHalfPlus r)]

/-- Every `spinHalfMinus r` is normalized (`‖spinHalfMinus r‖ = 1`). -/
@[simp]
theorem norm_spinHalfMinus (r : Sphere3) : ‖spinHalfMinus r‖ = 1 := by
  rw [spinHalfMinus_def, norm_spinHalfPlus]

/-- `spinHalfPlus r` and `spinHalfMinus r` are orthogonal (`⟪u_+(r), u_-(r)⟫ = 0`). -/
theorem inner_spinHalfPlus_spinHalfMinus (r : Sphere3) :
    inner ℂ (spinHalfPlus r) (spinHalfMinus r) = 0 := by
  have h1 := norm_inner_spinHalfPlus_spinHalfMinus_sq r r
  have hr : inner ℝ r.1 r.1 = 1 := by
    rw [real_inner_self_eq_norm_sq]; have hn : ‖r.1‖ = 1 := by simp
    rw [hn, one_pow]
  rw [hr, sub_self, zero_div, sq_eq_zero_iff, norm_eq_zero] at h1
  exact h1

/-- Symmetric spin-$S$ (`2S = d`) binomial vector `m ↦ √(d.choose m) * u₊^m * u₋^(d - m)`. -/
noncomputable def spinCoherentVec (d : ℕ) (uPlus uMinus : ℂ) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 fun m ↦ ((d.choose m.1 : ℝ).sqrt : ℂ) * uPlus ^ m.1 * uMinus ^ (d - m.1)

/-- Entrywise evaluation of `spinCoherentVec`. -/
@[simp]
theorem spinCoherentVec_apply (d : ℕ) (uPlus uMinus : ℂ) (m : Fin (d + 1)) :
    spinCoherentVec d uPlus uMinus m =
      ((d.choose m.1 : ℝ).sqrt : ℂ) * uPlus ^ m.1 * uMinus ^ (d - m.1) := by
  rfl

/-- Inner product of two binomial spin vectors equals `(star u₁ * v₁ + star u₂ * v₂)^d`. -/
theorem inner_spinCoherentVec (d : ℕ) (u₁ u₂ v₁ v₂ : ℂ) :
    inner ℂ (spinCoherentVec d u₁ u₂) (spinCoherentVec d v₁ v₂) =
      (star u₁ * v₁ + star u₂ * v₂) ^ d := by
  rw [PiLp.inner_apply]
  simp only [spinCoherentVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    inner ℂ (((d.choose k : ℝ).sqrt : ℂ) * u₁ ^ k * u₂ ^ (d - k))
      (((d.choose k : ℝ).sqrt : ℂ) * v₁ ^ k * v₂ ^ (d - k))) (d + 1), add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsqrt : ((d.choose k : ℝ).sqrt : ℂ) * ((d.choose k : ℝ).sqrt : ℂ) = (d.choose k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  simp only [RCLike.inner_apply, map_mul, map_pow, conj_ofReal, Complex.star_def]
  calc
    (((d.choose k : ℝ).sqrt : ℂ) * v₁ ^ k * v₂ ^ (d - k)) *
        (((d.choose k : ℝ).sqrt : ℂ) * (starRingEnd ℂ) u₁ ^ k * (starRingEnd ℂ) u₂ ^ (d - k))
        = (((d.choose k : ℝ).sqrt : ℂ) * ((d.choose k : ℝ).sqrt : ℂ)) *
          ((starRingEnd ℂ) u₁ * v₁) ^ k * ((starRingEnd ℂ) u₂ * v₂) ^ (d - k) := by
      rw [mul_pow, mul_pow]; ring
    _ = ((starRingEnd ℂ) u₁ * v₁) ^ k * ((starRingEnd ℂ) u₂ * v₂) ^ (d - k) * (d.choose k : ℂ) := by
      rw [hsqrt]; ring

/-- Spin-$S$ (`S = d / 2`) coherent state `|+⟩_{S, r}`. -/
noncomputable def spinCoherentPlus (d : ℕ) (r : Sphere3) : EuclideanSpace ℂ (Fin (d + 1)) :=
  spinCoherentVec d (spinHalfPlus r).ofLp.1 (spinHalfPlus r).ofLp.2

/-- Definitional unfolding of `spinCoherentPlus`. -/
theorem spinCoherentPlus_def (d : ℕ) (r : Sphere3) :
    spinCoherentPlus d r = spinCoherentVec d (spinHalfPlus r).ofLp.1 (spinHalfPlus r).ofLp.2 := by
  rfl

/-- Entrywise evaluation of `spinCoherentPlus`. -/
@[simp]
theorem spinCoherentPlus_apply (d : ℕ) (r : Sphere3) (m : Fin (d + 1)) :
    spinCoherentPlus d r m = ((d.choose m.1 : ℝ).sqrt : ℂ) *
      (spinHalfPlus r).ofLp.1 ^ m.1 * (spinHalfPlus r).ofLp.2 ^ (d - m.1) := by
  rfl

/-- Spin-$S$ (`S = d / 2`) coherent state `|-⟩_{S, r}`. -/
noncomputable def spinCoherentMinus (d : ℕ) (r : Sphere3) : EuclideanSpace ℂ (Fin (d + 1)) :=
  spinCoherentVec d (spinHalfMinus r).ofLp.1 (spinHalfMinus r).ofLp.2

/-- Definitional unfolding of `spinCoherentMinus`. -/
theorem spinCoherentMinus_def (d : ℕ) (r : Sphere3) :
    spinCoherentMinus d r =
      spinCoherentVec d (spinHalfMinus r).ofLp.1 (spinHalfMinus r).ofLp.2 := by
  rfl

/-- Antipodal relation `spinCoherentPlus d (-r) = spinCoherentMinus d r`. -/
@[simp]
theorem spinCoherentPlus_neg (d : ℕ) (r : Sphere3) :
    spinCoherentPlus d (-r) = spinCoherentMinus d r := by
  rfl

/-- Antipodal relation `spinCoherentMinus d (-r) = spinCoherentPlus d r`. -/
@[simp]
theorem spinCoherentMinus_neg (d : ℕ) (r : Sphere3) :
    spinCoherentMinus d (-r) = spinCoherentPlus d r := by
  rw [spinCoherentMinus_def, spinHalfMinus_neg, spinCoherentPlus_def]

/-- Inner product of two `SpinHalfSpace` spinors in terms of their `.ofLp` pairs. -/
theorem inner_spinHalf_ofLp (u v : SpinHalfSpace) :
    star u.ofLp.1 * v.ofLp.1 + star u.ofLp.2 * v.ofLp.2 = inner ℂ u v := by
  rw [WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, Complex.star_def]; ring

/-- Inner product of spin coherent states reduces to the `d`-th power of the spin-1/2 overlap. -/
theorem inner_spinCoherentPlus (d : ℕ) (r s : Sphere3) :
    inner ℂ (spinCoherentPlus d r) (spinCoherentPlus d s) =
      inner ℂ (spinHalfPlus r) (spinHalfPlus s) ^ d := by
  rw [spinCoherentPlus_def, spinCoherentPlus_def, inner_spinCoherentVec, inner_spinHalf_ofLp]

/-- Exact spin coherent state squared overlap `|⟨+_{S,r}|+_{S,s}⟩|² = ((1 + r · s) / 2)^d`. -/
theorem norm_inner_spinCoherentPlus_sq (d : ℕ) (r s : Sphere3) :
    ‖inner ℂ (spinCoherentPlus d r) (spinCoherentPlus d s)‖ ^ 2 =
      ((1 + inner ℝ r.1 s.1) / 2) ^ d := by
  rw [inner_spinCoherentPlus, norm_pow, ← pow_mul, mul_comm d 2, pow_mul,
    norm_inner_spinHalfPlus_sq]

/-- Exact spin coherent state squared overlap `|⟨+_{S,r}|-_{S,s}⟩|² = ((1 - r · s) / 2)^d`. -/
theorem norm_inner_spinCoherentPlus_spinCoherentMinus_sq (d : ℕ) (r s : Sphere3) :
    ‖inner ℂ (spinCoherentPlus d r) (spinCoherentMinus d s)‖ ^ 2 =
      ((1 - inner ℝ r.1 s.1) / 2) ^ d := by
  rw [← spinCoherentPlus_neg, norm_inner_spinCoherentPlus_sq]
  change ((1 + inner ℝ r.1 (-s.1)) / 2) ^ d = ((1 - inner ℝ r.1 s.1) / 2) ^ d
  rw [inner_neg_right]; ring_nf

/-- Exact spin coherent state squared overlap `|⟨-_{S,r}|+_{S,s}⟩|² = ((1 - r · s) / 2)^d`. -/
theorem norm_inner_spinCoherentMinus_spinCoherentPlus_sq (d : ℕ) (r s : Sphere3) :
    ‖inner ℂ (spinCoherentMinus d r) (spinCoherentPlus d s)‖ ^ 2 =
      ((1 - inner ℝ r.1 s.1) / 2) ^ d := by
  rw [← spinCoherentPlus_neg, norm_inner_spinCoherentPlus_sq]
  change ((1 + inner ℝ (-r.1) s.1) / 2) ^ d = ((1 - inner ℝ r.1 s.1) / 2) ^ d
  rw [inner_neg_left]; ring_nf

/-- Exact spin coherent state squared overlap `|⟨-_{S,r}|-_{S,s}⟩|² = ((1 + r · s) / 2)^d`. -/
theorem norm_inner_spinCoherentMinus_sq (d : ℕ) (r s : Sphere3) :
    ‖inner ℂ (spinCoherentMinus d r) (spinCoherentMinus d s)‖ ^ 2 =
      ((1 + inner ℝ r.1 s.1) / 2) ^ d := by
  rw [← spinCoherentPlus_neg, ← spinCoherentPlus_neg, norm_inner_spinCoherentPlus_sq]
  change ((1 + inner ℝ (-r.1) (-s.1)) / 2) ^ d = ((1 + inner ℝ r.1 s.1) / 2) ^ d
  rw [inner_neg_left, inner_neg_right, neg_neg]

/-- Every `spinCoherentPlus d r` is normalized (`‖spinCoherentPlus d r‖ = 1`). -/
@[simp]
theorem norm_spinCoherentPlus (d : ℕ) (r : Sphere3) : ‖spinCoherentPlus d r‖ = 1 := by
  have h1 := norm_inner_spinCoherentPlus_sq d r r
  have hr : inner ℝ r.1 r.1 = 1 := by
    rw [real_inner_self_eq_norm_sq]; have hn : ‖r.1‖ = 1 := by simp
    rw [hn, one_pow]
  rw [inner_self_eq_norm_sq_to_K, hr, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  have h1' : (‖spinCoherentPlus d r‖ ^ 2) ^ 2 = 1 := by
    have hone : ((1 + 1 : ℝ) / 2) ^ d = 1 := by norm_num
    linarith
  have h2 : ‖spinCoherentPlus d r‖ ^ 2 = 1 := by nlinarith [sq_nonneg (‖spinCoherentPlus d r‖ ^ 2)]
  nlinarith [norm_nonneg (spinCoherentPlus d r)]

/-- Every `spinCoherentMinus d r` is normalized (`‖spinCoherentMinus d r‖ = 1`). -/
@[simp]
theorem norm_spinCoherentMinus (d : ℕ) (r : Sphere3) : ‖spinCoherentMinus d r‖ = 1 := by
  rw [← spinCoherentPlus_neg, norm_spinCoherentPlus]

/-- For `1 ≤ d` (`S ≥ 1/2`), `spinCoherentPlus d r` and `spinCoherentMinus d r` are orthogonal. -/
theorem inner_spinCoherentPlus_spinCoherentMinus_of_pos {d : ℕ} (hd : 1 ≤ d) (r : Sphere3) :
    inner ℂ (spinCoherentPlus d r) (spinCoherentMinus d r) = 0 := by
  rw [← spinCoherentPlus_neg, inner_spinCoherentPlus, spinHalfPlus_neg,
    inner_spinHalfPlus_spinHalfMinus, zero_pow (Nat.one_le_iff_ne_zero.mp hd)]

/-- Entries of the rank-one coherent projector `|+⟩_{S,r}⟨+|` depend continuously on `r ∈ S²`. -/
theorem continuous_spinCoherentPlus_entry_mul_conj (d : ℕ) (m k : Fin (d + 1)) :
    Continuous (fun r : Sphere3 ↦ spinCoherentPlus d r m * star (spinCoherentPlus d r k)) := by
  have hform : ∀ r : Sphere3,
      spinCoherentPlus d r m * star (spinCoherentPlus d r k) =
        (((d.choose m.1 : ℝ).sqrt * (d.choose k.1 : ℝ).sqrt : ℝ) : ℂ) *
          if k.1 ≤ m.1 then
            (((1 + r.1 2) / 2 : ℝ) : ℂ) ^ k.1 *
              (((1 - r.1 2) / 2 : ℝ) : ℂ) ^ (d - m.1) *
              (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / 2) ^ (m.1 - k.1)
          else
            (((1 + r.1 2) / 2 : ℝ) : ℂ) ^ m.1 *
              (((1 - r.1 2) / 2 : ℝ) : ℂ) ^ (d - k.1) *
              (((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / 2) ^ (k.1 - m.1) := by
    intro r
    obtain ⟨h1, h2, h12, h21⟩ := spinHalfPlus_entries_bilin r
    set u := (spinHalfPlus r).ofLp
    have hm : m.1 ≤ d := Nat.lt_succ_iff.mp m.2
    have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
    simp only [spinCoherentPlus_apply, star_mul, star_pow, Complex.star_def, conj_ofReal]
    simp only [Complex.star_def] at h1 h2 h12 h21
    rw [Complex.ofReal_mul]
    split_ifs with hkm
    · have hp1 : u.1 ^ m.1 = u.1 ^ k.1 * u.1 ^ (m.1 - k.1) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      have hp2 : (starRingEnd ℂ) u.2 ^ (d - k.1) =
          (starRingEnd ℂ) u.2 ^ (d - m.1) * (starRingEnd ℂ) u.2 ^ (m.1 - k.1) := by
        rw [← pow_add, show d - m.1 + (m.1 - k.1) = d - k.1 by omega]
      rw [hp1, hp2, ← h1, ← h2, ← h12]
      simp only [mul_pow]; ring
    · have hmk : m.1 ≤ k.1 := le_of_not_ge hkm
      have hp1 : (starRingEnd ℂ) u.1 ^ k.1 =
          (starRingEnd ℂ) u.1 ^ m.1 * (starRingEnd ℂ) u.1 ^ (k.1 - m.1) := by
        rw [← pow_add, Nat.add_sub_of_le hmk]
      have hp2 : u.2 ^ (d - m.1) = u.2 ^ (d - k.1) * u.2 ^ (k.1 - m.1) := by
        rw [← pow_add, show d - k.1 + (k.1 - m.1) = d - m.1 by omega]
      rw [hp1, hp2, ← h1, ← h2, ← h21]
      simp only [mul_pow]; ring
  rw [funext hform]
  have hc0 : Continuous (fun r : Sphere3 ↦ (r.1 0 : ℂ)) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  have hc1 : Continuous (fun r : Sphere3 ↦ (r.1 1 : ℂ)) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)
  have hc2 : Continuous (fun r : Sphere3 ↦ (r.1 2 : ℝ)) :=
    (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
  split_ifs <;> fun_prop

/-! ### Spin-$S$ Directional Spin Operator `r · S` -/

private noncomputable def euclidCLMOfMat {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ ∑ j : ι, M i j * v j
      map_add' := fun v w ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }

@[simp]
private lemma euclidCLMOfMat_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    euclidCLMOfMat M v i = ∑ j : ι, M i j * v j :=
  rfl

/-- Standard spin-$S$ (`2S = d`) raising matrix `S_+` in the Dicke basis `|m⟩` (`0 ≤ m ≤ d`). -/
noncomputable def spinRaisingMat (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun m k ↦ if m.1 = k.1 + 1 then ((((m.1 * (d - k.1) : ℕ) : ℝ).sqrt : ℝ) : ℂ) else 0

/-- Standard spin-$S$ (`2S = d`) lowering matrix `S_- = S_+ᵀ` in the Dicke basis. -/
noncomputable def spinLoweringMat (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun m k ↦ spinRaisingMat d k m

/-- Standard spin-$S$ (`2S = d`) `S_z` diagonal matrix `m ↦ m - d / 2` in the Dicke basis. -/
noncomputable def spinZMat (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun m ↦ (m.1 : ℂ) - (d : ℂ) / 2

/-- Spin-$S$ (`2S = d`) operator `S_r = r_x S_x + r_y S_y + r_z S_z` along direction `r ∈ S²`. -/
noncomputable def spinOpDir (d : ℕ) (r : Sphere3) :
    EuclideanSpace ℂ (Fin (d + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  euclidCLMOfMat <|
    (r.1 0 : ℂ) • ((2⁻¹ : ℂ) • (spinRaisingMat d + spinLoweringMat d)) +
    (r.1 1 : ℂ) • ((-I / 2) • (spinRaisingMat d - spinLoweringMat d)) +
    (r.1 2 : ℂ) • spinZMat d

/-- `spinCoherentPlus d r` is the `+S` (`+d / 2`) eigenstate of `spinOpDir d r`. -/
theorem spinOpDir_spinCoherentPlus (d : ℕ) (r : Sphere3) :
    spinOpDir d r (spinCoherentPlus d r) = ((d : ℂ) / 2) • spinCoherentPlus d r := by
  obtain ⟨h1, h2, h12, h21⟩ := spinHalfPlus_entries_bilin r
  set u := (spinHalfPlus r).ofLp
  have hu1 : (r.1 2 : ℂ) * u.1 + ((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) * u.2 = u.1 := by
    have hsub : ((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) = 2 * (u.1 * star u.2) := by
      linear_combination -2 * h12
    calc
      (r.1 2 : ℂ) * u.1 + ((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) * u.2
          = u.1 * ((r.1 2 : ℂ) + 2 * (star u.2 * u.2)) := by rw [hsub]; ring
      _ = u.1 := by rw [h2]; push_cast; ring
  have hu2 : ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) * u.1 - (r.1 2 : ℂ) * u.2 = u.2 := by
    have hsub : ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) = 2 * (star u.1 * u.2) := by
      linear_combination -2 * h21
    calc
      ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) * u.1 - (r.1 2 : ℂ) * u.2
          = u.2 * (2 * (star u.1 * u.1) - (r.1 2 : ℂ)) := by rw [hsub]; ring
      _ = u.2 := by rw [h1]; push_cast; ring
  ext m
  have hm : m.1 ≤ d := Nat.lt_succ_iff.mp m.2
  simp only [spinOpDir, euclidCLMOfMat_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, PiLp.smul_apply]
  have hsum_split :
      (∑ k : Fin (d + 1),
        ((r.1 0 : ℂ) * (2⁻¹ * (spinRaisingMat d m k + spinLoweringMat d m k)) +
          (r.1 1 : ℂ) * (-I / 2 * (spinRaisingMat d m k - spinLoweringMat d m k)) +
          (r.1 2 : ℂ) * spinZMat d m k) * spinCoherentPlus d r k) =
      (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / 2) *
        (∑ k : Fin (d + 1), spinRaisingMat d m k * spinCoherentPlus d r k) +
      (((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / 2) *
        (∑ k : Fin (d + 1), spinLoweringMat d m k * spinCoherentPlus d r k) +
      (r.1 2 : ℂ) * (∑ k : Fin (d + 1), spinZMat d m k * spinCoherentPlus d r k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_split]
  have hZ : ∑ k : Fin (d + 1), spinZMat d m k * spinCoherentPlus d r k =
      ((m.1 : ℂ) - (d : ℂ) / 2) * spinCoherentPlus d r m := by
    rw [Finset.sum_eq_single m]
    · simp [spinZMat]
    · intro k _ hkm; simp [spinZMat, Matrix.diagonal_apply_ne _ hkm.symm]
    · intro hm'; exact absurd (Finset.mem_univ m) hm'
  have hRaise : ∑ k : Fin (d + 1), spinRaisingMat d m k * spinCoherentPlus d r k =
      if m.1 = 0 then 0
      else ((d.choose m.1 : ℝ).sqrt : ℂ) * (m.1 : ℂ) * u.1 ^ (m.1 - 1) * u.2 ^ (d - m.1 + 1) := by
    split_ifs with hm0
    · exact Finset.sum_eq_zero fun k _ ↦ by simp [spinRaisingMat, hm0]
    · let k₀ : Fin (d + 1) := ⟨m.1 - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk₀ : m.1 = k₀.1 + 1 := by dsimp [k₀]; omega
        have hdk₀ : d - k₀.1 = d - m.1 + 1 := by dsimp [k₀]; omega
        have hbinom_nat : (m.1 * (d - k₀.1)) * d.choose k₀.1 = m.1 ^ 2 * d.choose m.1 := by
          have hc := Nat.choose_succ_right_eq d k₀.1
          rw [← hk₀] at hc; nlinarith
        have hsqrt_id :
            ((((m.1 * (d - k₀.1) : ℕ) : ℝ).sqrt : ℝ) : ℂ) * ((d.choose k₀.1 : ℝ).sqrt : ℂ) =
              ((d.choose m.1 : ℝ).sqrt : ℂ) * (m.1 : ℂ) := by
          have hr : ((m.1 * (d - k₀.1) : ℕ) : ℝ).sqrt * (d.choose k₀.1 : ℝ).sqrt =
              (d.choose m.1 : ℝ).sqrt * (m.1 : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
            have hcast : ((m.1 * (d - k₀.1) : ℕ) : ℝ) * (d.choose k₀.1 : ℝ) =
                (m.1 : ℝ) ^ 2 * (d.choose m.1 : ℝ) := by exact_mod_cast hbinom_nat
            rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg m.1), mul_comm]
          exact_mod_cast hr
        simp only [spinRaisingMat, hk₀, ↓reduceIte, spinCoherentPlus_apply]
        rw [← hk₀, hdk₀]; rw [hdk₀] at hsqrt_id; change _ * (_ * u.1 ^ (m.1 - 1) * _) = _
        linear_combination u.1 ^ (m.1 - 1) * u.2 ^ (d - m.1 + 1) * hsqrt_id
      · intro k _ hkk₀
        have hne : m.1 ≠ k.1 + 1 := fun heq ↦ hkk₀ (by ext; dsimp [k₀]; omega)
        simp [spinRaisingMat, hne]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  have hLower : ∑ k : Fin (d + 1), spinLoweringMat d m k * spinCoherentPlus d r k =
      if m.1 = d then 0
      else ((d.choose m.1 : ℝ).sqrt : ℂ) * ((d - m.1 : ℕ) : ℂ) * u.1 ^ (m.1 + 1) *
        u.2 ^ (d - m.1 - 1) := by
    split_ifs with hmd
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.1 ≠ m.1 + 1 := by have := k.2; omega
      simp [spinLoweringMat, spinRaisingMat, hne]
    · let k₁ : Fin (d + 1) := ⟨m.1 + 1, by omega⟩
      rw [Finset.sum_eq_single k₁]
      · have hk₁ : k₁.1 = m.1 + 1 := rfl
        have hbinom_nat : (k₁.1 * (d - m.1)) * d.choose k₁.1 = (d - m.1) ^ 2 * d.choose m.1 := by
          have hc := Nat.choose_succ_right_eq d m.1
          rw [← hk₁] at hc; nlinarith
        have hsqrt_id :
            ((((k₁.1 * (d - m.1) : ℕ) : ℝ).sqrt : ℝ) : ℂ) * ((d.choose k₁.1 : ℝ).sqrt : ℂ) =
              ((d.choose m.1 : ℝ).sqrt : ℂ) * ((d - m.1 : ℕ) : ℂ) := by
          have hr : ((k₁.1 * (d - m.1) : ℕ) : ℝ).sqrt * (d.choose k₁.1 : ℝ).sqrt =
              (d.choose m.1 : ℝ).sqrt * ((d - m.1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
            have hcast : ((k₁.1 * (d - m.1) : ℕ) : ℝ) * (d.choose k₁.1 : ℝ) =
                ((d - m.1 : ℕ) : ℝ) ^ 2 * (d.choose m.1 : ℝ) := by exact_mod_cast hbinom_nat
            rw [hcast, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (Nat.cast_nonneg (d - m.1)), mul_comm]
          exact_mod_cast hr
        simp only [spinLoweringMat, spinRaisingMat, hk₁, ↓reduceIte, spinCoherentPlus_apply]
        have hdm1 : d - (m.1 + 1) = d - m.1 - 1 := by omega
        rw [hdm1, ← hk₁]
        linear_combination u.1 ^ k₁.1 * u.2 ^ (d - m.1 - 1) * hsqrt_id
      · intro k _ hkk₁
        have hne : k.1 ≠ m.1 + 1 := fun heq ↦ hkk₁ (Fin.ext heq)
        simp [spinLoweringMat, spinRaisingMat, hne]
      · intro hk₁; exact absurd (Finset.mem_univ k₁) hk₁
  rw [hRaise, hLower, hZ]
  have hpart1 :
      (((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / 2) *
          (if m.1 = 0 then 0
           else ((d.choose m.1 : ℝ).sqrt : ℂ) * (m.1 : ℂ) * u.1 ^ (m.1 - 1) *
             u.2 ^ (d - m.1 + 1)) +
        ((m.1 : ℂ) / 2) * (r.1 2 : ℂ) * spinCoherentPlus d r m =
      ((m.1 : ℂ) / 2) * spinCoherentPlus d r m := by
    split_ifs with hm0
    · simp [hm0]
    · have hp1 : (spinHalfPlus r).ofLp.1 ^ m.1 = u.1 ^ (m.1 - 1) * u.1 := by
        change u.1 ^ m.1 = _; rw [← pow_succ, show m.1 - 1 + 1 = m.1 by omega]
      simp only [spinCoherentPlus_apply]
      rw [hp1, pow_succ u.2 (d - m.1)]; change _ = _ * (_ * _ * u.2 ^ (d - m.1))
      linear_combination ((m.1 : ℂ) / 2) * ((d.choose m.1 : ℝ).sqrt : ℂ) *
        u.1 ^ (m.1 - 1) * u.2 ^ (d - m.1) * hu1
  have hpart2 :
      (((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / 2) *
          (if m.1 = d then 0
           else ((d.choose m.1 : ℝ).sqrt : ℂ) * ((d - m.1 : ℕ) : ℂ) * u.1 ^ (m.1 + 1) *
             u.2 ^ (d - m.1 - 1)) -
        (((d : ℂ) - (m.1 : ℂ)) / 2) * (r.1 2 : ℂ) * spinCoherentPlus d r m =
      (((d : ℂ) - (m.1 : ℂ)) / 2) * spinCoherentPlus d r m := by
    have hdm_cast : ((d - m.1 : ℕ) : ℂ) = (d : ℂ) - (m.1 : ℂ) := Nat.cast_sub hm
    split_ifs with hmd
    · simp [hmd]
    · have hp2 : (spinHalfPlus r).ofLp.2 ^ (d - m.1) = u.2 ^ (d - m.1 - 1) * u.2 := by
        change u.2 ^ (d - m.1) = _; rw [← pow_succ, show d - m.1 - 1 + 1 = d - m.1 by omega]
      rw [hdm_cast]; simp only [spinCoherentPlus_apply]
      rw [hp2, pow_succ u.1 m.1]; change _ = _ * (_ * u.1 ^ m.1 * _)
      linear_combination (((d : ℂ) - (m.1 : ℂ)) / 2) * ((d.choose m.1 : ℝ).sqrt : ℂ) *
        u.1 ^ m.1 * u.2 ^ (d - m.1 - 1) * hu2
  linear_combination hpart1 + hpart2

/-- `spinCoherentMinus d r` is the `-S` (`-d / 2`) eigenstate of `spinOpDir d r`. -/
theorem spinOpDir_spinCoherentMinus (d : ℕ) (r : Sphere3) :
    spinOpDir d r (spinCoherentMinus d r) = (-(d : ℂ) / 2) • spinCoherentMinus d r := by
  have hneg : spinOpDir d (-r) = -spinOpDir d r := by
    ext v m
    have hr0 : (-r).1 0 = -r.1 0 := rfl
    have hr1 : (-r).1 1 = -r.1 1 := rfl
    have hr2 : (-r).1 2 = -r.1 2 := rfl
    simp only [spinOpDir, neg_apply, PiLp.neg_apply, euclidCLMOfMat_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib,
      hr0, hr1, hr2, Complex.ofReal_neg]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h := spinOpDir_spinCoherentPlus d (-r)
  rw [spinCoherentPlus_neg, hneg, neg_apply, neg_eq_iff_eq_neg, ← neg_smul, ← neg_div] at h
  exact h

/-! ### Frame Potentials, Center Symmetrization, and Spherical $t$-Designs -/

/-- The canonical isotropic probability measure on `Sphere3` (`S²`). -/
noncomputable abbrev isotropicSphereMeasure : Measure Sphere3 :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- Center-symmetrized sphere measure `μ_sym = (μ + (-id)_* μ) / 2`. -/
noncomputable def symmetrizeSphereMeasure (μ : Measure Sphere3) : Measure Sphere3 :=
  (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • μ.map (-·)

/-- Definitional unfolding of `symmetrizeSphereMeasure`. -/
theorem symmetrizeSphereMeasure_def (μ : Measure Sphere3) :
    symmetrizeSphereMeasure μ = (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • μ.map (-·) := by
  rfl

/-- `symmetrizeSphereMeasure μ` is a finite measure whenever `μ` is finite. -/
instance isFiniteMeasure_symmetrizeSphereMeasure (μ : Measure Sphere3) [IsFiniteMeasure μ] :
    IsFiniteMeasure (symmetrizeSphereMeasure μ) where
  measure_univ_lt_top := by
    have hmeas : Measurable (fun r : Sphere3 ↦ -r) := continuous_neg.measurable
    rw [symmetrizeSphereMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ Set.univ),
       ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ Set.univ)⟩

/-- If `μ` is a probability measure on `Sphere3`, so is `symmetrizeSphereMeasure μ`. -/
instance isProbabilityMeasure_symmetrizeSphereMeasure (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (symmetrizeSphereMeasure μ) where
  measure_univ := by
    have hmeas : Measurable (fun r : Sphere3 ↦ -r) := continuous_neg.measurable
    rw [symmetrizeSphereMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, smul_eq_mul,
      mul_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- `symmetrizeSphereMeasure μ` is invariant under antipodal inversion `r ↦ -r`. -/
theorem map_neg_symmetrizeSphereMeasure (μ : Measure Sphere3) :
    (symmetrizeSphereMeasure μ).map (-·) = symmetrizeSphereMeasure μ := by
  have hmeas : Measurable (fun r : Sphere3 ↦ -r) := continuous_neg.measurable
  rw [symmetrizeSphereMeasure_def, Measure.map_add _ _ hmeas, Measure.map_smul, Measure.map_smul,
    Measure.map_map hmeas hmeas]
  · have hneg_neg : ((fun r : Sphere3 ↦ -r) ∘ fun r : Sphere3 ↦ -r) = id := by ext r; simp
    rw [hneg_neg, Measure.map_id, add_comm]
  all_goals exact hmeas.aemeasurable

/-- Expectation of any continuous function on `Sphere3` under `symmetrizeSphereMeasure μ`. -/
theorem integral_symmetrizeSphereMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Sphere3) [IsFiniteMeasure μ] {f : Sphere3 → E} (hf : Continuous f) :
    ∫ r, f r ∂symmetrizeSphereMeasure μ = (2⁻¹ : ℝ) • (∫ r, f r ∂μ) +
      (2⁻¹ : ℝ) • (∫ r, f (-r) ∂μ) := by
  have hmeas : Measurable (fun r : Sphere3 ↦ -r) := continuous_neg.measurable
  have hint : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint_map : Integrable f (μ.map (-·)) := by
    rw [integrable_map_measure hf.aestronglyMeasurable hmeas.aemeasurable]
    exact (hf.comp continuous_neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [symmetrizeSphereMeasure_def,
    integral_add_measure (hint.smul_measure (by norm_num)) (hint_map.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure,
    integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  simp [ENNReal.toReal_inv]

/-- The `t`-th spherical frame potential `F_t(μ) = ∬ (r · s)^t dμ(r) dμ(s)`. -/
noncomputable def sphereFramePotential (t : ℕ) (μ : Measure Sphere3) : ℝ :=
  ∫ r, (∫ s, (inner ℝ r.1 s.1) ^ t ∂μ) ∂μ

/-- Definitional unfolding of `sphereFramePotential`. -/
theorem sphereFramePotential_def (t : ℕ) (μ : Measure Sphere3) :
    sphereFramePotential t μ = ∫ r, (∫ s, (inner ℝ r.1 s.1) ^ t ∂μ) ∂μ := by
  rfl

/-- `F_0(μ) = 1` for every probability measure `μ` on `Sphere3`. -/
@[simp]
theorem sphereFramePotential_zero (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
  sphereFramePotential 0 μ = 1 := by
  rw [sphereFramePotential_def]; simp

/-- A measure `μ` on `Sphere3` is a spherical `t`-design if every 3-variable real polynomial of
total degree at most `t` has the same expectation under `μ` and under
`isotropicSphereMeasure`. -/
def IsSphericalDesign (t : ℕ) (μ : Measure Sphere3) : Prop :=
  ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ t →
    ∫ r, MvPolynomial.eval (fun i ↦ r.1 i) p ∂μ =
      ∫ r, MvPolynomial.eval (fun i ↦ r.1 i) p ∂isotropicSphereMeasure

/-- Definitional unfolding of `IsSphericalDesign`. -/
theorem isSphericalDesign_iff (t : ℕ) (μ : Measure Sphere3) :
    IsSphericalDesign t μ ↔
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ t →
        ∫ r, MvPolynomial.eval (fun i ↦ r.1 i) p ∂μ =
          ∫ r, MvPolynomial.eval (fun i ↦ r.1 i) p ∂isotropicSphereMeasure :=
  Iff.rfl

/-- `isotropicSphereMeasure` is trivially a spherical `t`-design for every `t`. -/
theorem isSphericalDesign_isotropic (t : ℕ) : IsSphericalDesign t isotropicSphereMeasure := by
  rw [isSphericalDesign_iff]; exact fun _ _ ↦ rfl

/-- Symmetric `k`-th moment tensor `M_k(μ)_{i_1, ..., i_k} = ∫ (∏ l, r_{i_l}) dμ(r)` on `S²`. -/
noncomputable def sphereMomentTensor (k : ℕ) (μ : Measure Sphere3) (idx : Fin k → Fin 3) : ℝ :=
  ∫ r, (∏ l : Fin k, r.1 (idx l)) ∂μ

/-- Definitional unfolding of `sphereMomentTensor`. -/
theorem sphereMomentTensor_apply (k : ℕ) (μ : Measure Sphere3) (idx : Fin k → Fin 3) :
    sphereMomentTensor k μ idx = ∫ r, (∏ l : Fin k, r.1 (idx l)) ∂μ := by
  rfl

private lemma beta_half_one_pow_integral (j : ℕ) :
    ∫ x : ℝ, x ^ j ∂betaMeasure (1 / 2) 1 = 1 / (2 * (j : ℝ) + 1) := by
  rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod (by norm_num) (by norm_num) j]
  induction j with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]; push_cast
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (1 / 2 + 1 + (m : ℝ)) ≠ 0 := by positivity
    have h3 : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
    field_simp; ring

/-- Exact `2j`-th directional moment of the isotropic distribution on `S²`:
`∫_{S²} ⟨v, u⟩^(2j) dμ_iso(u) = ‖v‖^(2j) / (2j + 1)`. -/
theorem integral_inner_even_pow_isotropicSphereMeasure
    (v : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    ∫ u : Sphere3, (inner ℝ v u.1) ^ (2 * j) ∂isotropicSphereMeasure =
      ‖v‖ ^ (2 * j) / (2 * (j : ℝ) + 1) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [finrank_euclideanSpace]
  have hlaw := TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd v
  have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2 = 1 := by
    simp [finrank_euclideanSpace]; norm_num
  rw [hdim] at hlaw
  have hmeas1 : AEMeasurable (fun u : Sphere3 ↦ (inner ℝ v u.1) ^ 2) isotropicSphereMeasure :=
    (((innerSL ℝ v).continuous.comp continuous_subtype_val).pow 2).measurable.aemeasurable
  have hmeas2 : AEMeasurable (fun x : ℝ ↦ ‖v‖ ^ 2 * x) (betaMeasure (1 / 2) 1) :=
    (continuous_const.mul continuous_id).measurable.aemeasurable
  have hf_meas : ∀ μ' : Measure ℝ, AEStronglyMeasurable (fun y : ℝ ↦ y ^ j) μ' :=
    fun _ ↦ (continuous_pow j).aestronglyMeasurable
  calc
    ∫ u : Sphere3, (inner ℝ v u.1) ^ (2 * j) ∂isotropicSphereMeasure
        = ∫ u : Sphere3, ((inner ℝ v u.1) ^ 2) ^ j ∂isotropicSphereMeasure := by
      simp_rw [pow_mul]
    _ = ∫ y : ℝ, y ^ j ∂(isotropicSphereMeasure.map (fun u : Sphere3 ↦ (inner ℝ v u.1) ^ 2)) :=
      (integral_map hmeas1 (hf_meas _)).symm
    _ = ∫ y : ℝ, y ^ j ∂((betaMeasure (1 / 2) 1).map (fun x : ℝ ↦ ‖v‖ ^ 2 * x)) := by
      rw [hlaw]
    _ = ∫ x : ℝ, (‖v‖ ^ 2 * x) ^ j ∂betaMeasure (1 / 2) 1 :=
      integral_map hmeas2 (hf_meas _)
    _ = ‖v‖ ^ (2 * j) * ∫ x : ℝ, x ^ j ∂betaMeasure (1 / 2) 1 := by
      simp_rw [mul_pow, ← pow_mul]; exact integral_const_mul _ _
    _ = ‖v‖ ^ (2 * j) / (2 * (j : ℝ) + 1) := by
      rw [beta_half_one_pow_integral]; ring

private lemma continuous_prod_coord {k : ℕ} (idx : Fin k → Fin 3) :
    Continuous (fun u : Sphere3 ↦ ∏ l : Fin k, u.1 (idx l)) := by
  have hc : ∀ l : Fin k, Continuous (fun u : Sphere3 ↦ u.1 (idx l)) :=
    fun l ↦ (PiLp.continuous_apply 2 _ (idx l)).comp continuous_subtype_val
  fun_prop

/-- Expansion of `∬ (r · s)^k dν(s) dμ(r)` as the Euclidean inner product of the `k`-th moment
tensors of `μ` and `ν`. -/
theorem double_integral_inner_pow_eq_moment_dot (k : ℕ) (μ ν : Measure Sphere3)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ r, (∫ s, (inner ℝ r.1 s.1) ^ k ∂ν) ∂μ) =
      ∑ idx : Fin k → Fin 3, sphereMomentTensor k μ idx * sphereMomentTensor k ν idx := by
  have hpow : ∀ r s : Sphere3, (inner ℝ r.1 s.1) ^ k =
      ∑ idx : Fin k → Fin 3, (∏ l : Fin k, r.1 (idx l)) * (∏ l : Fin k, s.1 (idx l)) := by
    intro r s
    have h1 : inner ℝ r.1 s.1 = ∑ a : Fin 3, r.1 a * s.1 a := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hcard : (∑ a : Fin 3, r.1 a * s.1 a) ^ k = ∏ _l : Fin k, ∑ a : Fin 3, r.1 a * s.1 a := by
      simp
    rw [h1, hcard, Fintype.prod_sum (fun (_ : Fin k) (a : Fin 3) ↦ r.1 a * s.1 a)]
    simp_rw [Finset.prod_mul_distrib]
  have hinner : ∀ r : Sphere3, (∫ s, (inner ℝ r.1 s.1) ^ k ∂ν) =
      ∑ idx : Fin k → Fin 3, (∏ l : Fin k, r.1 (idx l)) * sphereMomentTensor k ν idx := by
    intro r
    simp_rw [hpow r]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun idx (s : Sphere3) ↦ (∏ l : Fin k, r.1 (idx l)) * (∏ l : Fin k, s.1 (idx l)))
      fun idx _ ↦ (continuous_const.mul (continuous_prod_coord idx)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [integral_const_mul, ← sphereMomentTensor_apply]
  simp_rw [hinner]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (f := fun idx (r : Sphere3) ↦ (∏ l : Fin k, r.1 (idx l)) * sphereMomentTensor k ν idx)
    fun idx _ ↦ ((continuous_prod_coord idx).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [integral_mul_const, ← sphereMomentTensor_apply]

/-- Continuity of the `k`-th directional moment `r ↦ ∫ (r · s)^k dν(s)` on `Sphere3`. -/
theorem continuous_inner_pow_integral (k : ℕ) (ν : Measure Sphere3) [IsFiniteMeasure ν] :
    Continuous (fun r : Sphere3 ↦ ∫ s, (inner ℝ r.1 s.1) ^ k ∂ν) := by
  have hinner : ∀ r : Sphere3, (∫ s, (inner ℝ r.1 s.1) ^ k ∂ν) =
      ∑ idx : Fin k → Fin 3, (∏ l : Fin k, r.1 (idx l)) * sphereMomentTensor k ν idx := by
    intro r
    have hpow : ∀ s : Sphere3, (inner ℝ r.1 s.1) ^ k =
        ∑ idx : Fin k → Fin 3, (∏ l : Fin k, r.1 (idx l)) * (∏ l : Fin k, s.1 (idx l)) := by
      intro s
      have h1 : inner ℝ r.1 s.1 = ∑ a : Fin 3, r.1 a * s.1 a := by
        rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      have hcard : (∑ a : Fin 3, r.1 a * s.1 a) ^ k = ∏ _l : Fin k, ∑ a : Fin 3, r.1 a * s.1 a :=
        by simp
      rw [h1, hcard, Fintype.prod_sum (fun (_ : Fin k) (a : Fin 3) ↦ r.1 a * s.1 a)]
      simp_rw [Finset.prod_mul_distrib]
    simp_rw [hpow]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun idx (s : Sphere3) ↦ (∏ l : Fin k, r.1 (idx l)) * (∏ l : Fin k, s.1 (idx l)))
      fun idx _ ↦ (continuous_const.mul (continuous_prod_coord idx)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [integral_const_mul, ← sphereMomentTensor_apply]
  simp_rw [hinner]
  have hc : ∀ idx : Fin k → Fin 3, Continuous (fun r : Sphere3 ↦ ∏ l : Fin k, r.1 (idx l)) :=
    continuous_prod_coord
  fun_prop

private lemma sphereMomentTensor_even_symmetrize (j : ℕ) (μ : Measure Sphere3)
    [IsFiniteMeasure μ] (idx : Fin (2 * j) → Fin 3) :
    sphereMomentTensor (2 * j) (symmetrizeSphereMeasure μ) idx =
      sphereMomentTensor (2 * j) μ idx := by
  rw [sphereMomentTensor_apply, integral_symmetrizeSphereMeasure μ (continuous_prod_coord idx)]
  have hprod_even : ∀ r : Sphere3,
      (∏ l : Fin (2 * j), (-r).1 (idx l)) = ∏ l : Fin (2 * j), r.1 (idx l) := by
    intro r
    have hterm : ∀ l : Fin (2 * j), (-r).1 (idx l) = (-1 : ℝ) * r.1 (idx l) :=
      fun l ↦ by change -(r.1 (idx l)) = _; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      (even_two_mul j).neg_one_pow, one_mul]
  simp_rw [hprod_even, ← sphereMomentTensor_apply]
  simp [smul_eq_mul]; ring

/-- For every even degree `2 * j`, `F_{2j}(μ_sym) = F_{2j}(μ)`. -/
theorem sphereFramePotential_even_symmetrize (j : ℕ) (μ : Measure Sphere3) [IsFiniteMeasure μ] :
    sphereFramePotential (2 * j) (symmetrizeSphereMeasure μ) = sphereFramePotential (2 * j) μ := by
  rw [sphereFramePotential_def, sphereFramePotential_def,
    double_integral_inner_pow_eq_moment_dot, double_integral_inner_pow_eq_moment_dot]
  simp_rw [sphereMomentTensor_even_symmetrize]

/-- Exact sum-of-squares decomposition of `F_{2j}(μ) - 1 / (2j + 1)` in terms of the `2j`-th
moment tensors of `μ` and `isotropicSphereMeasure`. -/
theorem sphereFramePotential_even_sub_eq_sum_sq (j : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    sphereFramePotential (2 * j) μ - 1 / (2 * (j : ℝ) + 1) =
      ∑ idx : Fin (2 * j) → Fin 3,
        (sphereMomentTensor (2 * j) μ idx -
          sphereMomentTensor (2 * j) isotropicSphereMeasure idx) ^ 2 := by
  have hF_mu : sphereFramePotential (2 * j) μ =
      ∑ idx : Fin (2 * j) → Fin 3, sphereMomentTensor (2 * j) μ idx ^ 2 := by
    rw [sphereFramePotential_def, double_integral_inner_pow_eq_moment_dot]
    refine Finset.sum_congr rfl fun idx _ ↦ (sq _).symm
  have hcross : ∀ ν : Measure Sphere3, [IsProbabilityMeasure ν] →
      (∑ idx : Fin (2 * j) → Fin 3,
        sphereMomentTensor (2 * j) ν idx *
          sphereMomentTensor (2 * j) isotropicSphereMeasure idx) =
      1 / (2 * (j : ℝ) + 1) := by
    intro ν hν
    rw [← double_integral_inner_pow_eq_moment_dot]
    have hconst : ∀ r : Sphere3,
        (∫ s, (inner ℝ r.1 s.1) ^ (2 * j) ∂isotropicSphereMeasure) = 1 / (2 * (j : ℝ) + 1) := by
      intro r
      rw [integral_inner_even_pow_isotropicSphereMeasure r.1 j]
      have hr : ‖r.1‖ = 1 := by simp
      rw [hr, one_pow]
    simp_rw [hconst]; simp
  have h1 := hcross μ
  have h2 := hcross isotropicSphereMeasure
  have hexp :
      (∑ idx : Fin (2 * j) → Fin 3,
        (sphereMomentTensor (2 * j) μ idx -
          sphereMomentTensor (2 * j) isotropicSphereMeasure idx) ^ 2) =
      (∑ idx, sphereMomentTensor (2 * j) μ idx ^ 2) -
      2 * (∑ idx, sphereMomentTensor (2 * j) μ idx *
        sphereMomentTensor (2 * j) isotropicSphereMeasure idx) +
      (∑ idx, sphereMomentTensor (2 * j) isotropicSphereMeasure idx *
        sphereMomentTensor (2 * j) isotropicSphereMeasure idx) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [hexp, ← hF_mu, h1, h2]; ring

/-- Sharp frame potential lower bound `1 / (2j + 1) ≤ F_{2j}(μ)`. -/
theorem sphereFramePotential_even_ge (j : ℕ) (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    1 / (2 * (j : ℝ) + 1) ≤ sphereFramePotential (2 * j) μ := by
  have h := sphereFramePotential_even_sub_eq_sum_sq j μ
  have hnn : 0 ≤ ∑ idx : Fin (2 * j) → Fin 3,
      (sphereMomentTensor (2 * j) μ idx -
        sphereMomentTensor (2 * j) isotropicSphereMeasure idx) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Saturation criterion for the even frame potential bound: `F_{2j}(μ) = 1 / (2j + 1)` iff the
`2j`-th moment tensors of `μ` and `isotropicSphereMeasure` coincide. -/
theorem sphereFramePotential_even_eq_iff (j : ℕ) (μ : Measure Sphere3) [IsProbabilityMeasure μ] :
    sphereFramePotential (2 * j) μ = 1 / (2 * (j : ℝ) + 1) ↔
      sphereMomentTensor (2 * j) μ = sphereMomentTensor (2 * j) isotropicSphereMeasure := by
  have h := sphereFramePotential_even_sub_eq_sum_sq j μ
  constructor
  · intro heq
    have hsum0 : ∑ idx : Fin (2 * j) → Fin 3,
        (sphereMomentTensor (2 * j) μ idx -
          sphereMomentTensor (2 * j) isotropicSphereMeasure idx) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0
    ext idx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall idx (Finset.mem_univ idx)))
  · intro hmom
    rw [hmom] at h
    have hzero : sphereFramePotential (2 * j) μ - 1 / (2 * (j : ℝ) + 1) = 0 := by
      simpa [one_div] using h
    linarith

private lemma sphereMomentTensor_odd_eq_zero_of_map_neg (j : ℕ) (ν : Measure Sphere3)
    (hsym : ν.map (-·) = ν) (idx : Fin (2 * j + 1) → Fin 3) :
    sphereMomentTensor (2 * j + 1) ν idx = 0 := by
  have hmeas : Measurable (fun r : Sphere3 ↦ -r) := continuous_neg.measurable
  have hcont := continuous_prod_coord idx
  have h1 : sphereMomentTensor (2 * j + 1) ν idx =
      ∫ r, (∏ l : Fin (2 * j + 1), (-r).1 (idx l)) ∂ν := by
    rw [sphereMomentTensor_apply]
    conv_lhs => rw [← hsym]
    rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  have hprod_neg : ∀ r : Sphere3,
      (∏ l : Fin (2 * j + 1), (-r).1 (idx l)) = -(∏ l : Fin (2 * j + 1), r.1 (idx l)) := by
    intro r
    have hterm : ∀ l : Fin (2 * j + 1), (-r).1 (idx l) = (-1 : ℝ) * r.1 (idx l) :=
      fun l ↦ by change -(r.1 (idx l)) = _; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      (odd_two_mul_add_one j).neg_one_pow, neg_one_mul]
  simp_rw [hprod_neg, integral_neg, ← sphereMomentTensor_apply] at h1
  linarith

private lemma exists_idx_for_pow3 (a b c : ℕ) :
    ∃ idx : Fin (a + b + c) → Fin 3,
      ∀ v : Fin 3 → ℝ, (∏ l : Fin (a + b + c), v (idx l)) = v 0 ^ a * v 1 ^ b * v 2 ^ c := by
  refine ⟨Fin.addCases (Fin.addCases (fun _ : Fin a ↦ 0) (fun _ : Fin b ↦ 1))
    (fun _ : Fin c ↦ 2), fun v ↦ ?_⟩
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma isSphericalDesign_iff_momentTensor (t : ℕ) (ν : Measure Sphere3)
    [IsFiniteMeasure ν] :
    IsSphericalDesign t ν ↔
      ∀ k ≤ t, sphereMomentTensor k ν = sphereMomentTensor k isotropicSphereMeasure := by
  constructor
  · intro hdes k hkt
    ext idx
    let P : MvPolynomial (Fin 3) ℝ := ∏ l : Fin k, MvPolynomial.X (idx l)
    have hdeg : P.totalDegree ≤ t := by
      refine le_trans (MvPolynomial.totalDegree_finsetProd Finset.univ _) ?_
      have h1 : (∑ l ∈ (Finset.univ : Finset (Fin k)),
          (MvPolynomial.X (idx l) : MvPolynomial (Fin 3) ℝ).totalDegree) ≤
          ∑ _l ∈ (Finset.univ : Finset (Fin k)), 1 :=
        Finset.sum_le_sum fun l _ ↦ by simp [MvPolynomial.totalDegree_X]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      exact le_trans h1 hkt
    have heval : ∀ r : Sphere3, MvPolynomial.eval (fun i ↦ r.1 i) P = ∏ l : Fin k, r.1 (idx l) :=
      fun r ↦ by simp [P, map_prod]
    simpa [sphereMomentTensor_apply, heval] using hdes P hdeg
  · intro hmom p hp
    have hcont_mon : ∀ (d : Fin 3 →₀ ℕ) (c : ℝ),
        Continuous (fun r : Sphere3 ↦ MvPolynomial.eval (fun i ↦ r.1 i)
          (MvPolynomial.monomial d c)) := by
      intro d c
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hc : ∀ i : Fin 3, Continuous (fun r : Sphere3 ↦ r.1 i) :=
        fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
      fun_prop
    rw [p.as_sum]
    simp_rw [map_sum]
    rw [MeasureTheory.integral_finsetSum p.support fun d _ ↦
        (hcont_mon d _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      MeasureTheory.integral_finsetSum p.support fun d _ ↦
        (hcont_mon d _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_deg : d.sum (fun _ n ↦ n) ≤ t := le_trans (MvPolynomial.le_totalDegree hd) hp
    have hd_sum : d.sum (fun _ n ↦ n) = d 0 + d 1 + d 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three, add_assoc]
    have hkt : d 0 + d 1 + d 2 ≤ t := by omega
    obtain ⟨idx, hidx⟩ := exists_idx_for_pow3 (d 0) (d 1) (d 2)
    have hmon : ∀ r : Sphere3,
        MvPolynomial.eval (fun i ↦ r.1 i) (MvPolynomial.monomial d (p.coeff d)) =
          p.coeff d * ∏ l : Fin (d 0 + d 1 + d 2), r.1 (idx l) := by
      intro r
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, ← hidx (fun i ↦ r.1 i)]
    simp_rw [hmon, integral_const_mul, ← sphereMomentTensor_apply, hmom _ hkt]

/-- Center-symmetrized characterization of spherical `t`-designs:
`symmetrizeSphereMeasure μ` is a spherical `t`-design iff `F_{2j}(μ) = 1 / (2j + 1)` for all
`j ≤ t / 2`. -/
theorem isSphericalDesign_symmetrize_iff_even_framePotential (t : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    IsSphericalDesign t (symmetrizeSphereMeasure μ) ↔
      ∀ j ≤ t / 2, sphereFramePotential (2 * j) μ = 1 / (2 * (j : ℝ) + 1) := by
  have h_iso_sym : isotropicSphereMeasure.map (-·) = isotropicSphereMeasure := by
    have hfun : Subtype.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))
        (fun x hx ↦ by simpa using hx) = (fun x : Sphere3 ↦ -x) := by
      ext x i; rfl
    rw [← hfun]
    exact LinearIsometryEquiv.map_uniformSphereMeasure _
  rw [isSphericalDesign_iff_momentTensor]
  constructor
  · intro hmom j hj
    rw [sphereFramePotential_even_eq_iff]
    ext idx
    rw [← sphereMomentTensor_even_symmetrize]
    exact congrFun (hmom (2 * j) (by omega)) idx
  · intro heven k hkt
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · ext idx
      rw [sphereMomentTensor_even_symmetrize]
      have hmom := (sphereFramePotential_even_eq_iff j μ).mp (heven j (by omega))
      exact congrFun hmom idx
    · ext idx
      rw [sphereMomentTensor_odd_eq_zero_of_map_neg j _ (map_neg_symmetrizeSphereMeasure μ),
        sphereMomentTensor_odd_eq_zero_of_map_neg j _ h_iso_sym]

/-- Center-symmetrized distributions are `d`-designs iff they are `(2 * (d / 2))`-designs. -/
theorem isSphericalDesign_symmetrize_iff_even_part (d : ℕ) (μ : Measure Sphere3)
    [IsProbabilityMeasure μ] :
    IsSphericalDesign d (symmetrizeSphereMeasure μ) ↔
      IsSphericalDesign (2 * (d / 2)) (symmetrizeSphereMeasure μ) := by
  rw [isSphericalDesign_symmetrize_iff_even_framePotential,
    isSphericalDesign_symmetrize_iff_even_framePotential]
  simp

/-! ### Symmetric-Power Unitary Lifts and Householder Factorization on `S²` -/

/-- Every spin-1/2 unitary `U` on `SpinHalfSpace` lifts to a unitary `L` on
`EuclideanSpace ℂ (Fin (d + 1))` mapping `spinCoherentVec d a b` to `spinCoherentVec d` of
`U (a, b)`. -/
theorem spinSymLift_exists (d : ℕ) (U : SpinHalfSpace ≃ₗᵢ[ℂ] SpinHalfSpace) :
    ∃ L : EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)),
      ∀ a b : ℂ, L (spinCoherentVec d a b) =
        spinCoherentVec d (U (WithLp.toLp 2 (a, b))).ofLp.1
          (U (WithLp.toLp 2 (a, b))).ofLp.2 := by
  let c : Fin (d + 1) → ℂ := fun m ↦ ((d.choose m.1 : ℝ).sqrt : ℂ)
  have hc_ne : ∀ m : Fin (d + 1), c m ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp m.2)))).ne'
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    Matrix.vandermonde fun t : Fin (d + 1) ↦ (t.1 : ℂ)
  have hV_det : Vᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.lt_def.mp hj).ne')
  let e : Fin (d + 1) → EuclideanSpace ℂ (Fin (d + 1)) := fun t ↦ spinCoherentVec d (t.1 : ℂ) 1
  let f : Fin (d + 1) → EuclideanSpace ℂ (Fin (d + 1)) := fun t ↦
    spinCoherentVec d (U (WithLp.toLp 2 ((t.1 : ℂ), 1))).ofLp.1
      (U (WithLp.toLp 2 ((t.1 : ℂ), 1))).ofLp.2
  let coeff : EuclideanSpace ℂ (Fin (d + 1)) → Fin (d + 1) → ℂ :=
    fun v ↦ Vᵀ⁻¹.mulVec (fun m ↦ v m / c m)
  have hcoeff_eq :
      ∀ v : EuclideanSpace ℂ (Fin (d + 1)), v = ∑ t : Fin (d + 1), coeff v t • e t := by
    intro v
    have hα : Vᵀ.mulVec (coeff v) = fun m ↦ v m / c m := by
      simp [coeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV_det)]
    ext m
    have hm := congrFun hα m
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply] at hm
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      e, spinCoherentVec_apply, one_pow, mul_one]
    have hcm := hc_ne m
    calc
      v m = c m * (v m / c m) := by field_simp
      _ = c m * ∑ t : Fin (d + 1), (t.1 : ℂ) ^ m.1 * coeff v t := by rw [← hm]
      _ = ∑ t : Fin (d + 1), coeff v t * (c m * (t.1 : ℂ) ^ m.1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcoeff_e : ∀ t₀ : Fin (d + 1), coeff (e t₀) = Pi.single t₀ 1 := by
    intro t₀
    have hrhs : (fun m : Fin (d + 1) ↦ e t₀ m / c m) = Vᵀ.mulVec (Pi.single t₀ 1) := by
      ext m
      have hcm := hc_ne m
      simp only [e, spinCoherentVec_apply, one_pow, mul_one, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, V, Matrix.vandermonde_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change c m * (t₀.1 : ℂ) ^ m.1 / c m = _
      field_simp
    simp only [coeff, hrhs, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV_det), Matrix.one_mulVec]
  let Lmap : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
    { toFun := fun v ↦ ∑ t : Fin (d + 1), coeff v t • f t
      map_add' := fun v w ↦ by
        have hadd : coeff (v + w) = coeff v + coeff w := by
          simp only [coeff, ← Matrix.mulVec_add]; congr 1; ext m; simp [add_div]
        simp [hadd, add_smul, Finset.sum_add_distrib]
      map_smul' := fun s v ↦ by
        have hsmul : coeff (s • v) = s • coeff v := by
          simp only [coeff, ← Matrix.mulVec_smul]; congr 1; ext m; simp [mul_div_assoc]
        simp [hsmul, Finset.smul_sum, smul_smul] }
  have hL_e : ∀ t : Fin (d + 1), Lmap (e t) = f t := fun t ↦ by
    change ∑ s : Fin (d + 1), coeff (e t) s • f s = f t
    rw [hcoeff_e t, Finset.sum_eq_single t]
    · simp
    · intro s _ hst; simp [Pi.single_eq_of_ne hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hinner_ef : ∀ t₁ t₂ : Fin (d + 1), inner ℂ (f t₁) (f t₂) = inner ℂ (e t₁) (e t₂) := by
    intro t₁ t₂
    dsimp only [e, f]
    rw [inner_spinCoherentVec, inner_spinCoherentVec,
      inner_spinHalf_ofLp (U (WithLp.toLp 2 ((t₁.1 : ℂ), 1)))
        (U (WithLp.toLp 2 ((t₂.1 : ℂ), 1))),
      U.inner_map_map,
      ← inner_spinHalf_ofLp (WithLp.toLp 2 ((t₁.1 : ℂ), 1)) (WithLp.toLp 2 ((t₂.1 : ℂ), 1))]
  have hisom :
      ∀ x y : EuclideanSpace ℂ (Fin (d + 1)), inner ℂ (Lmap x) (Lmap y) = inner ℂ x y := by
    intro x y
    conv_lhs => rw [hcoeff_eq x, hcoeff_eq y, map_sum, map_sum]
    conv_rhs => rw [hcoeff_eq x, hcoeff_eq y]
    simp only [map_smul, hL_e, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner_ef]
  have hnorm : ∀ x, ‖Lmap x‖ = ‖x‖ := fun x ↦ by
    have h1 := hisom x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖Lmap x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
    nlinarith [norm_nonneg (Lmap x), norm_nonneg x]
  let iso : EuclideanSpace ℂ (Fin (d + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
    { Lmap with norm_map' := hnorm }
  let L : EuclideanSpace ℂ (Fin (d + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
    LinearIsometryEquiv.ofSurjective iso (LinearMap.injective_iff_surjective.mp iso.injective)
  refine ⟨L, fun a b ↦ ?_⟩
  set v := spinCoherentVec d a b
  set w := spinCoherentVec d (U (WithLp.toLp 2 (a, b))).ofLp.1 (U (WithLp.toLp 2 (a, b))).ofLp.2
  apply ext_inner_left ℂ
  intro y
  have hy : y = ∑ t : Fin (d + 1), coeff (L.symm y) t • f t := by
    calc
      y = L (L.symm y) := (L.apply_symm_apply y).symm
      _ = L (∑ t, coeff (L.symm y) t • e t) := by rw [← hcoeff_eq]
      _ = ∑ t, coeff (L.symm y) t • L (e t) := by simp [map_sum, map_smul]
      _ = ∑ t, coeff (L.symm y) t • f t := by
        refine Finset.sum_congr rfl fun t _ ↦ by rw [show L (e t) = f t from hL_e t]
  rw [hy, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_smul_left, inner_smul_left]
  congr 1
  calc
    inner ℂ (f t) (L v) = inner ℂ (L (e t)) (L v) := by rw [show L (e t) = f t from hL_e t]
    _ = inner ℂ (e t) v := L.inner_map_map _ _
    _ = inner ℂ (WithLp.toLp 2 ((t.1 : ℂ), 1) : SpinHalfSpace) (WithLp.toLp 2 (a, b)) ^ d := by
      dsimp only [e, v]
      rw [inner_spinCoherentVec,
        ← inner_spinHalf_ofLp (WithLp.toLp 2 ((t.1 : ℂ), 1)) (WithLp.toLp 2 (a, b))]
    _ = inner ℂ (U (WithLp.toLp 2 ((t.1 : ℂ), 1))) (U (WithLp.toLp 2 (a, b))) ^ d := by
      rw [U.inner_map_map]
    _ = inner ℂ (f t) w := by
      dsimp only [f, w]
      rw [inner_spinCoherentVec,
        inner_spinHalf_ofLp (U (WithLp.toLp 2 ((t.1 : ℂ), 1))) (U (WithLp.toLp 2 (a, b)))]

/-- Pauli unitary `n · σ` on `SpinHalfSpace` associated with `n ∈ S²`. -/
noncomputable def pauliSpinHalfEquiv (n : Sphere3) :
    SpinHalfSpace ≃ₗᵢ[ℂ] SpinHalfSpace := by
  let a : ℂ := (n.1 2 : ℂ)
  let b : ℂ := (n.1 0 : ℂ) - I * (n.1 1 : ℂ)
  let c : ℂ := (n.1 0 : ℂ) + I * (n.1 1 : ℂ)
  have hbc : b * c = ((1 - (n.1 2) ^ 2 : ℝ) : ℂ) := by
    have h1 : (n.1 0) ^ 2 + (n.1 1) ^ 2 = 1 - (n.1 2) ^ 2 := by linarith [sphere3_norm_sq n]
    have h2 : (n.1 0 : ℂ) ^ 2 + (n.1 1 : ℂ) ^ 2 = ((1 - (n.1 2) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast h1
    dsimp only [b, c]; linear_combination h2 - (n.1 1 : ℂ) ^ 2 * I_sq
  have hstar_a : star a = a := by simp [a]
  have hstar_b : star b = c := by simp [b, c]
  have hstar_c : star c = b := by simp [b, c, sub_eq_add_neg]
  let L : SpinHalfSpace →ₗ[ℂ] SpinHalfSpace :=
    { toFun := fun v ↦ WithLp.toLp 2 (a * v.ofLp.1 + b * v.ofLp.2, c * v.ofLp.1 - a * v.ofLp.2)
      map_add' := fun u v ↦ by apply WithLp.ofLp_injective; ext <;> simp <;> ring
      map_smul' := fun s v ↦ by apply WithLp.ofLp_injective; ext <;> simp <;> ring }
  have hnorm : ∀ v : SpinHalfSpace, ‖L v‖ = ‖v‖ := by
    intro v
    have hinner : inner ℂ (L v) (L v) = inner ℂ v v := by
      rw [← inner_spinHalf_ofLp, ← inner_spinHalf_ofLp]
      change star (a * v.ofLp.1 + b * v.ofLp.2) * (a * v.ofLp.1 + b * v.ofLp.2) +
          star (c * v.ofLp.1 - a * v.ofLp.2) * (c * v.ofLp.1 - a * v.ofLp.2) =
        star v.ofLp.1 * v.ofLp.1 + star v.ofLp.2 * v.ofLp.2
      simp only [star_add, star_sub, star_mul, hstar_a, hstar_b, hstar_c]
      have ha2bc : a * a + b * c = 1 := by rw [hbc]; dsimp only [a]; push_cast; ring
      linear_combination (star v.ofLp.1 * v.ofLp.1 + star v.ofLp.2 * v.ofLp.2) * ha2bc
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hinner
    nlinarith [norm_nonneg (L v), norm_nonneg v]
  let iso : SpinHalfSpace →ₗᵢ[ℂ] SpinHalfSpace := { L with norm_map' := hnorm }
  exact LinearIsometryEquiv.ofSurjective iso
    (LinearMap.injective_iff_surjective.mp iso.injective)

/-- Householder reflection `v ↦ v - 2 (n · v) n` on `ℝ³` across the plane orthogonal to `n ∈ S²`. -/
noncomputable def householderEquiv (n : Sphere3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ v - (2 * inner ℝ n.1 v) • n.1
      map_add' := fun u v ↦ by simp [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun s v ↦ by simp [inner_smul_right, mul_left_comm, smul_sub, smul_smul] }
  have hnorm : ∀ v, ‖L v‖ = ‖v‖ := by
    intro v
    have hn : inner ℝ n.1 n.1 = 1 := by
      rw [real_inner_self_eq_norm_sq]; have h1 : ‖n.1‖ = 1 := by simp
      rw [h1, one_pow]
    have hsq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change inner ℝ (v - (2 * inner ℝ n.1 v) • n.1) (v - (2 * inner ℝ n.1 v) • n.1) = _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm v n.1, hn]
      simp only [conj_trivial]; ring
    nlinarith [norm_nonneg (L v), norm_nonneg v]
  let iso : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { L with norm_map' := hnorm }
  exact LinearIsometryEquiv.ofSurjective iso
    (LinearMap.injective_iff_surjective.mp iso.injective)

/-- Action of the Pauli unitary `pauliSpinHalfEquiv n` on `spinHalfPlus r`: it maps `|+⟩_r` up to
a unit phase to `|-⟩_{H_n(r)}`, where `H_n` is the Householder reflection `householderEquiv n`. -/
theorem pauliSpinHalfEquiv_rankOne (n r : Sphere3) :
    let r' : Sphere3 := ⟨householderEquiv n r.1, by simp⟩
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ pauliSpinHalfEquiv n (spinHalfPlus r) = φ • spinHalfMinus r' := by
  intro r'
  set U := pauliSpinHalfEquiv n
  have hU_self : ∀ v : SpinHalfSpace, U (U v) = v := by
    intro v
    set a : ℂ := (n.1 2 : ℂ)
    set b : ℂ := (n.1 0 : ℂ) - I * (n.1 1 : ℂ)
    set c : ℂ := (n.1 0 : ℂ) + I * (n.1 1 : ℂ)
    have ha2bc : a * a + b * c = 1 := by
      have h1 : (n.1 0 : ℂ) ^ 2 + (n.1 1 : ℂ) ^ 2 + (n.1 2 : ℂ) ^ 2 = 1 := by
        exact_mod_cast sphere3_norm_sq n
      dsimp only [a, b, c]; linear_combination h1 - (n.1 1 : ℂ) ^ 2 * I_sq
    apply WithLp.ofLp_injective
    change (a * (a * v.ofLp.1 + b * v.ofLp.2) + b * (c * v.ofLp.1 - a * v.ofLp.2),
      c * (a * v.ofLp.1 + b * v.ofLp.2) - a * (c * v.ofLp.1 - a * v.ofLp.2)) = v.ofLp
    ext
    · linear_combination v.ofLp.1 * ha2bc
    · linear_combination v.ofLp.2 * ha2bc
  have hmat : ∀ v : SpinHalfSpace,
      U (rankOne ℂ (spinHalfPlus r) (spinHalfPlus r) (U v)) =
        rankOne ℂ (spinHalfMinus r') (spinHalfMinus r') v := by
    have hrank : ∀ (s : Sphere3) (x : SpinHalfSpace),
        (rankOne ℂ (spinHalfPlus s) (spinHalfPlus s) x).ofLp =
          ((((1 + (s.1 2 : ℂ)) / 2)) * x.ofLp.1 +
            (((s.1 0 : ℂ) - I * (s.1 1 : ℂ)) / 2) * x.ofLp.2,
           (((s.1 0 : ℂ) + I * (s.1 1 : ℂ)) / 2) * x.ofLp.1 +
            (((1 - (s.1 2 : ℂ)) / 2)) * x.ofLp.2) := by
      intro s x
      obtain ⟨h1, h2, h12, h21⟩ := spinHalfPlus_entries_bilin s
      set u := (spinHalfPlus s).ofLp
      have h1C : star u.1 * u.1 = (1 + (s.1 2 : ℂ)) / 2 := by rw [h1]; push_cast; ring
      have h2C : star u.2 * u.2 = (1 - (s.1 2 : ℂ)) / 2 := by rw [h2]; push_cast; ring
      have hinner : inner ℂ (spinHalfPlus s) x = star u.1 * x.ofLp.1 + star u.2 * x.ofLp.2 := by
        rw [← inner_spinHalf_ofLp]
      rw [InnerProductSpace.rankOne_apply, hinner]
      change ((star u.1 * x.ofLp.1 + star u.2 * x.ofLp.2) * u.1,
        (star u.1 * x.ofLp.1 + star u.2 * x.ofLp.2) * u.2) = _
      ext
      · linear_combination x.ofLp.1 * h1C + x.ofLp.2 * h12
      · linear_combination x.ofLp.1 * h21 + x.ofLp.2 * h2C
    intro v
    apply WithLp.ofLp_injective
    set a : ℂ := (n.1 2 : ℂ)
    set b : ℂ := (n.1 0 : ℂ) - I * (n.1 1 : ℂ)
    set c : ℂ := (n.1 0 : ℂ) + I * (n.1 1 : ℂ)
    have hU_ofLp : ∀ x : SpinHalfSpace,
        (U x).ofLp = (a * x.ofLp.1 + b * x.ofLp.2, c * x.ofLp.1 - a * x.ofLp.2) := fun _ ↦ rfl
    rw [hU_ofLp, hrank r, hU_ofLp, spinHalfMinus_def, hrank (-r')]
    have hr' : r'.1 = r.1 - (2 * inner ℝ n.1 r.1) • n.1 := rfl
    have hnr : inner ℝ n.1 r.1 = n.1 0 * r.1 0 + n.1 1 * r.1 1 + n.1 2 * r.1 2 :=
      sphere3_inner_eq n r
    have hnsqC : (n.1 0 : ℂ) ^ 2 + (n.1 1 : ℂ) ^ 2 + (n.1 2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast sphere3_norm_sq n
    have hr'0 : (-r').1 0 = -(r.1 0 - 2 * inner ℝ n.1 r.1 * n.1 0) := by
      change -(r'.1 0) = _; rw [hr']; simp
    have hr'1 : (-r').1 1 = -(r.1 1 - 2 * inner ℝ n.1 r.1 * n.1 1) := by
      change -(r'.1 1) = _; rw [hr']; simp
    have hr'2 : (-r').1 2 = -(r.1 2 - 2 * inner ℝ n.1 r.1 * n.1 2) := by
      change -(r'.1 2) = _; rw [hr']; simp
    have hI2 : I ^ 2 = -1 := I_sq
    ext <;> dsimp only [a, b, c] <;> rw [hr'0, hr'1, hr'2, hnr] <;> push_cast
    · linear_combination
        (v.ofLp.1 * ((1 - (r.1 2 : ℂ)) / 2) +
          v.ofLp.2 * (-((r.1 0 : ℂ) - I * (r.1 1 : ℂ)) / 2)) * hnsqC +
        (v.ofLp.1 * (-(1 - (r.1 2 : ℂ)) / 2 * (n.1 1 : ℂ) ^ 2 -
            (n.1 2 : ℂ) * (n.1 1 : ℂ) * (r.1 1 : ℂ)) +
          v.ofLp.2 * (-(n.1 0 : ℂ) * (n.1 1 : ℂ) * (r.1 1 : ℂ) +
            1 / 2 * (n.1 1 : ℂ) ^ 2 * ((r.1 0 : ℂ) + I * (r.1 1 : ℂ)))) * hI2
    · linear_combination
        (v.ofLp.1 * (-((r.1 0 : ℂ) + I * (r.1 1 : ℂ)) / 2) +
          v.ofLp.2 * ((1 + (r.1 2 : ℂ)) / 2)) * hnsqC +
        (v.ofLp.1 * (-(n.1 0 : ℂ) * (n.1 1 : ℂ) * (r.1 1 : ℂ) +
            1 / 2 * (n.1 1 : ℂ) ^ 2 * ((r.1 0 : ℂ) - I * (r.1 1 : ℂ))) +
          v.ofLp.2 * (-(1 + (r.1 2 : ℂ)) / 2 * (n.1 1 : ℂ) ^ 2 +
            (n.1 2 : ℂ) * (n.1 1 : ℂ) * (r.1 1 : ℂ))) * hI2
  have heq := hmat (U (spinHalfPlus r))
  have hself : inner ℂ (spinHalfPlus r) (spinHalfPlus r) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_spinHalfPlus]; norm_num
  rw [hU_self, InnerProductSpace.rankOne_apply, hself, one_smul,
    InnerProductSpace.rankOne_apply] at heq
  refine ⟨inner ℂ (spinHalfMinus r') (U (spinHalfPlus r)), ?_, heq⟩
  have hnorm := congrArg norm heq
  rw [U.norm_map, norm_spinHalfPlus, norm_smul, norm_spinHalfMinus, mul_one] at hnorm
  exact hnorm.symm

/-- Cartan–Dieudonné factorization on `ℝ³`: every orthogonal transformation is a finite product
of Householder reflections `householderEquiv n` (`n ∈ S²`). -/
theorem isHouseholderGenerated_all
    (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ l : List Sphere3, O = (l.map householderEquiv).prod := by
  have hnorm_single : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 := fun i ↦ by
    have h1 : ‖(EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have h0 : (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 := by
          rw [PiLp.ofLp_single, Pi.single_eq_of_ne hji]
        rw [h0]; simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  have hdesc : ∀ m : ℕ, m ≤ 3 →
      ∀ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        (∀ i : Fin 3, i.1 < 3 - m → T (EuclideanSpace.single i 1) = EuclideanSpace.single i 1) →
        ∃ l : List Sphere3, T = (l.map householderEquiv).prod := by
    intro m
    induction m with
    | zero =>
      intro _ T hT
      refine ⟨[], ?_⟩
      ext v i
      have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply]
      have hTv : T v = v := by
        conv_lhs => rw [hv, map_sum]
        conv_rhs => rw [hv]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hT j (by omega)]
      simp [hTv]
    | succ m ih =>
      intro hm T hT
      let i₀ : Fin 3 := ⟨3 - (m + 1), by omega⟩
      let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i₀ 1
      by_cases hfix : T e = e
      · refine ih (by omega) T fun j hj ↦ ?_
        by_cases hlt : j.1 < 3 - (m + 1)
        · exact hT j hlt
        · rw [show j = i₀ by ext; dsimp [i₀]; omega]; exact hfix
      · let d := T e - e
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hfix
        have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        let n : Sphere3 := ⟨‖d‖⁻¹ • d, by
          simp [norm_smul, inv_mul_cancel₀ hd_pos.ne']⟩
        have hHn_self : ∀ v, householderEquiv n (householderEquiv n v) = v := by
          intro v
          have hn : inner ℝ n.1 n.1 = 1 := by
            rw [real_inner_self_eq_norm_sq]; have h1 : ‖n.1‖ = 1 := by simp
            rw [h1, one_pow]
          change (v - (2 * inner ℝ n.1 v) • n.1) -
            (2 * inner ℝ n.1 (v - (2 * inner ℝ n.1 v) • n.1)) • n.1 = v
          rw [inner_sub_right, inner_smul_right, hn]
          have hcoeff : 2 * inner ℝ n.1 v + 2 * (inner ℝ n.1 v - 2 * inner ℝ n.1 v * 1) = 0 := by
            ring
          rw [sub_sub, ← add_smul, hcoeff, zero_smul, sub_zero]
        have hHn_Te : householderEquiv n (T e) = e := by
          have hTe_norm : ‖T e‖ = 1 := by rw [T.norm_map, hnorm_single]
          have he_norm : ‖e‖ = 1 := hnorm_single i₀
          have hinner_d : 2 * inner ℝ d (T e) = ‖d‖ ^ 2 := by
            have h1 := norm_sub_sq_real (T e) e
            rw [hTe_norm, he_norm] at h1
            have h2 : inner ℝ (T e - e) (T e) = 1 ^ 2 - inner ℝ (T e) e := by
              rw [inner_sub_left, real_inner_self_eq_norm_sq, hTe_norm, real_inner_comm e (T e)]
            change 2 * inner ℝ (T e - e) (T e) = ‖T e - e‖ ^ 2
            linarith
          change T e - (2 * inner ℝ (‖d‖⁻¹ • d) (T e)) • (‖d‖⁻¹ • d) = e
          rw [inner_smul_left, conj_trivial, smul_smul]
          have hcoeff : 2 * (‖d‖⁻¹ * inner ℝ d (T e)) * ‖d‖⁻¹ = 1 := by
            field_simp [hd_pos.ne']; linarith
          rw [hcoeff, one_smul]; dsimp only [d]; abel
        have hHn_prev : ∀ j : Fin 3, j.1 < 3 - (m + 1) →
            householderEquiv n (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
          intro j hj
          have hinner0 : inner ℝ d (EuclideanSpace.single j 1) = 0 := by
            dsimp only [d]
            rw [inner_sub_left]
            have hTj : T (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := hT j hj
            have hiso : inner ℝ (T e) (EuclideanSpace.single j 1) =
                inner ℝ e (EuclideanSpace.single j 1) := by
              conv_lhs => rw [← hTj]
              exact T.inner_map_map e (EuclideanSpace.single j 1)
            linarith
          change EuclideanSpace.single j 1 -
            (2 * inner ℝ (‖d‖⁻¹ • d) (EuclideanSpace.single j 1)) • (‖d‖⁻¹ • d) = _
          rw [inner_smul_left, conj_trivial, hinner0, mul_zero, mul_zero, zero_smul, sub_zero]
        let T' := T.trans (householderEquiv n)
        obtain ⟨l, hl⟩ := ih (by omega) T' fun j hj ↦ by
          dsimp only [T', LinearIsometryEquiv.trans_apply]
          by_cases hlt : j.1 < 3 - (m + 1)
          · rw [hT j hlt, hHn_prev j hlt]
          · rw [show j = i₀ by ext; dsimp [i₀]; omega]; exact hHn_Te
        refine ⟨n :: l, ?_⟩
        apply LinearIsometryEquiv.ext
        intro v
        have h1 : T v = householderEquiv n (T' v) := (hHn_self (T v)).symm
        rw [h1, hl]
        rfl
  exact hdesc 3 le_rfl O fun i hi ↦ absurd hi (by omega)

end Papers.arxiv_2206_15292
