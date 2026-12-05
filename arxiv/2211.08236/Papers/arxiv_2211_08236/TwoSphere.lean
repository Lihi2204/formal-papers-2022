module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Papers.arxiv_2211_08236.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Coordinates, Chord Length, and Spectral Series on the 2-Sphere

Formalizes Eqs. (13)–(20) of Curtright and Alshal, *Newtonian Gravity on an N-Sphere*
(`arXiv:2211.08236v1`, Section "The Simplicity of $N=2$", lines 282–364) under standard Lean
axioms:

1. **Spherical coordinates and chord length** (Eq. (15)): unit direction vector
   `r̂(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)` and sphere point `r⃗(R, θ, φ) = R • r̂(θ, φ)`,
   inner product `r̂ · ŝ = cos Θ`, and Euclidean chord distance `‖r⃗ - s⃗‖ = R √(2(1 - r̂ · ŝ))`.
2. **Helmholtz and Laplacian spectral mode sums** (Eqs. (13)–(14), (16)–(17)): spherical harmonic
   addition theorem sum `∑_{m=-l}^l Y_{lm}(r̂) Y_{lm}^*(ŝ) = ((2l+1)/(4π)) P_l(r̂ · ŝ)` and the
   Abel limit `lim_{r → 1⁻} ∑_{l=1}^∞ ((2l+1)/(4π)) r^l P_l(x) / (-l(l+1)/R²)
   = (R²/(4π)) (ln(1 - x) + 1 - ln 2)`.
3. **Closed-form 2-sphere Laplacian Green function, zero total charge, and potential energy**
   (Eqs. (18)–(20)): `G_Laplace(r⃗, s⃗) = (R²/(4π)) ln(1 - r̂ · ŝ)`, comparison with
   `R² * nsphereGreen R 2`, radial Laplacian `∇² G_Laplace = -1/(4π)` away from the poles,
   vanishing total charge `1 + ∫_{S₂} (-1/(4π)) d²r = 0`, and two-body potential energy
   `V(r₁, r₂) = (G / R) m₁ m₂ ln(1 - r̂₁ · r̂₂)`.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Eqs. (13)–(15) & chord length (lines 284–309): `unitVecS2`, `unitVecS2_def`, `sphereVecS2`,
    `sphereVecS2_def`, `norm_unitVecS2`, `norm_sphereVecS2`, `inner_unitVecS2_eq`,
    `inner_unitVecS2_eq_sphericalCos`, `dist_sphereVecS2_eq_chord`, `helmholtzModeSumS2_eq`,
    `helmholtzGreenMode_eq`.
  - Eqs. (16)–(20) (lines 313–364): `tendsto_laplaceGreenModeSumS2`,
    `tendsto_laplaceGreenSphericalHarmonicSumS2`, `greenLaplaceS2`, `greenLaplaceS2_def`,
    `greenLaplaceS2_eq_nsphereGreen`, `nsphereRadialLaplacian_greenLaplaceRadialS2`,
    `totalCharge_greenLaplaceRadialS2`, `gravitationalPotentialEnergyS2`,
    `gravitationalPotentialEnergyS2_def`.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2211_08236

/-! ### Spherical Coordinates, Chord Length, and Spectral Series on S₂(R) -/

/-- Unit direction vector on `S₂ ⊂ ℝ³` with polar angle `θ` and azimuthal angle `φ`:
`r̂(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
@[expose] def unitVecS2 (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional unfolding of `unitVecS2`. -/
theorem unitVecS2_def (θ φ : ℝ) :
    unitVecS2 θ φ =
      WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := rfl

/-- Point on the 2-sphere of radius `R` at polar angle `θ` and azimuthal angle `φ`:
`r⃗(R, θ, φ) = R • r̂(θ, φ)`. -/
@[expose] def sphereVecS2 (R θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  R • unitVecS2 θ φ

/-- Definitional unfolding of `sphereVecS2`. -/
theorem sphereVecS2_def (R θ φ : ℝ) : sphereVecS2 R θ φ = R • unitVecS2 θ φ := rfl

/-- Every spherical direction vector `unitVecS2 θ φ` has unit Euclidean norm. -/
theorem norm_unitVecS2 (θ φ : ℝ) : ‖unitVecS2 θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, unitVecS2_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Real.norm_eq_abs, sq_abs]
  have hsq : (Real.sin θ * Real.cos φ) ^ 2 +
      (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2 = 1 := by
    calc
      (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
          = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsq, Real.sqrt_one]

/-- Euclidean norm of `sphereVecS2 R θ φ` for `0 ≤ R`. -/
theorem norm_sphereVecS2 {R : ℝ} (hR : 0 ≤ R) (θ φ : ℝ) : ‖sphereVecS2 R θ φ‖ = R := by
  rw [sphereVecS2_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, norm_unitVecS2, mul_one]

/-- Eq. (15): inner product of two spherical unit vectors in polar/azimuthal coordinates:
`r̂(θ, φ) · ŝ(ϑ, varphi)
  = cos θ cos ϑ + sin θ cos φ sin ϑ cos varphi + sin θ sin φ sin ϑ sin varphi`. -/
theorem inner_unitVecS2_eq (θ φ ϑ varphi : ℝ) :
    inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi) =
      Real.cos θ * Real.cos ϑ + Real.sin θ * Real.cos φ * Real.sin ϑ * Real.cos varphi +
        Real.sin θ * Real.sin φ * Real.sin ϑ * Real.sin varphi := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, unitVecS2_def, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Bridge between `inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)` and
`SphericalHarmonic.sphericalCos φ θ varphi ϑ` (note azimuthal-first convention in
`SphericalHarmonic`). -/
theorem inner_unitVecS2_eq_sphericalCos (θ φ ϑ varphi : ℝ) :
    inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi) =
      SphericalHarmonic.sphericalCos φ θ varphi ϑ := by
  rw [inner_unitVecS2_eq, SphericalHarmonic.sphericalCos_def, Real.cos_sub]
  ring

/-- Chord length between two points on `S₂(R)` (`0 ≤ R`):
`‖r⃗ - s⃗‖ = R √(2 (1 - r̂ · ŝ))`. -/
theorem dist_sphereVecS2_eq_chord {R : ℝ} (hR : 0 ≤ R) (θ φ ϑ varphi : ℝ) :
    dist (sphereVecS2 R θ φ) (sphereVecS2 R ϑ varphi) =
      R * Real.sqrt (2 * (1 - inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi))) := by
  rw [dist_eq_norm, sphereVecS2_def, sphereVecS2_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hR]
  congr 1
  have hnorm : ‖unitVecS2 θ φ - unitVecS2 ϑ varphi‖ ^ 2 =
      2 * (1 - inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)) := by
    rw [norm_sub_sq_real, norm_unitVecS2, norm_unitVecS2]
    ring
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]

/-- Eq. (14) mode sum: for every `l : ℕ`, polar angles `θ, ϑ ∈ [0, π]`, and azimuthal angles
`φ, varphi : ℝ`,
`∑_{m=-l}^l Y_{lm}(r̂) Y_{lm}^*(ŝ) = ((2l + 1) / (4π)) P_l(r̂ · ŝ)`. -/
theorem helmholtzModeSumS2_eq (l : ℕ) {θ ϑ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Icc (0 : ℝ) Real.pi) (φ varphi : ℝ) :
    (∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      SphericalHarmonic.sphericalHarmonic l m φ θ *
        star (SphericalHarmonic.sphericalHarmonic l m varphi ϑ)) =
      (((2 * (l : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) *
        (((Polynomial.legendre l).eval
          (inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)) : ℝ) : ℂ) := by
  rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.legendre_sphericalCos l φ varphi hθ hϑ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2l : (2 * (l : ℂ) + 1) ≠ 0 := by
    have : ((2 * (l : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simpa using this
  push_cast
  calc
    (∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      SphericalHarmonic.sphericalHarmonic l m φ θ *
        star (SphericalHarmonic.sphericalHarmonic l m varphi ϑ))
        = ((2 * (l : ℂ) + 1) / (4 * (Real.pi : ℂ))) *
            ((4 * (Real.pi : ℂ) / (2 * (l : ℂ) + 1)) *
              ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
                SphericalHarmonic.sphericalHarmonic l m φ θ *
                  star (SphericalHarmonic.sphericalHarmonic l m varphi ϑ)) := by
          field_simp [hpi, h2l]

/-- Eq. (13) single-mode Helmholtz Green function identity for every `l : ℕ`:
`∑_{m=-l}^l Y_{lm}(r̂) Y_{lm}^*(ŝ) / (k² - l(l+1)/R²)
  = ((2l+1)/(4π)) P_l(r̂·ŝ) / (k² - l(l+1)/R²)`. -/
theorem helmholtzGreenMode_eq (l : ℕ) (k R : ℝ) {θ ϑ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Icc (0 : ℝ) Real.pi) (φ varphi : ℝ) :
    (∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      SphericalHarmonic.sphericalHarmonic l m φ θ *
        star (SphericalHarmonic.sphericalHarmonic l m varphi ϑ) /
        ((k ^ 2 - (l : ℝ) * ((l : ℝ) + 1) / R ^ 2 : ℝ) : ℂ)) =
      (((2 * (l : ℝ) + 1) / (4 * Real.pi) : ℝ) : ℂ) *
        (((Polynomial.legendre l).eval
          (inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)) : ℝ) : ℂ) /
        ((k ^ 2 - (l : ℝ) * ((l : ℝ) + 1) / R ^ 2 : ℝ) : ℂ) := by
  rw [← Finset.sum_div, helmholtzModeSumS2_eq l hθ hϑ φ varphi]

private lemma quad_legendre_pos {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Ico (-1 : ℝ) 1) :
    0 < 1 - 2 * t * x + t ^ 2 := by
  by_cases hx0 : x = -1
  · subst hx0
    have h1 : 0 < 1 + t := by linarith [ht.1]
    nlinarith [sq_pos_of_pos h1]
  · have hx_gt : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx_sq : x ^ 2 < 1 := by nlinarith [hx.2]
    nlinarith [sq_nonneg (t - x)]

private lemma one_sub_mul_add_sqrt_pos {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ico (-1 : ℝ) 1) :
    0 < 1 - t * x + Real.sqrt (1 - 2 * t * x + t ^ 2) := by
  have hq := quad_legendre_pos ht hx
  have hsq : 0 < Real.sqrt (1 - 2 * t * x + t ^ 2) := Real.sqrt_pos.mpr hq
  have htx : |t * x| < 1 := by
    rw [abs_mul]
    have ht_abs : |t| < 1 := abs_lt.mpr ht
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2.le⟩
    nlinarith [abs_nonneg t, abs_nonneg x]
  linarith [(abs_lt.mp htx).2]

private lemma sub_add_sqrt_pos {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Ico (-1 : ℝ) 1) :
    0 < t - x + Real.sqrt (1 - 2 * t * x + t ^ 2) := by
  have hq := quad_legendre_pos ht hx
  have hsq : 0 < Real.sqrt (1 - 2 * t * x + t ^ 2) := Real.sqrt_pos.mpr hq
  by_cases htx : 0 ≤ t - x
  · linarith
  · push Not at htx
    have hlt : (t - x) ^ 2 < 1 - 2 * t * x + t ^ 2 := by
      have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2, ht.1]
      nlinarith
    have habs : |t - x| < Real.sqrt (1 - 2 * t * x + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    linarith [neg_abs_le (t - x)]

private lemma hasDerivAt_quad_legendre_sqrt {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ico (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 2 * s * x + s ^ 2))
      ((t - x) / Real.sqrt (1 - 2 * t * x + t ^ 2)) t := by
  have hq := quad_legendre_pos ht hx
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * x + s ^ 2) (2 * (t - x)) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id t).const_mul 2).mul_const x)).add ((hasDerivAt_id t).fun_pow 2)
    refine h1.congr_deriv ?_
    simp
    ring
  refine (hd.sqrt hq.ne').congr_deriv ?_
  have hsq : Real.sqrt (1 - 2 * t * x + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hsq]

private lemma legendre_sum_one_div_eq {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ico (-1 : ℝ) 1) :
    (∑' l : ℕ, if l = 0 then (0 : ℝ) else r ^ l * (Polynomial.legendre l).eval x / (l : ℝ)) =
      -Real.log (1 - r * x + Real.sqrt (1 - 2 * r * x + r ^ 2)) + Real.log 2 := by
  have hx_icc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  let P (l : ℕ) : ℝ := (Polynomial.legendre l).eval x
  let f (l : ℕ) (s : ℝ) : ℝ := if l = 0 then 0 else s ^ l * P l / (l : ℝ)
  let S (s : ℝ) : ℝ := ∑' l : ℕ, f l s
  let F (s : ℝ) : ℝ := -Real.log (1 - s * x + Real.sqrt (1 - 2 * s * x + s ^ 2)) + Real.log 2
  set ρ : ℝ := (r + 1) / 2
  have hρ_def : ρ = (r + 1) / 2 := rfl
  have hρ0 : 0 < ρ := by linarith [hr.1]
  have hrρ : r < ρ := by linarith [hr.2]
  have hρ1 : ρ < 1 := by linarith [hr.2]
  have hsum_ρ : Summable fun l : ℕ ↦ ρ⁻¹ * ‖ρ ^ l * P l‖ :=
    ((Polynomial.summable_pow_mul_legendre (r := ρ) (by rwa [abs_of_pos hρ0]) hx_icc).norm.mul_left
      ρ⁻¹)
  have hS_deriv : ∀ s ∈ Ioo (-ρ) ρ,
      HasDerivAt S (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ (l - 1) * P l) s := by
    intro s hs
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-ρ) ρ) (g := f)
      (g' := fun l (u : ℝ) ↦ if l = 0 then (0 : ℝ) else u ^ (l - 1) * P l)
      (u := fun l : ℕ ↦ ρ⁻¹ * ‖ρ ^ l * P l‖) (y₀ := (0 : ℝ))
      hsum_ρ isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨neg_lt_zero.mpr hρ0, hρ0⟩ ?_ hs
    · intro l u _
      rcases l with _ | k
      · simpa [f] using hasDerivAt_const u (0 : ℝ)
      · have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hd : HasDerivAt (fun v : ℝ ↦ v ^ (k + 1) * P (k + 1) / ((k + 1 : ℕ) : ℝ))
            ((((k + 1 : ℕ) : ℝ) * u ^ k * P (k + 1)) / ((k + 1 : ℕ) : ℝ)) u := by
          simpa [Nat.add_sub_cancel] using
            (((hasDerivAt_id u).fun_pow (k + 1)).mul_const (P (k + 1))).div_const
              ((k + 1 : ℕ) : ℝ)
        convert hd using 1
        · ext v; simp [f]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          field_simp [hk_ne]
    · intro l u hu
      rcases l with _ | k
      · simp only [↓reduceIte, norm_zero]; positivity
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
          abs_pow]
        have hu_le : |u| ≤ ρ := (abs_lt.mpr hu).le
        have hpow_le : |u| ^ k ≤ ρ ^ k := pow_le_pow_left₀ (abs_nonneg u) hu_le k
        calc
          |u| ^ k * |P (k + 1)| ≤ ρ ^ k * |P (k + 1)| :=
            mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ = ρ⁻¹ * (ρ ^ (k + 1) * |P (k + 1)|) := by
            rw [pow_succ]; field_simp [hρ0.ne']
          _ = ρ⁻¹ * (|ρ| ^ (k + 1) * |P (k + 1)|) := by rw [abs_of_pos hρ0]
    · convert summable_zero (α := ℝ) (β := ℕ) using 1
      ext l
      by_cases hl : l = 0 <;> simp [f, hl]
  have hS0 : S 0 = 0 := by
    have h0 : (fun l : ℕ ↦ f l 0) = fun _ ↦ (0 : ℝ) := by
      ext l; by_cases hl : l = 0 <;> simp [f, hl]
    simp [S, h0]
  have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
  have hdiff_deriv : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun v ↦ S v - F v) 0 s := by
    intro s hs
    have hs11 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1, hρ1], by linarith [hs.2, hρ1]⟩
    have habs : |s| < 1 := abs_lt.mpr hs11
    have hq_pos := quad_legendre_pos hs11 hx
    have hu_pos := one_sub_mul_add_sqrt_pos hs11 hx
    have hw_ne : Real.sqrt (1 - 2 * s * x + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hsum1 : Summable fun l : ℕ ↦ if l = 0 then (0 : ℝ) else s ^ (l - 1) * P l := by
      refine Summable.of_norm_bounded hsum_ρ fun l ↦ ?_
      rcases l with _ | k
      · simp only [↓reduceIte, norm_zero]; positivity
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
          abs_pow]
        have hs_le : |s| ≤ ρ := (abs_lt.mpr hs).le
        have hpow_le : |s| ^ k ≤ ρ ^ k := pow_le_pow_left₀ (abs_nonneg s) hs_le k
        calc
          |s| ^ k * |P (k + 1)| ≤ ρ ^ k * |P (k + 1)| :=
            mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ = ρ⁻¹ * (ρ ^ (k + 1) * |P (k + 1)|) := by
            rw [pow_succ]; field_simp [hρ0.ne']
          _ = ρ⁻¹ * (|ρ| ^ (k + 1) * |P (k + 1)|) := by rw [abs_of_pos hρ0]
    have hsumm := Polynomial.summable_pow_mul_legendre habs hx_icc
    have hsumm_ite : Summable fun l : ℕ ↦ if l = 0 then (0 : ℝ) else s ^ l * P l := by
      refine Summable.of_norm_bounded hsumm.norm fun l ↦ ?_
      dsimp only [P]
      split_ifs with hl
      · rw [norm_zero]
        exact norm_nonneg _
      · exact le_rfl
    have hshift : (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ l * P l) =
        ∑' b : ℕ, s ^ (b + 1) * P (b + 1) := by
      rw [hsumm_ite.tsum_eq_zero_add]
      simp
    have hgen := Polynomial.tsum_pow_mul_legendre habs hx_icc
    rw [hsumm.tsum_eq_zero_add] at hgen
    simp only [pow_zero, Polynomial.legendre_zero, Polynomial.eval_one, mul_one] at hgen
    have hmul_s : s * (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ (l - 1) * P l) =
        (Real.sqrt (1 - 2 * s * x + s ^ 2))⁻¹ - 1 := by
      rw [← hsum1.tsum_mul_left]
      have hcongr : (fun l : ℕ ↦ s * (if l = 0 then (0 : ℝ) else s ^ (l - 1) * P l)) =
          fun l : ℕ ↦ if l = 0 then (0 : ℝ) else s ^ l * P l := by
        ext l
        rcases l with _ | k
        · simp
        · simp [pow_succ]; ring
      rw [hcongr, hshift]
      linarith
    have hF_deriv : HasDerivAt F
        (-((-x + (s - x) / Real.sqrt (1 - 2 * s * x + s ^ 2)) /
          (1 - s * x + Real.sqrt (1 - 2 * s * x + s ^ 2)))) s := by
      have hu : HasDerivAt (fun v : ℝ ↦ 1 - v * x + Real.sqrt (1 - 2 * v * x + v ^ 2))
          (-x + (s - x) / Real.sqrt (1 - 2 * s * x + s ^ 2)) s := by
        have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v * x) (-x) s := by
          simpa using ((hasDerivAt_id s).mul_const x).const_sub (1 : ℝ)
        exact hlin.add (hasDerivAt_quad_legendre_sqrt hs11 hx)
      simpa [F] using ((hu.log hu_pos.ne').neg).add_const (Real.log 2)
    refine ((hS_deriv s hs).sub hF_deriv).congr_deriv ?_
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_sub, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      have htsum0 : (∑' l : ℕ, if l = 0 then (0 : ℝ) else (0 : ℝ) ^ (l - 1) * P l) = P 1 := by
        rw [hsum1.tsum_eq_zero_add]
        simp only [↓reduceIte, Nat.add_sub_cancel, zero_add]
        have hsum1_shift : Summable fun b : ℕ ↦
            if b + 1 = 0 then (0 : ℝ) else (0 : ℝ) ^ b * P (b + 1) := by
          simpa [Nat.add_sub_cancel] using (summable_nat_add_iff 1).mpr hsum1
        rw [hsum1_shift.tsum_eq_zero_add]
        simp
      have hP1 : P 1 = x := by simp [P]
      rw [htsum0, hP1]
      norm_num
    · have hS'_val : (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ (l - 1) * P l) =
          ((Real.sqrt (1 - 2 * s * x + s ^ 2))⁻¹ - 1) / s := by
        rw [eq_div_iff hs0, mul_comm]
        exact hmul_s
      rw [hS'_val]
      set w := Real.sqrt (1 - 2 * s * x + s ^ 2)
      have hw_sq : w ^ 2 = 1 - 2 * s * x + s ^ 2 := Real.sq_sqrt hq_pos.le
      field_simp [hs0, hw_ne, hu_pos.ne']
      nlinarith
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hdiff_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hdiff_deriv s hs).deriv)
    (⟨neg_lt_zero.mpr hρ0, hρ0⟩ : (0 : ℝ) ∈ Ioo (-ρ) ρ)
    (⟨by linarith [hr.1, hρ0], hrρ⟩ : r ∈ Ioo (-ρ) ρ)
  have heq : S 0 - F 0 = S r - F r := hconst
  linarith

private lemma legendre_sum_succ_div_eq {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ico (-1 : ℝ) 1) :
    (∑' l : ℕ, if l = 0 then (0 : ℝ) else
      r ^ (l + 1) * (Polynomial.legendre l).eval x / ((l : ℝ) + 1)) =
      Real.log (r - x + Real.sqrt (1 - 2 * r * x + r ^ 2)) - Real.log (1 - x) - r := by
  have hx_icc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  let P (l : ℕ) : ℝ := (Polynomial.legendre l).eval x
  let f (l : ℕ) (s : ℝ) : ℝ := if l = 0 then 0 else s ^ (l + 1) * P l / ((l : ℝ) + 1)
  let T (s : ℝ) : ℝ := ∑' l : ℕ, f l s
  let F (s : ℝ) : ℝ :=
    Real.log (s - x + Real.sqrt (1 - 2 * s * x + s ^ 2)) - Real.log (1 - x) - s
  set ρ : ℝ := (r + 1) / 2
  have hρ_def : ρ = (r + 1) / 2 := rfl
  have hρ0 : 0 < ρ := by linarith [hr.1]
  have hrρ : r < ρ := by linarith [hr.2]
  have hρ1 : ρ < 1 := by linarith [hr.2]
  have hsum_ρ : Summable fun l : ℕ ↦ ‖ρ ^ l * P l‖ :=
    (Polynomial.summable_pow_mul_legendre (r := ρ) (by rwa [abs_of_pos hρ0]) hx_icc).norm
  have hT_deriv : ∀ s ∈ Ioo (-ρ) ρ,
      HasDerivAt T (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ l * P l) s := by
    intro s hs
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-ρ) ρ) (g := f)
      (g' := fun l (u : ℝ) ↦ if l = 0 then (0 : ℝ) else u ^ l * P l)
      (u := fun l : ℕ ↦ ‖ρ ^ l * P l‖) (y₀ := (0 : ℝ))
      hsum_ρ isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨neg_lt_zero.mpr hρ0, hρ0⟩ ?_ hs
    · intro l u _
      rcases l with _ | k
      · simpa [f] using hasDerivAt_const u (0 : ℝ)
      · have hk_ne : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have hd : HasDerivAt
            (fun v : ℝ ↦ v ^ (k + 1 + 1) * P (k + 1) / (((k + 1 : ℕ) : ℝ) + 1))
            ((((k + 1 + 1 : ℕ) : ℝ) * u ^ (k + 1) * P (k + 1)) / (((k + 1 : ℕ) : ℝ) + 1)) u := by
          simpa [Nat.add_sub_cancel] using
            (((hasDerivAt_id u).fun_pow (k + 1 + 1)).mul_const (P (k + 1))).div_const
              (((k + 1 : ℕ) : ℝ) + 1)
        convert hd using 1
        · ext v; simp [f]
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          field_simp [hk_ne]
    · intro l u hu
      rcases l with _ | k
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow]
        have hu_le : |u| ≤ ρ := (abs_lt.mpr hu).le
        calc
          |u| ^ (k + 1) * |P (k + 1)| ≤ ρ ^ (k + 1) * |P (k + 1)| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu_le (k + 1))
              (abs_nonneg _)
          _ = |ρ| ^ (k + 1) * |P (k + 1)| := by rw [abs_of_pos hρ0]
    · convert summable_zero (α := ℝ) (β := ℕ) using 1
      ext l
      by_cases hl : l = 0 <;> simp [f, hl]
  have hT0 : T 0 = 0 := by
    have h0 : (fun l : ℕ ↦ f l 0) = fun _ ↦ (0 : ℝ) := by
      ext l; by_cases hl : l = 0 <;> simp [f, hl]
    simp [T, h0]
  have hF0 : F 0 = 0 := by
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    simp [F, sub_eq_add_neg, add_comm]
  have hdiff_deriv : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt (fun v ↦ T v - F v) 0 s := by
    intro s hs
    have hs11 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1, hρ1], by linarith [hs.2, hρ1]⟩
    have habs : |s| < 1 := abs_lt.mpr hs11
    have hq_pos := quad_legendre_pos hs11 hx
    have hv_pos := sub_add_sqrt_pos hs11 hx
    have hw_ne : Real.sqrt (1 - 2 * s * x + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hsumm := Polynomial.summable_pow_mul_legendre habs hx_icc
    have hsumm_ite : Summable fun l : ℕ ↦ if l = 0 then (0 : ℝ) else s ^ l * P l := by
      refine Summable.of_norm_bounded hsumm.norm fun l ↦ ?_
      dsimp only [P]
      split_ifs with hl
      · rw [norm_zero]
        exact norm_nonneg _
      · exact le_rfl
    have hshift : (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ l * P l) =
        ∑' b : ℕ, s ^ (b + 1) * P (b + 1) := by
      rw [hsumm_ite.tsum_eq_zero_add]
      simp
    have hgen := Polynomial.tsum_pow_mul_legendre habs hx_icc
    rw [hsumm.tsum_eq_zero_add] at hgen
    simp only [pow_zero, Polynomial.legendre_zero, Polynomial.eval_one, mul_one] at hgen
    have hT'_val : (∑' l : ℕ, if l = 0 then (0 : ℝ) else s ^ l * P l) =
        (Real.sqrt (1 - 2 * s * x + s ^ 2))⁻¹ - 1 := by
      rw [hshift]
      linarith
    have hF_deriv : HasDerivAt F
        ((1 + (s - x) / Real.sqrt (1 - 2 * s * x + s ^ 2)) /
          (s - x + Real.sqrt (1 - 2 * s * x + s ^ 2)) - 1) s := by
      have hv : HasDerivAt (fun v : ℝ ↦ v - x + Real.sqrt (1 - 2 * v * x + v ^ 2))
          (1 + (s - x) / Real.sqrt (1 - 2 * s * x + s ^ 2)) s :=
        ((hasDerivAt_id s).sub_const x).add (hasDerivAt_quad_legendre_sqrt hs11 hx)
      exact ((hv.log hv_pos.ne').sub_const (Real.log (1 - x))).sub (hasDerivAt_id s)
    refine ((hT_deriv s hs).sub hF_deriv).congr_deriv ?_
    rw [hT'_val]
    set w := Real.sqrt (1 - 2 * s * x + s ^ 2)
    field_simp [hw_ne, hv_pos.ne']
    ring
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hdiff_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hdiff_deriv s hs).deriv)
    (⟨neg_lt_zero.mpr hρ0, hρ0⟩ : (0 : ℝ) ∈ Ioo (-ρ) ρ)
    (⟨by linarith [hr.1, hρ0], hrρ⟩ : r ∈ Ioo (-ρ) ρ)
  have heq : T 0 - F 0 = T r - F r := hconst
  linarith

/-- Eq. (17) Abel limit of the `l ≥ 1` Laplacian Green function spectral series on `S₂(R)`:
for `x ∈ [-1, 1)` and `R : ℝ`,
`lim_{r → 1⁻} ∑_{l=1}^∞ ((2l + 1) / (4π)) r^l P_l(x) / (-l(l + 1) / R²)
  = (R² / (4π)) (ln(1 - x) + 1 - ln 2)`. -/
theorem tendsto_laplaceGreenModeSumS2 (R : ℝ) {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) :
    Tendsto
      (fun r : ℝ ↦ ∑' l : ℕ,
        if l = 0 then (0 : ℝ)
        else ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
          (r ^ l * (Polynomial.legendre l).eval x / (-((l : ℝ) * ((l : ℝ) + 1) / R ^ 2))))
      (𝓝[<] 1)
      (𝓝 ((R ^ 2 / (4 * Real.pi)) * (Real.log (1 - x) + 1 - Real.log 2))) := by
  by_cases hR : R = 0
  · subst hR
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, neg_zero,
      mul_zero, ite_self, tsum_zero, zero_div]
    rw [zero_mul]
    exact tendsto_const_nhds
  · have hx_icc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    let P (l : ℕ) : ℝ := (Polynomial.legendre l).eval x
    let g (r : ℝ) : ℝ := -(R ^ 2 / (4 * Real.pi)) *
      ((-Real.log (1 - r * x + Real.sqrt (1 - 2 * r * x + r ^ 2)) + Real.log 2) +
        (Real.log (r - x + Real.sqrt (1 - 2 * r * x + r ^ 2)) - Real.log (1 - x) - r) / r)
    have hev : (fun r : ℝ ↦ ∑' l : ℕ,
          if l = 0 then (0 : ℝ)
          else ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
            (r ^ l * P l / (-((l : ℝ) * ((l : ℝ) + 1) / R ^ 2)))) =ᶠ[𝓝[<] 1] g := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have habs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
      have hsumm := Polynomial.summable_pow_mul_legendre habs hx_icc
      have hsumm1 : Summable fun l : ℕ ↦
          if l = 0 then (0 : ℝ) else r ^ l * P l / (l : ℝ) := by
        refine Summable.of_norm_bounded hsumm.norm fun l ↦ ?_
        rcases l with _ | k
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_div,
            Nat.abs_cast]
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          exact div_le_self (abs_nonneg _) hk1
      have hsumm2 : Summable fun l : ℕ ↦
          if l = 0 then (0 : ℝ) else r ^ l * P l / ((l : ℝ) + 1) := by
        refine Summable.of_norm_bounded hsumm.norm fun l ↦ ?_
        rcases l with _ | k
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_div]
          have hk1 : (1 : ℝ) ≤ |((k + 1 : ℕ) : ℝ) + 1| := by
            rw [abs_of_pos (by positivity)]; linarith
          exact div_le_self (abs_nonneg _) hk1
      have hterm : ∀ l : ℕ,
          (if l = 0 then (0 : ℝ)
          else ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
            (r ^ l * P l / (-((l : ℝ) * ((l : ℝ) + 1) / R ^ 2)))) =
          -(R ^ 2 / (4 * Real.pi)) *
            ((if l = 0 then (0 : ℝ) else r ^ l * P l / (l : ℝ)) +
              (if l = 0 then (0 : ℝ) else r ^ l * P l / ((l : ℝ) + 1))) := by
        intro l
        rcases l with _ | k
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hk1 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hR, Real.pi_ne_zero, hk0, hk1]
          ring
      simp_rw [hterm]
      rw [tsum_mul_left, hsumm1.tsum_add hsumm2]
      have hs1 := legendre_sum_one_div_eq hr hx
      have hs2 := legendre_sum_succ_div_eq hr hx
      have hdiv_r : (∑' l : ℕ, if l = 0 then (0 : ℝ) else r ^ l * P l / ((l : ℝ) + 1)) =
          (∑' l : ℕ, if l = 0 then (0 : ℝ) else r ^ (l + 1) * P l / ((l : ℝ) + 1)) / r := by
        rw [eq_div_iff hr.1.ne', mul_comm, ← hsumm2.tsum_mul_left]
        congr 1
        ext l
        rcases l with _ | k
        · simp
        · simp [pow_succ]; ring
      rw [hs1, hdiv_r, hs2]
    refine (Filter.tendsto_congr' hev).mpr ?_
    have h1mx : 0 < 1 - x := sub_pos.mpr hx.2
    have hu1 : 0 < 1 - 1 * x + Real.sqrt (1 - 2 * 1 * x + 1 ^ 2) := by
      linarith [Real.sqrt_nonneg (1 - 2 * 1 * x + 1 ^ 2)]
    have hv1 : 0 < 1 - x + Real.sqrt (1 - 2 * 1 * x + 1 ^ 2) := by
      linarith [Real.sqrt_nonneg (1 - 2 * 1 * x + 1 ^ 2)]
    have hcont : ContinuousAt g 1 := by
      have hc1 : ContinuousAt (fun s : ℝ ↦ 1 - s * x + Real.sqrt (1 - 2 * s * x + s ^ 2)) 1 := by
        fun_prop
      have hc2 : ContinuousAt (fun s : ℝ ↦ s - x + Real.sqrt (1 - 2 * s * x + s ^ 2)) 1 := by
        fun_prop
      have hc3 : ContinuousAt
          (fun s : ℝ ↦
            (Real.log (s - x + Real.sqrt (1 - 2 * s * x + s ^ 2)) - Real.log (1 - x) - s) / s) 1 :=
        (((hc2.log hv1.ne').sub continuousAt_const).sub continuousAt_id).div continuousAt_id
          one_ne_zero
      exact (((hc1.log hu1.ne').neg).add continuousAt_const |>.add hc3).const_mul _
    have hg1 : g 1 = (R ^ 2 / (4 * Real.pi)) * (Real.log (1 - x) + 1 - Real.log 2) := by
      dsimp only [g]
      have h1_eq : 1 - 1 * x + Real.sqrt (1 - 2 * 1 * x + 1 ^ 2) =
          1 - x + Real.sqrt (1 - 2 * 1 * x + 1 ^ 2) := by ring
      rw [h1_eq, div_one]
      ring
    rw [← hg1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Eq. (16) spherical-harmonic Abel sum on `S₂(R)`: for `θ, ϑ ∈ [0, π]`, `φ, varphi : ℝ`, and
distinct directions `unitVecS2 θ φ ≠ unitVecS2 ϑ varphi`,
`lim_{r → 1⁻} ∑_{l=1}^∞ r^l ∑_{m=-l}^l Y_{lm}(θ, φ) Y_{lm}^*(ϑ, varphi) / (-l(l + 1) / R²)
  = (R² / (4π)) (ln(1 - r̂ · ŝ) + 1 - ln 2)`. -/
theorem tendsto_laplaceGreenSphericalHarmonicSumS2 (R : ℝ) {θ ϑ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) (hϑ : ϑ ∈ Icc (0 : ℝ) Real.pi)
    (φ varphi : ℝ) (hne : unitVecS2 θ φ ≠ unitVecS2 ϑ varphi) :
    Tendsto
      (fun r : ℝ ↦ ∑' l : ℕ,
        if l = 0 then (0 : ℂ)
        else (r : ℂ) ^ l *
          ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            SphericalHarmonic.sphericalHarmonic l m φ θ *
              star (SphericalHarmonic.sphericalHarmonic l m varphi ϑ) /
            ((-((l : ℝ) * ((l : ℝ) + 1) / R ^ 2) : ℝ) : ℂ))
      (𝓝[<] 1)
      (𝓝 ((((R ^ 2 / (4 * Real.pi)) *
        (Real.log (1 - inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)) + 1 - Real.log 2) :
        ℝ) : ℂ))) := by
  set x : ℝ := inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)
  have hu : ‖unitVecS2 θ φ‖ = 1 := norm_unitVecS2 θ φ
  have hv : ‖unitVecS2 ϑ varphi‖ = 1 := norm_unitVecS2 ϑ varphi
  have habs : |x| ≤ 1 := by
    simpa [x, hu, hv] using abs_real_inner_le_norm (unitVecS2 θ φ) (unitVecS2 ϑ varphi)
  have hx : x ∈ Ico (-1 : ℝ) 1 := by
    refine ⟨(abs_le.mp habs).1, ?_⟩
    rcases (abs_le.mp habs).2.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hsub : ‖unitVecS2 θ φ - unitVecS2 ϑ varphi‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu, hv]
        dsimp only [x] at heq
        rw [heq]
        ring
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub)))
  have hsum_eq : ∀ r : ℝ,
      (∑' l : ℕ,
        if l = 0 then (0 : ℂ)
        else (r : ℂ) ^ l *
          ∑ m ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
            SphericalHarmonic.sphericalHarmonic l m φ θ *
              star (SphericalHarmonic.sphericalHarmonic l m varphi ϑ) /
            ((-((l : ℝ) * ((l : ℝ) + 1) / R ^ 2) : ℝ) : ℂ)) =
      (((∑' l : ℕ,
        if l = 0 then (0 : ℝ)
        else ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
          (r ^ l * (Polynomial.legendre l).eval x /
            (-((l : ℝ) * ((l : ℝ) + 1) / R ^ 2)))) : ℝ) : ℂ) := by
    intro r
    rw [Complex.ofReal_tsum]
    congr 1
    ext l
    rcases l with _ | k
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← Finset.sum_div, helmholtzModeSumS2_eq (k + 1) hθ hϑ φ varphi]
      dsimp only [x]
      push_cast
      ring
  simp_rw [hsum_eq]
  exact (Complex.continuous_ofReal.continuousAt.tendsto).comp (tendsto_laplaceGreenModeSumS2 R hx)

/-- Eq. (18): Closed-form Laplacian Green function on the 2-sphere `S₂(R)`:
`G_Laplace(r⃗, s⃗) = (R² / (4π)) ln(1 - r̂ · ŝ)`. -/
@[expose] def greenLaplaceS2 (R : ℝ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) : ℝ :=
  (R ^ 2 / (4 * Real.pi)) *
    Real.log (1 - inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3))))

/-- Definitional unfolding of `greenLaplaceS2`. -/
theorem greenLaplaceS2_def (R : ℝ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    greenLaplaceS2 R r s =
      (R ^ 2 / (4 * Real.pi)) *
        Real.log (1 - inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
          ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3)))) := rfl

/-- On `S₂(R)` (`0 < R`), `greenLaplaceS2 R r s = R² * nsphereGreen R 2 r s` away from
`r = s` and `r = -s`. -/
theorem greenLaplaceS2_eq_nsphereGreen {R : ℝ} (hR : 0 < R)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) (hrs : r ≠ s) (hrns : r ≠ -s) :
    greenLaplaceS2 R r s = R ^ 2 * nsphereGreen R 2 r s := by
  let ur : EuclideanSpace ℝ (Fin 3) := (R⁻¹) • (r : EuclideanSpace ℝ (Fin 3))
  let us : EuclideanSpace ℝ (Fin 3) := (R⁻¹) • (s : EuclideanSpace ℝ (Fin 3))
  have hr_norm : ‖(r : EuclideanSpace ℝ (Fin 3))‖ = R := mem_sphere_zero_iff_norm.mp r.2
  have hs_norm : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = R := mem_sphere_zero_iff_norm.mp s.2
  have hur : ‖ur‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hr_norm, inv_mul_cancel₀ hR.ne']
  have hus : ‖us‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hs_norm, inv_mul_cancel₀ hR.ne']
  have habs : |inner ℝ ur us| ≤ 1 := by
    simpa [hur, hus] using abs_real_inner_le_norm ur us
  have hlt1 : inner ℝ ur us < 1 := by
    rcases (abs_le.mp habs).2.lt_or_eq with h | heq
    · exact h
    · exfalso
      have hsub0 : ‖ur - us‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hur, hus, heq]; ring
      have hur_eq : ur = us := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
      have hr_eq : (r : EuclideanSpace ℝ (Fin 3)) = (s : EuclideanSpace ℝ (Fin 3)) := by
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ R • v) hur_eq
        simpa [ur, us, smul_smul, mul_inv_cancel₀ hR.ne'] using this
      exact hrs (Subtype.ext hr_eq)
  have hgt1 : -1 < inner ℝ ur us := by
    rcases (abs_le.mp habs).1.lt_or_eq with h | heq
    · exact h
    · exfalso
      have hadd0 : ‖ur + us‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hur, hus, ← heq]; ring
      have hur_eq : ur = -us :=
        add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd0))
      have hr_eq : (r : EuclideanSpace ℝ (Fin 3)) = -(s : EuclideanSpace ℝ (Fin 3)) := by
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ R • v) hur_eq
        simpa [ur, us, smul_smul, mul_inv_cancel₀ hR.ne'] using this
      exact hrns (Subtype.ext hr_eq)
  have hθ : Real.arccos (inner ℝ ur us) ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi.mpr hgt1⟩
  rw [greenLaplaceS2_def, nsphereGreen_def]
  change (R ^ 2 / (4 * Real.pi)) * Real.log (1 - inner ℝ ur us) =
    R ^ 2 * nsphereGreenRadial (Real.arccos (inner ℝ ur us)) 2
  rw [nsphereGreenRadial_two hθ, Real.cos_arccos hgt1.le hlt1.le]
  ring

/-- Eq. (19): Away from the poles `θ = 0` and `θ = π` (`R ≠ 0`),
`∇² ((R² / (4π)) ln(1 - cos θ)) = -1 / (4π)`. -/
theorem nsphereRadialLaplacian_greenLaplaceRadialS2 {R θ : ℝ} (hR : R ≠ 0)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R 2
        (fun t ↦ (R ^ 2 / (4 * Real.pi)) * Real.log (1 - Real.cos t)) θ =
      -(1 / (4 * Real.pi)) := by
  rw [nsphereRadialLaplacian_def]
  simp only [show 2 - 1 = 1 by omega, pow_one]
  have hev : (fun t ↦ Real.sin t *
      deriv (fun s ↦ (R ^ 2 / (4 * Real.pi)) * Real.log (1 - Real.cos s)) t) =ᶠ[𝓝 θ]
      fun t ↦ (R ^ 2 / (4 * Real.pi)) * (1 + Real.cos t) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    have h1mc : 0 < 1 - Real.cos t := by
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
      rwa [Real.cos_zero, ← sub_pos] at hlt
    have hsin : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
    have hd : HasDerivAt (fun s ↦ (R ^ 2 / (4 * Real.pi)) * Real.log (1 - Real.cos s))
        ((R ^ 2 / (4 * Real.pi)) * (Real.sin t / (1 - Real.cos t))) t := by
      convert (((Real.hasDerivAt_cos t).const_sub (1 : ℝ)).log h1mc.ne').const_mul
        (R ^ 2 / (4 * Real.pi)) using 1
      ring
    rw [hd.deriv]
    field_simp [Real.pi_ne_zero, hsin.ne', h1mc.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hev.deriv_eq]
  have hd2 : HasDerivAt (fun t ↦ (R ^ 2 / (4 * Real.pi)) * (1 + Real.cos t))
      ((R ^ 2 / (4 * Real.pi)) * (-Real.sin θ)) θ :=
    ((Real.hasDerivAt_cos θ).const_add 1).const_mul (R ^ 2 / (4 * Real.pi))
  rw [hd2.deriv]
  have hsin : (Real.sin θ) ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  field_simp [hR, Real.pi_ne_zero, hsin]

/-- Zero total charge on `S₂`: integrating `δ²(r̂ - ŝ) - 1/(4π)` over `S₂` yields `0`. -/
theorem totalCharge_greenLaplaceRadialS2 :
    1 + ∫ θ in (0 : ℝ)..Real.pi,
      ∫ _φ in (0 : ℝ)..(2 * Real.pi), (-(1 / (4 * Real.pi))) * Real.sin θ = 0 := by
  have hinner : ∀ θ : ℝ,
      (∫ _φ in (0 : ℝ)..(2 * Real.pi), (-(1 / (4 * Real.pi))) * Real.sin θ) =
        -(1 / 2) * Real.sin θ := by
    intro θ
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul, integral_sin (a := 0) (b := Real.pi),
    Real.cos_zero, Real.cos_pi]
  ring

/-- Eq. (20): Position-dependent Newtonian gravitational potential energy on `S₂(R)` between
point masses `m₁` at `r₁` and `m₂` at `r₂`, with `κ = G / R`:
`V(r₁, r₂) = (G / R) m₁ m₂ ln(1 - r̂₁ · r̂₂)`. -/
@[expose] def gravitationalPotentialEnergyS2 (G R m₁ m₂ : ℝ)
    (r₁ r₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) : ℝ :=
  (G / R) * m₁ * m₂ *
    Real.log (1 - inner ℝ ((R⁻¹) • (r₁ : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • (r₂ : EuclideanSpace ℝ (Fin 3))))

/-- Definitional unfolding of `gravitationalPotentialEnergyS2`. -/
theorem gravitationalPotentialEnergyS2_def (G R m₁ m₂ : ℝ)
    (r₁ r₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    gravitationalPotentialEnergyS2 G R m₁ m₂ r₁ r₂ =
      (G / R) * m₁ * m₂ *
        Real.log (1 - inner ℝ ((R⁻¹) • (r₁ : EuclideanSpace ℝ (Fin 3)))
          ((R⁻¹) • (r₂ : EuclideanSpace ℝ (Fin 3)))) := rfl

end Papers.arxiv_2211_08236
