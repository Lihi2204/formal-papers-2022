module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. M. S. Lima, "Lecture notes on Legendre
   polynomials: their origin and main properties", arXiv:2210.10942 (v2),
   https://arxiv.org/abs/2210.10942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Spherical Coordinates and the Spherical Laplacian

This module formalizes the spherical coordinate map `sphericalToCartesian` in `ℝ³`, its norm,
inverse, injectivity, bijectivity, and surjectivity properties, the Cartesian Laplacian
decomposition in coordinates, the transformation of the Laplacian to spherical coordinates,
and the axisymmetric reduction.
-/

public section

namespace Papers.arxiv_2210_10942

open Filter InnerProductSpace Laplacian
open scoped Topology

/-!
## Spherical Coordinates
-/

/-- Conversion from spherical coordinates `(r, θ, φ)` to Cartesian coordinates in `ℝ³`, where
`r` is radial distance, `θ` is the polar angle from the `+z`-axis, and `φ` is the azimuthal
angle from the `+x`-axis in the `xy`-plane:
`(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
@[expose] noncomputable def sphericalToCartesian (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- Definitional expansion of `sphericalToCartesian`. -/
theorem sphericalToCartesian_def :
    sphericalToCartesian = fun r θ φ ↦
      WithLp.toLp 2
        ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] :=
  rfl

/-- First Cartesian coordinate (`x`) of `sphericalToCartesian r θ φ`. -/
@[simp]
theorem sphericalToCartesian_zero (r θ φ : ℝ) :
    sphericalToCartesian r θ φ 0 = r * Real.sin θ * Real.cos φ := by
  simp [sphericalToCartesian]

/-- Second Cartesian coordinate (`y`) of `sphericalToCartesian r θ φ`. -/
@[simp]
theorem sphericalToCartesian_one (r θ φ : ℝ) :
    sphericalToCartesian r θ φ 1 = r * Real.sin θ * Real.sin φ := by
  simp [sphericalToCartesian]

/-- Third Cartesian coordinate (`z`) of `sphericalToCartesian r θ φ`. -/
@[simp]
theorem sphericalToCartesian_two (r θ φ : ℝ) :
    sphericalToCartesian r θ φ 2 = r * Real.cos θ := by
  simp [sphericalToCartesian]

/-- Squared Euclidean norm of `sphericalToCartesian r θ φ` equals `r ^ 2`. -/
theorem norm_sq_sphericalToCartesian (r θ φ : ℝ) :
    ‖sphericalToCartesian r θ φ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs,
    sphericalToCartesian_zero, sphericalToCartesian_one, sphericalToCartesian_two]
  calc (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
        (r * Real.cos θ) ^ 2
      = r ^ 2 * Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + r ^ 2 * Real.cos θ ^ 2 := by
        ring
    _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [Real.cos_sq_add_sin_sq φ]; ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq θ, mul_one]

/-- Euclidean norm of `sphericalToCartesian r θ φ` equals `|r|`. -/
theorem norm_sphericalToCartesian_eq_abs (r θ φ : ℝ) :
    ‖sphericalToCartesian r θ φ‖ = |r| := by
  have h : ‖sphericalToCartesian r θ φ‖ ^ 2 = |r| ^ 2 := by
    rw [norm_sq_sphericalToCartesian, sq_abs]
  nlinarith [norm_nonneg (sphericalToCartesian r θ φ), abs_nonneg r]

/-- For `0 ≤ r`, the Euclidean norm of `sphericalToCartesian r θ φ` equals `r`. -/
theorem norm_sphericalToCartesian {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖sphericalToCartesian r θ φ‖ = r := by
  rw [norm_sphericalToCartesian_eq_abs, abs_of_nonneg hr]

/-- Euclidean norm in `ℝ³` in terms of coordinates: `‖p‖ = √(p₀² + p₁² + p₂²)`. -/
theorem norm_eq_sqrt_sum_sq_three (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

/-- Inverse polar cosine relation: for `0 < r`, `cos θ = z / ‖p‖`. -/
theorem cos_eq_div_norm_of_sphericalToCartesian {r θ φ : ℝ} (hr : 0 < r) :
    Real.cos θ = sphericalToCartesian r θ φ 2 / ‖sphericalToCartesian r θ φ‖ := by
  rw [norm_sphericalToCartesian hr.le, sphericalToCartesian_two]
  field_simp [hr.ne']

/-- Inverse polar angle formula: for `0 < r` and `θ ∈ [0, π]`, `θ = arccos (z / ‖p‖)`. -/
theorem arccos_div_norm_sphericalToCartesian {r θ φ : ℝ} (hr : 0 < r)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.arccos (sphericalToCartesian r θ φ 2 / ‖sphericalToCartesian r θ φ‖) = θ := by
  rw [← cos_eq_div_norm_of_sphericalToCartesian hr, Real.arccos_cos hθ0 hθπ]

/-- Inverse azimuthal tangent relation: `tan φ = y / x` whenever `r ≠ 0`, `sin θ ≠ 0`,
and `cos φ ≠ 0`. -/
theorem tan_eq_div_of_sphericalToCartesian {r θ φ : ℝ} (hr : r ≠ 0)
    (hθ : Real.sin θ ≠ 0) (hφ : Real.cos φ ≠ 0) :
    Real.tan φ = sphericalToCartesian r θ φ 1 / sphericalToCartesian r θ φ 0 := by
  rw [sphericalToCartesian_one, sphericalToCartesian_zero, Real.tan_eq_sin_div_cos]
  field_simp [hr, hθ, hφ]

/-- Inverse azimuthal angle formula on the principal half-plane `φ ∈ (-π / 2, π / 2)`:
`arctan (y / x) = φ` when `0 < r` and `0 < sin θ`. -/
theorem arctan_div_sphericalToCartesian {r θ φ : ℝ} (hr : 0 < r) (hθ : 0 < Real.sin θ)
    (hφ1 : -(Real.pi / 2) < φ) (hφ2 : φ < Real.pi / 2) :
    Real.arctan (sphericalToCartesian r θ φ 1 / sphericalToCartesian r θ φ 0) = φ := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hφ1, hφ2⟩).ne'
  rw [← tan_eq_div_of_sphericalToCartesian hr.ne' hθ.ne' hcos, Real.arctan_tan hφ1 hφ2]

private lemma eq_of_cos_sin_Ico {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : φ₂ ∈ Set.Ico 0 (2 * Real.pi)) (hc : Real.cos φ₁ = Real.cos φ₂)
    (hs : Real.sin φ₁ = Real.sin φ₂) : φ₁ = φ₂ := by
  have hexp : Complex.exp (φ₁ * Complex.I) = Complex.exp (φ₂ * Complex.I) := by
    simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
  have hk_im : φ₁ = φ₂ + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [add_mul, mul_assoc] using this
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [h₁.1, h₂.2] : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [h₁.2, h₂.1] : (k : ℝ) < 1)
    omega
  simpa [hk0] using hk_im

/-- Uniqueness of spherical coordinates on `(0, ∞) × (0, π) × [0, 2π)`. -/
theorem sphericalToCartesian_injOn :
    Set.InjOn (fun c : ℝ × ℝ × ℝ ↦ sphericalToCartesian c.1 c.2.1 c.2.2)
      (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)) := by
  rintro ⟨r₁, θ₁, φ₁⟩ ⟨hr₁, hθ₁, hφ₁⟩ ⟨r₂, θ₂, φ₂⟩ ⟨hr₂, hθ₂, hφ₂⟩ heq
  have hr : r₁ = r₂ := by
    have hn := congrArg norm heq
    rwa [norm_sphericalToCartesian (Set.mem_Ioi.mp hr₁).le,
      norm_sphericalToCartesian (Set.mem_Ioi.mp hr₂).le] at hn
  subst hr
  have hθ : θ₁ = θ₂ := by
    have hz := congrArg (fun p ↦ p 2) heq
    simp only [sphericalToCartesian_two] at hz
    have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ (Set.mem_Ioi.mp hr₁).ne' hz
    have harc := congrArg Real.arccos hcos
    rwa [Real.arccos_cos hθ₁.1.le hθ₁.2.le, Real.arccos_cos hθ₂.1.le hθ₂.2.le] at harc
  subst hθ
  have hsin : Real.sin θ₁ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ₁.1 hθ₁.2).ne'
  have hx := congrArg (fun p ↦ p 0) heq
  have hy := congrArg (fun p ↦ p 1) heq
  simp only [sphericalToCartesian_zero, sphericalToCartesian_one] at hx hy
  have hcosφ : Real.cos φ₁ = Real.cos φ₂ :=
    mul_left_cancel₀ (mul_ne_zero (Set.mem_Ioi.mp hr₁).ne' hsin) hx
  have hsinφ : Real.sin φ₁ = Real.sin φ₂ :=
    mul_left_cancel₀ (mul_ne_zero (Set.mem_Ioi.mp hr₁).ne' hsin) hy
  have hφ : φ₁ = φ₂ := eq_of_cos_sin_Ico hφ₁ hφ₂ hcosφ hsinφ
  subst hφ
  rfl

/-- Bijectivity of `sphericalToCartesian` from `(0, ∞) × (0, π) × [0, 2π)` onto `ℝ³` minus
the `z`-axis `{p | p 0 ≠ 0 ∨ p 1 ≠ 0}`. -/
theorem sphericalToCartesian_bijOn :
    Set.BijOn (fun c : ℝ × ℝ × ℝ ↦ sphericalToCartesian c.1 c.2.1 c.2.2)
      (Set.Ioi 0 ×ˢ Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 0 ∨ p 1 ≠ 0} := by
  refine ⟨?mapsTo, sphericalToCartesian_injOn, ?surjOn⟩
  · rintro ⟨r, θ, φ⟩ ⟨hr, hθ, _⟩
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hne : r * Real.sin θ ≠ 0 := mul_ne_zero (Set.mem_Ioi.mp hr).ne' hsin
    by_contra h
    simp only [Set.mem_ofPred_eq, not_or, not_ne_iff, sphericalToCartesian_zero,
      sphericalToCartesian_one] at h
    have h1 := congrArg (· ^ 2) h.1
    have h2 := congrArg (· ^ 2) h.2
    have hsum : (r * Real.sin θ) ^ 2 = 0 := by
      have := Real.cos_sq_add_sin_sq φ
      nlinarith
    exact hne (sq_eq_zero_iff.mp hsum)
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    have hxy_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
      rcases hp with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hp_norm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
    have hr_pos : 0 < ‖p‖ := by
      have : 0 < ‖p‖ ^ 2 := by linarith [sq_nonneg (p 2)]
      exact norm_pos_iff.mpr (by intro h0; subst h0; simp at this)
    set r := ‖p‖
    set θ := Real.arccos (p 2 / r)
    set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add,
        Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
      rcases hp with h0' | h1' <;> contradiction
    set φ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hθ_mem : θ ∈ Set.Ioo 0 Real.pi := by
      have hlt : |p 2 / r| < 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
        have : p 2 ^ 2 < r ^ 2 := by linarith
        nlinarith [sq_abs (p 2), abs_nonneg (p 2), hr_pos]
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩
    have hφ_mem : φ ∈ Set.Ico 0 (2 * Real.pi) := by
      have hgt := Complex.neg_pi_lt_arg z
      have hle := Complex.arg_le_pi z
      by_cases h0 : 0 ≤ z.arg
      · rw [show φ = z.arg by dsimp only [φ]; split_ifs; rfl]
        exact ⟨h0, by linarith [Real.pi_pos]⟩
      · rw [show φ = z.arg + 2 * Real.pi by dsimp only [φ]; split_ifs; rfl]
        push Not at h0
        exact ⟨by linarith, by linarith⟩
    refine ⟨(r, θ, φ), ⟨hr_pos, hθ_mem, hφ_mem⟩, ?_⟩
    have hcosθ : Real.cos θ = p 2 / r := by
      have hle : |p 2 / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        have : p 2 ^ 2 ≤ r ^ 2 := by linarith
        nlinarith [sq_abs (p 2), abs_nonneg (p 2), hr_pos]
      exact Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
    have hsinθ : Real.sin θ = √(p 0 ^ 2 + p 1 ^ 2) / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (p 2 / r) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / r ^ 2 := by
        have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := hp_norm_sq
        field_simp [hr_pos.ne']
        linarith
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hr_pos.le]
    have hz_norm : ‖z‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [z]
    have hcosφ : Real.cos φ = p 0 / √(p 0 ^ 2 + p 1 ^ 2) := by
      have harg := Complex.cos_arg hz_ne
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hz_norm] at harg
      dsimp only [φ]; split_ifs
      · exact harg
      · rw [Real.cos_add_two_pi]; exact harg
    have hsinφ : Real.sin φ = p 1 / √(p 0 ^ 2 + p 1 ^ 2) := by
      have harg := Complex.sin_arg z
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, hz_norm] at harg
      dsimp only [φ]; split_ifs
      · exact harg
      · rw [Real.sin_add_two_pi]; exact harg
    have hsqrt_ne : √(p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hxy_pos).ne'
    dsimp only
    ext i
    fin_cases i
    · change sphericalToCartesian r θ φ 0 = p 0
      rw [sphericalToCartesian_zero, hsinθ, hcosφ]
      field_simp [hr_pos.ne', hsqrt_ne]
    · change sphericalToCartesian r θ φ 1 = p 1
      rw [sphericalToCartesian_one, hsinθ, hsinφ]
      field_simp [hr_pos.ne', hsqrt_ne]
    · change sphericalToCartesian r θ φ 2 = p 2
      rw [sphericalToCartesian_two, hcosθ]
      field_simp [hr_pos.ne']

/-- Surjectivity of `sphericalToCartesian` from `[0, ∞) × [0, π] × [0, 2π)` onto all of `ℝ³`. -/
theorem sphericalToCartesian_surjOn :
    Set.SurjOn (fun c : ℝ × ℝ × ℝ ↦ sphericalToCartesian c.1 c.2.1 c.2.2)
      (Set.Ici 0 ×ˢ Set.Icc 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)) Set.univ := by
  intro p _
  by_cases hp : p 0 ≠ 0 ∨ p 1 ≠ 0
  · rcases sphericalToCartesian_bijOn.surjOn hp with ⟨⟨r, θ, φ⟩, ⟨hr, hθ, hφ⟩, heq⟩
    exact ⟨(r, θ, φ), ⟨hr.le, ⟨hθ.1.le, hθ.2.le⟩, hφ⟩, heq⟩
  · push Not at hp
    rcases le_total 0 (p 2) with hz | hz
    · refine ⟨(p 2, 0, 0), ⟨hz, ⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, by positivity⟩⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hp.1, hp.2]
    · refine ⟨(-p 2, Real.pi, 0),
        ⟨neg_nonneg.mpr hz, ⟨Real.pi_pos.le, le_rfl⟩, ⟨le_rfl, by positivity⟩⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hp.1, hp.2]

/-!
## Cartesian and Spherical Laplacian
-/

/-- Cartesian Laplacian decomposition as the sum of second directional derivatives along the
three coordinate axes. -/
theorem laplacian_eq_sum_iteratedDeriv_basisFun {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = ∑ i : Fin 3,
      iteratedDeriv 2 (fun t : ℝ ↦ f (p + t • EuclideanSpace.single i (1 : ℝ))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have hv : EuclideanSpace.basisFun (Fin 3) ℝ i = v := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ p + t • v
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := f) (γ := γ) (t := 0)
    (by simpa [γ] using hf) hγ
  have hdγ : deriv γ 0 = v := congrFun (TauCeti.deriv_const_add_smul p v (𝕜 := ℝ)) 0
  have hd2γ : iteratedDeriv 2 γ 0 = 0 :=
    congrFun (TauCeti.iteratedDeriv_two_const_add_smul p v (𝕜 := ℝ)) 0
  rw [hv, iteratedFDeriv_two_apply]
  dsimp only [Function.comp_def, γ] at hcomp
  rw [hdγ, hd2γ, map_zero, add_zero, zero_smul, add_zero] at hcomp
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hcomp.symm

/-- Cartesian Laplacian decomposition in explicit `(x, y, z)` coordinates. -/
theorem laplacian_eq_sum_iteratedDeriv_coords {f : EuclideanSpace ℝ (Fin 3) → ℝ} (x y z : ℝ)
    (hf : ContDiffAt ℝ 2 f (WithLp.toLp 2 ![x, y, z])) :
    Δ f (WithLp.toLp 2 ![x, y, z]) =
      iteratedDeriv 2 (fun x' ↦ f (WithLp.toLp 2 ![x', y, z])) x +
      iteratedDeriv 2 (fun y' ↦ f (WithLp.toLp 2 ![x, y', z])) y +
      iteratedDeriv 2 (fun z' ↦ f (WithLp.toLp 2 ![x, y, z'])) z := by
  rw [laplacian_eq_sum_iteratedDeriv_basisFun hf, Fin.sum_univ_three]
  have h0 : (fun t ↦ f (WithLp.toLp 2 ![x, y, z] + t • EuclideanSpace.single 0 (1 : ℝ))) =
      fun t ↦ f (WithLp.toLp 2 ![t + x, y, z]) := by
    ext t; congr 1; ext i; fin_cases i <;> simp [add_comm]
  have h1 : (fun t ↦ f (WithLp.toLp 2 ![x, y, z] + t • EuclideanSpace.single 1 (1 : ℝ))) =
      fun t ↦ f (WithLp.toLp 2 ![x, t + y, z]) := by
    ext t; congr 1; ext i; fin_cases i <;> simp [add_comm]
  have h2 : (fun t ↦ f (WithLp.toLp 2 ![x, y, z] + t • EuclideanSpace.single 2 (1 : ℝ))) =
      fun t ↦ f (WithLp.toLp 2 ![x, y, t + z]) := by
    ext t; congr 1; ext i; fin_cases i <;> simp [add_comm]
  rw [h0, h1, h2,
    congrFun (iteratedDeriv_comp_add_const 2 (fun x' ↦ f (WithLp.toLp 2 ![x', y, z])) x) 0,
    congrFun (iteratedDeriv_comp_add_const 2 (fun y' ↦ f (WithLp.toLp 2 ![x, y', z])) y) 0,
    congrFun (iteratedDeriv_comp_add_const 2 (fun z' ↦ f (WithLp.toLp 2 ![x, y, z'])) z) 0]
  simp only [zero_add]

private noncomputable def eR (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private noncomputable def eTheta (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

private noncomputable def ePhi (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

private noncomputable def sphericalVecs (θ φ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![eR θ φ, eTheta θ φ, ePhi φ]

private lemma inner_eR_eR (θ φ : ℝ) : ⟪eR θ φ, eR θ φ⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [eR, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos θ
      = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = 1 := by rw [hφ, mul_one, hθ]

private lemma inner_eTheta_eTheta (θ φ : ℝ) : ⟪eTheta θ φ, eTheta θ φ⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [eTheta, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc Real.cos θ * Real.cos φ * (Real.cos θ * Real.cos φ) +
        Real.cos θ * Real.sin φ * (Real.cos θ * Real.sin φ) + (-Real.sin θ) * (-Real.sin θ)
      = Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.sin θ ^ 2 := by ring
    _ = 1 := by rw [hφ, mul_one]; linarith

private lemma inner_ePhi_ePhi (φ : ℝ) : ⟪ePhi φ, ePhi φ⟫_ℝ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [ePhi, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  linarith [show (-Real.sin φ) * (-Real.sin φ) + Real.cos φ * Real.cos φ + 0 * 0 =
    Real.cos φ ^ 2 + Real.sin φ ^ 2 by ring]

private lemma inner_eR_eTheta (θ φ : ℝ) : ⟪eR θ φ, eTheta θ φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [eR, eTheta, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  calc Real.cos θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
        Real.cos θ * Real.sin φ * (Real.sin θ * Real.sin φ) + (-Real.sin θ) * Real.cos θ
      = Real.sin θ * Real.cos θ * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
          Real.sin θ * Real.cos θ := by ring
    _ = 0 := by rw [hφ, mul_one, sub_self]

private lemma inner_eR_ePhi (θ φ : ℝ) : ⟪eR θ φ, ePhi φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [eR, ePhi, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma inner_eTheta_ePhi (θ φ : ℝ) : ⟪eTheta θ φ, ePhi φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [eTheta, ePhi, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sphericalVecs_orthonormal (θ φ : ℝ) : Orthonormal ℝ (sphericalVecs θ φ) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [sphericalVecs] using inner_eR_eR θ φ
  · simpa [sphericalVecs] using inner_eR_eTheta θ φ
  · simpa [sphericalVecs] using inner_eR_ePhi θ φ
  · simpa [sphericalVecs, real_inner_comm] using inner_eR_eTheta θ φ
  · simpa [sphericalVecs] using inner_eTheta_eTheta θ φ
  · simpa [sphericalVecs] using inner_eTheta_ePhi θ φ
  · simpa [sphericalVecs, real_inner_comm] using inner_eR_ePhi θ φ
  · simpa [sphericalVecs, real_inner_comm] using inner_eTheta_ePhi θ φ
  · simpa [sphericalVecs] using inner_ePhi_ePhi φ

private noncomputable def sphericalBasis (θ φ : ℝ) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (sphericalVecs_orthonormal θ φ)
    (le_of_eq ((sphericalVecs_orthonormal θ φ).linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).symm)

private lemma sphericalBasis_apply (θ φ : ℝ) (i : Fin 3) :
    sphericalBasis θ φ i = sphericalVecs θ φ i := by
  rw [sphericalBasis, OrthonormalBasis.coe_mk]

private lemma sphericalToCartesian_eq_vec (r θ φ : ℝ) :
    sphericalToCartesian r θ φ =
      (r * Real.sin θ * Real.cos φ) • EuclideanSpace.single 0 1 +
      (r * Real.sin θ * Real.sin φ) • EuclideanSpace.single 1 1 +
      (r * Real.cos θ) • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp

private lemma eR_eq_vec (θ φ : ℝ) :
    eR θ φ =
      (Real.sin θ * Real.cos φ) • EuclideanSpace.single 0 1 +
      (Real.sin θ * Real.sin φ) • EuclideanSpace.single 1 1 +
      (Real.cos θ) • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [eR]

private lemma eTheta_eq_vec (θ φ : ℝ) :
    eTheta θ φ =
      (Real.cos θ * Real.cos φ) • EuclideanSpace.single 0 1 +
      (Real.cos θ * Real.sin φ) • EuclideanSpace.single 1 1 +
      (-Real.sin θ) • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [eTheta]

private lemma ePhi_eq_vec (φ : ℝ) :
    ePhi φ =
      (-Real.sin φ) • EuclideanSpace.single 0 1 +
      (Real.cos φ) • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [ePhi]

private lemma contDiff_curve_r (θ φ : ℝ) :
    ContDiff ℝ 2 (fun s ↦ sphericalToCartesian s θ φ) := by
  simp_rw [sphericalToCartesian_eq_vec]
  exact ((contDiff_id.mul contDiff_const).mul contDiff_const |>.smul contDiff_const).add
    ((contDiff_id.mul contDiff_const).mul contDiff_const |>.smul contDiff_const) |>.add
    ((contDiff_id.mul contDiff_const).smul contDiff_const)

private lemma contDiff_curve_theta (r φ : ℝ) :
    ContDiff ℝ 2 (fun t ↦ sphericalToCartesian r t φ) := by
  simp_rw [sphericalToCartesian_eq_vec]
  exact (((contDiff_const.mul Real.contDiff_sin).mul contDiff_const).smul contDiff_const).add
    (((contDiff_const.mul Real.contDiff_sin).mul contDiff_const).smul contDiff_const) |>.add
    ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const)

private lemma contDiff_curve_phi (r θ : ℝ) :
    ContDiff ℝ 2 (fun ψ ↦ sphericalToCartesian r θ ψ) := by
  simp_rw [sphericalToCartesian_eq_vec]
  exact ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const) |>.add contDiff_const

private lemma hasDerivAt_curve_r (r θ φ : ℝ) :
    HasDerivAt (fun s ↦ sphericalToCartesian s θ φ) (eR θ φ) r := by
  have heq : (fun s ↦ sphericalToCartesian s θ φ) = fun s ↦ s • eR θ φ := by
    ext s i; fin_cases i <;> simp [eR, mul_assoc]
  rw [heq]
  simpa using (hasDerivAt_id r).smul_const (eR θ φ)

private lemma hasDerivAt_curve_theta (r θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalToCartesian r t φ) (r • eTheta θ φ) θ := by
  simp_rw [sphericalToCartesian_eq_vec]
  have h0 : HasDerivAt (fun t ↦ r * Real.sin t * Real.cos φ)
      (r * Real.cos θ * Real.cos φ) θ := by
    simpa [mul_assoc] using ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ)
  have h1 : HasDerivAt (fun t ↦ r * Real.sin t * Real.sin φ)
      (r * Real.cos θ * Real.sin φ) θ := by
    simpa [mul_assoc] using ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ)
  have h2 : HasDerivAt (fun t ↦ r * Real.cos t) (r * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul r
  refine (((h0.smul_const _).fun_add (h1.smul_const _)).fun_add (h2.smul_const _)).congr_deriv ?_
  rw [eTheta_eq_vec]
  ext i; fin_cases i <;> simp <;> ring

private lemma hasDerivAt_curve_phi (r θ φ : ℝ) :
    HasDerivAt (fun ψ ↦ sphericalToCartesian r θ ψ) ((r * Real.sin θ) • ePhi φ) φ := by
  simp_rw [sphericalToCartesian_eq_vec]
  have h0 : HasDerivAt (fun ψ ↦ r * Real.sin θ * Real.cos ψ)
      (r * Real.sin θ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
  have h1 : HasDerivAt (fun ψ ↦ r * Real.sin θ * Real.sin ψ)
      (r * Real.sin θ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
  have h2 : HasDerivAt (fun _ : ℝ ↦ r * Real.cos θ) 0 φ := hasDerivAt_const φ _
  refine (((h0.smul_const _).fun_add (h1.smul_const _)).fun_add (h2.smul_const _)).congr_deriv ?_
  rw [ePhi_eq_vec]
  ext i; fin_cases i <;> simp

private lemma iteratedDeriv_two_curve_r (r θ φ : ℝ) :
    iteratedDeriv 2 (fun s ↦ sphericalToCartesian s θ φ) r = 0 := by
  have hd : deriv (fun s ↦ sphericalToCartesian s θ φ) = fun _ ↦ eR θ φ := by
    funext s; exact (hasDerivAt_curve_r s θ φ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]

private lemma iteratedDeriv_two_curve_theta (r θ φ : ℝ) :
    iteratedDeriv 2 (fun t ↦ sphericalToCartesian r t φ) θ = (-r) • eR θ φ := by
  have hd : deriv (fun t ↦ sphericalToCartesian r t φ) = fun t ↦ r • eTheta t φ := by
    funext t; exact (hasDerivAt_curve_theta r t φ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  have heq : (fun t ↦ r • eTheta t φ) = fun t ↦
      (r * Real.cos t * Real.cos φ) • EuclideanSpace.single 0 1 +
      (r * Real.cos t * Real.sin φ) • EuclideanSpace.single 1 1 +
      (-r * Real.sin t) • EuclideanSpace.single 2 1 := by
    ext t i; fin_cases i <;> simp [eTheta] <;> ring
  rw [heq]
  have h0 : HasDerivAt (fun t ↦ r * Real.cos t * Real.cos φ)
      (r * (-Real.sin θ) * Real.cos φ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul r).mul_const (Real.cos φ)
  have h1 : HasDerivAt (fun t ↦ r * Real.cos t * Real.sin φ)
      (r * (-Real.sin θ) * Real.sin φ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul r).mul_const (Real.sin φ)
  have h2 : HasDerivAt (fun t ↦ -r * Real.sin t) (-r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (-r)
  have htot :=
    ((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fun_add
      (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [htot.deriv, eR_eq_vec]
  ext i; fin_cases i <;> simp <;> ring

private lemma iteratedDeriv_two_curve_phi (r θ φ : ℝ) :
    iteratedDeriv 2 (fun ψ ↦ sphericalToCartesian r θ ψ) φ =
      (-r * Real.sin θ ^ 2) • eR θ φ + (-r * Real.sin θ * Real.cos θ) • eTheta θ φ := by
  have hd : deriv (fun ψ ↦ sphericalToCartesian r θ ψ) =
      fun ψ ↦ (r * Real.sin θ) • ePhi ψ := by
    funext ψ; exact (hasDerivAt_curve_phi r θ ψ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  have heq : (fun ψ ↦ (r * Real.sin θ) • ePhi ψ) = fun ψ ↦
      (-r * Real.sin θ * Real.sin ψ) • EuclideanSpace.single 0 1 +
      (r * Real.sin θ * Real.cos ψ) • EuclideanSpace.single 1 1 := by
    ext ψ i; fin_cases i <;> simp [ePhi]
  rw [heq]
  have h0 : HasDerivAt (fun ψ ↦ -r * Real.sin θ * Real.sin ψ)
      (-r * Real.sin θ * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul (-r * Real.sin θ)
  have h1 : HasDerivAt (fun ψ ↦ r * Real.sin θ * Real.cos ψ)
      (r * Real.sin θ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
  have htot :=
    (h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  rw [htot.deriv, eR_eq_vec, eTheta_eq_vec]
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hstep (c : ℝ) : -(r * Real.sin θ * c) =
      -(r * Real.sin θ ^ 2 * (Real.sin θ * c)) +
        -(r * Real.sin θ * Real.cos θ * (Real.cos θ * c)) := by
    calc -(r * Real.sin θ * c)
        = -(r * Real.sin θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * c) := by rw [hθ, mul_one]
      _ = _ := by ring
  ext i
  fin_cases i
  · simpa using hstep (Real.cos φ)
  · simpa using hstep (Real.sin φ)
  · simp; ring

/-- The Laplacian in spherical coordinates: for `f` of class `C²` at `sphericalToCartesian r θ φ`
with `r ≠ 0` and `sin θ ≠ 0`, `Δ f` equals the standard radial, polar, and azimuthal second-order
differential expression. -/
theorem laplacian_sphericalToCartesian {f : EuclideanSpace ℝ (Fin 3) → ℝ} {r θ φ : ℝ}
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hf : ContDiffAt ℝ 2 f (sphericalToCartesian r θ φ)) :
    Δ f (sphericalToCartesian r θ φ) =
      (1 / r ^ 2) *
        deriv (fun r' ↦ r' ^ 2 * deriv (fun s ↦ f (sphericalToCartesian s θ φ)) r') r +
      (1 / (r ^ 2 * Real.sin θ)) *
        deriv (fun θ' ↦ Real.sin θ' * deriv (fun t ↦ f (sphericalToCartesian r t φ)) θ') θ +
      (1 / (r ^ 2 * Real.sin θ ^ 2)) *
        iteratedDeriv 2 (fun ψ ↦ f (sphericalToCartesian r θ ψ)) φ := by
  have hf_nhds : ∀ᶠ q in 𝓝 (sphericalToCartesian r θ φ), DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hf_cont_r : ContinuousAt (fun s ↦ sphericalToCartesian s θ φ) r :=
    (contDiff_curve_r θ φ).continuous.continuousAt
  have hf_cont_θ : ContinuousAt (fun t ↦ sphericalToCartesian r t φ) θ :=
    (contDiff_curve_theta r φ).continuous.continuousAt
  have hfd_r : ∀ᶠ r' in 𝓝 r, DifferentiableAt ℝ f (sphericalToCartesian r' θ φ) :=
    hf_cont_r.eventually hf_nhds
  have hfd_θ : ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ f (sphericalToCartesian r θ' φ) :=
    hf_cont_θ.eventually hf_nhds
  let gR : ℝ → ℝ := fun r' ↦ deriv (fun s ↦ f (sphericalToCartesian s θ φ)) r'
  let gT : ℝ → ℝ := fun θ' ↦ deriv (fun t ↦ f (sphericalToCartesian r t φ)) θ'
  have hgR_eq : gR =ᶠ[𝓝 r] fun r' ↦ fderiv ℝ f (sphericalToCartesian r' θ φ) (eR θ φ) := by
    filter_upwards [hfd_r] with r' hr'
    exact (hr'.hasFDerivAt.comp_hasDerivAt r' (hasDerivAt_curve_r r' θ φ)).deriv
  have hgT_eq : gT =ᶠ[𝓝 θ] fun θ' ↦
      fderiv ℝ f (sphericalToCartesian r θ' φ) (r • eTheta θ' φ) := by
    filter_upwards [hfd_θ] with θ' hθ'
    exact (hθ'.hasFDerivAt.comp_hasDerivAt θ' (hasDerivAt_curve_theta r θ' φ)).deriv
  have hf_deriv : DifferentiableAt ℝ (fderiv ℝ f) (sphericalToCartesian r θ φ) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgR_diff : DifferentiableAt ℝ gR r := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hgR_eq
    have hcr : DifferentiableAt ℝ (fun s ↦ sphericalToCartesian s θ φ) r :=
      (contDiff_curve_r θ φ).contDiffAt.differentiableAt (by norm_num)
    exact (hf_deriv.comp r hcr).clm_apply (differentiableAt_const _)
  have hgT_diff : DifferentiableAt ℝ gT θ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hgT_eq
    have heT_diff : DifferentiableAt ℝ (fun θ' ↦ r • eTheta θ' φ) θ := by
      have : (fun θ' ↦ r • eTheta θ' φ) = fun θ' ↦
          (r * Real.cos θ' * Real.cos φ) • EuclideanSpace.single 0 1 +
          (r * Real.cos θ' * Real.sin φ) • EuclideanSpace.single 1 1 +
          (-r * Real.sin θ') • EuclideanSpace.single 2 1 := by
        ext θ' i; fin_cases i <;> simp [eTheta] <;> ring
      rw [this]
      exact ((((Real.differentiableAt_cos.const_mul r).mul_const _).smul_const _).add
        (((Real.differentiableAt_cos.const_mul r).mul_const _).smul_const _)).add
        ((Real.differentiableAt_sin.const_mul (-r)).smul_const _)
    have hct : DifferentiableAt ℝ (fun t ↦ sphericalToCartesian r t φ) θ :=
      (contDiff_curve_theta r φ).contDiffAt.differentiableAt (by norm_num)
    exact (hf_deriv.comp θ hct).clm_apply heT_diff
  have hd_r : deriv (fun r' ↦ r' ^ 2 * gR r') r =
      2 * r * gR r + r ^ 2 * iteratedDeriv 2 (fun s ↦ f (sphericalToCartesian s θ φ)) r := by
    have hmul := ((hasDerivAt_pow 2 r).fun_mul hgR_diff.hasDerivAt).deriv
    simp only [Nat.add_one_sub_one, pow_one] at hmul
    rw [hmul, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hd_θ : deriv (fun θ' ↦ Real.sin θ' * gT θ') θ =
      Real.cos θ * gT θ +
        Real.sin θ * iteratedDeriv 2 (fun t ↦ f (sphericalToCartesian r t φ)) θ := by
    have hmul := ((Real.hasDerivAt_sin θ).fun_mul hgT_diff.hasDerivAt).deriv
    rw [hmul, iteratedDeriv_succ, iteratedDeriv_one]
  set Lr := fderiv ℝ f (sphericalToCartesian r θ φ) (eR θ φ)
  set Lt := fderiv ℝ f (sphericalToCartesian r θ φ) (eTheta θ φ)
  set Hrr := fderiv ℝ (fderiv ℝ f) (sphericalToCartesian r θ φ) (eR θ φ) (eR θ φ)
  set Htt := fderiv ℝ (fderiv ℝ f) (sphericalToCartesian r θ φ) (eTheta θ φ) (eTheta θ φ)
  set Hpp := fderiv ℝ (fderiv ℝ f) (sphericalToCartesian r θ φ) (ePhi φ) (ePhi φ)
  have hgR_val : gR r = Lr := hgR_eq.eq_of_nhds
  have hgT_val : gT θ = r * Lt := by
    rw [hgT_eq.eq_of_nhds, ContinuousLinearMap.map_smul, smul_eq_mul]
  have hid_r : iteratedDeriv 2 (fun s ↦ f (sphericalToCartesian s θ φ)) r = Hrr := by
    have hc := TauCeti.iteratedDeriv_two_comp (f := f) (γ := fun s ↦ sphericalToCartesian s θ φ)
      (t := r) hf (contDiff_curve_r θ φ).contDiffAt
    dsimp only [Function.comp_def] at hc
    rw [hc, (hasDerivAt_curve_r r θ φ).deriv, iteratedDeriv_two_curve_r, map_zero, add_zero]
  have hid_θ : iteratedDeriv 2 (fun t ↦ f (sphericalToCartesian r t φ)) θ =
      r ^ 2 * Htt - r * Lr := by
    have hc := TauCeti.iteratedDeriv_two_comp (f := f) (γ := fun t ↦ sphericalToCartesian r t φ)
      (t := θ) hf (contDiff_curve_theta r φ).contDiffAt
    dsimp only [Function.comp_def] at hc
    rw [(hasDerivAt_curve_theta r θ φ).deriv, iteratedDeriv_two_curve_theta] at hc
    simp only [ContinuousLinearMap.map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hc
    rw [hc]
    ring
  have hid_φ : iteratedDeriv 2 (fun ψ ↦ f (sphericalToCartesian r θ ψ)) φ =
      (r * Real.sin θ) ^ 2 * Hpp - r * Real.sin θ ^ 2 * Lr -
        r * Real.sin θ * Real.cos θ * Lt := by
    have hc := TauCeti.iteratedDeriv_two_comp (f := f) (γ := fun ψ ↦ sphericalToCartesian r θ ψ)
      (t := φ) hf (contDiff_curve_phi r θ).contDiffAt
    dsimp only [Function.comp_def] at hc
    rw [(hasDerivAt_curve_phi r θ φ).deriv, iteratedDeriv_two_curve_phi] at hc
    simp only [map_add, ContinuousLinearMap.map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hc
    rw [hc]
    ring
  have hlap : Δ f (sphericalToCartesian r θ φ) = Hrr + Htt + Hpp := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (sphericalBasis θ φ)]
    dsimp only
    rw [Fin.sum_univ_three]
    simp [iteratedFDeriv_two_apply, sphericalBasis_apply, sphericalVecs, Hrr, Htt, Hpp]
  rw [hlap, hd_r, hd_θ, hgR_val, hgT_val, hid_r, hid_θ, hid_φ]
  field_simp [hr, hθ]
  ring

/-!
## Axisymmetric Reduction and Radial Identity
-/

/-- Radial operator identity `(1 / r²) * d/dr (r² f'(r)) = (1 / r) * d²/dr² (r f(r))`. -/
theorem inv_sq_mul_deriv_sq_mul_deriv {f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f r) :
    (1 / r ^ 2) * deriv (fun r' ↦ r' ^ 2 * deriv f r') r =
      (1 / r) * iteratedDeriv 2 (fun r' ↦ r' * f r') r := by
  have hf_nhds : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ f s :=
    (hf.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp)
  have hf1 : DifferentiableAt ℝ f r := hf_nhds.self_of_nhds
  have hf2 : DifferentiableAt ℝ (deriv f) r :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : deriv (fun r' ↦ r' ^ 2 * deriv f r') r =
      2 * r * deriv f r + r ^ 2 * deriv (deriv f) r := by
    have hmul := ((hasDerivAt_pow 2 r).fun_mul hf2.hasDerivAt).deriv
    simp only [Nat.add_one_sub_one, pow_one] at hmul
    rw [hmul]
    ring
  have h2 : iteratedDeriv 2 (fun r' ↦ r' * f r') r =
      2 * deriv f r + r * deriv (deriv f) r := by
    have hd_nhds : deriv (fun r' ↦ r' * f r') =ᶠ[𝓝 r] fun r' ↦ f r' + r' * deriv f r' := by
      filter_upwards [hf_nhds] with s hs
      have hmul := ((hasDerivAt_id s).fun_mul hs.hasDerivAt).deriv
      simpa using hmul
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_nhds.deriv_eq]
    have hsum : deriv (fun r' ↦ f r' + r' * deriv f r') r =
        deriv f r + (1 * deriv f r + r * deriv (deriv f) r) :=
      (hf1.hasDerivAt.fun_add ((hasDerivAt_id r).fun_mul hf2.hasDerivAt)).deriv
    rw [hsum]
    ring
  rw [h1, h2]
  field_simp [hr]

/-- Axisymmetric Laplacian in spherical coordinates at a point where `f` is locally independent
of `φ`: `(1 / r) ∂²/∂r² (r f) + (1 / (r² sin θ)) ∂/∂θ (sin θ ∂f/∂θ)`. -/
theorem laplacian_sphericalToCartesian_axisymmetric {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r θ φ : ℝ} (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hf : ContDiffAt ℝ 2 f (sphericalToCartesian r θ φ))
    (hφ : ∀ᶠ ψ in 𝓝 φ, f (sphericalToCartesian r θ ψ) = f (sphericalToCartesian r θ φ)) :
    Δ f (sphericalToCartesian r θ φ) =
      (1 / r) * iteratedDeriv 2 (fun r' ↦ r' * f (sphericalToCartesian r' θ φ)) r +
      (1 / (r ^ 2 * Real.sin θ)) *
        deriv (fun θ' ↦ Real.sin θ' * deriv (fun t ↦ f (sphericalToCartesian r t φ)) θ') θ := by
  have hrad : ContDiffAt ℝ 2 (fun s ↦ f (sphericalToCartesian s θ φ)) r :=
    hf.comp r (contDiff_curve_r θ φ).contDiffAt
  have hphi2 : iteratedDeriv 2 (fun ψ ↦ f (sphericalToCartesian r θ ψ)) φ = 0 := by
    have hconst : (fun ψ ↦ f (sphericalToCartesian r θ ψ)) =ᶠ[𝓝 φ]
        fun _ ↦ f (sphericalToCartesian r θ φ) := hφ
    rw [hconst.iteratedDeriv_eq, iteratedDeriv_const]
    simp
  rw [laplacian_sphericalToCartesian hr hθ hf, inv_sq_mul_deriv_sq_mul_deriv hr hrad, hphi2]
  ring

/-- Axisymmetric Laplacian in spherical coordinates for an explicit `(r, θ)` profile `g r θ`. -/
theorem laplacian_sphericalToCartesian_of_axisymmetric {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : ℝ → ℝ → ℝ} {r θ φ : ℝ} (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hf : ContDiffAt ℝ 2 f (sphericalToCartesian r θ φ))
    (hg : ∀ᶠ c in 𝓝 (r, θ, φ), f (sphericalToCartesian c.1 c.2.1 c.2.2) = g c.1 c.2.1) :
    Δ f (sphericalToCartesian r θ φ) =
      (1 / r) * iteratedDeriv 2 (fun r' ↦ r' * g r' θ) r +
      (1 / (r ^ 2 * Real.sin θ)) *
        deriv (fun θ' ↦ Real.sin θ' * deriv (fun t ↦ g r t) θ') θ := by
  have hφ : ∀ᶠ ψ in 𝓝 φ, f (sphericalToCartesian r θ ψ) = f (sphericalToCartesian r θ φ) := by
    have hcont : ContinuousAt (fun ψ : ℝ ↦ (r, θ, ψ)) φ :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [hcont.eventually hg] with ψ hψ
    exact hψ.trans hg.self_of_nhds.symm
  have hr_eq : (fun r' ↦ r' * f (sphericalToCartesian r' θ φ)) =ᶠ[𝓝 r] fun r' ↦ r' * g r' θ := by
    have hcont : ContinuousAt (fun r' : ℝ ↦ (r', θ, φ)) r :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually hg] with r' hr'
    rw [hr']
  have hθ_eq : (fun t ↦ f (sphericalToCartesian r t φ)) =ᶠ[𝓝 θ] fun t ↦ g r t := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (r, t, φ)) θ :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hcont.eventually hg] with t ht
    exact ht
  have hd_θ_eq :
      (fun θ' ↦ Real.sin θ' * deriv (fun t ↦ f (sphericalToCartesian r t φ)) θ') =ᶠ[𝓝 θ]
        fun θ' ↦ Real.sin θ' * deriv (fun t ↦ g r t) θ' := by
    have hopen : ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U, f (sphericalToCartesian r θ' φ) = g r θ' :=
      eventually_iff_exists_mem.mp hθ_eq
    rcases hopen with ⟨U, hU, hUeq⟩
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hθV⟩
    filter_upwards [hVopen.mem_nhds hθV] with θ' hθ'
    have heq' : (fun t ↦ f (sphericalToCartesian r t φ)) =ᶠ[𝓝 θ'] fun t ↦ g r t :=
      Filter.eventually_of_mem (hVopen.mem_nhds hθ') fun t ht ↦ hUeq t (hVU ht)
    rw [heq'.deriv_eq]
  rw [laplacian_sphericalToCartesian_axisymmetric hr hθ hf hφ, hr_eq.iteratedDeriv_eq,
    hd_θ_eq.deriv_eq]

end Papers.arxiv_2210_10942
