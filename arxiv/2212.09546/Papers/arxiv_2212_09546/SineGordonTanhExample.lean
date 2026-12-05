module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Polychrou, "Solutions of the
   Sinh-Gordon and Sine-Gordon equations and applications", arXiv:2212.09546,
   https://arxiv.org/abs/2212.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09546.SineGordonTanh

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Example 4: Hyperbolic-Tangent Sine-Gordon Harmonic Map into the Upper Half-Plane

This module formalizes Section 4, Example 4 (lines 548–612) of Giannis Polychrou,
*Solutions of the Sinh-Gordon and sine-Gordon equations and applications* (`arXiv:2212.09546`),
constructing an explicit Bäcklund pair `(w, θ)` from Corollary 2 and evaluating the resulting
harmonic map `u = R + i S` into the Poincaré upper half-plane:

- **Domain, strip & Bäcklund pair**: `ex4Strip`, `ex4Domain`, `ex4Theta`, `ex4W`,
  `ex4_cor2_parameters`, `isSineGordonSolOn_ex4Theta`, `isSinhSineBacklundPairOn_ex4Domain`,
  `isSinhGordonSolOn_ex4W`.
- **Closed-form Bäcklund integrals**: `backlundIntegralI1_ex4_eq`–`backlundIntegralI4_ex4_eq`.
- **Harmonic map into `ℍ`**: `ex4S`, `ex4R`, `ex4Map`, `ex4S_zero`, `ex4R_zero`,
  `ex4S_eq_backlundHarmonicS`, `ex4R_eq_backlundHarmonicR`, `ex4Map_eq_backlundHarmonicMap`,
  `mapsTo_ex4Map_poincareUpperHalfPlaneSet`, `not_mapsTo_ex4Map_poincareUpperHalfPlaneSet_univ`,
  `correspondsToSinhGordonOn_ex4Map`, `isIsothermalHarmonicMapOn_ex4Map`.

## Source correspondence

- `arXiv:2212.09546`, Section 4, Example 4 (lines 548–612): Corollary 2 specialization
  (`ex4_cor2_parameters`), `(w, θ)` on `ex4Domain` / `ex4Strip`, integrals `I₁`–`I₄`, and the
  harmonic map `u = R + i S` into `{w | 0 < Im w}`.

## Formalization Notes

1. `main.tex:549` prints `γ = δ = 1`, whereas `c(x) = √2 tanh(√2 x)` and `d(y) = -√2 tanh(√2 y)`
   satisfy Corollary 2 for `γ = δ = 1 / 2` (`c'(0)² = 4 = 16 γ²`, `ex4_cor2_parameters`).
2. `main.tex:562` prints `S(0, 0) = 1 / 2`, whereas `main.tex:601–604` satisfies `S(0, 0) = 1`
   (`ex4S_zero`), matching `S₀ = 1` in `ex4S_eq_backlundHarmonicS` and `ex4R_eq_backlundHarmonicR`.
3. `main.tex:576` prints dummy variable `x` instead of `t` in the integrand of `I₃(x)`, and
   `main.tex:585–589` prints prefactor `(2 g² + 2) / f²` in the intermediate `I₄` integral (missing
   `e^{2 I₁(x)} = e^{2 x} f² / (2 g² + 2)` and `√2 f`), while `main.tex:591–597` is exact.
4. `main.tex:611`: `u` maps into `{w | 0 < Im w}` on `ex4Domain` rather than globally on `ℂ`
   (`not_mapsTo_ex4Map_poincareUpperHalfPlaneSet_univ` at `10 * I`), and is an isothermal harmonic
   map corresponding to `w` (`w ≠ 0`) on `{z ∈ ex4Domain | z.im ≠ 0}`.
-/

public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Laplacian Manifold Topology

/-! ### 1. Example 4 Domain, Strip, and Analytic Functions -/

section Example4Setup

private lemma hasDerivAt_sqrt2_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * t) (Real.sqrt 2) x := by
  simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2)

private lemma cosh_two_sqrt2_eq_sinh_sq (s : ℝ) :
    Real.cosh (2 * Real.sqrt 2 * s) = 2 * Real.sinh (Real.sqrt 2 * s) ^ 2 + 1 := by
  rw [show 2 * Real.sqrt 2 * s = 2 * (Real.sqrt 2 * s) by ring, Real.cosh_two_mul]
  linear_combination Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * s)

private lemma cosh_two_sqrt2_eq_cosh_sq (s : ℝ) :
    Real.cosh (2 * Real.sqrt 2 * s) = 2 * Real.cosh (Real.sqrt 2 * s) ^ 2 - 1 := by
  rw [show 2 * Real.sqrt 2 * s = 2 * (Real.sqrt 2 * s) by ring, Real.cosh_two_mul]
  linear_combination -Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * s)

private lemma ofReal_add_I_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
private lemma ofReal_add_I_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

private noncomputable def ex4F (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sinh (Real.sqrt 2 * x) - 2 * Real.cosh (Real.sqrt 2 * x)

private lemma ex4F_neg (x : ℝ) : ex4F x < 0 := by
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hdiff : 0 < Real.cosh (Real.sqrt 2 * x) - Real.sinh (Real.sqrt 2 * x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos (-(Real.sqrt 2 * x))]
  have hpos : 0 < (2 - Real.sqrt 2) * Real.cosh (Real.sqrt 2 * x) +
      Real.sqrt 2 * (Real.cosh (Real.sqrt 2 * x) - Real.sinh (Real.sqrt 2 * x)) := by positivity
  dsimp only [ex4F]; linarith

private lemma ex4F_ne_zero (x : ℝ) : ex4F x ≠ 0 := (ex4F_neg x).ne

private lemma two_le_ex4F_sq (x : ℝ) : 2 ≤ ex4F x ^ 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * x)
  have hid : ex4F x ^ 2 - (2 * Real.sinh (Real.sqrt 2 * x) -
      Real.sqrt 2 * Real.cosh (Real.sqrt 2 * x)) ^ 2 = 2 := by
    dsimp only [ex4F]; ring_nf; rw [hsq2]; linear_combination 2 * hhyp
  linarith [sq_nonneg (2 * Real.sinh (Real.sqrt 2 * x) - Real.sqrt 2 * Real.cosh (Real.sqrt 2 * x))]

private lemma ex4F_sq_eq (x : ℝ) :
    ex4F x ^ 2 = 1 + 3 * Real.cosh (2 * Real.sqrt 2 * x) -
      2 * Real.sqrt 2 * Real.sinh (2 * Real.sqrt 2 * x) := by
  have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * x)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsh2 : Real.sinh (2 * Real.sqrt 2 * x) =
      2 * Real.sinh (Real.sqrt 2 * x) * Real.cosh (Real.sqrt 2 * x) := by
    rw [show 2 * Real.sqrt 2 * x = 2 * (Real.sqrt 2 * x) by ring, Real.sinh_two_mul]
  rw [cosh_two_sqrt2_eq_cosh_sq, hsh2]
  dsimp only [ex4F]; ring_nf; rw [hsq2]; linear_combination -2 * hhyp

private lemma ex4F_sq_sub_two_sinh_sq (x y : ℝ) :
    ex4F x ^ 2 - 2 * Real.sinh (Real.sqrt 2 * y) ^ 2 =
      2 + 3 * Real.cosh (2 * Real.sqrt 2 * x) - Real.cosh (2 * Real.sqrt 2 * y) -
        2 * Real.sqrt 2 * Real.sinh (2 * Real.sqrt 2 * x) := by
  rw [ex4F_sq_eq, cosh_two_sqrt2_eq_sinh_sq y]; ring

private lemma two_cosh_sq_add_cosh_sq (x y : ℝ) :
    2 * (Real.cosh (Real.sqrt 2 * x) ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2) =
      2 + Real.cosh (2 * Real.sqrt 2 * x) + Real.cosh (2 * Real.sqrt 2 * y) := by
  rw [cosh_two_sqrt2_eq_cosh_sq x, cosh_two_sqrt2_eq_cosh_sq y]; ring

/-- Open domain of regularity `{(x, y) ∈ ℂ | 2 sinh²(√2 y) < (√2 sinh(√2 x) - 2 cosh(√2 x))²}`
for the Example 4 sinh-Gordon solution `ex4W` and harmonic map `ex4Map`. -/
@[expose] def ex4Domain : Set ℂ :=
  {z : ℂ | 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 <
    (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2}

lemma ex4Domain_def :
    ex4Domain = {z : ℂ | 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 <
      (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2} :=
  rfl

@[simp, grind =] lemma mem_ex4Domain_iff {z : ℂ} :
    z ∈ ex4Domain ↔ 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 <
      (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2 :=
  Iff.rfl

/-- Openness of `ex4Domain`. -/
theorem isOpen_ex4Domain : IsOpen ex4Domain :=
  isOpen_lt
    (continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_im)).pow 2))
    (((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul continuous_re))).sub
      (continuous_const.mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_re)))).pow 2)

/-- Every real axis point `(x : ℂ)` lies in `ex4Domain`. -/
theorem ofReal_mem_ex4Domain (x : ℝ) : (x : ℂ) ∈ ex4Domain := by
  rw [mem_ex4Domain_iff, ofReal_im, ofReal_re, mul_zero, Real.sinh_zero]
  norm_num; exact lt_of_lt_of_le (by norm_num) (two_le_ex4F_sq x)

private lemma ex4Domain_mem_uIcc_im {x y s : ℝ} (hxy : (x : ℂ) + (y : ℂ) * I ∈ ex4Domain)
    (hs : s ∈ [[(0 : ℝ), y]]) : (x : ℂ) + (s : ℂ) * I ∈ ex4Domain := by
  rw [mem_ex4Domain_iff, ofReal_add_I_re, ofReal_add_I_im] at hxy ⊢
  have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsh_sq : Real.sinh (Real.sqrt 2 * s) ^ 2 ≤ Real.sinh (Real.sqrt 2 * y) ^ 2 := by
    rcases le_total 0 y with hy0 | hy0
    · rw [uIcc_of_le hy0] at hs
      have h0 : 0 ≤ Real.sinh (Real.sqrt 2 * s) := Real.sinh_nonneg_iff.mpr (mul_nonneg hsqrt2 hs.1)
      nlinarith [Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hs.2 hsqrt2)]
    · rw [uIcc_of_ge hy0] at hs
      have h0 : Real.sinh (Real.sqrt 2 * s) ≤ 0 :=
        Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hsqrt2 hs.2)
      nlinarith [Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hs.1 hsqrt2)]
  linarith

/-- Maximal horizontal strip `{z ∈ ℂ | sinh²(√2 z.im) < 1}` uniformly inside `ex4Domain`. -/
@[expose] def ex4Strip : Set ℂ :=
  openComplexRect univ {y : ℝ | Real.sinh (Real.sqrt 2 * y) ^ 2 < 1}

lemma ex4Strip_def :
    ex4Strip = openComplexRect univ {y : ℝ | Real.sinh (Real.sqrt 2 * y) ^ 2 < 1} := rfl

@[simp, grind =] lemma mem_ex4Strip_iff {z : ℂ} :
    z ∈ ex4Strip ↔ Real.sinh (Real.sqrt 2 * z.im) ^ 2 < 1 := by simp [ex4Strip]

/-- Openness of `ex4Strip`. -/
theorem isOpen_ex4Strip : IsOpen ex4Strip :=
  isOpen_openComplexRect isOpen_univ
    (isOpen_lt ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2)
      continuous_const)

/-- The origin `0 : ℂ` lies in `ex4Strip`. -/
theorem zero_mem_ex4Strip : (0 : ℂ) ∈ ex4Strip := by simp

/-- Every point of the horizontal strip `ex4Strip` lies in `ex4Domain`. -/
theorem ex4Strip_subset_ex4Domain : ex4Strip ⊆ ex4Domain := fun z hz ↦ by
  rw [mem_ex4Strip_iff] at hz; rw [mem_ex4Domain_iff]
  change 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 < ex4F z.re ^ 2
  linarith [two_le_ex4F_sq z.re]

/-- Example 4 sine-Gordon solution
`θ(x, y) = 2 arctan((cosh(√2 x) - cosh(√2 y)) / (cosh(√2 x) + cosh(√2 y)))`. -/
@[expose] noncomputable def ex4Theta (z : ℂ) : ℝ :=
  2 * Real.arctan ((Real.cosh (Real.sqrt 2 * z.re) - Real.cosh (Real.sqrt 2 * z.im)) /
    (Real.cosh (Real.sqrt 2 * z.re) + Real.cosh (Real.sqrt 2 * z.im)))

lemma ex4Theta_def :
    ex4Theta = fun z : ℂ ↦ 2 * Real.arctan
      ((Real.cosh (Real.sqrt 2 * z.re) - Real.cosh (Real.sqrt 2 * z.im)) /
        (Real.cosh (Real.sqrt 2 * z.re) + Real.cosh (Real.sqrt 2 * z.im))) := rfl

@[simp, grind =] lemma ex4Theta_apply (z : ℂ) :
    ex4Theta z = 2 * Real.arctan
      ((Real.cosh (Real.sqrt 2 * z.re) - Real.cosh (Real.sqrt 2 * z.im)) /
        (Real.cosh (Real.sqrt 2 * z.re) + Real.cosh (Real.sqrt 2 * z.im))) := rfl

private noncomputable def ex4T (z : ℂ) : ℝ :=
  Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) / ex4F z.re

/-- Example 4 sinh-Gordon solution `w(x, y) = log((1 + T) / (1 - T))` where
`T(x, y) = √2 sinh(√2 y) / (√2 sinh(√2 x) - 2 cosh(√2 x))`. -/
@[expose] noncomputable def ex4W (z : ℂ) : ℝ :=
  Real.log ((1 + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
      (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re))) /
    (1 - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
      (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re))))

lemma ex4W_def :
    ex4W = fun z : ℂ ↦ Real.log ((1 + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
        (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re))) /
      (1 - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
        (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)))) :=
  rfl

@[simp, grind =] lemma ex4W_apply (z : ℂ) :
    ex4W z = Real.log ((1 + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
        (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re))) /
      (1 - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
        (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)))) :=
  rfl

private lemma ex4W_eq_ex4T (z : ℂ) : ex4W z = Real.log ((1 + ex4T z) / (1 - ex4T z)) := rfl

private lemma sin_two_arctan (a : ℝ) : Real.sin (2 * Real.arctan a) = 2 * a / (1 + a ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hsq : Real.sqrt (1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, hsq]; ring

private lemma cos_two_arctan (a : ℝ) :
    Real.cos (2 * Real.arctan a) = (1 - a ^ 2) / (1 + a ^ 2) := by
  have h1a : 1 + a ^ 2 ≠ 0 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  field_simp [h1a]; ring

private lemma tanh_log_sub_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.tanh (Real.log u - Real.log v) = (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) := by
  have hdiv : u / v ≠ 0 := div_ne_zero hu.ne' hv.ne'
  have hq : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_sub,
    Real.exp_log hu, Real.exp_log hv, Real.exp_neg, Real.exp_sub, Real.exp_log hu, Real.exp_log hv]
  field_simp [hu.ne', hv.ne', hdiv, hq]

/-- Half-angle tangent identity for `ex4Theta` (`main.tex:556`). -/
theorem tan_half_ex4Theta (z : ℂ) :
    Real.tan (ex4Theta z / 2) =
      (Real.cosh (Real.sqrt 2 * z.re) - Real.cosh (Real.sqrt 2 * z.im)) /
        (Real.cosh (Real.sqrt 2 * z.re) + Real.cosh (Real.sqrt 2 * z.im)) := by
  rw [ex4Theta_apply, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]

/-- Sine identity `sin(ex4Theta z) = (cosh²(√2 x) - cosh²(√2 y)) / (cosh²(√2 x) + cosh²(√2 y))`.
-/
theorem sin_ex4Theta (z : ℂ) :
    Real.sin (ex4Theta z) =
      (Real.cosh (Real.sqrt 2 * z.re) ^ 2 - Real.cosh (Real.sqrt 2 * z.im) ^ 2) /
        (Real.cosh (Real.sqrt 2 * z.re) ^ 2 + Real.cosh (Real.sqrt 2 * z.im) ^ 2) := by
  set cx := Real.cosh (Real.sqrt 2 * z.re); set cy := Real.cosh (Real.sqrt 2 * z.im)
  have hsum : cx + cy ≠ 0 := (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  have hq : cx ^ 2 + cy ^ 2 ≠ 0 := by positivity
  have h1a : 1 + ((cx - cy) / (cx + cy)) ^ 2 ≠ 0 := by positivity
  rw [ex4Theta_apply, sin_two_arctan]; field_simp [hsum, hq, h1a]; ring

/-- Cosine identity `cos(ex4Theta z) = 2 cosh(√2 x) cosh(√2 y) / (cosh²(√2 x) + cosh²(√2 y))`. -/
theorem cos_ex4Theta (z : ℂ) :
    Real.cos (ex4Theta z) =
      2 * Real.cosh (Real.sqrt 2 * z.re) * Real.cosh (Real.sqrt 2 * z.im) /
        (Real.cosh (Real.sqrt 2 * z.re) ^ 2 + Real.cosh (Real.sqrt 2 * z.im) ^ 2) := by
  set cx := Real.cosh (Real.sqrt 2 * z.re); set cy := Real.cosh (Real.sqrt 2 * z.im)
  have hsum : cx + cy ≠ 0 := (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  have hq : cx ^ 2 + cy ^ 2 ≠ 0 := by positivity
  have h1a : 1 + ((cx - cy) / (cx + cy)) ^ 2 ≠ 0 := by positivity
  rw [ex4Theta_apply, cos_two_arctan]; field_simp [hsum, hq, h1a]; ring

/-- Strict positivity of `cos(ex4Theta z)` everywhere on `ℂ`. -/
theorem cos_ex4Theta_pos (z : ℂ) : 0 < Real.cos (ex4Theta z) := by
  rw [cos_ex4Theta]
  exact div_pos (mul_pos (mul_pos two_pos (Real.cosh_pos _)) (Real.cosh_pos _)) (by positivity)

private lemma ex4T_abs_lt_one {z : ℂ} (hz : z ∈ ex4Domain) : |ex4T z| < 1 := by
  have hdom := mem_ex4Domain_iff.mp hz
  change 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 < ex4F z.re ^ 2 at hdom
  have hsq : ex4T z ^ 2 < 1 := by
    dsimp only [ex4T]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact (div_lt_one (sq_pos_of_ne_zero (ex4F_ne_zero z.re))).mpr hdom
  rw [abs_lt]; constructor <;> nlinarith

/-- On the real axis `y = 0`, `ex4W (x : ℂ) = 0`. -/
theorem ex4W_ofReal (x : ℝ) : ex4W (x : ℂ) = 0 := by simp [ex4W]

/-- Half-argument hyperbolic tangent identity for `ex4W` on `ex4Domain` (`main.tex:560`). -/
theorem tanh_half_ex4W {z : ℂ} (hz : z ∈ ex4Domain) :
    Real.tanh (ex4W z / 2) =
      Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) /
        (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) := by
  have ht := abs_lt.mp (ex4T_abs_lt_one hz)
  have hpos : 0 < (1 + ex4T z) / (1 - ex4T z) := div_pos (by linarith) (by linarith)
  have h1t : 1 - ex4T z ≠ 0 := by linarith
  have h1pt : 1 + ex4T z ≠ 0 := by linarith
  rw [ex4W_eq_ex4T]
  change Real.tanh (Real.log ((1 + ex4T z) / (1 - ex4T z)) / 2) = ex4T z
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he2 : Real.exp (Real.log ((1 + ex4T z) / (1 - ex4T z)) / 2) ^ 2 =
      (1 + ex4T z) / (1 - ex4T z) := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hpos]
  have hne : Real.exp (Real.log ((1 + ex4T z) / (1 - ex4T z)) / 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hne]; rw [he2]; field_simp [h1t, h1pt]; ring

private lemma exp_ex4W_eq {z : ℂ} (hz : z ∈ ex4Domain) :
    Real.exp (ex4W z) =
      (ex4F z.re + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im)) /
        (ex4F z.re - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im)) := by
  have ht := abs_lt.mp (ex4T_abs_lt_one hz)
  have hpos : 0 < (1 + ex4T z) / (1 - ex4T z) := div_pos (by linarith) (by linarith)
  have hf_ne : ex4F z.re ≠ 0 := ex4F_ne_zero z.re
  have hden_ne : ex4F z.re ^ 2 - 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 ≠ 0 :=
    (sub_pos.mpr (mem_ex4Domain_iff.mp hz)).ne'
  set a := ex4F z.re; set b := Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im)
  have hb2 : b ^ 2 = 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 := by
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h1t : 1 - b / a ≠ 0 := by change 1 - ex4T z ≠ 0; linarith
  have hm : a - b ≠ 0 :=
    (mul_ne_zero_iff.mp
      (by rw [show (a + b) * (a - b) = a ^ 2 - b ^ 2 by ring, hb2]; exact hden_ne)).2
  rw [ex4W_eq_ex4T, Real.exp_log hpos]
  change (1 + b / a) / (1 - b / a) = (a + b) / (a - b)
  field_simp [hf_ne, h1t, hm]

/-- Closed rational-hyperbolic formula for `sinh(ex4W z)` on `ex4Domain`. -/
theorem sinh_ex4W {z : ℂ} (hz : z ∈ ex4Domain) :
    Real.sinh (ex4W z) =
      2 * Real.sqrt 2 *
          (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) *
          Real.sinh (Real.sqrt 2 * z.im) /
        ((Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2 -
          2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2) := by
  set a := ex4F z.re; set b := Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im)
  have hb2 : b ^ 2 = 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 := by
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have ha2_b2 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [hb2]; exact (sub_pos.mpr (mem_ex4Domain_iff.mp hz)).ne'
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp
    (by rw [show (a + b) * (a - b) = a ^ 2 - b ^ 2 by ring]; exact ha2_b2)
  rw [Real.sinh_eq, Real.exp_neg, exp_ex4W_eq hz]
  change ((a + b) / (a - b) - ((a + b) / (a - b))⁻¹) / 2 =
    2 * Real.sqrt 2 * a * Real.sinh (Real.sqrt 2 * z.im) /
      (a ^ 2 - 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2)
  rw [← hb2]; field_simp [hp, hm, ha2_b2]; dsimp only [b]; ring

/-- Closed rational-hyperbolic formula for `cosh(ex4W z)` on `ex4Domain`. -/
theorem cosh_ex4W {z : ℂ} (hz : z ∈ ex4Domain) :
    Real.cosh (ex4W z) =
      ((Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2 +
          2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2) /
        ((Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2 -
          2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2) := by
  set a := ex4F z.re; set b := Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im)
  have hb2 : b ^ 2 = 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2 := by
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have ha2_b2 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [hb2]; exact (sub_pos.mpr (mem_ex4Domain_iff.mp hz)).ne'
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp
    (by rw [show (a + b) * (a - b) = a ^ 2 - b ^ 2 by ring]; exact ha2_b2)
  rw [Real.cosh_eq, Real.exp_neg, exp_ex4W_eq hz]
  change ((a + b) / (a - b) + ((a + b) / (a - b))⁻¹) / 2 =
    (a ^ 2 + 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2) /
      (a ^ 2 - 2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2)
  rw [← hb2]; field_simp [hp, hm, ha2_b2]; ring

end Example4Setup

/-! ### 2. Corollary 2 Parameters, Sine-Gordon, Bäcklund Pair, and Sinh-Gordon -/

section Example4GordonAndBacklund

private lemma hasDerivAt_ex4_c (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * Real.tanh (Real.sqrt 2 * t))
      (2 / Real.cosh (Real.sqrt 2 * x) ^ 2) x := by
  have hd := ((Real.hasDerivAt_tanh (Real.sqrt 2 * x)).comp x
    (hasDerivAt_sqrt2_mul x)).const_mul (Real.sqrt 2)
  refine hd.congr_deriv ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hch : Real.cosh (Real.sqrt 2 * x) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hch]; linear_combination hsq2

/-- **Example 4 Corollary 2 specialization (`main.tex:549–553`)**:
`c(x) = √2 tanh(√2 x)` and `d(y) = -√2 tanh(√2 y)` satisfy the repaired Corollary 2 ODEs for
`γ = δ = 1 / 2` (whereas the prose value `γ = δ = 1` would give `c'(0)² = 16`, not `4`), and
satisfy the compatibility bound `-1 < (c'(x) + d'(y)) / (c(x)² + d(y)² - 4) < 1`. -/
theorem ex4_cor2_parameters :
    let c : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.tanh (Real.sqrt 2 * x)
    let d : ℝ → ℝ := fun y ↦ -Real.sqrt 2 * Real.tanh (Real.sqrt 2 * y)
    let γ : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    c 0 = 0 ∧ d 0 = 0 ∧ deriv c 0 = 2 ∧ deriv d 0 = -2 ∧
      deriv c 0 ^ 2 = 16 * γ ^ 2 ∧ deriv d 0 ^ 2 = 16 * δ ^ 2 ∧
      deriv c 0 ^ 2 ≠ 16 * (1 : ℝ) ^ 2 ∧ deriv c 0 ≠ 4 ∧
      (∀ x : ℝ, deriv c x ^ 2 =
        c x ^ 4 - 4 * (1 + γ ^ 2 - δ ^ 2) * c x ^ 2 + 16 * γ ^ 2) ∧
      (∀ y : ℝ, deriv d y ^ 2 =
        d y ^ 4 - 4 * (1 + δ ^ 2 - γ ^ 2) * d y ^ 2 + 16 * δ ^ 2) ∧
      (∀ x y : ℝ, c x ^ 2 + d y ^ 2 - 4 < 0 ∧
        (deriv c x + deriv d y) / (c x ^ 2 + d y ^ 2 - 4) ∈ Ioo (-1 : ℝ) 1 ∧
        (deriv c x + deriv d y) / (c x ^ 2 + d y ^ 2 - 4) =
          Real.tanh (Real.log (Real.cosh (Real.sqrt 2 * x)) -
            Real.log (Real.cosh (Real.sqrt 2 * y)))) := by
  intro c d γ δ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_der : ∀ x : ℝ, deriv c x = 2 - c x ^ 2 := fun x ↦ by
    rw [(hasDerivAt_ex4_c x).deriv]; dsimp only [c]; rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh (Real.sqrt 2 * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * x)
    field_simp [hch]; rw [hsq2]; linear_combination -2 * hhyp
  have hc_has : ∀ x : ℝ, HasDerivAt c (2 - c x ^ 2) x := fun x ↦
    (hasDerivAt_ex4_c x).congr_deriv (by rw [← (hasDerivAt_ex4_c x).deriv, hc_der x])
  have hd_neg : d = -c := funext fun t ↦ by simp [c, d]
  have hd_der : ∀ y : ℝ, deriv d y = d y ^ 2 - 2 := fun y ↦ by
    rw [hd_neg, (hc_has y).neg.deriv]; simp [c]
  have hc0 : deriv c 0 = 2 := by rw [hc_der 0]; simp [c]
  have hd0 : deriv d 0 = -2 := by rw [hd_der 0]; simp [d]
  refine ⟨by simp [c], by simp [d], hc0, hd0, by rw [hc0]; norm_num [γ],
    by rw [hd0]; norm_num [δ], by rw [hc0]; norm_num, by rw [hc0]; norm_num,
    fun x ↦ by rw [hc_der x]; dsimp only [γ, δ]; ring,
    fun y ↦ by rw [hd_der y]; dsimp only [γ, δ]; ring, fun x y ↦ ?_⟩
  have hcx2 : c x ^ 2 = 2 - 2 / Real.cosh (Real.sqrt 2 * x) ^ 2 := by
    linarith [hc_der x, (hasDerivAt_ex4_c x).deriv]
  have hdy2 : d y ^ 2 = 2 - 2 / Real.cosh (Real.sqrt 2 * y) ^ 2 := by
    have h1 : deriv d y = -(2 / Real.cosh (Real.sqrt 2 * y) ^ 2) := by
      rw [hd_neg, (hc_has y).neg.deriv, ← (hc_has y).deriv, ← (hasDerivAt_ex4_c y).deriv]
    linarith [hd_der y]
  have hcx : Real.cosh (Real.sqrt 2 * x) ≠ 0 := (Real.cosh_pos _).ne'
  have hcy : Real.cosh (Real.sqrt 2 * y) ≠ 0 := (Real.cosh_pos _).ne'
  have hlt : c x ^ 2 + d y ^ 2 - 4 < 0 := by
    linarith [hcx2, hdy2, div_pos two_pos (sq_pos_of_ne_zero hcx),
      div_pos two_pos (sq_pos_of_ne_zero hcy)]
  have hq : Real.cosh (Real.sqrt 2 * x) ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2 ≠ 0 := by positivity
  have hratio : (deriv c x + deriv d y) / (c x ^ 2 + d y ^ 2 - 4) =
      Real.tanh (Real.log (Real.cosh (Real.sqrt 2 * x)) -
        Real.log (Real.cosh (Real.sqrt 2 * y))) := by
    rw [tanh_log_sub_log (Real.cosh_pos _) (Real.cosh_pos _), div_eq_div_iff hlt.ne hq,
      hc_der x, hd_der y, hcx2, hdy2]
    field_simp [hcx, hcy]; ring
  exact ⟨hlt, by rw [hratio]; exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, hratio⟩

private lemma contDiffOn_ex4Theta {n : WithTop ℕ∞} : ContDiffOn ℝ n ex4Theta univ := by
  have hnum : ContDiff ℝ n (fun z : ℂ ↦
      Real.cosh (Real.sqrt 2 * z.re) - Real.cosh (Real.sqrt 2 * z.im)) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul reCLM.contDiff)).sub
      (Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff))
  have hden : ContDiff ℝ n (fun z : ℂ ↦
      Real.cosh (Real.sqrt 2 * z.re) + Real.cosh (Real.sqrt 2 * z.im)) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul reCLM.contDiff)).add
      (Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff))
  have hdiv : ContDiff ℝ n (fun z : ℂ ↦
      (Real.cosh (Real.sqrt 2 * z.re) - Real.cosh (Real.sqrt 2 * z.im)) /
        (Real.cosh (Real.sqrt 2 * z.re) + Real.cosh (Real.sqrt 2 * z.im))) :=
    hnum.div hden fun z ↦ (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  exact (contDiff_const.mul (Real.contDiff_arctan.comp hdiv)).contDiffOn

/-- **Example 4 sine-Gordon theorem (`main.tex:554–557`)**: `ex4Theta` solves `Δ θ = -2 sin(2 θ)`
everywhere on `ℂ`. -/
theorem isSineGordonSolOn_ex4Theta : IsSineGordonSolOn 2 univ ex4Theta := by
  let C : ℝ → ℝ := fun x ↦ Real.log (Real.cosh (Real.sqrt 2 * x))
  let D : ℝ → ℝ := fun y ↦ -Real.log (Real.cosh (Real.sqrt 2 * y))
  have hC_cd : ContDiffOn ℝ 3 C univ := fun x _ ↦ by
    have hch : ContDiffAt ℝ 3 (fun t : ℝ ↦ Real.cosh (Real.sqrt 2 * t)) x :=
      (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt
    exact (((Real.contDiffAt_log (n := 3)).mpr
      (Real.cosh_pos (Real.sqrt 2 * x)).ne').comp x hch).contDiffWithinAt
  have hC_der : ∀ x : ℝ, HasDerivAt C (Real.sqrt 2 * Real.tanh (Real.sqrt 2 * x)) x := fun x ↦
    ((Real.hasDerivAt_log_cosh (Real.sqrt 2 * x)).comp x
      (hasDerivAt_sqrt2_mul x)).congr_deriv (mul_comm _ _)
  have hD_der : ∀ y : ℝ, HasDerivAt D (-Real.sqrt 2 * Real.tanh (Real.sqrt 2 * y)) y := fun y ↦
    ((hC_der y).neg).congr_deriv (by ring)
  have hC_der2 : ∀ x : ℝ, deriv (deriv C) x = 2 / Real.cosh (Real.sqrt 2 * x) ^ 2 := fun x ↦ by
    rw [show deriv C = fun t ↦ Real.sqrt 2 * Real.tanh (Real.sqrt 2 * t) from
      funext fun t ↦ (hC_der t).deriv]
    exact (hasDerivAt_ex4_c x).deriv
  have hD_der2 : ∀ y : ℝ, deriv (deriv D) y = -2 / Real.cosh (Real.sqrt 2 * y) ^ 2 := fun y ↦ by
    have hfn : deriv D = -(fun t ↦ Real.sqrt 2 * Real.tanh (Real.sqrt 2 * t)) :=
      funext fun t ↦ by rw [(hD_der t).deriv]; simp
    rw [hfn, (hasDerivAt_ex4_c y).neg.deriv]; ring
  have hsin_eq : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ),
      Real.sin (ex4Theta ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y) := fun x _ y _ ↦ by
    rw [sin_ex4Theta, ofReal_add_I_re, ofReal_add_I_im]
    exact (tanh_log_sub_log (Real.cosh_pos _) (Real.cosh_pos _)).symm
  have hode : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ),
      deriv (deriv C) x + deriv (deriv D) y =
        (deriv C x ^ 2 + deriv D y ^ 2 - 4) * Real.tanh (C x + D y) := fun x _ y _ ↦ by
    rw [hC_der2 x, hD_der2 y, (hC_der x).deriv, (hD_der y).deriv]
    change _ = _ * Real.tanh (Real.log (Real.cosh (Real.sqrt 2 * x)) -
      Real.log (Real.cosh (Real.sqrt 2 * y)))
    rw [tanh_log_sub_log (Real.cosh_pos _) (Real.cosh_pos _), Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh]
    set cx := Real.cosh (Real.sqrt 2 * x); set sx := Real.sinh (Real.sqrt 2 * x)
    set cy := Real.cosh (Real.sqrt 2 * y); set sy := Real.sinh (Real.sqrt 2 * y)
    have hcx : cx ≠ 0 := (Real.cosh_pos _).ne'; have hcy : cy ≠ 0 := (Real.cosh_pos _).ne'
    have hq : cx ^ 2 + cy ^ 2 ≠ 0 := by positivity
    have hhypx := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * x)
    have hhypy := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * y)
    field_simp [hcx, hcy, hq]
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num),
      show sx ^ 2 = cx ^ 2 - 1 by linarith, show sy ^ 2 = cy ^ 2 - 1 by linarith]
    ring
  have hsol := isSineGordonSolOn_tanh_ansatz_of_odes isOpen_univ isOpen_univ hC_cd hC_cd.neg
    ((contDiffOn_ex4Theta (n := 2)).mono (subset_univ _)) (fun x _ y _ ↦ (cos_ex4Theta_pos _).ne')
    hsin_eq hode
  rwa [show openComplexRect (univ : Set ℝ) univ = univ by ext z; simp] at hsol

private lemma contDiffOn_ex4W {n : WithTop ℕ∞} : ContDiffOn ℝ n ex4W ex4Domain := by
  have hT : ContDiff ℝ n ex4T :=
    (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul imCLM.contDiff))).div
      ((contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff))).sub
        (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul reCLM.contDiff))))
      fun z ↦ ex4F_ne_zero z.re
  intro z hz
  have ht := abs_lt.mp (ex4T_abs_lt_one hz)
  have hpos : 0 < (1 + ex4T z) / (1 - ex4T z) := div_pos (by linarith) (by linarith)
  have hq : ContDiffAt ℝ n (fun ζ : ℂ ↦ (1 + ex4T ζ) / (1 - ex4T ζ)) z :=
    (contDiffAt_const.add hT.contDiffAt).div (contDiffAt_const.sub hT.contDiffAt) (by linarith)
  exact ((Real.contDiffAt_log.mpr hpos.ne').comp z hq).contDiffWithinAt

private lemma hasDerivAt_ex4F (x : ℝ) :
    HasDerivAt ex4F
      (2 * (Real.cosh (Real.sqrt 2 * x) - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * x))) x := by
  have hsh := ((Real.hasDerivAt_sinh _).comp x (hasDerivAt_sqrt2_mul x)).const_mul (Real.sqrt 2)
  have hch := ((Real.hasDerivAt_cosh _).comp x (hasDerivAt_sqrt2_mul x)).const_mul 2
  refine (hsh.sub hch).congr_deriv ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change Real.sqrt 2 * (Real.cosh (Real.sqrt 2 * x) * Real.sqrt 2) -
    2 * (Real.sinh (Real.sqrt 2 * x) * Real.sqrt 2) = _
  linear_combination Real.cosh (Real.sqrt 2 * x) * hsq2

private lemma partial_ex4Theta (z : ℂ) :
    partialX ex4Theta z =
      2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) * Real.cosh (Real.sqrt 2 * z.im) /
        (Real.cosh (Real.sqrt 2 * z.re) ^ 2 + Real.cosh (Real.sqrt 2 * z.im) ^ 2) ∧
    partialY ex4Theta z =
      -2 * Real.sqrt 2 * Real.cosh (Real.sqrt 2 * z.re) * Real.sinh (Real.sqrt 2 * z.im) /
        (Real.cosh (Real.sqrt 2 * z.re) ^ 2 + Real.cosh (Real.sqrt 2 * z.im) ^ 2) := by
  have hθd : DifferentiableAt ℝ ex4Theta z :=
    (contDiffOn_ex4Theta (n := 1) |>.contDiffAt univ_mem).differentiableAt one_ne_zero
  set sx := Real.sinh (Real.sqrt 2 * z.re); set cx := Real.cosh (Real.sqrt 2 * z.re)
  set sy := Real.sinh (Real.sqrt 2 * z.im); set cy := Real.cosh (Real.sqrt 2 * z.im)
  have hsum : cx + cy ≠ 0 := (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne'
  have hq : cx ^ 2 + cy ^ 2 ≠ 0 := by positivity
  have h1a : 1 + ((cx - cy) / (cx + cy)) ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [partialX_eq_deriv hθd]
    have hslice : (fun r : ℝ ↦ ex4Theta ((r : ℂ) + (z.im : ℂ) * I)) = fun r : ℝ ↦
        2 * Real.arctan ((Real.cosh (Real.sqrt 2 * r) - cy) /
          (Real.cosh (Real.sqrt 2 * r) + cy)) := by ext r; simp [ex4Theta, cy]
    have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt 2 * r)) (sx * Real.sqrt 2) z.re :=
      (Real.hasDerivAt_cosh _).comp z.re (hasDerivAt_sqrt2_mul z.re)
    have hd := (((hch.sub_const cy).div (hch.add_const cy) hsum).arctan).const_mul 2
    have hcx_eq : Real.cosh (Real.sqrt 2 * z.re) = cx := rfl
    simp only [Pi.div_apply] at hd
    rw [hslice, hd.deriv, hcx_eq]; field_simp [hsum, hq, h1a]; ring
  · rw [partialY_eq_deriv hθd]
    have hslice : (fun r : ℝ ↦ ex4Theta ((z.re : ℂ) + (r : ℂ) * I)) = fun r : ℝ ↦
        2 * Real.arctan ((cx - Real.cosh (Real.sqrt 2 * r)) /
          (cx + Real.cosh (Real.sqrt 2 * r))) := by ext r; simp [ex4Theta, cx]
    have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt 2 * r)) (sy * Real.sqrt 2) z.im :=
      (Real.hasDerivAt_cosh _).comp z.im (hasDerivAt_sqrt2_mul z.im)
    have hd := (((hch.const_sub cx).div (hch.const_add cx) hsum).arctan).const_mul 2
    have hcy_eq : Real.cosh (Real.sqrt 2 * z.im) = cy := rfl
    simp only [Pi.div_apply] at hd
    rw [hslice, hd.deriv, hcy_eq]; field_simp [hsum, hq, h1a]; ring

private lemma partial_ex4W {z : ℂ} (hz : z ∈ ex4Domain) :
    partialX ex4W z =
      -4 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) *
          (Real.cosh (Real.sqrt 2 * z.re) - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re)) /
        ((Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2 -
          2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2) ∧
    partialY ex4W z =
      4 * (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) *
          Real.cosh (Real.sqrt 2 * z.im) /
        ((Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re) - 2 * Real.cosh (Real.sqrt 2 * z.re)) ^ 2 -
          2 * Real.sinh (Real.sqrt 2 * z.im) ^ 2) := by
  have hwd : DifferentiableAt ℝ ex4W z :=
    (contDiffOn_ex4W (n := 1) |>.contDiffAt (isOpen_ex4Domain.mem_nhds hz)).differentiableAt
      one_ne_zero
  set sx := Real.sinh (Real.sqrt 2 * z.re); set cx := Real.cosh (Real.sqrt 2 * z.re)
  set sy := Real.sinh (Real.sqrt 2 * z.im); set cy := Real.cosh (Real.sqrt 2 * z.im)
  set f := ex4F z.re
  have hf_ne : f ≠ 0 := ex4F_ne_zero z.re
  have hp_ne : f ^ 2 - 2 * sy ^ 2 ≠ 0 := (sub_pos.mpr (mem_ex4Domain_iff.mp hz)).ne'
  have ht := abs_lt.mp (ex4T_abs_lt_one hz)
  have h1t : 1 - ex4T z ≠ 0 := by linarith
  have h1pt : 1 + ex4T z ≠ 0 := by linarith
  have hq_pos : 0 < (1 + ex4T z) / (1 - ex4T z) := div_pos (by linarith) (by linarith)
  have hlog_deriv : ∀ {φ : ℝ → ℝ} {φ' x₀ : ℝ}, HasDerivAt φ φ' x₀ → φ x₀ = ex4T z →
      HasDerivAt (fun r : ℝ ↦ Real.log ((1 + φ r) / (1 - φ r)))
        (2 * φ' / (1 - ex4T z ^ 2)) x₀ := by
    intro φ φ' x₀ hφ hφ0
    refine (((hφ.const_add 1).div (hφ.const_sub 1) (by simp only [hφ0]; exact h1t)).log
      (by simp only [Pi.div_apply, hφ0]; exact hq_pos.ne')).congr_deriv ?_
    simp only [Pi.div_apply, hφ0]
    have h1t2 : 1 - ex4T z ^ 2 ≠ 0 := by nlinarith
    field_simp [h1t, h1pt, h1t2]; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq2
  refine ⟨?_, ?_⟩
  · rw [partialX_eq_deriv hwd]
    have hslice : (fun r : ℝ ↦ ex4W ((r : ℂ) + (z.im : ℂ) * I)) = fun r : ℝ ↦
        Real.log ((1 + Real.sqrt 2 * sy / ex4F r) / (1 - Real.sqrt 2 * sy / ex4F r)) := by
      ext r; simp [ex4W, ex4F, sy]
    have hT_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt 2 * sy / ex4F r)
        (-(Real.sqrt 2 * sy) * (2 * (cx - Real.sqrt 2 * sx)) / f ^ 2) z.re := by
      refine ((hasDerivAt_const z.re (Real.sqrt 2 * sy)).div (hasDerivAt_ex4F z.re)
        hf_ne).congr_deriv ?_
      change (0 * f - Real.sqrt 2 * sy * _) / f ^ 2 = _; ring
    rw [hslice, (hlog_deriv hT_d rfl).deriv]; dsimp only [ex4T]
    change 2 * (-(Real.sqrt 2 * sy) * (2 * (cx - Real.sqrt 2 * sx)) / f ^ 2) /
        (1 - (Real.sqrt 2 * sy / f) ^ 2) =
      -4 * Real.sqrt 2 * sy * (cx - Real.sqrt 2 * sx) / (f ^ 2 - 2 * sy ^ 2)
    field_simp [hf_ne, hp_ne]; ring_nf; rw [hsq3, hsq2]; ring
  · rw [partialY_eq_deriv hwd]
    have hslice : (fun r : ℝ ↦ ex4W ((z.re : ℂ) + (r : ℂ) * I)) = fun r : ℝ ↦
        Real.log ((1 + Real.sqrt 2 * Real.sinh (Real.sqrt 2 * r) / f) /
          (1 - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * r) / f)) := by ext r; simp [ex4W, ex4F, f]
    have hT_d : HasDerivAt (fun r : ℝ ↦ Real.sqrt 2 * Real.sinh (Real.sqrt 2 * r) / f)
        (2 * cy / f) z.im := by
      refine ((((Real.hasDerivAt_sinh _).comp z.im (hasDerivAt_sqrt2_mul z.im)).const_mul
        (Real.sqrt 2)).div_const f).congr_deriv ?_
      change Real.sqrt 2 * (cy * Real.sqrt 2) / f = 2 * cy / f
      rw [show Real.sqrt 2 * (cy * Real.sqrt 2) = Real.sqrt 2 ^ 2 * cy by ring, hsq2]
    rw [hslice, (hlog_deriv hT_d rfl).deriv]; dsimp only [ex4T]
    change 2 * (2 * cy / f) / (1 - (Real.sqrt 2 * sy / f) ^ 2) =
      4 * f * cy / (f ^ 2 - 2 * sy ^ 2)
    field_simp [hf_ne, hp_ne]; ring_nf; rw [hsq2]; ring

/-- **Example 4 Bäcklund pair (`main.tex:558–560`)**: `(ex4W, ex4Theta)` satisfies the first-order
Bäcklund system `IsSinhSineBacklundPairOn ex4Domain ex4W ex4Theta`. -/
theorem isSinhSineBacklundPairOn_ex4Domain :
    IsSinhSineBacklundPairOn ex4Domain ex4W ex4Theta := by
  refine ⟨isOpen_ex4Domain, contDiffOn_ex4W, contDiffOn_ex4Theta.mono (subset_univ _), ?_⟩
  intro z hz
  obtain ⟨hwx, hwy⟩ := partial_ex4W hz
  obtain ⟨hθx, hθy⟩ := partial_ex4Theta z
  rw [hwx, hwy, hθx, hθy, sinh_ex4W hz, cosh_ex4W hz, sin_ex4Theta, cos_ex4Theta]
  set sx := Real.sinh (Real.sqrt 2 * z.re); set cx := Real.cosh (Real.sqrt 2 * z.re)
  set sy := Real.sinh (Real.sqrt 2 * z.im); set cy := Real.cosh (Real.sqrt 2 * z.im)
  set f := Real.sqrt 2 * sx - 2 * cx
  set p := f ^ 2 - 2 * sy ^ 2; set q := cx ^ 2 + cy ^ 2
  have hp_ne : p ≠ 0 := (sub_pos.mpr (mem_ex4Domain_iff.mp hz)).ne'
  have hq_ne : q ≠ 0 := by positivity
  have hhypx := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * z.re)
  have hhypy := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * z.im)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsx2 : sx ^ 2 = cx ^ 2 - 1 := by linarith
  have hsx3 : sx ^ 3 = sx * (cx ^ 2 - 1) := by linear_combination sx * hsx2
  have hsy2 : sy ^ 2 = cy ^ 2 - 1 := by linarith
  have hsy3 : sy ^ 3 = sy * (cy ^ 2 - 1) := by linear_combination sy * hsy2
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq2
  refine ⟨?_, ?_⟩
  · field_simp [hp_ne, hq_ne]; dsimp only [p, q, f]; ring_nf; rw [hsq2, hsx2, hsy3]; ring
  · field_simp [hp_ne, hq_ne]; dsimp only [p, q, f]; ring_nf
    rw [hsq3, hsq2, hsx3, hsx2, hsy2]; ring

/-- **Example 4 sinh-Gordon theorem (`main.tex:558–560`)**: `ex4W` solves `Δ w = 2 sinh(2 w)` on
the open domain `ex4Domain`. -/
theorem isSinhGordonSolOn_ex4W : IsSinhGordonSolOn 2 ex4Domain ex4W :=
  isSinhSineBacklundPairOn_ex4Domain.isSinhGordonSolOn contDiffOn_ex4W
    (contDiffOn_ex4Theta.mono (subset_univ _))

end Example4GordonAndBacklund

/-! ### 3. Closed-Form Bäcklund Integrals (`I₁`–`I₄`, `main.tex:563–599`) -/

section Example4Integrals

private lemma tanh_div_sqrt2_mem_Ioo (t : ℝ) :
    Real.tanh (Real.sqrt 2 * t) / Real.sqrt 2 ∈ Ioo (-1 : ℝ) 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hlt := Real.tanh_lt_one (Real.sqrt 2 * t)
  have hgt := Real.neg_one_lt_tanh (Real.sqrt 2 * t)
  exact ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_one hpos).mpr (by linarith)⟩

private lemma sqrt2_cosh_add_sinh_pos (t : ℝ) :
    0 < Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t) + Real.sinh (Real.sqrt 2 * t) := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hch : 0 < Real.cosh (Real.sqrt 2 * t) := Real.cosh_pos _
  have hsum : 0 < Real.cosh (Real.sqrt 2 * t) + Real.sinh (Real.sqrt 2 * t) := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos (Real.sqrt 2 * t)]
  linarith [mul_pos (sub_pos.mpr h1) hch]

/-- **Example 4 first Bäcklund integral (`main.tex:564`)**:
`I₁(x) = x - artanh(tanh(√2 x) / √2)`. -/
theorem backlundIntegralI1_ex4_eq (x : ℝ) :
    backlundIntegralI1 ex4W ex4Theta x =
      x - Real.artanh (Real.tanh (Real.sqrt 2 * x) / Real.sqrt 2) := by
  let F₁ : ℝ → ℝ := fun t ↦ t - Real.artanh (Real.tanh (Real.sqrt 2 * t) / Real.sqrt 2)
  have hF₁_0 : F₁ 0 = 0 := by simp [F₁]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hF₁_der : ∀ t : ℝ,
      HasDerivAt F₁ ((Real.cosh (Real.sqrt 2 * t) ^ 2 - 1) /
        (Real.cosh (Real.sqrt 2 * t) ^ 2 + 1)) t := fun t ↦ by
    have hmem := tanh_div_sqrt2_mem_Ioo t
    have hch_ne : Real.cosh (Real.sqrt 2 * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hth : HasDerivAt (fun r : ℝ ↦ Real.tanh (Real.sqrt 2 * r) / Real.sqrt 2)
        (1 / Real.cosh (Real.sqrt 2 * t) ^ 2) t := by
      refine (((Real.hasDerivAt_tanh (Real.sqrt 2 * t)).comp t
        (hasDerivAt_sqrt2_mul t)).div_const (Real.sqrt 2)).congr_deriv ?_
      field_simp [hch_ne, hsqrt2_ne]
    refine ((hasDerivAt_id t).sub (hth.artanh hmem)).congr_deriv ?_
    have h1u : 1 - (Real.tanh (Real.sqrt 2 * t) / Real.sqrt 2) ^ 2 ≠ 0 := by
      nlinarith [hmem.1, hmem.2]
    have hden : Real.cosh (Real.sqrt 2 * t) ^ 2 + 1 ≠ 0 := by positivity
    have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * t)
    rw [Real.tanh_eq_sinh_div_cosh] at h1u ⊢
    have hsub_eq :
        1 - (Real.sinh (Real.sqrt 2 * t) / Real.cosh (Real.sqrt 2 * t) / Real.sqrt 2) ^ 2 =
          (Real.cosh (Real.sqrt 2 * t) ^ 2 + 1) / (2 * Real.cosh (Real.sqrt 2 * t) ^ 2) := by
      field_simp [hch_ne, hsqrt2_ne]; rw [hsq2]; linear_combination 2 * hhyp
    rw [hsub_eq]; field_simp [hch_ne, hden]; ring
  have hint_eq : backlundIntegralI1 ex4W ex4Theta x =
      ∫ t in (0 : ℝ)..x,
        (Real.cosh (Real.sqrt 2 * t) ^ 2 - 1) / (Real.cosh (Real.sqrt 2 * t) ^ 2 + 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [ex4W_ofReal, Real.cosh_zero, one_mul, sin_ex4Theta]; simp
  have hcont : Continuous (fun t : ℝ ↦
      (Real.cosh (Real.sqrt 2 * t) ^ 2 - 1) / (Real.cosh (Real.sqrt 2 * t) ^ 2 + 1)) := by
    fun_prop (disch := intro t; positivity)
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₁_der t)
    (hcont.intervalIntegrable 0 x), hF₁_0, sub_zero]

private lemma exp_two_mul_backlundIntegralI1_ex4' (x : ℝ) :
    Real.exp (2 * backlundIntegralI1 ex4W ex4Theta x) =
      Real.exp (2 * x) *
          (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * x) - Real.sinh (Real.sqrt 2 * x)) /
        (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * x) + Real.sinh (Real.sqrt 2 * x)) := by
  rw [backlundIntegralI1_ex4_eq, mul_sub, Real.exp_sub]
  set u := Real.tanh (Real.sqrt 2 * x) / Real.sqrt 2
  have hu := tanh_div_sqrt2_mem_Ioo x
  have harg_pos : 0 < (1 + u) / (1 - u) := div_pos (by linarith [hu.1]) (by linarith [hu.2])
  rw [show 2 * Real.artanh u = Real.log ((1 + u) / (1 - u)) from by
    rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hu)]; ring, Real.exp_log harg_pos]
  have hch_ne : Real.cosh (Real.sqrt 2 * x) ≠ 0 := (Real.cosh_pos _).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have h1pu : 1 + u ≠ 0 := by linarith [hu.1]
  have hden_pos := sqrt2_cosh_add_sinh_pos x
  dsimp only [u] at h1u h1pu ⊢
  rw [Real.tanh_eq_sinh_div_cosh] at h1u h1pu ⊢
  field_simp [hch_ne, hsqrt2_ne, h1u, h1pu, hden_pos.ne']

private lemma exp_two_mul_backlundIntegralI1_ex4 (x : ℝ) :
    Real.exp (2 * backlundIntegralI1 ex4W ex4Theta x) =
      Real.exp (2 * x) * ex4F x ^ 2 / (2 * Real.cosh (Real.sqrt 2 * x) ^ 2 + 2) := by
  rw [exp_two_mul_backlundIntegralI1_ex4']
  have hden1 := (sqrt2_cosh_add_sinh_pos x).ne'
  have hden2 : 2 * Real.cosh (Real.sqrt 2 * x) ^ 2 + 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq2
  have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * x)
  rw [div_eq_div_iff hden1 hden2]
  set e := Real.exp (2 * x)
  set cx := Real.cosh (Real.sqrt 2 * x); set sx := Real.sinh (Real.sqrt 2 * x)
  have hsx2 : sx ^ 2 = cx ^ 2 - 1 := by linarith
  have hsx3 : sx ^ 3 = sx * (cx ^ 2 - 1) := by linear_combination sx * hsx2
  rw [show ex4F x = Real.sqrt 2 * sx - 2 * cx from rfl]
  ring_nf; rw [hsq3, hsq2, hsx3, hsx2]; ring

/-- **Example 4 second Bäcklund integral (`main.tex:567–573`)**: for any `(x, y)` with
`x + y * I ∈ ex4Domain`,
`I₂(x, y) = 1 / 2 * log(((f² + 1 - cosh(2 √2 y)) / (2 g² + cosh(2 √2 y) + 1)) * ((2 g² + 2) / f²))`
where `f = √2 sinh(√2 x) - 2 cosh(√2 x)` and `g = cosh(√2 x)`. -/
theorem backlundIntegralI2_ex4_eq {x y : ℝ} (hxy : (x : ℂ) + (y : ℂ) * I ∈ ex4Domain) :
    let f : ℝ := Real.sqrt 2 * Real.sinh (Real.sqrt 2 * x) - 2 * Real.cosh (Real.sqrt 2 * x)
    let g : ℝ := Real.cosh (Real.sqrt 2 * x)
    backlundIntegralI2 ex4W ex4Theta x y =
      1 / 2 * Real.log
        (((f ^ 2 + 1 - Real.cosh (2 * Real.sqrt 2 * y)) /
            (2 * g ^ 2 + Real.cosh (2 * Real.sqrt 2 * y) + 1)) *
          ((2 * g ^ 2 + 2) / f ^ 2)) := by
  intro f g
  have hf_ne : f ≠ 0 := ex4F_ne_zero x
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let p : ℝ → ℝ := fun s ↦ f ^ 2 + 1 - Real.cosh (2 * Real.sqrt 2 * s)
  let q : ℝ → ℝ := fun s ↦ 2 * g ^ 2 + Real.cosh (2 * Real.sqrt 2 * s) + 1
  have hp_eq : ∀ s : ℝ, p s = f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2 := fun s ↦ by
    dsimp only [p]; rw [cosh_two_sqrt2_eq_sinh_sq]; ring
  have hq_eq : ∀ s : ℝ, q s = 2 * (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2) := fun s ↦ by
    dsimp only [q]; rw [cosh_two_sqrt2_eq_cosh_sq]; ring
  have hpq_sum : ∀ s : ℝ, p s + q s = -4 * f * g := fun s ↦ by
    have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * x)
    dsimp only [p, q, f, g]; ring_nf; rw [hsq2]; linear_combination -2 * hhyp
  have hp_pos : ∀ s ∈ [[(0 : ℝ), y]], 0 < p s := fun s hs ↦ by
    have hdom := mem_ex4Domain_iff.mp (ex4Domain_mem_uIcc_im hxy hs)
    rw [ofReal_add_I_re, ofReal_add_I_im] at hdom
    rw [hp_eq s]; linarith
  have hq_pos : ∀ s : ℝ, 0 < q s := fun s ↦ by rw [hq_eq s]; positivity
  let F₂ : ℝ → ℝ := fun s ↦ 1 / 2 * Real.log ((p s / q s) * ((2 * g ^ 2 + 2) / f ^ 2))
  have hc_ne : 2 * g ^ 2 + 2 ≠ 0 := by positivity
  have hF₂_0 : F₂ 0 = 0 := by
    have hp0 : p 0 = f ^ 2 := by simp [p]
    have hq0 : q 0 = 2 * g ^ 2 + 2 := by simp [q]; ring
    dsimp only [F₂]
    rw [hp0, hq0, div_mul_div_cancel₀ hc_ne, div_self (pow_ne_zero 2 hf_ne),
      Real.log_one, mul_zero]
  have hF₂_der : ∀ s ∈ [[(0 : ℝ), y]],
      HasDerivAt F₂
        (4 * Real.sqrt 2 * f * g * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s) /
          ((f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2) *
            (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2))) s := fun s hs ↦ by
    have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.sqrt 2 * r) (2 * Real.sqrt 2) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.sqrt 2)
    have hch_d : HasDerivAt (fun r : ℝ ↦ Real.cosh (2 * Real.sqrt 2 * r))
        (4 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s)) s := by
      refine ((Real.hasDerivAt_cosh (2 * Real.sqrt 2 * s)).comp s harg).congr_deriv ?_
      have hsh2 : Real.sinh (2 * Real.sqrt 2 * s) =
          2 * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s) := by
        rw [show 2 * Real.sqrt 2 * s = 2 * (Real.sqrt 2 * s) by ring, Real.sinh_two_mul]
      change Real.sinh (2 * Real.sqrt 2 * s) * (2 * Real.sqrt 2) = _; rw [hsh2]; ring
    have hp_d : HasDerivAt p
        (-(4 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s))) s :=
      hch_d.const_sub (f ^ 2 + 1)
    have hq_d : HasDerivAt q
        (4 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s)) s :=
      (hch_d.const_add (2 * g ^ 2)).add_const 1
    have hlog_arg_ne : (p s / q s) * ((2 * g ^ 2 + 2) / f ^ 2) ≠ 0 :=
      (mul_pos (div_pos (hp_pos s hs) (hq_pos s)) (by positivity)).ne'
    refine (((((hp_d.div hq_d (hq_pos s).ne').mul_const ((2 * g ^ 2 + 2) / f ^ 2)).log
      hlog_arg_ne).const_mul (1 / 2)).congr_deriv ?_)
    have hp_ne : p s ≠ 0 := (hp_pos s hs).ne'
    have hq_ne : q s ≠ 0 := (hq_pos s).ne'
    have hq_half : g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2 = q s / 2 := by linarith [hq_eq s]
    simp only [Pi.div_apply]; rw [← hp_eq s, hq_half]
    field_simp [hp_ne, hq_ne, hf_ne, hc_ne]
    linear_combination -Real.sinh (Real.sqrt 2 * s) * hpq_sum s
  have hint_eq : backlundIntegralI2 ex4W ex4Theta x y =
      ∫ s in (0 : ℝ)..y,
        4 * Real.sqrt 2 * f * g * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s) /
          ((f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2) *
            (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hdom := ex4Domain_mem_uIcc_im hxy hs
    rw [sinh_ex4W hdom, cos_ex4Theta, ofReal_add_I_re, ofReal_add_I_im]
    have hp_ne : f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2 ≠ 0 := by
      rw [← hp_eq s]; exact (hp_pos s hs).ne'
    have hq_ne : g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2 ≠ 0 := by positivity
    change (2 * Real.sqrt 2 * f * Real.sinh (Real.sqrt 2 * s) /
        (f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2)) *
      (2 * g * Real.cosh (Real.sqrt 2 * s) / (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2)) = _
    field_simp [hp_ne, hq_ne]; ring
  have hcont : ContinuousOn (fun s : ℝ ↦
      4 * Real.sqrt 2 * f * g * Real.sinh (Real.sqrt 2 * s) * Real.cosh (Real.sqrt 2 * s) /
        ((f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2) *
          (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2))) [[(0 : ℝ), y]] :=
    ContinuousOn.div (by fun_prop) (by fun_prop)
      fun s hs ↦ mul_ne_zero (by rw [← hp_eq s]; exact (hp_pos s hs).ne') (by positivity)
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_der
    (hcont.intervalIntegrable (μ := volume)), hF₂_0, sub_zero]

private lemma exp_two_mul_backlundIntegralI2_ex4 {x y : ℝ}
    (hxy : (x : ℂ) + (y : ℂ) * I ∈ ex4Domain) :
    Real.exp (2 * backlundIntegralI2 ex4W ex4Theta x y) =
      ((ex4F x ^ 2 - 2 * Real.sinh (Real.sqrt 2 * y) ^ 2) /
          (Real.cosh (Real.sqrt 2 * x) ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2)) *
        ((Real.cosh (Real.sqrt 2 * x) ^ 2 + 1) / ex4F x ^ 2) := by
  rw [backlundIntegralI2_ex4_eq hxy]
  set f := ex4F x; set g := Real.cosh (Real.sqrt 2 * x)
  have hp_pos : 0 < f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * y) ^ 2 := by
    have hdom := mem_ex4Domain_iff.mp hxy
    rw [ofReal_add_I_re, ofReal_add_I_im] at hdom
    change 2 * Real.sinh (Real.sqrt 2 * y) ^ 2 < f ^ 2 at hdom
    linarith
  have hp_eq : f ^ 2 + 1 - Real.cosh (2 * Real.sqrt 2 * y) =
      f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * y) ^ 2 := by rw [cosh_two_sqrt2_eq_sinh_sq]; ring
  have hq_eq : 2 * g ^ 2 + Real.cosh (2 * Real.sqrt 2 * y) + 1 =
      2 * (g ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2) := by rw [cosh_two_sqrt2_eq_cosh_sq]; ring
  rw [← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  change Real.exp (Real.log (((f ^ 2 + 1 - Real.cosh (2 * Real.sqrt 2 * y)) /
      (2 * g ^ 2 + Real.cosh (2 * Real.sqrt 2 * y) + 1)) * ((2 * g ^ 2 + 2) / f ^ 2))) = _
  have harg_pos : 0 < (f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * y) ^ 2) /
      (2 * (g ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2)) * ((2 * g ^ 2 + 2) / f ^ 2) :=
    mul_pos (div_pos hp_pos (by positivity))
      (div_pos (by positivity) (sq_pos_of_ne_zero (ex4F_ne_zero x)))
  rw [hp_eq, hq_eq, Real.exp_log harg_pos]
  have hf_ne : f ≠ 0 := ex4F_ne_zero x
  have hden : g ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2 ≠ 0 := by positivity
  field_simp [hf_ne, hden]

/-- **Example 4 third Bäcklund integral (`main.tex:575–583`)**:
`I₃(x) = 4 e^{2 x} / (4 cosh(√2 x) + 2 √2 sinh(√2 x)) - 1`. -/
theorem backlundIntegralI3_ex4_eq (x : ℝ) :
    backlundIntegralI3 ex4W ex4Theta x =
      4 * Real.exp (2 * x) /
          (4 * Real.cosh (Real.sqrt 2 * x) + 2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * x)) -
        1 := by
  let F₃ : ℝ → ℝ := fun t ↦ 4 * Real.exp (2 * t) /
      (4 * Real.cosh (Real.sqrt 2 * t) + 2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t)) - 1
  have hF₃_0 : F₃ 0 = 0 := by simp [F₃]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_pos : ∀ t : ℝ,
      0 < 4 * Real.cosh (Real.sqrt 2 * t) + 2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) := by
    intro t
    have hid : 4 * Real.cosh (Real.sqrt 2 * t) + 2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * t) =
        2 * Real.sqrt 2 * (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t) +
          Real.sinh (Real.sqrt 2 * t)) := by
      rw [show (4 : ℝ) = 2 * Real.sqrt 2 ^ 2 by rw [hsq2]; norm_num]; ring
    rw [hid]; exact mul_pos (by positivity) (sqrt2_cosh_add_sinh_pos t)
  have hF₃_der : ∀ t : ℝ,
      HasDerivAt F₃
        (2 * Real.exp (2 * t) * Real.cosh (Real.sqrt 2 * t) /
          (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t) + Real.sinh (Real.sqrt 2 * t)) ^ 2) t := by
    intro t
    have hexp : HasDerivAt (fun r : ℝ ↦ 4 * Real.exp (2 * r)) (8 * Real.exp (2 * t)) t := by
      have harg : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact (((Real.hasDerivAt_exp (2 * t)).comp t harg).const_mul 4).congr_deriv (by ring)
    have hden_d : HasDerivAt
        (fun r : ℝ ↦
          4 * Real.cosh (Real.sqrt 2 * r) + 2 * Real.sqrt 2 * Real.sinh (Real.sqrt 2 * r))
        (4 * (Real.sinh (Real.sqrt 2 * t) * Real.sqrt 2) +
          2 * Real.sqrt 2 * (Real.cosh (Real.sqrt 2 * t) * Real.sqrt 2)) t :=
      (((Real.hasDerivAt_cosh _).comp t (hasDerivAt_sqrt2_mul t)).const_mul 4).add
        (((Real.hasDerivAt_sinh _).comp t (hasDerivAt_sqrt2_mul t)).const_mul (2 * Real.sqrt 2))
    refine ((hexp.div hden_d (hden_pos t).ne').sub_const 1).congr_deriv ?_
    set cx := Real.cosh (Real.sqrt 2 * t); set sx := Real.sinh (Real.sqrt 2 * t)
    have hid : 4 * cx + 2 * Real.sqrt 2 * sx = 2 * Real.sqrt 2 * (Real.sqrt 2 * cx + sx) := by
      rw [show (4 : ℝ) = 2 * Real.sqrt 2 ^ 2 by rw [hsq2]; norm_num]; ring
    have hd2 : Real.sqrt 2 * cx + sx ≠ 0 := (sqrt2_cosh_add_sinh_pos t).ne'
    rw [hid]; field_simp [hd2, show (2 : ℝ) * Real.sqrt 2 ≠ 0 by positivity]
    ring_nf
  have hint_eq : backlundIntegralI3 ex4W ex4Theta x =
      ∫ t in (0 : ℝ)..x,
        2 * Real.exp (2 * t) * Real.cosh (Real.sqrt 2 * t) /
          (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t) + Real.sinh (Real.sqrt 2 * t)) ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [exp_two_mul_backlundIntegralI1_ex4', ex4W_ofReal, Real.cosh_zero, mul_one, cos_ex4Theta]
    simp only [ofReal_re, ofReal_im, mul_zero, Real.cosh_zero, mul_one, one_pow]
    set cx := Real.cosh (Real.sqrt 2 * t); set sx := Real.sinh (Real.sqrt 2 * t)
    have hd_add : Real.sqrt 2 * cx + sx ≠ 0 := (sqrt2_cosh_add_sinh_pos t).ne'
    have hch2 : cx ^ 2 + 1 ≠ 0 := by positivity
    have hhyp : cx ^ 2 - sx ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    field_simp [hd_add, hch2]; ring_nf; rw [show sx ^ 2 = cx ^ 2 - 1 by linarith, hsq2]; ring
  have hcont : Continuous (fun t : ℝ ↦
      2 * Real.exp (2 * t) * Real.cosh (Real.sqrt 2 * t) /
        (Real.sqrt 2 * Real.cosh (Real.sqrt 2 * t) + Real.sinh (Real.sqrt 2 * t)) ^ 2) := by
    fun_prop (disch := intro t; exact pow_ne_zero 2 (sqrt2_cosh_add_sinh_pos t).ne')
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₃_der t)
    (hcont.intervalIntegrable 0 x), hF₃_0, sub_zero]

/-- **Example 4 fourth Bäcklund integral (`main.tex:585–597`)**: for any `(x, y)` with
`x + y * I ∈ ex4Domain`,
`I₄(x, y) = 2 e^{2 x} (cosh(√2 y) f / (2 + cosh(2 √2 x) + cosh(2 √2 y)) - f / (3 + cosh(2 √2 x)))`
where `f = √2 sinh(√2 x) - 2 cosh(√2 x)`. -/
theorem backlundIntegralI4_ex4_eq {x y : ℝ} (hxy : (x : ℂ) + (y : ℂ) * I ∈ ex4Domain) :
    let f : ℝ := Real.sqrt 2 * Real.sinh (Real.sqrt 2 * x) - 2 * Real.cosh (Real.sqrt 2 * x)
    backlundIntegralI4 ex4W ex4Theta x y =
      2 * Real.exp (2 * x) *
        (Real.cosh (Real.sqrt 2 * y) * f /
            (2 + Real.cosh (2 * Real.sqrt 2 * x) + Real.cosh (2 * Real.sqrt 2 * y)) -
          f / (3 + Real.cosh (2 * Real.sqrt 2 * x))) := by
  intro f
  set g := Real.cosh (Real.sqrt 2 * x)
  have hf_ne : f ≠ 0 := ex4F_ne_zero x
  have hc_ne : 2 * g ^ 2 + 2 ≠ 0 := by positivity
  have hint_eq : backlundIntegralI4 ex4W ex4Theta x y =
      Real.exp (2 * x) * f *
        ∫ s in (0 : ℝ)..y,
          Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) * (g ^ 2 - Real.cosh (Real.sqrt 2 * s) ^ 2) /
            (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2) ^ 2 := by
    have hI4_def : backlundIntegralI4 ex4W ex4Theta x y =
        Real.exp (2 * backlundIntegralI1 ex4W ex4Theta x) *
          ∫ s in (0 : ℝ)..y, Real.exp (2 * backlundIntegralI2 ex4W ex4Theta x s) *
            Real.sinh (ex4W ((x : ℂ) + (s : ℂ) * I)) *
            Real.sin (ex4Theta ((x : ℂ) + (s : ℂ) * I)) := rfl
    rw [hI4_def, exp_two_mul_backlundIntegralI1_ex4]
    have hcongr : ∫ s in (0 : ℝ)..y,
        Real.exp (2 * backlundIntegralI2 ex4W ex4Theta x s) *
          Real.sinh (ex4W ((x : ℂ) + (s : ℂ) * I)) * Real.sin (ex4Theta ((x : ℂ) + (s : ℂ) * I)) =
        ∫ s in (0 : ℝ)..y, ((2 * g ^ 2 + 2) / f ^ 2 * f) *
          (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) *
            (g ^ 2 - Real.cosh (Real.sqrt 2 * s) ^ 2) /
            (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2) ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_dom := ex4Domain_mem_uIcc_im hxy hs
      rw [exp_two_mul_backlundIntegralI2_ex4 hs_dom, sinh_ex4W hs_dom, sin_ex4Theta,
        ofReal_add_I_re, ofReal_add_I_im]
      have hden1 : f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2 ≠ 0 := by
        have h := mem_ex4Domain_iff.mp hs_dom
        rw [ofReal_add_I_re, ofReal_add_I_im] at h; exact (sub_pos.mpr h).ne'
      have hden2 : g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2 ≠ 0 := by positivity
      dsimp only [f, g] at hf_ne hden1 hden2 ⊢; dsimp only [ex4F]
      field_simp [hf_ne, hden1, hden2]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hpref : (Real.exp (2 * x) * ex4F x ^ 2 / (2 * Real.cosh (Real.sqrt 2 * x) ^ 2 + 2)) *
        ((2 * g ^ 2 + 2) / f ^ 2 * f) = Real.exp (2 * x) * f := by
      dsimp only [f, g, ex4F]; field_simp [hf_ne, hc_ne]
    rw [← mul_assoc, hpref]
  let G₄ : ℝ → ℝ := fun s ↦ Real.cosh (Real.sqrt 2 * s) / (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2)
  have hG₄_der : ∀ s : ℝ,
      HasDerivAt G₄
        (Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) * (g ^ 2 - Real.cosh (Real.sqrt 2 * s) ^ 2) /
          (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2) ^ 2) s := fun s ↦ by
    have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt 2 * r))
        (Real.sinh (Real.sqrt 2 * s) * Real.sqrt 2) s :=
      (Real.hasDerivAt_cosh _).comp s (hasDerivAt_sqrt2_mul s)
    have hden : HasDerivAt (fun r : ℝ ↦ g ^ 2 + Real.cosh (Real.sqrt 2 * r) ^ 2)
        (2 * Real.cosh (Real.sqrt 2 * s) * (Real.sinh (Real.sqrt 2 * s) * Real.sqrt 2)) s := by
      simpa using (hch.pow 2).const_add (g ^ 2)
    refine (hch.div hden (by positivity)).congr_deriv ?_; ring
  have hcont : Continuous (fun s : ℝ ↦
      Real.sqrt 2 * Real.sinh (Real.sqrt 2 * s) * (g ^ 2 - Real.cosh (Real.sqrt 2 * s) ^ 2) /
        (g ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2) ^ 2) := by
    fun_prop (disch := intro s; positivity)
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG₄_der s)
    (hcont.intervalIntegrable 0 y)]
  have hden_y : 2 * (g ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2) =
      2 + Real.cosh (2 * Real.sqrt 2 * x) + Real.cosh (2 * Real.sqrt 2 * y) :=
    two_cosh_sq_add_cosh_sq x y
  have hden_0 : 2 * (g ^ 2 + 1) = 3 + Real.cosh (2 * Real.sqrt 2 * x) := by
    have h0 := two_cosh_sq_add_cosh_sq x 0
    simp only [mul_zero, Real.cosh_zero, one_pow] at h0; linarith
  have hg_y_ne : g ^ 2 + Real.cosh (Real.sqrt 2 * y) ^ 2 ≠ 0 := by positivity
  have hg_0_ne : g ^ 2 + 1 ≠ 0 := by positivity
  dsimp only [G₄]
  rw [show Real.cosh (Real.sqrt 2 * 0) / (g ^ 2 + Real.cosh (Real.sqrt 2 * 0) ^ 2) =
      1 / (g ^ 2 + 1) from by simp, ← hden_y, ← hden_0]
  field_simp [hg_y_ne, hg_0_ne]

end Example4Integrals

/-! ### 4. Harmonic Map `ex4Map = ex4R + i ex4S` into the Poincaré Upper Half-Plane -/

section Example4HarmonicMap

/-- Imaginary-part component `S(x, y)` of the Example 4 harmonic map (`main.tex:601–604`). -/
@[expose] noncomputable def ex4S (z : ℂ) : ℝ :=
  Real.exp (2 * z.re) *
      (2 + 3 * Real.cosh (2 * Real.sqrt 2 * z.re) - Real.cosh (2 * Real.sqrt 2 * z.im) -
        2 * Real.sqrt 2 * Real.sinh (2 * Real.sqrt 2 * z.re)) /
    (2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im))

lemma ex4S_def :
    ex4S = fun z : ℂ ↦
      Real.exp (2 * z.re) *
          (2 + 3 * Real.cosh (2 * Real.sqrt 2 * z.re) - Real.cosh (2 * Real.sqrt 2 * z.im) -
            2 * Real.sqrt 2 * Real.sinh (2 * Real.sqrt 2 * z.re)) /
        (2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im)) := rfl

@[simp, grind =] lemma ex4S_apply (z : ℂ) :
    ex4S z =
      Real.exp (2 * z.re) *
          (2 + 3 * Real.cosh (2 * Real.sqrt 2 * z.re) - Real.cosh (2 * Real.sqrt 2 * z.im) -
            2 * Real.sqrt 2 * Real.sinh (2 * Real.sqrt 2 * z.re)) /
        (2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im)) := rfl

/-- Real-part component `R(x, y)` of the Example 4 harmonic map (`main.tex:606–609`). -/
@[expose] noncomputable def ex4R (z : ℂ) : ℝ :=
  4 * Real.exp (2 * z.re) *
      (Real.cosh (Real.sqrt 2 * z.im) *
          (2 * Real.cosh (Real.sqrt 2 * z.re) - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re)) /
        (2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im))) -
    2

lemma ex4R_def :
    ex4R = fun z : ℂ ↦
      4 * Real.exp (2 * z.re) *
          (Real.cosh (Real.sqrt 2 * z.im) *
              (2 * Real.cosh (Real.sqrt 2 * z.re) - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re)) /
            (2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im))) -
        2 := rfl

@[simp, grind =] lemma ex4R_apply (z : ℂ) :
    ex4R z =
      4 * Real.exp (2 * z.re) *
          (Real.cosh (Real.sqrt 2 * z.im) *
              (2 * Real.cosh (Real.sqrt 2 * z.re) - Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.re)) /
            (2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im))) -
        2 := rfl

/-- Example 4 harmonic map `u(z) = R(z) + i S(z)` (`main.tex:600–611`). -/
@[expose] noncomputable def ex4Map (z : ℂ) : ℂ :=
  (ex4R z : ℂ) + (ex4S z : ℂ) * I

lemma ex4Map_def : ex4Map = fun z : ℂ ↦ (ex4R z : ℂ) + (ex4S z : ℂ) * I := rfl

@[simp, grind =] lemma ex4Map_apply (z : ℂ) : ex4Map z = (ex4R z : ℂ) + (ex4S z : ℂ) * I := rfl

lemma ex4Map_re (z : ℂ) : (ex4Map z).re = ex4R z := by
  rw [ex4Map_apply, add_re, ofReal_re, mul_re, ofReal_im, I_re]; ring

lemma ex4Map_im (z : ℂ) : (ex4Map z).im = ex4S z := by
  rw [ex4Map_apply, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]; ring

/-- At the origin, `ex4S 0 = 1` (witnessing that `main.tex:562`'s prose `S(0, 0) = 1 / 2` is off
by a factor of `2`). -/
theorem ex4S_zero : ex4S 0 = 1 := by simp [ex4S]; norm_num

/-- At the origin, `ex4R 0 = 0`. -/
theorem ex4R_zero : ex4R 0 = 0 := by simp [ex4R]; norm_num

/-- **Identification of `ex4S` with `backlundHarmonicS`** on `ex4Domain` for initial value `S₀ = 1`.
-/
theorem ex4S_eq_backlundHarmonicS {z : ℂ} (hz : z ∈ ex4Domain) :
    ex4S z = backlundHarmonicS ex4W ex4Theta 1 z := by
  have hz' : (z.re : ℂ) + (z.im : ℂ) * I ∈ ex4Domain := by rwa [re_add_im]
  have hS_def : backlundHarmonicS ex4W ex4Theta 1 z = 1 * Real.exp
      (2 * (backlundIntegralI1 ex4W ex4Theta z.re + backlundIntegralI2 ex4W ex4Theta z.re z.im)) :=
    rfl
  rw [hS_def, one_mul, mul_add, Real.exp_add, exp_two_mul_backlundIntegralI1_ex4,
    exp_two_mul_backlundIntegralI2_ex4 hz', ex4S_apply, ← ex4F_sq_sub_two_sinh_sq z.re z.im,
    ← two_cosh_sq_add_cosh_sq z.re z.im]
  have hf_ne : ex4F z.re ≠ 0 := ex4F_ne_zero z.re
  have hc_ne : 2 * Real.cosh (Real.sqrt 2 * z.re) ^ 2 + 2 ≠ 0 := by positivity
  have hq_ne : Real.cosh (Real.sqrt 2 * z.re) ^ 2 + Real.cosh (Real.sqrt 2 * z.im) ^ 2 ≠ 0 := by
    positivity
  field_simp [hf_ne, hc_ne, hq_ne]

/-- **Identification of `ex4R` with `backlundHarmonicR`** on `ex4Domain` for `R₀ = 0`, `S₀ = 1`. -/
theorem ex4R_eq_backlundHarmonicR {z : ℂ} (hz : z ∈ ex4Domain) :
    ex4R z = backlundHarmonicR ex4W ex4Theta 0 1 z := by
  have hz' : (z.re : ℂ) + (z.im : ℂ) * I ∈ ex4Domain := by rwa [re_add_im]
  have hR_def : backlundHarmonicR ex4W ex4Theta 0 1 z = 0 + 2 * 1 *
      (backlundIntegralI3 ex4W ex4Theta z.re - backlundIntegralI4 ex4W ex4Theta z.re z.im) := rfl
  rw [hR_def, zero_add, mul_one, backlundIntegralI3_ex4_eq, backlundIntegralI4_ex4_eq hz',
    ex4R_apply]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set e := Real.exp (2 * z.re)
  set cx := Real.cosh (Real.sqrt 2 * z.re); set sx := Real.sinh (Real.sqrt 2 * z.re)
  set cy := Real.cosh (Real.sqrt 2 * z.im)
  set ch2x := Real.cosh (2 * Real.sqrt 2 * z.re); set ch2y := Real.cosh (2 * Real.sqrt 2 * z.im)
  have hd_add : 4 * cx + 2 * Real.sqrt 2 * sx ≠ 0 := by
    rw [show 4 * cx + 2 * Real.sqrt 2 * sx = 2 * Real.sqrt 2 * (Real.sqrt 2 * cx + sx) from by
      rw [show (4 : ℝ) = 2 * Real.sqrt 2 ^ 2 by rw [hsq2]; norm_num]; ring]
    exact mul_ne_zero (by positivity) (sqrt2_cosh_add_sinh_pos z.re).ne'
  have h3_id : 3 + ch2x = 2 * (cx ^ 2 + 1) := by
    have h0 := two_cosh_sq_add_cosh_sq z.re 0
    simp only [mul_zero, Real.cosh_zero, one_pow] at h0; linarith
  have h3ch : 3 + ch2x ≠ 0 := by rw [h3_id]; positivity
  have hd_z : 2 + ch2x + ch2y ≠ 0 := by
    rw [show 2 + ch2x + ch2y = 2 * (cx ^ 2 + cy ^ 2) from (two_cosh_sq_add_cosh_sq z.re z.im).symm]
    positivity
  have hhyp := Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * z.re)
  field_simp [hd_add, h3ch, hd_z]
  rw [h3_id]; ring_nf; rw [hsq2, show sx ^ 2 = cx ^ 2 - 1 by linarith]; ring

/-- **Identification of `ex4Map` with `backlundHarmonicMap`** on `ex4Domain` for `R₀ = 0`,
`S₀ = 1`. -/
theorem ex4Map_eq_backlundHarmonicMap {z : ℂ} (hz : z ∈ ex4Domain) :
    ex4Map z = backlundHarmonicMap ex4W ex4Theta 0 1 z := by
  have hM_def : backlundHarmonicMap ex4W ex4Theta 0 1 z =
      (backlundHarmonicR ex4W ex4Theta 0 1 z : ℂ) +
        (backlundHarmonicS ex4W ex4Theta 1 z : ℂ) * I := rfl
  rw [ex4Map_apply, hM_def, ex4R_eq_backlundHarmonicR hz, ex4S_eq_backlundHarmonicS hz]

private lemma two_add_cosh_add_cosh_pos (z : ℂ) :
    0 < 2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im) := by
  rw [← two_cosh_sq_add_cosh_sq z.re z.im]; positivity

/-- **Upper half-plane target property (`main.tex:611`)**: `ex4Map` maps `ex4Domain` into the
Poincaré upper half-plane `{w ∈ ℂ | 0 < w.im}`. -/
theorem mapsTo_ex4Map_poincareUpperHalfPlaneSet :
    MapsTo ex4Map ex4Domain poincareUpperHalfPlaneSet := by
  intro z hz
  rw [mem_poincareUpperHalfPlaneSet_iff, ex4Map_im, ex4S_apply]
  have hnum : 0 < 2 + 3 * Real.cosh (2 * Real.sqrt 2 * z.re) - Real.cosh (2 * Real.sqrt 2 * z.im) -
      2 * Real.sqrt 2 * Real.sinh (2 * Real.sqrt 2 * z.re) := by
    rw [← ex4F_sq_sub_two_sinh_sq z.re z.im]; exact sub_pos.mpr (mem_ex4Domain_iff.mp hz)
  exact div_pos (mul_pos (Real.exp_pos _) hnum) (two_add_cosh_add_cosh_pos z)

/-- **Domain restriction necessity (`main.tex:611`)**: `ex4Map` does NOT map all of `ℂ` into the
Poincaré upper half-plane (witnessed by `z = 10 * I`). -/
theorem not_mapsTo_ex4Map_poincareUpperHalfPlaneSet_univ :
    ¬ MapsTo ex4Map univ poincareUpperHalfPlaneSet := by
  intro h
  have hmem := h (mem_univ ((10 : ℂ) * I))
  rw [mem_poincareUpperHalfPlaneSet_iff, ex4Map_im, ex4S_apply] at hmem
  simp only [mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self,
    Real.exp_zero, Real.cosh_zero, Real.sinh_zero, mul_im, add_zero, one_mul, sub_zero] at hmem
  have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hexp : (21 : ℝ) < Real.exp (2 * Real.sqrt 2 * 10) := by
    linarith [Real.add_one_lt_exp (by positivity : 2 * Real.sqrt 2 * 10 ≠ 0)]
  have hch : 10 < Real.cosh (2 * Real.sqrt 2 * 10) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * Real.sqrt 2 * 10))]
  have hneg : (2 + 3 - Real.cosh (2 * Real.sqrt 2 * 10)) /
      (2 + 1 + Real.cosh (2 * Real.sqrt 2 * 10)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith [Real.one_le_cosh (2 * Real.sqrt 2 * 10)])
  linarith

private lemma contDiff_ex4Den {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℂ ↦
    2 + Real.cosh (2 * Real.sqrt 2 * z.re) + Real.cosh (2 * Real.sqrt 2 * z.im)) :=
  (contDiff_const.add (Real.contDiff_cosh.comp (contDiff_const.mul reCLM.contDiff))).add
    (Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff))

private lemma contDiff_ex4S {n : WithTop ℕ∞} : ContDiff ℝ n ex4S :=
  ((Real.contDiff_exp.comp (contDiff_const.mul reCLM.contDiff)).mul
    (((contDiff_const.add (contDiff_const.mul
        (Real.contDiff_cosh.comp (contDiff_const.mul reCLM.contDiff)))).sub
      (Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff))).sub
      (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff))))).div
    contDiff_ex4Den fun z ↦ (two_add_cosh_add_cosh_pos z).ne'

private lemma contDiff_ex4R {n : WithTop ℕ∞} : ContDiff ℝ n ex4R :=
  ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul reCLM.contDiff))).mul
    (((Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff)).mul
      ((contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul reCLM.contDiff))).sub
        (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff))))).div
      contDiff_ex4Den fun z ↦ (two_add_cosh_add_cosh_pos z).ne')).sub contDiff_const

private lemma contDiff_ex4Map {n : WithTop ℕ∞} : ContDiff ℝ n ex4Map :=
  (Complex.ofRealCLM.contDiff.comp contDiff_ex4R).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_ex4S).mul contDiff_const)

private lemma ex4S_slice (r s : ℝ) :
    ex4S ((r : ℂ) + (s : ℂ) * I) =
      Real.exp (2 * r) * (ex4F r ^ 2 - 2 * Real.sinh (Real.sqrt 2 * s) ^ 2) /
        (2 * (Real.cosh (Real.sqrt 2 * r) ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2)) := by
  rw [ex4S_apply, ofReal_add_I_re, ofReal_add_I_im, ← ex4F_sq_sub_two_sinh_sq r s,
    ← two_cosh_sq_add_cosh_sq r s]

private lemma ex4R_slice (r s : ℝ) :
    ex4R ((r : ℂ) + (s : ℂ) * I) =
      -2 * Real.exp (2 * r) * Real.cosh (Real.sqrt 2 * s) * ex4F r /
        (Real.cosh (Real.sqrt 2 * r) ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2) - 2 := by
  rw [ex4R_apply, ofReal_add_I_re, ofReal_add_I_im, ← two_cosh_sq_add_cosh_sq r s]
  have hd : Real.cosh (Real.sqrt 2 * r) ^ 2 + Real.cosh (Real.sqrt 2 * s) ^ 2 ≠ 0 := by positivity
  dsimp only [ex4F]; field_simp [hd]; ring

private lemma partial_ex4S_ex4R {z : ℂ} (hz : z ∈ ex4Domain) :
    partialX ex4S z = 2 * ex4S z * Real.cosh (ex4W z) * Real.sin (ex4Theta z) ∧
    partialY ex4S z = 2 * ex4S z * Real.sinh (ex4W z) * Real.cos (ex4Theta z) ∧
    partialX ex4R z = 2 * ex4S z * Real.cosh (ex4W z) * Real.cos (ex4Theta z) ∧
    partialY ex4R z = -2 * ex4S z * Real.sinh (ex4W z) * Real.sin (ex4Theta z) := by
  have hSd : DifferentiableAt ℝ ex4S z := (contDiff_ex4S (n := 1)).differentiable one_ne_zero z
  have hRd : DifferentiableAt ℝ ex4R z := (contDiff_ex4R (n := 1)).differentiable one_ne_zero z
  set sx := Real.sinh (Real.sqrt 2 * z.re); set cx := Real.cosh (Real.sqrt 2 * z.re)
  set sy := Real.sinh (Real.sqrt 2 * z.im); set cy := Real.cosh (Real.sqrt 2 * z.im)
  set e := Real.exp (2 * z.re); set f := Real.sqrt 2 * sx - 2 * cx
  set p := f ^ 2 - 2 * sy ^ 2; set q := cx ^ 2 + cy ^ 2
  have hf_eq : ex4F z.re = f := rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * hsq2
  have hsx2 : sx ^ 2 = cx ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * z.re)]
  have hsy2 : sy ^ 2 = cy ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt 2 * z.im)]
  have hsx3 : sx ^ 3 = sx * (cx ^ 2 - 1) := by linear_combination sx * hsx2
  have hsy3 : sy ^ 3 = sy * (cy ^ 2 - 1) := by linear_combination sy * hsy2
  have hp_ne : p ≠ 0 := (sub_pos.mpr (mem_ex4Domain_iff.mp hz)).ne'
  have hq_ne : q ≠ 0 := by positivity
  have hS_val : ex4S z = e * p / (2 * q) := by
    rw [ex4S_apply, ← ex4F_sq_sub_two_sinh_sq z.re z.im, ← two_cosh_sq_add_cosh_sq z.re z.im, hf_eq]
  have hcw : Real.cosh (ex4W z) = (f ^ 2 + 2 * sy ^ 2) / p := cosh_ex4W hz
  have hsw : Real.sinh (ex4W z) = 2 * Real.sqrt 2 * f * sy / p := sinh_ex4W hz
  have hst : Real.sin (ex4Theta z) = (cx ^ 2 - cy ^ 2) / q := sin_ex4Theta z
  have hct : Real.cos (ex4Theta z) = 2 * cx * cy / q := cos_ex4Theta z
  have hexpX : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * e) z.re :=
    ((Real.hasDerivAt_exp (2 * z.re)).comp z.re
      (by simpa using (hasDerivAt_id z.re).const_mul (2 : ℝ))).congr_deriv (by ring)
  have hcx_d : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt 2 * r)) (sx * Real.sqrt 2) z.re :=
    (Real.hasDerivAt_cosh _).comp z.re (hasDerivAt_sqrt2_mul z.re)
  have hqX_d : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt 2 * r) ^ 2 + cy ^ 2)
      (2 * Real.sqrt 2 * sx * cx) z.re := ((hcx_d.pow 2).add_const (cy ^ 2)).congr_deriv (by ring)
  have hcy_d : HasDerivAt (fun r : ℝ ↦ Real.cosh (Real.sqrt 2 * r)) (sy * Real.sqrt 2) z.im :=
    (Real.hasDerivAt_cosh _).comp z.im (hasDerivAt_sqrt2_mul z.im)
  have hsy_d : HasDerivAt (fun r : ℝ ↦ Real.sinh (Real.sqrt 2 * r)) (cy * Real.sqrt 2) z.im :=
    (Real.hasDerivAt_sinh _).comp z.im (hasDerivAt_sqrt2_mul z.im)
  have hqY_d : HasDerivAt (fun r : ℝ ↦ cx ^ 2 + Real.cosh (Real.sqrt 2 * r) ^ 2)
      (2 * Real.sqrt 2 * sy * cy) z.im := ((hcy_d.pow 2).const_add (cx ^ 2)).congr_deriv (by ring)
  rw [hS_val, hcw, hsw, hst, hct]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialX_eq_deriv hSd]
    have hslice : (fun r : ℝ ↦ ex4S ((r : ℂ) + (z.im : ℂ) * I)) = fun r : ℝ ↦
        Real.exp (2 * r) * (ex4F r ^ 2 - 2 * sy ^ 2) /
          (2 * (Real.cosh (Real.sqrt 2 * r) ^ 2 + cy ^ 2)) := funext fun r ↦ ex4S_slice r z.im
    have hpX_d : HasDerivAt (fun r : ℝ ↦ ex4F r ^ 2 - 2 * sy ^ 2)
        (4 * f * (cx - Real.sqrt 2 * sx)) z.re :=
      (((hasDerivAt_ex4F z.re).pow 2).sub_const (2 * sy ^ 2)).congr_deriv (by rw [hf_eq]; ring)
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r) * (ex4F r ^ 2 - 2 * sy ^ 2) /
          (2 * (Real.cosh (Real.sqrt 2 * r) ^ 2 + cy ^ 2)))
        (((2 * e * p + e * (4 * f * (cx - Real.sqrt 2 * sx))) * (2 * q) -
            e * p * (4 * Real.sqrt 2 * sx * cx)) / (2 * q) ^ 2) z.re :=
      ((hexpX.mul hpX_d).div (hqX_d.const_mul 2) (by positivity)).congr_deriv
        (by simp only [Pi.mul_apply, hf_eq]; ring)
    rw [hslice, hd.deriv]; field_simp [hp_ne, hq_ne]; dsimp only [p, q, f]
    ring_nf; simp only [hsq3, hsq2, hsx3, hsx2, hsy2]; ring
  · rw [partialY_eq_deriv hSd]
    have hslice : (fun r : ℝ ↦ ex4S ((z.re : ℂ) + (r : ℂ) * I)) = fun r : ℝ ↦
        e * (f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * r) ^ 2) /
          (2 * (cx ^ 2 + Real.cosh (Real.sqrt 2 * r) ^ 2)) :=
      funext fun r ↦ by rw [ex4S_slice z.re r, hf_eq]
    have hpY_d : HasDerivAt (fun r : ℝ ↦ f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * r) ^ 2)
        (-4 * Real.sqrt 2 * sy * cy) z.im :=
      (((hsy_d.pow 2).const_mul 2).const_sub (f ^ 2)).congr_deriv (by ring)
    have hd : HasDerivAt (fun r : ℝ ↦ e * (f ^ 2 - 2 * Real.sinh (Real.sqrt 2 * r) ^ 2) /
          (2 * (cx ^ 2 + Real.cosh (Real.sqrt 2 * r) ^ 2)))
        ((e * (-4 * Real.sqrt 2 * sy * cy) * (2 * q) -
            e * p * (4 * Real.sqrt 2 * sy * cy)) / (2 * q) ^ 2) z.im :=
      ((hpY_d.const_mul e).div (hqY_d.const_mul 2) (by positivity)).congr_deriv (by ring)
    rw [hslice, hd.deriv]; field_simp [hp_ne, hq_ne]; dsimp only [p, q, f]
    ring_nf; simp only [hsq2, hsx2, hsy3]; ring
  · rw [partialX_eq_deriv hRd]
    have hslice : (fun r : ℝ ↦ ex4R ((r : ℂ) + (z.im : ℂ) * I)) = fun r : ℝ ↦
        -2 * Real.exp (2 * r) * cy * ex4F r /
          (Real.cosh (Real.sqrt 2 * r) ^ 2 + cy ^ 2) - 2 := funext fun r ↦ ex4R_slice r z.im
    have hnum_d : HasDerivAt (fun r : ℝ ↦ -2 * Real.exp (2 * r) * cy * ex4F r)
        (-2 * cy * (2 * e * f + e * (2 * (cx - Real.sqrt 2 * sx)))) z.re := by
      have hfun : (fun r : ℝ ↦ -2 * Real.exp (2 * r) * cy * ex4F r) =
          fun r ↦ (-2 * cy) * (Real.exp (2 * r) * ex4F r) := by ext r; ring
      rw [hfun]; exact ((hexpX.mul (hasDerivAt_ex4F z.re)).const_mul (-2 * cy)).congr_deriv
        (by rw [hf_eq])
    have hd : HasDerivAt (fun r : ℝ ↦
          -2 * Real.exp (2 * r) * cy * ex4F r / (Real.cosh (Real.sqrt 2 * r) ^ 2 + cy ^ 2) - 2)
        ((-2 * cy * (2 * e * f + e * (2 * (cx - Real.sqrt 2 * sx))) * q -
            (-2 * e * cy * f) * (2 * Real.sqrt 2 * sx * cx)) / q ^ 2) z.re :=
      ((hnum_d.div hqX_d hq_ne).sub_const 2).congr_deriv (by rw [hf_eq])
    rw [hslice, hd.deriv]; field_simp [hp_ne, hq_ne]; dsimp only [p, q, f]
    ring_nf; simp only [hsq2, hsx2, hsy2]; ring
  · rw [partialY_eq_deriv hRd]
    have hslice : (fun r : ℝ ↦ ex4R ((z.re : ℂ) + (r : ℂ) * I)) = fun r : ℝ ↦
        -2 * e * f * Real.cosh (Real.sqrt 2 * r) /
          (cx ^ 2 + Real.cosh (Real.sqrt 2 * r) ^ 2) - 2 :=
      funext fun r ↦ by rw [ex4R_slice z.re r, hf_eq]; ring
    have hd : HasDerivAt (fun r : ℝ ↦
          -2 * e * f * Real.cosh (Real.sqrt 2 * r) / (cx ^ 2 + Real.cosh (Real.sqrt 2 * r) ^ 2) - 2)
        (((-2 * e * f * (sy * Real.sqrt 2)) * q -
            (-2 * e * f * cy) * (2 * Real.sqrt 2 * sy * cy)) / q ^ 2) z.im :=
      ((hcy_d.const_mul (-2 * e * f)).div hqY_d hq_ne).sub_const 2
    rw [hslice, hd.deriv]; field_simp [hp_ne, hq_ne]; ring

private lemma wirtinger_ex4Map {z : ℂ} (hz : z ∈ ex4Domain) :
    planarWirtingerDeriv ex4Map z =
      (ex4S z : ℂ) * (Real.exp (ex4W z) : ℂ) *
        ((Real.cos (ex4Theta z) : ℂ) + (Real.sin (ex4Theta z) : ℂ) * I) ∧
    planarWirtingerDerivBar ex4Map z =
      (ex4S z : ℂ) * (Real.exp (-ex4W z) : ℂ) *
        ((Real.cos (ex4Theta z) : ℂ) + (Real.sin (ex4Theta z) : ℂ) * I) := by
  have hRd : DifferentiableAt ℝ ex4R z := (contDiff_ex4R (n := 1)).differentiable one_ne_zero z
  have hSd : DifferentiableAt ℝ ex4S z := (contDiff_ex4S (n := 1)).differentiable one_ne_zero z
  have hRc : DifferentiableAt ℝ (fun w ↦ (ex4R w : ℂ)) z := ofRealCLM.differentiableAt.comp z hRd
  have hSc : DifferentiableAt ℝ (fun w ↦ (ex4S w : ℂ)) z := ofRealCLM.differentiableAt.comp z hSd
  have hScI : DifferentiableAt ℝ (fun w ↦ (ex4S w : ℂ) * I) z := hSc.mul (differentiableAt_const I)
  have hx : partialX ex4Map z = ((partialX ex4R z : ℝ) : ℂ) + ((partialX ex4S z : ℝ) : ℂ) * I := by
    rw [ex4Map_def, partialX_add hRc hScI, partialX_mul hSc (differentiableAt_const I),
      partialX_const, mul_zero, add_zero, partialX_ofReal_comp hRd, partialX_ofReal_comp hSd]
  have hy : partialY ex4Map z = ((partialY ex4R z : ℝ) : ℂ) + ((partialY ex4S z : ℝ) : ℂ) * I := by
    rw [ex4Map_def, partialY_add hRc hScI, partialY_mul hSc (differentiableAt_const I),
      partialY_const, mul_zero, add_zero, partialY_ofReal_comp hRd, partialY_ofReal_comp hSd]
  obtain ⟨hSx, hSy, hRx, hRy⟩ := partial_ex4S_ex4R hz
  have hep : (Real.cosh (ex4W z) : ℂ) + (Real.sinh (ex4W z) : ℂ) = (Real.exp (ex4W z) : ℂ) := by
    exact_mod_cast (by rw [Real.cosh_eq, Real.sinh_eq]; ring :
      Real.cosh (ex4W z) + Real.sinh (ex4W z) = Real.exp (ex4W z))
  have hem : (Real.cosh (ex4W z) : ℂ) - (Real.sinh (ex4W z) : ℂ) = (Real.exp (-ex4W z) : ℂ) := by
    exact_mod_cast (by rw [Real.cosh_eq, Real.sinh_eq]; ring :
      Real.cosh (ex4W z) - Real.sinh (ex4W z) = Real.exp (-ex4W z))
  refine ⟨?_, ?_⟩
  · rw [planarWirtingerDeriv_eq_partial, hx, hy, hSx, hSy, hRx, hRy, ← hep]
    simp only [ofReal_mul, ofReal_neg, ofReal_ofNat]; ring_nf; simp only [I_sq]; ring
  · rw [planarWirtingerDerivBar_eq_partial, hx, hy, hSx, hSy, hRx, hRy, ← hem]
    simp only [ofReal_mul, ofReal_neg, ofReal_ofNat]; ring_nf; simp only [I_sq]; ring

private lemma planarWirtingerDeriv_ex4Map_ne_zero {z : ℂ} (hz : z ∈ ex4Domain) :
    planarWirtingerDeriv ex4Map z ≠ 0 := by
  rw [(wirtinger_ex4Map hz).1]
  have hSim := mapsTo_ex4Map_poincareUpperHalfPlaneSet hz
  rw [mem_poincareUpperHalfPlaneSet_iff, ex4Map_im] at hSim
  have hunit : ((Real.cos (ex4Theta z) : ℂ) + (Real.sin (ex4Theta z) : ℂ) * I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    rw [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, zero_mul, sub_self, add_zero,
      zero_re] at hre
    rw [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add,
      zero_im] at him
    have h1 := Real.cos_sq_add_sin_sq (ex4Theta z); rw [hre, him] at h1; norm_num at h1
  exact mul_ne_zero
    (mul_ne_zero (ofReal_ne_zero.mpr hSim.ne') (ofReal_ne_zero.mpr (Real.exp_ne_zero _))) hunit

/-- **Example 4 Beltrami correspondence (`main.tex:600–612`)**: on `{z ∈ ex4Domain | z.im ≠ 0}`,
`ex4Map` corresponds to `ex4W` (`CorrespondsToSinhGordonOn`). -/
theorem correspondsToSinhGordonOn_ex4Map :
    CorrespondsToSinhGordonOn {z ∈ ex4Domain | z.im ≠ 0} ex4W ex4Map := by
  rw [correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq]
  intro z hz
  refine ⟨planarWirtingerDeriv_ex4Map_ne_zero hz.1, ?_⟩
  obtain ⟨hz1, hz2⟩ := wirtinger_ex4Map hz.1
  rw [hz1, hz2]
  have hexp : (Real.exp (-2 * ex4W z) : ℂ) * (Real.exp (ex4W z) : ℂ) =
      (Real.exp (-ex4W z) : ℂ) := by
    exact_mod_cast (by rw [← Real.exp_add]; ring_nf :
      Real.exp (-2 * ex4W z) * Real.exp (ex4W z) = Real.exp (-ex4W z))
  linear_combination ((ex4S z : ℂ) *
    ((Real.cos (ex4Theta z) : ℂ) + (Real.sin (ex4Theta z) : ℂ) * I)) * hexp.symm

/-- **Example 4 isothermal harmonic map theorem (`main.tex:600–612`)**: on the open subdomain
`{z ∈ ex4Domain | z.im ≠ 0}`, `ex4Map` is an isothermal harmonic map into the Poincaré upper
half-plane `(poincareUpperHalfPlaneSet, poincareConformalExp)` with normalized Hopf differential `1`
and `ex4W ≠ 0`. -/
theorem isIsothermalHarmonicMapOn_ex4Map :
    IsIsothermalHarmonicMapOn {z ∈ ex4Domain | z.im ≠ 0} poincareUpperHalfPlaneSet
      poincareConformalExp ex4Map := by
  refine isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds
    (isOpen_ex4Domain.inter (isOpen_ne.preimage continuous_im))
    isOpen_poincareUpperHalfPlaneSet
    (mapsTo_ex4Map_poincareUpperHalfPlaneSet.mono_left fun _ h ↦ h.1)
    contDiff_ex4Map.contDiffOn contDiffOn_poincareConformalExp
    correspondsToSinhGordonOn_ex4Map (fun z hz hw0 ↦ ?_) (fun z hz ↦ ?_)
  · have hth := tanh_half_ex4W hz.1
    rw [hw0, zero_div, Real.tanh_zero] at hth
    have hnum : Real.sqrt 2 * Real.sinh (Real.sqrt 2 * z.im) = 0 :=
      (div_eq_zero_iff.mp hth.symm).resolve_right (ex4F_ne_zero z.re)
    have hmul : Real.sqrt 2 * z.im = 0 :=
      Real.sinh_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (by positivity))
    exact hz.2 ((mul_eq_zero.mp hmul).resolve_left (by positivity))
  · obtain ⟨hz1, hz2⟩ := wirtinger_ex4Map hz.1
    have hSim := mapsTo_ex4Map_poincareUpperHalfPlaneSet hz.1
    rw [mem_poincareUpperHalfPlaneSet_iff, ex4Map_im] at hSim
    rw [isothermalHopfDiff_eq_mul_conj,
      exp_poincareConformalExp (mapsTo_ex4Map_poincareUpperHalfPlaneSet hz.1),
      ex4Map_im, hz1, hz2]
    simp only [map_mul, map_add, conj_ofReal, conj_I, mul_neg]
    have h1 : (((ex4S z ^ 2)⁻¹ : ℝ) : ℂ) * (ex4S z : ℂ) ^ 2 = 1 := by
      exact_mod_cast inv_mul_cancel₀ (pow_ne_zero 2 hSim.ne')
    have h2 : (Real.exp (ex4W z) : ℂ) * (Real.exp (-ex4W z) : ℂ) = 1 := by
      exact_mod_cast (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
        Real.exp (ex4W z) * Real.exp (-ex4W z) = 1)
    have h3 : (Real.cos (ex4Theta z) : ℂ) ^ 2 + (Real.sin (ex4Theta z) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (ex4Theta z)
    trans ((((ex4S z ^ 2)⁻¹ : ℝ) : ℂ) * (ex4S z : ℂ) ^ 2) *
        ((Real.exp (ex4W z) : ℂ) * (Real.exp (-ex4W z) : ℂ)) *
        ((Real.cos (ex4Theta z) : ℂ) ^ 2 - I ^ 2 * (Real.sin (ex4Theta z) : ℂ) ^ 2)
    · ring
    · rw [h1, h2, I_sq]; linear_combination h3

end Example4HarmonicMap

end Papers.arxiv_2212_09546
