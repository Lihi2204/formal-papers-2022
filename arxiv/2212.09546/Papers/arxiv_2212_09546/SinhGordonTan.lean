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

public import Papers.arxiv_2212_09546.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tangent-Ansatz Solutions of the Elliptic Sinh-Gordon Equation and Harmonic Map Example

This module formalizes Section 3 of Giannis Polychrou,
*Solutions of the Sinh-Gordon and sine-Gordon equations and applications* (`arXiv:2212.09546`):

1. **Separated tangent ansatz (Theorem 4)**:
   - `sinhGordon_tan_ansatz_odes` and `sinhGordon_tan_ansatz_integral_odes`: if `w` solves
     `Δ w = 2 sinh(2 w)` on a convex open rectangle `openComplexRect Ix Iy` with
     `sinh(w(x, y)) = tan(A(x) + B(y))` (`a = A'`, `b = B'`), then under non-degeneracy
     `(a'(x))² = -a(x)⁴ + c₁ a(x)² + c₂` and `(b'(y))² = -b(y)⁴ + (8 - c₁) b(y)² + c₃` for
     constants `c₁, c₂, c₃` satisfying `4 c₁ = 16 + c₃ - c₂`.
   - `isSinhGordonSolOn_arsinh_tan_of_odes`: converse synthesis showing that solutions of the
     separated tangent ODE system generate solutions `w(x, y) = arsinh(tan(A(x) + B(y)))` of
     `Δ w = 2 sinh(2 w)`.
2. **Initial-value specialization (Corollary 1, Eqs. `\label{aspecial}`–`\label{bspecial}`)**:
   - `sinhGordon_tan_ansatz_initial_conditions`: for `a(0) = b(0) = 0`, `a'(0)² = 16 α²`, and
     `b'(0)² = 16 β²`, `c₂ = 16 α²`, `c₃ = 16 β²`, and `c₁ = 4 (1 - α² + β²)`.
3. **Hyperbolic `2 sech` special solution (Eq. `\label{specialsol1}`)**:
   - `sech_two_mul_ode`: `a(x) = 2 sech(2 x)` solves `(a')² = -a⁴ + 4 a²` (`c₁ = 4, c₂ = c₃ = 0`).
   - `tanSpecialDomain`, `tanSpecialSinhGordonSol`, `sinh_tanSpecialSinhGordonSol`, and
     `isSinhGordonSolOn_tanSpecialSinhGordonSol`: `sinh w(x, y) = (sinh 2x + sinh 2y) /
     (1 - sinh 2x sinh 2y)` solves `Δ w = 2 sinh(2 w)` on `{z | sinh(2 z.re) sinh(2 z.im) < 1}`.
4. **Corresponding harmonic map and curvature `-1` target metric (Example 1,
   Eqs. `\label{harmonic1}`–`\label{targetmetric}`)**:
   - `tanExampleR`, `tanExampleS`, `tanExampleMap`, `solvesCharacteristicPDEOn_tanExampleMap`,
     `correspondsToSinhGordonOn_tanExampleMap`, `tanExamplePullbackE`, `tanExamplePullbackG`,
     `orthogonalCurvature2D_tanExampleMetric_eq_neg_one`, and
     `isIsothermalHarmonicMapOn_tanExampleMap`.

## Main declarations

- `sinhGordon_tan_ansatz_odes`, `sinhGordon_tan_ansatz_integral_odes`,
  `isSinhGordonSolOn_arsinh_tan_of_odes`, `sinhGordon_tan_ansatz_initial_conditions`.
- `sech_two_mul_ode`, `tanSpecialDomain`, `tanSpecialSinhGordonSol`,
  `sinh_tanSpecialSinhGordonSol`, `isSinhGordonSolOn_tanSpecialSinhGordonSol`.
- `tanExampleR`, `tanExampleS`, `tanExampleMap`, `solvesCharacteristicPDEOn_tanExampleMap`,
  `correspondsToSinhGordonOn_tanExampleMap`, `tanExamplePullbackE`, `tanExamplePullbackG`,
  `orthogonalCurvature2D_tanExampleMetric_eq_neg_one`, `isIsothermalHarmonicMapOn_tanExampleMap`.

## Source correspondence

- `arXiv:2212.09546`, Section 3:
  - Eq. `\label{newfam}` & Theorem 4 (`\label{aandb}`, Eqs. `\label{aeq}`–`\label{beq}`):
    `sinhGordon_tan_ansatz_odes`, `sinhGordon_tan_ansatz_integral_odes`,
    `isSinhGordonSolOn_arsinh_tan_of_odes`.
  - Corollary 1 (Eqs. `\label{aspecial}`–`\label{bspecial}`):
    `sinhGordon_tan_ansatz_initial_conditions`.
  - Eq. `\label{specialsol1}`: `sech_two_mul_ode`, `tanSpecialSinhGordonSol`,
    `sinh_tanSpecialSinhGordonSol`, `isSinhGordonSolOn_tanSpecialSinhGordonSol`.
  - Example 1 (Eqs. `\label{harmonic1}`):
    `tanExampleR`, `tanExampleS`, `tanExampleMap`, `solvesCharacteristicPDEOn_tanExampleMap`,
    `correspondsToSinhGordonOn_tanExampleMap`, `tanExamplePullbackE`, `tanExamplePullbackG`,
    `orthogonalCurvature2D_tanExampleMetric_eq_neg_one`, `isIsothermalHarmonicMapOn_tanExampleMap`.

## Formalization Notes

None (noting minor typographical notation `b'^(0)^2` for `(b'(0))²` in Corollary 1).
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Laplacian Manifold Topology

private lemma hasDerivAt_tanh_real (u : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
    (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hch
  have heq : (fun t : ℝ ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [heq] at hd
  convert hd using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]

private lemma contDiff_tanh_real {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have heq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun t ↦ (Real.cosh_pos t).ne')

/-! ### 1. Separated Tangent Ansatz ODEs (Section 3, Theorem 4 / `\label{aandb}`) -/

section TangentAnsatzODEs

private lemma const_of_deriv_eq_zero_on_convex {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    (hne : I.Nonempty) {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I)
    (hderiv : ∀ x ∈ I, deriv f x = 0) :
    ∃ c : ℝ, ∀ x ∈ I, f x = c := by
  rcases hne with ⟨x₀, hx₀⟩
  refine ⟨f x₀, fun x hx ↦ ?_⟩
  exact (Convex.is_const_of_fderivWithin_eq_zero hconv hf (fun y hy ↦ by
    rw [fderivWithin_of_isOpen hI hy]
    ext
    simp [fderiv_eq_smul_deriv, hderiv y hy]) hx₀ hx).symm

private lemma tan_ansatz_first_reduction {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {A B : ℝ → ℝ} {w : ℂ → ℝ} (hA : ContDiffOn ℝ 2 A Ix) (hB : ContDiffOn ℝ 2 B Iy)
    (hw : IsSinhGordonSolOn 2 (openComplexRect Ix Iy) w)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (A x + B y) ≠ 0)
    (htan : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sinh (w ((x : ℂ) + (y : ℂ) * I)) = Real.tan (A x + B y)) :
    ∀ x ∈ Ix, ∀ y ∈ Iy,
      deriv (deriv A) x + deriv (deriv B) y =
        (4 - deriv A x ^ 2 - deriv B y ^ 2) * Real.tan (A x + B y) := by
  intro x hx y hy
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz : z ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hw2 : ContDiffAt ℝ 2 w z := hw.2.1.contDiffAt (hΩ.mem_nhds hz)
  have hA2 : ContDiffAt ℝ 2 A x := hA.contDiffAt (hIx.mem_nhds hx)
  have hB2 : ContDiffAt ℝ 2 B y := hB.contDiffAt (hIy.mem_nhds hy)
  have hwx_eq : ∀ t ∈ Ix,
      partialX w ((t : ℂ) + (y : ℂ) * I) =
        Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) * deriv A t := by
    intro t ht
    have hzt : (t : ℂ) + (y : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨ht, hy⟩
    have hwtd : DifferentiableAt ℝ w ((t : ℂ) + (y : ℂ) * I) :=
      (hw.2.1.contDiffAt (hΩ.mem_nhds hzt)).differentiableAt (by simp)
    have hAd : DifferentiableAt ℝ A t :=
      (hA.contDiffAt (hIx.mem_nhds ht)).differentiableAt (by simp)
    have hlhs : HasDerivAt (fun r : ℝ ↦ Real.sinh (w ((r : ℂ) + (y : ℂ) * I)))
        (Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) * partialX w ((t : ℂ) + (y : ℂ) * I)) t := by
      have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (y : ℂ) * I) 1 t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * I)
      have hcomp := (Real.hasDerivAt_sinh (w ((t : ℂ) + (y : ℂ) * I))).comp t
        (hwtd.hasFDerivAt.comp_hasDerivAt t hγ)
      simpa only [Function.comp_def, partialX_apply] using hcomp
    have hrhs : HasDerivAt (fun r : ℝ ↦ Real.tan (A r + B y))
        (deriv A t / Real.cos (A t + B y) ^ 2) t := by
      convert (Real.hasDerivAt_tan (hcos t ht y hy)).comp t (hAd.hasDerivAt.add_const (B y)) using 1
      · ext r; rfl
      · ring
    have heq_fn : (fun r : ℝ ↦ Real.sinh (w ((r : ℂ) + (y : ℂ) * I))) =ᶠ[𝓝 t]
        fun r : ℝ ↦ Real.tan (A r + B y) :=
      Filter.eventuallyEq_of_mem (hIx.mem_nhds ht) fun r hr ↦ htan r hr y hy
    have hd_eq := (hlhs.congr_of_eventuallyEq heq_fn.symm).unique hrhs
    have hsec : (Real.cos (A t + B y) ^ 2)⁻¹ = Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) ^ 2 := by
      have hc := hcos t ht y hy
      have hch_sq := Real.cosh_sq_sub_sinh_sq (w ((t : ℂ) + (y : ℂ) * I))
      have hsin_cos : Real.sin (A t + B y) ^ 2 + Real.cos (A t + B y) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      rw [htan t ht y hy, Real.tan_eq_sin_div_cos] at hch_sq
      have h1 : Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) ^ 2 =
          1 + (Real.sin (A t + B y) / Real.cos (A t + B y)) ^ 2 := by linarith
      rw [h1]; field_simp [hc]; linarith
    have hch_ne : Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) ≠ 0 := (Real.cosh_pos _).ne'
    rw [div_eq_mul_inv, hsec] at hd_eq
    have hmul : Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) *
        (partialX w ((t : ℂ) + (y : ℂ) * I) -
          Real.cosh (w ((t : ℂ) + (y : ℂ) * I)) * deriv A t) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hch_ne)
  have hwy_eq : ∀ s ∈ Iy,
      partialY w ((x : ℂ) + (s : ℂ) * I) =
        Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * deriv B s := by
    intro s hs
    have hzs : (x : ℂ) + (s : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hs⟩
    have hwsd : DifferentiableAt ℝ w ((x : ℂ) + (s : ℂ) * I) :=
      (hw.2.1.contDiffAt (hΩ.mem_nhds hzs)).differentiableAt (by simp)
    have hBd : DifferentiableAt ℝ B s :=
      (hB.contDiffAt (hIy.mem_nhds hs)).differentiableAt (by simp)
    have hlhs : HasDerivAt (fun r : ℝ ↦ Real.sinh (w ((x : ℂ) + (r : ℂ) * I)))
        (Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * partialY w ((x : ℂ) + (s : ℂ) * I)) s := by
      have hγ : HasDerivAt (fun r : ℝ ↦ (x : ℂ) + (r : ℂ) * I) I s := by
        simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (x : ℂ)
      have hcomp := (Real.hasDerivAt_sinh (w ((x : ℂ) + (s : ℂ) * I))).comp s
        (hwsd.hasFDerivAt.comp_hasDerivAt s hγ)
      simpa only [Function.comp_def, partialY_apply] using hcomp
    have hrhs : HasDerivAt (fun r : ℝ ↦ Real.tan (A x + B r))
        (deriv B s / Real.cos (A x + B s) ^ 2) s := by
      convert (Real.hasDerivAt_tan (hcos x hx s hs)).comp s (hBd.hasDerivAt.const_add (A x)) using 1
      · ext r; rfl
      · ring
    have heq_fn : (fun r : ℝ ↦ Real.sinh (w ((x : ℂ) + (r : ℂ) * I))) =ᶠ[𝓝 s]
        fun r : ℝ ↦ Real.tan (A x + B r) :=
      Filter.eventuallyEq_of_mem (hIy.mem_nhds hs) fun r hr ↦ htan x hx r hr
    have hd_eq := (hlhs.congr_of_eventuallyEq heq_fn.symm).unique hrhs
    have hsec : (Real.cos (A x + B s) ^ 2)⁻¹ = Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) ^ 2 := by
      have hc := hcos x hx s hs
      have hch_sq := Real.cosh_sq_sub_sinh_sq (w ((x : ℂ) + (s : ℂ) * I))
      have hsin_cos : Real.sin (A x + B s) ^ 2 + Real.cos (A x + B s) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      rw [htan x hx s hs, Real.tan_eq_sin_div_cos] at hch_sq
      have h1 : Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) ^ 2 =
          1 + (Real.sin (A x + B s) / Real.cos (A x + B s)) ^ 2 := by linarith
      rw [h1]; field_simp [hc]; linarith
    have hch_ne : Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) ≠ 0 := (Real.cosh_pos _).ne'
    rw [div_eq_mul_inv, hsec] at hd_eq
    have hmul : Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) *
        (partialY w ((x : ℂ) + (s : ℂ) * I) -
          Real.cosh (w ((x : ℂ) + (s : ℂ) * I)) * deriv B s) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hch_ne)
  have hwxx : partialX (partialX w) z =
      Real.sinh (w z) * Real.cosh (w z) * deriv A x ^ 2 + Real.cosh (w z) * deriv (deriv A) x := by
    have hpx_d : DifferentiableAt ℝ (partialX w) z :=
      (contDiffAt_partialX hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    have hlhs : HasDerivAt (fun r : ℝ ↦ partialX w ((r : ℂ) + (y : ℂ) * I))
        (partialX (partialX w) z) x := by
      simpa only [Function.comp_def, partialX_apply, z] using hpx_d.hasFDerivAt.comp_hasDerivAt x hγ
    have hAd2 : DifferentiableAt ℝ (deriv A) x :=
      ((hA.deriv_of_isOpen hIx (by norm_num)).contDiffAt (hIx.mem_nhds hx)).differentiableAt
        one_ne_zero
    have hrhs : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((r : ℂ) + (y : ℂ) * I)) * deriv A r)
        (Real.sinh (w z) * partialX w z * deriv A x + Real.cosh (w z) * deriv (deriv A) x) x := by
      have hwd : DifferentiableAt ℝ w z := hw2.differentiableAt (by simp)
      have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((r : ℂ) + (y : ℂ) * I)))
          (Real.sinh (w z) * partialX w z) x := by
        simpa only [Function.comp_def, partialX_apply, z] using
          (Real.hasDerivAt_cosh (w z)).comp x (hwd.hasFDerivAt.comp_hasDerivAt x hγ)
      exact hch.fun_mul hAd2.hasDerivAt
    have hev : (fun r : ℝ ↦ partialX w ((r : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 x]
        fun r : ℝ ↦ Real.cosh (w ((r : ℂ) + (y : ℂ) * I)) * deriv A r :=
      Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) fun r hr ↦ hwx_eq r hr
    rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs, hwx_eq x hx]; ring
  have hwyy : partialY (partialY w) z =
      Real.sinh (w z) * Real.cosh (w z) * deriv B y ^ 2 + Real.cosh (w z) * deriv (deriv B) y := by
    have hpy_d : DifferentiableAt ℝ (partialY w) z :=
      (contDiffAt_partialY hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun r : ℝ ↦ (x : ℂ) + (r : ℂ) * I) I y := by
      simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    have hlhs : HasDerivAt (fun r : ℝ ↦ partialY w ((x : ℂ) + (r : ℂ) * I))
        (partialY (partialY w) z) y := by
      simpa only [Function.comp_def, partialY_apply, z] using hpy_d.hasFDerivAt.comp_hasDerivAt y hγ
    have hBd2 : DifferentiableAt ℝ (deriv B) y :=
      ((hB.deriv_of_isOpen hIy (by norm_num)).contDiffAt (hIy.mem_nhds hy)).differentiableAt
        one_ne_zero
    have hrhs : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((x : ℂ) + (r : ℂ) * I)) * deriv B r)
        (Real.sinh (w z) * partialY w z * deriv B y + Real.cosh (w z) * deriv (deriv B) y) y := by
      have hwd : DifferentiableAt ℝ w z := hw2.differentiableAt (by simp)
      have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((x : ℂ) + (r : ℂ) * I)))
          (Real.sinh (w z) * partialY w z) y := by
        simpa only [Function.comp_def, partialY_apply, z] using
          (Real.hasDerivAt_cosh (w z)).comp y (hwd.hasFDerivAt.comp_hasDerivAt y hγ)
      exact hch.fun_mul hBd2.hasDerivAt
    have hev : (fun r : ℝ ↦ partialY w ((x : ℂ) + (r : ℂ) * I)) =ᶠ[𝓝 y]
        fun r : ℝ ↦ Real.cosh (w ((x : ℂ) + (r : ℂ) * I)) * deriv B r :=
      Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) fun r hr ↦ hwy_eq r hr
    rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs, hwy_eq y hy]; ring
  have hpde := hw.2.2 z hz
  rw [laplacian_eq_partialX_add_partialY hw2, hwxx, hwyy, Real.sinh_two_mul, htan x hx y hy] at hpde
  have hch_ne : Real.cosh (w z) ≠ 0 := (Real.cosh_pos _).ne'
  have hfac : Real.cosh (w z) *
      ((deriv (deriv A) x + deriv (deriv B) y) -
        (4 - deriv A x ^ 2 - deriv B y ^ 2) * Real.tan (A x + B y)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hch_ne)

/-- **Theorem 4**: if `w` is a solution of the elliptic sinh-Gordon equation
`Δ w = 2 sinh(2 w)` on a convex open rectangle `Ω = openComplexRect Ix Iy` of the separated
tangent form `sinh(w(x, y)) = tan(A(x) + B(y))` (`a = deriv A`, `b = deriv B`), then under
non-degeneracy (`a(x) ≠ 0`, `b(y) ≠ 0`, `b'(y) ≠ 0`, `4 - a(x)² - b(y)² ≠ 0`,
`cos(A(x) + B(y)) ≠ 0`), there exist constants `c₁, c₂, c₃ : ℝ` such that
`4 * c₁ = 16 + c₃ - c₂`,
`(deriv a x)² = -(a x)⁴ + c₁ * (a x)² + c₂`, and
`(deriv b y)² = -(b y)⁴ + (8 - c₁) * (b y)² + c₃`. -/
theorem sinhGordon_tan_ansatz_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy)
    (hx_ne : Ix.Nonempty) (hy_ne : Iy.Nonempty)
    {A B : ℝ → ℝ} {w : ℂ → ℝ} (hA : ContDiffOn ℝ 4 A Ix) (hB : ContDiffOn ℝ 4 B Iy)
    (hw : IsSinhGordonSolOn 2 (openComplexRect Ix Iy) w)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (A x + B y) ≠ 0)
    (htan : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sinh (w ((x : ℂ) + (y : ℂ) * I)) = Real.tan (A x + B y))
    (ha_ne : ∀ x ∈ Ix, deriv A x ≠ 0) (hb_ne : ∀ y ∈ Iy, deriv B y ≠ 0)
    (hb'_ne : ∀ y ∈ Iy, deriv (deriv B) y ≠ 0)
    (hden_ne : ∀ x ∈ Ix, ∀ y ∈ Iy, 4 - deriv A x ^ 2 - deriv B y ^ 2 ≠ 0) :
    let a : ℝ → ℝ := deriv A
    let b : ℝ → ℝ := deriv B
    ∃ c₁ c₂ c₃ : ℝ, 4 * c₁ = 16 + c₃ - c₂ ∧
      (∀ x ∈ Ix, deriv a x ^ 2 = -(a x) ^ 4 + c₁ * (a x) ^ 2 + c₂) ∧
      (∀ y ∈ Iy, deriv b y ^ 2 = -(b y) ^ 4 + (8 - c₁) * (b y) ^ 2 + c₃) := by
  intro a b
  have hred := tan_ansatz_first_reduction hIx hIy (hA.of_le (by norm_num))
    (hB.of_le (by norm_num)) hw hcos htan
  have ha3 : ContDiffOn ℝ 3 a Ix := hA.deriv_of_isOpen hIx (by norm_num)
  have hb3 : ContDiffOn ℝ 3 b Iy := hB.deriv_of_isOpen hIy (by norm_num)
  have ha'2 : ContDiffOn ℝ 2 (deriv a) Ix := ha3.deriv_of_isOpen hIx (by norm_num)
  have hb'2 : ContDiffOn ℝ 2 (deriv b) Iy := hb3.deriv_of_isOpen hIy (by norm_num)
  -- Differentiate `a'(x) + b'(y) = (4 - a(x)² - b(y)²) tan(A(x) + B(y))` in `x` to get Eq. `AandB`
  have hAandB : ∀ x ∈ Ix, ∀ y ∈ Iy,
      a x * ((4 - a x ^ 2 - b y ^ 2) ^ 2 + (deriv a x + deriv b y) ^ 2) =
        deriv (deriv a) x * (4 - a x ^ 2 - b y ^ 2) +
          2 * a x * deriv a x * (deriv a x + deriv b y) := by
    intro x hx y hy
    have hAd : DifferentiableAt ℝ A x :=
      (hA.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have had : DifferentiableAt ℝ a x :=
      (ha3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have ha'd : DifferentiableAt ℝ (deriv a) x :=
      (ha'2.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have hlhs : HasDerivAt (fun t : ℝ ↦ deriv a t + deriv b y) (deriv (deriv a) x) x :=
      ha'd.hasDerivAt.add_const (deriv b y)
    have htan_der : HasDerivAt (fun t : ℝ ↦ Real.tan (A t + B y))
        (a x / Real.cos (A x + B y) ^ 2) x := by
      convert (Real.hasDerivAt_tan (hcos x hx y hy)).comp x (hAd.hasDerivAt.add_const (B y)) using 1
      · ext t; rfl
      · change a x / Real.cos (A x + B y) ^ 2 = 1 / Real.cos (A x + B y) ^ 2 * deriv A x
        dsimp only [a]; ring
    have hfac_der : HasDerivAt (fun t : ℝ ↦ 4 - a t ^ 2 - b y ^ 2)
        (-2 * a x * deriv a x) x := by
      have hp := ((hasDerivAt_const x (4 : ℝ)).sub (had.hasDerivAt.pow 2)).sub_const (b y ^ 2)
      convert hp using 1; ring
    have hrhs := hfac_der.mul htan_der
    have hev : (fun t : ℝ ↦ deriv a t + deriv b y) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (4 - a t ^ 2 - b y ^ 2) * Real.tan (A t + B y) :=
      Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) fun t ht ↦ hred t ht y hy
    have hd := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have hsec : (Real.cos (A x + B y) ^ 2)⁻¹ = 1 + Real.tan (A x + B y) ^ 2 := by
      have hc := hcos x hx y hy
      have hsc : Real.sin (A x + B y) ^ 2 + Real.cos (A x + B y) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; linarith
    have htan_val : Real.tan (A x + B y) =
        (deriv a x + deriv b y) / (4 - a x ^ 2 - b y ^ 2) := by
      have := hred x hx y hy
      exact (eq_div_iff (hden_ne x hx y hy)).mpr (by dsimp only [a, b]; linarith)
    rw [div_eq_mul_inv, hsec, htan_val] at hd
    have hden : 4 - a x ^ 2 - b y ^ 2 ≠ 0 := hden_ne x hx y hy
    have hmul : (deriv (deriv a) x) * (4 - a x ^ 2 - b y ^ 2) ^ 2 =
        (-2 * a x * deriv a x * (deriv a x + deriv b y) +
          a x * ((4 - a x ^ 2 - b y ^ 2) ^ 2 + (deriv a x + deriv b y) ^ 2)) *
          (4 - a x ^ 2 - b y ^ 2) := by
      rw [hd]; field_simp [hden]
    have hdiff_zero : (4 - a x ^ 2 - b y ^ 2) *
        (a x * ((4 - a x ^ 2 - b y ^ 2) ^ 2 + (deriv a x + deriv b y) ^ 2) -
          (deriv (deriv a) x * (4 - a x ^ 2 - b y ^ 2) +
            2 * a x * deriv a x * (deriv a x + deriv b y))) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_zero).resolve_left hden)
  -- Differentiate Eq. `AandB` with respect to `y` to separate variables
  have hsep : ∀ x ∈ Ix, ∀ y ∈ Iy,
      deriv (deriv a) x / a x + 2 * a x ^ 2 = 8 - deriv (deriv b) y / b y - 2 * b y ^ 2 := by
    intro x hx y hy
    have hbd : DifferentiableAt ℝ b y :=
      (hb3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
    have hb'd : DifferentiableAt ℝ (deriv b) y :=
      (hb'2.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
    have hfac_y : HasDerivAt (fun s : ℝ ↦ 4 - a x ^ 2 - b s ^ 2) (-2 * b y * deriv b y) y := by
      have hp := (hasDerivAt_const y (4 - a x ^ 2)).sub (hbd.hasDerivAt.pow 2)
      convert hp using 1; ring
    have hsum_y : HasDerivAt (fun s : ℝ ↦ deriv a x + deriv b s) (deriv (deriv b) y) y :=
      hb'd.hasDerivAt.const_add (deriv a x)
    have hlhs : HasDerivAt
        (fun s : ℝ ↦ a x * ((4 - a x ^ 2 - b s ^ 2) ^ 2 + (deriv a x + deriv b s) ^ 2))
        (a x * (2 * (4 - a x ^ 2 - b y ^ 2) * (-2 * b y * deriv b y) +
          2 * (deriv a x + deriv b y) * deriv (deriv b) y)) y :=
      (((hfac_y.pow 2).add (hsum_y.pow 2)).const_mul (a x)) |>.congr_deriv (by ring)
    have hrhs : HasDerivAt
        (fun s : ℝ ↦ deriv (deriv a) x * (4 - a x ^ 2 - b s ^ 2) +
          2 * a x * deriv a x * (deriv a x + deriv b s))
        (deriv (deriv a) x * (-2 * b y * deriv b y) +
          2 * a x * deriv a x * deriv (deriv b) y) y :=
      (hfac_y.const_mul (deriv (deriv a) x)).add (hsum_y.const_mul (2 * a x * deriv a x))
    have hev : (fun s : ℝ ↦
          a x * ((4 - a x ^ 2 - b s ^ 2) ^ 2 + (deriv a x + deriv b s) ^ 2)) =ᶠ[𝓝 y]
        fun s : ℝ ↦ deriv (deriv a) x * (4 - a x ^ 2 - b s ^ 2) +
          2 * a x * deriv a x * (deriv a x + deriv b s) :=
      Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) fun s hs ↦ hAandB x hx s hs
    have hd := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have hprod_ne : 2 * deriv b y ≠ 0 := mul_ne_zero two_ne_zero (hb'_ne y hy)
    have hzero : (2 * deriv b y) *
        ((deriv (deriv a) x + 2 * a x ^ 3) * b y -
          ((8 - 2 * b y ^ 2) * b y - deriv (deriv b) y) * a x) = 0 := by linarith
    have hcross := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hprod_ne)
    have hax : a x ≠ 0 := ha_ne x hx
    have hby : b y ≠ 0 := hb_ne y hy
    field_simp [hax, hby]; linarith
  rcases hy_ne with ⟨y₀, hy₀⟩
  rcases hx_ne with ⟨x₀, hx₀⟩
  set c₁ : ℝ := 8 - deriv (deriv b) y₀ / b y₀ - 2 * b y₀ ^ 2
  have ha_2nd : ∀ x ∈ Ix, deriv (deriv a) x + 2 * a x ^ 3 = c₁ * a x := by
    intro x hx
    have hax' : a x ≠ 0 := ha_ne x hx
    have hs : deriv (deriv a) x / a x + 2 * a x ^ 2 = c₁ := hsep x hx y₀ hy₀
    field_simp [hax'] at hs
    linarith
  have hb_2nd : ∀ y ∈ Iy, deriv (deriv b) y + 2 * b y ^ 3 = (8 - c₁) * b y := by
    intro y hy
    have hby' : b y ≠ 0 := hb_ne y hy
    have hs : 8 - deriv (deriv b) y / b y - 2 * b y ^ 2 = c₁ :=
      (hsep x₀ hx₀ y hy).symm.trans (hsep x₀ hx₀ y₀ hy₀)
    field_simp [hby'] at hs
    linarith
  -- First integrals for `(a')²` and `(b')²`
  have ha_int : ∃ c₂ : ℝ, ∀ x ∈ Ix, deriv a x ^ 2 = -(a x) ^ 4 + c₁ * (a x) ^ 2 + c₂ := by
    obtain ⟨c₂, hc₂⟩ := const_of_deriv_eq_zero_on_convex hIx hIx_conv ⟨x₀, hx₀⟩
      (f := fun x : ℝ ↦ deriv a x ^ 2 + a x ^ 4 - c₁ * a x ^ 2)
      (fun x hx ↦
        ((((ha'2.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)).pow 2).add
          (((ha3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)).pow 4)).sub
          ((((ha3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)).pow 2).const_mul c₁)
          |>.differentiableWithinAt)
      (fun x hx ↦ by
        have had : DifferentiableAt ℝ a x :=
          (ha3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
        have ha'd : DifferentiableAt ℝ (deriv a) x :=
          (ha'2.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
        have hd : HasDerivAt (fun t : ℝ ↦ deriv a t ^ 2 + a t ^ 4 - c₁ * a t ^ 2) 0 x := by
          have hd0 := ((ha'd.hasDerivAt.pow 2).add (had.hasDerivAt.pow 4)).sub
            ((had.hasDerivAt.pow 2).const_mul c₁)
          have h2 := ha_2nd x hx
          convert hd0 using 1
          simp only [Nat.add_one_sub_one]
          linear_combination -2 * deriv a x * h2
        exact hd.deriv)
    exact ⟨c₂, fun x hx ↦ by linarith [hc₂ x hx]⟩
  have hb_int : ∃ c₃ : ℝ, ∀ y ∈ Iy, deriv b y ^ 2 = -(b y) ^ 4 + (8 - c₁) * (b y) ^ 2 + c₃ := by
    obtain ⟨c₃, hc₃⟩ := const_of_deriv_eq_zero_on_convex hIy hIy_conv ⟨y₀, hy₀⟩
      (f := fun y : ℝ ↦ deriv b y ^ 2 + b y ^ 4 - (8 - c₁) * b y ^ 2)
      (fun y hy ↦
        ((((hb'2.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)).pow 2).add
          (((hb3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)).pow 4)).sub
          ((((hb3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)).pow 2).const_mul
            (8 - c₁))
          |>.differentiableWithinAt)
      (fun y hy ↦ by
        have hbd : DifferentiableAt ℝ b y :=
          (hb3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
        have hb'd : DifferentiableAt ℝ (deriv b) y :=
          (hb'2.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
        have hd : HasDerivAt (fun s : ℝ ↦ deriv b s ^ 2 + b s ^ 4 - (8 - c₁) * b s ^ 2) 0 y := by
          have hd0 := ((hb'd.hasDerivAt.pow 2).add (hbd.hasDerivAt.pow 4)).sub
            ((hbd.hasDerivAt.pow 2).const_mul (8 - c₁))
          have h2 := hb_2nd y hy
          convert hd0 using 1
          simp only [Nat.add_one_sub_one]
          linear_combination -2 * deriv b y * h2
        exact hd.deriv)
    exact ⟨c₃, fun y hy ↦ by linarith [hc₃ y hy]⟩
  rcases ha_int with ⟨c₂, hc₂⟩
  rcases hb_int with ⟨c₃, hc₃⟩
  refine ⟨c₁, c₂, c₃, ?_, hc₂, hc₃⟩
  have hrel := hAandB x₀ hx₀ y₀ hy₀
  have ha2_0 := ha_2nd x₀ hx₀
  have ha1_0 := hc₂ x₀ hx₀
  have hb1_0 := hc₃ y₀ hy₀
  have hax0 := ha_ne x₀ hx₀
  have halg : ∀ k : ℝ,
      deriv (deriv a) x₀ + 2 * a x₀ ^ 3 = k * a x₀ →
      deriv a x₀ ^ 2 = -(a x₀) ^ 4 + k * (a x₀) ^ 2 + c₂ →
      deriv b y₀ ^ 2 = -(b y₀) ^ 4 + (8 - k) * (b y₀) ^ 2 + c₃ →
      a x₀ * (4 * k - (16 + c₃ - c₂)) = 0 := fun k ha2 ha1 hb1 ↦ by
    linear_combination -hrel - (4 - a x₀ ^ 2 - b y₀ ^ 2) * ha2 - a x₀ * ha1 + a x₀ * hb1
  exact sub_eq_zero.mp ((mul_eq_zero.mp (halg c₁ ha2_0 ha1_0 hb1_0)).resolve_left hax0)

/-- Integral-parameterization form of Theorem 4: when
`A(x) = A₀ + ∫ t in 0..x, a t` and `B(y) = B₀ + ∫ s in 0..y, b s`, `deriv A = a` and
`deriv B = b` on `Ix` and `Iy`, yielding the exact ODEs–. -/
theorem sinhGordon_tan_ansatz_integral_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy) (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {a b : ℝ → ℝ} {w : ℂ → ℝ} (A₀ B₀ : ℝ)
    (ha : ContDiffOn ℝ 3 a Ix) (hb : ContDiffOn ℝ 3 b Iy)
    (hw : IsSinhGordonSolOn 2 (openComplexRect Ix Iy) w)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.cos (A₀ + B₀ + (∫ t in (0 : ℝ)..x, a t) + (∫ s in (0 : ℝ)..y, b s)) ≠ 0)
    (htan : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sinh (w ((x : ℂ) + (y : ℂ) * I)) =
        Real.tan (A₀ + B₀ + (∫ t in (0 : ℝ)..x, a t) + (∫ s in (0 : ℝ)..y, b s)))
    (ha_ne : ∀ x ∈ Ix, a x ≠ 0) (hb_ne : ∀ y ∈ Iy, b y ≠ 0)
    (hb'_ne : ∀ y ∈ Iy, deriv b y ≠ 0)
    (hden_ne : ∀ x ∈ Ix, ∀ y ∈ Iy, 4 - a x ^ 2 - b y ^ 2 ≠ 0) :
    ∃ c₁ c₂ c₃ : ℝ, 4 * c₁ = 16 + c₃ - c₂ ∧
      (∀ x ∈ Ix, deriv a x ^ 2 = -(a x) ^ 4 + c₁ * (a x) ^ 2 + c₂) ∧
      (∀ y ∈ Iy, deriv b y ^ 2 = -(b y) ^ 4 + (8 - c₁) * (b y) ^ 2 + c₃) := by
  let A : ℝ → ℝ := fun x ↦ A₀ + ∫ t in (0 : ℝ)..x, a t
  let B : ℝ → ℝ := fun y ↦ B₀ + ∫ s in (0 : ℝ)..y, b s
  have hA_der : ∀ x ∈ Ix, HasDerivAt A (a x) x := fun x hx ↦ by
    have hsub : [[(0 : ℝ), x]] ⊆ Ix := by
      rcases le_total 0 x with h | h
      · rw [uIcc_of_le h]; exact hIx_conv.ordConnected.out hx0 hx
      · rw [uIcc_of_ge h]; exact hIx_conv.ordConnected.out hx hx0
    have hc_all : ∀ t ∈ Ix, ContinuousAt a t := fun t ht ↦
      ha.continuousOn.continuousAt (hIx.mem_nhds ht)
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((ha.continuousOn.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIx hc_all x hx) (hc_all x hx)
    exact hftc.const_add A₀
  have hB_der : ∀ y ∈ Iy, HasDerivAt B (b y) y := fun y hy ↦ by
    have hsub : [[(0 : ℝ), y]] ⊆ Iy := by
      rcases le_total 0 y with h | h
      · rw [uIcc_of_le h]; exact hIy_conv.ordConnected.out hy0 hy
      · rw [uIcc_of_ge h]; exact hIy_conv.ordConnected.out hy hy0
    have hc_all : ∀ s ∈ Iy, ContinuousAt b s := fun s hs ↦
      hb.continuousOn.continuousAt (hIy.mem_nhds hs)
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hb.continuousOn.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIy hc_all y hy) (hc_all y hy)
    exact hftc.const_add B₀
  have hA_cd : ContDiffOn ℝ 4 A Ix := fun x hx ↦ by
    have ha3_clm : ContDiffAt ℝ (3 : ℕ)
        (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (a t)) x :=
      contDiffAt_const.smulRight (ha.contDiffAt (hIx.mem_nhds hx))
    have h4 : ContDiffAt ℝ ((3 : ℕ) + 1) A x :=
      (contDiffAt_succ_iff_hasFDerivAt (n := (3 : ℕ))).mpr
        ⟨fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (a t),
          ⟨Ix, hIx.mem_nhds hx, fun t ht ↦ (hA_der t ht).hasFDerivAt⟩, ha3_clm⟩
    exact (show ContDiffAt ℝ 4 A x from h4).contDiffWithinAt
  have hB_cd : ContDiffOn ℝ 4 B Iy := fun y hy ↦ by
    have hb3_clm : ContDiffAt ℝ (3 : ℕ)
        (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (b s)) y :=
      contDiffAt_const.smulRight (hb.contDiffAt (hIy.mem_nhds hy))
    have h4 : ContDiffAt ℝ ((3 : ℕ) + 1) B y :=
      (contDiffAt_succ_iff_hasFDerivAt (n := (3 : ℕ))).mpr
        ⟨fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (b s),
          ⟨Iy, hIy.mem_nhds hy, fun s hs ↦ (hB_der s hs).hasFDerivAt⟩, hb3_clm⟩
    exact (show ContDiffAt ℝ 4 B y from h4).contDiffWithinAt
  have ha_eq : ∀ x ∈ Ix, deriv A x = a x := fun x hx ↦ (hA_der x hx).deriv
  have hb_eq : ∀ y ∈ Iy, deriv B y = b y := fun y hy ↦ (hB_der y hy).deriv
  have hb'_eq : ∀ y ∈ Iy, deriv (deriv B) y = deriv b y := fun y hy ↦
    (Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) hb_eq).deriv_eq
  obtain ⟨c₁, c₂, c₃, hc1, hc2, hc3⟩ := sinhGordon_tan_ansatz_odes hIx hIy hIx_conv hIy_conv
    ⟨0, hx0⟩ ⟨0, hy0⟩ hA_cd hB_cd hw
    (fun x hx y hy ↦ by
      have : A x + B y = A₀ + B₀ + (∫ t in (0 : ℝ)..x, a t) + (∫ s in (0 : ℝ)..y, b s) := by
        simp [A, B]; ring
      rw [this]; exact hcos x hx y hy)
    (fun x hx y hy ↦ by
      have : A x + B y = A₀ + B₀ + (∫ t in (0 : ℝ)..x, a t) + (∫ s in (0 : ℝ)..y, b s) := by
        simp [A, B]; ring
      rw [this]; exact htan x hx y hy)
    (fun x hx ↦ by rw [ha_eq x hx]; exact ha_ne x hx)
    (fun y hy ↦ by rw [hb_eq y hy]; exact hb_ne y hy)
    (fun y hy ↦ by rw [hb'_eq y hy]; exact hb'_ne y hy)
    (fun x hx y hy ↦ by rw [ha_eq x hx, hb_eq y hy]; exact hden_ne x hx y hy)
  refine ⟨c₁, c₂, c₃, hc1, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hda : deriv (deriv A) x = deriv a x :=
      (Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) ha_eq).deriv_eq
    have h := hc2 x hx
    rwa [hda, ha_eq x hx] at h
  · have hdb : deriv (deriv B) y = deriv b y := hb'_eq y hy
    have h := hc3 y hy
    rwa [hdb, hb_eq y hy] at h

/-- **Converse synthesis for the separated tangent ansatz**: if `A` and `B` are `C³` on `Ix` and
`Iy` with `cos(A(x) + B(y)) ≠ 0` and satisfy
`A''(x) + B''(y) = (4 - A'(x)² - B'(y)²) tan(A(x) + B(y))`, then
`w(z) = arsinh(tan(A(z.re) + B(z.im)))` solves `Δ w = 2 sinh(2 w)` on `openComplexRect Ix Iy`. -/
theorem isSinhGordonSolOn_arsinh_tan_of_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {A B : ℝ → ℝ} (hA : ContDiffOn ℝ 3 A Ix) (hB : ContDiffOn ℝ 3 B Iy)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (A x + B y) ≠ 0)
    (hode : ∀ x ∈ Ix, ∀ y ∈ Iy,
      deriv (deriv A) x + deriv (deriv B) y =
        (4 - deriv A x ^ 2 - deriv B y ^ 2) * Real.tan (A x + B y)) :
    IsSinhGordonSolOn 2 (openComplexRect Ix Iy)
      (fun z : ℂ ↦ Real.arsinh (Real.tan (A z.re + B z.im))) := by
  set Ω := openComplexRect Ix Iy
  set w : ℂ → ℝ := fun z ↦ Real.arsinh (Real.tan (A z.re + B z.im))
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  have htan_cd : ContDiffOn ℝ 2 (fun z : ℂ ↦ Real.tan (A z.re + B z.im)) Ω := by
    intro z hz
    have hAz : ContDiffAt ℝ 2 A z.re := (hA.of_le (by norm_num)).contDiffAt (hIx.mem_nhds hz.1)
    have hBz : ContDiffAt ℝ 2 B z.im := (hB.of_le (by norm_num)).contDiffAt (hIy.mem_nhds hz.2)
    have hφ : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ A ζ.re + B ζ.im) z :=
      (hAz.comp z reCLM.contDiff.contDiffAt).add (hBz.comp z imCLM.contDiff.contDiffAt)
    exact ((Real.contDiffAt_tan.mpr (hcos z.re hz.1 z.im hz.2)).comp z hφ).contDiffWithinAt
  have hw_cd : ContDiffOn ℝ 2 w Ω :=
    Real.contDiff_arsinh.comp_contDiffOn htan_cd
  refine ⟨hΩ, hw_cd, fun z hz ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
  have hw2 : ContDiffAt ℝ 2 w z := hw_cd.contDiffAt hmem
  have hA2 : ContDiffAt ℝ 2 A z.re := (hA.of_le (by norm_num)).contDiffAt (hIx.mem_nhds hz.1)
  have hB2 : ContDiffAt ℝ 2 B z.im := (hB.of_le (by norm_num)).contDiffAt (hIy.mem_nhds hz.2)
  have ha_d : DifferentiableAt ℝ (deriv A) z.re :=
    ((hA.deriv_of_isOpen hIx (by norm_num)).contDiffAt (hIx.mem_nhds hz.1)).differentiableAt
      one_ne_zero
  have hb_d : DifferentiableAt ℝ (deriv B) z.im :=
    ((hB.deriv_of_isOpen hIy (by norm_num)).contDiffAt (hIy.mem_nhds hz.2)).differentiableAt
      one_ne_zero
  have hsinh_w : Real.sinh (w z) = Real.tan (A z.re + B z.im) :=
    Real.sinh_arsinh _
  have hwx_fn : ∀ x ∈ Ix,
      partialX w ((x : ℂ) + (z.im : ℂ) * I) =
        Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) * deriv A x := by
    intro x hx
    have hAdx : DifferentiableAt ℝ A x :=
      (hA.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have hslice : (fun r : ℝ ↦ w ((r : ℂ) + (z.im : ℂ) * I)) =
        fun r : ℝ ↦ Real.arsinh (Real.tan (A r + B z.im)) := by
      ext r; simp [w]
    have hzx : (x : ℂ) + (z.im : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hz.2⟩
    have hwdx : DifferentiableAt ℝ w ((x : ℂ) + (z.im : ℂ) * I) :=
      (hw_cd.contDiffAt (hΩ.mem_nhds hzx)).differentiableAt (by simp)
    have hre : ((x : ℂ) + (z.im : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (z.im : ℂ) * I).im = z.im := by simp
    rw [partialX_eq_deriv hwdx, hre, him, hslice]
    have htan_d : HasDerivAt (fun r : ℝ ↦ Real.tan (A r + B z.im))
        (deriv A x / Real.cos (A x + B z.im) ^ 2) x := by
      convert (Real.hasDerivAt_tan (hcos x hx z.im hz.2)).comp x
        (hAdx.hasDerivAt.add_const (B z.im)) using 1
      · ext r; rfl
      · ring
    have hars_d : HasDerivAt (fun r : ℝ ↦ Real.arsinh (Real.tan (A r + B z.im)))
        ((Real.sqrt (1 + Real.tan (A x + B z.im) ^ 2))⁻¹ *
          (deriv A x / Real.cos (A x + B z.im) ^ 2)) x := by
      have hc0 : HasDerivAt (Real.arsinh ∘ fun r : ℝ ↦ Real.tan (A r + B z.im))
          ((Real.sqrt (1 + Real.tan (A x + B z.im) ^ 2))⁻¹ *
            (deriv A x / Real.cos (A x + B z.im) ^ 2)) x :=
        (Real.hasDerivAt_arsinh (Real.tan (A x + B z.im))).comp x htan_d
      simpa only [Function.comp_def] using hc0
    rw [hars_d.deriv]
    have hsqrt_eq : Real.sqrt (1 + Real.tan (A x + B z.im) ^ 2) =
        Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) := by
      have hch_sq := Real.cosh_sq_sub_sinh_sq (w ((x : ℂ) + (z.im : ℂ) * I))
      have hsx : Real.sinh (w ((x : ℂ) + (z.im : ℂ) * I)) = Real.tan (A x + B z.im) := by
        simp [w]
      rw [hsx] at hch_sq
      have hsq1 : 1 + Real.tan (A x + B z.im) ^ 2 =
          Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) ^ 2 := by linarith
      rw [hsq1, Real.sqrt_sq (Real.cosh_pos _).le]
    have hsec_x : (Real.cos (A x + B z.im) ^ 2)⁻¹ =
        Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt (by positivity)]
      have hc := hcos x hx z.im hz.2
      have hsc : Real.sin (A x + B z.im) ^ 2 + Real.cos (A x + B z.im) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; linarith
    have hch_ne : Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) ≠ 0 := (Real.cosh_pos _).ne'
    rw [hsqrt_eq, div_eq_mul_inv, hsec_x]; field_simp [hch_ne]
  have hwy_fn : ∀ y ∈ Iy,
      partialY w ((z.re : ℂ) + (y : ℂ) * I) =
        Real.cosh (w ((z.re : ℂ) + (y : ℂ) * I)) * deriv B y := by
    intro y hy
    have hBdy : DifferentiableAt ℝ B y :=
      (hB.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
    have hslice : (fun r : ℝ ↦ w ((z.re : ℂ) + (r : ℂ) * I)) =
        fun r : ℝ ↦ Real.arsinh (Real.tan (A z.re + B r)) := by
      ext r; simp [w]
    have hzy : (z.re : ℂ) + (y : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hz.1, hy⟩
    have hwdy : DifferentiableAt ℝ w ((z.re : ℂ) + (y : ℂ) * I) :=
      (hw_cd.contDiffAt (hΩ.mem_nhds hzy)).differentiableAt (by simp)
    have hre : ((z.re : ℂ) + (y : ℂ) * I).re = z.re := by simp
    have him : ((z.re : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [partialY_eq_deriv hwdy, hre, him, hslice]
    have htan_d : HasDerivAt (fun r : ℝ ↦ Real.tan (A z.re + B r))
        (deriv B y / Real.cos (A z.re + B y) ^ 2) y := by
      convert (Real.hasDerivAt_tan (hcos z.re hz.1 y hy)).comp y
        (hBdy.hasDerivAt.const_add (A z.re)) using 1
      · ext r; rfl
      · ring
    have hars_d : HasDerivAt (fun r : ℝ ↦ Real.arsinh (Real.tan (A z.re + B r)))
        ((Real.sqrt (1 + Real.tan (A z.re + B y) ^ 2))⁻¹ *
          (deriv B y / Real.cos (A z.re + B y) ^ 2)) y := by
      have hc0 : HasDerivAt (Real.arsinh ∘ fun r : ℝ ↦ Real.tan (A z.re + B r))
          ((Real.sqrt (1 + Real.tan (A z.re + B y) ^ 2))⁻¹ *
            (deriv B y / Real.cos (A z.re + B y) ^ 2)) y :=
        (Real.hasDerivAt_arsinh (Real.tan (A z.re + B y))).comp y htan_d
      simpa only [Function.comp_def] using hc0
    rw [hars_d.deriv]
    have hsqrt_eq : Real.sqrt (1 + Real.tan (A z.re + B y) ^ 2) =
        Real.cosh (w ((z.re : ℂ) + (y : ℂ) * I)) := by
      have hch_sq := Real.cosh_sq_sub_sinh_sq (w ((z.re : ℂ) + (y : ℂ) * I))
      have hsy : Real.sinh (w ((z.re : ℂ) + (y : ℂ) * I)) = Real.tan (A z.re + B y) := by
        simp [w]
      rw [hsy] at hch_sq
      have hsq1 : 1 + Real.tan (A z.re + B y) ^ 2 =
          Real.cosh (w ((z.re : ℂ) + (y : ℂ) * I)) ^ 2 := by linarith
      rw [hsq1, Real.sqrt_sq (Real.cosh_pos _).le]
    have hsec_y : (Real.cos (A z.re + B y) ^ 2)⁻¹ =
        Real.cosh (w ((z.re : ℂ) + (y : ℂ) * I)) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt (by positivity)]
      have hc := hcos z.re hz.1 y hy
      have hsc : Real.sin (A z.re + B y) ^ 2 + Real.cos (A z.re + B y) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; linarith
    have hch_ne : Real.cosh (w ((z.re : ℂ) + (y : ℂ) * I)) ≠ 0 := (Real.cosh_pos _).ne'
    rw [hsqrt_eq, div_eq_mul_inv, hsec_y]; field_simp [hch_ne]
  have hwxx : partialX (partialX w) z =
      Real.sinh (w z) * Real.cosh (w z) * deriv A z.re ^ 2 +
        Real.cosh (w z) * deriv (deriv A) z.re := by
    have hpx_d : DifferentiableAt ℝ (partialX w) z :=
      (contDiffAt_partialX hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (z.im : ℂ) * I) 1 z.re := by
      simpa using (ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * I)
    have hlhs : HasDerivAt (fun r : ℝ ↦ partialX w ((r : ℂ) + (z.im : ℂ) * I))
        (partialX (partialX w) z) z.re := by
      rw [← re_add_im z] at hpx_d
      have h := hpx_d.hasFDerivAt.comp_hasDerivAt z.re hγ
      rwa [re_add_im] at h
    have hrhs : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((r : ℂ) + (z.im : ℂ) * I)) * deriv A r)
        (Real.sinh (w z) * partialX w z * deriv A z.re +
          Real.cosh (w z) * deriv (deriv A) z.re) z.re := by
      have hwd : DifferentiableAt ℝ w ((z.re : ℂ) + (z.im : ℂ) * I) := by
        simpa only [re_add_im] using hw2.differentiableAt (by simp)
      have hc0 := (Real.hasDerivAt_cosh (w ((z.re : ℂ) + (z.im : ℂ) * I))).comp z.re
        (hwd.hasFDerivAt.comp_hasDerivAt z.re hγ)
      have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((r : ℂ) + (z.im : ℂ) * I)))
          (Real.sinh (w z) * partialX w z) z.re := by
        simpa only [Function.comp_def, re_add_im, partialX_apply] using hc0
      simpa only [re_add_im] using hch.fun_mul ha_d.hasDerivAt
    have hev : (fun r : ℝ ↦ partialX w ((r : ℂ) + (z.im : ℂ) * I)) =ᶠ[𝓝 z.re]
        fun r : ℝ ↦ Real.cosh (w ((r : ℂ) + (z.im : ℂ) * I)) * deriv A r :=
      Filter.eventuallyEq_of_mem (hIx.mem_nhds hz.1) fun r hr ↦ hwx_fn r hr
    have hwx_z : partialX w z = Real.cosh (w z) * deriv A z.re := by
      have h := hwx_fn z.re hz.1; rwa [re_add_im] at h
    rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs, hwx_z]; ring
  have hwyy : partialY (partialY w) z =
      Real.sinh (w z) * Real.cosh (w z) * deriv B z.im ^ 2 +
        Real.cosh (w z) * deriv (deriv B) z.im := by
    have hpy_d : DifferentiableAt ℝ (partialY w) z :=
      (contDiffAt_partialY hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun r : ℝ ↦ (z.re : ℂ) + (r : ℂ) * I) I z.im := by
      simpa using ((ofRealCLM.hasDerivAt (x := z.im)).mul_const I).const_add (z.re : ℂ)
    have hlhs : HasDerivAt (fun r : ℝ ↦ partialY w ((z.re : ℂ) + (r : ℂ) * I))
        (partialY (partialY w) z) z.im := by
      rw [← re_add_im z] at hpy_d
      have h := hpy_d.hasFDerivAt.comp_hasDerivAt z.im hγ
      rwa [re_add_im] at h
    have hrhs : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((z.re : ℂ) + (r : ℂ) * I)) * deriv B r)
        (Real.sinh (w z) * partialY w z * deriv B z.im +
          Real.cosh (w z) * deriv (deriv B) z.im) z.im := by
      have hwd : DifferentiableAt ℝ w ((z.re : ℂ) + (z.im : ℂ) * I) := by
        simpa only [re_add_im] using hw2.differentiableAt (by simp)
      have hc0 := (Real.hasDerivAt_cosh (w ((z.re : ℂ) + (z.im : ℂ) * I))).comp z.im
        (hwd.hasFDerivAt.comp_hasDerivAt z.im hγ)
      have hch : HasDerivAt (fun r : ℝ ↦ Real.cosh (w ((z.re : ℂ) + (r : ℂ) * I)))
          (Real.sinh (w z) * partialY w z) z.im := by
        simpa only [Function.comp_def, re_add_im, partialY_apply] using hc0
      simpa only [re_add_im] using hch.fun_mul hb_d.hasDerivAt
    have hev : (fun r : ℝ ↦ partialY w ((z.re : ℂ) + (r : ℂ) * I)) =ᶠ[𝓝 z.im]
        fun r : ℝ ↦ Real.cosh (w ((z.re : ℂ) + (r : ℂ) * I)) * deriv B r :=
      Filter.eventuallyEq_of_mem (hIy.mem_nhds hz.2) fun r hr ↦ hwy_fn r hr
    have hwy_z : partialY w z = Real.cosh (w z) * deriv B z.im := by
      have h := hwy_fn z.im hz.2; rwa [re_add_im] at h
    rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs, hwy_z]; ring
  rw [laplacian_eq_partialX_add_partialY hw2, hwxx, hwyy, Real.sinh_two_mul]
  have hode_z := hode z.re hz.1 z.im hz.2
  rw [← hsinh_w] at hode_z
  linear_combination Real.cosh (w z) * hode_z

/-- **Corollary 1 (`\label{aspecial}`–`\label{bspecial}`)**: if `a` and `b` satisfy the separated
tangent ODEs with `4 * c₁ = 16 + c₃ - c₂` and initial values `a(0) = b(0) = 0`,
`deriv a 0 ^ 2 = 16 * α ^ 2`, and `deriv b 0 ^ 2 = 16 * β ^ 2`, then `c₂ = 16 * α ^ 2`,
`c₃ = 16 * β ^ 2`, `c₁ = 4 * (1 - α ^ 2 + β ^ 2)`, and
Eqs.– hold identically. -/
theorem sinhGordon_tan_ansatz_initial_conditions {a b : ℝ → ℝ} {c₁ c₂ c₃ α β : ℝ}
    (hrel : 4 * c₁ = 16 + c₃ - c₂)
    (ha_ode : ∀ x : ℝ, deriv a x ^ 2 = -(a x) ^ 4 + c₁ * (a x) ^ 2 + c₂)
    (hb_ode : ∀ y : ℝ, deriv b y ^ 2 = -(b y) ^ 4 + (8 - c₁) * (b y) ^ 2 + c₃)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha'0 : deriv a 0 ^ 2 = 16 * α ^ 2) (hb'0 : deriv b 0 ^ 2 = 16 * β ^ 2) :
    c₂ = 16 * α ^ 2 ∧ c₃ = 16 * β ^ 2 ∧ c₁ = 4 * (1 - α ^ 2 + β ^ 2) ∧
      (∀ x : ℝ, deriv a x ^ 2 = -(a x) ^ 4 + 4 * (1 - α ^ 2 + β ^ 2) * (a x) ^ 2 + 16 * α ^ 2) ∧
      (∀ y : ℝ, deriv b y ^ 2 = -(b y) ^ 4 + 4 * (1 + α ^ 2 - β ^ 2) * (b y) ^ 2 + 16 * β ^ 2) := by
  have hc2 : c₂ = 16 * α ^ 2 := by
    have h := ha_ode 0; rw [ha0] at h; linarith
  have hc3 : c₃ = 16 * β ^ 2 := by
    have h := hb_ode 0; rw [hb0] at h; linarith
  have hc1 : c₁ = 4 * (1 - α ^ 2 + β ^ 2) := by linarith
  refine ⟨hc2, hc3, hc1, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [ha_ode x, hc1, hc2]
  · rw [hb_ode y, hc1, hc3]; ring

end TangentAnsatzODEs

/-! ### 2. Hyperbolic `2 sech` Solution and Example 1 Harmonic Map (Section 3, Eq. 19 & Ex. 1) -/

section TangentHyperbolicSolutionAndExample

/-- `a(x) = 2 sech(2 x) = 2 / cosh(2 x)` solves `(a')² = -a⁴ + 4 a²` (`c₁ = 4, c₂ = c₃ = 0`). -/
theorem sech_two_mul_ode (x : ℝ) :
    deriv (fun t : ℝ ↦ 2 / Real.cosh (2 * t)) x ^ 2 =
      -(2 / Real.cosh (2 * x)) ^ 4 + 4 * (2 / Real.cosh (2 * x)) ^ 2 := by
  have hch_ne : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos _).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ 2 / Real.cosh (2 * t))
      (-4 * Real.sinh (2 * x) / Real.cosh (2 * x) ^ 2) x := by
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hinner : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * t)) (Real.sinh (2 * x) * 2) x :=
      (Real.hasDerivAt_cosh (2 * x)).comp x h2x
    have hinv : HasDerivAt (fun t : ℝ ↦ 2 / Real.cosh (2 * t))
        (-4 * Real.sinh (2 * x) / Real.cosh (2 * x) ^ 2) x := by
      convert (hasDerivAt_const x (2 : ℝ)).fun_mul (hinner.fun_inv hch_ne) using 1
      · ext t; ring
      · ring
    exact hinv
  rw [hd.deriv]
  have hhyp : Real.cosh (2 * x) ^ 2 - Real.sinh (2 * x) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  field_simp [hch_ne]; linear_combination -16 * hhyp

/-- Open planar domain `{z ∈ ℂ | sinh(2 z.re) * sinh(2 z.im) < 1}` where the special solution
`sinh w(x, y) = (sinh 2x + sinh 2y) / (1 - sinh 2x sinh 2y)` (Eq. `\label{specialsol1}`) is
regular. -/
def tanSpecialDomain : Set ℂ :=
  {z : ℂ | Real.sinh (2 * z.re) * Real.sinh (2 * z.im) < 1}

lemma tanSpecialDomain_def :
    tanSpecialDomain = {z : ℂ | Real.sinh (2 * z.re) * Real.sinh (2 * z.im) < 1} := rfl

@[simp, grind =] lemma mem_tanSpecialDomain_iff {z : ℂ} :
    z ∈ tanSpecialDomain ↔ Real.sinh (2 * z.re) * Real.sinh (2 * z.im) < 1 := Iff.rfl

theorem isOpen_tanSpecialDomain : IsOpen tanSpecialDomain :=
  isOpen_lt ((Real.continuous_sinh.comp (continuous_const.mul continuous_re)).mul
    (Real.continuous_sinh.comp (continuous_const.mul continuous_im))) continuous_const

/-- Special sinh-Gordon solution `w(x, y) = arsinh((sinh 2x + sinh 2y) / (1 - sinh 2x sinh 2y))`
of Section 3, Eq.. -/
noncomputable def tanSpecialSinhGordonSol (z : ℂ) : ℝ :=
  Real.arsinh ((Real.sinh (2 * z.re) + Real.sinh (2 * z.im)) /
    (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)))

/-- Verification of Eq.:
`sinh(tanSpecialSinhGordonSol z) = (sinh 2x + sinh 2y) / (1 - sinh 2x sinh 2y)`. -/
@[simp] theorem sinh_tanSpecialSinhGordonSol (z : ℂ) :
    Real.sinh (tanSpecialSinhGordonSol z) =
      (Real.sinh (2 * z.re) + Real.sinh (2 * z.im)) /
        (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)) :=
  Real.sinh_arsinh _

/-- Exact `cosh` formula for `tanSpecialSinhGordonSol` on `tanSpecialDomain`:
`cosh(w(x, y)) = cosh(2 x) cosh(2 y) / (1 - sinh 2x sinh 2y)`. -/
theorem cosh_tanSpecialSinhGordonSol {z : ℂ} (hz : z ∈ tanSpecialDomain) :
    Real.cosh (tanSpecialSinhGordonSol z) =
      Real.cosh (2 * z.re) * Real.cosh (2 * z.im) /
        (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)) := by
  have hden_pos : 0 < 1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im) :=
    sub_pos.mpr (mem_tanSpecialDomain_iff.mp hz)
  have hrhs_pos : 0 < Real.cosh (2 * z.re) * Real.cosh (2 * z.im) /
      (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)) :=
    div_pos (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) hden_pos
  have hsq : Real.cosh (tanSpecialSinhGordonSol z) ^ 2 =
      (Real.cosh (2 * z.re) * Real.cosh (2 * z.im) /
        (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im))) ^ 2 := by
    have hwsq := Real.cosh_sq_sub_sinh_sq (tanSpecialSinhGordonSol z)
    rw [sinh_tanSpecialSinhGordonSol] at hwsq
    have hwch : Real.cosh (tanSpecialSinhGordonSol z) ^ 2 =
        1 + ((Real.sinh (2 * z.re) + Real.sinh (2 * z.im)) /
          (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im))) ^ 2 := by linarith
    rw [hwch]
    have hx := Real.cosh_sq_sub_sinh_sq (2 * z.re)
    have hy := Real.cosh_sq_sub_sinh_sq (2 * z.im)
    have hden_ne := hden_pos.ne'
    field_simp [hden_ne]
    nlinarith [sq_nonneg (Real.sinh (2 * z.re)), sq_nonneg (Real.sinh (2 * z.im))]
  nlinarith [Real.cosh_pos (tanSpecialSinhGordonSol z)]

/-- **Section 3 special solution (Eq. `\label{specialsol1}`)**: `tanSpecialSinhGordonSol` solves
the elliptic sinh-Gordon equation `Δ w = 2 sinh(2 w)` on `tanSpecialDomain`. -/
theorem isSinhGordonSolOn_tanSpecialSinhGordonSol :
    IsSinhGordonSolOn 2 tanSpecialDomain tanSpecialSinhGordonSol := by
  refine ⟨isOpen_tanSpecialDomain, ?_, fun z hz ↦ ?_⟩
  · intro z hz
    have hden_ne : 1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im) ≠ 0 :=
      (sub_pos.mpr (mem_tanSpecialDomain_iff.mp hz)).ne'
    have hshx : ContDiff ℝ 2 (fun ζ : ℂ ↦ Real.sinh (2 * ζ.re)) :=
      Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff)
    have hshy : ContDiff ℝ 2 (fun ζ : ℂ ↦ Real.sinh (2 * ζ.im)) :=
      Real.contDiff_sinh.comp (contDiff_const.mul imCLM.contDiff)
    exact (Real.contDiff_arsinh.contDiffAt.comp z
      ((hshx.contDiffAt.add hshy.contDiffAt).div
        (contDiffAt_const.sub (hshx.contDiffAt.mul hshy.contDiffAt)) hden_ne)).contDiffWithinAt
  · -- Verify `Δ w = 2 sinh(2 w)` via `isSinhGordonSolOn_arsinh_tan_of_odes` locally near `z`
    let A : ℝ → ℝ := fun x ↦ Real.arctan (Real.sinh (2 * x))
    let B : ℝ → ℝ := fun y ↦ Real.arctan (Real.sinh (2 * y))
    have hA_cd : ContDiff ℝ 3 A :=
      Real.contDiff_arctan.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
    have hB_cd : ContDiff ℝ 3 B :=
      Real.contDiff_arctan.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
    have hA_der : ∀ x : ℝ, deriv A x = 2 / Real.cosh (2 * x) := fun x ↦ by
      have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hd : HasDerivAt A (2 / Real.cosh (2 * x)) x := by
        have h1 : HasDerivAt A (1 / (1 + Real.sinh (2 * x) ^ 2) * (Real.cosh (2 * x) * 2)) x := by
          convert (Real.hasDerivAt_arctan (Real.sinh (2 * x))).comp x
            ((Real.hasDerivAt_sinh (2 * x)).comp x h2x) using 1
          ext t; rfl
        convert h1 using 1
        have hx := Real.cosh_sq_sub_sinh_sq (2 * x)
        have hch_ne : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos _).ne'
        field_simp [hch_ne]; linarith
      exact hd.deriv
    have hB_der : ∀ y : ℝ, deriv B y = 2 / Real.cosh (2 * y) := hA_der
    have hA_der2 : ∀ x : ℝ, deriv (deriv A) x = -4 * Real.sinh (2 * x) / Real.cosh (2 * x) ^ 2 := by
      intro x
      rw [(Filter.EventuallyEq.of_eq (funext hA_der)).deriv_eq]
      have hch_ne : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos _).ne'
      have hd : HasDerivAt (fun t : ℝ ↦ 2 / Real.cosh (2 * t))
          (-4 * Real.sinh (2 * x) / Real.cosh (2 * x) ^ 2) x := by
        have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        have hinner : HasDerivAt (fun t : ℝ ↦ Real.cosh (2 * t)) (Real.sinh (2 * x) * 2) x :=
          (Real.hasDerivAt_cosh (2 * x)).comp x h2x
        convert (hasDerivAt_const x (2 : ℝ)).fun_mul (hinner.fun_inv hch_ne) using 1
        · ext t; ring
        · ring
      exact hd.deriv
    have hB_der2 : ∀ y : ℝ, deriv (deriv B) y = -4 * Real.sinh (2 * y) / Real.cosh (2 * y) ^ 2 :=
      hA_der2
    have hcos_pos : ∀ {x y : ℝ}, Real.sinh (2 * x) * Real.sinh (2 * y) < 1 →
        0 < Real.cos (A x + B y) := by
      intro x y hxy
      rw [Real.cos_add, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan]
      have hsqx : Real.sqrt (1 + Real.sinh (2 * x) ^ 2) = Real.cosh (2 * x) := by
        rw [show 1 + Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq (2 * x)], Real.sqrt_sq (Real.cosh_pos _).le]
      have hsqy : Real.sqrt (1 + Real.sinh (2 * y) ^ 2) = Real.cosh (2 * y) := by
        rw [show 1 + Real.sinh (2 * y) ^ 2 = Real.cosh (2 * y) ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq (2 * y)], Real.sqrt_sq (Real.cosh_pos _).le]
      rw [hsqx, hsqy]
      have hchx := Real.cosh_pos (2 * x)
      have hchy := Real.cosh_pos (2 * y)
      have h1 : 1 / Real.cosh (2 * x) * (1 / Real.cosh (2 * y)) -
          Real.sinh (2 * x) / Real.cosh (2 * x) * (Real.sinh (2 * y) / Real.cosh (2 * y)) =
          (1 - Real.sinh (2 * x) * Real.sinh (2 * y)) /
            (Real.cosh (2 * x) * Real.cosh (2 * y)) := by
        field_simp [hchx.ne', hchy.ne']
      rw [h1]
      exact div_pos (sub_pos.mpr hxy) (mul_pos hchx hchy)
    have htan_eq : ∀ {x y : ℝ}, Real.sinh (2 * x) * Real.sinh (2 * y) < 1 →
        Real.tan (A x + B y) =
          (Real.sinh (2 * x) + Real.sinh (2 * y)) /
            (1 - Real.sinh (2 * x) * Real.sinh (2 * y)) := by
      intro x y hxy
      have hsqx : Real.sqrt (1 + Real.sinh (2 * x) ^ 2) = Real.cosh (2 * x) := by
        rw [show 1 + Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq (2 * x)], Real.sqrt_sq (Real.cosh_pos _).le]
      have hsqy : Real.sqrt (1 + Real.sinh (2 * y) ^ 2) = Real.cosh (2 * y) := by
        rw [show 1 + Real.sinh (2 * y) ^ 2 = Real.cosh (2 * y) ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq (2 * y)], Real.sqrt_sq (Real.cosh_pos _).le]
      dsimp only [A, B]
      rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
        Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan, hsqx, hsqy]
      have hchx : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos _).ne'
      have hchy : Real.cosh (2 * y) ≠ 0 := (Real.cosh_pos _).ne'
      have hden : 1 - Real.sinh (2 * x) * Real.sinh (2 * y) ≠ 0 := (sub_pos.mpr hxy).ne'
      field_simp [hchx, hchy, hden]
    have hode : ∀ {x y : ℝ}, Real.sinh (2 * x) * Real.sinh (2 * y) < 1 →
        deriv (deriv A) x + deriv (deriv B) y =
          (4 - deriv A x ^ 2 - deriv B y ^ 2) * Real.tan (A x + B y) := by
      intro x y hxy
      rw [hA_der x, hB_der y, hA_der2 x, hB_der2 y, htan_eq hxy]
      have hchx : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos _).ne'
      have hchy : Real.cosh (2 * y) ≠ 0 := (Real.cosh_pos _).ne'
      have hden : 1 - Real.sinh (2 * x) * Real.sinh (2 * y) ≠ 0 := (sub_pos.mpr hxy).ne'
      have hx : Real.cosh (2 * x) ^ 2 = 1 + Real.sinh (2 * x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (2 * x)]
      have hy : Real.cosh (2 * y) ^ 2 = 1 + Real.sinh (2 * y) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (2 * y)]
      field_simp [hchx, hchy, hden]
      rw [hx, hy]; ring
    -- Choose a small open Cartesian rectangle `Ix × Iy ⊆ tanSpecialDomain` around `z`
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_tanSpecialDomain z hz
    let Ix : Set ℝ := Ioo (z.re - δ / 2) (z.re + δ / 2)
    let Iy : Set ℝ := Ioo (z.im - δ / 2) (z.im + δ / 2)
    have hsub_rect : openComplexRect Ix Iy ⊆ tanSpecialDomain := by
      intro ζ hζ
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq]
      have hre : |ζ.re - z.re| < δ / 2 :=
        abs_sub_lt_iff.mpr ⟨by linarith [hζ.1.2], by linarith [hζ.1.1]⟩
      have him : |ζ.im - z.im| < δ / 2 :=
        abs_sub_lt_iff.mpr ⟨by linarith [hζ.2.2], by linarith [hζ.2.1]⟩
      calc ‖ζ - z‖ ≤ |(ζ - z).re| + |(ζ - z).im| := Complex.norm_le_abs_re_add_abs_im (ζ - z)
        _ = |ζ.re - z.re| + |ζ.im - z.im| := by simp
        _ < δ / 2 + δ / 2 := add_lt_add hre him
        _ = δ := by linarith
    have hsub_xy : ∀ {x y : ℝ}, x ∈ Ix → y ∈ Iy →
        Real.sinh (2 * x) * Real.sinh (2 * y) < 1 := fun hx hy ↦ by
      simpa using hsub_rect (mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩)
    have hsol_rect := isSinhGordonSolOn_arsinh_tan_of_odes isOpen_Ioo isOpen_Ioo
      (hA_cd.contDiffOn) (hB_cd.contDiffOn)
      (fun x hx y hy ↦ (hcos_pos (hsub_xy hx hy)).ne')
      (fun x hx y hy ↦ hode (hsub_xy hx hy))
    have hz_rect : z ∈ openComplexRect Ix Iy :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hev : (fun ζ : ℂ ↦ Real.arsinh (Real.tan (A ζ.re + B ζ.im))) =ᶠ[𝓝 z]
        tanSpecialSinhGordonSol := by
      filter_upwards [(isOpen_openComplexRect isOpen_Ioo isOpen_Ioo).mem_nhds hz_rect] with ζ hζ
      dsimp only [tanSpecialSinhGordonSol]
      rw [htan_eq (hsub_rect hζ)]
    have hev_z : Real.arsinh (Real.tan (A z.re + B z.im)) = tanSpecialSinhGordonSol z := by
      dsimp only [tanSpecialSinhGordonSol]
      rw [htan_eq (hsub_rect hz_rect)]
    rw [(InnerProductSpace.laplacian_congr_nhds hev.symm).eq_of_nhds, ← hev_z]
    exact hsol_rect.2.2 z hz_rect

/-- Real part `R(x, y) = sech(2 y) - sinh(2 x) tanh(2 y)` of the harmonic map in Example 1
(Eq. `\label{R1}`). -/
noncomputable def tanExampleR (z : ℂ) : ℝ :=
  (Real.cosh (2 * z.im))⁻¹ - Real.sinh (2 * z.re) * Real.tanh (2 * z.im)

/-- Imaginary part `S(x, y) = sinh(2 x) sech(2 y) + tanh(2 y) - 2 y` of the harmonic map in
Example 1 (Eq. `\label{S1}`). -/
noncomputable def tanExampleS (z : ℂ) : ℝ :=
  Real.sinh (2 * z.re) * (Real.cosh (2 * z.im))⁻¹ + Real.tanh (2 * z.im) - 2 * z.im

/-- Complex harmonic map `u(x, y) = R(x, y) + i S(x, y)` of Example 1 (Eq. `\label{harmonic1}`). -/
noncomputable def tanExampleMap (z : ℂ) : ℂ :=
  (tanExampleR z : ℂ) + (tanExampleS z : ℂ) * I

private lemma contDiff_tanExampleR : ContDiff ℝ 2 tanExampleR :=
  (Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff)).inv
    (fun ζ ↦ (Real.cosh_pos (2 * ζ.im)).ne') |>.sub
    ((Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff)).mul
      (contDiff_tanh_real.comp (contDiff_const.mul imCLM.contDiff)))

private lemma contDiff_tanExampleS : ContDiff ℝ 2 tanExampleS :=
  (((Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff)).mul
    ((Real.contDiff_cosh.comp (contDiff_const.mul imCLM.contDiff)).inv
      (fun ζ ↦ (Real.cosh_pos (2 * ζ.im)).ne'))).add
    (contDiff_tanh_real.comp (contDiff_const.mul imCLM.contDiff))).sub
    (contDiff_const.mul imCLM.contDiff)

private lemma partial_tanExampleMap_eq (z : ℂ) :
    partialX tanExampleMap z =
      ((partialX tanExampleR z : ℝ) : ℂ) + ((partialX tanExampleS z : ℝ) : ℂ) * I ∧
    partialY tanExampleMap z =
      ((partialY tanExampleR z : ℝ) : ℂ) + ((partialY tanExampleS z : ℝ) : ℂ) * I := by
  have hcd_R := contDiff_tanExampleR.differentiable (by norm_num) z
  have hcd_S := contDiff_tanExampleS.differentiable (by norm_num) z
  have hcd_Rc : DifferentiableAt ℝ (fun ζ ↦ (tanExampleR ζ : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hcd_R
  have hcd_Sc : DifferentiableAt ℝ (fun ζ ↦ (tanExampleS ζ : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hcd_S
  refine ⟨?_, ?_⟩
  · unfold tanExampleMap
    rw [partialX_add hcd_Rc (hcd_Sc.fun_mul (differentiableAt_const I)),
      partialX_ofReal_comp hcd_R, partialX_mul hcd_Sc (differentiableAt_const I),
      partialX_ofReal_comp hcd_S, partialX_const, mul_zero, add_zero]
  · unfold tanExampleMap
    rw [partialY_add hcd_Rc (hcd_Sc.fun_mul (differentiableAt_const I)),
      partialY_ofReal_comp hcd_R, partialY_mul hcd_Sc (differentiableAt_const I),
      partialY_ofReal_comp hcd_S, partialY_const, mul_zero, add_zero]

/-- First-order partial derivatives of `tanExampleR` and `tanExampleS`. -/
theorem partial_tanExampleR_and_S (z : ℂ) :
    partialX tanExampleR z = -2 * Real.cosh (2 * z.re) * Real.tanh (2 * z.im) ∧
    partialY tanExampleR z =
      -2 * Real.tanh (2 * z.im) / Real.cosh (2 * z.im) -
        2 * Real.sinh (2 * z.re) / Real.cosh (2 * z.im) ^ 2 ∧
    partialX tanExampleS z = 2 * Real.cosh (2 * z.re) / Real.cosh (2 * z.im) ∧
    partialY tanExampleS z =
      -2 * Real.tanh (2 * z.im) *
        (Real.sinh (2 * z.re) / Real.cosh (2 * z.im) + Real.tanh (2 * z.im)) := by
  have hchy : Real.cosh (2 * z.im) ≠ 0 := (Real.cosh_pos _).ne'
  have hhyp_y : Real.cosh (2 * z.im) ^ 2 - Real.sinh (2 * z.im) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have h2y : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 z.im := by
    simpa using (hasDerivAt_id z.im).const_mul (2 : ℝ)
  have hd_sech : HasDerivAt (fun y : ℝ ↦ (Real.cosh (2 * y))⁻¹)
      (-2 * Real.tanh (2 * z.im) / Real.cosh (2 * z.im)) z.im := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * y)) (Real.sinh (2 * z.im) * 2) z.im :=
      (Real.hasDerivAt_cosh (2 * z.im)).comp z.im h2y
    convert h1.fun_inv hchy using 1
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hchy]
  have hd_tanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (2 * y))
      (2 / Real.cosh (2 * z.im) ^ 2) z.im := by
    have h1 := (hasDerivAt_tanh_real (2 * z.im)).comp z.im h2y
    convert h1 using 1
    · ext y; rfl
    · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hchy]; linarith
  have hd_shx : HasDerivAt (fun x : ℝ ↦ Real.sinh (2 * x)) (2 * Real.cosh (2 * z.re)) z.re := by
    have h2x : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z.re := by
      simpa using (hasDerivAt_id z.re).const_mul (2 : ℝ)
    have h1 := (Real.hasDerivAt_sinh (2 * z.re)).comp z.re h2x
    convert h1 using 1
    · ext x; rfl
    · ring
  have hcd_R : DifferentiableAt ℝ tanExampleR z :=
    contDiff_tanExampleR.differentiable (by norm_num) z
  have hcd_S : DifferentiableAt ℝ tanExampleS z :=
    contDiff_tanExampleS.differentiable (by norm_num) z
  have hRx : partialX tanExampleR z = -2 * Real.cosh (2 * z.re) * Real.tanh (2 * z.im) := by
    have hslice : (fun x : ℝ ↦ tanExampleR ((x : ℂ) + (z.im : ℂ) * I)) =
        fun x : ℝ ↦ (Real.cosh (2 * z.im))⁻¹ - Real.sinh (2 * x) * Real.tanh (2 * z.im) := by
      ext x; simp [tanExampleR]
    rw [partialX_eq_deriv hcd_R, hslice]
    have hd : HasDerivAt
        (fun x : ℝ ↦ (Real.cosh (2 * z.im))⁻¹ - Real.sinh (2 * x) * Real.tanh (2 * z.im))
        (0 - 2 * Real.cosh (2 * z.re) * Real.tanh (2 * z.im)) z.re := by
      convert (hasDerivAt_const z.re (Real.cosh (2 * z.im))⁻¹).fun_sub
        (hd_shx.fun_mul (hasDerivAt_const z.re (Real.tanh (2 * z.im)))) using 1
      ring
    rw [hd.deriv]; ring
  have hRy : partialY tanExampleR z =
      -2 * Real.tanh (2 * z.im) / Real.cosh (2 * z.im) -
        2 * Real.sinh (2 * z.re) / Real.cosh (2 * z.im) ^ 2 := by
    have hslice : (fun y : ℝ ↦ tanExampleR ((z.re : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ (Real.cosh (2 * y))⁻¹ - Real.sinh (2 * z.re) * Real.tanh (2 * y) := by
      ext y; simp [tanExampleR]
    rw [partialY_eq_deriv hcd_R, hslice]
    have hd : HasDerivAt
        (fun y : ℝ ↦ (Real.cosh (2 * y))⁻¹ - Real.sinh (2 * z.re) * Real.tanh (2 * y))
        (-2 * Real.tanh (2 * z.im) / Real.cosh (2 * z.im) -
          Real.sinh (2 * z.re) * (2 / Real.cosh (2 * z.im) ^ 2)) z.im := by
      convert hd_sech.fun_sub
        ((hasDerivAt_const z.im (Real.sinh (2 * z.re))).fun_mul hd_tanh) using 1
      ring
    rw [hd.deriv]; ring
  have hSx : partialX tanExampleS z = 2 * Real.cosh (2 * z.re) / Real.cosh (2 * z.im) := by
    have hslice : (fun x : ℝ ↦ tanExampleS ((x : ℂ) + (z.im : ℂ) * I)) =
        fun x : ℝ ↦ Real.sinh (2 * x) * (Real.cosh (2 * z.im))⁻¹ +
          Real.tanh (2 * z.im) - 2 * z.im := by
      ext x; simp [tanExampleS]
    rw [partialX_eq_deriv hcd_S, hslice]
    have hd : HasDerivAt
        (fun x : ℝ ↦ Real.sinh (2 * x) * (Real.cosh (2 * z.im))⁻¹ +
          Real.tanh (2 * z.im) - 2 * z.im)
        (2 * Real.cosh (2 * z.re) * (Real.cosh (2 * z.im))⁻¹) z.re := by
      convert ((hd_shx.fun_mul (hasDerivAt_const z.re (Real.cosh (2 * z.im))⁻¹)).fun_add
        (hasDerivAt_const z.re (Real.tanh (2 * z.im)))).fun_sub
        (hasDerivAt_const z.re (2 * z.im)) using 1
      ring
    rw [hd.deriv]; ring
  have hSy : partialY tanExampleS z =
      -2 * Real.tanh (2 * z.im) *
        (Real.sinh (2 * z.re) / Real.cosh (2 * z.im) + Real.tanh (2 * z.im)) := by
    have hslice : (fun y : ℝ ↦ tanExampleS ((z.re : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ Real.sinh (2 * z.re) * (Real.cosh (2 * y))⁻¹ +
          Real.tanh (2 * y) - 2 * y := by
      ext y; simp [tanExampleS]
    rw [partialY_eq_deriv hcd_S, hslice]
    have hd : HasDerivAt
        (fun y : ℝ ↦ Real.sinh (2 * z.re) * (Real.cosh (2 * y))⁻¹ + Real.tanh (2 * y) - 2 * y)
        (Real.sinh (2 * z.re) * (-2 * Real.tanh (2 * z.im) / Real.cosh (2 * z.im)) +
          2 / Real.cosh (2 * z.im) ^ 2 - 2) z.im := by
      have h2y : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 z.im := by
        simpa using (hasDerivAt_id z.im).const_mul (2 : ℝ)
      convert (((hasDerivAt_const z.im (Real.sinh (2 * z.re))).fun_mul hd_sech).fun_add
        hd_tanh).fun_sub h2y using 1
      ring
    rw [hd.deriv, Real.tanh_eq_sinh_div_cosh]
    field_simp [hchy]
    nlinarith [sq_nonneg (Real.sinh (2 * z.im))]
  exact ⟨hRx, hRy, hSx, hSy⟩

/-- **Example 1 characteristic PDE (Section 3, Eq. 21)**: on
`Ω₁ = {z ∈ tanSpecialDomain | sinh(2 z.re) + sinh(2 z.im) ≠ 0}`, `tanExampleMap` solves the
characteristic PDE `∂_x u + i coth(w) ∂_y u = 0` for `w = tanSpecialSinhGordonSol`. -/
theorem solvesCharacteristicPDEOn_tanExampleMap :
    SolvesCharacteristicPDEOn
      {z ∈ tanSpecialDomain | Real.sinh (2 * z.re) + Real.sinh (2 * z.im) ≠ 0}
      tanSpecialSinhGordonSol tanExampleMap := by
  intro z ⟨hz_dom, hsum_ne⟩
  have hden_pos : 0 < 1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im) :=
    sub_pos.mpr (mem_tanSpecialDomain_iff.mp hz_dom)
  have hsh_w : Real.sinh (tanSpecialSinhGordonSol z) ≠ 0 := by
    rw [sinh_tanSpecialSinhGordonSol]
    exact div_ne_zero hsum_ne hden_pos.ne'
  refine ⟨hsh_w, ?_⟩
  obtain ⟨hRx, hRy, hSx, hSy⟩ := partial_tanExampleR_and_S z
  have hchy : (Real.cosh (2 * z.im) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsum_c : ((Real.sinh (2 * z.re) + Real.sinh (2 * z.im) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr hsum_ne
  obtain ⟨hux, huy⟩ := partial_tanExampleMap_eq z
  rw [hux, huy, hRx, hRy, hSx, hSy, cosh_tanSpecialSinhGordonSol hz_dom,
    sinh_tanSpecialSinhGordonSol, Real.tanh_eq_sinh_div_cosh]
  set sx : ℝ := Real.sinh (2 * z.re)
  set cx : ℝ := Real.cosh (2 * z.re)
  set sy : ℝ := Real.sinh (2 * z.im)
  set cy : ℝ := Real.cosh (2 * z.im)
  have hden_ne : 1 - sx * sy ≠ 0 := hden_pos.ne'
  have hchy' : cy ≠ 0 := (Real.cosh_pos _).ne'
  have hsum' : sx + sy ≠ 0 := hsum_ne
  have hdiv_eq : (cx * cy / (1 - sx * sy)) / ((sx + sy) / (1 - sx * sy)) =
      cx * cy / (sx + sy) := by
    field_simp [hden_ne, hsum']
  simp_rw [← ofReal_div]
  rw [hdiv_eq]
  push_cast
  have hchy_c : (cy : ℂ) ≠ 0 := ofReal_ne_zero.mpr hchy'
  have hsum_cc : (sx : ℂ) + (sy : ℂ) ≠ 0 := by exact_mod_cast hsum'
  field_simp [hchy_c, hsum_cc]
  ring_nf; simp only [I_sq]; ring

/-- **Example 1 Beltrami correspondence (Section 3, Eq. `\label{harmonic1}`)**: on
`Ω₁ = {z ∈ tanSpecialDomain | sinh(2 z.re) + sinh(2 z.im) ≠ 0}`, `tanExampleMap` corresponds to
`tanSpecialSinhGordonSol` (`∂_{\bar z} u / ∂_z u = e^{-2 w}`). -/
theorem correspondsToSinhGordonOn_tanExampleMap :
    CorrespondsToSinhGordonOn
      {z ∈ tanSpecialDomain | Real.sinh (2 * z.re) + Real.sinh (2 * z.im) ≠ 0}
      tanSpecialSinhGordonSol tanExampleMap := by
  refine (correspondsToSinhGordonOn_iff_solvesCharacteristicPDEOn ?_ ?_).mpr
    solvesCharacteristicPDEOn_tanExampleMap
  · intro z hz
    exact (solvesCharacteristicPDEOn_tanExampleMap z hz).1
  · intro z ⟨hz_dom, _⟩
    obtain ⟨hRx, hRy, hSx, hSy⟩ := partial_tanExampleR_and_S z
    obtain ⟨hux, huy⟩ := partial_tanExampleMap_eq z
    intro huz0
    have him := congrArg Complex.im huz0
    rw [planarWirtingerDeriv_eq_partial, hux, huy, hRx, hRy, hSx, hSy, Real.tanh_eq_sinh_div_cosh]
      at him
    simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
      inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat, zero_im] at him
    have hchy : Real.cosh (2 * z.im) ≠ 0 := (Real.cosh_pos _).ne'
    have hnum_pos : 0 < Real.cosh (2 * z.re) * Real.cosh (2 * z.im) +
        (Real.sinh (2 * z.re) + Real.sinh (2 * z.im)) := by
      -- Since `cosh²(2x) cosh²(2y) - (sinh 2x + sinh 2y)² = (1 - sinh 2x sinh 2y)² > 0`,
      -- `cosh(2x) cosh(2y) > |sinh(2x) + sinh(2y)|`.
      have hsq_diff : (Real.cosh (2 * z.re) * Real.cosh (2 * z.im)) ^ 2 -
          (Real.sinh (2 * z.re) + Real.sinh (2 * z.im)) ^ 2 =
          (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)) ^ 2 := by
        have hx := Real.cosh_sq_sub_sinh_sq (2 * z.re)
        have hy := Real.cosh_sq_sub_sinh_sq (2 * z.im)
        nlinarith
      have hden_pos : 0 < 1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im) :=
        sub_pos.mpr (mem_tanSpecialDomain_iff.mp hz_dom)
      nlinarith [mul_pos (Real.cosh_pos (2 * z.re)) (Real.cosh_pos (2 * z.im)),
        sq_pos_of_pos hden_pos]
    field_simp [hchy] at him
    nlinarith

/-- First pullback metric coefficient `E(x, y) = 4 cosh²(2 x) cosh²(2 y) / (1 - sinh 2x sinh 2y)²`
of Example 1 (Eq. `\label{targetmetric}`). -/
noncomputable def tanExamplePullbackE (z : ℂ) : ℝ :=
  4 * (Real.cosh (2 * z.re) ^ 2 * Real.cosh (2 * z.im) ^ 2) /
    (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)) ^ 2

/-- Second pullback metric coefficient `G(x, y) = 4 (sinh 2x + sinh 2y)² / (1 - sinh 2x sinh 2y)²`
of Example 1 (Eq. `\label{targetmetric}`). -/
noncomputable def tanExamplePullbackG (z : ℂ) : ℝ :=
  4 * (Real.sinh (2 * z.re) + Real.sinh (2 * z.im)) ^ 2 /
    (1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im)) ^ 2

/-- **Example 1 target metric curvature `-1` (Section 3, Eq. `\label{targetmetric}`)**:
`tanExamplePullbackE = 4 cosh² w` and `tanExamplePullbackG = 4 sinh² w` for
`w = tanSpecialSinhGordonSol`, and the target metric Eq. has constant
Gaussian curvature `-1` wherever `sinh(2 z.re) + sinh(2 z.im) ≠ 0`. -/
theorem orthogonalCurvature2D_tanExampleMetric_eq_neg_one {z : ℂ} (hz : z ∈ tanSpecialDomain)
    (hsum : Real.sinh (2 * z.re) + Real.sinh (2 * z.im) ≠ 0) :
    tanExamplePullbackE z = 4 * Real.cosh (tanSpecialSinhGordonSol z) ^ 2 ∧
    tanExamplePullbackG z = 4 * Real.sinh (tanSpecialSinhGordonSol z) ^ 2 ∧
    orthogonalCurvature2D tanExamplePullbackE tanExamplePullbackG z = -1 := by
  have hE_eq : ∀ ζ ∈ tanSpecialDomain,
      tanExamplePullbackE ζ = 4 * Real.cosh (tanSpecialSinhGordonSol ζ) ^ 2 := by
    intro ζ hζ
    have hden_ne : 1 - Real.sinh (2 * ζ.re) * Real.sinh (2 * ζ.im) ≠ 0 :=
      (sub_pos.mpr (mem_tanSpecialDomain_iff.mp hζ)).ne'
    rw [tanExamplePullbackE, cosh_tanSpecialSinhGordonSol hζ]
    field_simp [hden_ne]
  have hG_eq : ∀ ζ : ℂ,
      tanExamplePullbackG ζ = 4 * Real.sinh (tanSpecialSinhGordonSol ζ) ^ 2 := by
    intro ζ
    rw [tanExamplePullbackG, sinh_tanSpecialSinhGordonSol, div_pow]; ring
  refine ⟨hE_eq z hz, hG_eq z, ?_⟩
  have hw_sol := isSinhGordonSolOn_tanSpecialSinhGordonSol
  have hw2 : ContDiffAt ℝ 2 tanSpecialSinhGordonSol z :=
    hw_sol.2.1.contDiffAt (isOpen_tanSpecialDomain.mem_nhds hz)
  have hden_pos : 0 < 1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im) :=
    sub_pos.mpr (mem_tanSpecialDomain_iff.mp hz)
  have hsh_ne : Real.sinh (tanSpecialSinhGordonSol z) ≠ 0 := by
    rw [sinh_tanSpecialSinhGordonSol]; exact div_ne_zero hsum hden_pos.ne'
  have hcurv := sinhGordonPullbackCurvature_eq_neg_one hw2 (hw_sol.2.2 z hz) hsh_ne
  have hev_G : tanExamplePullbackG = fun ζ ↦ 4 * Real.sinh (tanSpecialSinhGordonSol ζ) ^ 2 :=
    funext hG_eq
  have hev_innerX : (fun ζ ↦ partialX tanExamplePullbackG ζ /
        Real.sqrt (tanExamplePullbackE ζ * tanExamplePullbackG ζ)) =ᶠ[𝓝 z]
      fun ζ ↦ partialX (fun η ↦ 4 * Real.sinh (tanSpecialSinhGordonSol η) ^ 2) ζ /
        Real.sqrt ((4 * Real.cosh (tanSpecialSinhGordonSol ζ) ^ 2) *
          (4 * Real.sinh (tanSpecialSinhGordonSol ζ) ^ 2)) := by
    filter_upwards [isOpen_tanSpecialDomain.mem_nhds hz] with ζ hζ
    rw [hev_G, hE_eq ζ hζ]
  have hev_innerY : (fun ζ ↦ partialY tanExamplePullbackE ζ /
        Real.sqrt (tanExamplePullbackE ζ * tanExamplePullbackG ζ)) =ᶠ[𝓝 z]
      fun ζ ↦ partialY (fun η ↦ 4 * Real.cosh (tanSpecialSinhGordonSol η) ^ 2) ζ /
        Real.sqrt ((4 * Real.cosh (tanSpecialSinhGordonSol ζ) ^ 2) *
          (4 * Real.sinh (tanSpecialSinhGordonSol ζ) ^ 2)) := by
    filter_upwards [isOpen_tanSpecialDomain.mem_nhds hz] with ζ hζ
    have hev_Eζ : tanExamplePullbackE =ᶠ[𝓝 ζ]
        fun η ↦ 4 * Real.cosh (tanSpecialSinhGordonSol η) ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_tanSpecialDomain.mem_nhds hζ) hE_eq
    rw [hev_G, hE_eq ζ hζ, eventuallyEq_partialY hev_Eζ]
  rw [orthogonalCurvature2D_apply, hE_eq z hz, hG_eq z,
    eventuallyEq_partialX hev_innerX, eventuallyEq_partialY hev_innerY]
  exact hcurv

/-- **Example 1 harmonic map theorem (Section 3, Eq. `\label{harmonic1}`)**: on any open
subdomain `Ω ⊆ {z ∈ tanSpecialDomain | sinh(2 z.re) + sinh(2 z.im) ≠ 0}` mapped by
`tanExampleMap` into a `C²` isothermal target `(V, e^F |du|²)` normalized so that
`isothermalHopfDiff F tanExampleMap = 1` (Eq. `\label{Hopfnew}`), `tanExampleMap` is a harmonic
map (`IsIsothermalHarmonicMapOn Ω V F tanExampleMap`). -/
theorem isIsothermalHarmonicMapOn_tanExampleMap {Ω V : Set ℂ} {F : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hsub : Ω ⊆ {z ∈ tanSpecialDomain | Real.sinh (2 * z.re) + Real.sinh (2 * z.im) ≠ 0})
    (hmaps : MapsTo tanExampleMap Ω V) (hF2 : ContDiffOn ℝ 2 F V)
    (hhopf : ∀ z ∈ Ω, isothermalHopfDiff F tanExampleMap z = 1) :
    IsIsothermalHarmonicMapOn Ω V F tanExampleMap := by
  have hu2 : ContDiffOn ℝ 2 tanExampleMap Ω :=
    ((ofRealCLM.contDiff.comp contDiff_tanExampleR).add
      ((ofRealCLM.contDiff.comp contDiff_tanExampleS).mul contDiff_const)).contDiffOn
  refine isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds hΩ hV hmaps hu2 hF2
    (correspondsToSinhGordonOn_tanExampleMap.mono hsub) (fun z hz ↦ ?_) hhopf
  intro hw0
  obtain ⟨hz_dom, hsum⟩ := hsub hz
  have hsh := sinh_tanSpecialSinhGordonSol z
  rw [hw0, Real.sinh_zero] at hsh
  have hden_ne : 1 - Real.sinh (2 * z.re) * Real.sinh (2 * z.im) ≠ 0 :=
    (sub_pos.mpr (mem_tanSpecialDomain_iff.mp hz_dom)).ne'
  exact hsum ((div_eq_zero_iff.mp hsh.symm).resolve_right hden_ne)

end TangentHyperbolicSolutionAndExample

end Papers.arxiv_2212_09546
