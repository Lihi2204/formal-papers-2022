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
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic-Tangent Ansatz Solutions of the Elliptic Sine-Gordon Equation

This module formalizes Proposition 6, Corollary 2, and Proposition 7 (Section 4, lines 432–546)
of Giannis Polychrou, *Solutions of the Sinh-Gordon and sine-Gordon equations and applications*
(`arXiv:2212.09546`):

1. **Separated hyperbolic-tangent ansatz (Proposition 6, `\label{cdiffeq}`–`\label{ddiffeq}`)**:
   - `sineGordon_tanh_ansatz_odes` and `sineGordon_tanh_ansatz_integral_odes`: if `θ` solves
     `Δ θ = -2 sin(2 θ)` on a convex open rectangle `openComplexRect Ix Iy` with
     `sin(θ(x, y)) = tanh(C(x) + D(y))` (`c = C'`, `d = D'`), then under non-degeneracy
     `(c'(x))² = c(x)⁴ + c₄ c(x)² + c₅` and `(d'(y))² = d(y)⁴ - (8 + c₄) d(y)² + c₆` for
     constants `c₄, c₅, c₆` satisfying `16 + 4 c₄ = c₆ - c₅`.
   - `isSineGordonSolOn_tanh_ansatz_of_odes`: converse synthesis showing that separated
     hyperbolic-tangent solutions satisfying
     `c'(x) + d'(y) = (c(x)² + d(y)² - 4) tanh(C(x) + D(y))` solve `Δ θ = -2 sin(2 θ)`.
2. **Initial-value specialization (Corollary 2, `\label{ceq}`–`\label{deq}`)**:
   - `sineGordon_tanh_ansatz_initial_conditions`: for `c(0) = d(0) = 0`, `c'(0)² = 16 γ²`, and
     `d'(0)² = 16 δ²`, `c₅ = 16 γ²`, `c₆ = 16 δ²`, and `c₄ = 4 (δ² - γ² - 1)`.
   - `not_eq_printed_ceq_of_initial_conditions`: counterexample showing why Eqs.– require `-4 (1
     + γ² - δ²) c² + 16 γ²` rather than `+4 (1 + δ² - γ²) c² + 4 γ²`.
3. **Bäcklund integration (Proposition 7, Eq. 49)**:
   - `isSinhSineBacklundPairOn_tanh_ansatz_subcritical`: sharp subcritical (`|c(x)| < 2`)
     formula with trigonometric `tan` on non-singular intervals.
   - `isSinhSineBacklundPairOn_tanh_ansatz_supercritical` and
     `not_eq_printed_Sol3_of_supercritical`: sharp supercritical (`2 < |c(x)|`) hyperbolic `tanh`
     formula and explicit 2D supercritical `(w, θ)` Bäcklund-pair witness (`c(0) = 5`, `w(0) = 0`,
     `d(0) = 0`) showing Eq. 49's trigonometric `tan` fails for `|c(x)| > 2`.

## Main declarations

- `sineGordon_tanh_ansatz_odes`, `sineGordon_tanh_ansatz_integral_odes`,
  `isSineGordonSolOn_tanh_ansatz_of_odes`.
- `sineGordon_tanh_ansatz_initial_conditions`, `not_eq_printed_ceq_of_initial_conditions`.
- `backlundSinSliceX`, `backlundCosSliceY`, `backlundSol3CoeffL`,
  `isSinhSineBacklundPairOn_tanh_ansatz_subcritical`,
  `isSinhSineBacklundPairOn_tanh_ansatz_supercritical`, `not_eq_printed_Sol3_of_supercritical`.

## Source correspondence

- `arXiv:2212.09546`, Section 4:
  - Eqs. `\label{sineGordoneq}`–`\label{sin(theta)}` & Proposition 6 (`\label{cdiffeq}`–
    `\label{ddiffeq}`): `sineGordon_tanh_ansatz_odes`, `sineGordon_tanh_ansatz_integral_odes`,
    `isSineGordonSolOn_tanh_ansatz_of_odes`.
  - Corollary 2 (`\label{c0andd0}`, Eqs. `\label{ceq}`–`\label{deq}`):
    `sineGordon_tanh_ansatz_initial_conditions`, `not_eq_printed_ceq_of_initial_conditions`.
  - Proposition 7 (`\label{Sol3}`, Eq. 49): `isSinhSineBacklundPairOn_tanh_ansatz_subcritical`,
    `isSinhSineBacklundPairOn_tanh_ansatz_supercritical`, `not_eq_printed_Sol3_of_supercritical`.

## Formalization Notes

1. In Corollary 2 (Eqs. `\label{ceq}`–`\label{deq}`), substituting `c₅ = 16 γ²`, `c₆ = 16 δ²`
   into `16 + 4 c₄ = c₆ - c₅` gives `c₄ = 4 (δ² - γ² - 1) = -4 (1 + γ² - δ²)` (the printed text
   has `c₄ = 4 (γ² - δ² - 1)`), yielding `(c')² = c⁴ - 4 (1 + γ² - δ²) c² + 16 γ²` and
   `(d')² = d⁴ - 4 (1 + δ² - γ²) d² + 16 δ²`, whereas the printed equations display
   `+4 (1 + δ² - γ²) c² + 4 γ²` and `+4 (1 + γ² - δ²) d² + 4 δ²`.
2. In Proposition 7 (Eq. `\label{Sol3}`), the trigonometric `tan` formula applies in the
   subcritical regime `|c(x)| < 2` (away from poles), whereas in the supercritical regime
   `|c(x)| > 2` (for which `|4 - c²(x)| = c²(x) - 4`) the integration produces hyperbolic `tanh`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace Interval Laplacian Manifold Topology

/-! ### 1. Separated Hyperbolic-Tangent Ansatz ODEs (Section 4, Proposition 6) -/

section TanhAnsatzODEs

private lemma uIcc_subset_of_convex {I : Set ℝ} (hI : Convex ℝ I) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) : [[a, b]] ⊆ I := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab]; exact hI.ordConnected.out ha hb
  · rw [uIcc_of_ge hba]; exact hI.ordConnected.out hb ha

private lemma contDiff_tanh_real {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have heq : Real.tanh = fun t : ℝ ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh (fun t ↦ (Real.cosh_pos t).ne')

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

private lemma partialX_tanh_ansatz {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hC : ContDiffOn ℝ 1 C Ix)
    (hθ : ContDiffOn ℝ 1 θ (openComplexRect Ix Iy))
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    {x y : ℝ} (hx : x ∈ Ix) (hy : y ∈ Iy) :
    partialX θ ((x : ℂ) + (y : ℂ) * I) = Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv C x := by
  have hΩ : IsOpen (openComplexRect Ix Iy) := isOpen_openComplexRect hIx hIy
  have hzt : (x : ℂ) + (y : ℂ) * I ∈ openComplexRect Ix Iy :=
    mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hθd : DifferentiableAt ℝ θ ((x : ℂ) + (y : ℂ) * I) :=
    (hθ.contDiffAt (hΩ.mem_nhds hzt)).differentiableAt one_ne_zero
  have hCd : DifferentiableAt ℝ C x :=
    (hC.contDiffAt (hIx.mem_nhds hx)).differentiableAt one_ne_zero
  have hlhs : HasDerivAt (fun r : ℝ ↦ Real.sin (θ ((r : ℂ) + (y : ℂ) * I)))
      (Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * partialX θ ((x : ℂ) + (y : ℂ) * I)) x := by
    have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    have hcomp := (Real.hasDerivAt_sin (θ ((x : ℂ) + (y : ℂ) * I))).comp x
      (hθd.hasFDerivAt.comp_hasDerivAt x hγ)
    simpa only [Function.comp_def, partialX_apply] using hcomp
  have hrhs : HasDerivAt (fun r : ℝ ↦ Real.tanh (C r + D y))
      ((1 - Real.tanh (C x + D y) ^ 2) * deriv C x) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_tanh_real (C x + D y)).comp x (hCd.hasDerivAt.add_const (D y))
  have heq_fn : (fun r : ℝ ↦ Real.sin (θ ((r : ℂ) + (y : ℂ) * I))) =ᶠ[𝓝 x]
      fun r : ℝ ↦ Real.tanh (C r + D y) :=
    Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) fun r hr ↦ htanh r hr y hy
  have hd_eq := (hlhs.congr_of_eventuallyEq heq_fn.symm).unique hrhs
  have hsech :
      1 - Real.tanh (C x + D y) ^ 2 = Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ^ 2 := by
    rw [← htanh x hx y hy]
    linarith [Real.sin_sq_add_cos_sq (θ ((x : ℂ) + (y : ℂ) * I))]
  rw [hsech] at hd_eq
  have hcs_ne : Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0 := hcos x hx y hy
  have hmul : Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) *
      (partialX θ ((x : ℂ) + (y : ℂ) * I) -
        Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv C x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcs_ne)

private lemma partialY_tanh_ansatz {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hD : ContDiffOn ℝ 1 D Iy)
    (hθ : ContDiffOn ℝ 1 θ (openComplexRect Ix Iy))
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    {x y : ℝ} (hx : x ∈ Ix) (hy : y ∈ Iy) :
    partialY θ ((x : ℂ) + (y : ℂ) * I) = Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv D y := by
  have hΩ : IsOpen (openComplexRect Ix Iy) := isOpen_openComplexRect hIx hIy
  have hzs : (x : ℂ) + (y : ℂ) * I ∈ openComplexRect Ix Iy :=
    mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hθd : DifferentiableAt ℝ θ ((x : ℂ) + (y : ℂ) * I) :=
    (hθ.contDiffAt (hΩ.mem_nhds hzs)).differentiableAt one_ne_zero
  have hDd : DifferentiableAt ℝ D y :=
    (hD.contDiffAt (hIy.mem_nhds hy)).differentiableAt one_ne_zero
  have hlhs : HasDerivAt (fun r : ℝ ↦ Real.sin (θ ((x : ℂ) + (r : ℂ) * I)))
      (Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * partialY θ ((x : ℂ) + (y : ℂ) * I)) y := by
    have hγ : HasDerivAt (fun r : ℝ ↦ (x : ℂ) + (r : ℂ) * I) I y := by
      simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    have hcomp := (Real.hasDerivAt_sin (θ ((x : ℂ) + (y : ℂ) * I))).comp y
      (hθd.hasFDerivAt.comp_hasDerivAt y hγ)
    simpa only [Function.comp_def, partialY_apply] using hcomp
  have hrhs : HasDerivAt (fun r : ℝ ↦ Real.tanh (C x + D r))
      ((1 - Real.tanh (C x + D y) ^ 2) * deriv D y) y := by
    simpa only [Function.comp_def] using
      (hasDerivAt_tanh_real (C x + D y)).comp y (hDd.hasDerivAt.const_add (C x))
  have heq_fn : (fun r : ℝ ↦ Real.sin (θ ((x : ℂ) + (r : ℂ) * I))) =ᶠ[𝓝 y]
      fun r : ℝ ↦ Real.tanh (C x + D r) :=
    Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) fun r hr ↦ htanh x hx r hr
  have hd_eq := (hlhs.congr_of_eventuallyEq heq_fn.symm).unique hrhs
  have hsech :
      1 - Real.tanh (C x + D y) ^ 2 = Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ^ 2 := by
    rw [← htanh x hx y hy]
    linarith [Real.sin_sq_add_cos_sq (θ ((x : ℂ) + (y : ℂ) * I))]
  rw [hsech] at hd_eq
  have hcs_ne : Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0 := hcos x hx y hy
  have hmul : Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) *
      (partialY θ ((x : ℂ) + (y : ℂ) * I) -
        Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv D y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcs_ne)

private lemma partialXX_tanh_ansatz {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hC : ContDiffOn ℝ 2 C Ix)
    (hθ : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy))
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    {x y : ℝ} (hx : x ∈ Ix) (hy : y ∈ Iy) :
    partialX (partialX θ) ((x : ℂ) + (y : ℂ) * I) =
      -Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) *
          deriv C x ^ 2 +
        Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv (deriv C) x := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hΩ : IsOpen (openComplexRect Ix Iy) := isOpen_openComplexRect hIx hIy
  have hz : z ∈ openComplexRect Ix Iy := mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hθ2 : ContDiffAt ℝ 2 θ z := hθ.contDiffAt (hΩ.mem_nhds hz)
  have hC2 : ContDiffAt ℝ 2 C x := hC.contDiffAt (hIx.mem_nhds hx)
  have hpx_d : DifferentiableAt ℝ (partialX θ) z :=
    (contDiffAt_partialX hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (y : ℂ) * I) 1 x := by
    simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  have hlhs : HasDerivAt (fun r : ℝ ↦ partialX θ ((r : ℂ) + (y : ℂ) * I))
      (partialX (partialX θ) z) x := by
    simpa only [Function.comp_def, partialX_apply, z] using hpx_d.hasFDerivAt.comp_hasDerivAt x hγ
  have hCd2 : DifferentiableAt ℝ (deriv C) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
      ((hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hrhs : HasDerivAt (fun r : ℝ ↦ Real.cos (θ ((r : ℂ) + (y : ℂ) * I)) * deriv C r)
      (-Real.sin (θ z) * partialX θ z * deriv C x + Real.cos (θ z) * deriv (deriv C) x) x := by
    have hθd : DifferentiableAt ℝ θ z := hθ2.differentiableAt (by simp)
    have hcs := (Real.hasDerivAt_cos (θ z)).comp x (hθd.hasFDerivAt.comp_hasDerivAt x hγ)
    simpa only [Function.comp_def, partialX_apply, z] using hcs.fun_mul hCd2.hasDerivAt
  have hev : (fun r : ℝ ↦ partialX θ ((r : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 x]
      fun r : ℝ ↦ Real.cos (θ ((r : ℂ) + (y : ℂ) * I)) * deriv C r :=
    Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) fun r hr ↦
      partialX_tanh_ansatz hIx hIy (hC.of_le one_le_two) (hθ.of_le one_le_two) hcos htanh hr hy
  have hpx_eq := partialX_tanh_ansatz hIx hIy (hC.of_le one_le_two) (hθ.of_le one_le_two)
    hcos htanh hx hy
  rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs, show (x : ℂ) + (y : ℂ) * I = z from rfl]
    at *
  rw [hpx_eq]; ring

private lemma partialYY_tanh_ansatz {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hD : ContDiffOn ℝ 2 D Iy)
    (hθ : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy))
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    {x y : ℝ} (hx : x ∈ Ix) (hy : y ∈ Iy) :
    partialY (partialY θ) ((x : ℂ) + (y : ℂ) * I) =
      -Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) * Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) *
          deriv D y ^ 2 +
        Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv (deriv D) y := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hΩ : IsOpen (openComplexRect Ix Iy) := isOpen_openComplexRect hIx hIy
  have hz : z ∈ openComplexRect Ix Iy := mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hθ2 : ContDiffAt ℝ 2 θ z := hθ.contDiffAt (hΩ.mem_nhds hz)
  have hD2 : ContDiffAt ℝ 2 D y := hD.contDiffAt (hIy.mem_nhds hy)
  have hpy_d : DifferentiableAt ℝ (partialY θ) z :=
    (contDiffAt_partialY hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hγ : HasDerivAt (fun r : ℝ ↦ (x : ℂ) + (r : ℂ) * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  have hlhs : HasDerivAt (fun r : ℝ ↦ partialY θ ((x : ℂ) + (r : ℂ) * I))
      (partialY (partialY θ) z) y := by
    simpa only [Function.comp_def, partialY_apply, z] using hpy_d.hasFDerivAt.comp_hasDerivAt y hγ
  have hDd2 : DifferentiableAt ℝ (deriv D) y :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp y
      ((hD2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hrhs : HasDerivAt (fun r : ℝ ↦ Real.cos (θ ((x : ℂ) + (r : ℂ) * I)) * deriv D r)
      (-Real.sin (θ z) * partialY θ z * deriv D y + Real.cos (θ z) * deriv (deriv D) y) y := by
    have hθd : DifferentiableAt ℝ θ z := hθ2.differentiableAt (by simp)
    have hcs := (Real.hasDerivAt_cos (θ z)).comp y (hθd.hasFDerivAt.comp_hasDerivAt y hγ)
    simpa only [Function.comp_def, partialY_apply, z] using hcs.fun_mul hDd2.hasDerivAt
  have hev : (fun r : ℝ ↦ partialY θ ((x : ℂ) + (r : ℂ) * I)) =ᶠ[𝓝 y]
      fun r : ℝ ↦ Real.cos (θ ((x : ℂ) + (r : ℂ) * I)) * deriv D r :=
    Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) fun r hr ↦
      partialY_tanh_ansatz hIx hIy (hD.of_le one_le_two) (hθ.of_le one_le_two) hcos htanh hx hr
  have hpy_eq := partialY_tanh_ansatz hIx hIy (hD.of_le one_le_two) (hθ.of_le one_le_two)
    hcos htanh hx hy
  rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs, show (x : ℂ) + (y : ℂ) * I = z from rfl]
    at *
  rw [hpy_eq]; ring

private lemma tanh_ansatz_first_reduction {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hC : ContDiffOn ℝ 2 C Ix) (hD : ContDiffOn ℝ 2 D Iy)
    (hθ : IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y)) :
    ∀ x ∈ Ix, ∀ y ∈ Iy,
      deriv (deriv C) x + deriv (deriv D) y =
        (deriv C x ^ 2 + deriv D y ^ 2 - 4) * Real.tanh (C x + D y) := by
  intro x hx y hy
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz : z ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hθ2 : ContDiffAt ℝ 2 θ z := hθ.2.1.contDiffAt (hΩ.mem_nhds hz)
  have hθxx := partialXX_tanh_ansatz hIx hIy hC hθ.2.1 hcos htanh hx hy
  have hθyy := partialYY_tanh_ansatz hIx hIy hD hθ.2.1 hcos htanh hx hy
  have hpde := hθ.2.2 z hz
  rw [laplacian_eq_partialX_add_partialY hθ2, hθxx, hθyy, Real.sin_two_mul, htanh x hx y hy] at hpde
  have hcs_ne : Real.cos (θ z) ≠ 0 := hcos x hx y hy
  have hfac : Real.cos (θ z) *
      ((deriv (deriv C) x + deriv (deriv D) y) -
        (deriv C x ^ 2 + deriv D y ^ 2 - 4) * Real.tanh (C x + D y)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcs_ne)

/-- **Proposition 6 (`\label{cdiffeq}`–`\label{ddiffeq}`)**: if `θ` solves the elliptic sine-Gordon
equation `Δ θ = -2 sin(2 θ)` on a convex open rectangle `Ω = openComplexRect Ix Iy` of the
separated hyperbolic-tangent form `sin(θ(x, y)) = tanh(C(x) + D(y))` (`c = deriv C`, `d = deriv D`),
then under non-degeneracy (`c(x) ≠ 0`, `d(y) ≠ 0`, `d'(y) ≠ 0`, `cos(θ(x, y)) ≠ 0`), there exist
constants `c₄, c₅, c₆ : ℝ` such that `16 + 4 * c₄ = c₆ - c₅`,
`(deriv c x)² = (c x)⁴ + c₄ * (c x)² + c₅`, and
`(deriv d y)² = (d y)⁴ - (8 + c₄) * (d y)² + c₆`. -/
theorem sineGordon_tanh_ansatz_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy)
    (hx_ne : Ix.Nonempty) (hy_ne : Iy.Nonempty)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hC : ContDiffOn ℝ 4 C Ix) (hD : ContDiffOn ℝ 4 D Iy)
    (hθ : IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    (hc_ne : ∀ x ∈ Ix, deriv C x ≠ 0) (hd_ne : ∀ y ∈ Iy, deriv D y ≠ 0)
    (hd'_ne : ∀ y ∈ Iy, deriv (deriv D) y ≠ 0) :
    let c : ℝ → ℝ := deriv C
    let d : ℝ → ℝ := deriv D
    ∃ c₄ c₅ c₆ : ℝ, 16 + 4 * c₄ = c₆ - c₅ ∧
      (∀ x ∈ Ix, deriv c x ^ 2 = (c x) ^ 4 + c₄ * (c x) ^ 2 + c₅) ∧
      (∀ y ∈ Iy, deriv d y ^ 2 = (d y) ^ 4 - (8 + c₄) * (d y) ^ 2 + c₆) := by
  intro c d
  have hred := tanh_ansatz_first_reduction hIx hIy (hC.of_le (by norm_num))
    (hD.of_le (by norm_num)) hθ hcos htanh
  have hc3 : ContDiffOn ℝ 3 c Ix := hC.deriv_of_isOpen hIx (by norm_num)
  have hd3 : ContDiffOn ℝ 3 d Iy := hD.deriv_of_isOpen hIy (by norm_num)
  have hc'2 : ContDiffOn ℝ 2 (deriv c) Ix := hc3.deriv_of_isOpen hIx (by norm_num)
  have hd'2 : ContDiffOn ℝ 2 (deriv d) Iy := hd3.deriv_of_isOpen hIy (by norm_num)
  -- Differentiate `c'(x) + d'(y) = (c(x)² + d(y)² - 4) tanh(C(x) + D(y))` in `x` for Eq. `candd`
  have hcandd : ∀ x ∈ Ix, ∀ y ∈ Iy,
      c x * ((c x ^ 2 + d y ^ 2 - 4) ^ 2 - (deriv c x + deriv d y) ^ 2) =
        deriv (deriv c) x * (c x ^ 2 + d y ^ 2 - 4) -
          2 * c x * deriv c x * (deriv c x + deriv d y) := by
    intro x hx y hy
    have hCd : DifferentiableAt ℝ C x :=
      (hC.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have hcd : DifferentiableAt ℝ c x :=
      (hc3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have hc'd : DifferentiableAt ℝ (deriv c) x :=
      (hc'2.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
    have hlhs : HasDerivAt (fun t : ℝ ↦ deriv c t + deriv d y) (deriv (deriv c) x) x :=
      hc'd.hasDerivAt.add_const (deriv d y)
    have htanh_der : HasDerivAt (fun t : ℝ ↦ Real.tanh (C t + D y))
        ((1 - Real.tanh (C x + D y) ^ 2) * c x) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_tanh_real (C x + D y)).comp x (hCd.hasDerivAt.add_const (D y))
    have hfac_der : HasDerivAt (fun t : ℝ ↦ c t ^ 2 + d y ^ 2 - 4)
        (2 * c x * deriv c x) x := by
      have hp := ((hcd.hasDerivAt.pow 2).add_const (d y ^ 2)).sub_const 4
      convert hp using 1; ring
    have hrhs := hfac_der.fun_mul htanh_der
    have hev : (fun t : ℝ ↦ deriv c t + deriv d y) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (c t ^ 2 + d y ^ 2 - 4) * Real.tanh (C t + D y) :=
      Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) fun t ht ↦ hred t ht y hy
    have hd := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have hrel := hred x hx y hy
    change deriv c x + deriv d y = (c x ^ 2 + d y ^ 2 - 4) * Real.tanh (C x + D y) at hrel
    rw [hrel, hd]; ring
  -- Differentiate Eq. `candd` with respect to `y` to separate variables
  have hsep : ∀ x ∈ Ix, ∀ y ∈ Iy,
      deriv (deriv c) x / c x - 2 * c x ^ 2 = -deriv (deriv d) y / d y + 2 * d y ^ 2 - 8 := by
    intro x hx y hy
    have hdd : DifferentiableAt ℝ d y :=
      (hd3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
    have hd'd : DifferentiableAt ℝ (deriv d) y :=
      (hd'2.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
    have hfac_y : HasDerivAt (fun s : ℝ ↦ c x ^ 2 + d s ^ 2 - 4) (2 * d y * deriv d y) y := by
      have hp := ((hdd.hasDerivAt.pow 2).const_add (c x ^ 2)).sub_const 4
      convert hp using 1; ring
    have hsum_y : HasDerivAt (fun s : ℝ ↦ deriv c x + deriv d s) (deriv (deriv d) y) y :=
      hd'd.hasDerivAt.const_add (deriv c x)
    have hlhs : HasDerivAt
        (fun s : ℝ ↦ c x * ((c x ^ 2 + d s ^ 2 - 4) ^ 2 - (deriv c x + deriv d s) ^ 2))
        (4 * c x * d y * deriv d y * (c x ^ 2 + d y ^ 2 - 4) -
          2 * c x * (deriv c x + deriv d y) * deriv (deriv d) y) y :=
      (((hfac_y.pow 2).fun_sub (hsum_y.pow 2)).const_mul (c x)) |>.congr_deriv (by ring)
    have hrhs : HasDerivAt
        (fun s : ℝ ↦ deriv (deriv c) x * (c x ^ 2 + d s ^ 2 - 4) -
          2 * c x * deriv c x * (deriv c x + deriv d s))
        (2 * deriv (deriv c) x * d y * deriv d y -
          2 * c x * deriv c x * deriv (deriv d) y) y :=
      ((hfac_y.const_mul (deriv (deriv c) x)).fun_sub
        (hsum_y.const_mul (2 * c x * deriv c x))).congr_deriv (by ring)
    have hev :
        (fun s : ℝ ↦ c x * ((c x ^ 2 + d s ^ 2 - 4) ^ 2 - (deriv c x + deriv d s) ^ 2)) =ᶠ[𝓝 y]
        fun s : ℝ ↦ deriv (deriv c) x * (c x ^ 2 + d s ^ 2 - 4) -
          2 * c x * deriv c x * (deriv c x + deriv d s) :=
      Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) fun s hs ↦ hcandd x hx s hs
    have hd := (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
    have hd'_ne_y : 2 * deriv d y ≠ 0 := mul_ne_zero two_ne_zero (hd'_ne y hy)
    have hzero : (2 * deriv d y) *
        ((2 * c x ^ 3 - deriv (deriv c) x) * d y +
          ((2 * d y ^ 2 - 8) * d y - deriv (deriv d) y) * c x) = 0 := by
      linear_combination hd
    have hcross : (deriv (deriv c) x - 2 * c x ^ 3) * d y =
        ((2 * d y ^ 2 - 8) * d y - deriv (deriv d) y) * c x := by
      linear_combination -((mul_eq_zero.mp hzero).resolve_left hd'_ne_y)
    have hcx : c x ≠ 0 := hc_ne x hx
    have hdy : d y ≠ 0 := hd_ne y hy
    field_simp [hcx, hdy]; linarith
  rcases hy_ne with ⟨y₀, hy₀⟩
  rcases hx_ne with ⟨x₀, hx₀⟩
  set c₄ : ℝ := -deriv (deriv d) y₀ / d y₀ + 2 * d y₀ ^ 2 - 8
  have hc_2nd : ∀ x ∈ Ix, deriv (deriv c) x - 2 * c x ^ 3 = c₄ * c x := by
    intro x hx
    have hs : deriv (deriv c) x / c x = c₄ + 2 * c x ^ 2 := by
      have h0 := hsep x hx y₀ hy₀
      dsimp only [c₄]; linarith
    have hcx : c x ≠ 0 := hc_ne x hx
    rw [div_eq_iff hcx] at hs
    linear_combination hs
  have hd_2nd : ∀ y ∈ Iy, deriv (deriv d) y - 2 * d y ^ 3 = -(8 + c₄) * d y := by
    intro y hy
    have hs : deriv (deriv d) y / d y = 2 * d y ^ 2 - 8 - c₄ := by
      have h0 := (hsep x₀ hx₀ y hy).symm.trans (hsep x₀ hx₀ y₀ hy₀)
      dsimp only [c₄]; simp only [neg_div] at h0 ⊢; linarith
    have hdy : d y ≠ 0 := hd_ne y hy
    rw [div_eq_iff hdy] at hs
    linear_combination hs
  have hc_int : ∃ c₅ : ℝ, ∀ x ∈ Ix, deriv c x ^ 2 = (c x) ^ 4 + c₄ * (c x) ^ 2 + c₅ := by
    obtain ⟨c₅, hc₅⟩ := const_of_deriv_eq_zero_on_convex hIx hIx_conv ⟨x₀, hx₀⟩
      (f := fun x : ℝ ↦ deriv c x ^ 2 - c x ^ 4 - c₄ * c x ^ 2)
      (fun x hx ↦
        ((((hc'2.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)).pow 2).fun_sub
          (((hc3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)).pow 4)).fun_sub
          ((((hc3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)).pow 2).const_mul c₄)
          |>.differentiableWithinAt)
      (fun x hx ↦ by
        have hcd : DifferentiableAt ℝ c x :=
          (hc3.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
        have hc'd : DifferentiableAt ℝ (deriv c) x :=
          (hc'2.contDiffAt (hIx.mem_nhds hx)).differentiableAt (by simp)
        have hd : HasDerivAt (fun t : ℝ ↦ deriv c t ^ 2 - c t ^ 4 - c₄ * c t ^ 2) 0 x := by
          have hd0 := ((hc'd.hasDerivAt.pow 2).fun_sub (hcd.hasDerivAt.pow 4)).fun_sub
            ((hcd.hasDerivAt.pow 2).const_mul c₄)
          have h2 := hc_2nd x hx
          convert hd0 using 1
          simp only [Nat.add_one_sub_one]
          linear_combination -2 * deriv c x * h2
        exact hd.deriv)
    exact ⟨c₅, fun x hx ↦ by linarith [hc₅ x hx]⟩
  have hd_int : ∃ c₆ : ℝ, ∀ y ∈ Iy, deriv d y ^ 2 = (d y) ^ 4 - (8 + c₄) * (d y) ^ 2 + c₆ := by
    obtain ⟨c₆, hc₆⟩ := const_of_deriv_eq_zero_on_convex hIy hIy_conv ⟨y₀, hy₀⟩
      (f := fun y : ℝ ↦ deriv d y ^ 2 - d y ^ 4 + (8 + c₄) * d y ^ 2)
      (fun y hy ↦
        ((((hd'2.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)).pow 2).fun_sub
          (((hd3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)).pow 4)).fun_add
          ((((hd3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)).pow 2).const_mul
            (8 + c₄))
          |>.differentiableWithinAt)
      (fun y hy ↦ by
        have hdd : DifferentiableAt ℝ d y :=
          (hd3.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
        have hd'd : DifferentiableAt ℝ (deriv d) y :=
          (hd'2.contDiffAt (hIy.mem_nhds hy)).differentiableAt (by simp)
        have hd : HasDerivAt (fun s : ℝ ↦ deriv d s ^ 2 - d s ^ 4 + (8 + c₄) * d s ^ 2) 0 y := by
          have hd0 := ((hd'd.hasDerivAt.pow 2).fun_sub (hdd.hasDerivAt.pow 4)).fun_add
            ((hdd.hasDerivAt.pow 2).const_mul (8 + c₄))
          have h2 := hd_2nd y hy
          convert hd0 using 1
          simp only [Nat.add_one_sub_one]
          linear_combination -2 * deriv d y * h2
        exact hd.deriv)
    exact ⟨c₆, fun y hy ↦ by linarith [hc₆ y hy]⟩
  rcases hc_int with ⟨c₅, hc₅⟩
  rcases hd_int with ⟨c₆, hc₆⟩
  refine ⟨c₄, c₅, c₆, ?_, hc₅, hc₆⟩
  have hrel := hcandd x₀ hx₀ y₀ hy₀
  have hc2_0 := hc_2nd x₀ hx₀
  have hc1_0 := hc₅ x₀ hx₀
  have hd1_0 := hc₆ y₀ hy₀
  have hcx0 := hc_ne x₀ hx₀
  have halg : ∀ k : ℝ,
      deriv (deriv c) x₀ - 2 * c x₀ ^ 3 = k * c x₀ →
      deriv c x₀ ^ 2 = (c x₀) ^ 4 + k * (c x₀) ^ 2 + c₅ →
      deriv d y₀ ^ 2 = (d y₀) ^ 4 - (8 + k) * (d y₀) ^ 2 + c₆ →
      c x₀ * ((16 + 4 * k) - (c₆ - c₅)) = 0 := fun k hc2 hc1 hd1 ↦ by
    linear_combination hrel + (c x₀ ^ 2 + d y₀ ^ 2 - 4) * hc2 - c x₀ * hc1 + c x₀ * hd1
  exact sub_eq_zero.mp ((mul_eq_zero.mp (halg c₄ hc2_0 hc1_0 hd1_0)).resolve_left hcx0)

/-- Integral-parameterization form of Proposition 6 (`\label{cdiffeq}`–`\label{ddiffeq}`): when
`C(x) = C₀ + ∫ t in 0..x, c t` and `D(y) = D₀ + ∫ s in 0..y, d s`, `deriv C = c` and `deriv D = d`
on `Ix` and `Iy`. -/
theorem sineGordon_tanh_ansatz_integral_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy) (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {c d : ℝ → ℝ} {θ : ℂ → ℝ} (C₀ D₀ : ℝ)
    (hc : ContDiffOn ℝ 3 c Ix) (hd : ContDiffOn ℝ 3 d Iy)
    (hθ : IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) =
        Real.tanh (C₀ + D₀ + (∫ t in (0 : ℝ)..x, c t) + (∫ s in (0 : ℝ)..y, d s)))
    (hc_ne : ∀ x ∈ Ix, c x ≠ 0) (hd_ne : ∀ y ∈ Iy, d y ≠ 0)
    (hd'_ne : ∀ y ∈ Iy, deriv d y ≠ 0) :
    ∃ c₄ c₅ c₆ : ℝ, 16 + 4 * c₄ = c₆ - c₅ ∧
      (∀ x ∈ Ix, deriv c x ^ 2 = (c x) ^ 4 + c₄ * (c x) ^ 2 + c₅) ∧
      (∀ y ∈ Iy, deriv d y ^ 2 = (d y) ^ 4 - (8 + c₄) * (d y) ^ 2 + c₆) := by
  let C : ℝ → ℝ := fun x ↦ C₀ + ∫ t in (0 : ℝ)..x, c t
  let D : ℝ → ℝ := fun y ↦ D₀ + ∫ s in (0 : ℝ)..y, d s
  have hC_der : ∀ x ∈ Ix, HasDerivAt C (c x) x := fun x hx ↦ by
    have hsub : [[(0 : ℝ), x]] ⊆ Ix := uIcc_subset_of_convex hIx_conv hx0 hx
    have hc_all : ∀ t ∈ Ix, ContinuousAt c t := fun t ht ↦
      hc.continuousOn.continuousAt (hIx.mem_nhds ht)
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hc.continuousOn.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIx hc_all x hx) (hc_all x hx)
    exact hftc.const_add C₀
  have hD_der : ∀ y ∈ Iy, HasDerivAt D (d y) y := fun y hy ↦ by
    have hsub : [[(0 : ℝ), y]] ⊆ Iy := uIcc_subset_of_convex hIy_conv hy0 hy
    have hd_all : ∀ s ∈ Iy, ContinuousAt d s := fun s hs ↦
      hd.continuousOn.continuousAt (hIy.mem_nhds hs)
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hd.continuousOn.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIy hd_all y hy) (hd_all y hy)
    exact hftc.const_add D₀
  have hC_cd : ContDiffOn ℝ 4 C Ix := fun x hx ↦ by
    have hc3_clm : ContDiffAt ℝ (3 : ℕ)
        (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (c t)) x :=
      contDiffAt_const.smulRight (hc.contDiffAt (hIx.mem_nhds hx))
    have h4 : ContDiffAt ℝ ((3 : ℕ) + 1) C x :=
      (contDiffAt_succ_iff_hasFDerivAt (n := (3 : ℕ))).mpr
        ⟨fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (c t),
          ⟨Ix, hIx.mem_nhds hx, fun t ht ↦ (hC_der t ht).hasFDerivAt⟩, hc3_clm⟩
    exact (show ContDiffAt ℝ 4 C x from h4).contDiffWithinAt
  have hD_cd : ContDiffOn ℝ 4 D Iy := fun y hy ↦ by
    have hd3_clm : ContDiffAt ℝ (3 : ℕ)
        (fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (d s)) y :=
      contDiffAt_const.smulRight (hd.contDiffAt (hIy.mem_nhds hy))
    have h4 : ContDiffAt ℝ ((3 : ℕ) + 1) D y :=
      (contDiffAt_succ_iff_hasFDerivAt (n := (3 : ℕ))).mpr
        ⟨fun s : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (d s),
          ⟨Iy, hIy.mem_nhds hy, fun s hs ↦ (hD_der s hs).hasFDerivAt⟩, hd3_clm⟩
    exact (show ContDiffAt ℝ 4 D y from h4).contDiffWithinAt
  have hc_eq : ∀ x ∈ Ix, deriv C x = c x := fun x hx ↦ (hC_der x hx).deriv
  have hd_eq : ∀ y ∈ Iy, deriv D y = d y := fun y hy ↦ (hD_der y hy).deriv
  have hd'_eq : ∀ y ∈ Iy, deriv (deriv D) y = deriv d y := fun y hy ↦
    (Filter.eventuallyEq_of_mem (hIy.mem_nhds hy) hd_eq).deriv_eq
  obtain ⟨c₄, c₅, c₆, hc4, hc5, hc6⟩ := sineGordon_tanh_ansatz_odes hIx hIy hIx_conv hIy_conv
    ⟨0, hx0⟩ ⟨0, hy0⟩ hC_cd hD_cd hθ hcos
    (fun x hx y hy ↦ by
      have : C x + D y = C₀ + D₀ + (∫ t in (0 : ℝ)..x, c t) + (∫ s in (0 : ℝ)..y, d s) := by
        simp [C, D]; ring
      rw [this]; exact htanh x hx y hy)
    (fun x hx ↦ by rw [hc_eq x hx]; exact hc_ne x hx)
    (fun y hy ↦ by rw [hd_eq y hy]; exact hd_ne y hy)
    (fun y hy ↦ by rw [hd'_eq y hy]; exact hd'_ne y hy)
  refine ⟨c₄, c₅, c₆, hc4, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hdc : deriv (deriv C) x = deriv c x :=
      (Filter.eventuallyEq_of_mem (hIx.mem_nhds hx) hc_eq).deriv_eq
    have h := hc5 x hx
    rwa [hdc, hc_eq x hx] at h
  · have hdd : deriv (deriv D) y = deriv d y := hd'_eq y hy
    have h := hc6 y hy
    rwa [hdd, hd_eq y hy] at h

/-- **Converse synthesis for the separated hyperbolic-tangent ansatz**: if `C ∈ C³(Ix)`,
`D ∈ C³(Iy)`, and `θ ∈ C²(openComplexRect Ix Iy)` satisfies `sin(θ(x, y)) = tanh(C(x) + D(y))`,
`cos(θ(x, y)) ≠ 0`, and `C''(x) + D''(y) = (C'(x)² + D'(y)² - 4) tanh(C(x) + D(y))`, then `θ`
solves `Δ θ = -2 sin(2 θ)` on `openComplexRect Ix Iy`. -/
theorem isSineGordonSolOn_tanh_ansatz_of_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {θ : ℂ → ℝ} (hC : ContDiffOn ℝ 3 C Ix) (hD : ContDiffOn ℝ 3 D Iy)
    (hθ_cd : ContDiffOn ℝ 2 θ (openComplexRect Ix Iy))
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    (hode : ∀ x ∈ Ix, ∀ y ∈ Iy,
      deriv (deriv C) x + deriv (deriv D) y =
        (deriv C x ^ 2 + deriv D y ^ 2 - 4) * Real.tanh (C x + D y)) :
    IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ := by
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  refine ⟨hΩ, hθ_cd, fun z hz ↦ ?_⟩
  have hθ2 : ContDiffAt ℝ 2 θ z := hθ_cd.contDiffAt (hΩ.mem_nhds hz)
  have hθxx := partialXX_tanh_ansatz hIx hIy (hC.of_le (by norm_num)) hθ_cd hcos htanh hz.1 hz.2
  have hθyy := partialYY_tanh_ansatz hIx hIy (hD.of_le (by norm_num)) hθ_cd hcos htanh hz.1 hz.2
  rw [re_add_im z] at hθxx hθyy
  rw [laplacian_eq_partialX_add_partialY hθ2, hθxx, hθyy, Real.sin_two_mul]
  have hode_z := hode z.re hz.1 z.im hz.2
  have hsin_z : Real.sin (θ z) = Real.tanh (C z.re + D z.im) := by
    have h := htanh z.re hz.1 z.im hz.2; rwa [re_add_im] at h
  rw [← hsin_z] at hode_z
  linear_combination Real.cos (θ z) * hode_z

end TanhAnsatzODEs

/-! ### 2. Initial-Value Specialization (Section 4, Corollary 2 / `\label{c0andd0}`) -/

section TanhAnsatzInitialConditions

/-- **Corollary 2 (`\label{c0andd0}`, Eqs. `\label{ceq}`–`\label{deq}` — sharp repair)**: if `c`
and `d` satisfy the separated hyperbolic-tangent ODEs with `16 + 4 * c₄ = c₆ - c₅` and initial
values `c(0) = d(0) = 0`, `deriv c 0 ^ 2 = 16 * γ ^ 2`, and `deriv d 0 ^ 2 = 16 * δ ^ 2`, then
`c₅ = 16 * γ ^ 2`, `c₆ = 16 * δ ^ 2`, `c₄ = 4 * (δ ^ 2 - γ ^ 2 - 1)`, and
`(deriv c x) ^ 2 = (c x) ^ 4 - 4 * (1 + γ ^ 2 - δ ^ 2) * (c x) ^ 2 + 16 * γ ^ 2`,
`(deriv d y) ^ 2 = (d y) ^ 4 - 4 * (1 + δ ^ 2 - γ ^ 2) * (d y) ^ 2 + 16 * δ ^ 2`. -/
theorem sineGordon_tanh_ansatz_initial_conditions {c d : ℝ → ℝ} {c₄ c₅ c₆ γ δ : ℝ}
    (hrel : 16 + 4 * c₄ = c₆ - c₅)
    (hc_ode : ∀ x : ℝ, deriv c x ^ 2 = (c x) ^ 4 + c₄ * (c x) ^ 2 + c₅)
    (hd_ode : ∀ y : ℝ, deriv d y ^ 2 = (d y) ^ 4 - (8 + c₄) * (d y) ^ 2 + c₆)
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hc'0 : deriv c 0 ^ 2 = 16 * γ ^ 2) (hd'0 : deriv d 0 ^ 2 = 16 * δ ^ 2) :
    c₅ = 16 * γ ^ 2 ∧ c₆ = 16 * δ ^ 2 ∧ c₄ = 4 * (δ ^ 2 - γ ^ 2 - 1) ∧
      (∀ x : ℝ, deriv c x ^ 2 = (c x) ^ 4 - 4 * (1 + γ ^ 2 - δ ^ 2) * (c x) ^ 2 + 16 * γ ^ 2) ∧
      (∀ y : ℝ,
        deriv d y ^ 2 = (d y) ^ 4 - 4 * (1 + δ ^ 2 - γ ^ 2) * (d y) ^ 2 + 16 * δ ^ 2) := by
  have hc5 : c₅ = 16 * γ ^ 2 := by
    have h := hc_ode 0; rw [hc0] at h; linarith
  have hc6 : c₆ = 16 * δ ^ 2 := by
    have h := hd_ode 0; rw [hd0] at h; linarith
  have hc4 : c₄ = 4 * (δ ^ 2 - γ ^ 2 - 1) := by linarith
  refine ⟨hc5, hc6, hc4, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hc_ode x, hc4, hc5]; ring
  · rw [hd_ode y, hc4, hc6]; ring

/-- **Counterexample to printed Eqs.–**: for
`c(x) = Real.sqrt 2 * Real.tanh (Real.sqrt 2 * x)` and `γ = δ = 1 / 2`, `c` satisfies `c 0 = 0`,
`deriv c 0 ^ 2 = 16 * γ ^ 2` (`= 4`), and the repaired ODE
`deriv c x ^ 2 = c x ^ 4 - 4 * (1 + γ ^ 2 - δ ^ 2) * c x ^ 2 + 16 * γ ^ 2`, whereas at `x = 0`
the printed Eq. right-hand side evaluates to `4 * γ ^ 2 = 1 ≠ 4 = deriv c 0 ^ 2`.
-/
theorem not_eq_printed_ceq_of_initial_conditions :
    let c : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.tanh (Real.sqrt 2 * x)
    let γ : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    c 0 = 0 ∧ deriv c 0 ^ 2 = 16 * γ ^ 2 ∧
      (∀ x : ℝ, deriv c x ^ 2 =
        (c x) ^ 4 - 4 * (1 + γ ^ 2 - δ ^ 2) * (c x) ^ 2 + 16 * γ ^ 2) ∧
      deriv c 0 ^ 2 ≠ (c 0) ^ 4 + 4 * (1 + δ ^ 2 - γ ^ 2) * (c 0) ^ 2 + 4 * γ ^ 2 := by
  intro c γ δ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hder : ∀ x : ℝ, deriv c x = 2 - c x ^ 2 := by
    intro x
    have hd :
        HasDerivAt c (Real.sqrt 2 * ((1 - Real.tanh (Real.sqrt 2 * x) ^ 2) * Real.sqrt 2)) x :=
      ((hasDerivAt_tanh_real (Real.sqrt 2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2))).const_mul (Real.sqrt 2)
    rw [hd.deriv]
    dsimp only [c]
    have hmul : Real.sqrt 2 * ((1 - Real.tanh (Real.sqrt 2 * x) ^ 2) * Real.sqrt 2) =
        Real.sqrt 2 ^ 2 * (1 - Real.tanh (Real.sqrt 2 * x) ^ 2) := by ring
    rw [hmul, mul_pow, hsq2]; ring
  refine ⟨by simp [c], ?_, fun x ↦ ?_, ?_⟩
  · rw [hder 0]; simp [c]; norm_num [γ]
  · rw [hder x]; dsimp only [γ, δ]; ring
  · rw [hder 0]; simp [c]; norm_num [γ]

end TanhAnsatzInitialConditions

/-! ### 3. Bäcklund Integration of Sinh-Gordon Solutions (Section 4, Proposition 7) -/

section TanhAnsatzBacklund

/-- Horizontal slice integral `X(x) = ∫_0^x sin(θ(t, 0)) dt` in Section 4, Proposition 7. -/
noncomputable def backlundSinSliceX (θ : ℂ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sin (θ (t : ℂ))

/-- Vertical slice integral `Y(x, y) = ∫_0^y cos(θ(x, s)) ds` in Section 4, Proposition 7. -/
noncomputable def backlundCosSliceY (θ : ℂ → ℝ) (x y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, Real.cos (θ ((x : ℂ) + (s : ℂ) * I))

/-- Coefficient `L(x) = √|4 - c(x)²| / (c(x) - 2)` in Section 4, Proposition 7. -/
noncomputable def backlundSol3CoeffL (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt |4 - c x ^ 2| / (c x - 2)

@[simp] lemma backlundSinSliceX_zero (θ : ℂ → ℝ) : backlundSinSliceX θ 0 = 0 := by
  simp [backlundSinSliceX]

@[simp] lemma backlundCosSliceY_zero_right (θ : ℂ → ℝ) (x : ℝ) :
    backlundCosSliceY θ x 0 = 0 := by
  simp [backlundCosSliceY]

private lemma tanh_half_backlund_sliceX {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {C D : ℝ → ℝ} {w θ : ℂ → ℝ} (hD : ContDiffOn ℝ 1 D Iy)
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    (hd0 : deriv D 0 = 0) :
    ∀ x ∈ Ix,
      Real.tanh (w (x : ℂ) / 2) =
        Real.tanh (w 0 / 2) * Real.exp (-2 * backlundSinSliceX θ x) := by
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  have hθy0 : ∀ x ∈ Ix, partialY θ (x : ℂ) = 0 := fun x hx ↦ by
    have h := partialY_tanh_ansatz hIx hIy hD hB.2.2.1 hcos htanh hx hy0
    simpa [hd0] using h
  have hX_der : ∀ x ∈ Ix, HasDerivAt (backlundSinSliceX θ) (Real.sin (θ (x : ℂ))) x := by
    intro x hx
    have hsub : [[(0 : ℝ), x]] ⊆ Ix := uIcc_subset_of_convex hIx_conv hx0 hx
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.sin (θ (t : ℂ))) Ix :=
      Real.continuous_sin.comp_continuousOn
        (hB.2.2.1.continuousOn.comp ofRealCLM.continuous.continuousOn
          fun t ht ↦ by rw [mem_openComplexRect_iff]; simpa using ⟨ht, hy0⟩)
    have hc_all : ∀ t ∈ Ix, ContinuousAt (fun t : ℝ ↦ Real.sin (θ (t : ℂ))) t := fun t ht ↦
      hcont.continuousAt (hIx.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIx hc_all x hx) (hc_all x hx)
  let φ : ℝ → ℝ := fun x ↦ Real.tanh (w (x : ℂ) / 2) * Real.exp (2 * backlundSinSliceX θ x)
  have hφ_der : ∀ x ∈ Ix, HasDerivAt φ 0 x := by
    intro x hx
    have hz : (x : ℂ) ∈ Ω := by rw [mem_openComplexRect_iff]; simpa using ⟨hx, hy0⟩
    have hwd : DifferentiableAt ℝ w (x : ℂ) :=
      (hB.2.1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
    have hwx : HasDerivAt (fun t : ℝ ↦ w (t : ℂ)) (partialX w (x : ℂ)) x := by
      have hcomp := hwd.hasFDerivAt.comp_hasDerivAt x (ofRealCLM.hasDerivAt (x := x))
      simpa only [Function.comp_def, ofRealCLM_apply, ofReal_one, partialX_apply] using hcomp
    have hth : HasDerivAt (fun t : ℝ ↦ Real.tanh (w (t : ℂ) / 2))
        ((1 - Real.tanh (w (x : ℂ) / 2) ^ 2) * (partialX w (x : ℂ) / 2)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_tanh_real (w (x : ℂ) / 2)).comp x (hwx.div_const 2)
    have hex : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * backlundSinSliceX θ t))
        (Real.exp (2 * backlundSinSliceX θ x) * (2 * Real.sin (θ (x : ℂ)))) x :=
      (Real.hasDerivAt_exp _).comp x ((hX_der x hx).const_mul 2)
    have hb1 := (hB.2.2.2 (x : ℂ) hz).1
    rw [hθy0 x hx, sub_zero] at hb1
    have hhalf : (1 - Real.tanh (w (x : ℂ) / 2) ^ 2) * Real.sinh (w (x : ℂ)) =
        2 * Real.tanh (w (x : ℂ) / 2) := by
      have hch : Real.cosh (w (x : ℂ) / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have h2 := Real.sinh_two_mul (w (x : ℂ) / 2)
      have hmul2 : 2 * (w (x : ℂ) / 2) = w (x : ℂ) := by ring
      rw [hmul2] at h2
      rw [h2, Real.tanh_eq_sinh_div_cosh]
      have hhyp := Real.cosh_sq_sub_sinh_sq (w (x : ℂ) / 2)
      field_simp [hch]; linear_combination Real.sinh (w (x : ℂ) / 2) * hhyp
    convert hth.mul hex using 1
    rw [hb1]
    have hmul_eq : (1 - Real.tanh (w (x : ℂ) / 2) ^ 2) *
          (-2 * Real.sinh (w (x : ℂ)) * Real.sin (θ (x : ℂ)) / 2) =
        -(2 * Real.tanh (w (x : ℂ) / 2)) * Real.sin (θ (x : ℂ)) := by
      linear_combination -Real.sin (θ (x : ℂ)) * hhalf
    rw [hmul_eq]; ring
  obtain ⟨k, hk⟩ := const_of_deriv_eq_zero_on_convex hIx hIx_conv ⟨0, hx0⟩
    (fun x hx ↦ (hφ_der x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hφ_der x hx).deriv)
  have hk0 : k = Real.tanh (w 0 / 2) := by
    have h := hk 0 hx0
    simpa [φ] using h.symm
  intro x hx
  have h := hk x hx
  rw [hk0] at h
  dsimp only [φ] at h
  have hmul := congrArg (· * Real.exp (-2 * backlundSinSliceX θ x)) h
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hzero_exp : 2 * backlundSinSliceX θ x + -2 * backlundSinSliceX θ x = 0 := by ring
  rw [hzero_exp, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma riccati_tanh_half_sliceY {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {C D : ℝ → ℝ} {w θ : ℂ → ℝ} (hC : ContDiffOn ℝ 1 C Ix)
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    {x : ℝ} (hx : x ∈ Ix) {y : ℝ} (hy : y ∈ Iy) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh (w ((x : ℂ) + (s : ℂ) * I) / 2))
      (-(1 / 2) * ((deriv C x + 2) + (2 - deriv C x) *
        Real.tanh (w ((x : ℂ) + (y : ℂ) * I) / 2) ^ 2) *
        Real.cos (θ ((x : ℂ) + (y : ℂ) * I))) y := by
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  have hz : (x : ℂ) + (y : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
  have hθx : partialX θ ((x : ℂ) + (y : ℂ) * I) =
      Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * deriv C x :=
    partialX_tanh_ansatz hIx hIy hC hB.2.2.1 hcos htanh hx hy
  have hwd : DifferentiableAt ℝ w ((x : ℂ) + (y : ℂ) * I) :=
    (hB.2.1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
  have hwy : HasDerivAt (fun s : ℝ ↦ w ((x : ℂ) + (s : ℂ) * I))
      (partialY w ((x : ℂ) + (y : ℂ) * I)) y := by
    have hγ : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
      simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    have hcomp := hwd.hasFDerivAt.comp_hasDerivAt y hγ
    simpa only [Function.comp_def, partialY_apply] using hcomp
  have hb2 := (hB.2.2.2 ((x : ℂ) + (y : ℂ) * I) hz).2
  rw [hθx] at hb2
  have hch_id : (1 - Real.tanh (w ((x : ℂ) + (y : ℂ) * I) / 2) ^ 2) *
      Real.cosh (w ((x : ℂ) + (y : ℂ) * I)) =
      1 + Real.tanh (w ((x : ℂ) + (y : ℂ) * I) / 2) ^ 2 := by
    have hch : Real.cosh (w ((x : ℂ) + (y : ℂ) * I) / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h2 := Real.cosh_two_mul (w ((x : ℂ) + (y : ℂ) * I) / 2)
    have hmul2 : 2 * (w ((x : ℂ) + (y : ℂ) * I) / 2) = w ((x : ℂ) + (y : ℂ) * I) := by ring
    rw [hmul2] at h2
    rw [h2, Real.tanh_eq_sinh_div_cosh]
    have hhyp := Real.cosh_sq_sub_sinh_sq (w ((x : ℂ) + (y : ℂ) * I) / 2)
    field_simp [hch]
    nlinarith [sq_nonneg (Real.cosh (w ((x : ℂ) + (y : ℂ) * I) / 2)),
      sq_nonneg (Real.sinh (w ((x : ℂ) + (y : ℂ) * I) / 2))]
  have hth : HasDerivAt (fun s : ℝ ↦ Real.tanh (w ((x : ℂ) + (s : ℂ) * I) / 2))
      ((1 - Real.tanh (w ((x : ℂ) + (y : ℂ) * I) / 2) ^ 2) *
        (partialY w ((x : ℂ) + (y : ℂ) * I) / 2)) y := by
    simpa only [Function.comp_def] using
      (hasDerivAt_tanh_real (w ((x : ℂ) + (y : ℂ) * I) / 2)).comp y (hwy.div_const 2)
  have hwy_val : partialY w ((x : ℂ) + (y : ℂ) * I) =
      -(2 * Real.cosh (w ((x : ℂ) + (y : ℂ) * I)) + deriv C x) *
        Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) := by linarith
  convert hth using 1
  rw [hwy_val]
  linear_combination Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) * hch_id

private lemma riccati_uniqueness_on_convex {Iy : Set ℝ} (hIy : IsOpen Iy) (hIy_conv : Convex ℝ Iy)
    (hy0 : (0 : ℝ) ∈ Iy) (c₀ : ℝ) {φ u v : ℝ → ℝ} (hφ : ContinuousOn φ Iy)
    (hu0 : u 0 = v 0)
    (hu : ∀ y ∈ Iy, HasDerivAt u (-(1 / 2) * ((c₀ + 2) + (2 - c₀) * u y ^ 2) * φ y) y)
    (hv : ∀ y ∈ Iy, HasDerivAt v (-(1 / 2) * ((c₀ + 2) + (2 - c₀) * v y ^ 2) * φ y) y) :
    ∀ y ∈ Iy, u y = v y := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2) * (2 - c₀) * (u s + v s) * φ s
  have hg_cont : ContinuousOn g Iy := by
    have hu_cont : ContinuousOn u Iy := fun y hy ↦ (hu y hy).continuousAt.continuousWithinAt
    have hv_cont : ContinuousOn v Iy := fun y hy ↦ (hv y hy).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (hu_cont.add hv_cont)).mul hφ
  let P : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, g s
  have hP_der : ∀ y ∈ Iy, HasDerivAt P (g y) y := by
    intro y hy
    have hsub : [[(0 : ℝ), y]] ⊆ Iy := uIcc_subset_of_convex hIy_conv hy0 hy
    have hg_all : ∀ s ∈ Iy, ContinuousAt g s := fun s hs ↦ hg_cont.continuousAt (hIy.mem_nhds hs)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono hsub).intervalIntegrable)
      (ContinuousAt.stronglyMeasurableAtFilter hIy hg_all y hy) (hg_all y hy)
  let ψ : ℝ → ℝ := fun y ↦ (u y - v y) * Real.exp (P y)
  have hψ_der : ∀ y ∈ Iy, HasDerivAt ψ 0 y := by
    intro y hy
    have hex : HasDerivAt (fun s ↦ Real.exp (P s)) (Real.exp (P y) * g y) y :=
      (Real.hasDerivAt_exp (P y)).comp y (hP_der y hy)
    convert ((hu y hy).fun_sub (hv y hy)).fun_mul hex using 1
    dsimp only [g]; ring
  obtain ⟨k, hk⟩ := const_of_deriv_eq_zero_on_convex hIy hIy_conv ⟨0, hy0⟩
    (fun y hy ↦ (hψ_der y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hψ_der y hy).deriv)
  have hk0 : k = 0 := by
    have h := hk 0 hy0
    simpa [ψ, hu0] using h.symm
  intro y hy
  have h := hk y hy
  rw [hk0] at h
  dsimp only [ψ] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _))

private lemma subcritical_riccati_alg {L A₀ T c ω Cθ : ℝ} (hd : L - A₀ * T ≠ 0)
    (hL2 : L ^ 2 * (2 - c) = c + 2) (hω : -(1 / 2) * (2 - c) * L = ω) :
    -(1 / 2) * ((c + 2) + (2 - c) * (L * (A₀ + L * T) / (L - A₀ * T)) ^ 2) * Cθ =
      (L * (L * ((1 + T ^ 2) * (ω * Cθ))) * (L - A₀ * T) -
        L * (A₀ + L * T) * -(A₀ * ((1 + T ^ 2) * (ω * Cθ)))) / (L - A₀ * T) ^ 2 := by
  rw [← hL2, ← hω]; field_simp [hd]; ring

private lemma supercritical_riccati_alg {L A₀ T c ω Cθ : ℝ} (hd : L - A₀ * T ≠ 0)
    (hL2 : L ^ 2 * (c - 2) = c + 2) (hω : (1 / 2) * (c - 2) * L = ω) :
    -(1 / 2) * ((c + 2) + (2 - c) * (L * (A₀ - L * T) / (L - A₀ * T)) ^ 2) * Cθ =
      (L * -(L * ((1 - T ^ 2) * (ω * Cθ))) * (L - A₀ * T) -
        L * (A₀ - L * T) * -(A₀ * ((1 - T ^ 2) * (ω * Cθ)))) / (L - A₀ * T) ^ 2 := by
  rw [← hL2, ← hω]; field_simp [hd]; ring

private lemma continuousOn_cos_sliceY {Ix Iy : Set ℝ} {θ : ℂ → ℝ}
    (hθ : ContDiffOn ℝ 1 θ (openComplexRect Ix Iy)) {x : ℝ} (hx : x ∈ Ix) :
    ContinuousOn (fun r : ℝ ↦ Real.cos (θ ((x : ℂ) + (r : ℂ) * I))) Iy :=
  Real.continuous_cos.comp_continuousOn
    (hθ.continuousOn.comp
      (continuous_const.add (ofRealCLM.continuous.mul continuous_const)).continuousOn
      fun _ hr ↦ mk_mem_openComplexRect_iff.mpr ⟨hx, hr⟩)

private lemma hasDerivAt_backlundCosSliceY {Ix Iy : Set ℝ} (hIy : IsOpen Iy)
    (hIy_conv : Convex ℝ Iy) (hy0 : (0 : ℝ) ∈ Iy) {θ : ℂ → ℝ}
    (hθ : ContDiffOn ℝ 1 θ (openComplexRect Ix Iy)) {x : ℝ} (hx : x ∈ Ix) {s : ℝ} (hs : s ∈ Iy) :
    HasDerivAt (fun r : ℝ ↦ backlundCosSliceY θ x r)
      (Real.cos (θ ((x : ℂ) + (s : ℂ) * I))) s := by
  have hsub : [[(0 : ℝ), s]] ⊆ Iy := uIcc_subset_of_convex hIy_conv hy0 hs
  have hcont := continuousOn_cos_sliceY hθ hx
  have hc_all : ∀ r ∈ Iy, ContinuousAt (fun r : ℝ ↦ Real.cos (θ ((x : ℂ) + (r : ℂ) * I))) r :=
    fun r hr ↦ hcont.continuousAt (hIy.mem_nhds hr)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono hsub).intervalIntegrable)
    (ContinuousAt.stronglyMeasurableAtFilter hIy hc_all s hs) (hc_all s hs)

/-- **Proposition 7 (`\label{Sol3}`, Eq. 49 — subcritical branch `|c(x)| < 2`)**: on a convex open
rectangle `Ω = openComplexRect Ix Iy` containing `0`, if `(w, θ)` is a Bäcklund pair with
`sin(θ(x, y)) = tanh(C(x) + D(y))`, `cos(θ(x, y)) ≠ 0`, `c = deriv C`, `d = deriv D`, `d(0) = 0`,
and `|c(x)| < 2` (`c(x)² < 4`), then away from the tangent singularities
`cos(ω Y(x, y)) ≠ 0` and `L(x) - A₀ tan(ω Y(x, y)) ≠ 0`,
`tanh(w(x, y) / 2) = L(x) * (A₀ + L(x) tan(ω Y(x, y))) / (L(x) - A₀ tan(ω Y(x, y)))`, where
`ω = √(4 - c(x)²) / 2`, `L(x) = √|4 - c(x)²| / (c(x) - 2)`, and
`A₀ = tanh(w(0) / 2) e^{-2 X(x)}`. -/
theorem isSinhSineBacklundPairOn_tanh_ansatz_subcritical {Ix Iy : Set ℝ}
    (hIx : IsOpen Ix) (hIy : IsOpen Iy) (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy)
    (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {C D : ℝ → ℝ} {w θ : ℂ → ℝ} (hC : ContDiffOn ℝ 1 C Ix) (hD : ContDiffOn ℝ 1 D Iy)
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    (hd0 : deriv D 0 = 0) {x : ℝ} (hx : x ∈ Ix) (hc_sub : |deriv C x| < 2)
    (hcos_Y : ∀ y ∈ Iy,
      Real.cos ((Real.sqrt (4 - deriv C x ^ 2) / 2) * backlundCosSliceY θ x y) ≠ 0)
    (hden : ∀ y ∈ Iy,
      backlundSol3CoeffL (deriv C) x -
        (Real.tanh (w 0 / 2) * Real.exp (-2 * backlundSinSliceX θ x)) *
          Real.tan ((Real.sqrt (4 - deriv C x ^ 2) / 2) * backlundCosSliceY θ x y) ≠ 0) :
    let c := deriv C
    let L := backlundSol3CoeffL c x
    let A₀ := Real.tanh (w 0 / 2) * Real.exp (-2 * backlundSinSliceX θ x)
    let ω := Real.sqrt (4 - c x ^ 2) / 2
    ∀ y ∈ Iy,
      Real.tanh (w ((x : ℂ) + (y : ℂ) * I) / 2) =
        L * (A₀ + L * Real.tan (ω * backlundCosSliceY θ x y)) /
          (L - A₀ * Real.tan (ω * backlundCosSliceY θ x y)) := by
  intro c L A₀ ω y hy
  have hc_sq : c x ^ 2 < 4 := by nlinarith [sq_abs (c x), abs_nonneg (c x)]
  have h4c_pos : 0 < 4 - c x ^ 2 := by linarith
  have hc2_neg : c x - 2 < 0 := by have h := abs_lt.mp hc_sub; linarith
  have hL_eq : L = Real.sqrt (4 - c x ^ 2) / (c x - 2) := by
    dsimp only [L, backlundSol3CoeffL]; rw [abs_of_pos h4c_pos]
  have hL_sq : L ^ 2 = (c x + 2) / (2 - c x) := by
    rw [hL_eq, div_pow, Real.sq_sqrt h4c_pos.le]
    have hne : c x - 2 ≠ 0 := hc2_neg.ne
    have hne2 : 2 - c x ≠ 0 := by linarith
    field_simp [hne, hne2]; ring
  have hω_L : -(1 / 2) * (2 - c x) * L = ω := by
    rw [hL_eq]; dsimp only [ω]; field_simp [hc2_neg.ne]; ring
  let u : ℝ → ℝ := fun s ↦ Real.tanh (w ((x : ℂ) + (s : ℂ) * I) / 2)
  let v : ℝ → ℝ := fun s ↦
    L * (A₀ + L * Real.tan (ω * backlundCosSliceY θ x s)) /
      (L - A₀ * Real.tan (ω * backlundCosSliceY θ x s))
  have hu0 : u 0 = v 0 := by
    have h0 := tanh_half_backlund_sliceX hIx hIy hIx_conv hx0 hy0 hD hB hcos htanh hd0 x hx
    have hL_ne : L ≠ 0 := by
      rw [hL_eq]; exact div_ne_zero (Real.sqrt_pos.mpr h4c_pos).ne' hc2_neg.ne
    simp only [u, v, ofReal_zero, zero_mul, add_zero, backlundCosSliceY_zero_right, mul_zero,
      Real.tan_zero, sub_zero]
    dsimp only [A₀]; rw [h0]; field_simp [hL_ne]
  have hv_der : ∀ s ∈ Iy,
      HasDerivAt v (-(1 / 2) * ((c x + 2) + (2 - c x) * v s ^ 2) *
        Real.cos (θ ((x : ℂ) + (s : ℂ) * I))) s := by
    intro s hs
    set T := Real.tan (ω * backlundCosSliceY θ x s)
    have hsec : 1 / Real.cos (ω * backlundCosSliceY θ x s) ^ 2 = 1 + T ^ 2 := by
      have hcs : Real.cos (ω * backlundCosSliceY θ x s) ≠ 0 := hcos_Y s hs
      have hsc := Real.cos_sq_add_sin_sq (ω * backlundCosSliceY θ x s)
      dsimp only [T]
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcs), hsc]
    have hT_der : HasDerivAt (fun r : ℝ ↦ Real.tan (ω * backlundCosSliceY θ x r))
        ((1 + T ^ 2) * (ω * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)))) s := by
      rw [← hsec]
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_tan (hcos_Y s hs)).comp s
          ((hasDerivAt_backlundCosSliceY hIy hIy_conv hy0 hB.2.2.1 hx hs).const_mul ω)
    have hnum_der : HasDerivAt (fun r : ℝ ↦ L * (A₀ + L * Real.tan (ω * backlundCosSliceY θ x r)))
        (L * (L * ((1 + T ^ 2) * (ω * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)))))) s :=
      ((hT_der.const_mul L).const_add A₀).const_mul L
    have hden_der : HasDerivAt (fun r : ℝ ↦ L - A₀ * Real.tan (ω * backlundCosSliceY θ x r))
        (-(A₀ * ((1 + T ^ 2) * (ω * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)))))) s :=
      (hT_der.const_mul A₀).const_sub L
    have hL2 : L ^ 2 * (2 - c x) = c x + 2 := by
      rw [hL_sq]; field_simp [show 2 - c x ≠ 0 by linarith]
    exact (hnum_der.fun_div hden_der (hden s hs)).congr_deriv
      (subcritical_riccati_alg (hden s hs) hL2 hω_L).symm
  exact riccati_uniqueness_on_convex hIy hIy_conv hy0 (c x)
    (continuousOn_cos_sliceY hB.2.2.1 hx) hu0
    (fun s hs ↦ riccati_tanh_half_sliceY hIx hIy hC hB hcos htanh hx hs) hv_der y hy

/-- **Proposition 7 (`\label{Sol3}`, Eq. 49 — supercritical branch `2 < |c(x)|`)**: when
`2 < |c(x)|` (`4 < c(x)²`), `|4 - c(x)²| = c(x)² - 4 > 0` and the Riccati integration produces the
hyperbolic tangent formula
`tanh(w(x, y) / 2) = L(x) * (A₀ - L(x) tanh(ω Y(x, y))) / (L(x) - A₀ tanh(ω Y(x, y)))`
where `ω = √(c(x)² - 4) / 2`, `L(x) = √|4 - c(x)²| / (c(x) - 2)`, and
`A₀ = tanh(w(0) / 2) e^{-2 X(x)}`. -/
theorem isSinhSineBacklundPairOn_tanh_ansatz_supercritical {Ix Iy : Set ℝ}
    (hIx : IsOpen Ix) (hIy : IsOpen Iy) (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy)
    (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {C D : ℝ → ℝ} {w θ : ℂ → ℝ} (hC : ContDiffOn ℝ 1 C Ix) (hD : ContDiffOn ℝ 1 D Iy)
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ)
    (hcos : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0)
    (htanh : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y))
    (hd0 : deriv D 0 = 0) {x : ℝ} (hx : x ∈ Ix) (hc_sup : 2 < |deriv C x|)
    (hden : ∀ y ∈ Iy,
      backlundSol3CoeffL (deriv C) x -
        (Real.tanh (w 0 / 2) * Real.exp (-2 * backlundSinSliceX θ x)) *
          Real.tanh ((Real.sqrt (deriv C x ^ 2 - 4) / 2) * backlundCosSliceY θ x y) ≠ 0) :
    let c := deriv C
    let L := backlundSol3CoeffL c x
    let A₀ := Real.tanh (w 0 / 2) * Real.exp (-2 * backlundSinSliceX θ x)
    let ω := Real.sqrt (c x ^ 2 - 4) / 2
    ∀ y ∈ Iy,
      Real.tanh (w ((x : ℂ) + (y : ℂ) * I) / 2) =
        L * (A₀ - L * Real.tanh (ω * backlundCosSliceY θ x y)) /
          (L - A₀ * Real.tanh (ω * backlundCosSliceY θ x y)) := by
  intro c L A₀ ω y hy
  have hc_sq : 4 < c x ^ 2 := by nlinarith [sq_abs (c x), abs_nonneg (c x)]
  have hc4_pos : 0 < c x ^ 2 - 4 := by linarith
  have hc2_ne : c x - 2 ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h] at hc_sq; norm_num at hc_sq
  have hL_eq : L = Real.sqrt (c x ^ 2 - 4) / (c x - 2) := by
    dsimp only [L, backlundSol3CoeffL]
    rw [show |4 - c x ^ 2| = c x ^ 2 - 4 by rw [abs_of_neg (by linarith)]; ring]
  have hL_sq : L ^ 2 = (c x + 2) / (c x - 2) := by
    rw [hL_eq, div_pow, Real.sq_sqrt hc4_pos.le]; field_simp [hc2_ne]; ring
  have hω_L : (1 / 2) * (c x - 2) * L = ω := by
    rw [hL_eq]; dsimp only [ω]; field_simp [hc2_ne]
  let u : ℝ → ℝ := fun s ↦ Real.tanh (w ((x : ℂ) + (s : ℂ) * I) / 2)
  let v : ℝ → ℝ := fun s ↦
    L * (A₀ - L * Real.tanh (ω * backlundCosSliceY θ x s)) /
      (L - A₀ * Real.tanh (ω * backlundCosSliceY θ x s))
  have hu0 : u 0 = v 0 := by
    have h0 := tanh_half_backlund_sliceX hIx hIy hIx_conv hx0 hy0 hD hB hcos htanh hd0 x hx
    have hL_ne : L ≠ 0 := by
      rw [hL_eq]; exact div_ne_zero (Real.sqrt_pos.mpr hc4_pos).ne' hc2_ne
    simp only [u, v, ofReal_zero, zero_mul, add_zero, backlundCosSliceY_zero_right, mul_zero,
      Real.tanh_zero, sub_zero]
    dsimp only [A₀]; rw [h0]; field_simp [hL_ne]
  have hv_der : ∀ s ∈ Iy,
      HasDerivAt v (-(1 / 2) * ((c x + 2) + (2 - c x) * v s ^ 2) *
        Real.cos (θ ((x : ℂ) + (s : ℂ) * I))) s := by
    intro s hs
    set T := Real.tanh (ω * backlundCosSliceY θ x s)
    have hT_der : HasDerivAt (fun r : ℝ ↦ Real.tanh (ω * backlundCosSliceY θ x r))
        ((1 - T ^ 2) * (ω * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)))) s := by
      simpa only [Function.comp_def] using
        (hasDerivAt_tanh_real (ω * backlundCosSliceY θ x s)).comp s
          ((hasDerivAt_backlundCosSliceY hIy hIy_conv hy0 hB.2.2.1 hx hs).const_mul ω)
    have hnum_der : HasDerivAt (fun r : ℝ ↦ L * (A₀ - L * Real.tanh (ω * backlundCosSliceY θ x r)))
        (L * -(L * ((1 - T ^ 2) * (ω * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)))))) s :=
      ((hT_der.const_mul L).const_sub A₀).const_mul L
    have hden_der : HasDerivAt (fun r : ℝ ↦ L - A₀ * Real.tanh (ω * backlundCosSliceY θ x r))
        (-(A₀ * ((1 - T ^ 2) * (ω * Real.cos (θ ((x : ℂ) + (s : ℂ) * I)))))) s :=
      (hT_der.const_mul A₀).const_sub L
    have hL2 : L ^ 2 * (c x - 2) = c x + 2 := by rw [hL_sq]; field_simp [hc2_ne]
    exact (hnum_der.fun_div hden_der (hden s hs)).congr_deriv
      (supercritical_riccati_alg (hden s hs) hL2 hω_L).symm
  exact riccati_uniqueness_on_convex hIy hIy_conv hy0 (c x)
    (continuousOn_cos_sliceY hB.2.2.1 hx) hu0
    (fun s hs ↦ riccati_tanh_half_sliceY hIx hIy hC hB hcos htanh hx hs) hv_der y hy

private lemma tanh_eq_exp_two_sub_one_div (r : ℝ) :
    Real.tanh r = (Real.exp (2 * r) - 1) / (Real.exp (2 * r) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (-r) = (Real.exp r)⁻¹ := Real.exp_neg r
  have he2 : Real.exp (2 * r) = Real.exp r * Real.exp r := by rw [two_mul, Real.exp_add]
  have hpos : Real.exp r ≠ 0 := Real.exp_ne_zero r
  have hden : Real.exp (2 * r) + 1 ≠ 0 := by positivity
  rw [he, he2]; field_simp [hpos, hden]

private lemma tanh_half_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    Real.tanh (Real.log ((1 + t) / (1 - t)) / 2) = t := by
  have hpos : 0 < (1 + t) / (1 - t) := div_pos (by linarith) (by linarith)
  rw [tanh_eq_exp_two_sub_one_div,
    show 2 * (Real.log ((1 + t) / (1 - t)) / 2) = Real.log ((1 + t) / (1 - t)) by ring,
    Real.exp_log hpos]
  have hne : 1 - t ≠ 0 := by linarith
  field_simp [hne]; ring

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun r : ℝ ↦ Real.log ((1 + r) / (1 - r))) (2 / (1 - t ^ 2)) t := by
  have h1t_ne : 1 - t ≠ 0 := by linarith
  have h1pt_ne : 1 + t ≠ 0 := by linarith
  have h1t2_ne : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hdiv : HasDerivAt (fun r : ℝ ↦ (1 + r) / (1 - r)) (2 / (1 - t) ^ 2) t := by
    have hd := ((hasDerivAt_id t).const_add 1).fun_div ((hasDerivAt_id t).const_sub 1) h1t_ne
    refine hd.congr_deriv ?_
    simp only [id_eq]; ring
  refine (hdiv.log hpos).congr_deriv ?_
  field_simp [h1t_ne, h1pt_ne, h1t2_ne]; ring

/-- **Counterexample to Eq. in the supercritical regime `2 < |c(x)|`**:
on `Ω = openComplexRect (Ioo (-1 / 10) (1 / 10)) (Ioo (-1 / 10) (1 / 10))`, the explicit
functions `θ(z) = arcsin(tanh(C(z.re) + D(z.im)))` with
`C(x) = log((√5 / 3) sinh(3 x + log 2))`, `D(y) = -log(cos(√5 y))` and
`w(z) = log((1 + T(z)) / (1 - T(z)))` with
`T(z) = -3 sin(√5 z.im) / (3 cosh(3 z.re + log 2) - 2 sinh(3 z.re + log 2))` form a genuine
2D Bäcklund pair (`IsSinhSineBacklundPairOn Ω w θ`) with `θ` solving `Δ θ = -2 sin(2 θ)`,
`w 0 = 0`, `D'(0) = 0`, `X(0) = 0`, and `c(0) = C'(0) = 5` (`2 < |c(0)|`). Yet at
`z₀ = (1 / 20 : ℂ) * I ∈ Ω`, `tanh(w(z₀) / 2) = T(z₀) < 0`, whereas the printed
Eq. `tan` expression (both with `A₀ = tanh(w 0 / 2) exp(-2 X(0)) = 0` and with
`exp(-2 * 0)`) is strictly positive. -/
theorem not_eq_printed_Sol3_of_supercritical :
    let Ix : Set ℝ := Ioo (-1 / 10 : ℝ) (1 / 10)
    let Iy : Set ℝ := Ioo (-1 / 10 : ℝ) (1 / 10)
    let Ω : Set ℂ := openComplexRect Ix Iy
    let u : ℝ → ℝ := fun x ↦ 3 * x + Real.log 2
    let C : ℝ → ℝ := fun x ↦ Real.log ((Real.sqrt 5 / 3) * Real.sinh (u x))
    let D : ℝ → ℝ := fun y ↦ -Real.log (Real.cos (Real.sqrt 5 * y))
    let θ : ℂ → ℝ := fun z ↦ Real.arcsin (Real.tanh (C z.re + D z.im))
    let T : ℂ → ℝ := fun z ↦
      -3 * Real.sin (Real.sqrt 5 * z.im) /
        (3 * Real.cosh (u z.re) - 2 * Real.sinh (u z.re))
    let w : ℂ → ℝ := fun z ↦ Real.log ((1 + T z) / (1 - T z))
    let z₀ : ℂ := ((1 / 20 : ℝ) : ℂ) * I
    let c : ℝ → ℝ := deriv C
    let L : ℝ := backlundSol3CoeffL c 0
    let ω : ℝ := Real.sqrt |4 - c 0 ^ 2| / 2
    let A₀ : ℝ := Real.tanh (w 0 / 2) * Real.exp (-2 * backlundSinSliceX θ 0)
    IsSineGordonSolOn 2 Ω θ ∧ IsSinhSineBacklundPairOn Ω w θ ∧
      w 0 = 0 ∧ deriv D 0 = 0 ∧ 2 < |c 0| ∧ z₀ ∈ Ω ∧
      Real.tanh (w z₀ / 2) ≠
        L * (A₀ + L * Real.tan (ω * backlundCosSliceY θ 0 (1 / 20))) /
          (L - A₀ * Real.tan (ω * backlundCosSliceY θ 0 (1 / 20))) ∧
      Real.tanh (w z₀ / 2) ≠
        L * (Real.exp (-2 * 0) + L * Real.tan (ω * backlundCosSliceY θ 0 (1 / 20))) /
          (L - Real.exp (-2 * 0) * Real.tan (ω * backlundCosSliceY θ 0 (1 / 20))) := by
  intro Ix Iy Ω u C D θ T w z₀ c L ω A₀
  have hΩ : IsOpen Ω := isOpen_openComplexRect isOpen_Ioo isOpen_Ioo
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlog2_gt : (3 / 10 : ℝ) < Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(3 / 10 : ℝ))
    rw [Real.exp_neg, inv_eq_one_div] at h1
    have hpos : 0 < Real.exp (3 / 10 : ℝ) := Real.exp_pos _
    have hmul := (le_div_iff₀ hpos).mp (by linarith : (7 / 10 : ℝ) ≤ 1 / Real.exp (3 / 10 : ℝ))
    simpa only [Real.log_exp] using Real.log_lt_log hpos (by linarith : Real.exp (3 / 10 : ℝ) < 2)
  have hu_pos : ∀ x ∈ Ix, 0 < u x := fun x hx ↦ by dsimp only [Ix, u] at hx ⊢; linarith [hx.1]
  have hsh_pos : ∀ x ∈ Ix, 0 < Real.sinh (u x) := fun x hx ↦ Real.sinh_pos_iff.mpr (hu_pos x hx)
  have hC_arg_pos : ∀ x ∈ Ix, 0 < (Real.sqrt 5 / 3) * Real.sinh (u x) := fun x hx ↦
    mul_pos (by positivity) (hsh_pos x hx)
  have hp_pos : ∀ x : ℝ, 0 < 3 * Real.cosh (u x) - 2 * Real.sinh (u x) := fun x ↦ by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_pos (u x), Real.exp_pos (-u x)]
  have hp_sq : ∀ x : ℝ, 5 ≤ (3 * Real.cosh (u x) - 2 * Real.sinh (u x)) ^ 2 := fun x ↦ by
    have hhyp := Real.cosh_sq_sub_sinh_sq (u x)
    have hsq := sq_nonneg (2 * Real.cosh (u x) - 3 * Real.sinh (u x))
    linarith
  have hsqrt5_le_p : ∀ x : ℝ, Real.sqrt 5 ≤ 3 * Real.cosh (u x) - 2 * Real.sinh (u x) :=
    fun x ↦ Real.sqrt_le_iff.mpr ⟨(hp_pos x).le, hp_sq x⟩
  have hcos_y_pos : ∀ y ∈ Iy, 0 < Real.cos (Real.sqrt 5 * y) := fun y hy ↦ by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hT_abs : ∀ z ∈ Ω, |T z| < 1 := fun z hz ↦ by
    have hy : z.im ∈ Iy := hz.2
    have h2 : |Real.sqrt 5 * z.im| < 3 / 10 := by
      rw [abs_mul, abs_of_pos hsqrt5_pos]
      have hy_abs : |z.im| < 1 / 10 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
      nlinarith
    have hsin_lt : |-3 * Real.sin (Real.sqrt 5 * z.im)| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [Real.abs_sin_le_abs (x := Real.sqrt 5 * z.im)]
    have h1lt5 : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h1_lt_p : 1 < 3 * Real.cosh (u z.re) - 2 * Real.sinh (u z.re) :=
      lt_of_lt_of_le h1lt5 (hsqrt5_le_p z.re)
    dsimp only [T]; rw [abs_div, abs_of_pos (hp_pos z.re)]
    exact (div_lt_one (hp_pos z.re)).mpr (by linarith)
  have htanh_bnd : ∀ r : ℝ, -1 < Real.tanh r ∧ Real.tanh r < 1 := fun r ↦
    ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩
  have hC_der : ∀ x ∈ Ix, HasDerivAt C (3 * Real.cosh (u x) / Real.sinh (u x)) x := by
    intro x hx
    have hu_d : HasDerivAt u 3 x :=
      (((hasDerivAt_id x).const_mul (3 : ℝ)).add_const (Real.log 2)).congr_deriv (mul_one 3)
    have hs_d : HasDerivAt (fun y ↦ (Real.sqrt 5 / 3) * Real.sinh (u y))
        ((Real.sqrt 5 / 3) * (Real.cosh (u x) * 3)) x := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_sinh (u x)).comp x hu_d).const_mul (Real.sqrt 5 / 3)
    refine (hs_d.log (hC_arg_pos x hx).ne').congr_deriv ?_
    have hsh_ne : Real.sinh (u x) ≠ 0 := (hsh_pos x hx).ne'
    field_simp [hsh_ne]
  have hD_der : ∀ y ∈ Iy,
      HasDerivAt D (Real.sqrt 5 * Real.sin (Real.sqrt 5 * y) / Real.cos (Real.sqrt 5 * y)) y := by
    intro y hy
    have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt 5 * s) (Real.sqrt 5) y :=
      ((hasDerivAt_id y).const_mul (Real.sqrt 5)).congr_deriv (mul_one _)
    have hcs : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.sqrt 5 * s))
        (-Real.sin (Real.sqrt 5 * y) * Real.sqrt 5) y := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (Real.sqrt 5 * y)).comp y harg
    refine (hcs.log (hcos_y_pos y hy).ne').neg.congr_deriv ?_; ring
  have hC_cd : ContDiffOn ℝ 2 C Ix := fun x hx ↦
    (Real.contDiffAt_log.mpr (hC_arg_pos x hx).ne' |>.comp x
      (contDiffAt_const.mul (Real.contDiff_sinh.contDiffAt.comp x
        ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)))).contDiffWithinAt
  have hD_cd : ContDiffOn ℝ 2 D Iy := fun y hy ↦
    ((Real.contDiffAt_log.mpr (hcos_y_pos y hy).ne' |>.comp y
      (Real.contDiff_cos.contDiffAt.comp y
        (contDiffAt_const.mul contDiffAt_id))).neg).contDiffWithinAt
  have hθ_cd : ContDiffOn ℝ 2 θ Ω := fun z hz ↦ by
    have hCD : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ C ζ.re + D ζ.im) z :=
      ((hC_cd.contDiffAt (isOpen_Ioo.mem_nhds hz.1)).comp z reCLM.contDiff.contDiffAt).add
        ((hD_cd.contDiffAt (isOpen_Ioo.mem_nhds hz.2)).comp z imCLM.contDiff.contDiffAt)
    have hb := htanh_bnd (C z.re + D z.im)
    exact (Real.contDiffAt_arcsin hb.1.ne' hb.2.ne |>.comp z
      (contDiff_tanh_real.contDiffAt.comp z hCD)).contDiffWithinAt
  have hT_cd : ContDiffOn ℝ 2 T Ω := fun z _ ↦ by
    have hnum : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ -3 * Real.sin (Real.sqrt 5 * ζ.im)) z :=
      contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp z
        (contDiffAt_const.mul imCLM.contDiff.contDiffAt))
    have hu_z : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ u ζ.re) z :=
      (contDiffAt_const.mul reCLM.contDiff.contDiffAt).add contDiffAt_const
    have hden : ContDiffAt ℝ 2
        (fun ζ : ℂ ↦ 3 * Real.cosh (u ζ.re) - 2 * Real.sinh (u ζ.re)) z :=
      (contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp z hu_z)).sub
        (contDiffAt_const.mul (Real.contDiff_sinh.contDiffAt.comp z hu_z))
    exact (hnum.div hden (hp_pos z.re).ne').contDiffWithinAt
  have hw_cd : ContDiffOn ℝ 2 w Ω := fun z hz ↦ by
    have ht := abs_lt.mp (hT_abs z hz)
    have hq_pos : 0 < (1 + T z) / (1 - T z) := div_pos (by linarith) (by linarith)
    have hTd : ContDiffAt ℝ 2 T z := hT_cd.contDiffAt (hΩ.mem_nhds hz)
    have hq : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ (1 + T ζ) / (1 - T ζ)) z :=
      (contDiffAt_const.add hTd).div (contDiffAt_const.sub hTd) (by linarith)
    exact (Real.contDiffAt_log.mpr hq_pos.ne' |>.comp z hq).contDiffWithinAt
  have hcos_all : ∀ x ∈ Ix, ∀ y ∈ Iy, Real.cos (θ ((x : ℂ) + (y : ℂ) * I)) ≠ 0 := by
    intro x _ y _
    have hb := htanh_bnd (C x + D y)
    have hθ_pt : θ ((x : ℂ) + (y : ℂ) * I) = Real.arcsin (Real.tanh (C x + D y)) := by simp [θ]
    rw [hθ_pt, Real.cos_arcsin]
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hb.1, hb.2]))
  have htanh_all : ∀ x ∈ Ix, ∀ y ∈ Iy,
      Real.sin (θ ((x : ℂ) + (y : ℂ) * I)) = Real.tanh (C x + D y) := fun x _ y _ ↦ by
    have hb := htanh_bnd (C x + D y)
    have hθ_pt : θ ((x : ℂ) + (y : ℂ) * I) = Real.arcsin (Real.tanh (C x + D y)) := by simp [θ]
    rw [hθ_pt]; exact Real.sin_arcsin hb.1.le hb.2.le
  have hback : ∀ z ∈ Ω,
      partialX w z - partialY θ z = -2 * Real.sinh (w z) * Real.sin (θ z) ∧
        partialY w z + partialX θ z = -2 * Real.cosh (w z) * Real.cos (θ z) := by
    intro z hz
    have hx : z.re ∈ Ix := hz.1
    have hy : z.im ∈ Iy := hz.2
    set S := Real.sinh (u z.re)
    set Ch := Real.cosh (u z.re)
    set s := Real.sin (Real.sqrt 5 * z.im)
    set cs := Real.cos (Real.sqrt 5 * z.im)
    set p := 3 * Ch - 2 * S
    set q := 5 * S ^ 2 + 9 * cs ^ 2
    have hS_pos : 0 < S := hsh_pos z.re hx
    have hcs_pos : 0 < cs := hcos_y_pos z.im hy
    have hp_ne : p ≠ 0 := (hp_pos z.re).ne'
    have hq_pos : 0 < q := by positivity
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hT_def : T z = -3 * s / p := rfl
    have hp2_pos : 0 < p ^ 2 - 9 * s ^ 2 := by
      have hsq : T z ^ 2 < 1 := by nlinarith [abs_lt.mp (hT_abs z hz)]
      rw [hT_def, div_pow, div_lt_one (sq_pos_of_pos (hp_pos z.re))] at hsq
      linarith [show (-3 * s) ^ 2 = 9 * s ^ 2 by ring]
    have hp2_ne : p ^ 2 - 9 * s ^ 2 ≠ 0 := hp2_pos.ne'
    have hsin_θ : Real.sin (θ z) = (5 * S ^ 2 - 9 * cs ^ 2) / q := by
      have hb := htanh_bnd (C z.re + D z.im)
      dsimp only [θ]
      rw [Real.sin_arcsin hb.1.le hb.2.le, tanh_eq_exp_two_sub_one_div, two_mul, add_add_add_comm,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hC_arg_pos z.re hx)]
      have heD : Real.exp (D z.im) = cs⁻¹ := by
        dsimp only [D, cs]; rw [Real.exp_neg, Real.exp_log hcs_pos]
      rw [heD]
      have h5 : (Real.sqrt 5 / 3 * S) * (Real.sqrt 5 / 3 * S) = 5 * S ^ 2 / 9 := by
        rw [show (Real.sqrt 5 / 3 * S) * (Real.sqrt 5 / 3 * S) = Real.sqrt 5 ^ 2 * S ^ 2 / 9
          by ring, hsqrt5_sq]
      have hden_exp : (5 * S ^ 2 / 9) * (cs⁻¹ * cs⁻¹) + 1 ≠ 0 := by positivity
      rw [h5]; dsimp only [q]; field_simp [hcs_pos.ne', hq_ne, hden_exp]
    have hcos_θ : Real.cos (θ z) = 6 * Real.sqrt 5 * S * cs / q := by
      have hb := htanh_bnd (C z.re + D z.im)
      have hth_eq : Real.tanh (C z.re + D z.im) = (5 * S ^ 2 - 9 * cs ^ 2) / q := by
        rw [← Real.sin_arcsin hb.1.le hb.2.le]; exact hsin_θ
      have hsq_id : 1 - Real.tanh (C z.re + D z.im) ^ 2 =
          (6 * Real.sqrt 5 * S * cs / q) ^ 2 := by
        rw [hth_eq]; dsimp only [q]; field_simp [hq_ne]
        linear_combination -36 * S ^ 2 * cs ^ 2 * hsqrt5_sq
      dsimp only [θ]; rw [Real.cos_arcsin, hsq_id]; exact Real.sqrt_sq (by positivity)
    have ht := abs_lt.mp (hT_abs z hz)
    have hpos_q : 0 < (1 + T z) / (1 - T z) := div_pos (by linarith) (by linarith)
    have h1T : 1 - -3 * s / p ≠ 0 := by rw [← hT_def]; linarith
    have h1pT : 1 + -3 * s / p ≠ 0 := by rw [← hT_def]; linarith
    have hsh_w : Real.sinh (w z) = -6 * s * p / (p ^ 2 - 9 * s ^ 2) := by
      dsimp only [w]; rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos_q, hT_def]
      field_simp [hp_ne, hp2_ne, h1T, h1pT]; ring
    have hch_w : Real.cosh (w z) = (p ^ 2 + 9 * s ^ 2) / (p ^ 2 - 9 * s ^ 2) := by
      dsimp only [w]; rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos_q, hT_def]
      field_simp [hp_ne, hp2_ne, h1T, h1pT]; ring
    have hwd : DifferentiableAt ℝ w z :=
      (hw_cd.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
    have hθx : partialX θ z = 18 * Real.sqrt 5 * Ch * cs / q := by
      have h := partialX_tanh_ansatz isOpen_Ioo isOpen_Ioo (hC_cd.of_le one_le_two)
        (hθ_cd.of_le one_le_two) hcos_all htanh_all hx hy
      rw [re_add_im z, hcos_θ, (hC_der z.re hx).deriv] at h
      rw [h]; dsimp only [S, Ch]; field_simp [(hsh_pos z.re hx).ne', hq_ne]; ring
    have hθy : partialY θ z = 30 * S * s / q := by
      have h := partialY_tanh_ansatz isOpen_Ioo isOpen_Ioo (hD_cd.of_le one_le_two)
        (hθ_cd.of_le one_le_two) hcos_all htanh_all hx hy
      rw [re_add_im z, hcos_θ, (hD_der z.im hy).deriv] at h
      rw [h]; dsimp only [s, cs]
      field_simp [(hcos_y_pos z.im hy).ne', hq_ne]; rw [hsqrt5_sq]; ring
    have hwx : partialX w z = 18 * s * (3 * S - 2 * Ch) / (p ^ 2 - 9 * s ^ 2) := by
      rw [partialX_eq_deriv hwd]
      have hT_x : HasDerivAt (fun r : ℝ ↦ T ((r : ℂ) + (z.im : ℂ) * I))
          (9 * s * (3 * S - 2 * Ch) / p ^ 2) z.re := by
        have hu_d : HasDerivAt u 3 z.re :=
          (((hasDerivAt_id z.re).const_mul (3 : ℝ)).add_const
            (Real.log 2)).congr_deriv (mul_one 3)
        have hch_d : HasDerivAt (fun r ↦ Real.cosh (u r)) (S * 3) z.re := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_cosh (u z.re)).comp z.re hu_d
        have hsh_d : HasDerivAt (fun r ↦ Real.sinh (u r)) (Ch * 3) z.re := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_sinh (u z.re)).comp z.re hu_d
        have hp_d : HasDerivAt (fun r ↦ 3 * Real.cosh (u r) - 2 * Real.sinh (u r))
            (3 * (S * 3) - 2 * (Ch * 3)) z.re :=
          (hch_d.const_mul 3).fun_sub (hsh_d.const_mul 2)
        have heq_f : (fun r : ℝ ↦ T ((r : ℂ) + (z.im : ℂ) * I)) =
            fun r : ℝ ↦ (-3 * s) / (3 * Real.cosh (u r) - 2 * Real.sinh (u r)) := by
          ext r; simp [T, s]
        rw [heq_f]
        refine ((hasDerivAt_const z.re (-3 * s)).fun_div hp_d hp_ne).congr_deriv ?_
        dsimp only [p, Ch, S] at hp_ne ⊢; field_simp [hp_ne]; ring
      have hTz_x : T ((z.re : ℂ) + (z.im : ℂ) * I) = T z := by rw [re_add_im]
      have ht' : -1 < T ((z.re : ℂ) + (z.im : ℂ) * I) ∧
          T ((z.re : ℂ) + (z.im : ℂ) * I) < 1 := by rw [hTz_x]; exact ht
      have hlog_d := (hasDerivAt_log_one_add_div_one_sub ht'.1 ht'.2).comp z.re hT_x
      change HasDerivAt (fun r : ℝ ↦ w ((r : ℂ) + (z.im : ℂ) * I)) _ z.re at hlog_d
      rw [hlog_d.deriv, hTz_x, hT_def]; field_simp [hp_ne, hp2_ne]; ring
    have hwy : partialY w z = -6 * Real.sqrt 5 * cs * p / (p ^ 2 - 9 * s ^ 2) := by
      rw [partialY_eq_deriv hwd]
      have hT_y : HasDerivAt (fun r : ℝ ↦ T ((z.re : ℂ) + (r : ℂ) * I))
          (-3 * Real.sqrt 5 * cs / p) z.im := by
        have harg : HasDerivAt (fun r : ℝ ↦ Real.sqrt 5 * r) (Real.sqrt 5) z.im :=
          ((hasDerivAt_id z.im).const_mul (Real.sqrt 5)).congr_deriv (mul_one _)
        have hsn_d : HasDerivAt (fun r ↦ -3 * Real.sin (Real.sqrt 5 * r))
            (-3 * (cs * Real.sqrt 5)) z.im := by
          simpa only [Function.comp_def] using
            ((Real.hasDerivAt_sin (Real.sqrt 5 * z.im)).comp z.im harg).const_mul (-3)
        have heq_f : (fun r : ℝ ↦ T ((z.re : ℂ) + (r : ℂ) * I)) =
            fun r : ℝ ↦ (-3 * Real.sin (Real.sqrt 5 * r)) / p := by
          ext r; simp [T, p, Ch, S]
        rw [heq_f]; exact (hsn_d.div_const p).congr_deriv (by ring)
      have hTz_y : T ((z.re : ℂ) + (z.im : ℂ) * I) = T z := by rw [re_add_im]
      have ht' : -1 < T ((z.re : ℂ) + (z.im : ℂ) * I) ∧
          T ((z.re : ℂ) + (z.im : ℂ) * I) < 1 := by rw [hTz_y]; exact ht
      have hlog_d := (hasDerivAt_log_one_add_div_one_sub ht'.1 ht'.2).comp z.im hT_y
      change HasDerivAt (fun r : ℝ ↦ w ((z.re : ℂ) + (r : ℂ) * I)) _ z.im at hlog_d
      rw [hlog_d.deriv, hTz_y, hT_def]; field_simp [hp_ne, hp2_ne]; ring
    have hhyp : Ch ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (u z.re)
    have htrig : s ^ 2 + cs ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.sqrt 5 * z.im)
    have h_b1 : 18 * s * (3 * S - 2 * Ch) * q - (p ^ 2 - 9 * s ^ 2) * (30 * S * s) =
        12 * s * p * (5 * S ^ 2 - 9 * cs ^ 2) := by
      dsimp only [p, q]; linear_combination -270 * S * s * hhyp + 270 * S * s * htrig
    have h_b2 : (-6 * Real.sqrt 5 * cs * p) * q +
        (p ^ 2 - 9 * s ^ 2) * (18 * Real.sqrt 5 * Ch * cs) =
        -2 * (p ^ 2 + 9 * s ^ 2) * (6 * Real.sqrt 5 * S * cs) := by
      dsimp only [p, q]
      linear_combination 54 * Real.sqrt 5 * cs * (3 * Ch - 2 * S) * (hhyp - htrig)
    refine ⟨?_, ?_⟩
    · rw [hwx, hθy, hsh_w, hsin_θ, div_sub_div _ _ hp2_ne hq_ne, h_b1]
      field_simp [hp2_ne, hq_ne]; ring
    · rw [hwy, hθx, hch_w, hcos_θ, div_add_div _ _ hp2_ne hq_ne, h_b2]
      field_simp [hp2_ne, hq_ne]
  have hB : IsSinhSineBacklundPairOn Ω w θ :=
    ⟨hΩ, hw_cd.of_le one_le_two, hθ_cd.of_le one_le_two, hback⟩
  have hθ_sol : IsSineGordonSolOn 2 Ω θ := hB.isSineGordonSolOn hw_cd hθ_cd
  have hw0 : w 0 = 0 := by simp [w, T]
  have hd0 : deriv D 0 = 0 := by
    have h0 := (hD_der 0 (by dsimp only [Iy]; norm_num)).deriv
    simpa using h0
  have hc0 : c 0 = 5 := by
    have h0 := (hC_der 0 (by dsimp only [Ix]; norm_num)).deriv
    have hu0 : u 0 = Real.log 2 := by dsimp only [u]; rw [mul_zero, zero_add]
    have hsh0 : Real.sinh (u 0) = 3 / 4 := by
      rw [hu0, Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hch0 : Real.cosh (u 0) = 5 / 4 := by
      rw [hu0, Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    change deriv C 0 = 5
    rw [h0, hsh0, hch0]; norm_num
  have hz0 : z₀ ∈ Ω := by
    rw [mem_openComplexRect_iff]; dsimp only [Ix, Iy, z₀]; constructor <;> norm_num
  have hA0 : A₀ = 0 := by dsimp only [A₀]; rw [hw0]; simp
  have hL_gt : 1 < L := by
    dsimp only [L, backlundSol3CoeffL]; rw [hc0]
    norm_num
    have hsq : (3 : ℝ) < Real.sqrt 21 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hω_lt : ω < 5 / 2 := by
    dsimp only [ω]; rw [hc0]; norm_num
    have hsq : Real.sqrt 21 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hω_pos : 0 < ω := by
    dsimp only [ω]; rw [hc0]; norm_num
  set Y := backlundCosSliceY θ 0 (1 / 20)
  have hY_cont : ContinuousOn (fun s : ℝ ↦ Real.cos (θ ((s : ℂ) * I)))
      (Icc (0 : ℝ) (1 / 20)) :=
    Real.continuous_cos.comp_continuousOn
      (hθ_cd.continuousOn.comp (ofRealCLM.continuous.mul continuous_const).continuousOn
        fun s hs ↦ by
          rw [mem_openComplexRect_iff]; dsimp only [Ix, Iy]
          simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
            mul_im, add_zero]
          exact ⟨by norm_num, by linarith [hs.1], by linarith [hs.2]⟩)
  have hY_pos_pt : ∀ s ∈ Icc (0 : ℝ) (1 / 20), 0 < Real.cos (θ ((s : ℂ) * I)) := fun s _ ↦ by
    have hb := htanh_bnd (C ((s : ℂ) * I).re + D ((s : ℂ) * I).im)
    dsimp only [θ]; rw [Real.cos_arcsin]
    rw [show 1 - Real.tanh (C ((s : ℂ) * I).re + D ((s : ℂ) * I).im) ^ 2 =
        (1 - Real.tanh (C ((s : ℂ) * I).re + D ((s : ℂ) * I).im)) *
        (1 + Real.tanh (C ((s : ℂ) * I).re + D ((s : ℂ) * I).im)) by ring]
    exact Real.sqrt_pos.mpr (mul_pos (by linarith [hb.2]) (by linarith [hb.1]))
  have hY_pos : 0 < Y := by
    dsimp only [Y, backlundCosSliceY]
    simp only [ofReal_zero, zero_add]
    exact intervalIntegral.integral_pos (by norm_num) hY_cont
      (fun s hs ↦ (hY_pos_pt s ⟨hs.1.le, hs.2⟩).le) ⟨0, by norm_num, hY_pos_pt 0 (by norm_num)⟩
  have hY_le : Y ≤ 1 / 20 := by
    dsimp only [Y, backlundCosSliceY]
    simp only [ofReal_zero, zero_add]
    have hmono : (∫ s in (0 : ℝ)..(1 / 20 : ℝ), Real.cos (θ ((s : ℂ) * I))) ≤
        ∫ _ in (0 : ℝ)..(1 / 20 : ℝ), (1 : ℝ) :=
      intervalIntegral.integral_mono (by norm_num)
        (hY_cont.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const
        (fun s ↦ Real.cos_le_one _)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hmono
  have hωY_pos : 0 < ω * Y := mul_pos hω_pos hY_pos
  have hωY_lt : ω * Y < 1 / 8 := by nlinarith
  have hωY_pi : ω * Y < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htan_pos : 0 < Real.tan (ω * Y) := Real.tan_pos_of_pos_of_lt_pi_div_two hωY_pos hωY_pi
  have htan_lt : Real.tan (ω * Y) < 1 := by
    have hsin_nonneg : 0 ≤ Real.sin (ω * Y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hωY_pos.le (by linarith [Real.pi_gt_three])
    have hsin_le : Real.sin (ω * Y) ≤ ω * Y := by
      have h := Real.abs_sin_le_abs (x := ω * Y)
      rwa [abs_of_nonneg hsin_nonneg, abs_of_pos hωY_pos] at h
    have hcos_nonneg : 0 ≤ Real.cos (ω * Y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], hωY_pi.le⟩
    have hcos_gt : 1 / 2 < Real.cos (ω * Y) := by
      have hsq : Real.cos (ω * Y) ^ 2 = 1 - Real.sin (ω * Y) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (ω * Y)]
      nlinarith
    rw [Real.tan_eq_sin_div_cos, div_lt_one (by linarith)]; linarith
  have hlhs_neg : Real.tanh (w z₀ / 2) < 0 := by
    have ht := abs_lt.mp (hT_abs z₀ hz0)
    dsimp only [w]
    rw [tanh_half_log_one_add_div_one_sub ht.1 ht.2]
    have hz0_im : z₀.im = 1 / 20 := by simp [z₀]
    have hz0_re : z₀.re = 0 := by simp [z₀]
    dsimp only [T]; rw [hz0_im, hz0_re]
    have hsin_pos : 0 < Real.sin (Real.sqrt 5 * (1 / 20)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
    exact div_neg_of_neg_of_pos (by linarith) (hp_pos 0)
  refine ⟨hθ_sol, hB, hw0, hd0, by rw [hc0]; norm_num, hz0, ?_, ?_⟩
  · have hrhs1_pos : 0 < L * (A₀ + L * Real.tan (ω * Y)) / (L - A₀ * Real.tan (ω * Y)) := by
      rw [hA0]; simp only [zero_add, zero_mul, sub_zero]
      exact div_pos (mul_pos (by linarith) (mul_pos (by linarith) htan_pos)) (by linarith)
    linarith
  · have hrhs2_pos : 0 < L * (Real.exp (-2 * 0) + L * Real.tan (ω * Y)) /
        (L - Real.exp (-2 * 0) * Real.tan (ω * Y)) := by
      rw [mul_zero, Real.exp_zero]
      exact div_pos (mul_pos (by linarith) (by nlinarith)) (by linarith)
    linarith

end TanhAnsatzBacklund

end Papers.arxiv_2212_09546
