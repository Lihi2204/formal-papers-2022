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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Product-Ansatz Elliptic Sine-Gordon Solutions and Bäcklund Integration

This module formalizes Proposition 4 and Proposition 5 from Section 4 (`main.tex` lines 304–384)
of Giannis Polychrou,
*Solutions of the Sinh-Gordon and sine-Gordon equations and applications* (`arXiv:2212.09546`):

1. **Product-ansatz elliptic sine-Gordon reduction and synthesis (Proposition 4)**:
   - `sineGordon_product_ansatz_odes` and `sineGordon_product_ansatz_G_ode`: on a nonempty open
     convex rectangle `openComplexRect Ix Iy`, if `θ(x, y) = 2 * Real.arctan (F x * G y)`
     (`F ∈ C²(Ix)`, `G ∈ C²(Iy)`) solves `Δ θ = -2 sin(2 θ)` with `F, G, F', G'` nonvanishing,
     then `(F')² = A F⁴ + B F² + C` and `(G')² = C G⁴ - (4 + B) G² + A`.
   - `isSineGordonSolOn_two_mul_arctan_mul_of_odes`: converse synthesis from the separated ODEs.
2. **Bäcklund integration, sharp repair, and erratum counterexample (Proposition 5)**:
   - `sinhGordonProductTanhHalfSharp`, `sinhGordonProductTanhHalfLine375`, and
     `sinhGordonProductTanhHalfPrinted`: sharp and printed formulas for `tanh(w(x, y) / 2)`.
   - `tanh_half_eq_sharp_of_backlund` and `isSinhSineBacklundPairOn_product_ansatz_sharp`: exact
     integration of the Bäcklund system for `θ(x, y) = 2 * Real.arctan (F x / H y)` with
     `F'(0) = 0` and `w(0, 0) = 0`, establishing `tanh(w(0, y) / 2) = -tan(Y(y))` and the sharp
     formula for `tanh(w(x, y) / 2)`.
   - `not_eq_printed_sinhGordon1_of_backlund`: explicit Bäcklund counterexample showing that
     printed Eq. (`2 - K tan Y` in the numerator) fails at `X = 0`
     when `K ≠ 0`.

## Source correspondence & errata

- Proposition 4 (`\label{solution1}`, Eqs. `\label{solsine-Gordon1}`):
  `sineGordon_product_ansatz_odes`, `sineGordon_product_ansatz_G_ode`,
  `isSineGordonSolOn_two_mul_arctan_mul_of_odes`.
- Proposition 5 (Eqs. `\label{sinh-Godron1}`, `\label{Back1}`–`\label{w(0,y)1}`):
  `sinhGordonProductTanhHalfSharp`, `sinhGordonProductTanhHalfLine375`,
  `sinhGordonProductTanhHalfPrinted`, `tanh_half_eq_sharp_of_backlund`,
  `isSinhSineBacklundPairOn_product_ansatz_sharp`, `not_eq_printed_sinhGordon1_of_backlund`.
- **Erratum (Proposition 5, Eq. `\label{sinh-Godron1}`)**: the printed numerator displays
  `2 - K tan(Y) + √(K² + 4) tanh(...)` instead of `-√(K² + 4) tan(Y) + (-K + 2 tan(Y)) tanh(...)`
  (and line 375 writes `+K` instead of `-K` from `∂_y θ = -K sin θ`); at `X = 0`, printed Eq.
  gives `(2 - K tan Y) / √(K² + 4) ≠ -tan Y = tanh(w(0, y) / 2)` for
  `K ≠ 0` and `w(0, 0) = 0` (`not_eq_printed_sinhGordon1_of_backlund`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Laplacian Manifold Topology

section Helpers

/-- Quotient rule for `partialX` on real-valued `ℝ`-differentiable maps `f / g`. -/
theorem partialX_div {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    partialX (fun w ↦ f w / g w) z =
      (partialX f z * g z - f z * partialX g z) / g z ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (g w)⁻¹) z := hg.inv hgz
  have hd_inv : deriv (fun t : ℝ ↦ t⁻¹) (g z) = -(g z ^ 2)⁻¹ := deriv_inv
  rw [show (fun w ↦ f w / g w) = (fun w ↦ f w * (g w)⁻¹) from funext fun w ↦ div_eq_mul_inv _ _,
    partialX_mul hf hinv,
    show (fun w ↦ (g w)⁻¹) = (fun w ↦ (fun t : ℝ ↦ t⁻¹) (g w)) from rfl,
    partialX_comp_real_scalar (differentiableAt_inv hgz) hg, hd_inv]
  field_simp [hgz]; ring

/-- Quotient rule for `partialY` on real-valued `ℝ`-differentiable maps `f / g`. -/
theorem partialY_div {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    partialY (fun w ↦ f w / g w) z =
      (partialY f z * g z - f z * partialY g z) / g z ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (g w)⁻¹) z := hg.inv hgz
  have hd_inv : deriv (fun t : ℝ ↦ t⁻¹) (g z) = -(g z ^ 2)⁻¹ := deriv_inv
  rw [show (fun w ↦ f w / g w) = (fun w ↦ f w * (g w)⁻¹) from funext fun w ↦ div_eq_mul_inv _ _,
    partialY_mul hf hinv,
    show (fun w ↦ (g w)⁻¹) = (fun w ↦ (fun t : ℝ ↦ t⁻¹) (g w)) from rfl,
    partialY_comp_real_scalar (differentiableAt_inv hgz) hg, hd_inv]
  field_simp [hgz]; ring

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

private lemma one_sub_tanh_sq_pos (u : ℝ) : 0 < 1 - Real.tanh u ^ 2 := by
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hch), hcs]
  positivity

private lemma const_of_hasDerivAt_zero_uIcc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f 0 x) :
    f b = f a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hf intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  linarith

private lemma uIcc_zero_subset_of_convex {I : Set ℝ} (hconv : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {x : ℝ} (hx : x ∈ I) : [[(0 : ℝ), x]] ⊆ I := by
  rcases le_total 0 x with h0x | hx0
  · rw [uIcc_of_le h0x]; exact hconv.ordConnected.out h0 hx
  · rw [uIcc_of_ge hx0]; exact hconv.ordConnected.out hx h0

private lemma differentiableAt_fun_div {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgz)

end Helpers

/-! ### 1. Product-Ansatz Elliptic Sine-Gordon Reduction and Synthesis (Proposition 4) -/

section ProductAnsatzODEs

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

private lemma two_mul_arctan_mul_contDiffOn {Ix Iy : Set ℝ} {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F Ix) (hG : ContDiffOn ℝ 2 G Iy) :
    ContDiffOn ℝ 2 (fun z : ℂ ↦ 2 * Real.arctan (F z.re * G z.im)) (openComplexRect Ix Iy) := by
  have hF_c : ContDiffOn ℝ 2 (fun z : ℂ ↦ F z.re) (openComplexRect Ix Iy) :=
    hF.comp reCLM.contDiff.contDiffOn fun _ hz ↦ hz.1
  have hG_c : ContDiffOn ℝ 2 (fun z : ℂ ↦ G z.im) (openComplexRect Ix Iy) :=
    hG.comp imCLM.contDiff.contDiffOn fun _ hz ↦ hz.2
  exact contDiffOn_const.mul (Real.contDiff_arctan.comp_contDiffOn (hF_c.mul hG_c))

private lemma sin_two_mul_two_mul_arctan (p : ℝ) :
    Real.sin (2 * (2 * Real.arctan p)) = 4 * p * (1 - p ^ 2) / (1 + p ^ 2) ^ 2 := by
  have hden : 1 + p ^ 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul', Real.sin_arctan, Real.cos_arctan]
  have h1 : (p / Real.sqrt (1 + p ^ 2)) ^ 2 = p ^ 2 / (1 + p ^ 2) := by rw [div_pow, hsq]
  have h3 : (1 / Real.sqrt (1 + p ^ 2)) ^ 2 = 1 / (1 + p ^ 2) := by rw [div_pow, one_pow, hsq]
  have h4 : 2 * (p / Real.sqrt (1 + p ^ 2)) * (1 / Real.sqrt (1 + p ^ 2)) =
      2 * p / (1 + p ^ 2) := by
    rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, hsq]; ring
  rw [h1, h3, h4]
  field_simp [hden]; ring

private lemma laplacian_two_mul_arctan_mul {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ix) (hG : ContDiffOn ℝ 2 G Iy)
    {z : ℂ} (hz : z ∈ openComplexRect Ix Iy) :
    Δ (fun w : ℂ ↦ 2 * Real.arctan (F w.re * G w.im)) z +
      2 * Real.sin (2 * (2 * Real.arctan (F z.re * G z.im))) =
      2 * ((deriv (deriv F) z.re * G z.im + F z.re * deriv (deriv G) z.im) *
        (1 + F z.re ^ 2 * G z.im ^ 2) -
        2 * F z.re * deriv F z.re ^ 2 * G z.im ^ 3 -
        2 * F z.re ^ 3 * G z.im * deriv G z.im ^ 2 +
        4 * F z.re * G z.im * (1 - F z.re ^ 2 * G z.im ^ 2)) /
        (1 + F z.re ^ 2 * G z.im ^ 2) ^ 2 := by
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  set θ : ℂ → ℝ := fun w ↦ 2 * Real.arctan (F w.re * G w.im)
  have hθ2 : ContDiffOn ℝ 2 θ Ω := two_mul_arctan_mul_contDiffOn hF hG
  have hθ2_at : ContDiffAt ℝ 2 θ z := hθ2.contDiffAt (hΩ.mem_nhds hz)
  have hF2 : ContDiffAt ℝ 2 F z.re := hF.contDiffAt (hIx.mem_nhds hz.1)
  have hG2 : ContDiffAt ℝ 2 G z.im := hG.contDiffAt (hIy.mem_nhds hz.2)
  have hFd : DifferentiableAt ℝ F z.re := hF2.differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ G z.im := hG2.differentiableAt (by simp)
  have hF'd : DifferentiableAt ℝ (deriv F) z.re :=
    ((hF2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hG'd : DifferentiableAt ℝ (deriv G) z.im :=
    ((hG2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hfg : ∀ w ∈ Ω,
      DifferentiableAt ℝ (fun ζ : ℂ ↦ F ζ.re) w ∧
      DifferentiableAt ℝ (fun ζ : ℂ ↦ G ζ.im) w ∧
      DifferentiableAt ℝ (fun u : ℝ ↦ 2 * Real.arctan u) (F w.re * G w.im) ∧
      deriv (fun u : ℝ ↦ 2 * Real.arctan u) (F w.re * G w.im) =
        2 * (1 / (1 + (F w.re * G w.im) ^ 2)) := by
    intro w hw
    have hFdw := (hF.contDiffAt (hIx.mem_nhds hw.1)).differentiableAt (by simp)
    have hGdw := (hG.contDiffAt (hIy.mem_nhds hw.2)).differentiableAt (by simp)
    have hinner := (Real.hasDerivAt_arctan (F w.re * G w.im)).const_mul 2
    exact ⟨hFdw.comp w differentiable_re.differentiableAt,
      hGdw.comp w differentiable_im.differentiableAt, hinner.differentiableAt, hinner.deriv⟩
  have hθx_eq : ∀ w ∈ Ω, partialX θ w =
      2 * deriv F w.re * G w.im / (1 + F w.re ^ 2 * G w.im ^ 2) := by
    intro w hw
    obtain ⟨hFre, hGim, hdiff_u, hder⟩ := hfg w hw
    rw [show θ = fun ζ : ℂ ↦ (fun u : ℝ ↦ 2 * Real.arctan u) (F ζ.re * G ζ.im) from rfl,
      partialX_comp_real_scalar hdiff_u (hFre.fun_mul hGim), hder,
      partialX_mul hFre hGim, partialX_comp_re, partialX_comp_im, mul_zero, add_zero]
    ring
  have hθy_eq : ∀ w ∈ Ω, partialY θ w =
      2 * F w.re * deriv G w.im / (1 + F w.re ^ 2 * G w.im ^ 2) := by
    intro w hw
    obtain ⟨hFre, hGim, hdiff_u, hder⟩ := hfg w hw
    rw [show θ = fun ζ : ℂ ↦ (fun u : ℝ ↦ 2 * Real.arctan u) (F ζ.re * G ζ.im) from rfl,
      partialY_comp_real_scalar hdiff_u (hFre.fun_mul hGim), hder,
      partialY_mul hFre hGim, partialY_comp_re, partialY_comp_im, zero_mul, zero_add]
    ring
  have hev_x : partialX θ =ᶠ[𝓝 z]
      fun w : ℂ ↦ 2 * deriv F w.re * G w.im / (1 + F w.re ^ 2 * G w.im ^ 2) :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) hθx_eq
  have hev_y : partialY θ =ᶠ[𝓝 z]
      fun w : ℂ ↦ 2 * F w.re * deriv G w.im / (1 + F w.re ^ 2 * G w.im ^ 2) :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) hθy_eq
  have hden_ne : ∀ w : ℂ, 1 + F w.re ^ 2 * G w.im ^ 2 ≠ 0 := fun w ↦ by positivity
  have hF_re : DifferentiableAt ℝ (fun w : ℂ ↦ F w.re) z :=
    hFd.comp z differentiable_re.differentiableAt
  have hG_im : DifferentiableAt ℝ (fun w : ℂ ↦ G w.im) z :=
    hGd.comp z differentiable_im.differentiableAt
  have hF'_re : DifferentiableAt ℝ (fun w : ℂ ↦ deriv F w.re) z :=
    hF'd.comp z differentiable_re.differentiableAt
  have hG'_im : DifferentiableAt ℝ (fun w : ℂ ↦ deriv G w.im) z :=
    hG'd.comp z differentiable_im.differentiableAt
  have hden_d : DifferentiableAt ℝ (fun w : ℂ ↦ 1 + F w.re ^ 2 * G w.im ^ 2) z :=
    (differentiableAt_const 1).fun_add ((hF_re.fun_pow 2).fun_mul (hG_im.fun_pow 2))
  have hF2x : partialX (fun w : ℂ ↦ F w.re ^ 2) z = 2 * F z.re * deriv F z.re := by
    rw [show (fun w : ℂ ↦ F w.re ^ 2) = fun w ↦ F w.re * F w.re from funext fun _ ↦ sq _,
      partialX_mul hF_re hF_re, partialX_comp_re]; ring
  have hG2x : partialX (fun w : ℂ ↦ G w.im ^ 2) z = 0 := by
    rw [show (fun w : ℂ ↦ G w.im ^ 2) = fun w ↦ G w.im * G w.im from funext fun _ ↦ sq _,
      partialX_mul hG_im hG_im, partialX_comp_im]; ring
  have hF2y : partialY (fun w : ℂ ↦ F w.re ^ 2) z = 0 := by
    rw [show (fun w : ℂ ↦ F w.re ^ 2) = fun w ↦ F w.re * F w.re from funext fun _ ↦ sq _,
      partialY_mul hF_re hF_re, partialY_comp_re]; ring
  have hG2y : partialY (fun w : ℂ ↦ G w.im ^ 2) z = 2 * G z.im * deriv G z.im := by
    rw [show (fun w : ℂ ↦ G w.im ^ 2) = fun w ↦ G w.im * G w.im from funext fun _ ↦ sq _,
      partialY_mul hG_im hG_im, partialY_comp_im]; ring
  have hxx : partialX (partialX θ) z =
      (2 * deriv (deriv F) z.re * G z.im * (1 + F z.re ^ 2 * G z.im ^ 2) -
        4 * F z.re * deriv F z.re ^ 2 * G z.im ^ 3) /
        (1 + F z.re ^ 2 * G z.im ^ 2) ^ 2 := by
    rw [eventuallyEq_partialX hev_x]
    have hnum_d : DifferentiableAt ℝ (fun w : ℂ ↦ 2 * deriv F w.re * G w.im) z :=
      (hF'_re.const_mul 2).fun_mul hG_im
    rw [partialX_div hnum_d hden_d (hden_ne z),
      partialX_mul (hF'_re.const_mul 2) hG_im, partialX_const_mul 2 hF'_re,
      partialX_comp_re, partialX_comp_im, mul_zero, add_zero,
      partialX_add (differentiableAt_const 1) ((hF_re.fun_pow 2).fun_mul (hG_im.fun_pow 2)),
      partialX_const, zero_add, partialX_mul (hF_re.fun_pow 2) (hG_im.fun_pow 2), hF2x, hG2x]
    have hd := hden_ne z
    field_simp [hd]; ring
  have hyy : partialY (partialY θ) z =
      (2 * F z.re * deriv (deriv G) z.im * (1 + F z.re ^ 2 * G z.im ^ 2) -
        4 * F z.re ^ 3 * G z.im * deriv G z.im ^ 2) /
        (1 + F z.re ^ 2 * G z.im ^ 2) ^ 2 := by
    rw [eventuallyEq_partialY hev_y]
    have hnum_d : DifferentiableAt ℝ (fun w : ℂ ↦ 2 * F w.re * deriv G w.im) z :=
      (hF_re.const_mul 2).fun_mul hG'_im
    rw [partialY_div hnum_d hden_d (hden_ne z),
      partialY_mul (hF_re.const_mul 2) hG'_im, partialY_const_mul 2 hF_re,
      partialY_comp_re, partialY_comp_im, mul_zero, zero_mul, zero_add,
      partialY_add (differentiableAt_const 1) ((hF_re.fun_pow 2).fun_mul (hG_im.fun_pow 2)),
      partialY_const, zero_add, partialY_mul (hF_re.fun_pow 2) (hG_im.fun_pow 2), hF2y, hG2y]
    have hd := hden_ne z
    field_simp [hd]; ring
  rw [laplacian_eq_partialX_add_partialY hθ2_at, hxx, hyy, sin_two_mul_two_mul_arctan]
  have hd := hden_ne z
  field_simp [hd]; ring

/-- **Proposition 4 converse synthesis (Section 4, Eqs. `\label{solsine-Gordon1}`)**: if `F ∈
C²(Ix)` and `G ∈ C²(Iy)` solve the separated quartic ODE system
`(F')² = A F⁴ + B F² + C`, `F'' = 2 A F³ + B F` on `Ix` and
`(G')² = C G⁴ - (4 + B) G² + A`, `G'' = 2 C G³ - (4 + B) G` on `Iy`, then
`θ(x, y) = 2 * Real.arctan (F x * G y)` solves `IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ`. -/
theorem isSineGordonSolOn_two_mul_arctan_mul_of_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix)
    (hIy : IsOpen Iy) {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ix) (hG : ContDiffOn ℝ 2 G Iy)
    (A B C : ℝ)
    (hF1 : ∀ x ∈ Ix, deriv F x ^ 2 = A * F x ^ 4 + B * F x ^ 2 + C)
    (hF2 : ∀ x ∈ Ix, deriv (deriv F) x = 2 * A * F x ^ 3 + B * F x)
    (hG1 : ∀ y ∈ Iy, deriv G y ^ 2 = C * G y ^ 4 - (4 + B) * G y ^ 2 + A)
    (hG2 : ∀ y ∈ Iy, deriv (deriv G) y = 2 * C * G y ^ 3 - (4 + B) * G y) :
    IsSineGordonSolOn 2 (openComplexRect Ix Iy)
      (fun z : ℂ ↦ 2 * Real.arctan (F z.re * G z.im)) := by
  refine ⟨isOpen_openComplexRect hIx hIy, two_mul_arctan_mul_contDiffOn hF hG, fun z hz ↦ ?_⟩
  have hlap := laplacian_two_mul_arctan_mul hIx hIy hF hG hz
  rw [hF1 z.re hz.1, hF2 z.re hz.1, hG1 z.im hz.2, hG2 z.im hz.2] at hlap
  have hnum :
      2 * (((2 * A * F z.re ^ 3 + B * F z.re) * G z.im +
        F z.re * (2 * C * G z.im ^ 3 - (4 + B) * G z.im)) *
        (1 + F z.re ^ 2 * G z.im ^ 2) -
        2 * F z.re * (A * F z.re ^ 4 + B * F z.re ^ 2 + C) * G z.im ^ 3 -
        2 * F z.re ^ 3 * G z.im * (C * G z.im ^ 4 - (4 + B) * G z.im ^ 2 + A) +
        4 * F z.re * G z.im * (1 - F z.re ^ 2 * G z.im ^ 2)) /
        (1 + F z.re ^ 2 * G z.im ^ 2) ^ 2 = 0 := by
    rw [div_eq_zero_iff]; left; ring
  rw [hnum] at hlap
  linarith

private lemma exists_two_points_sq_ne {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    (hne : I.Nonempty) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f I)
    (hf_ne : ∀ x ∈ I, f x ≠ 0) (hf'_ne : ∀ x ∈ I, deriv f x ≠ 0) :
    ∃ x₁ ∈ I, ∃ x₂ ∈ I, f x₁ ^ 2 ≠ f x₂ ^ 2 := by
  rcases hne with ⟨x₁, hx₁⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hI x₁ hx₁
  let x₂ := x₁ + r / 2
  have hx₂ : x₂ ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [x₂, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
    linarith)
  refine ⟨x₁, hx₁, x₂, hx₂, fun hsq ↦ ?_⟩
  have heq_or : f x₁ = f x₂ ∨ f x₁ = -f x₂ := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hlt : x₁ < x₂ := by dsimp [x₂]; linarith
  have hsub : Icc x₁ x₂ ⊆ I := hconv.ordConnected.out hx₁ hx₂
  rcases heq_or with heq | hneg
  · have hdiff_on : DifferentiableOn ℝ f (Icc x₁ x₂) :=
      ((hf.of_le one_le_two).differentiableOn one_ne_zero).mono hsub
    obtain ⟨c, hc_mem, hc0⟩ := exists_deriv_eq_zero hlt hdiff_on.continuousOn heq
    exact hf'_ne c (hsub (Ioo_subset_Icc_self hc_mem)) hc0
  · have hcont : ContinuousOn f (Icc x₁ x₂) := hf.continuousOn.mono hsub
    obtain ⟨c, hc_mem, hc0⟩ : ∃ c ∈ Icc x₁ x₂, f c = 0 := by
      rcases le_total (f x₁) 0 with h1 | h1
      · exact intermediate_value_Icc hlt.le hcont ⟨h1, by linarith⟩
      · exact intermediate_value_Icc' hlt.le hcont ⟨by linarith, h1⟩
    exact hf_ne c (hsub hc_mem) hc0

/-- **Proposition 4 forward ODE reduction (Section 4, Eqs. `\label{F}`)**: if `θ(x, y) = 2 *
Real.arctan (F x * G y)` (`F ∈ C²(Ix)`, `G ∈ C²(Iy)`) solves
`IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ` on nonempty open convex intervals `Ix, Iy`, and
`F, G, deriv F, deriv G` do not vanish on `Ix, Iy`, then there exist constants `A, B, C : ℝ`
such that `(deriv F x) ^ 2 = A * F x ^ 4 + B * F x ^ 2 + C` on `Ix` and
`(deriv G y) ^ 2 = C * G y ^ 4 - (4 + B) * G y ^ 2 + A` on `Iy` (together with their
second-order ODEs). -/
theorem sineGordon_product_ansatz_odes {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy) (hIx_ne : Ix.Nonempty) (hIy_ne : Iy.Nonempty)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ix) (hG : ContDiffOn ℝ 2 G Iy)
    (hF_ne : ∀ x ∈ Ix, F x ≠ 0) (hG_ne : ∀ y ∈ Iy, G y ≠ 0)
    (hF'_ne : ∀ x ∈ Ix, deriv F x ≠ 0) (hG'_ne : ∀ y ∈ Iy, deriv G y ≠ 0)
    (hθ : IsSineGordonSolOn 2 (openComplexRect Ix Iy)
      (fun z : ℂ ↦ 2 * Real.arctan (F z.re * G z.im))) :
    ∃ A B C : ℝ,
      (∀ x ∈ Ix, deriv F x ^ 2 = A * F x ^ 4 + B * F x ^ 2 + C) ∧
      (∀ x ∈ Ix, deriv (deriv F) x = 2 * A * F x ^ 3 + B * F x) ∧
      (∀ y ∈ Iy, deriv G y ^ 2 = C * G y ^ 4 - (4 + B) * G y ^ 2 + A) ∧
      (∀ y ∈ Iy, deriv (deriv G) y = 2 * C * G y ^ 3 - (4 + B) * G y) := by
  have hrel : ∀ x ∈ Ix, ∀ y ∈ Iy,
      (deriv (deriv F) x * G y + F x * deriv (deriv G) y) * (1 + F x ^ 2 * G y ^ 2) -
        2 * F x * deriv F x ^ 2 * G y ^ 3 - 2 * F x ^ 3 * G y * deriv G y ^ 2 +
        4 * F x * G y * (1 - F x ^ 2 * G y ^ 2) = 0 := by
    intro x hx y hy
    have hz : (x : ℂ) + (y : ℂ) * I ∈ openComplexRect Ix Iy :=
      mk_mem_openComplexRect_iff.mpr ⟨hx, hy⟩
    have hpde := hθ.2.2 _ hz
    have hlap := laplacian_two_mul_arctan_mul hIx hIy hF hG hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hlap hpde
    have hzero : 2 * ((deriv (deriv F) x * G y + F x * deriv (deriv G) y) *
        (1 + F x ^ 2 * G y ^ 2) - 2 * F x * deriv F x ^ 2 * G y ^ 3 -
        2 * F x ^ 3 * G y * deriv G y ^ 2 + 4 * F x * G y * (1 - F x ^ 2 * G y ^ 2)) /
        (1 + F x ^ 2 * G y ^ 2) ^ 2 = 0 := by linarith [hlap, hpde]
    have hden : (1 + F x ^ 2 * G y ^ 2) ^ 2 ≠ 0 := by positivity
    have hnum := (div_eq_zero_iff.mp hzero).resolve_right hden
    linarith
  obtain ⟨y₁, hy₁, y₂, hy₂, hGy_sq_ne⟩ :=
    exists_two_points_sq_ne hIy hIy_conv hIy_ne hG hG_ne hG'_ne
  have hG1_ne : G y₁ ≠ 0 := hG_ne y₁ hy₁
  have hG2_ne : G y₂ ≠ 0 := hG_ne y₂ hy₂
  have hG_diff_ne : G y₂ ^ 2 - G y₁ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hGy_sq_ne)
  let Kg : ℝ → ℝ := fun y ↦ (deriv (deriv G) y * G y - 2 * deriv G y ^ 2) / G y ^ 2
  let Lg : ℝ → ℝ := fun y ↦ (deriv (deriv G) y + 4 * G y) / G y ^ 3
  have hsep : ∀ x ∈ Ix, ∀ y ∈ Iy,
      (deriv (deriv F) x * F x - 2 * deriv F x ^ 2 - 4 * F x ^ 2) +
        (deriv (deriv F) x / F x) * (1 / G y ^ 2) + Kg y * F x ^ 2 + Lg y = 0 := by
    intro x hx y hy
    have hFx := hF_ne x hx
    have hGy := hG_ne y hy
    have r := hrel x hx y hy
    dsimp only [Kg, Lg]
    field_simp [hFx, hGy]
    linear_combination r
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = Kg y₁ - Kg y₂ := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ, L1 = Lg y₁ - Lg y₂ := ⟨_, rfl⟩
  let A : ℝ := -(K1 * G y₁ ^ 2 * G y₂ ^ 2) / (2 * (G y₂ ^ 2 - G y₁ ^ 2))
  let B : ℝ := -(L1 * G y₁ ^ 2 * G y₂ ^ 2) / (G y₂ ^ 2 - G y₁ ^ 2)
  have hF2_eq : ∀ x ∈ Ix, deriv (deriv F) x = 2 * A * F x ^ 3 + B * F x := by
    intro x hx
    have hFx : F x ≠ 0 := hF_ne x hx
    have s1 := hsep x hx y₁ hy₁
    have s2 := hsep x hx y₂ hy₂
    have hsub : (deriv (deriv F) x / F x) * (1 / G y₁ ^ 2 - 1 / G y₂ ^ 2) +
        K1 * F x ^ 2 + L1 = 0 := by rw [hK1, hL1]; linarith
    field_simp [hFx, hG1_ne, hG2_ne] at hsub
    have hF2' : deriv (deriv F) x * (G y₂ ^ 2 - G y₁ ^ 2) =
        -(K1 * G y₁ ^ 2 * G y₂ ^ 2 * F x ^ 3 + L1 * G y₁ ^ 2 * G y₂ ^ 2 * F x) := by
      linarith [hsub]
    dsimp only [A, B]
    field_simp [hG_diff_ne]
    linarith [hF2']
  have hF_diff : ∀ x ∈ Ix, DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ (deriv F) x := fun x hx ↦
    let hF2x := hF.contDiffAt (hIx.mem_nhds hx)
    ⟨hF2x.differentiableAt (by simp),
      ((hF2x.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero⟩
  obtain ⟨C, hC_eq⟩ := const_of_deriv_eq_zero_on_convex hIx hIx_conv hIx_ne
    (f := fun x ↦ deriv F x ^ 2 - A * F x ^ 4 - B * F x ^ 2)
    (fun x hx ↦ by
      obtain ⟨hFd, hF'd⟩ := hF_diff x hx
      exact (((hF'd.pow 2).sub ((hFd.pow 4).const_mul A)).sub
        ((hFd.pow 2).const_mul B)).differentiableWithinAt)
    (fun x hx ↦ by
      obtain ⟨hFd, hF'd⟩ := hF_diff x hx
      have hd : HasDerivAt (fun t ↦ deriv F t ^ 2 - A * F t ^ 4 - B * F t ^ 2)
          (2 * deriv F x * deriv (deriv F) x - 4 * A * F x ^ 3 * deriv F x -
            2 * B * F x * deriv F x) x := by
        convert ((hF'd.hasDerivAt.pow 2).sub ((hFd.hasDerivAt.pow 4).const_mul A)).sub
          ((hFd.hasDerivAt.pow 2).const_mul B) using 1
        simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 from rfl]; ring
      rw [hd.deriv, hF2_eq x hx]; ring)
  have hF1_eq : ∀ x ∈ Ix, deriv F x ^ 2 = A * F x ^ 4 + B * F x ^ 2 + C := fun x hx ↦ by
    linarith [hC_eq x hx]
  obtain ⟨x₁, hx₁, x₂, hx₂, hFx_sq_ne⟩ :=
    exists_two_points_sq_ne hIx hIx_conv hIx_ne hF hF_ne hF'_ne
  have hsub_rel : ∀ x ∈ Ix, ∀ y ∈ Iy,
      (deriv (deriv G) y - 2 * C * G y ^ 3 + (4 + B) * G y) +
        F x ^ 2 * (G y ^ 2 * deriv (deriv G) y - 2 * G y * deriv G y ^ 2 -
          (4 + B) * G y ^ 3 + 2 * A * G y) = 0 := by
    intro x hx y hy
    have r := hrel x hx y hy
    rw [hF1_eq x hx, hF2_eq x hx] at r
    have hfac : (deriv (deriv G) y - 2 * C * G y ^ 3 + (4 + B) * G y) +
        F x ^ 2 * (G y ^ 2 * deriv (deriv G) y - 2 * G y * deriv G y ^ 2 -
          (4 + B) * G y ^ 3 + 2 * A * G y) =
        (((2 * A * F x ^ 3 + B * F x) * G y + F x * deriv (deriv G) y) *
          (1 + F x ^ 2 * G y ^ 2) - 2 * F x * (A * F x ^ 4 + B * F x ^ 2 + C) * G y ^ 3 -
          2 * F x ^ 3 * G y * deriv G y ^ 2 +
          4 * F x * G y * (1 - F x ^ 2 * G y ^ 2)) / F x := by
      have hFx := hF_ne x hx
      field_simp [hFx]; ring
    rw [hfac, r, zero_div]
  have hG2_eq : ∀ y ∈ Iy, deriv (deriv G) y = 2 * C * G y ^ 3 - (4 + B) * G y := by
    intro y hy
    have r_x1 := hsub_rel x₁ hx₁ y hy
    have r_x2 := hsub_rel x₂ hx₂ y hy
    have hdiff : (F x₁ ^ 2 - F x₂ ^ 2) *
        (G y ^ 2 * deriv (deriv G) y - 2 * G y * deriv G y ^ 2 -
          (4 + B) * G y ^ 3 + 2 * A * G y) = 0 := by linarith
    have hcoeff2 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hFx_sq_ne)
    rw [hcoeff2, mul_zero, add_zero] at r_x1
    linarith
  have hG_diff : ∀ y ∈ Iy, DifferentiableAt ℝ G y ∧ DifferentiableAt ℝ (deriv G) y := fun y hy ↦
    let hG2y := hG.contDiffAt (hIy.mem_nhds hy)
    ⟨hG2y.differentiableAt (by simp),
      ((hG2y.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        one_ne_zero⟩
  obtain ⟨A', hA'_eq⟩ := const_of_deriv_eq_zero_on_convex hIy hIy_conv hIy_ne
    (f := fun y ↦ deriv G y ^ 2 - C * G y ^ 4 + (4 + B) * G y ^ 2)
    (fun y hy ↦ by
      obtain ⟨hGd, hG'd⟩ := hG_diff y hy
      exact (((hG'd.pow 2).sub ((hGd.pow 4).const_mul C)).add
        ((hGd.pow 2).const_mul (4 + B))).differentiableWithinAt)
    (fun y hy ↦ by
      obtain ⟨hGd, hG'd⟩ := hG_diff y hy
      have hd : HasDerivAt (fun t ↦ deriv G t ^ 2 - C * G t ^ 4 + (4 + B) * G t ^ 2)
          (2 * deriv G y * deriv (deriv G) y - 4 * C * G y ^ 3 * deriv G y +
            2 * (4 + B) * G y * deriv G y) y := by
        convert ((hG'd.hasDerivAt.pow 2).sub ((hGd.hasDerivAt.pow 4).const_mul C)).add
          ((hGd.hasDerivAt.pow 2).const_mul (4 + B)) using 1
        simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 from rfl]; ring
      rw [hd.deriv, hG2_eq y hy]; ring)
  have hA'_eq_A : A' = A := by
    rcases hIy_ne with ⟨y₀, hy₀⟩
    have r_x1 := hsub_rel x₁ hx₁ y₀ hy₀
    have r_x2 := hsub_rel x₂ hx₂ y₀ hy₀
    have hdiff : (F x₁ ^ 2 - F x₂ ^ 2) *
        (G y₀ ^ 2 * deriv (deriv G) y₀ - 2 * G y₀ * deriv G y₀ ^ 2 -
          (4 + B) * G y₀ ^ 3 + 2 * A * G y₀) = 0 := by linarith
    have hcoeff := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hFx_sq_ne)
    rw [hG2_eq y₀ hy₀] at hcoeff
    have hG1y₀ : deriv G y₀ ^ 2 = C * G y₀ ^ 4 - (4 + B) * G y₀ ^ 2 + A' := by
      linarith [hA'_eq y₀ hy₀]
    rw [hG1y₀] at hcoeff
    have hprod0 : 2 * (A - A') * G y₀ = 0 := by linarith
    have hsub0 : A - A' = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right (hG_ne y₀ hy₀))).resolve_left
        two_ne_zero
    linarith
  refine ⟨A, B, C, hF1_eq, hF2_eq, fun y hy ↦ ?_, hG2_eq⟩
  linarith [hA'_eq y hy, hA'_eq_A]

/-- Corollary of `sineGordon_product_ansatz_odes` isolating Eq. for `G`. -/
theorem sineGordon_product_ansatz_G_ode {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy) (hIx_ne : Ix.Nonempty) (hIy_ne : Iy.Nonempty)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ix) (hG : ContDiffOn ℝ 2 G Iy)
    (hF_ne : ∀ x ∈ Ix, F x ≠ 0) (hG_ne : ∀ y ∈ Iy, G y ≠ 0)
    (hF'_ne : ∀ x ∈ Ix, deriv F x ≠ 0) (hG'_ne : ∀ y ∈ Iy, deriv G y ≠ 0)
    (hθ : IsSineGordonSolOn 2 (openComplexRect Ix Iy)
      (fun z : ℂ ↦ 2 * Real.arctan (F z.re * G z.im))) :
    ∃ A B C : ℝ, ∀ y ∈ Iy, deriv G y ^ 2 = C * G y ^ 4 - (4 + B) * G y ^ 2 + A := by
  obtain ⟨A, B, C, _, _, hG1, _⟩ :=
    sineGordon_product_ansatz_odes hIx hIy hIx_conv hIy_conv hIx_ne hIy_ne hF hG
      hF_ne hG_ne hF'_ne hG'_ne hθ
  exact ⟨A, B, C, hG1⟩

end ProductAnsatzODEs

/-! ### 2. Bäcklund Integration Formula, Sharp Repair, and Erratum Counterexample (Prop. 5) -/

section BacklundIntegrationProp5

/-- Sharp formula for `tanh(w(x, y) / 2)` in Proposition 5 (Eq. `\label{sinh-Godron1}`) for a
genuine Bäcklund pair `(w, θ)` with `θ(x, y) = 2 * Real.arctan (F x / H y)`, `K = H' / H`,
`Y(y) = ∫_0^y cos θ(0, s) ds`, and `X(x, y) = ∫_0^x sin θ(t, y) dt`. -/
noncomputable def sinhGordonProductTanhHalfSharp (K Y X : ℝ) : ℝ :=
  (-Real.sqrt (K ^ 2 + 4) * Real.tan Y +
      (-K + 2 * Real.tan Y) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * X)) /
    (Real.sqrt (K ^ 2 + 4) +
      (2 + K * Real.tan Y) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * X))

/-- Sign-convention variant of `sinhGordonProductTanhHalfSharp` matching the `+K` sign in line 375
of `main.tex` (`w_x = sin θ (K - 2 sinh w)`) with the repaired `-√(K² + 4) tan Y` boundary term. -/
noncomputable def sinhGordonProductTanhHalfLine375 (K Y X : ℝ) : ℝ :=
  (-Real.sqrt (K ^ 2 + 4) * Real.tan Y +
      (K + 2 * Real.tan Y) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * X)) /
    (Real.sqrt (K ^ 2 + 4) +
      (2 - K * Real.tan Y) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * X))

/-- Printed formula in Eq. of `arXiv:2212.09546` (with `2 - K tan Y` in
the numerator), which fails at `X = 0` whenever `K ≠ 0` and `w(0, 0) = 0`. -/
noncomputable def sinhGordonProductTanhHalfPrinted (K Y X : ℝ) : ℝ :=
  (2 - K * Real.tan Y +
      Real.sqrt (K ^ 2 + 4) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * X)) /
    (Real.sqrt (K ^ 2 + 4) +
      (2 - K * Real.tan Y) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * X))

/-- Derivative of `t ↦ Real.tanh (t / 2)` as `(1 - Real.tanh (r / 2) ^ 2) / 2`. -/
theorem hasDerivAt_tanh_half (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.tanh (t / 2)) ((1 - Real.tanh (r / 2) ^ 2) / 2) r := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) r := (hasDerivAt_id r).div_const (2 : ℝ)
  have h1 : HasDerivAt (Real.tanh ∘ fun t : ℝ ↦ t / 2)
      ((1 - Real.tanh (r / 2) ^ 2) * (1 / 2)) r :=
    (hasDerivAt_tanh_real (r / 2)).comp r hlin
  exact h1.congr_deriv (by ring)

/-- Hyperbolic half-angle identity `sinh r = 2 * tanh (r / 2) / (1 - tanh (r / 2) ^ 2)`. -/
theorem sinh_eq_two_mul_tanh_half_div (r : ℝ) :
    Real.sinh r = 2 * Real.tanh (r / 2) / (1 - Real.tanh (r / 2) ^ 2) := by
  have hch : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h2 : r = 2 * (r / 2) := by ring
  have hcs : Real.cosh (r / 2) ^ 2 = 1 + Real.sinh (r / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
  rw [h2, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]
  rw [hcs]; ring

/-- Hyperbolic half-angle identity `cosh r = (1 + tanh (r / 2) ^ 2) / (1 - tanh (r / 2) ^ 2)`. -/
theorem cosh_eq_one_add_tanh_half_div (r : ℝ) :
    Real.cosh r = (1 + Real.tanh (r / 2) ^ 2) / (1 - Real.tanh (r / 2) ^ 2) := by
  have hch : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h2 : r = 2 * (r / 2) := by ring
  have hcs : Real.cosh (r / 2) ^ 2 = 1 + Real.sinh (r / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
  rw [h2, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]
  rw [hcs]; ring

/-- Inverse hyperbolic tangent identity `tanh (log ((1 + T) / (1 - T)) / 2) = T` for
`-1 < T < 1`. -/
theorem tanh_half_eq_of_log_one_add_div_one_sub {T : ℝ} (hT1 : -1 < T) (hT2 : T < 1) :
    Real.tanh (Real.log ((1 + T) / (1 - T)) / 2) = T := by
  have hnum : 0 < 1 + T := by linarith
  have hden : 0 < 1 - T := by linarith
  have hq : 0 < (1 + T) / (1 - T) := div_pos hnum hden
  have hsqrt_pos : 0 < Real.sqrt ((1 + T) / (1 - T)) := Real.sqrt_pos.mpr hq
  have hsq_exp : Real.exp (Real.log ((1 + T) / (1 - T)) / 2) ^ 2 = (1 + T) / (1 - T) := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hq]
  have hexp : Real.exp (Real.log ((1 + T) / (1 - T)) / 2) = Real.sqrt ((1 + T) / (1 - T)) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq_exp]
  have hexp_neg : Real.exp (-(Real.log ((1 + T) / (1 - T)) / 2)) =
      (Real.sqrt ((1 + T) / (1 - T)))⁻¹ := by
    rw [Real.exp_neg, hexp]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp, hexp_neg]
  have hsq : Real.sqrt ((1 + T) / (1 - T)) ^ 2 = (1 + T) / (1 - T) := Real.sq_sqrt hq.le
  field_simp [hsqrt_pos.ne']
  rw [hsq]
  field_simp [hden.ne']; ring

private lemma integral_hasDerivAt_of_convex {I : Set ℝ} (hI : IsOpen I) (hconv : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (uIcc_zero_subset_of_convex hconv h0 hx)).intervalIntegrable)
    (ContinuousAt.stronglyMeasurableAtFilter hI
      (fun _ hs ↦ hf.continuousAt (hI.mem_nhds hs)) x hx)
    (hf.continuousAt (hI.mem_nhds hx))

private lemma partialX_two_mul_arctan_div_zero {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hx0 : (0 : ℝ) ∈ Ix) {F H : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ix) (hH : ContDiffOn ℝ 1 H Iy)
    (hH_ne : ∀ y ∈ Iy, H y ≠ 0) (hF'0 : deriv F 0 = 0) {y : ℝ} (hy : y ∈ Iy) :
    partialX (fun z : ℂ ↦ 2 * Real.arctan (F z.re / H z.im)) ((y : ℂ) * I) = 0 := by
  have hFd : DifferentiableAt ℝ F ((y : ℂ) * I).re := by
    simpa using (hF.contDiffAt (hIx.mem_nhds hx0)).differentiableAt one_ne_zero
  have hHd : DifferentiableAt ℝ H ((y : ℂ) * I).im := by
    simpa using (hH.contDiffAt (hIy.mem_nhds hy)).differentiableAt one_ne_zero
  have hHne' : H ((y : ℂ) * I).im ≠ 0 := by simpa using hH_ne y hy
  have hFre : DifferentiableAt ℝ (fun ζ : ℂ ↦ F ζ.re) ((y : ℂ) * I) :=
    hFd.comp ((y : ℂ) * I) differentiable_re.differentiableAt
  have hHim : DifferentiableAt ℝ (fun ζ : ℂ ↦ H ζ.im) ((y : ℂ) * I) :=
    hHd.comp ((y : ℂ) * I) differentiable_im.differentiableAt
  have hdiv : DifferentiableAt ℝ (fun ζ : ℂ ↦ F ζ.re / H ζ.im) ((y : ℂ) * I) :=
    differentiableAt_fun_div hFre hHim hHne'
  have hinner := (Real.hasDerivAt_arctan (F ((y : ℂ) * I).re / H ((y : ℂ) * I).im)).const_mul 2
  rw [show (fun z : ℂ ↦ 2 * Real.arctan (F z.re / H z.im)) =
        fun ζ : ℂ ↦ (fun u : ℝ ↦ 2 * Real.arctan u) (F ζ.re / H ζ.im) from rfl,
    partialX_comp_real_scalar hinner.differentiableAt hdiv,
    partialX_div hFre hHim hHne', partialX_comp_re, partialX_comp_im]
  simp [hF'0]

private lemma partialY_two_mul_arctan_div {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    {F H : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ix) (hH : ContDiffOn ℝ 1 H Iy)
    (hH_ne : ∀ y ∈ Iy, H y ≠ 0) {z : ℂ} (hz : z ∈ openComplexRect Ix Iy) :
    partialY (fun ζ : ℂ ↦ 2 * Real.arctan (F ζ.re / H ζ.im)) z =
      -(deriv H z.im / H z.im) * Real.sin (2 * Real.arctan (F z.re / H z.im)) := by
  have hFz : DifferentiableAt ℝ F z.re :=
    (hF.contDiffAt (hIx.mem_nhds hz.1)).differentiableAt one_ne_zero
  have hHz : DifferentiableAt ℝ H z.im :=
    (hH.contDiffAt (hIy.mem_nhds hz.2)).differentiableAt one_ne_zero
  have hHne : H z.im ≠ 0 := hH_ne z.im hz.2
  have hFre : DifferentiableAt ℝ (fun ζ : ℂ ↦ F ζ.re) z :=
    hFz.comp z differentiable_re.differentiableAt
  have hHim : DifferentiableAt ℝ (fun ζ : ℂ ↦ H ζ.im) z :=
    hHz.comp z differentiable_im.differentiableAt
  have hdiv : DifferentiableAt ℝ (fun ζ : ℂ ↦ F ζ.re / H ζ.im) z :=
    differentiableAt_fun_div hFre hHim hHne
  have hinner := (Real.hasDerivAt_arctan (F z.re / H z.im)).const_mul 2
  have hder : deriv (fun u : ℝ ↦ 2 * Real.arctan u) (F z.re / H z.im) =
      2 * (1 / (1 + (F z.re / H z.im) ^ 2)) := hinner.deriv
  have hsin : Real.sin (2 * Real.arctan (F z.re / H z.im)) =
      2 * (F z.re / H z.im) / (1 + (F z.re / H z.im) ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (F z.re / H z.im) ^ 2) ^ 2 = 1 + (F z.re / H z.im) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, hsq]; ring
  rw [show (fun ζ : ℂ ↦ 2 * Real.arctan (F ζ.re / H ζ.im)) =
        fun ζ : ℂ ↦ (fun u : ℝ ↦ 2 * Real.arctan u) (F ζ.re / H ζ.im) from rfl,
    partialY_comp_real_scalar hinner.differentiableAt hdiv, hder,
    partialY_div hFre hHim hHne, partialY_comp_re, partialY_comp_im, hsin]
  have h1 : 1 + (F z.re / H z.im) ^ 2 ≠ 0 := by positivity
  field_simp [hHne, h1]; ring

/-- **Sharp Bäcklund integration in Proposition 5 (Section 4, Eqs. `\label{w(0,y)1}` and
`\label{sinh-Godron1}`)**: for any `C¹` Bäcklund pair `(w, θ)` on `openComplexRect Ix Iy`
(`Ix, Iy` open convex with `0 ∈ Ix, 0 ∈ Iy`) with `θ(x, y) = 2 * Real.arctan (F x / H y)`,
`F'(0) = 0`, `H(y) ≠ 0`, and `w(0, 0) = 0`:
1. along `x = 0`, `Real.tanh (w (y * I) / 2) = -Real.tan (Y y)` (Eq. `\label{w(0,y)1}`);
2. throughout `openComplexRect Ix Iy`, `Real.tanh (w z / 2)` equals the sharp formula
   `sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)`. -/
theorem tanh_half_eq_sharp_of_backlund {Ix Iy : Set ℝ} (hIx : IsOpen Ix) (hIy : IsOpen Iy)
    (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy) (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {F H : ℝ → ℝ} {w : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F Ix) (hH : ContDiffOn ℝ 1 H Iy)
    (hH_ne : ∀ y ∈ Iy, H y ≠ 0) (hF'0 : deriv F 0 = 0) (hw0 : w 0 = 0)
    (hB : IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w
      (fun z : ℂ ↦ 2 * Real.arctan (F z.re / H z.im))) :
    let θ : ℂ → ℝ := fun z ↦ 2 * Real.arctan (F z.re / H z.im)
    let K : ℝ → ℝ := fun y ↦ deriv H y / H y
    let Y : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Real.cos (θ ((s : ℂ) * I))
    let X : ℝ → ℝ → ℝ := fun x y ↦ ∫ t in (0 : ℝ)..x, Real.sin (θ ((t : ℂ) + (y : ℂ) * I))
    (∀ y ∈ Iy, (∀ s ∈ [[(0 : ℝ), y]],
        Real.cos (Y s) ≠ 0 ∧ Real.tanh (w ((s : ℂ) * I) / 2) * Real.tan (Y s) ≠ 1) →
      Real.tanh (w ((y : ℂ) * I) / 2) = -Real.tan (Y y)) ∧
    (∀ z ∈ openComplexRect Ix Iy,
      Real.cos (Y z.im) ≠ 0 →
      Real.tanh (w ((z.im : ℂ) * I) / 2) = -Real.tan (Y z.im) →
      (∀ t ∈ [[(0 : ℝ), z.re]],
        let sqK := Real.sqrt (K z.im ^ 2 + 4)
        ((-K z.im * Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) + 2) / sqK) *
          Real.tanh ((sqK / 2) * X t z.im) ≠ 1) →
      Real.sqrt (K z.im ^ 2 + 4) +
        (2 + K z.im * Real.tan (Y z.im)) *
          Real.tanh ((Real.sqrt (K z.im ^ 2 + 4) / 2) * X z.re z.im) ≠ 0 →
      Real.tanh (w z / 2) = sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)) := by
  intro θ K Y X
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  have hθ_cont : ContinuousOn θ Ω := hB.2.2.1.continuousOn
  have hθx0 : ∀ y ∈ Iy, partialX θ ((y : ℂ) * I) = 0 := fun y hy ↦
    partialX_two_mul_arctan_div_zero hIx hIy hx0 hF hH hH_ne hF'0 hy
  have hbdry : ∀ y ∈ Iy, (∀ s ∈ [[(0 : ℝ), y]],
      Real.cos (Y s) ≠ 0 ∧ Real.tanh (w ((s : ℂ) * I) / 2) * Real.tan (Y s) ≠ 1) →
      Real.tanh (w ((y : ℂ) * I) / 2) = -Real.tan (Y y) := by
    intro y hy hsafe
    have hsub : [[(0 : ℝ), y]] ⊆ Iy := uIcc_zero_subset_of_convex hIy_conv hy0 hy
    have hY_der : ∀ s ∈ Iy, HasDerivAt Y (Real.cos (θ ((s : ℂ) * I))) s := fun s hs ↦
      integral_hasDerivAt_of_convex hIy hIy_conv hy0
        (Real.continuous_cos.comp_continuousOn
          (hθ_cont.comp (continuous_ofReal.mul continuous_const).continuousOn
            (fun r hr ↦ by simpa [Ω] using ⟨hx0, hr⟩))) hs
    let Qy : ℝ → ℝ := fun s ↦
      (Real.tanh (w ((s : ℂ) * I) / 2) + Real.tan (Y s)) /
        (1 - Real.tanh (w ((s : ℂ) * I) / 2) * Real.tan (Y s))
    have hQy_deriv : ∀ s ∈ [[(0 : ℝ), y]], HasDerivAt Qy 0 s := by
      intro s hs
      have hsIy : s ∈ Iy := hsub hs
      have hzs : (s : ℂ) * I ∈ Ω := by simpa [Ω] using ⟨hx0, hsIy⟩
      have hwd : DifferentiableAt ℝ w ((s : ℂ) * I) :=
        (hB.2.1.contDiffAt (hΩ.mem_nhds hzs)).differentiableAt one_ne_zero
      have hwy_slice : HasDerivAt (fun r : ℝ ↦ w ((r : ℂ) * I)) (partialY w ((s : ℂ) * I)) s := by
        have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * I) I s := by
          simpa using (ofRealCLM.hasDerivAt (x := s)).mul_const I
        simpa only [Function.comp_def, partialY_apply] using hwd.hasFDerivAt.comp_hasDerivAt s hγ
      have hth_slice : HasDerivAt (fun r : ℝ ↦ Real.tanh (w ((r : ℂ) * I) / 2))
          ((1 - Real.tanh (w ((s : ℂ) * I) / 2) ^ 2) / 2 * partialY w ((s : ℂ) * I)) s := by
        have h1 : HasDerivAt ((fun t : ℝ ↦ Real.tanh (t / 2)) ∘ fun r : ℝ ↦ w ((r : ℂ) * I))
            ((1 - Real.tanh (w ((s : ℂ) * I) / 2) ^ 2) / 2 * partialY w ((s : ℂ) * I)) s :=
          (hasDerivAt_tanh_half (w ((s : ℂ) * I))).comp s hwy_slice
        exact h1
      have htan_slice : HasDerivAt (fun r : ℝ ↦ Real.tan (Y r))
          (Real.cos (θ ((s : ℂ) * I)) / Real.cos (Y s) ^ 2) s :=
        ((Real.hasDerivAt_tan (hsafe s hs).1).comp s (hY_der s hsIy)).congr_deriv (by ring)
      have hden_ne : 1 - Real.tanh (w ((s : ℂ) * I) / 2) * Real.tan (Y s) ≠ 0 :=
        fun h0 ↦ (hsafe s hs).2 (by linarith)
      have hb2 := (hB.2.2.2 _ hzs).2
      rw [hθx0 s hsIy, add_zero, cosh_eq_one_add_tanh_half_div] at hb2
      have hcosY : Real.cos (Y s) ≠ 0 := (hsafe s hs).1
      have htan_sq : (Real.cos (Y s) ^ 2)⁻¹ = 1 + Real.tan (Y s) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcosY]; linarith [Real.sin_sq_add_cos_sq (Y s)]
      have hth_eq : (1 - Real.tanh (w ((s : ℂ) * I) / 2) ^ 2) / 2 * partialY w ((s : ℂ) * I) =
          -(1 + Real.tanh (w ((s : ℂ) * I) / 2) ^ 2) * Real.cos (θ ((s : ℂ) * I)) := by
        rw [hb2]; field_simp [(one_sub_tanh_sq_pos _).ne']; ring
      have htan_eq : Real.cos (θ ((s : ℂ) * I)) / Real.cos (Y s) ^ 2 =
          (1 + Real.tan (Y s) ^ 2) * Real.cos (θ ((s : ℂ) * I)) := by
        rw [div_eq_mul_inv, htan_sq]; ring
      exact ((hth_slice.fun_add htan_slice).fun_div
        ((hasDerivAt_const s 1).fun_sub (hth_slice.fun_mul htan_slice)) hden_ne).congr_deriv
        (by rw [hth_eq, htan_eq]; field_simp [hden_ne]; ring)
    have hQy_eq : Qy y = Qy 0 := const_of_hasDerivAt_zero_uIcc hQy_deriv
    have hQy0 : Qy 0 = 0 := by simp [Qy, Y, hw0]
    rw [hQy0] at hQy_eq
    have hden_y : 1 - Real.tanh (w ((y : ℂ) * I) / 2) * Real.tan (Y y) ≠ 0 :=
      fun h0 ↦ (hsafe y right_mem_uIcc).2 (by linarith)
    linarith [(div_eq_zero_iff.mp hQy_eq).resolve_right hden_y]
  refine ⟨hbdry, fun z hz hcosY hbdry_y hsafeX hden_sharp ↦ ?_⟩
  have hsubX : [[(0 : ℝ), z.re]] ⊆ Ix := uIcc_zero_subset_of_convex hIx_conv hx0 hz.1
  have hθy_eq : ∀ t ∈ Ix,
      partialY θ ((t : ℂ) + (z.im : ℂ) * I) =
        -K z.im * Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)) := fun t ht ↦ by
    simpa [θ, K] using
      partialY_two_mul_arctan_div hIx hIy hF hH hH_ne (mk_mem_openComplexRect_iff.mpr ⟨ht, hz.2⟩)
  set sqK : ℝ := Real.sqrt (K z.im ^ 2 + 4)
  have hsqK_pos : 0 < sqK := Real.sqrt_pos.mpr (by positivity)
  have hsqK_sq : sqK ^ 2 = K z.im ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hX_der : ∀ t ∈ Ix,
      HasDerivAt (fun r : ℝ ↦ X r z.im) (Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I))) t :=
    fun t ht ↦ integral_hasDerivAt_of_convex hIx hIx_conv hx0
      (Real.continuous_sin.comp_continuousOn
        (hθ_cont.comp (continuous_ofReal.add continuous_const).continuousOn
          (fun r hr ↦ mk_mem_openComplexRect_iff.mpr ⟨hr, hz.2⟩))) ht
  have hth_slice_all : ∀ t ∈ Ix,
      HasDerivAt (fun r : ℝ ↦ Real.tanh (w ((r : ℂ) + (z.im : ℂ) * I) / 2))
        ((1 - Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) ^ 2) / 2 *
          partialX w ((t : ℂ) + (z.im : ℂ) * I)) t := by
    intro t ht
    have hzt : (t : ℂ) + (z.im : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨ht, hz.2⟩
    have hwd : DifferentiableAt ℝ w ((t : ℂ) + (z.im : ℂ) * I) :=
      (hB.2.1.contDiffAt (hΩ.mem_nhds hzt)).differentiableAt one_ne_zero
    have hwx_slice : HasDerivAt (fun r : ℝ ↦ w ((r : ℂ) + (z.im : ℂ) * I))
        (partialX w ((t : ℂ) + (z.im : ℂ) * I)) t := by
      have hγ : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (z.im : ℂ) * I) 1 t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).add_const ((z.im : ℂ) * I)
      simpa only [Function.comp_def, partialX_apply] using hwd.hasFDerivAt.comp_hasDerivAt t hγ
    exact (hasDerivAt_tanh_half (w ((t : ℂ) + (z.im : ℂ) * I))).comp t hwx_slice
  by_cases hK0 : K z.im = 0
  · let fexp : ℝ → ℝ := fun t ↦
      Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) * Real.exp (2 * X t z.im)
    have hfexp_der : ∀ t ∈ [[(0 : ℝ), z.re]], HasDerivAt fexp 0 t := by
      intro t ht
      have htIx : t ∈ Ix := hsubX ht
      have hzt : (t : ℂ) + (z.im : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨htIx, hz.2⟩
      have hb1 := (hB.2.2.2 _ hzt).1
      change partialX w ((t : ℂ) + (z.im : ℂ) * I) - partialY θ ((t : ℂ) + (z.im : ℂ) * I) =
        -2 * Real.sinh (w ((t : ℂ) + (z.im : ℂ) * I)) *
          Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)) at hb1
      rw [hθy_eq t htIx, hK0, neg_zero, zero_mul, sub_zero, sinh_eq_two_mul_tanh_half_div] at hb1
      have h1 : 1 - Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) ^ 2 ≠ 0 :=
        (one_sub_tanh_sq_pos _).ne'
      have hth_der : HasDerivAt (fun r : ℝ ↦ Real.tanh (w ((r : ℂ) + (z.im : ℂ) * I) / 2))
          (-2 * Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) *
            Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I))) t :=
        (hth_slice_all t htIx).congr_deriv (by rw [hb1]; field_simp [h1])
      have hexp_der : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * X r z.im))
          (Real.exp (2 * X t z.im) * (2 * Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)))) t :=
        ((hX_der t htIx).const_mul 2).exp
      exact (hth_der.mul hexp_der).congr_deriv (by ring)
    have hfexp_eq : fexp z.re = fexp 0 := const_of_hasDerivAt_zero_uIcc hfexp_der
    dsimp only [fexp] at hfexp_eq
    have hz_re_im : ((z.re : ℂ) + (z.im : ℂ) * I) = z := re_add_im z
    have hX0 : X 0 z.im = 0 := by simp [X]
    rw [hz_re_im, ofReal_zero, zero_add, hbdry_y, hX0, mul_zero, Real.exp_zero, mul_one] at hfexp_eq
    have hsqK2 : sqK = 2 := by
      dsimp only [sqK]
      rw [hK0, zero_pow two_ne_zero, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq two_pos.le]
    have hexp_tanh : (1 - Real.tanh (X z.re z.im)) / (1 + Real.tanh (X z.re z.im)) =
        Real.exp (-2 * X z.re z.im) := by
      have hpos : 0 < Real.exp (X z.re z.im) + Real.exp (-X z.re z.im) := by positivity
      have hexp_sq : Real.exp (X z.re z.im) * Real.exp (-(X z.re z.im * 2)) =
          Real.exp (-X z.re z.im) := by rw [← Real.exp_add]; congr 1; ring
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp [hpos.ne']
      linear_combination -2 * hexp_sq
    have h1p_pos : 0 < 1 + Real.tanh (X z.re z.im) := by
      have hlt : Real.tanh (X z.re z.im) ^ 2 < 1 := by
        linarith [one_sub_tanh_sq_pos (X z.re z.im)]
      nlinarith
    have h1p : 1 + Real.tanh (X z.re z.im) ≠ 0 := h1p_pos.ne'
    have h2p : 2 + 2 * Real.tanh (X z.re z.im) ≠ 0 := by linarith
    dsimp only [sinhGordonProductTanhHalfSharp]
    change _ = (-sqK * Real.tan (Y z.im) +
        (-K z.im + 2 * Real.tan (Y z.im)) * Real.tanh (sqK / 2 * X z.re z.im)) /
      (sqK + (2 + K z.im * Real.tan (Y z.im)) * Real.tanh (sqK / 2 * X z.re z.im))
    rw [hK0, hsqK2]
    have hfac : (-2 * Real.tan (Y z.im) +
          (-0 + 2 * Real.tan (Y z.im)) * Real.tanh ((2 : ℝ) / 2 * X z.re z.im)) /
        (2 + (2 + 0 * Real.tan (Y z.im)) * Real.tanh ((2 : ℝ) / 2 * X z.re z.im)) =
        -Real.tan (Y z.im) *
          ((1 - Real.tanh (X z.re z.im)) / (1 + Real.tanh (X z.re z.im))) := by
      simp only [neg_zero, zero_add, zero_mul, add_zero]
      rw [div_self (two_ne_zero' ℝ), one_mul]
      field_simp [h1p, h2p]; ring
    rw [hfac, hexp_tanh, ← hfexp_eq, mul_assoc, ← Real.exp_add]
    simp
  · let S : ℝ → ℝ := fun t ↦
      (-K z.im * Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) + 2) / sqK
    let U : ℝ → ℝ := fun t ↦ Real.tanh ((sqK / 2) * X t z.im)
    let Qx : ℝ → ℝ := fun t ↦ (S t - U t) / (1 - S t * U t)
    have hQx_deriv : ∀ t ∈ [[(0 : ℝ), z.re]], HasDerivAt Qx 0 t := by
      intro t ht
      have htIx : t ∈ Ix := hsubX ht
      have hzt : (t : ℂ) + (z.im : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨htIx, hz.2⟩
      have hth_slice := hth_slice_all t htIx
      have hS_slice : HasDerivAt S
          ((-K z.im) * ((1 - Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) ^ 2) / 2 *
            partialX w ((t : ℂ) + (z.im : ℂ) * I)) / sqK) t :=
        ((hth_slice.const_mul (-K z.im)).add_const 2).div_const sqK
      have hU_slice : HasDerivAt U
          ((1 - U t ^ 2) * ((sqK / 2) * Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)))) t := by
        have h1 : HasDerivAt (Real.tanh ∘ fun r : ℝ ↦ (sqK / 2) * X r z.im)
            ((1 - U t ^ 2) * ((sqK / 2) * Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)))) t :=
          (hasDerivAt_tanh_real ((sqK / 2) * X t z.im)).comp t
            ((hX_der t htIx).const_mul (sqK / 2))
        exact h1
      have hb1 := (hB.2.2.2 _ hzt).1
      change partialX w ((t : ℂ) + (z.im : ℂ) * I) - partialY θ ((t : ℂ) + (z.im : ℂ) * I) =
        -2 * Real.sinh (w ((t : ℂ) + (z.im : ℂ) * I)) *
          Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)) at hb1
      rw [hθy_eq t htIx, sinh_eq_two_mul_tanh_half_div] at hb1
      set th := Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2)
      have hS_ode : (-K z.im) * ((1 - th ^ 2) / 2 * partialX w ((t : ℂ) + (z.im : ℂ) * I)) / sqK =
          (sqK / 2) * Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)) * (1 - S t ^ 2) := by
        have hwx : partialX w ((t : ℂ) + (z.im : ℂ) * I) =
            (-K z.im - 4 * th / (1 - th ^ 2)) * Real.sin (θ ((t : ℂ) + (z.im : ℂ) * I)) := by
          linear_combination hb1
        rw [hwx]
        have h1 : 1 - th ^ 2 ≠ 0 := (one_sub_tanh_sq_pos _).ne'
        dsimp only [S]
        rw [show Real.tanh (w ((t : ℂ) + (z.im : ℂ) * I) / 2) = th from rfl]
        field_simp [hsqK_pos.ne', h1]
        ring_nf; simp only [hsqK_sq]; ring
      have hden_ne : 1 - S t * U t ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (by simpa only [S, U] using hsafeX t ht))
      have hd := (hS_slice.fun_sub hU_slice).fun_div
        ((hasDerivAt_const t 1).fun_sub (hS_slice.fun_mul hU_slice)) hden_ne
      exact hd.congr_deriv (by rw [hS_ode]; field_simp [hden_ne]; ring)
    have hQx_eq : Qx z.re = Qx 0 := const_of_hasDerivAt_zero_uIcc hQx_deriv
    have hU0 : U 0 = 0 := by simp [U, X]
    have hS0 : S 0 = (K z.im * Real.tan (Y z.im) + 2) / sqK := by
      dsimp only [S]
      simp only [ofReal_zero, zero_add]
      rw [hbdry_y]; ring
    have hQx0 : Qx 0 = S 0 := by simp [Qx, hU0]
    rw [hQx0, hS0] at hQx_eq
    have hden_z : 1 - S z.re * U z.re ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (by simpa only [S, U] using hsafeX z.re right_mem_uIcc))
    have hcross := (div_eq_iff hden_z).mp hQx_eq
    have hz_re_im : ((z.re : ℂ) + (z.im : ℂ) * I) = z := re_add_im z
    dsimp only [S, U] at hcross
    rw [hz_re_im] at hcross
    have hden_sharp' : sqK + (2 + K z.im * Real.tan (Y z.im)) *
        Real.tanh (sqK / 2 * X z.re z.im) ≠ 0 := hden_sharp
    dsimp only [sinhGordonProductTanhHalfSharp]
    change Real.tanh (w z / 2) =
      (-sqK * Real.tan (Y z.im) + (-K z.im + 2 * Real.tan (Y z.im)) *
        Real.tanh (sqK / 2 * X z.re z.im)) /
      (sqK + (2 + K z.im * Real.tan (Y z.im)) * Real.tanh (sqK / 2 * X z.re z.im))
    field_simp [hsqK_pos.ne'] at hcross
    rw [show sqK * X z.re z.im / 2 = sqK / 2 * X z.re z.im by ring] at hcross
    rw [eq_div_iff hden_sharp']
    have h_alg : K z.im * (Real.tanh (w z / 2) *
        (sqK + (2 + K z.im * Real.tan (Y z.im)) * Real.tanh (sqK / 2 * X z.re z.im)) -
        (-sqK * Real.tan (Y z.im) + (-K z.im + 2 * Real.tan (Y z.im)) *
          Real.tanh (sqK / 2 * X z.re z.im))) = 0 := by
      dsimp only [K] at hcross hsqK_sq ⊢
      rw [div_eq_mul_inv, mul_pow] at hsqK_sq
      linear_combination -hcross - Real.tanh (sqK / 2 * X z.re z.im) * hsqK_sq
    linarith [(mul_eq_zero.mp h_alg).resolve_left hK0]

private lemma sinhGordonProductTanhHalfSharp_den_ne_zero {Ix : Set ℝ} (hIx_conv : Convex ℝ Ix)
    (hx0 : (0 : ℝ) ∈ Ix) {K Y : ℝ} {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ Ix) (hφ0 : φ 0 = 0)
    (hT_lt : ∀ x ∈ Ix, |sinhGordonProductTanhHalfSharp K Y (φ x)| < 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ix) :
    Real.sqrt (K ^ 2 + 4) +
      (2 + K * Real.tan Y) * Real.tanh ((Real.sqrt (K ^ 2 + 4) / 2) * φ x₀) ≠ 0 := by
  intro hden0
  set sqK : ℝ := Real.sqrt (K ^ 2 + 4)
  set α : ℝ := Real.tan Y
  have hsqK_pos : 0 < sqK := Real.sqrt_pos.mpr (by positivity)
  have hsqK_sq : sqK ^ 2 = K ^ 2 + 4 := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun t ↦
    sqK + (2 + K * α) * Real.tanh ((sqK / 2) * φ (t * x₀))
  let f : ℝ → ℝ := fun t ↦
    -sqK * α + (-K + 2 * α) * Real.tanh ((sqK / 2) * φ (t * x₀))
  have hmaps : MapsTo (fun t : ℝ ↦ t * x₀) (Icc (0 : ℝ) 1) Ix := fun t ht ↦ by
    have hcomb : (1 - t) • (0 : ℝ) + t • x₀ ∈ Ix :=
      hIx_conv hx0 hx₀ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa only [smul_eq_mul, mul_zero, zero_add] using hcomb
  have hφγ : ContinuousOn (fun t : ℝ ↦ φ (t * x₀)) (Icc (0 : ℝ) 1) :=
    hφ_cont.comp (continuous_id.mul continuous_const).continuousOn hmaps
  have htanhγ : ContinuousOn (fun t : ℝ ↦ Real.tanh ((sqK / 2) * φ (t * x₀))) (Icc (0 : ℝ) 1) :=
    (contDiff_tanh_real (n := 1)).continuous.comp_continuousOn (continuousOn_const.mul hφγ)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul htanhγ)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul htanhγ)
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ g ⁻¹' {0}
  have hS_closed : IsClosed S :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [g, sqK, α] using hden0⟩
  let t₀ : ℝ := sInf S
  have ht₀ : t₀ ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hg0 : g 0 = sqK := by simp [g, hφ0]
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀.1.1 with h0 | hpos
    · exfalso; have h := ht₀.2; rw [← h0, mem_preimage, mem_singleton_iff, hg0] at h
      exact hsqK_pos.ne' h
    · exact hpos
  have hf_ne : f t₀ ≠ 0 := by
    have hg_t₀ : g t₀ = 0 := ht₀.2
    set τ : ℝ := Real.tanh ((sqK / 2) * φ (t₀ * x₀))
    have hτ_sq : τ ^ 2 < 1 := by linarith [one_sub_tanh_sq_pos ((sqK / 2) * φ (t₀ * x₀))]
    have hg_eq : (2 + K * α) * τ = -sqK := by dsimp [g, τ] at hg_t₀; linarith
    have hsq_gt : sqK ^ 2 < (2 + K * α) ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : (2 + K * α) ^ 2 * τ ^ 2 ≤ sqK ^ 2 * τ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg τ)
      have h2 : (2 + K * α) ^ 2 * τ ^ 2 = sqK ^ 2 := by rw [← mul_pow, hg_eq, neg_sq]
      nlinarith [sq_pos_of_pos hsqK_pos]
    have hdet : K * α ^ 2 + 4 * α - K ≠ 0 := by
      intro h0
      have hid : (2 + K * α) ^ 2 - sqK ^ 2 = K * (K * α ^ 2 + 4 * α - K) := by
        rw [hsqK_sq]; ring
      rw [h0, mul_zero] at hid; linarith
    intro hf0
    have hcomb : (2 + K * α) * f t₀ - (-K + 2 * α) * g t₀ =
        -sqK * (K * α ^ 2 + 4 * α - K) := by
      dsimp only [f, g]; ring
    rw [hf0, hg_t₀, mul_zero, mul_zero, sub_zero] at hcomb
    exact absurd hcomb.symm (mul_ne_zero (neg_ne_zero.mpr hsqK_pos.ne') hdet)
  have hf_abs : 0 < |f t₀| := abs_pos.mpr hf_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    ((hf_cont.prodMk hg_cont).continuousWithinAt ht₀.1) (|f t₀| / 2) (half_pos hf_abs)
  let t : ℝ := t₀ - min (t₀ / 2) (δ / 2)
  have ht_lt : t < t₀ := sub_lt_self t₀ (lt_min (half_pos ht₀_pos) (half_pos hδ_pos))
  have ht_nonneg : 0 ≤ t := by linarith [min_le_left (t₀ / 2) (δ / 2)]
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_nonneg, le_trans ht_lt.le ht₀.1.2⟩
  have ht_dist : dist t t₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
    linarith [min_le_right (t₀ / 2) (δ / 2)]
  have hprod := hδ ht_mem ht_dist
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hprod
  have hgt_ne : g t ≠ 0 := fun hg0' ↦
    not_le_of_gt ht_lt (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩ ⟨ht_mem, hg0'⟩)
  have hgt_lt : |g t| < |f t₀| / 2 := by
    simpa only [show g t₀ = 0 from ht₀.2, sub_zero] using hprod.2
  have hft_gt : |f t₀| / 2 < |f t| := by
    have htri := abs_sub_abs_le_abs_sub (f t₀) (f t); rw [abs_sub_comm] at htri; linarith [hprod.1]
  have hratio : 1 < |f t / g t| := by rw [abs_div, one_lt_div (abs_pos.mpr hgt_ne)]; linarith
  have hlt : |f t / g t| < 1 := hT_lt (t * x₀) (hmaps ht_mem)
  linarith

private lemma contDiffOn_sinhGordonProductTanhHalfSharp {Ω : Set ℂ} {K Y : ℝ → ℝ}
    {X : ℝ → ℝ → ℝ} (hK : ContDiffOn ℝ 2 (fun z : ℂ ↦ K z.im) Ω)
    (hY : ContDiffOn ℝ 2 (fun z : ℂ ↦ Y z.im) Ω)
    (hX : ContDiffOn ℝ 2 (fun z : ℂ ↦ X z.re z.im) Ω)
    (hcosY : ∀ z ∈ Ω, Real.cos (Y z.im) ≠ 0)
    (hden : ∀ z ∈ Ω, Real.sqrt (K z.im ^ 2 + 4) +
      (2 + K z.im * Real.tan (Y z.im)) *
        Real.tanh ((Real.sqrt (K z.im ^ 2 + 4) / 2) * X z.re z.im) ≠ 0) :
    ContDiffOn ℝ 2
      (fun z : ℂ ↦ sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)) Ω := by
  have hsqK_z : ContDiffOn ℝ 2 (fun z : ℂ ↦ Real.sqrt (K z.im ^ 2 + 4)) Ω :=
    ((hK.pow 2).add contDiffOn_const).sqrt fun _ _ ↦ by positivity
  have htan_z : ContDiffOn ℝ 2 (fun z : ℂ ↦ Real.tan (Y z.im)) Ω := fun z hz ↦
    ((Real.contDiffAt_tan (n := 2)).mpr (hcosY z hz)).comp_contDiffWithinAt
      (f := fun ζ : ℂ ↦ Y ζ.im) z (hY z hz)
  have htanh_z : ContDiffOn ℝ 2
      (fun z : ℂ ↦ Real.tanh ((Real.sqrt (K z.im ^ 2 + 4) / 2) * X z.re z.im)) Ω :=
    contDiff_tanh_real.comp_contDiffOn ((hsqK_z.div_const 2).mul hX)
  exact ((hsqK_z.neg.mul htan_z).add ((hK.neg.add (contDiffOn_const.mul htan_z)).mul
    htanh_z)).fun_div (hsqK_z.add ((contDiffOn_const.add (hK.mul htan_z)).mul htanh_z)) hden

private lemma contDiffOn_log_one_add_div_one_sub {Ω : Set ℂ} {T : ℂ → ℝ}
    (hT : ContDiffOn ℝ 2 T Ω) (hT_lt : ∀ z ∈ Ω, |T z| < 1) :
    ContDiffOn ℝ 2 (fun z : ℂ ↦ Real.log ((1 + T z) / (1 - T z))) Ω := by
  intro z hz
  have hlt := abs_lt.mp (hT_lt z hz)
  have hdiv : ContDiffOn ℝ 2 (fun ζ : ℂ ↦ (1 + T ζ) / (1 - T ζ)) Ω :=
    (contDiffOn_const.add hT).fun_div (contDiffOn_const.sub hT) fun ζ hζ ↦ by
      have hlt' := abs_lt.mp (hT_lt ζ hζ); linarith
  exact (Real.contDiffAt_log.mpr (div_pos (by linarith) (by linarith)).ne').comp_contDiffWithinAt
    z (hdiv z hz)

/-- **Sharp Bäcklund verification in Proposition 5 (Section 4, Eq. `\label{sinh-Godron1}`)**:
when `θ(x, y) = 2 * Real.arctan (F x / H y)` solves `IsSineGordonSolOn 2 (openComplexRect Ix Iy) θ`
with `F'(0) = 0`, `H ≠ 0`, and `|T| < 1` on `openComplexRect Ix Iy`, the function
`w(x, y) = Real.log ((1 + T) / (1 - T))` with `T = sinhGordonProductTanhHalfSharp K Y X`
forms a genuine `C²` Bäcklund pair `(w, θ)` satisfying `w(0, 0) = 0` and
`tanh(w(0, y) / 2) = -tan(Y(y))`. -/
theorem isSinhSineBacklundPairOn_product_ansatz_sharp {Ix Iy : Set ℝ} (hIx : IsOpen Ix)
    (hIy : IsOpen Iy) (hIx_conv : Convex ℝ Ix) (hIy_conv : Convex ℝ Iy)
    (hx0 : (0 : ℝ) ∈ Ix) (hy0 : (0 : ℝ) ∈ Iy)
    {F H : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F Ix) (hH : ContDiffOn ℝ 3 H Iy)
    (hH_ne : ∀ y ∈ Iy, H y ≠ 0) (hF'0 : deriv F 0 = 0)
    (hθ : IsSineGordonSolOn 2 (openComplexRect Ix Iy)
      (fun z : ℂ ↦ 2 * Real.arctan (F z.re / H z.im)))
    (hcosY : ∀ y ∈ Iy, Real.cos (∫ s in (0 : ℝ)..y,
      Real.cos (2 * Real.arctan (F 0 / H s))) ≠ 0)
    (hT_lt : ∀ z ∈ openComplexRect Ix Iy,
      let K : ℝ → ℝ := fun y ↦ deriv H y / H y
      let Y : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Real.cos (2 * Real.arctan (F 0 / H s))
      let X : ℝ → ℝ → ℝ := fun x y ↦
        ∫ t in (0 : ℝ)..x, Real.sin (2 * Real.arctan (F t / H y))
      |sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)| < 1) :
    let θ : ℂ → ℝ := fun z ↦ 2 * Real.arctan (F z.re / H z.im)
    let K : ℝ → ℝ := fun y ↦ deriv H y / H y
    let Y : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Real.cos (θ ((s : ℂ) * I))
    let X : ℝ → ℝ → ℝ := fun x y ↦ ∫ t in (0 : ℝ)..x, Real.sin (θ ((t : ℂ) + (y : ℂ) * I))
    let w : ℂ → ℝ := fun z ↦
      Real.log ((1 + sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)) /
        (1 - sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)))
    w 0 = 0 ∧
    (∀ y ∈ Iy, Real.tanh (w ((y : ℂ) * I) / 2) = -Real.tan (Y y)) ∧
    IsSinhSineBacklundPairOn (openComplexRect Ix Iy) w θ := by
  intro θ K Y X w
  have hcosY' : ∀ y ∈ Iy, Real.cos (Y y) ≠ 0 := fun y hy ↦ by
    dsimp only [Y, θ]; simpa using hcosY y hy
  have hT_lt' : ∀ z ∈ openComplexRect Ix Iy,
      |sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)| < 1 := fun z hz ↦ by
    dsimp only [K, Y, X, θ]; simpa using hT_lt z hz
  set Ω := openComplexRect Ix Iy
  have hΩ : IsOpen Ω := isOpen_openComplexRect hIx hIy
  have hθ_cd : ContDiffOn ℝ 2 θ Ω := hθ.2.1
  have hθ_cont : ContinuousOn θ Ω := hθ_cd.continuousOn
  have hX0 : ∀ y : ℝ, X 0 y = 0 := fun y ↦ by simp [X]
  have hY0 : Y 0 = 0 := by simp [Y]
  have hT_eq : ∀ z ∈ Ω, Real.tanh (w z / 2) =
      sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im) := by
    intro z hz
    have hlt := abs_lt.mp (hT_lt' z hz)
    exact tanh_half_eq_of_log_one_add_div_one_sub hlt.1 hlt.2
  have hw0 : w 0 = 0 := by simp [w, sinhGordonProductTanhHalfSharp, hX0, hY0]
  have hbdry : ∀ y ∈ Iy, Real.tanh (w ((y : ℂ) * I) / 2) = -Real.tan (Y y) := by
    intro y hy
    have hz : (y : ℂ) * I ∈ Ω := by simpa [Ω] using ⟨hx0, hy⟩
    have hsq : Real.sqrt (K y ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hT_eq _ hz]
    simp only [sinhGordonProductTanhHalfSharp, hX0, mul_zero, Real.tanh_zero, add_zero,
      mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_re, sub_self]
    field_simp [hsq]
  refine ⟨hw0, hbdry, ?_⟩
  have hH'_cd : ContDiffOn ℝ 2 (deriv H) Iy :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hIy (n := (2 : WithTop ℕ∞))).mp hH).2.2
  have hK_cd : ContDiffOn ℝ 2 K Iy := hH'_cd.div (hH.of_le (by norm_num)) hH_ne
  have hY_der : ∀ y ∈ Iy, HasDerivAt Y (Real.cos (θ ((y : ℂ) * I))) y := fun y hy ↦
    integral_hasDerivAt_of_convex hIy hIy_conv hy0 (Real.continuous_cos.comp_continuousOn
      (hθ_cont.comp (continuous_ofReal.mul continuous_const).continuousOn
        fun _ hs ↦ by simpa [Ω] using ⟨hx0, hs⟩)) hy
  have hY_cd : ContDiffOn ℝ 2 Y Iy := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hIy (n := (1 : WithTop ℕ∞))).mpr
      ⟨fun y hy ↦ (hY_der y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
    have h1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.cos (θ ((s : ℂ) * I))) Iy :=
      Real.contDiff_cos.comp_contDiffOn
        ((hθ_cd.of_le one_le_two).comp (ofRealCLM.contDiff.contDiffOn.mul contDiffOn_const)
          (fun _ hs ↦ by simpa [Ω] using ⟨hx0, hs⟩))
    exact h1.congr fun y hy ↦ (hY_der y hy).deriv
  have hX_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2) (Ix ×ˢ Iy) := by
    let g : ℝ → ℝ → ℝ := fun y t ↦ Real.sin (θ ((t : ℂ) + (y : ℂ) * I))
    have hg_cd : ContDiffOn ℝ 2 g.uncurry (Iy ×ˢ Ix) := by
      have hmap : MapsTo (fun q : ℝ × ℝ ↦ (q.2 : ℂ) + (q.1 : ℂ) * I) (Iy ×ˢ Ix) Ω :=
        fun q hq ↦ mk_mem_openComplexRect_iff.mpr ⟨hq.2, hq.1⟩
      have hlin : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) + (q.1 : ℂ) * I) :=
        (ofRealCLM.contDiff.comp contDiff_snd).add
          ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
      exact Real.contDiff_sin.comp_contDiffOn (hθ_cd.comp hlin.contDiffOn hmap)
    have heq : (fun p : ℝ × ℝ ↦ X p.1 p.2) =
        fun p : ℝ × ℝ ↦ p.1 * ∫ u in (0 : ℝ)..1, g p.2 (u * p.1) := by
      ext p; dsimp only [X, g]
      have h := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := g p.2) p.1
      simpa only [zero_mul, one_mul, smul_eq_mul] using h.symm
    rw [heq]
    have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.2 * q.1.1))
        ((Ix ×ˢ Iy) ×ˢ [[(0 : ℝ), 1]]) (Iy ×ˢ Ix) := by
      rintro ⟨⟨x, y⟩, u⟩ ⟨⟨hx, hy⟩, hu⟩
      rw [uIcc_of_le zero_le_one] at hu
      refine ⟨hy, ?_⟩
      have hcomb : (1 - u) • (0 : ℝ) + u • x ∈ Ix :=
        hIx_conv hx0 hx (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
      simpa only [smul_eq_mul, mul_zero, zero_add] using hcomb
    have hinner : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.2 * q.1.1)) :=
      (contDiff_snd.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_fst.comp contDiff_fst))
    exact contDiffOn_fst.mul ((hg_cd.comp hinner.contDiffOn hmaps).parametric_intervalIntegral
      (hIx.prod hIy))
  have hX_comp_cd : ContDiffOn ℝ 2 (fun z : ℂ ↦ X z.re z.im) Ω :=
    hX_cd.comp (reCLM.contDiff.prodMk imCLM.contDiff).contDiffOn fun _ hz ↦ hz
  have hden_sharp : ∀ z ∈ Ω, Real.sqrt (K z.im ^ 2 + 4) +
      (2 + K z.im * Real.tan (Y z.im)) *
        Real.tanh ((Real.sqrt (K z.im ^ 2 + 4) / 2) * X z.re z.im) ≠ 0 := by
    intro z hz
    have hX_cont : ContinuousOn (fun x : ℝ ↦ X x z.im) Ix :=
      hX_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hx ↦ ⟨hx, hz.2⟩
    refine sinhGordonProductTanhHalfSharp_den_ne_zero hIx_conv hx0 hX_cont (hX0 z.im)
      (fun x hx ↦ ?_) hz.1
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] using
      hT_lt' ((x : ℂ) + (z.im : ℂ) * I) (mk_mem_openComplexRect_iff.mpr ⟨hx, hz.2⟩)
  have hT_cd : ContDiffOn ℝ 2
      (fun z : ℂ ↦ sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)) Ω :=
    contDiffOn_sinhGordonProductTanhHalfSharp
      (hK_cd.comp imCLM.contDiff.contDiffOn fun _ hz ↦ hz.2)
      (hY_cd.comp imCLM.contDiff.contDiffOn fun _ hz ↦ hz.2)
      hX_comp_cd (fun _ hz ↦ hcosY' _ hz.2) hden_sharp
  have hw_cd : ContDiffOn ℝ 2 w Ω :=
    contDiffOn_log_one_add_div_one_sub hT_cd hT_lt'
  have hθy_eq : ∀ z ∈ Ω, partialY θ z = -K z.im * Real.sin (θ z) := fun _ hz ↦
    partialY_two_mul_arctan_div hIx hIy (hF.of_le one_le_two) (hH.of_le (by norm_num)) hH_ne hz
  have hback1 : ∀ z ∈ Ω, partialX w z - partialY θ z = -2 * Real.sinh (w z) * Real.sin (θ z) := by
    intro z hz
    have hwx_slice : HasDerivAt (fun x : ℝ ↦ w ((x : ℂ) + (z.im : ℂ) * I))
        (partialX w ((z.re : ℂ) + (z.im : ℂ) * I)) z.re := by
      have hγ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) 1 z.re := by
        simpa using (ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * I)
      have hwd' : DifferentiableAt ℝ w ((z.re : ℂ) + (z.im : ℂ) * I) := by
        rw [re_add_im]; exact (hw_cd.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero
      simpa only [Function.comp_def, partialX_apply] using hwd'.hasFDerivAt.comp_hasDerivAt z.re hγ
    have hth_der : HasDerivAt (fun x : ℝ ↦ Real.tanh (w ((x : ℂ) + (z.im : ℂ) * I) / 2))
        ((1 - Real.tanh (w z / 2) ^ 2) / 2 * partialX w z) z.re := by
      have h1 : HasDerivAt ((fun t : ℝ ↦ Real.tanh (t / 2)) ∘
            fun x : ℝ ↦ w ((x : ℂ) + (z.im : ℂ) * I))
          ((1 - Real.tanh (w ((z.re : ℂ) + (z.im : ℂ) * I) / 2) ^ 2) / 2 *
            partialX w ((z.re : ℂ) + (z.im : ℂ) * I)) z.re :=
        (hasDerivAt_tanh_half (w ((z.re : ℂ) + (z.im : ℂ) * I))).comp z.re hwx_slice
      rwa [re_add_im] at h1
    have hev : (fun x : ℝ ↦ Real.tanh (w ((x : ℂ) + (z.im : ℂ) * I) / 2)) =ᶠ[𝓝 z.re]
        fun x : ℝ ↦ sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X x z.im) := by
      filter_upwards [hIx.mem_nhds hz.1] with x hx
      rw [hT_eq _ (mk_mem_openComplexRect_iff.mpr ⟨hx, hz.2⟩)]; simp
    have hX_slice : HasDerivAt (fun x : ℝ ↦ X x z.im) (Real.sin (θ z)) z.re := by
      have hd := integral_hasDerivAt_of_convex hIx hIx_conv hx0
        (Real.continuous_sin.comp_continuousOn
          (hθ_cont.comp (continuous_ofReal.add continuous_const).continuousOn
            (fun _ ht ↦ mk_mem_openComplexRect_iff.mpr ⟨ht, hz.2⟩))) hz.1
      change HasDerivAt (fun x : ℝ ↦ X x z.im) (Real.sin (θ ((z.re : ℂ) + (z.im : ℂ) * I))) z.re
        at hd
      rwa [re_add_im] at hd
    set sqK := Real.sqrt (K z.im ^ 2 + 4)
    have hsqK_sq : sqK ^ 2 = K z.im ^ 2 + 4 := Real.sq_sqrt (by positivity)
    set α := Real.tan (Y z.im)
    set τ := Real.tanh ((sqK / 2) * X z.re z.im)
    have hτ_der : HasDerivAt (fun x : ℝ ↦ Real.tanh ((sqK / 2) * X x z.im))
        ((1 - τ ^ 2) * ((sqK / 2) * Real.sin (θ z))) z.re := by
      change HasDerivAt (Real.tanh ∘ fun x : ℝ ↦ (sqK / 2) * X x z.im) _ z.re
      exact (hasDerivAt_tanh_real ((sqK / 2) * X z.re z.im)).comp z.re
        (hX_slice.const_mul (sqK / 2))
    set N := -sqK * α + (-K z.im + 2 * α) * τ
    set D := sqK + (2 + K z.im * α) * τ
    have hden_ne : D ≠ 0 := hden_sharp z hz
    have hrhs_der :=
      (((hasDerivAt_const z.re (-sqK * α)).fun_add (hτ_der.const_mul (-K z.im + 2 * α))).fun_div
        ((hasDerivAt_const z.re sqK).fun_add (hτ_der.const_mul (2 + K z.im * α))) hden_ne)
    have hderiv_eq := (hth_der.congr_of_eventuallyEq hev.symm).unique hrhs_der
    rw [hθy_eq z hz, sinh_eq_two_mul_tanh_half_div, hT_eq z hz]
    rw [hT_eq z hz] at hderiv_eq
    have hderiv_eq' : (1 - (N / D) ^ 2) / 2 * partialX w z =
        (((-K z.im + 2 * α) * ((1 - τ ^ 2) * ((sqK / 2) * Real.sin (θ z))) * D -
          N * ((2 + K z.im * α) * ((1 - τ ^ 2) * ((sqK / 2) * Real.sin (θ z))))) / D ^ 2) := by
      simpa only [sinhGordonProductTanhHalfSharp, zero_add] using hderiv_eq
    have hlt := abs_lt.mp (by simpa only [sinhGordonProductTanhHalfSharp] using hT_lt' z hz)
    have h1T : 1 - (N / D) ^ 2 ≠ 0 := by nlinarith
    have hD2N2_ne : D ^ 2 - N ^ 2 ≠ 0 := fun h0 ↦
      h1T (by rw [div_pow, one_sub_div (pow_ne_zero 2 hden_ne), h0, zero_div])
    have h1T_eq : 1 - (N / D) ^ 2 = (D ^ 2 - N ^ 2) / D ^ 2 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 hden_ne)]
    have hwx_val : partialX w z * (D ^ 2 - N ^ 2) =
        2 * ((-K z.im + 2 * α) * ((1 - τ ^ 2) * ((sqK / 2) * Real.sin (θ z))) * D -
          N * ((2 + K z.im * α) * ((1 - τ ^ 2) * ((sqK / 2) * Real.sin (θ z))))) := by
      rw [h1T_eq] at hderiv_eq'
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
      have hmul := congrArg (fun t ↦ 2 * D ^ 2 * t) hderiv_eq'
      field_simp [hD2] at hmul; linarith
    change partialX w z - -K z.im * Real.sin (θ z) =
      -2 * (2 * (N / D) / (1 - (N / D) ^ 2)) * Real.sin (θ z)
    rw [h1T_eq]; field_simp [hden_ne, hD2N2_ne]
    rw [sub_mul, hwx_val]; dsimp only [N, D]
    ring_nf; simp only [hsqK_sq]; ring
  refine ⟨hΩ, hw_cd.of_le one_le_two, hθ_cd.of_le one_le_two, fun z hz ↦ ⟨hback1 z hz, ?_⟩⟩
  set B2 : ℂ → ℝ := fun ζ ↦ partialY w ζ + partialX θ ζ + 2 * Real.cosh (w ζ) * Real.cos (θ ζ)
  have hB2_cd : ContDiffOn ℝ 1 B2 Ω :=
    ((contDiffOn_partialY_of_isOpen hw_cd hΩ (by norm_num)).add
      (contDiffOn_partialX_of_isOpen hθ_cd hΩ (by norm_num))).add
      ((contDiffOn_const.mul (Real.contDiff_cosh.comp_contDiffOn (hw_cd.of_le one_le_two))).mul
        (Real.contDiff_cos.comp_contDiffOn (hθ_cd.of_le one_le_two)))
  have hB2_0 : B2 ((z.im : ℂ) * I) = 0 := by
    have hz0 : (z.im : ℂ) * I ∈ Ω := by simpa [Ω] using ⟨hx0, hz.2⟩
    have hθx0 : partialX θ ((z.im : ℂ) * I) = 0 :=
      partialX_two_mul_arctan_div_zero hIx hIy hx0 (hF.of_le one_le_two)
        (hH.of_le (by norm_num)) hH_ne hF'0 hz.2
    have hwd0 : DifferentiableAt ℝ w ((z.im : ℂ) * I) :=
      (hw_cd.contDiffAt (hΩ.mem_nhds hz0)).differentiableAt two_ne_zero
    have hwy_slice : HasDerivAt (fun y : ℝ ↦ w ((y : ℂ) * I))
        (partialY w ((z.im : ℂ) * I)) z.im := by
      have hγ : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * I) I z.im := by
        simpa using (ofRealCLM.hasDerivAt (x := z.im)).mul_const I
      simpa only [Function.comp_def, partialY_apply] using hwd0.hasFDerivAt.comp_hasDerivAt z.im hγ
    have hth_der : HasDerivAt (fun y : ℝ ↦ Real.tanh (w ((y : ℂ) * I) / 2))
        ((1 - Real.tanh (w ((z.im : ℂ) * I) / 2) ^ 2) / 2 * partialY w ((z.im : ℂ) * I)) z.im := by
      have h1 : HasDerivAt ((fun t : ℝ ↦ Real.tanh (t / 2)) ∘ fun y : ℝ ↦ w ((y : ℂ) * I))
          ((1 - Real.tanh (w ((z.im : ℂ) * I) / 2) ^ 2) / 2 *
            partialY w ((z.im : ℂ) * I)) z.im :=
        (hasDerivAt_tanh_half (w ((z.im : ℂ) * I))).comp z.im hwy_slice
      exact h1
    have hev : (fun y : ℝ ↦ Real.tanh (w ((y : ℂ) * I) / 2)) =ᶠ[𝓝 z.im]
        fun y : ℝ ↦ -Real.tan (Y y) :=
      Filter.eventuallyEq_of_mem (hIy.mem_nhds hz.2) hbdry
    have htan_der : HasDerivAt (fun y : ℝ ↦ -Real.tan (Y y))
        (-(Real.cos (θ ((z.im : ℂ) * I)) / Real.cos (Y z.im) ^ 2)) z.im :=
      ((Real.hasDerivAt_tan (hcosY' z.im hz.2)).comp z.im
        (hY_der z.im hz.2)).neg.congr_deriv (by ring)
    have hd_eq := (hth_der.congr_of_eventuallyEq hev.symm).unique htan_der
    dsimp only [B2]
    rw [hθx0, add_zero, cosh_eq_one_add_tanh_half_div, hbdry z.im hz.2]
    rw [hbdry z.im hz.2] at hd_eq
    have hcY : Real.cos (Y z.im) ≠ 0 := hcosY' z.im hz.2
    have htan_sq : (Real.cos (Y z.im) ^ 2)⁻¹ = 1 + Real.tan (Y z.im) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcY]; linarith [Real.sin_sq_add_cos_sq (Y z.im)]
    have h1tan : 1 - Real.tan (Y z.im) ^ 2 ≠ 0 := by
      intro h0
      have hlt := abs_lt.mp (hT_lt' _ hz0)
      rw [← hT_eq _ hz0, hbdry z.im hz.2] at hlt
      nlinarith
    rw [div_eq_mul_inv (Real.cos (θ ((z.im : ℂ) * I))), htan_sq] at hd_eq
    field_simp [h1tan] at hd_eq ⊢; linarith
  have hB2_ode : ∀ x ∈ Ix,
      partialX B2 ((x : ℂ) + (z.im : ℂ) * I) =
        (-2 * Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) *
          Real.sin (θ ((x : ℂ) + (z.im : ℂ) * I))) *
          B2 ((x : ℂ) + (z.im : ℂ) * I) := by
    intro x hx
    set ζ : ℂ := (x : ℂ) + (z.im : ℂ) * I
    have hζ : ζ ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hz.2⟩
    have hmem : Ω ∈ 𝓝 ζ := hΩ.mem_nhds hζ
    have hw2 : ContDiffAt ℝ 2 w ζ := hw_cd.contDiffAt hmem
    have hθ2 : ContDiffAt ℝ 2 θ ζ := hθ_cd.contDiffAt hmem
    have hwd : DifferentiableAt ℝ w ζ := hw2.differentiableAt two_ne_zero
    have hθd : DifferentiableAt ℝ θ ζ := hθ2.differentiableAt two_ne_zero
    have hwy_d : DifferentiableAt ℝ (partialY w) ζ :=
      (contDiffAt_partialY hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hθx_d : DifferentiableAt ℝ (partialX θ) ζ :=
      (contDiffAt_partialX hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hwx_d : DifferentiableAt ℝ (partialX w) ζ :=
      (contDiffAt_partialX hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hθy_d : DifferentiableAt ℝ (partialY θ) ζ :=
      (contDiffAt_partialY hθ2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev1 : (fun η ↦ partialX w η - partialY θ η) =ᶠ[𝓝 ζ]
        (fun η ↦ (-2 : ℝ) • (Real.sinh (w η) * Real.sin (θ η))) :=
      Filter.eventuallyEq_of_mem hmem fun η hη ↦ by
        simpa only [smul_eq_mul, mul_assoc] using hback1 η hη
    have hd1 := eventuallyEq_partialY hev1
    rw [partialY_sub hwx_d hθy_d, partialY_const_smul, smul_eq_mul,
      partialY_mul (f := fun η ↦ Real.sinh (w η)) (g := fun η ↦ Real.sin (θ η))
        (Real.differentiable_sinh.differentiableAt.comp ζ hwd)
        (Real.differentiable_sin.differentiableAt.comp ζ hθd),
      partialY_comp_real_scalar Real.differentiable_sinh.differentiableAt hwd,
      partialY_comp_real_scalar Real.differentiable_sin.differentiableAt hθd,
      Real.deriv_sinh, Real.deriv_sin] at hd1
    have hch_d : DifferentiableAt ℝ (fun η ↦ Real.cosh (w η)) ζ :=
      Real.differentiable_cosh.differentiableAt.comp ζ hwd
    have hcs_d : DifferentiableAt ℝ (fun η ↦ Real.cos (θ η)) ζ :=
      Real.differentiable_cos.differentiableAt.comp ζ hθd
    dsimp only [B2]
    rw [partialX_add (hwy_d.fun_add hθx_d)
        (((differentiableAt_const (2 : ℝ)).fun_mul hch_d).fun_mul hcs_d),
      partialX_add hwy_d hθx_d,
      partialX_mul ((differentiableAt_const (2 : ℝ)).fun_mul hch_d) hcs_d,
      partialX_mul (differentiableAt_const (2 : ℝ)) hch_d, partialX_const, zero_mul, zero_add,
      partialX_comp_real_scalar Real.differentiable_cosh.differentiableAt hwd,
      partialX_comp_real_scalar Real.differentiable_cos.differentiableAt hθd,
      Real.deriv_cosh, Real.deriv_cos]
    have hcomm := partialX_partialY_comm hw2
    have hlap := laplacian_eq_partialX_add_partialY hθ2
    have hsg : partialX (partialX θ) ζ + partialY (partialY θ) ζ =
        -4 * Real.sin (θ ζ) * Real.cos (θ ζ) := by
      have hs := hθ.2.2 ζ hζ
      change Δ θ ζ = -2 * Real.sin (2 * θ ζ) at hs
      rw [hlap, Real.sin_two_mul] at hs; linarith
    have hb1 := hback1 ζ hζ
    linear_combination hcomm + hd1 + hsg + 2 * Real.sinh (w ζ) * Real.cos (θ ζ) * hb1 +
      4 * Real.cos (θ ζ) * Real.sin (θ ζ) * Real.cosh_sq_sub_sinh_sq (w ζ)
  let φ : ℝ → ℝ := fun x ↦ B2 ((x : ℂ) + (z.im : ℂ) * I)
  let μ : ℝ → ℝ := fun x ↦
    -2 * Real.cosh (w ((x : ℂ) + (z.im : ℂ) * I)) * Real.sin (θ ((x : ℂ) + (z.im : ℂ) * I))
  have hφ_der : ∀ x ∈ Ix, HasDerivAt φ (μ x * φ x) x := by
    intro x hx
    have hζ : (x : ℂ) + (z.im : ℂ) * I ∈ Ω := mk_mem_openComplexRect_iff.mpr ⟨hx, hz.2⟩
    have hφd : DifferentiableAt ℝ B2 ((x : ℂ) + (z.im : ℂ) * I) :=
      (hB2_cd.contDiffAt (hΩ.mem_nhds hζ)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (z.im : ℂ) * I) 1 x := by
      simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((z.im : ℂ) * I)
    have h1 := hφd.hasFDerivAt.comp_hasDerivAt x hγ
    rwa [← partialX_apply, hB2_ode x hx] at h1
  let M : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, μ t
  have hM_der : ∀ x ∈ Ix, HasDerivAt M (μ x) x := fun x hx ↦
    integral_hasDerivAt_of_convex hIx hIx_conv hx0
      ((continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn
        (hw_cd.continuousOn.comp (continuous_ofReal.add continuous_const).continuousOn
          (fun _ ht ↦ mk_mem_openComplexRect_iff.mpr ⟨ht, hz.2⟩)))).mul
        (Real.continuous_sin.comp_continuousOn
          (hθ_cont.comp (continuous_ofReal.add continuous_const).continuousOn
            (fun _ ht ↦ mk_mem_openComplexRect_iff.mpr ⟨ht, hz.2⟩)))) hx
  have hprod_der : ∀ x ∈ [[(0 : ℝ), z.re]], HasDerivAt (fun t ↦ φ t * Real.exp (-M t)) 0 x := by
    intro x hx
    have hxIx : x ∈ Ix := uIcc_zero_subset_of_convex hIx_conv hx0 hz.1 hx
    exact ((hφ_der x hxIx).mul ((hM_der x hxIx).neg.exp)).congr_deriv (by ring)
  have hprod_eq : φ z.re * Real.exp (-M z.re) = φ 0 * Real.exp (-M 0) :=
    const_of_hasDerivAt_zero_uIcc hprod_der
  have hφ0 : φ 0 = 0 := by simpa [φ] using hB2_0
  rw [hφ0, zero_mul] at hprod_eq
  have hφz : φ z.re = 0 := (mul_eq_zero.mp hprod_eq).resolve_right (Real.exp_ne_zero _)
  have hB2z : B2 z = 0 := by
    simpa only [φ, re_add_im] using hφz
  dsimp only [B2] at hB2z; linarith

/-- **Counterexample to printed Eq. in Proposition 5**:
on `Ω₀ = openComplexRect univ (Ioo (-Real.pi / 4) (Real.pi / 4))`, with `F(x) = 0`,
`H(y) = Real.exp y`, `K(y) = 1`, `θ(x, y) = 2 * Real.arctan (F x / H y) = 0`, and
`w(x, y) = Real.log ((1 - Real.tan y) / (1 + Real.tan y))`:
- `(w, θ)` is a genuine `C²` Bäcklund pair (`IsSinhSineBacklundPairOn Ω₀ w θ`) with `F'(0) = 0`,
  `w(0, 0) = 0`, `X(x, y) = 0`, `Y(y) = y`;
- `Real.tanh (w z / 2) = sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)` holds
  on all of `Ω₀`;
- yet at `z₀ = (1 / 2 : ℝ) * I ∈ Ω₀`, `Real.tanh (w z₀ / 2) = -Real.tan (1 / 2) < 0`, whereas
  printed Eq. gives `(2 - Real.tan (1 / 2)) / Real.sqrt 5 > 0`. -/
theorem not_eq_printed_sinhGordon1_of_backlund :
    let Ix : Set ℝ := univ
    let Iy : Set ℝ := Ioo (-Real.pi / 4) (Real.pi / 4)
    let Ω₀ : Set ℂ := openComplexRect Ix Iy
    let F : ℝ → ℝ := fun _ ↦ 0
    let H : ℝ → ℝ := Real.exp
    let K : ℝ → ℝ := fun y ↦ deriv H y / H y
    let θ : ℂ → ℝ := fun z ↦ 2 * Real.arctan (F z.re / H z.im)
    let w : ℂ → ℝ := fun z ↦ Real.log ((1 - Real.tan z.im) / (1 + Real.tan z.im))
    let Y : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Real.cos (θ ((s : ℂ) * I))
    let X : ℝ → ℝ → ℝ := fun x y ↦ ∫ t in (0 : ℝ)..x, Real.sin (θ ((t : ℂ) + (y : ℂ) * I))
    IsSinhSineBacklundPairOn Ω₀ w θ ∧
    deriv F 0 = 0 ∧
    w 0 = 0 ∧
    (∀ z ∈ Ω₀, Real.tanh (w z / 2) =
      sinhGordonProductTanhHalfSharp (K z.im) (Y z.im) (X z.re z.im)) ∧
    ∃ z₀ ∈ Ω₀, Real.tanh (w z₀ / 2) ≠
      sinhGordonProductTanhHalfPrinted (K z₀.im) (Y z₀.im) (X z₀.re z₀.im) := by
  intro Ix Iy Ω₀ F H K θ w Y X
  have hθ0 : θ = fun _ : ℂ ↦ (0 : ℝ) := by ext z; simp [θ, F]
  have hK1 : K = fun _ : ℝ ↦ (1 : ℝ) := by
    ext y; dsimp only [K, H]; rw [Real.deriv_exp, div_self (Real.exp_ne_zero y)]
  have hY_id : Y = fun y : ℝ ↦ y := by ext y; simp [Y, hθ0]
  have hX_zero : X = fun _ _ : ℝ ↦ (0 : ℝ) := by ext x y; simp [X, hθ0]
  have htan_bounds : ∀ y ∈ Iy, -1 < Real.tan y ∧ Real.tan y < 1 := by
    intro y hy
    have hlo := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩ hy.1
    have hhi := Real.strictMonoOn_tan
      ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hy.2
    rw [show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.tan_neg, Real.tan_pi_div_four] at hlo
    rw [Real.tan_pi_div_four] at hhi; exact ⟨hlo, hhi⟩
  have hcos_pos : ∀ y ∈ Iy, 0 < Real.cos y := fun _ hy ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
  have hw_tanh : ∀ z ∈ Ω₀, Real.tanh (w z / 2) = -Real.tan z.im := by
    intro z hz; obtain ⟨h1, h2⟩ := htan_bounds z.im hz.2
    rw [show w z = Real.log ((1 + -Real.tan z.im) / (1 - -Real.tan z.im)) by
      dsimp only [w]; ring_nf]
    exact tanh_half_eq_of_log_one_add_div_one_sub (by linarith) (by linarith)
  have hΩ₀ : IsOpen Ω₀ := isOpen_openComplexRect isOpen_univ isOpen_Ioo
  have hw_cd : ContDiffOn ℝ 2 w Ω₀ := by
    intro z hz; obtain ⟨h1, h2⟩ := htan_bounds z.im hz.2
    have htan_cd : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ Real.tan ζ.im) z :=
      (Real.contDiffAt_tan.mpr (hcos_pos z.im hz.2).ne').comp z imCLM.contDiff.contDiffAt
    exact ((Real.contDiffAt_log.mpr
      (div_pos (sub_pos.mpr h2) (by linarith : (0 : ℝ) < 1 + Real.tan z.im)).ne').comp z
      ((contDiffAt_const.sub htan_cd).div (contDiffAt_const.add htan_cd)
        (by linarith : (1 + Real.tan z.im) ≠ 0))).contDiffWithinAt
  have hB : IsSinhSineBacklundPairOn Ω₀ w θ := by
    refine ⟨hΩ₀, hw_cd.of_le one_le_two, ?_, fun z hz ↦ ?_⟩
    · rw [hθ0]; exact contDiffOn_const
    · obtain ⟨h1, h2⟩ := htan_bounds z.im hz.2
      have hc : Real.cos z.im ≠ 0 := (hcos_pos z.im hz.2).ne'
      have hd_tan : HasDerivAt Real.tan (1 / Real.cos z.im ^ 2) z.im := Real.hasDerivAt_tan hc
      have hd_q := ((hasDerivAt_const z.im 1).fun_sub hd_tan).fun_div
        ((hasDerivAt_const z.im 1).fun_add hd_tan) (by linarith : (1 + Real.tan z.im) ≠ 0)
      have hd_g := hd_q.log (div_pos (by linarith) (by linarith)).ne'
      have hwy : partialY w z = -2 / (Real.cos z.im ^ 2 - Real.sin z.im ^ 2) := by
        rw [show w = fun ζ : ℂ ↦
            (fun y : ℝ ↦ Real.log ((1 - Real.tan y) / (1 + Real.tan y))) ζ.im from rfl,
          partialY_comp_im (fun y : ℝ ↦ Real.log ((1 - Real.tan y) / (1 + Real.tan y))) z,
          hd_g.deriv, Real.tan_eq_sin_div_cos]
        have h1t : 1 - (Real.sin z.im / Real.cos z.im) ^ 2 ≠ 0 := by
          rw [Real.tan_eq_sin_div_cos] at h1 h2; nlinarith
        field_simp [hc, h1t]; ring
      have hwx : partialX w z = 0 :=
        partialX_comp_im (fun y : ℝ ↦ Real.log ((1 - Real.tan y) / (1 + Real.tan y))) z
      have hch : Real.cosh (w z) = 1 / (Real.cos z.im ^ 2 - Real.sin z.im ^ 2) := by
        rw [cosh_eq_one_add_tanh_half_div, hw_tanh z hz, Real.tan_eq_sin_div_cos]
        have h1t : 1 - (-(Real.sin z.im / Real.cos z.im)) ^ 2 ≠ 0 := by
          rw [Real.tan_eq_sin_div_cos] at h1 h2; nlinarith
        field_simp [hc, h1t]; rw [Real.cos_sq_add_sin_sq z.im]
      rw [hθ0, hwx, hwy, hch, partialY_const, partialX_const, Real.sin_zero, Real.cos_zero]
      exact ⟨by ring, by ring⟩
  refine ⟨hB, by dsimp only [F]; simp, by dsimp only [w]; simp, fun z hz ↦ ?_, ?_⟩
  · rw [hw_tanh z hz, hK1, hY_id, hX_zero]; dsimp only [sinhGordonProductTanhHalfSharp]
    have hsq5 : Real.sqrt ((1 : ℝ) ^ 2 + 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [mul_zero, Real.tanh_zero, add_zero]; field_simp [hsq5]
  · let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ) * I
    have hz₀_im : z₀.im = 1 / 2 := by simp [z₀]
    have hz₀ : z₀ ∈ Ω₀ := ⟨mem_univ _, hz₀_im ▸
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩⟩
    refine ⟨z₀, hz₀, ?_⟩
    rw [hw_tanh z₀ hz₀, hK1, hY_id, hX_zero, hz₀_im]
    dsimp only [sinhGordonProductTanhHalfPrinted]
    simp only [mul_zero, Real.tanh_zero, add_zero, one_mul]
    obtain ⟨_, htan_lt⟩ := htan_bounds z₀.im hz₀.2; rw [hz₀_im] at htan_lt
    have htan_pos : 0 < Real.tan (1 / 2) := by
      have h0 := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ (by norm_num : (0 : ℝ) < 1 / 2)
      rwa [Real.tan_zero] at h0
    have hrhs_pos : 0 < (2 - Real.tan (1 / 2)) / Real.sqrt ((1 : ℝ) ^ 2 + 4) :=
      div_pos (by linarith) (Real.sqrt_pos.mpr (by norm_num))
    linarith

end BacklundIntegrationProp5

end Papers.arxiv_2212_09546
