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

public import Papers.arxiv_2212_09546.SineGordonProduct

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Product-Ansatz Examples: One-Soliton Li–Tam Map and Rational-Trigonometric Map

This module formalizes Examples 2 and 3 from Section 4 (`main.tex` lines 386–431) of Giannis
Polychrou, *Solutions of the Sinh-Gordon and sine-Gordon equations and applications*
(`arXiv:2212.09546`), together with counterexamples documenting sign and domain errata in the
printed text:

1. **One-soliton solution and Li–Tam harmonic map (Example 2)**:
   - `ex1_const_solution_of_odes`: specialization `A = 1, B = -2, C = 1` yielding `F = G = 1`
     and `θ(x, y) = π / 2`.
   - `ex1SinhGordonSolPos`, `ex1SinhGordonSolNeg`, and `ex1HarmonicMap`: one-soliton sinh-Gordon
     solutions `w₊(z) = 2 artanh(e^{-2x})`, `w₋(z) = 2 artanh(e^{2x})` (Eq. `\label{wex1}`), and
     Li–Tam harmonic map `u(x, y) = y + i sinh(2x) / 2` (Eq. `\label{harex1}`, `ε = i`).
   - `isSinhSineBacklundPairOn_ex1_pos`, `isSinhSineBacklundPairOn_ex1_neg`,
     `correspondsToSinhGordonOn_ex1HarmonicMap`, and `isIsothermalHarmonicMapOn_ex1HarmonicMap`.
   - `not_isSinhSineBacklundPairOn_ex1_neg_pi_div_two`: erratum counterexample showing `w₋` pairs
     with `-π / 2`, not `+π / 2`.
2. **Rational-trigonometric solution, harmonic map, and curvature `-1` metric (Example 3)**:
   - `ex2Domain`, `ex2Theta` (Eq. `\label{ThetaEx2}`), `ex2W` (Eq. `\label{WEx2}`),
     `ex2Map = ex2R + i ex2S` (Eqs. `\label{REx2}`–`\label{SEx2}`), `ex2MetricE`, `ex2MetricG`
     (Eq. `\label{metric2}`), and target conformal chart `(ex2TargetSet, ex2TargetConformalExp)`.
   - `isSinhSineBacklundPairOn_ex2`, `isSinhGordonSolOn_ex2W`, `isSineGordonSolOn_ex2Theta`,
     `correspondsToSinhGordonOn_ex2Map`, `mapsTo_ex2Map_ex2TargetSet`,
     `isIsothermalHarmonicMapOn_ex2Map`, and `orthogonalCurvature2D_ex2Metric_eq_neg_one`.
   - `not_isSineGordonSolOn_neg_two_ex2Theta`: erratum counterexample showing Section 1 Eq. (2)
     (`main.tex` line 69, printed `l = -2` giving `Δ θ = 2 sin(2 θ)`) fails on `ex2Theta`, which
     solves `IsSineGordonSolOn 2 ex2Domain ex2Theta` (`Δ θ = -2 sin(2 θ)`).

## Source correspondence & errata

- Example 2 (`\label{ex1}`, Eqs. `\label{wex1}`): `ex1_const_solution_of_odes`,
  `ex1SinhGordonSolPos`, `ex1SinhGordonSolNeg`, `ex1HarmonicMap`,
  `isSinhSineBacklundPairOn_ex1_pos`, `isSinhSineBacklundPairOn_ex1_neg`,
  `correspondsToSinhGordonOn_ex1HarmonicMap`, `isIsothermalHarmonicMapOn_ex1HarmonicMap`.
- Example 3 (`\label{ex2}`, Eqs. `\label{ThetaEx2}`–`\label{metric2}`): `ex2Domain`, `ex2Theta`,
  `ex2W`, `ex2Map`, `ex2MetricE`, `ex2MetricG`, `isSinhSineBacklundPairOn_ex2`,
  `isSinhGordonSolOn_ex2W`, `isSineGordonSolOn_ex2Theta`, `correspondsToSinhGordonOn_ex2Map`,
  `isIsothermalHarmonicMapOn_ex2Map`, `orthogonalCurvature2D_ex2Metric_eq_neg_one`.
- **Erratum 1 (Section 1 Eq. (2), `main.tex` line 69)**: line 69 prints `l = -2` for
  `Δ θ = -l sin(2 θ)`, giving `Δ θ = +2 sin(2 θ)` contrary to `Δ θ = -2 sin(2 θ)` used in
  Proposition 4 and Example 3 (`not_isSineGordonSolOn_neg_two_ex2Theta`).
- **Erratum 2 (Example 2)**: Eq. displays
  `w₋(x, y) = 2 artanh(e^{2x})` (`x < 0`), which satisfies the Bäcklund pair `(w₋, -π / 2)`
  (`isSinhSineBacklundPairOn_ex1_neg`) rather than `(w₋, +π / 2)`
  (`not_isSinhSineBacklundPairOn_ex1_neg_pi_div_two`), while `+π / 2` corresponds to
  `w₊(x, y) = 2 artanh(e^{-2x})` (`x > 0`, `isSinhSineBacklundPairOn_ex1_pos`).
- **Erratum 3 (Example 3)**: `ex2W` and `ex2Map` are regular on `ex2Domain` (where
  `cos(2x) ≠ 0`, `D > 0`, `D² - N² > 0`), and `isIsothermalHarmonicMapOn_ex2Map` requires
  `ex2N z ≠ 0` so that the pullback metric `4 cosh² w dx² + 4 sinh² w dy²` is nondegenerate.
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Laplacian Manifold Topology

/-! ### 1. One-Soliton Solution and Li–Tam Harmonic Map (Example 2) -/

section ExampleTwoLiTam

/-- **Example 2 constant sine-Gordon specialization**: for `A = 1, B = -2, C = 1`,
`F(x) = 1` and `G(y) = 1` solve the Proposition 4 quartic ODEs and generate `θ(x, y) = π / 2`
solving `IsSineGordonSolOn 2 univ θ`. -/
theorem ex1_const_solution_of_odes :
    let F : ℝ → ℝ := fun _ ↦ 1
    let G : ℝ → ℝ := fun _ ↦ 1
    (∀ x : ℝ, deriv F x ^ 2 = 1 * F x ^ 4 + (-2) * F x ^ 2 + 1) ∧
    (∀ y : ℝ, deriv G y ^ 2 = 1 * G y ^ 4 - (4 + (-2)) * G y ^ 2 + 1) ∧
    IsSineGordonSolOn 2 univ (fun z : ℂ ↦ 2 * Real.arctan (F z.re * G z.im)) := by
  refine ⟨fun x ↦ by simp; norm_num, fun y ↦ by simp; norm_num, ?_⟩
  have heq : (fun z : ℂ ↦ 2 * Real.arctan ((1 : ℝ) * 1)) = fun _ : ℂ ↦ Real.pi / 2 := by
    ext z; rw [mul_one, Real.arctan_one]; ring
  rw [heq]
  exact isSineGordonSolOn_pi_div_two 2 isOpen_univ

/-- One-soliton sinh-Gordon solution `w₊(z) = log((1 + e^{-2 x}) / (1 - e^{-2 x}))`
(`= 2 artanh(e^{-2x})`) on the right half-plane `{z.re > 0}` (Example 2). -/
noncomputable def ex1SinhGordonSolPos (z : ℂ) : ℝ :=
  Real.log ((1 + Real.exp (-2 * z.re)) / (1 - Real.exp (-2 * z.re)))

/-- One-soliton sinh-Gordon solution `w₋(z) = log((1 + e^{2 x}) / (1 - e^{2 x}))`
(`= 2 artanh(e^{2x})`, Eq. `\label{wex1}`) on the left half-plane `{z.re < 0}`. -/
noncomputable def ex1SinhGordonSolNeg (z : ℂ) : ℝ :=
  Real.log ((1 + Real.exp (2 * z.re)) / (1 - Real.exp (2 * z.re)))

/-- Li–Tam harmonic map `u(x, y) = y + i sinh(2x) / 2` of Example 2 (Eq. `\label{harex1}` with
`ε = i`). -/
noncomputable def ex1HarmonicMap (z : ℂ) : ℂ :=
  (z.im : ℂ) + ((Real.sinh (2 * z.re) / 2 : ℝ) : ℂ) * I

/-- Reflection identity `w₋(z) = w₊(-z)` relating the two Example 2 one-soliton branches. -/
lemma ex1SinhGordonSolNeg_eq_pos_neg (z : ℂ) :
    ex1SinhGordonSolNeg z = ex1SinhGordonSolPos (-z) := by
  simp [ex1SinhGordonSolNeg, ex1SinhGordonSolPos]

/-- `(ex1SinhGordonSolPos, π / 2)` is a `C²` Bäcklund pair on `openComplexRect (Ioi 0) univ`,
and `ex1SinhGordonSolPos` solves `Δ w = 2 sinh(2 w)` there. -/
theorem isSinhSineBacklundPairOn_ex1_pos :
    IsSinhSineBacklundPairOn (openComplexRect (Ioi 0) univ)
      ex1SinhGordonSolPos (fun _ ↦ Real.pi / 2) ∧
    IsSinhGordonSolOn 2 (openComplexRect (Ioi 0) univ) ex1SinhGordonSolPos :=
  ⟨isSinhSineBacklundPairOn_soliton_rightHalfPlane.1,
    isSinhSineBacklundPairOn_soliton_rightHalfPlane.2.1⟩

/-- `(ex1SinhGordonSolNeg, -π / 2)` is a `C²` Bäcklund pair on `openComplexRect (Iio 0) univ`,
and `ex1SinhGordonSolNeg` solves `Δ w = 2 sinh(2 w)` there (Eq. `\label{wex1}`). -/
theorem isSinhSineBacklundPairOn_ex1_neg :
    IsSinhSineBacklundPairOn (openComplexRect (Iio 0) univ)
      ex1SinhGordonSolNeg (fun _ ↦ -Real.pi / 2) ∧
    IsSinhGordonSolOn 2 (openComplexRect (Iio 0) univ) ex1SinhGordonSolNeg := by
  set Ωm := openComplexRect (Iio 0) univ
  have hΩm : IsOpen Ωm := isOpen_openComplexRect isOpen_Iio isOpen_univ
  let g : ℝ → ℝ := fun x ↦ Real.log ((1 + Real.exp (2 * x)) / (1 - Real.exp (2 * x)))
  have hg_cd : ∀ {x : ℝ}, x < 0 → ContDiffAt ℝ 2 g x := by
    intro x hx
    have hexp_lt : Real.exp (2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnum_pos : 0 < 1 + Real.exp (2 * x) := by linarith [Real.exp_pos (2 * x)]
    have hden_pos : 0 < 1 - Real.exp (2 * x) := by linarith
    have he_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (2 * t)) x :=
      Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id)
    exact (Real.contDiffAt_log.mpr (div_pos hnum_pos hden_pos).ne').comp x
      ((contDiffAt_const.add he_cd).div (contDiffAt_const.sub he_cd) hden_pos.ne')
  have hw_cd : ContDiffOn ℝ 2 ex1SinhGordonSolNeg Ωm := fun z hz ↦
    ((hg_cd hz.1).comp z reCLM.contDiff.contDiffAt).contDiffWithinAt
  have hB : IsSinhSineBacklundPairOn Ωm ex1SinhGordonSolNeg (fun _ ↦ -Real.pi / 2) := by
    refine ⟨hΩm, hw_cd.of_le one_le_two, contDiffOn_const, fun z hz ↦ ?_⟩
    have hx : z.re < 0 := hz.1
    let t : ℝ := Real.exp (2 * z.re)
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_lt : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnum_pos : 0 < 1 + t := by linarith
    have hden_pos : 0 < 1 - t := by linarith
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hq_pos : 0 < (1 + t) / (1 - t) := div_pos hnum_pos hden_pos
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 z.re := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id z.re).const_mul (2 : ℝ)
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (t * 2) z.re :=
      (Real.hasDerivAt_exp (2 * z.re)).comp z.re hd_lin
    have hd_div : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (2 * s)) / (1 - Real.exp (2 * s)))
        ((t * 2 * (1 - t) - (1 + t) * -(t * 2)) / (1 - t) ^ 2) z.re :=
      (((hasDerivAt_const z.re (1 : ℝ)).fun_add hd_exp).fun_div
        ((hasDerivAt_const z.re (1 : ℝ)).fun_sub hd_exp) hden_pos.ne').congr_deriv
        (by dsimp only [t]; ring)
    have hd_g : deriv g z.re = 4 * t / (1 - t ^ 2) := by
      rw [(hd_div.log hq_pos.ne').deriv]
      change ((t * 2 * (1 - t) - (1 + t) * -(t * 2)) / (1 - t) ^ 2) /
          ((1 + t) / (1 - t)) = 4 * t / (1 - t ^ 2)
      field_simp [hnum_pos.ne', hden_pos.ne', h1t2]; ring
    have hsinh_w : Real.sinh (ex1SinhGordonSolNeg z) = 2 * t / (1 - t ^ 2) := by
      change Real.sinh (Real.log ((1 + t) / (1 - t))) = _
      rw [Real.sinh_eq, Real.exp_log hq_pos, Real.exp_neg, Real.exp_log hq_pos]
      field_simp [hnum_pos.ne', hden_pos.ne', h1t2]; ring
    have hwx : partialX ex1SinhGordonSolNeg z = 4 * t / (1 - t ^ 2) := by
      change partialX (fun ζ : ℂ ↦ g ζ.re) z = _
      rw [partialX_comp_re, hd_g]
    have hwy : partialY ex1SinhGordonSolNeg z = 0 := partialY_comp_re g z
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hwx, partialY_const, sub_zero, hsinh_w, neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring
    · dsimp only
      rw [hwy, partialX_const, add_zero, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  exact ⟨hB, hB.isSinhGordonSolOn hw_cd contDiffOn_const⟩

/-- **Erratum counterexample for Example 2**: `ex1SinhGordonSolNeg` (`w₋` on
`{z.re < 0}`, Eq. `\label{wex1}`) does not form a Bäcklund pair with the printed constant
`θ(x, y) = +π / 2` (it pairs instead with `-π / 2`, see `isSinhSineBacklundPairOn_ex1_neg`). -/
theorem not_isSinhSineBacklundPairOn_ex1_neg_pi_div_two :
    ¬ IsSinhSineBacklundPairOn (openComplexRect (Iio 0) univ)
      ex1SinhGordonSolNeg (fun _ ↦ Real.pi / 2) := by
  intro hB
  have hz : (-1 : ℂ) ∈ openComplexRect (Iio 0) univ :=
    mem_openComplexRect_iff.mpr ⟨by simp, mem_univ _⟩
  have hb1_neg := (isSinhSineBacklundPairOn_ex1_neg.1.2.2.2 (-1) hz).1
  have hb1_pos := (hB.2.2.2 (-1) hz).1
  rw [partialY_const, sub_zero] at hb1_neg hb1_pos
  dsimp only at hb1_neg hb1_pos
  rw [neg_div, Real.sin_neg, Real.sin_pi_div_two] at hb1_neg
  rw [Real.sin_pi_div_two] at hb1_pos
  have hsh0 : Real.sinh (ex1SinhGordonSolNeg (-1)) = 0 := by linarith
  have hw0 : ex1SinhGordonSolNeg (-1) = 0 := Real.sinh_eq_zero.mp hsh0
  have hexp_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgt : 1 < (1 + Real.exp (-2 : ℝ)) / (1 - Real.exp (-2 : ℝ)) := by
    rw [one_lt_div (by linarith)]; linarith
  have hlog_pos : 0 < ex1SinhGordonSolNeg (-1) := by
    change 0 < Real.log ((1 + Real.exp (2 * (-1 : ℂ).re)) / (1 - Real.exp (2 * (-1 : ℂ).re)))
    rw [neg_re, one_re, mul_neg, mul_one]
    exact Real.log_pos hgt
  linarith

/-- `ex1HarmonicMap` maps `openComplexRect (Ioi 0) univ` into `poincareUpperHalfPlaneSet`. -/
theorem mapsTo_ex1HarmonicMap_poincareUpperHalfPlaneSet :
    MapsTo ex1HarmonicMap (openComplexRect (Ioi 0) univ) poincareUpperHalfPlaneSet := by
  intro z hz
  rw [mem_poincareUpperHalfPlaneSet_iff]
  have hx : 0 < z.re := mem_Ioi.mp (mem_openComplexRect_iff.mp hz).1
  have h2x : 0 < 2 * z.re := by linarith
  simp only [ex1HarmonicMap, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add,
    ofReal_re, add_zero]
  exact div_pos (Real.sinh_pos_iff.mpr h2x) two_pos

private lemma partial_ex1HarmonicMap (z : ℂ) :
    partialX ex1HarmonicMap z = (Real.cosh (2 * z.re) : ℂ) * I ∧
    partialY ex1HarmonicMap z = 1 ∧
    planarWirtingerDeriv ex1HarmonicMap z =
      (2 : ℂ)⁻¹ * ((Real.cosh (2 * z.re) : ℂ) - 1) * I ∧
    planarWirtingerDerivBar ex1HarmonicMap z =
      (2 : ℂ)⁻¹ * ((Real.cosh (2 * z.re) : ℂ) + 1) * I := by
  have hd_S : HasDerivAt (fun x : ℝ ↦ Real.sinh (2 * x) / 2) (Real.cosh (2 * z.re)) z.re := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z.re := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id z.re).const_mul (2 : ℝ)
    exact (((Real.hasDerivAt_sinh (2 * z.re)).comp z.re hlin).div_const 2).congr_deriv (by ring)
  have hcd_S : DifferentiableAt ℝ (fun ζ : ℂ ↦ Real.sinh (2 * ζ.re) / 2) z :=
    hd_S.differentiableAt.comp z differentiable_re.differentiableAt
  have him_c : DifferentiableAt ℝ (fun ζ : ℂ ↦ (ζ.im : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z differentiable_im.differentiableAt
  have hS_c : DifferentiableAt ℝ (fun ζ : ℂ ↦ ((Real.sinh (2 * ζ.re) / 2 : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hcd_S
  have hux : partialX ex1HarmonicMap z = (Real.cosh (2 * z.re) : ℂ) * I := by
    change partialX (fun ζ ↦ (ζ.im : ℂ) + ((Real.sinh (2 * ζ.re) / 2 : ℝ) : ℂ) * I) z = _
    rw [partialX_add him_c (hS_c.fun_mul (differentiableAt_const I)),
      partialX_ofReal_comp differentiable_im.differentiableAt, partialX_im,
      partialX_mul hS_c (differentiableAt_const I),
      partialX_ofReal_comp hcd_S, partialX_const, mul_zero, add_zero,
      partialX_comp_re (fun x : ℝ ↦ Real.sinh (2 * x) / 2) z, hd_S.deriv]
    simp
  have huy : partialY ex1HarmonicMap z = 1 := by
    change partialY (fun ζ ↦ (ζ.im : ℂ) + ((Real.sinh (2 * ζ.re) / 2 : ℝ) : ℂ) * I) z = _
    rw [partialY_add him_c (hS_c.fun_mul (differentiableAt_const I)),
      partialY_ofReal_comp differentiable_im.differentiableAt, partialY_im,
      partialY_mul hS_c (differentiableAt_const I),
      partialY_ofReal_comp hcd_S, partialY_const, mul_zero, add_zero,
      partialY_comp_re (fun x : ℝ ↦ Real.sinh (2 * x) / 2) z]
    simp
  refine ⟨hux, huy, ?_, ?_⟩
  · rw [planarWirtingerDeriv_eq_partial, hux, huy]; ring
  · rw [planarWirtingerDerivBar_eq_partial, hux, huy]; ring

/-- **Example 2 Beltrami correspondence (Section 4, Eq. `\label{harex1}`)**:
on `Ω₊ = openComplexRect (Ioi 0) univ`, `ex1HarmonicMap` corresponds to `-ex1SinhGordonSolPos`
(`∂_{\bar z} u / ∂_z u = e^{2 w₊}`). -/
theorem correspondsToSinhGordonOn_ex1HarmonicMap :
    CorrespondsToSinhGordonOn (openComplexRect (Ioi 0) univ)
      (-ex1SinhGordonSolPos) ex1HarmonicMap := by
  rw [correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq]
  intro z hz
  obtain ⟨_, _, huz, hubar⟩ := partial_ex1HarmonicMap z
  have hx : 0 < z.re := mem_Ioi.mp (mem_openComplexRect_iff.mp hz).1
  have hexp_lt : Real.exp (-2 * z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-2 * z.re) := Real.exp_pos _
  have h1m : 0 < 1 - Real.exp (-2 * z.re) := by linarith
  have h1p : 0 < 1 + Real.exp (-2 * z.re) := by linarith
  have hprod : Real.exp (2 * z.re) * Real.exp (-2 * z.re) = 1 := by
    rw [← Real.exp_add]; simp
  have hcosh_gt : 1 < Real.cosh (2 * z.re) := by
    rw [Real.cosh_eq, ← neg_mul]
    have hinv : 1 < Real.exp (2 * z.re) := Real.one_lt_exp_iff.mpr (by linarith)
    nlinarith [hprod, Real.exp_pos (2 * z.re)]
  have huz_ne : planarWirtingerDeriv ex1HarmonicMap z ≠ 0 := by
    rw [huz]
    apply mul_ne_zero (mul_ne_zero (by norm_num) _) I_ne_zero
    exact_mod_cast (sub_pos.mpr hcosh_gt).ne'
  refine ⟨huz_ne, ?_⟩
  have hexp_w : Real.exp (-2 * (-ex1SinhGordonSolPos z)) =
      (Real.cosh (2 * z.re) + 1) / (Real.cosh (2 * z.re) - 1) := by
    have hq_pos : 0 < (1 + Real.exp (-2 * z.re)) / (1 - Real.exp (-2 * z.re)) :=
      div_pos h1p h1m
    have h2 : -2 * (-ex1SinhGordonSolPos z) =
        Real.log (((1 + Real.exp (-2 * z.re)) / (1 - Real.exp (-2 * z.re))) ^ 2) := by
      rw [Real.log_pow]; dsimp only [ex1SinhGordonSolPos]; push_cast; ring
    have hch_ne : Real.cosh (2 * z.re) - 1 ≠ 0 := (sub_pos.mpr hcosh_gt).ne'
    have hexp_pos2 : Real.exp (2 * z.re) ≠ 0 := (Real.exp_pos _).ne'
    have h1m' : 1 - (Real.exp (2 * z.re))⁻¹ ≠ 0 := by
      have := h1m.ne'
      rwa [neg_mul, Real.exp_neg] at this
    rw [Real.cosh_eq, Real.exp_neg] at hch_ne
    rw [h2, Real.exp_log (pow_pos hq_pos 2), Real.cosh_eq, neg_mul, Real.exp_neg]
    field_simp [h1m', hch_ne, hexp_pos2]
    ring
  rw [Pi.neg_apply, huz, hubar, hexp_w]
  simp only [ofReal_div, ofReal_add, ofReal_sub, ofReal_one]
  have hch_c : ((Real.cosh (2 * z.re) : ℂ) - 1) ≠ 0 := by exact_mod_cast (sub_pos.mpr hcosh_gt).ne'
  field_simp [hch_c]

/-- **Example 2 Li–Tam harmonic map theorem (Section 4, Eq. `\label{harex1}`)**:
`ex1HarmonicMap` is a normalized-Hopf (`Λ = 1`) harmonic map from the right half-plane
`openComplexRect (Ioi 0) univ` into `poincareUpperHalfPlaneSet` equipped with
`poincareConformalExp`. -/
theorem isIsothermalHarmonicMapOn_ex1HarmonicMap :
    IsIsothermalHarmonicMapOn (openComplexRect (Ioi 0) univ)
      poincareUpperHalfPlaneSet poincareConformalExp ex1HarmonicMap := by
  set Ωp := openComplexRect (Ioi 0) univ
  have hΩp : IsOpen Ωp := isOpen_openComplexRect isOpen_Ioi isOpen_univ
  have hu2 : ContDiffOn ℝ 2 ex1HarmonicMap Ωp := by
    have him : ContDiff ℝ 2 (fun z : ℂ ↦ (z.im : ℂ)) := ofRealCLM.contDiff.comp imCLM.contDiff
    have hsh : ContDiff ℝ 2 (fun z : ℂ ↦ ((Real.sinh (2 * z.re) / 2 : ℝ) : ℂ)) :=
      ofRealCLM.contDiff.comp
        ((Real.contDiff_sinh.comp (contDiff_const.mul reCLM.contDiff)).div_const 2)
    exact (him.add (hsh.mul contDiff_const)).contDiffOn
  refine isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds hΩp
    isOpen_poincareUpperHalfPlaneSet mapsTo_ex1HarmonicMap_poincareUpperHalfPlaneSet hu2
    contDiffOn_poincareConformalExp correspondsToSinhGordonOn_ex1HarmonicMap
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · intro hw0
    have hw_pos : 0 < ex1SinhGordonSolPos z :=
      isSinhSineBacklundPairOn_soliton_rightHalfPlane.2.2.2 z hz
    have h0 : ex1SinhGordonSolPos z = 0 := by simpa using hw0
    linarith
  · obtain ⟨_, _, huz, hubar⟩ := partial_ex1HarmonicMap z
    have hx : 0 < z.re := mem_Ioi.mp (mem_openComplexRect_iff.mp hz).1
    have h2x : 0 < 2 * z.re := by linarith
    have hsh_ne : Real.sinh (2 * z.re) ≠ 0 := (Real.sinh_pos_iff.mpr h2x).ne'
    have him : (ex1HarmonicMap z).im = Real.sinh (2 * z.re) / 2 := by
      simp only [ex1HarmonicMap, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, ofReal_re, add_zero]
    rw [isothermalHopfDiff_eq_mul_conj, exp_poincareConformalExp
      (mapsTo_ex1HarmonicMap_poincareUpperHalfPlaneSet hz), him, huz, hubar]
    simp only [map_mul, map_inv₀, map_add, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, ofReal_inv, ofReal_pow, ofReal_div, ofReal_ofNat]
    have hsh_c : (Real.sinh (2 * z.re) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsh_ne
    have hhyp : (Real.cosh (2 * z.re) : ℂ) ^ 2 - (Real.sinh (2 * z.re) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * z.re)
    field_simp [hsh_c]
    ring_nf
    simp only [I_sq]
    repeat rw [show z.re * 2 = 2 * z.re from mul_comm _ _]
    rw [eq_add_of_sub_eq hhyp]
    ring

end ExampleTwoLiTam

/-! ### 2. Rational-Trigonometric Solution, Harmonic Map, and Curvature `-1` Metric (Example 3) -/

section ExampleThreeRationalTrig

/-- Numerator `N(x, y) = cos y (sin(2x) - 2y) + sin y` in Eq.. -/
noncomputable def ex2N (z : ℂ) : ℝ :=
  Real.cos z.im * (Real.sin (2 * z.re) - 2 * z.im) + Real.sin z.im

/-- Denominator `D(x, y) = cos y + (2y + sin(2x)) sin y` in Eq.. -/
noncomputable def ex2D (z : ℂ) : ℝ :=
  Real.cos z.im + (2 * z.im + Real.sin (2 * z.re)) * Real.sin z.im

/-- Quadratic denominator `Q(x, y) = 4 y² + cos²(2x)` in Eqs.–. -/
noncomputable def ex2Q (z : ℂ) : ℝ :=
  4 * z.im ^ 2 + Real.cos (2 * z.re) ^ 2

/-- Regular open domain around `0` for Example 3, where `cos(2x) ≠ 0`, `D > 0`,
and `D² - N² = cos(2y) cos²(2x) + 4y(sin(2x) + sin(2y) - y cos(2y)) > 0`. -/
def ex2Domain : Set ℂ :=
  {z : ℂ | Real.cos (2 * z.re) ≠ 0 ∧ 0 < ex2D z ∧
    0 < Real.cos (2 * z.im) * Real.cos (2 * z.re) ^ 2 +
      4 * z.im * (Real.sin (2 * z.re) + Real.sin (2 * z.im) - z.im * Real.cos (2 * z.im))}

/-- Sine-Gordon solution `θ(x, y) = 2 arctan(2y / cos(2x))` of Example 3
(Eq. `\label{ThetaEx2}`). -/
noncomputable def ex2Theta (z : ℂ) : ℝ :=
  2 * Real.arctan (2 * z.im / Real.cos (2 * z.re))

/-- Sinh-Gordon solution `w(x, y) = 2 artanh(N / D)` of Example 3 (Eq. `\label{WEx2}`). -/
noncomputable def ex2W (z : ℂ) : ℝ :=
  Real.log ((1 + ex2N z / ex2D z) / (1 - ex2N z / ex2D z))

/-- Real part `R(x, y)` of the harmonic map in Example 3 (Eq. `\label{REx2}`). -/
noncomputable def ex2R (z : ℂ) : ℝ :=
  (Real.cos (2 * z.im) * Real.cos (2 * z.re) ^ 2 +
      4 * z.im * (Real.sin (2 * z.re) + Real.sin (2 * z.im) - z.im * Real.cos (2 * z.im))) /
    ex2Q z

/-- Imaginary part `S(x, y)` of the harmonic map in Example 3 (Eq. `\label{SEx2}`). -/
noncomputable def ex2S (z : ℂ) : ℝ :=
  2 * z.re +
    (4 * z.im * Real.cos (2 * z.re) * Real.cos (2 * z.im) -
        2 * Real.cos (2 * z.re) * (Real.sin (2 * z.re) + Real.sin (2 * z.im))) /
      ex2Q z

/-- Harmonic map `u(x, y) = R(x, y) + i S(x, y)` of Example 3. -/
noncomputable def ex2Map (z : ℂ) : ℂ :=
  (ex2R z : ℂ) + (ex2S z : ℂ) * I

/-- First target metric coefficient `E(x, y)` in Example 3 (Eq. `\label{metric2}`). -/
noncomputable def ex2MetricE (z : ℂ) : ℝ :=
  4 * (3 + 8 * z.im ^ 2 - Real.cos (4 * z.re) +
      4 * Real.sin (2 * z.re) * (Real.sin (2 * z.im) - 2 * z.im * Real.cos (2 * z.im))) ^ 2 /
    (Real.cos (2 * z.im) * (1 - 8 * z.im ^ 2 + Real.cos (4 * z.re)) +
      8 * z.im * (Real.sin (2 * z.re) + Real.sin (2 * z.im))) ^ 2

/-- Second target metric coefficient `G(x, y)` in Example 3 (Eq. `\label{metric2}`). -/
noncomputable def ex2MetricG (z : ℂ) : ℝ :=
  4 * (8 * z.im * Real.cos (2 * z.im) - 4 * Real.sin (2 * z.re) +
      Real.sin (2 * z.im) * (8 * z.im ^ 2 + Real.cos (4 * z.re) - 3)) ^ 2 /
    (Real.cos (2 * z.im) * (1 - 8 * z.im ^ 2 + Real.cos (4 * z.re)) +
      8 * z.im * (Real.sin (2 * z.re) + Real.sin (2 * z.im))) ^ 2

/-- Isothermal target chart `{w ∈ ℂ | 0 < w.re}` carrying the curvature `-1` metric
`(Re w)⁻² |dw|²` for Example 3 (Eq. `\label{metric2}`). -/
def ex2TargetSet : Set ℂ :=
  {w : ℂ | 0 < w.re}

/-- Conformal exponent `F(w) = -2 log(Re w)` for `ex2TargetSet`. -/
noncomputable def ex2TargetConformalExp (w : ℂ) : ℝ :=
  -2 * Real.log w.re

/-- `ex2Domain` is an open subset of `ℂ`. -/
lemma isOpen_ex2Domain : IsOpen ex2Domain := by
  have h1 : IsOpen {z : ℂ | Real.cos (2 * z.re) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_re))
  have hD_cont : Continuous ex2D :=
    (Real.continuous_cos.comp continuous_im).add
      (((continuous_const.mul continuous_im).add
        (Real.continuous_sin.comp (continuous_const.mul continuous_re))).mul
        (Real.continuous_sin.comp continuous_im))
  have h2 : IsOpen {z : ℂ | 0 < ex2D z} := isOpen_lt continuous_const hD_cont
  have h3_cont : Continuous (fun z : ℂ ↦
      Real.cos (2 * z.im) * Real.cos (2 * z.re) ^ 2 +
        4 * z.im * (Real.sin (2 * z.re) + Real.sin (2 * z.im) - z.im * Real.cos (2 * z.im))) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_im)).mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_re)).pow 2)).add
      ((continuous_const.mul continuous_im).mul
        (((Real.continuous_sin.comp (continuous_const.mul continuous_re)).add
          (Real.continuous_sin.comp (continuous_const.mul continuous_im))).sub
          (continuous_im.mul (Real.continuous_cos.comp (continuous_const.mul continuous_im)))))
  exact h1.inter (h2.inter (isOpen_lt continuous_const h3_cont))

/-- The origin `0` belongs to `ex2Domain`. -/
lemma zero_mem_ex2Domain : (0 : ℂ) ∈ ex2Domain := by
  simp [ex2Domain, ex2D]

private lemma ex2_D_sq_sub_N_sq (z : ℂ) :
    ex2D z ^ 2 - ex2N z ^ 2 =
      Real.cos (2 * z.im) * Real.cos (2 * z.re) ^ 2 +
        4 * z.im * (Real.sin (2 * z.re) + Real.sin (2 * z.im) - z.im * Real.cos (2 * z.im)) := by
  dsimp only [ex2D, ex2N]
  have hx : Real.cos (2 * z.re) ^ 2 + Real.sin (2 * z.re) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hy : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [Real.cos_two_mul' z.im, Real.sin_two_mul z.im]
  linear_combination -(Real.cos z.im ^ 2 - Real.sin z.im ^ 2) * hx +
    4 * z.im * Real.sin (2 * z.re) * hy

private lemma ex2_D_sq_add_N_sq (z : ℂ) :
    ex2D z ^ 2 + ex2N z ^ 2 =
      2 - Real.cos (2 * z.re) ^ 2 + 4 * z.im ^ 2 -
        4 * z.im * Real.sin (2 * z.re) * Real.cos (2 * z.im) +
        2 * Real.sin (2 * z.re) * Real.sin (2 * z.im) := by
  dsimp only [ex2D, ex2N]
  have hx : Real.cos (2 * z.re) ^ 2 + Real.sin (2 * z.re) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hy : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [Real.cos_two_mul' z.im, Real.sin_two_mul z.im]
  linear_combination (1 + Real.sin (2 * z.re) ^ 2 + 4 * z.im ^ 2) * hy + hx

private lemma ex2_N_mul_D (z : ℂ) :
    4 * ex2N z * ex2D z =
      4 * Real.sin (2 * z.re) - 8 * z.im * Real.cos (2 * z.im) +
        2 * Real.sin (2 * z.im) * (2 - Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) := by
  dsimp only [ex2D, ex2N]
  have hx : Real.cos (2 * z.re) ^ 2 + Real.sin (2 * z.re) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hy : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [Real.cos_two_mul' z.im, Real.sin_two_mul z.im]
  linear_combination 4 * Real.sin (2 * z.re) * hy + 4 * Real.sin z.im * Real.cos z.im * hx

private lemma ex2_Q_pos (z : ℂ) (hz : z ∈ ex2Domain) : 0 < ex2Q z := by
  dsimp only [ex2Q]
  have hc : Real.cos (2 * z.re) ≠ 0 := hz.1
  positivity

private lemma ex2_tanh_half_W {z : ℂ} (hz : z ∈ ex2Domain) :
    Real.tanh (ex2W z / 2) = ex2N z / ex2D z := by
  have hD : 0 < ex2D z := hz.2.1
  have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz.2.2
  have h1 : -1 < ex2N z / ex2D z := by rw [lt_div_iff₀ hD]; nlinarith
  have h2 : ex2N z / ex2D z < 1 := by rw [div_lt_iff₀ hD]; nlinarith
  exact tanh_half_eq_of_log_one_add_div_one_sub h1 h2

private lemma hasDerivAt_sin_two_mul (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (2 * Real.cos (2 * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact ((Real.hasDerivAt_sin (2 * t)).comp t hlin).congr_deriv (by ring)

private lemma hasDerivAt_cos_two_mul (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-2 * Real.sin (2 * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact ((Real.hasDerivAt_cos (2 * t)).comp t hlin).congr_deriv (by ring)

private lemma ex2N_contDiff : ContDiff ℝ 2 ex2N :=
  ((Real.contDiff_cos.comp imCLM.contDiff).mul
    ((Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff)).sub
      (contDiff_const.mul imCLM.contDiff))).add (Real.contDiff_sin.comp imCLM.contDiff)

private lemma ex2D_contDiff : ContDiff ℝ 2 ex2D :=
  (Real.contDiff_cos.comp imCLM.contDiff).add
    (((contDiff_const.mul imCLM.contDiff).add
      (Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff))).mul
      (Real.contDiff_sin.comp imCLM.contDiff))

private lemma ex2Q_contDiff : ContDiff ℝ 2 ex2Q :=
  (contDiff_const.mul (imCLM.contDiff.pow 2)).add
    ((Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff)).pow 2)

private lemma ex2W_contDiffOn : ContDiffOn ℝ 2 ex2W ex2Domain := by
  intro z hz
  have hD : 0 < ex2D z := hz.2.1
  have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz.2.2
  have h1 : 0 < 1 + ex2N z / ex2D z := by
    rw [one_add_div hD.ne']; exact div_pos (by nlinarith) hD
  have h2 : 0 < 1 - ex2N z / ex2D z := by
    rw [one_sub_div hD.ne']; exact div_pos (by nlinarith) hD
  have hdiv_cd : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ ex2N ζ / ex2D ζ) z :=
    ex2N_contDiff.contDiffAt.div ex2D_contDiff.contDiffAt hD.ne'
  exact ((Real.contDiffAt_log.mpr (div_pos h1 h2).ne').comp z
    ((contDiffAt_const.add hdiv_cd).div (contDiffAt_const.sub hdiv_cd) h2.ne')).contDiffWithinAt

private lemma ex2Theta_contDiffOn : ContDiffOn ℝ 2 ex2Theta ex2Domain := by
  intro z hz
  have hdiv_cd : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ 2 * ζ.im / Real.cos (2 * ζ.re)) z :=
    (contDiffAt_const.mul imCLM.contDiff.contDiffAt).div
      (Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff)).contDiffAt hz.1
  exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp z hdiv_cd)).contDiffWithinAt

private lemma ex2R_contDiffOn : ContDiffOn ℝ 2 ex2R ex2Domain := by
  intro z hz
  have hnum : ContDiff ℝ 2 (fun η : ℂ ↦
      Real.cos (2 * η.im) * Real.cos (2 * η.re) ^ 2 +
        4 * η.im * (Real.sin (2 * η.re) + Real.sin (2 * η.im) - η.im * Real.cos (2 * η.im))) :=
    ((Real.contDiff_cos.comp (contDiff_const.mul imCLM.contDiff)).mul
      ((Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff)).pow 2)).add
      ((contDiff_const.mul imCLM.contDiff).mul
        (((Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff)).add
          (Real.contDiff_sin.comp (contDiff_const.mul imCLM.contDiff))).sub
          (imCLM.contDiff.mul (Real.contDiff_cos.comp (contDiff_const.mul imCLM.contDiff)))))
  exact (hnum.contDiffAt.div ex2Q_contDiff.contDiffAt (ex2_Q_pos z hz).ne').contDiffWithinAt

private lemma ex2S_contDiffOn : ContDiffOn ℝ 2 ex2S ex2Domain := by
  intro z hz
  have hnum : ContDiff ℝ 2 (fun η : ℂ ↦
      4 * η.im * Real.cos (2 * η.re) * Real.cos (2 * η.im) -
        2 * Real.cos (2 * η.re) * (Real.sin (2 * η.re) + Real.sin (2 * η.im))) :=
    (((contDiff_const.mul imCLM.contDiff).mul
      (Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul imCLM.contDiff))).sub
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff))).mul
        ((Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff)).add
          (Real.contDiff_sin.comp (contDiff_const.mul imCLM.contDiff))))
  exact ((contDiff_const.mul reCLM.contDiff).contDiffAt.add
    (hnum.contDiffAt.div ex2Q_contDiff.contDiffAt (ex2_Q_pos z hz).ne')).contDiffWithinAt

private lemma partial_ex2Theta {z : ℂ} (hz : z ∈ ex2Domain) :
    partialX ex2Theta z = 8 * z.im * Real.sin (2 * z.re) / ex2Q z ∧
    partialY ex2Theta z = 4 * Real.cos (2 * z.re) / ex2Q z ∧
    Real.sin (ex2Theta z) = 4 * z.im * Real.cos (2 * z.re) / ex2Q z ∧
    Real.cos (ex2Theta z) = (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) / ex2Q z := by
  have hc : Real.cos (2 * z.re) ≠ 0 := hz.1
  have hQ : ex2Q z ≠ 0 := (ex2_Q_pos z hz).ne'
  have hd_cos := hasDerivAt_cos_two_mul z.re
  have h2im : DifferentiableAt ℝ (fun ζ : ℂ ↦ 2 * ζ.im) z :=
    (differentiableAt_const 2).fun_mul differentiable_im.differentiableAt
  have hcos_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ Real.cos (2 * ζ.re)) z :=
    hd_cos.differentiableAt.comp z differentiable_re.differentiableAt
  have hd_div : DifferentiableAt ℝ (fun ζ : ℂ ↦ 2 * ζ.im / Real.cos (2 * ζ.re)) z := by
    simpa only [div_eq_mul_inv] using h2im.fun_mul (hcos_d.fun_inv hc)
  have hinner := (Real.hasDerivAt_arctan (2 * z.im / Real.cos (2 * z.re))).const_mul 2
  have h1u : 1 + (2 * z.im / Real.cos (2 * z.re)) ^ 2 = ex2Q z / Real.cos (2 * z.re) ^ 2 := by
    dsimp only [ex2Q]; field_simp [hc]; ring
  have hθx : partialX ex2Theta z = 8 * z.im * Real.sin (2 * z.re) / ex2Q z := by
    rw [show ex2Theta = fun ζ : ℂ ↦ (fun u : ℝ ↦ 2 * Real.arctan u)
          (2 * ζ.im / Real.cos (2 * ζ.re)) from rfl,
      partialX_comp_real_scalar hinner.differentiableAt hd_div, hinner.deriv,
      partialX_div h2im hcos_d hc,
      partialX_mul (differentiableAt_const 2) differentiable_im.differentiableAt,
      partialX_const, partialX_im, partialX_comp_re (fun x : ℝ ↦ Real.cos (2 * x)) z,
      hd_cos.deriv, h1u]
    field_simp [hc, hQ]; ring
  have hθy : partialY ex2Theta z = 4 * Real.cos (2 * z.re) / ex2Q z := by
    rw [show ex2Theta = fun ζ : ℂ ↦ (fun u : ℝ ↦ 2 * Real.arctan u)
          (2 * ζ.im / Real.cos (2 * ζ.re)) from rfl,
      partialY_comp_real_scalar hinner.differentiableAt hd_div, hinner.deriv,
      partialY_div h2im hcos_d hc,
      partialY_mul (differentiableAt_const 2) differentiable_im.differentiableAt,
      partialY_const, partialY_im, partialY_comp_re (fun x : ℝ ↦ Real.cos (2 * x)) z, h1u]
    field_simp [hc, hQ]; ring
  have hsq : Real.sqrt (1 + (2 * z.im / Real.cos (2 * z.re)) ^ 2) ^ 2 =
      ex2Q z / Real.cos (2 * z.re) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), h1u]
  refine ⟨hθx, hθy, ?_, ?_⟩
  · dsimp only [ex2Theta]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc (2 : ℝ), div_mul_div_comm,
      mul_one, ← sq, hsq]
    field_simp [hc, hQ]; ring
  · dsimp only [ex2Theta]
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq]
    dsimp only [ex2Q]; field_simp [hc, hQ]; ring

private lemma partial_ex2W {z : ℂ} (hz : z ∈ ex2Domain) :
    partialX ex2W z = 4 * Real.cos (2 * z.re) *
      (Real.cos (2 * z.im) + 2 * z.im * Real.sin (2 * z.im)) / (ex2D z ^ 2 - ex2N z ^ 2) ∧
    partialY ex2W z = 2 * (Real.cos (2 * z.re) ^ 2 + 4 * z.im ^ 2 - 2 -
      2 * Real.sin (2 * z.re) * Real.sin (2 * z.im)) / (ex2D z ^ 2 - ex2N z ^ 2) := by
  have hD : 0 < ex2D z := hz.2.1
  have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz.2.2
  have h1 : 0 < 1 + ex2N z / ex2D z := by
    rw [one_add_div hD.ne']; exact div_pos (by nlinarith) hD
  have h2 : 0 < 1 - ex2N z / ex2D z := by
    rw [one_sub_div hD.ne']; exact div_pos (by nlinarith) hD
  have hNd : DifferentiableAt ℝ ex2N z := ex2N_contDiff.differentiable two_ne_zero z
  have hDd : DifferentiableAt ℝ ex2D z := ex2D_contDiff.differentiable two_ne_zero z
  have hdiv_d : DifferentiableAt ℝ (fun ζ : ℂ ↦ ex2N ζ / ex2D ζ) z := by
    simpa only [div_eq_mul_inv] using hNd.fun_mul (hDd.fun_inv hD.ne')
  have hd_quot : HasDerivAt (fun t : ℝ ↦ (1 + t) / (1 - t))
      ((1 * (1 - ex2N z / ex2D z) - (1 + ex2N z / ex2D z) * (-1)) /
        (1 - ex2N z / ex2D z) ^ 2) (ex2N z / ex2D z) := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (ex2N z / ex2D z) := by
      simpa using (hasDerivAt_id' (ex2N z / ex2D z)).const_add (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (ex2N z / ex2D z) := by
      simpa using (hasDerivAt_id' (ex2N z / ex2D z)).const_sub (1 : ℝ)
    exact hnum.fun_div hden h2.ne'
  have hd_comp : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t)))
      (((1 * (1 - ex2N z / ex2D z) - (1 + ex2N z / ex2D z) * (-1)) /
        (1 - ex2N z / ex2D z) ^ 2) / ((1 + ex2N z / ex2D z) / (1 - ex2N z / ex2D z)))
      (ex2N z / ex2D z) := hd_quot.log (div_pos h1 h2).ne'
  have hlog_d : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t)))
      (ex2N z / ex2D z) := hd_comp.differentiableAt
  have hd_log : deriv (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t))) (ex2N z / ex2D z) =
      2 / (1 - (ex2N z / ex2D z) ^ 2) := by
    rw [hd_comp.deriv, div_pow, one_sub_div (pow_ne_zero 2 hD.ne'), one_add_div hD.ne',
      one_sub_div hD.ne']
    have hD2N2 : ex2D z ^ 2 - ex2N z ^ 2 ≠ 0 := hDN.ne'
    have hDpN : ex2D z + ex2N z ≠ 0 := by nlinarith
    have hDmN : ex2D z - ex2N z ≠ 0 := by nlinarith
    field_simp [hD.ne', hDpN, hDmN, hD2N2]; ring
  have hNx : partialX ex2N z = 2 * Real.cos z.im * Real.cos (2 * z.re) := by
    have hslice : (fun x : ℝ ↦ ex2N ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦
        Real.cos z.im * (Real.sin (2 * x) - 2 * z.im) + Real.sin z.im := by
      ext x; simp [ex2N]
    rw [partialX_eq_deriv hNd, hslice]
    have hd := (((hasDerivAt_sin_two_mul z.re).sub_const (2 * z.im)).const_mul
      (Real.cos z.im)).add_const (Real.sin z.im)
    rw [hd.deriv]; ring
  have hDx : partialX ex2D z = 2 * Real.cos (2 * z.re) * Real.sin z.im := by
    have hslice : (fun x : ℝ ↦ ex2D ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦
        Real.cos z.im + (2 * z.im + Real.sin (2 * x)) * Real.sin z.im := by
      ext x; simp [ex2D]
    rw [partialX_eq_deriv hDd, hslice]
    have hd := ((hasDerivAt_sin_two_mul z.re).const_add (2 * z.im) |>.mul_const
      (Real.sin z.im)).const_add (Real.cos z.im)
    rw [hd.deriv]
  have hNy : partialY ex2N z =
      -Real.sin z.im * (Real.sin (2 * z.re) - 2 * z.im) - Real.cos z.im := by
    have hslice : (fun y : ℝ ↦ ex2N ((z.re : ℂ) + (y : ℂ) * I)) = fun y : ℝ ↦
        Real.cos y * (Real.sin (2 * z.re) - 2 * y) + Real.sin y := by
      ext y; simp [ex2N]
    rw [partialY_eq_deriv hNd, hslice]
    have hd := ((Real.hasDerivAt_cos z.im).fun_mul
      (((hasDerivAt_id' z.im).const_mul (2 : ℝ)).const_sub (Real.sin (2 * z.re)))).fun_add
      (Real.hasDerivAt_sin z.im)
    rw [hd.deriv]; ring
  have hDy : partialY ex2D z =
      Real.sin z.im + (2 * z.im + Real.sin (2 * z.re)) * Real.cos z.im := by
    have hslice : (fun y : ℝ ↦ ex2D ((z.re : ℂ) + (y : ℂ) * I)) = fun y : ℝ ↦
        Real.cos y + (2 * y + Real.sin (2 * z.re)) * Real.sin y := by
      ext y; simp [ex2D]
    rw [partialY_eq_deriv hDd, hslice]
    have hd := (Real.hasDerivAt_cos z.im).fun_add
      ((((hasDerivAt_id' z.im).const_mul (2 : ℝ)).add_const (Real.sin (2 * z.re))).fun_mul
        (Real.hasDerivAt_sin z.im))
    rw [hd.deriv]; ring
  refine ⟨?_, ?_⟩
  · rw [show ex2W = fun ζ : ℂ ↦
          (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t))) (ex2N ζ / ex2D ζ) from rfl,
      partialX_comp_real_scalar hlog_d hdiv_d, hd_log, partialX_div hNd hDd hD.ne', hNx, hDx,
      div_pow, one_sub_div (pow_ne_zero 2 hD.ne')]
    field_simp [hD.ne', hDN.ne']
    dsimp only [ex2N, ex2D]
    rw [Real.cos_two_mul' z.im, Real.sin_two_mul z.im]; ring
  · rw [show ex2W = fun ζ : ℂ ↦
          (fun t : ℝ ↦ Real.log ((1 + t) / (1 - t))) (ex2N ζ / ex2D ζ) from rfl,
      partialY_comp_real_scalar hlog_d hdiv_d, hd_log, partialY_div hNd hDd hD.ne', hNy, hDy,
      div_pow, one_sub_div (pow_ne_zero 2 hD.ne')]
    field_simp [hD.ne', hDN.ne']
    dsimp only [ex2N, ex2D]
    have hx : Real.cos (2 * z.re) ^ 2 + Real.sin (2 * z.re) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hy : Real.cos z.im ^ 2 + Real.sin z.im ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [Real.sin_two_mul z.im]
    linear_combination (4 * z.im ^ 2 - 1 - Real.sin (2 * z.re) ^ 2) * hy - hx

/-- **Example 3 Bäcklund verification (Section 4, Eqs. `\label{ThetaEx2}`–`\label{WEx2}`)**:
`(ex2W, ex2Theta)` is a `C²` Bäcklund pair on `ex2Domain`, so `ex2W` solves `Δ w = 2 sinh(2 w)` and
`ex2Theta` solves `Δ θ = -2 sin(2 θ)` on `ex2Domain`. -/
theorem isSinhSineBacklundPairOn_ex2 :
    IsSinhSineBacklundPairOn ex2Domain ex2W ex2Theta := by
  refine ⟨isOpen_ex2Domain, ex2W_contDiffOn.of_le one_le_two,
    ex2Theta_contDiffOn.of_le one_le_two, fun z hz ↦ ?_⟩
  obtain ⟨hwx, hwy⟩ := partial_ex2W hz
  obtain ⟨hθx, hθy, hsinθ, hcosθ⟩ := partial_ex2Theta hz
  have hD : 0 < ex2D z := hz.2.1
  have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz.2.2
  have hQ : ex2Q z ≠ 0 := (ex2_Q_pos z hz).ne'
  have hsh_w : Real.sinh (ex2W z) = 2 * ex2N z * ex2D z / (ex2D z ^ 2 - ex2N z ^ 2) := by
    rw [sinh_eq_two_mul_tanh_half_div, ex2_tanh_half_W hz]
    field_simp [hD.ne', hDN.ne']
  have hch_w : Real.cosh (ex2W z) = (ex2D z ^ 2 + ex2N z ^ 2) / (ex2D z ^ 2 - ex2N z ^ 2) := by
    rw [cosh_eq_one_add_tanh_half_div, ex2_tanh_half_W hz]
    field_simp [hD.ne', hDN.ne']
  rw [hwx, hwy, hθx, hθy, hsh_w, hch_w, hsinθ, hcosθ]
  refine ⟨?_, ?_⟩
  · field_simp [hDN.ne', hQ]
    have h1 := ex2_D_sq_sub_N_sq z
    have h2 := ex2_N_mul_D z
    dsimp only [ex2Q]
    linear_combination -Real.cos (2 * z.re) * h1 + z.im * Real.cos (2 * z.re) * h2
  · field_simp [hDN.ne', hQ]
    have h1 := ex2_D_sq_sub_N_sq z
    have h2 := ex2_D_sq_add_N_sq z
    have hx : Real.cos (2 * z.re) ^ 2 + Real.sin (2 * z.re) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    dsimp only [ex2Q]
    linear_combination 8 * z.im * Real.sin (2 * z.re) * h1 +
      2 * (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) * h2 + 32 * z.im ^ 2 * hx

/-- `ex2W` solves `Δ w = 2 sinh(2 w)` on `ex2Domain` (Example 3, Eq. `\label{WEx2}`). -/
theorem isSinhGordonSolOn_ex2W : IsSinhGordonSolOn 2 ex2Domain ex2W :=
  isSinhSineBacklundPairOn_ex2.isSinhGordonSolOn ex2W_contDiffOn ex2Theta_contDiffOn

/-- `ex2Theta` solves `Δ θ = -2 sin(2 θ)` on `ex2Domain` (Example 3, Eq. `\label{ThetaEx2}`). -/
theorem isSineGordonSolOn_ex2Theta : IsSineGordonSolOn 2 ex2Domain ex2Theta :=
  isSinhSineBacklundPairOn_ex2.isSineGordonSolOn ex2W_contDiffOn ex2Theta_contDiffOn

/-- **Erratum counterexample for Section 1 Eq. (2) (`main.tex` line 69)**:
`ex2Theta` solves `IsSineGordonSolOn 2 ex2Domain ex2Theta` (`Δ θ = -2 sin(2 θ)`), and therefore
fails `IsSineGordonSolOn (-2) ex2Domain ex2Theta` (`Δ θ = +2 sin(2 θ)`, printed with `l = -2` on
line 69), tested at `z₀ = (1 / 4 : ℝ) * I ∈ ex2Domain`. -/
theorem not_isSineGordonSolOn_neg_two_ex2Theta :
    ¬ IsSineGordonSolOn (-2) ex2Domain ex2Theta := by
  intro hsg
  let z₀ : ℂ := ((1 / 4 : ℝ) : ℂ) * I
  have hz₀_re : z₀.re = 0 := by simp [z₀]
  have hz₀_im : z₀.im = 1 / 4 := by simp [z₀]
  have hcos_12 : 1 / 2 < Real.cos (1 / 2) := by
    have hlt := Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_gt_three] : (1 / 2 : ℝ) < Real.pi / 3)
    simpa [Real.cos_pi_div_three] using hlt
  have hsin_12 : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hz₀ : z₀ ∈ ex2Domain := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hz₀_re, mul_zero, Real.cos_zero]; exact one_ne_zero
    · dsimp only [ex2D]; rw [hz₀_re, hz₀_im, mul_zero, Real.sin_zero, add_zero]
      have hcos_14 : 0 < Real.cos (1 / 4) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hsin_14 : 0 < Real.sin (1 / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      positivity
    · rw [hz₀_re, hz₀_im, mul_zero, Real.cos_zero, Real.sin_zero, one_pow, mul_one, zero_add]
      norm_num; linarith
  have hpos := isSineGordonSolOn_ex2Theta.2.2 z₀ hz₀
  have hneg := hsg.2.2 z₀ hz₀
  have hsin0 : Real.sin (2 * ex2Theta z₀) = 0 := by linarith
  have hθ_val : ex2Theta z₀ = 2 * Real.arctan (1 / 2) := by
    dsimp only [ex2Theta]
    rw [hz₀_re, hz₀_im, mul_zero, Real.cos_zero, div_one]; norm_num
  have hsin_val : Real.sin (2 * ex2Theta z₀) = 24 / 25 := by
    rw [hθ_val]
    have hsq : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ^ 2 = 5 / 4 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    rw [Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul', Real.sin_arctan, Real.cos_arctan]
    have h1 : ((1 / 2 : ℝ) / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) ^ 2 = 1 / 5 := by
      rw [div_pow, hsq]; norm_num
    have h2 : (1 / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) ^ 2 = 4 / 5 := by
      rw [div_pow, one_pow, hsq]; norm_num
    have h3 : 2 * ((1 / 2 : ℝ) / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) *
        (1 / Real.sqrt (1 + (1 / 2 : ℝ) ^ 2)) = 4 / 5 := by
      rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, hsq]; norm_num
    rw [h1, h2, h3]; norm_num
  linarith

private lemma partial_ex2R_and_S {z : ℂ} (hz : z ∈ ex2Domain) :
    partialX ex2R z = 8 * z.im * Real.cos (2 * z.re) * (ex2D z ^ 2 + ex2N z ^ 2) / ex2Q z ^ 2 ∧
    partialY ex2R z =
      4 * (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) * ex2N z * ex2D z / ex2Q z ^ 2 ∧
    partialX ex2S z = -2 * (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) *
      (ex2D z ^ 2 + ex2N z ^ 2) / ex2Q z ^ 2 ∧
    partialY ex2S z = 16 * z.im * Real.cos (2 * z.re) * ex2N z * ex2D z / ex2Q z ^ 2 := by
  have hQ : ex2Q z ≠ 0 := (ex2_Q_pos z hz).ne'
  let AR : ℂ → ℝ := fun ζ ↦
    Real.cos (2 * ζ.im) * Real.cos (2 * ζ.re) ^ 2 +
      4 * ζ.im * (Real.sin (2 * ζ.re) + Real.sin (2 * ζ.im) - ζ.im * Real.cos (2 * ζ.im))
  let BS : ℂ → ℝ := fun ζ ↦
    4 * ζ.im * Real.cos (2 * ζ.re) * Real.cos (2 * ζ.im) -
      2 * Real.cos (2 * ζ.re) * (Real.sin (2 * ζ.re) + Real.sin (2 * ζ.im))
  have hAR_cd : ContDiff ℝ 2 AR :=
    ((Real.contDiff_cos.comp (contDiff_const.mul imCLM.contDiff)).mul
      ((Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff)).pow 2)).add
      ((contDiff_const.mul imCLM.contDiff).mul
        (((Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff)).add
          (Real.contDiff_sin.comp (contDiff_const.mul imCLM.contDiff))).sub
          (imCLM.contDiff.mul (Real.contDiff_cos.comp (contDiff_const.mul imCLM.contDiff)))))
  have hBS_cd : ContDiff ℝ 2 BS :=
    (((contDiff_const.mul imCLM.contDiff).mul
      (Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul imCLM.contDiff))).sub
      ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul reCLM.contDiff))).mul
        ((Real.contDiff_sin.comp (contDiff_const.mul reCLM.contDiff)).add
          (Real.contDiff_sin.comp (contDiff_const.mul imCLM.contDiff))))
  have hARd : DifferentiableAt ℝ AR z := hAR_cd.differentiable two_ne_zero z
  have hBSd : DifferentiableAt ℝ BS z := hBS_cd.differentiable two_ne_zero z
  have hQd : DifferentiableAt ℝ ex2Q z := ex2Q_contDiff.differentiable two_ne_zero z
  have hARx : partialX AR z =
      4 * Real.cos (2 * z.re) * (2 * z.im - Real.sin (2 * z.re) * Real.cos (2 * z.im)) := by
    have hslice : (fun x : ℝ ↦ AR ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦
        Real.cos (2 * z.im) * Real.cos (2 * x) ^ 2 +
          4 * z.im * (Real.sin (2 * x) + Real.sin (2 * z.im) - z.im * Real.cos (2 * z.im)) := by
      ext x; simp [AR]
    rw [partialX_eq_deriv hARd, hslice]
    have hd := (((hasDerivAt_cos_two_mul z.re).fun_pow 2).const_mul (Real.cos (2 * z.im))).fun_add
      ((((hasDerivAt_sin_two_mul z.re).add_const (Real.sin (2 * z.im))).sub_const
        (z.im * Real.cos (2 * z.im))).const_mul (4 * z.im))
    rw [hd.deriv]; simp only [Nat.cast_ofNat]; ring
  have hARy : partialY AR z =
      4 * Real.sin (2 * z.re) +
        2 * Real.sin (2 * z.im) * (2 - Real.cos (2 * z.re) ^ 2 + 4 * z.im ^ 2) := by
    have hslice : (fun y : ℝ ↦ AR ((z.re : ℂ) + (y : ℂ) * I)) = fun y : ℝ ↦
        Real.cos (2 * y) * Real.cos (2 * z.re) ^ 2 +
          4 * y * (Real.sin (2 * z.re) + Real.sin (2 * y) - y * Real.cos (2 * y)) := by
      ext y; simp [AR]
    rw [partialY_eq_deriv hARd, hslice]
    have hd := ((hasDerivAt_cos_two_mul z.im).mul_const (Real.cos (2 * z.re) ^ 2)).fun_add
      (((hasDerivAt_id' z.im).const_mul (4 : ℝ)).fun_mul
        ((((hasDerivAt_sin_two_mul z.im).const_add (Real.sin (2 * z.re))).fun_sub
          ((hasDerivAt_id' z.im).fun_mul (hasDerivAt_cos_two_mul z.im)))))
    rw [hd.deriv]; ring
  have hBSx : partialX BS z =
      -8 * z.im * Real.sin (2 * z.re) * Real.cos (2 * z.im) +
        4 * Real.sin (2 * z.re) * (Real.sin (2 * z.re) + Real.sin (2 * z.im)) -
        4 * Real.cos (2 * z.re) ^ 2 := by
    have hslice : (fun x : ℝ ↦ BS ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦
        4 * z.im * Real.cos (2 * x) * Real.cos (2 * z.im) -
          2 * Real.cos (2 * x) * (Real.sin (2 * x) + Real.sin (2 * z.im)) := by
      ext x; simp [BS]
    rw [partialX_eq_deriv hBSd, hslice]
    have hdc := hasDerivAt_cos_two_mul z.re
    have hd := ((hdc.const_mul (4 * z.im)).mul_const (Real.cos (2 * z.im))).fun_sub
      ((hdc.const_mul (2 : ℝ)).fun_mul
        ((hasDerivAt_sin_two_mul z.re).add_const (Real.sin (2 * z.im))))
    rw [hd.deriv]; ring
  have hBSy : partialY BS z = -8 * z.im * Real.cos (2 * z.re) * Real.sin (2 * z.im) := by
    have hslice : (fun y : ℝ ↦ BS ((z.re : ℂ) + (y : ℂ) * I)) = fun y : ℝ ↦
        4 * y * Real.cos (2 * z.re) * Real.cos (2 * y) -
          2 * Real.cos (2 * z.re) * (Real.sin (2 * z.re) + Real.sin (2 * y)) := by
      ext y; simp [BS]
    rw [partialY_eq_deriv hBSd, hslice]
    have hd := ((((hasDerivAt_id' z.im).const_mul (4 : ℝ)).mul_const
      (Real.cos (2 * z.re))).fun_mul (hasDerivAt_cos_two_mul z.im)).fun_sub
      (((hasDerivAt_sin_two_mul z.im).const_add (Real.sin (2 * z.re))).const_mul
        (2 * Real.cos (2 * z.re)))
    rw [hd.deriv]; ring
  have hQx : partialX ex2Q z = -4 * Real.cos (2 * z.re) * Real.sin (2 * z.re) := by
    have hslice : (fun x : ℝ ↦ ex2Q ((x : ℂ) + (z.im : ℂ) * I)) = fun x : ℝ ↦
        4 * z.im ^ 2 + Real.cos (2 * x) ^ 2 := by ext x; simp [ex2Q]
    rw [partialX_eq_deriv hQd, hslice]
    have hd := ((hasDerivAt_cos_two_mul z.re).fun_pow 2).const_add (4 * z.im ^ 2)
    rw [hd.deriv]; simp only [Nat.cast_ofNat]; ring
  have hQy : partialY ex2Q z = 8 * z.im := by
    have hslice : (fun y : ℝ ↦ ex2Q ((z.re : ℂ) + (y : ℂ) * I)) = fun y : ℝ ↦
        4 * y ^ 2 + Real.cos (2 * z.re) ^ 2 := by ext y; simp [ex2Q]
    rw [partialY_eq_deriv hQd, hslice]
    have hd := (((hasDerivAt_id' z.im).fun_pow 2).const_mul (4 : ℝ)).add_const
      (Real.cos (2 * z.re) ^ 2)
    rw [hd.deriv]; simp only [Nat.cast_ofNat]; ring
  have hx : Real.cos (2 * z.re) ^ 2 + Real.sin (2 * z.re) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hD2N2 := ex2_D_sq_add_N_sq z
  have hND4 := ex2_N_mul_D z
  have h2re : DifferentiableAt ℝ (fun ζ : ℂ ↦ 2 * ζ.re) z :=
    (differentiableAt_const 2).fun_mul differentiable_re.differentiableAt
  have hBSQ : DifferentiableAt ℝ (fun ζ : ℂ ↦ BS ζ / ex2Q ζ) z := by
    simpa only [div_eq_mul_inv] using hBSd.fun_mul (hQd.fun_inv hQ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show ex2R = fun ζ : ℂ ↦ AR ζ / ex2Q ζ from rfl,
      partialX_div hARd hQd hQ, hARx, hQx]
    field_simp [hQ]; dsimp only [AR, ex2Q]
    linear_combination
      -8 * z.im * Real.cos (2 * z.re) * hD2N2 + 16 * z.im * Real.cos (2 * z.re) * hx
  · rw [show ex2R = fun ζ : ℂ ↦ AR ζ / ex2Q ζ from rfl,
      partialY_div hARd hQd hQ, hARy, hQy]
    field_simp [hQ]; dsimp only [AR, ex2Q]
    linear_combination -(Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) * hND4
  · rw [show ex2S = fun ζ : ℂ ↦ 2 * ζ.re + BS ζ / ex2Q ζ from rfl,
      partialX_add h2re hBSQ,
      partialX_mul (differentiableAt_const 2) differentiable_re.differentiableAt,
      partialX_const, partialX_re, partialX_div hBSd hQd hQ, hBSx, hQx]
    field_simp [hQ]; dsimp only [BS, ex2Q]
    repeat rw [show z.re * 2 = 2 * z.re from mul_comm _ _]
    linear_combination 2 * (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) * hD2N2 -
      4 * (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) * hx
  · rw [show ex2S = fun ζ : ℂ ↦ 2 * ζ.re + BS ζ / ex2Q ζ from rfl,
      partialY_add h2re hBSQ,
      partialY_mul (differentiableAt_const 2) differentiable_re.differentiableAt,
      partialY_const, partialY_re, partialY_div hBSd hQd hQ, hBSy, hQy]
    field_simp [hQ]; dsimp only [BS, ex2Q]
    repeat rw [show z.re * 2 = 2 * z.re from mul_comm _ _]
    linear_combination -4 * z.im * Real.cos (2 * z.re) * hND4

private lemma wirtinger_ex2Map {z : ℂ} (hz : z ∈ ex2Domain) :
    planarWirtingerDeriv ex2Map z =
      ((ex2D z + ex2N z) ^ 2 / ex2Q z ^ 2 : ℝ) *
        ((4 * z.im * Real.cos (2 * z.re) : ℝ) -
          ((Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2 : ℝ) : ℂ) * I) ∧
    planarWirtingerDerivBar ex2Map z =
      ((ex2D z - ex2N z) ^ 2 / ex2Q z ^ 2 : ℝ) *
        ((4 * z.im * Real.cos (2 * z.re) : ℝ) -
          ((Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2 : ℝ) : ℂ) * I) := by
  have hQ : ex2Q z ≠ 0 := (ex2_Q_pos z hz).ne'
  have hRd : DifferentiableAt ℝ ex2R z :=
    (ex2R_contDiffOn.contDiffAt (isOpen_ex2Domain.mem_nhds hz)).differentiableAt two_ne_zero
  have hSd : DifferentiableAt ℝ ex2S z :=
    (ex2S_contDiffOn.contDiffAt (isOpen_ex2Domain.mem_nhds hz)).differentiableAt two_ne_zero
  have hRc : DifferentiableAt ℝ (fun ζ : ℂ ↦ (ex2R ζ : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hRd
  have hSc : DifferentiableAt ℝ (fun ζ : ℂ ↦ (ex2S ζ : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z hSd
  have hux : partialX ex2Map z =
      ((partialX ex2R z : ℝ) : ℂ) + ((partialX ex2S z : ℝ) : ℂ) * I := by
    change partialX (fun ζ ↦ (ex2R ζ : ℂ) + (ex2S ζ : ℂ) * I) z = _
    rw [partialX_add hRc (hSc.fun_mul (differentiableAt_const I)), partialX_ofReal_comp hRd,
      partialX_mul hSc (differentiableAt_const I), partialX_ofReal_comp hSd,
      partialX_const, mul_zero, add_zero]
  have huy : partialY ex2Map z =
      ((partialY ex2R z : ℝ) : ℂ) + ((partialY ex2S z : ℝ) : ℂ) * I := by
    change partialY (fun ζ ↦ (ex2R ζ : ℂ) + (ex2S ζ : ℂ) * I) z = _
    rw [partialY_add hRc (hSc.fun_mul (differentiableAt_const I)), partialY_ofReal_comp hRd,
      partialY_mul hSc (differentiableAt_const I), partialY_ofReal_comp hSd,
      partialY_const, mul_zero, add_zero]
  obtain ⟨hRx, hRy, hSx, hSy⟩ := partial_ex2R_and_S hz
  have hQ_c : (ex2Q z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ
  refine ⟨?_, ?_⟩
  · rw [planarWirtingerDeriv_eq_partial, hux, huy, hRx, hRy, hSx, hSy]
    push_cast; field_simp [hQ_c]; ring_nf; simp only [I_sq]; ring
  · rw [planarWirtingerDerivBar_eq_partial, hux, huy, hRx, hRy, hSx, hSy]
    push_cast; field_simp [hQ_c]; ring_nf; simp only [I_sq]; ring

/-- **Example 3 Beltrami correspondence (Section 4)**:
on `ex2Domain`, `ex2Map` corresponds to `ex2W` (`∂_{\bar z} u / ∂_z u = e^{-2 w}`). -/
theorem correspondsToSinhGordonOn_ex2Map :
    CorrespondsToSinhGordonOn ex2Domain ex2W ex2Map := by
  rw [correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq]
  intro z hz
  obtain ⟨huz, hubar⟩ := wirtinger_ex2Map hz
  have hD : 0 < ex2D z := hz.2.1
  have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz.2.2
  have hDpN : 0 < ex2D z + ex2N z := by nlinarith
  have hDmN : 0 < ex2D z - ex2N z := by nlinarith
  have hQ_ne : ex2Q z ≠ 0 := (ex2_Q_pos z hz).ne'
  have hdir_ne : ((4 * z.im * Real.cos (2 * z.re) : ℝ) -
      ((Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2 : ℝ) : ℂ) * I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [sub_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, zero_re, sub_im, mul_im, add_zero, zero_sub, neg_eq_zero, zero_im] at hre him
    have hsum_sq : (4 * z.im * Real.cos (2 * z.re)) ^ 2 +
        (Real.cos (2 * z.re) ^ 2 - 4 * z.im ^ 2) ^ 2 = ex2Q z ^ 2 := by
      dsimp only [ex2Q]; ring
    rw [hre, him] at hsum_sq
    norm_num at hsum_sq
    exact hQ_ne (sq_eq_zero_iff.mp hsum_sq.symm)
  have huz_ne : planarWirtingerDeriv ex2Map z ≠ 0 := by
    rw [huz]
    refine mul_ne_zero (ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hDpN.ne')
      (pow_ne_zero 2 hQ_ne))) hdir_ne
  refine ⟨huz_ne, ?_⟩
  have hexp_w : Real.exp (-2 * ex2W z) = (ex2D z - ex2N z) ^ 2 / (ex2D z + ex2N z) ^ 2 := by
    have h1 : 0 < 1 + ex2N z / ex2D z := by rw [one_add_div hD.ne']; exact div_pos hDpN hD
    have h2 : 0 < 1 - ex2N z / ex2D z := by rw [one_sub_div hD.ne']; exact div_pos hDmN hD
    have h2log : -2 * ex2W z =
        Real.log (((1 - ex2N z / ex2D z) / (1 + ex2N z / ex2D z)) ^ 2) := by
      rw [Real.log_pow, Real.log_div h2.ne' h1.ne']
      dsimp only [ex2W]; rw [Real.log_div h1.ne' h2.ne']; push_cast; ring
    rw [h2log, Real.exp_log (pow_pos (div_pos h2 h1) 2)]
    field_simp [hD.ne', hDpN.ne']
  rw [huz, hubar, hexp_w]
  push_cast
  have hDpN_c : ((ex2D z : ℂ) + (ex2N z : ℂ)) ≠ 0 := by exact_mod_cast hDpN.ne'
  have hQ_c : (ex2Q z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ_ne
  field_simp [hDpN_c, hQ_c]

/-- `ex2Map` maps `ex2Domain` into `ex2TargetSet = {w : ℂ | 0 < w.re}`. -/
theorem mapsTo_ex2Map_ex2TargetSet : MapsTo ex2Map ex2Domain ex2TargetSet := by
  intro z hz
  change 0 < (ex2Map z).re
  simp only [ex2Map, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]
  exact div_pos hz.2.2 (ex2_Q_pos z hz)

/-- **Example 3 harmonic map theorem (Section 4)**:
on `ex2RegularDomain = {z ∈ ex2Domain | ex2N z ≠ 0}`, `ex2Map` is a normalized-Hopf (`Λ = 1`)
harmonic map into `ex2TargetSet = {w : ℂ | 0 < w.re}` equipped with the curvature `-1`
isothermal conformal factor `ex2TargetConformalExp`. -/
theorem isIsothermalHarmonicMapOn_ex2Map :
    IsIsothermalHarmonicMapOn {z ∈ ex2Domain | ex2N z ≠ 0}
      ex2TargetSet ex2TargetConformalExp ex2Map := by
  set Ω₁ := {z ∈ ex2Domain | ex2N z ≠ 0}
  have hΩ₁ : IsOpen Ω₁ :=
    isOpen_ex2Domain.inter (isOpen_ne.preimage (ex2N_contDiff.continuous))
  have hu2 : ContDiffOn ℝ 2 ex2Map Ω₁ :=
    ((ofRealCLM.contDiff.comp_contDiffOn ex2R_contDiffOn).add
      ((ofRealCLM.contDiff.comp_contDiffOn ex2S_contDiffOn).mul contDiffOn_const)).mono
      fun _ hz ↦ hz.1
  have hV : IsOpen ex2TargetSet := isOpen_lt continuous_const continuous_re
  have hF2 : ContDiffOn ℝ 2 ex2TargetConformalExp ex2TargetSet := fun w hw ↦
    (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hw.ne').comp w
      reCLM.contDiff.contDiffAt)).contDiffWithinAt
  refine isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds hΩ₁ hV
    (mapsTo_ex2Map_ex2TargetSet.mono_left fun _ hz ↦ hz.1) hu2 hF2
    (correspondsToSinhGordonOn_ex2Map.mono fun _ hz ↦ hz.1)
    (fun z ⟨hz_dom, hN_ne⟩ hw0 ↦ ?_) (fun z ⟨hz_dom, _⟩ ↦ ?_)
  · have hth := ex2_tanh_half_W hz_dom
    rw [hw0, zero_div, Real.tanh_zero] at hth
    exact hN_ne ((div_eq_zero_iff.mp hth.symm).resolve_right hz_dom.2.1.ne')
  · obtain ⟨huz, hubar⟩ := wirtinger_ex2Map hz_dom
    have hD : 0 < ex2D z := hz_dom.2.1
    have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz_dom.2.2
    have hQ_ne : ex2Q z ≠ 0 := (ex2_Q_pos z hz_dom).ne'
    have hR_pos : 0 < (ex2Map z).re := mapsTo_ex2Map_ex2TargetSet hz_dom
    have hR_eq : (ex2Map z).re = (ex2D z ^ 2 - ex2N z ^ 2) / ex2Q z := by
      simp only [ex2Map, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, ex2R]
      rw [ex2_D_sq_sub_N_sq]
    have hexp : Real.exp (ex2TargetConformalExp (ex2Map z)) = ((ex2Map z).re ^ 2)⁻¹ := by
      have hlp : 2 * Real.log (ex2Map z).re = Real.log ((ex2Map z).re ^ 2) := by
        rw [Real.log_pow]; norm_num
      dsimp only [ex2TargetConformalExp]
      rw [show (-2 : ℝ) * Real.log (ex2Map z).re = -(2 * Real.log (ex2Map z).re) by ring,
        Real.exp_neg, hlp, Real.exp_log (pow_pos hR_pos 2)]
    rw [isothermalHopfDiff_eq_mul_conj, hexp, hR_eq, huz, hubar]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
    push_cast
    have hDN_c : ((ex2D z : ℂ) ^ 2 - (ex2N z : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hDN.ne'
    have hQ_c : (ex2Q z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ_ne
    have hex2Q_c : (ex2Q z : ℂ) = 4 * (z.im : ℂ) ^ 2 + Complex.cos (2 * (z.re : ℂ)) ^ 2 := by
      dsimp only [ex2Q]; push_cast; ring
    field_simp [hDN_c, hQ_c]
    rw [hex2Q_c]; ring_nf; simp only [I_sq]; ring

/-- **Example 3 target metric curvature `-1` (Section 4, Eq. `\label{metric2}`)**:
`ex2MetricE = 4 cosh²(ex2W)` and `ex2MetricG = 4 sinh²(ex2W)` on `ex2Domain`, and the target
metric Eq. has constant Gaussian curvature `-1` wherever `ex2N z ≠ 0`. -/
theorem orthogonalCurvature2D_ex2Metric_eq_neg_one {z : ℂ} (hz : z ∈ ex2Domain)
    (hN_ne : ex2N z ≠ 0) :
    ex2MetricE z = 4 * Real.cosh (ex2W z) ^ 2 ∧
    ex2MetricG z = 4 * Real.sinh (ex2W z) ^ 2 ∧
    orthogonalCurvature2D ex2MetricE ex2MetricG z = -1 := by
  have hE_eq : ∀ ζ ∈ ex2Domain, ex2MetricE ζ = 4 * Real.cosh (ex2W ζ) ^ 2 := by
    intro ζ hζ
    have hD : 0 < ex2D ζ := hζ.2.1
    have hDN : 0 < ex2D ζ ^ 2 - ex2N ζ ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hζ.2.2
    have hch : Real.cosh (ex2W ζ) = (ex2D ζ ^ 2 + ex2N ζ ^ 2) / (ex2D ζ ^ 2 - ex2N ζ ^ 2) := by
      rw [cosh_eq_one_add_tanh_half_div, ex2_tanh_half_W hζ]; field_simp [hD.ne', hDN.ne']
    rw [hch]
    dsimp only [ex2MetricE]
    have hcos4 : Real.cos (4 * ζ.re) = 2 * Real.cos (2 * ζ.re) ^ 2 - 1 := by
      rw [show (4 : ℝ) * ζ.re = 2 * (2 * ζ.re) by ring, Real.cos_two_mul]
    have hnum_id : 3 + 8 * ζ.im ^ 2 - Real.cos (4 * ζ.re) +
        4 * Real.sin (2 * ζ.re) * (Real.sin (2 * ζ.im) - 2 * ζ.im * Real.cos (2 * ζ.im)) =
        2 * (ex2D ζ ^ 2 + ex2N ζ ^ 2) := by
      rw [hcos4, ex2_D_sq_add_N_sq]; ring
    have hden_id : Real.cos (2 * ζ.im) * (1 - 8 * ζ.im ^ 2 + Real.cos (4 * ζ.re)) +
        8 * ζ.im * (Real.sin (2 * ζ.re) + Real.sin (2 * ζ.im)) =
        2 * (ex2D ζ ^ 2 - ex2N ζ ^ 2) := by
      rw [hcos4, ex2_D_sq_sub_N_sq]; ring
    rw [hnum_id, hden_id]
    field_simp [hDN.ne']
  have hG_eq : ∀ ζ ∈ ex2Domain, ex2MetricG ζ = 4 * Real.sinh (ex2W ζ) ^ 2 := by
    intro ζ hζ
    have hD : 0 < ex2D ζ := hζ.2.1
    have hDN : 0 < ex2D ζ ^ 2 - ex2N ζ ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hζ.2.2
    have hsh : Real.sinh (ex2W ζ) = 2 * ex2N ζ * ex2D ζ / (ex2D ζ ^ 2 - ex2N ζ ^ 2) := by
      rw [sinh_eq_two_mul_tanh_half_div, ex2_tanh_half_W hζ]; field_simp [hD.ne', hDN.ne']
    rw [hsh]
    dsimp only [ex2MetricG]
    have hcos4 : Real.cos (4 * ζ.re) = 2 * Real.cos (2 * ζ.re) ^ 2 - 1 := by
      rw [show (4 : ℝ) * ζ.re = 2 * (2 * ζ.re) by ring, Real.cos_two_mul]
    have hnum_id : 8 * ζ.im * Real.cos (2 * ζ.im) - 4 * Real.sin (2 * ζ.re) +
        Real.sin (2 * ζ.im) * (8 * ζ.im ^ 2 + Real.cos (4 * ζ.re) - 3) =
        -4 * ex2N ζ * ex2D ζ := by
      rw [hcos4]; linarith [ex2_N_mul_D ζ]
    have hden_id : Real.cos (2 * ζ.im) * (1 - 8 * ζ.im ^ 2 + Real.cos (4 * ζ.re)) +
        8 * ζ.im * (Real.sin (2 * ζ.re) + Real.sin (2 * ζ.im)) =
        2 * (ex2D ζ ^ 2 - ex2N ζ ^ 2) := by
      rw [hcos4, ex2_D_sq_sub_N_sq]; ring
    rw [hnum_id, hden_id]
    field_simp [hDN.ne']; ring
  refine ⟨hE_eq z hz, hG_eq z hz, ?_⟩
  have hw_sol := isSinhGordonSolOn_ex2W
  have hw2 : ContDiffAt ℝ 2 ex2W z := hw_sol.2.1.contDiffAt (isOpen_ex2Domain.mem_nhds hz)
  have hD : 0 < ex2D z := hz.2.1
  have hDN : 0 < ex2D z ^ 2 - ex2N z ^ 2 := by rw [ex2_D_sq_sub_N_sq]; exact hz.2.2
  have hsh_ne : Real.sinh (ex2W z) ≠ 0 := by
    rw [sinh_eq_two_mul_tanh_half_div, ex2_tanh_half_W hz]
    have h1t : 1 - (ex2N z / ex2D z) ^ 2 ≠ 0 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 hD.ne')]
      exact div_ne_zero hDN.ne' (pow_ne_zero 2 hD.ne')
    exact div_ne_zero (mul_ne_zero two_ne_zero (div_ne_zero hN_ne hD.ne')) h1t
  have hcurv := sinhGordonPullbackCurvature_eq_neg_one hw2 (hw_sol.2.2 z hz) hsh_ne
  have hev_innerX : (fun ζ ↦ partialX ex2MetricG ζ /
        Real.sqrt (ex2MetricE ζ * ex2MetricG ζ)) =ᶠ[𝓝 z]
      fun ζ ↦ partialX (fun η ↦ 4 * Real.sinh (ex2W η) ^ 2) ζ /
        Real.sqrt ((4 * Real.cosh (ex2W ζ) ^ 2) * (4 * Real.sinh (ex2W ζ) ^ 2)) := by
    filter_upwards [isOpen_ex2Domain.mem_nhds hz] with ζ hζ
    have hev_G' : ex2MetricG =ᶠ[𝓝 ζ] fun η ↦ 4 * Real.sinh (ex2W η) ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_ex2Domain.mem_nhds hζ) hG_eq
    rw [hE_eq ζ hζ, hG_eq ζ hζ, eventuallyEq_partialX hev_G']
  have hev_innerY : (fun ζ ↦ partialY ex2MetricE ζ /
        Real.sqrt (ex2MetricE ζ * ex2MetricG ζ)) =ᶠ[𝓝 z]
      fun ζ ↦ partialY (fun η ↦ 4 * Real.cosh (ex2W η) ^ 2) ζ /
        Real.sqrt ((4 * Real.cosh (ex2W ζ) ^ 2) * (4 * Real.sinh (ex2W ζ) ^ 2)) := by
    filter_upwards [isOpen_ex2Domain.mem_nhds hz] with ζ hζ
    have hev_E' : ex2MetricE =ᶠ[𝓝 ζ] fun η ↦ 4 * Real.cosh (ex2W η) ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_ex2Domain.mem_nhds hζ) hE_eq
    rw [hE_eq ζ hζ, hG_eq ζ hζ, eventuallyEq_partialY hev_E']
  rw [orthogonalCurvature2D_apply, hE_eq z hz, hG_eq z hz,
    eventuallyEq_partialX hev_innerX, eventuallyEq_partialY hev_innerY]
  exact hcurv

end ExampleThreeRationalTrig

end Papers.arxiv_2212_09546
