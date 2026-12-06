module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14982.HopfNormalForm
public import Papers.arxiv_2205_14982.ModelAndPDE

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Closed-Form Athero Hopf Cubic Jet Formula and Spatiotemporal Reaction-Diffusion Dispersion

Formalization of the exact closed-form rational Guckenheimer–Holmes / MATCONT cubic Hopf
coefficient formula `atheroHopfCubicFormula` for the reduced planar atherosclerosis vector field
`reducedField`, together with the spatiotemporal reaction-diffusion linear dispersion relation,
exact equivalence to `TauCeti.PDE.IsDispersionRoot`, and uniform diffusive stability / absence of
Turing instability across Section 4 diffusivity regimes for Mukherjee, Muni, and Fatoyinbo,
*Dynamical Model of Mild Atherosclerosis: Applied Mathematical Aspects* (`arXiv:2205.14982`),
proved in Lean with standard axioms.

## Main declarations

* **Closed-form rational cubic jet formula for `reducedField`**: `RationalJet10`, `RationalJet7`,
  `rationalJetCoeffs`, `rationalJetDerivs`, `atheroHopfCubicFormula`,
  `atheroHopfCubicFormula_def`, `canonicalHopfCubicCoeff_reducedField_eq`.
* **Spatiotemporal reaction-diffusion dispersion & diffusive stability**:
  `atheroDispersionTrace`, `atheroDispersionDet`, `IsAtheroDispersionRoot`,
  `isAtheroDispersionRoot_def`, `isAtheroDispersionRoot_iff`,
  `isAtheroDispersionRoot_iff_tauCeti`, `isAtheroDispersionRoot_zero_iff_charpoly`,
  `atheroDispersion_hurwitz_of_D2_le_D1`, `atheroDispersion_hurwitz_symmNeumann`,
  `atheroDispersionTrace_strictAnti_diffusivity`, `atheroDispersion_section4_regimes`.

## Source correspondence

* `Athero.tex`:
  - Section 3.2 (Bifurcation analysis), first Lyapunov coefficient `α = Re(c₁(0))` at Hopf
    bifurcation: `atheroHopfCubicFormula`, `canonicalHopfCubicCoeff_reducedField_eq`.
  - Section 4 (Spatiotemporal dynamics), Section 4.2 (`d₁, d₂` parameter regimes `(10⁻⁴, 10⁻⁵)`,
    `(10⁻², 10⁻⁴)`, `(10⁻¹, 10⁻³)` on `[-L, L]`), and Section 5 (Physical interpretation):
    `atheroDispersionTrace`, `atheroDispersionDet`, `IsAtheroDispersionRoot`,
    `isAtheroDispersionRoot_iff_tauCeti`, `atheroDispersion_hurwitz_of_D2_le_D1`,
    `atheroDispersion_hurwitz_symmNeumann`, `atheroDispersionTrace_strictAnti_diffusivity`,
    `atheroDispersion_section4_regimes`.
-/

public section

namespace Papers.arxiv_2205_14982

open Filter Matrix Metric ODE Set
open scoped ContDiff NNReal Topology

/-! ### 1. Closed-Form Cubic Jet Formula for `reducedField` -/

/-- Ten bivariate Taylor jet coefficients `(p₀₀, …, p₀₃)` up to total degree 3. -/
@[ext]
structure RationalJet10 where
  /-- Constant coefficient `p₀₀`. -/
  p00 : ℝ
  /-- Linear `u` coefficient `p₁₀`. -/
  p10 : ℝ
  /-- Linear `w` coefficient `p₀₁`. -/
  p01 : ℝ
  /-- Quadratic `u²` coefficient `p₂₀`. -/
  p20 : ℝ
  /-- Mixed bilinear `u w` coefficient `p₁₁`. -/
  p11 : ℝ
  /-- Quadratic `w²` coefficient `p₀₂`. -/
  p02 : ℝ
  /-- Cubic `u³` coefficient `p₃₀`. -/
  p30 : ℝ
  /-- Mixed cubic `u² w` coefficient `p₂₁`. -/
  p21 : ℝ
  /-- Mixed cubic `u w²` coefficient `p₁₂`. -/
  p12 : ℝ
  /-- Cubic `w³` coefficient `p₀₃`. -/
  p03 : ℝ

/-- Seven 2nd- and 3rd-order partial derivatives extracted from a degree-3 planar Taylor jet. -/
@[ext]
structure RationalJet7 where
  /-- Second pure `u`-partial derivative `g_{uu}(0, 0)`. -/
  g20 : ℝ
  /-- Mixed second partial derivative `g_{uw}(0, 0)`. -/
  g11 : ℝ
  /-- Second pure `w`-partial derivative `g_{ww}(0, 0)`. -/
  g02 : ℝ
  /-- Third pure `u`-partial derivative `g_{uuu}(0, 0)`. -/
  g30 : ℝ
  /-- Mixed third partial derivative `g_{uuw}(0, 0)`. -/
  g21 : ℝ
  /-- Mixed third partial derivative `g_{uww}(0, 0)`. -/
  g12 : ℝ
  /-- Third pure `w`-partial derivative `g_{www}(0, 0)`. -/
  g03 : ℝ

/-- Exact degree-3 bivariate Taylor coefficients of `(n₀₀ + n₁₀ u + n₀₁ w + n₂₀ u² + n₁₁ u w) /
(D₀ (1 + l₁ u + l₂ w + q₁ u² + q₂ u w))` at `(0, 0)`. -/
@[expose] noncomputable def rationalJetCoeffs (D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁ : ℝ) :
    RationalJet10 :=
  let p₀₀ := n₀₀ / D₀
  let p₁₀ := n₁₀ / D₀ - l₁ * p₀₀
  let p₀₁ := n₀₁ / D₀ - l₂ * p₀₀
  let p₂₀ := n₂₀ / D₀ - (l₁ * p₁₀ + q₁ * p₀₀)
  let p₁₁ := n₁₁ / D₀ - (l₁ * p₀₁ + l₂ * p₁₀ + q₂ * p₀₀)
  let p₀₂ := -(l₂ * p₀₁)
  let p₃₀ := -(l₁ * p₂₀ + q₁ * p₁₀)
  let p₂₁ := -(l₁ * p₁₁ + l₂ * p₂₀ + q₁ * p₀₁ + q₂ * p₁₀)
  let p₁₂ := -(l₁ * p₀₂ + l₂ * p₁₁ + q₂ * p₀₁)
  let p₀₃ := -(l₂ * p₀₂)
  ⟨p₀₀, p₁₀, p₀₁, p₂₀, p₁₁, p₀₂, p₃₀, p₂₁, p₁₂, p₀₃⟩

/-- The 2nd- and 3rd-order partial derivatives extracted from `rationalJetCoeffs`. -/
@[expose] noncomputable def rationalJetDerivs (D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁ : ℝ) :
    RationalJet7 :=
  let c := rationalJetCoeffs D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁
  ⟨2 * c.p20, c.p11, 2 * c.p02, 6 * c.p30, 2 * c.p21, 2 * c.p12, 6 * c.p03⟩

/-- Exact closed-form rational Guckenheimer–Holmes cubic Hopf coefficient
`canonicalHopfCubicCoeff (hopfTransformedField (reducedField p) (m₀, M₀) a₁₁ a₁₂ om) om`
for `reducedField p` at `(m₀, M₀)` with parameters `(a₁₁, a₁₂, om)`. -/
@[expose] noncomputable def atheroHopfCubicFormula (p : AtheroParams) (m₀ M₀ a₁₁ a₁₂ om : ℝ) : ℝ :=
  let α := -a₁₁ / a₁₂
  let β := -om / a₁₂
  let D₀ := reducedDenom p m₀ M₀
  let l₁ := (M₀ * p.e + 1 + p.d + (p.f + m₀) * p.e * α) / D₀
  let l₂ := (p.f + m₀) * p.e * β / D₀
  let q₁ := p.e * α / D₀
  let q₂ := p.e * β / D₀
  let k₁ := p.a * p.d / (1 + p.σ)
  let n1_00 := k₁ * m₀ ^ 2
  let n1_10 := 2 * k₁ * m₀
  let n1_01 := (0 : ℝ)
  let n1_20 := k₁
  let n1_11 := (0 : ℝ)
  let k₂ := -p.b * p.d
  let n2_00 := k₂ * m₀ * M₀
  let n2_10 := k₂ * (M₀ + m₀ * α)
  let n2_01 := k₂ * m₀ * β
  let n2_20 := k₂ * α
  let n2_11 := k₂ * β
  let ng_00 := -(a₁₁ * n1_00 + a₁₂ * n2_00) / om
  let ng_10 := -(a₁₁ * n1_10 + a₁₂ * n2_10) / om
  let ng_01 := -(a₁₁ * n1_01 + a₁₂ * n2_01) / om
  let ng_20 := -(a₁₁ * n1_20 + a₁₂ * n2_20) / om
  let ng_11 := -(a₁₁ * n1_11 + a₁₂ * n2_11) / om
  let d1 := rationalJetDerivs D₀ l₁ l₂ q₁ q₂ n1_00 n1_10 n1_01 n1_20 n1_11
  let d2 := rationalJetDerivs D₀ l₁ l₂ q₁ q₂ ng_00 ng_10 ng_01 ng_20 ng_11
  ((d1.g30 + d1.g12 + d2.g21 + d2.g03) +
    (d1.g11 * (d1.g20 + d1.g02) - d2.g11 * (d2.g20 + d2.g02) -
      d1.g20 * d2.g20 + d1.g02 * d2.g02) / om) / 16

/-- Defining equation for `atheroHopfCubicFormula`. -/
theorem atheroHopfCubicFormula_def (p : AtheroParams) (m₀ M₀ a₁₁ a₁₂ om : ℝ) :
    atheroHopfCubicFormula p m₀ M₀ a₁₁ a₁₂ om =
      let α := -a₁₁ / a₁₂
      let β := -om / a₁₂
      let D₀ := reducedDenom p m₀ M₀
      let l₁ := (M₀ * p.e + 1 + p.d + (p.f + m₀) * p.e * α) / D₀
      let l₂ := (p.f + m₀) * p.e * β / D₀
      let q₁ := p.e * α / D₀
      let q₂ := p.e * β / D₀
      let k₁ := p.a * p.d / (1 + p.σ)
      let n1_00 := k₁ * m₀ ^ 2
      let n1_10 := 2 * k₁ * m₀
      let n1_01 := (0 : ℝ)
      let n1_20 := k₁
      let n1_11 := (0 : ℝ)
      let k₂ := -p.b * p.d
      let n2_00 := k₂ * m₀ * M₀
      let n2_10 := k₂ * (M₀ + m₀ * α)
      let n2_01 := k₂ * m₀ * β
      let n2_20 := k₂ * α
      let n2_11 := k₂ * β
      let ng_00 := -(a₁₁ * n1_00 + a₁₂ * n2_00) / om
      let ng_10 := -(a₁₁ * n1_10 + a₁₂ * n2_10) / om
      let ng_01 := -(a₁₁ * n1_01 + a₁₂ * n2_01) / om
      let ng_20 := -(a₁₁ * n1_20 + a₁₂ * n2_20) / om
      let ng_11 := -(a₁₁ * n1_11 + a₁₂ * n2_11) / om
      let d1 := rationalJetDerivs D₀ l₁ l₂ q₁ q₂ n1_00 n1_10 n1_01 n1_20 n1_11
      let d2 := rationalJetDerivs D₀ l₁ l₂ q₁ q₂ ng_00 ng_10 ng_01 ng_20 ng_11
      ((d1.g30 + d1.g12 + d2.g21 + d2.g03) +
        (d1.g11 * (d1.g20 + d1.g02) - d2.g11 * (d2.g20 + d2.g02) -
          d1.g20 * d2.g20 + d1.g02 * d2.g02) / om) / 16 := rfl

private lemma pderiv_rational_linear_add {g : ℝ × ℝ → ℝ}
    {D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁ b₀₀ b₁₀ b₀₁ : ℝ}
    (hD₀ : D₀ ≠ 0)
    (hg : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), g p =
      (b₀₀ + b₁₀ * p.1 + b₀₁ * p.2) +
        (n₀₀ + n₁₀ * p.1 + n₀₁ * p.2 + n₂₀ * p.1 ^ 2 + n₁₁ * p.1 * p.2) /
          (D₀ * (1 + l₁ * p.1 + l₂ * p.2 + q₁ * p.1 ^ 2 + q₂ * p.1 * p.2))) :
    let d := rationalJetDerivs D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁
    pderiv20 g = d.g20 ∧ pderiv11 g = d.g11 ∧ pderiv02 g = d.g02 ∧
      pderiv30 g = d.g30 ∧ pderiv21 g = d.g21 ∧ pderiv12 g = d.g12 ∧ pderiv03 g = d.g03 := by
  let c := rationalJetCoeffs D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁
  let den : ℝ × ℝ → ℝ := fun p ↦
    D₀ * (1 + l₁ * p.1 + l₂ * p.2 + q₁ * p.1 ^ 2 + q₂ * p.1 * p.2)
  have hden_cont : ContinuousAt den (0, 0) := by
    dsimp only [den]; fun_prop
  have hden0 : den (0, 0) ≠ 0 := by
    dsimp only [den]; simp [hD₀]
  have hden_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), den p ≠ 0 :=
    hden_cont.eventually_ne hden0
  let s₄₀ : ℝ × ℝ → ℝ := fun p ↦
    -(D₀ * (l₁ * c.p30 + q₁ * c.p20 + q₁ * c.p30 * p.1 + (q₁ * c.p21 + q₂ * c.p30) * p.2))
  let s₃₁ : ℝ × ℝ → ℝ := fun p ↦
    -(D₀ * (l₁ * c.p21 + l₂ * c.p30 + q₁ * c.p11 + q₂ * c.p20 +
      (q₁ * c.p12 + q₂ * c.p21) * p.2))
  let s₂₂ : ℝ × ℝ → ℝ := fun p ↦
    -(D₀ * (l₁ * c.p12 + l₂ * c.p21 + q₁ * c.p02 + q₂ * c.p11 +
      (q₁ * c.p03 + q₂ * c.p12) * p.2))
  let s₁₃ : ℝ × ℝ → ℝ := fun p ↦
    -(D₀ * (l₁ * c.p03 + l₂ * c.p12 + q₂ * c.p02 + q₂ * c.p03 * p.2))
  let s₀₄ : ℝ × ℝ → ℝ := fun _ ↦ -(D₀ * (l₂ * c.p03))
  let a₄₀ : ℝ × ℝ → ℝ := fun p ↦ s₄₀ p / den p
  let a₃₁ : ℝ × ℝ → ℝ := fun p ↦ s₃₁ p / den p
  let a₂₂ : ℝ × ℝ → ℝ := fun p ↦ s₂₂ p / den p
  let a₁₃ : ℝ × ℝ → ℝ := fun p ↦ s₁₃ p / den p
  let a₀₄ : ℝ × ℝ → ℝ := fun p ↦ s₀₄ p / den p
  have hden_c3 : ContDiffAt ℝ 3 den (0, 0) := by
    dsimp only [den]; fun_prop
  have ha₄₀ : ContDiffAt ℝ 3 a₄₀ (0, 0) :=
    (by dsimp only [s₄₀]; fun_prop : ContDiffAt ℝ 3 s₄₀ (0, 0)).div hden_c3 hden0
  have ha₃₁ : ContDiffAt ℝ 3 a₃₁ (0, 0) :=
    (by dsimp only [s₃₁]; fun_prop : ContDiffAt ℝ 3 s₃₁ (0, 0)).div hden_c3 hden0
  have ha₂₂ : ContDiffAt ℝ 3 a₂₂ (0, 0) :=
    (by dsimp only [s₂₂]; fun_prop : ContDiffAt ℝ 3 s₂₂ (0, 0)).div hden_c3 hden0
  have ha₁₃ : ContDiffAt ℝ 3 a₁₃ (0, 0) :=
    (by dsimp only [s₁₃]; fun_prop : ContDiffAt ℝ 3 s₁₃ (0, 0)).div hden_c3 hden0
  have ha₀₄ : ContDiffAt ℝ 3 a₀₄ (0, 0) :=
    contDiffAt_const.div hden_c3 hden0
  have hpoly : ∀ p : ℝ × ℝ,
      (n₀₀ + n₁₀ * p.1 + n₀₁ * p.2 + n₂₀ * p.1 ^ 2 + n₁₁ * p.1 * p.2) -
        den p * (c.p00 + c.p10 * p.1 + c.p01 * p.2 + c.p20 * p.1 ^ 2 + c.p11 * p.1 * p.2 +
          c.p02 * p.2 ^ 2 + c.p30 * p.1 ^ 3 + c.p21 * p.1 ^ 2 * p.2 +
          c.p12 * p.1 * p.2 ^ 2 + c.p03 * p.2 ^ 3) =
      p.1 ^ 4 * s₄₀ p + p.1 ^ 3 * p.2 * s₃₁ p + p.1 ^ 2 * p.2 ^ 2 * s₂₂ p +
        p.1 * p.2 ^ 3 * s₁₃ p + p.2 ^ 4 * s₀₄ p := fun p ↦ by
    dsimp only [den, s₄₀, s₃₁, s₂₂, s₁₃, s₀₄, c, rationalJetCoeffs]
    field_simp [hD₀]; ring
  have hg_split : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), g p =
      ((b₀₀ + c.p00) + (b₁₀ + c.p10) * p.1 + (b₀₁ + c.p01) * p.2 +
        c.p20 * p.1 ^ 2 + c.p11 * p.1 * p.2 + c.p02 * p.2 ^ 2 +
        c.p30 * p.1 ^ 3 + c.p21 * p.1 ^ 2 * p.2 + c.p12 * p.1 * p.2 ^ 2 +
        c.p03 * p.2 ^ 3) +
      (p.1 ^ 4 * a₄₀ p + p.1 ^ 3 * p.2 * a₃₁ p + p.1 ^ 2 * p.2 ^ 2 * a₂₂ p +
        p.1 * p.2 ^ 3 * a₁₃ p + p.2 ^ 4 * a₀₄ p) := by
    filter_upwards [hg, hden_ev] with p hp hdp
    rw [hp]
    have hmul := hpoly p
    dsimp only [a₄₀, a₃₁, a₂₂, a₁₃, a₀₄]
    have hrem_div : (p.1 ^ 4 * s₄₀ p + p.1 ^ 3 * p.2 * s₃₁ p + p.1 ^ 2 * p.2 ^ 2 * s₂₂ p +
        p.1 * p.2 ^ 3 * s₁₃ p + p.2 ^ 4 * s₀₄ p) / den p =
      p.1 ^ 4 * (s₄₀ p / den p) + p.1 ^ 3 * p.2 * (s₃₁ p / den p) +
        p.1 ^ 2 * p.2 ^ 2 * (s₂₂ p / den p) + p.1 * p.2 ^ 3 * (s₁₃ p / den p) +
        p.2 ^ 4 * (s₀₄ p / den p) := by ring
    rw [← hrem_div, ← hmul]
    have hdp' : den p ≠ 0 := hdp
    change (b₀₀ + b₁₀ * p.1 + b₀₁ * p.2) +
        (n₀₀ + n₁₀ * p.1 + n₀₁ * p.2 + n₂₀ * p.1 ^ 2 + n₁₁ * p.1 * p.2) / den p =
      ((b₀₀ + c.p00) + (b₁₀ + c.p10) * p.1 + (b₀₁ + c.p01) * p.2 + c.p20 * p.1 ^ 2 +
        c.p11 * p.1 * p.2 + c.p02 * p.2 ^ 2 + c.p30 * p.1 ^ 3 + c.p21 * p.1 ^ 2 * p.2 +
        c.p12 * p.1 * p.2 ^ 2 + c.p03 * p.2 ^ 3) +
      ((n₀₀ + n₁₀ * p.1 + n₀₁ * p.2 + n₂₀ * p.1 ^ 2 + n₁₁ * p.1 * p.2) -
        den p * (c.p00 + c.p10 * p.1 + c.p01 * p.2 + c.p20 * p.1 ^ 2 + c.p11 * p.1 * p.2 +
          c.p02 * p.2 ^ 2 + c.p30 * p.1 ^ 3 + c.p21 * p.1 ^ 2 * p.2 +
          c.p12 * p.1 * p.2 ^ 2 + c.p03 * p.2 ^ 3)) / den p
    field_simp [hdp']; ring
  obtain ⟨h20, h11, h02, h30, h21, h12, h03⟩ := pderiv_of_cubic_jet_add_pow_four g
    (b₀₀ + c.p00) (b₁₀ + c.p10) (b₀₁ + c.p01) c.p20 c.p11 c.p02 c.p30 c.p21 c.p12 c.p03
    a₄₀ a₃₁ a₂₂ a₁₃ a₀₄ ha₄₀ ha₃₁ ha₂₂ ha₁₃ ha₀₄ hg_split
  exact ⟨h20, h11, h02, h30, h21, h12, h03⟩

/-- **Closed-form rational Hopf cubic coefficient for `reducedField p`**: at any point
`(m₀, M₀) ∈ admissibleDom p` with `1 + p.σ ≠ 0`, `a₁₂ ≠ 0`, and `om ≠ 0`, the canonical cubic Hopf
coefficient of `hopfTransformedField (reducedField p) (m₀, M₀) a₁₁ a₁₂ om` equals the pure
rational expression `atheroHopfCubicFormula p m₀ M₀ a₁₁ a₁₂ om`. -/
theorem canonicalHopfCubicCoeff_reducedField_eq (p : AtheroParams) {m₀ M₀ a₁₁ a₁₂ om : ℝ}
    (hq : (m₀, M₀) ∈ admissibleDom p) (hσ : 1 + p.σ ≠ 0) (ha₁₂ : a₁₂ ≠ 0) (hom : om ≠ 0) :
    canonicalHopfCubicCoeff (hopfTransformedField (reducedField p) (m₀, M₀) a₁₁ a₁₂ om) om =
      atheroHopfCubicFormula p m₀ M₀ a₁₁ a₁₂ om := by
  let α : ℝ := -a₁₁ / a₁₂
  let β : ℝ := -om / a₁₂
  let D₀ : ℝ := reducedDenom p m₀ M₀
  have hD₀ : D₀ ≠ 0 := hq.2.2.ne'
  let l₁ : ℝ := (M₀ * p.e + 1 + p.d + (p.f + m₀) * p.e * α) / D₀
  let l₂ : ℝ := (p.f + m₀) * p.e * β / D₀
  let q₁ : ℝ := p.e * α / D₀
  let q₂ : ℝ := p.e * β / D₀
  let k₁ : ℝ := p.a * p.d / (1 + p.σ)
  let n1_00 := k₁ * m₀ ^ 2
  let n1_10 := 2 * k₁ * m₀
  let n1_01 := (0 : ℝ)
  let n1_20 := k₁
  let n1_11 := (0 : ℝ)
  let k₂ : ℝ := -p.b * p.d
  let n2_00 := k₂ * m₀ * M₀
  let n2_10 := k₂ * (M₀ + m₀ * α)
  let n2_01 := k₂ * m₀ * β
  let n2_20 := k₂ * α
  let n2_11 := k₂ * β
  let ng_00 := -(a₁₁ * n1_00 + a₁₂ * n2_00) / om
  let ng_10 := -(a₁₁ * n1_10 + a₁₂ * n2_10) / om
  let ng_01 := -(a₁₁ * n1_01 + a₁₂ * n2_01) / om
  let ng_20 := -(a₁₁ * n1_20 + a₁₂ * n2_20) / om
  let ng_11 := -(a₁₁ * n1_11 + a₁₂ * n2_11) / om
  have hchart_cont : ContinuousAt (hopfChart (m₀, M₀) a₁₁ a₁₂ om) (0, 0) := by
    rw [show hopfChart (m₀, M₀) a₁₁ a₁₂ om =
      fun uw : ℝ × ℝ ↦ (m₀ + uw.1, M₀ - (a₁₁ / a₁₂) * uw.1 - (om / a₁₂) * uw.2) from rfl]
    fun_prop
  have hchart_ev : ∀ᶠ uw in 𝓝 ((0 : ℝ), (0 : ℝ)),
      hopfChart (m₀, M₀) a₁₁ a₁₂ om uw ∈ admissibleDom p :=
    hchart_cont.tendsto.eventually (by
      rw [hopfChart_zero]
      exact (isOpen_admissibleDom p).mem_nhds hq)
  have hchart_den : ∀ uw : ℝ × ℝ,
      reducedDenom p (hopfChart (m₀, M₀) a₁₁ a₁₂ om uw).1
        (hopfChart (m₀, M₀) a₁₁ a₁₂ om uw).2 =
        D₀ * (1 + l₁ * uw.1 + l₂ * uw.2 + q₁ * uw.1 ^ 2 + q₂ * uw.1 * uw.2) := fun uw ↦ by
    dsimp only [l₁, l₂, q₁, q₂, α, β]
    simp only [hopfChart_def, reducedDenom_apply]
    field_simp [hD₀, ha₁₂]
    dsimp only [D₀]
    rw [reducedDenom_apply]
    ring
  have hG1_ev : ∀ᶠ uw in 𝓝 ((0 : ℝ), (0 : ℝ)),
      (hopfTransformedField (reducedField p) (m₀, M₀) a₁₁ a₁₂ om uw).1 =
        ((-(p.ε + p.c) * m₀) + (-(p.ε + p.c)) * uw.1 + 0 * uw.2) +
          (n1_00 + n1_10 * uw.1 + n1_01 * uw.2 + n1_20 * uw.1 ^ 2 + n1_11 * uw.1 * uw.2) /
            (D₀ * (1 + l₁ * uw.1 + l₂ * uw.2 + q₁ * uw.1 ^ 2 + q₂ * uw.1 * uw.2)) := by
    filter_upwards [hchart_ev] with uw hmem
    simp only [hopfTransformedField_def, reducedField_fst]
    rw [reducedField1_eq_div_reducedDenom hmem.1.ne' hmem.2.1.ne', hchart_den uw]
    simp only [hopfChart_def, n1_00, n1_10, n1_01, n1_20, n1_11, k₁]
    have hden_ne : D₀ * (1 + l₁ * uw.1 + l₂ * uw.2 + q₁ * uw.1 ^ 2 + q₂ * uw.1 * uw.2) ≠ 0 := by
      rw [← hchart_den uw]; exact hmem.2.2.ne'
    field_simp [hσ, hden_ne]; ring
  have hG2_ev : ∀ᶠ uw in 𝓝 ((0 : ℝ), (0 : ℝ)),
      (hopfTransformedField (reducedField p) (m₀, M₀) a₁₁ a₁₂ om uw).2 =
        ((-(a₁₁ * (-(p.ε + p.c) * m₀) + a₁₂ * (p.c * m₀)) / om) +
            (-(a₁₁ * (-(p.ε + p.c)) + a₁₂ * p.c) / om) * uw.1 + 0 * uw.2) +
          (ng_00 + ng_10 * uw.1 + ng_01 * uw.2 + ng_20 * uw.1 ^ 2 + ng_11 * uw.1 * uw.2) /
            (D₀ * (1 + l₁ * uw.1 + l₂ * uw.2 + q₁ * uw.1 ^ 2 + q₂ * uw.1 * uw.2)) := by
    filter_upwards [hchart_ev] with uw hmem
    simp only [hopfTransformedField_def]
    change -(a₁₁ * reducedField1 p (hopfChart (m₀, M₀) a₁₁ a₁₂ om uw).1
        (hopfChart (m₀, M₀) a₁₁ a₁₂ om uw).2 +
      a₁₂ * reducedField2 p (hopfChart (m₀, M₀) a₁₁ a₁₂ om uw).1
        (hopfChart (m₀, M₀) a₁₁ a₁₂ om uw).2) / om = _
    rw [reducedField1_eq_div_reducedDenom hmem.1.ne' hmem.2.1.ne',
      reducedField2_eq_div_reducedDenom hmem.1.ne' hmem.2.1.ne', hchart_den uw]
    simp only [hopfChart_def, ng_00, ng_10, ng_01, ng_20, ng_11, n1_00, n1_10, n1_01, n1_20,
      n1_11, n2_00, n2_10, n2_01, n2_20, n2_11, k₁, k₂, α, β]
    have hden_ne : D₀ * (1 + l₁ * uw.1 + l₂ * uw.2 + q₁ * uw.1 ^ 2 + q₂ * uw.1 * uw.2) ≠ 0 := by
      rw [← hchart_den uw]; exact hmem.2.2.ne'
    field_simp [hσ, hom, ha₁₂, hden_ne]; ring
  obtain ⟨e1_20, e1_11, e1_02, e1_30, _, e1_12, _⟩ := pderiv_rational_linear_add hD₀ hG1_ev
  obtain ⟨e2_20, e2_11, e2_02, _, e2_21, _, e2_03⟩ := pderiv_rational_linear_add hD₀ hG2_ev
  rw [canonicalHopfCubicCoeff_def, atheroHopfCubicFormula_def]
  dsimp only
  rw [e1_20, e1_11, e1_02, e1_30, e1_12, e2_20, e2_11, e2_02, e2_21, e2_03]

/-! ### 2. Spatiotemporal Reaction-Diffusion Dispersion & Diffusive Stability -/

/-- Trace coefficient `J.trace - κ * (D₁ + D₂)` of the linearized reaction-diffusion dispersion
relation at squared wavenumber `κ` and diffusion coefficients `D₁, D₂`. -/
@[expose] def atheroDispersionTrace (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) : ℝ :=
  J.trace - κ * (D₁ + D₂)

/-- Defining equation for `atheroDispersionTrace`. -/
theorem atheroDispersionTrace_def (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) :
    atheroDispersionTrace J D₁ D₂ κ = J.trace - κ * (D₁ + D₂) := rfl

/-- Evaluational simplification of `atheroDispersionTrace`. -/
@[simp, grind =] theorem atheroDispersionTrace_apply (J : Matrix (Fin 2) (Fin 2) ℝ)
    (D₁ D₂ κ : ℝ) :
    atheroDispersionTrace J D₁ D₂ κ = J.trace - κ * (D₁ + D₂) := rfl

/-- Determinant coefficient `D₁ * D₂ * κ ^ 2 - (D₁ * J 1 1 + D₂ * J 0 0) * κ + J.det` of the
linearized reaction-diffusion dispersion relation. -/
@[expose] def atheroDispersionDet (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) : ℝ :=
  D₁ * D₂ * κ ^ 2 - (D₁ * J 1 1 + D₂ * J 0 0) * κ + J.det

/-- Defining equation for `atheroDispersionDet`. -/
theorem atheroDispersionDet_def (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) :
    atheroDispersionDet J D₁ D₂ κ =
      D₁ * D₂ * κ ^ 2 - (D₁ * J 1 1 + D₂ * J 0 0) * κ + J.det := rfl

/-- Evaluational simplification of `atheroDispersionDet`. -/
@[simp, grind =] theorem atheroDispersionDet_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) :
    atheroDispersionDet J D₁ D₂ κ =
      D₁ * D₂ * κ ^ 2 - (D₁ * J 1 1 + D₂ * J 0 0) * κ + J.det := rfl

/-- Complex dispersion root predicate
`μ ^ 2 - atheroDispersionTrace J D₁ D₂ κ * μ + atheroDispersionDet J D₁ D₂ κ = 0`. -/
@[expose] def IsAtheroDispersionRoot (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) (μ : ℂ) : Prop :=
  μ ^ 2 - ((atheroDispersionTrace J D₁ D₂ κ : ℝ) : ℂ) * μ +
    ((atheroDispersionDet J D₁ D₂ κ : ℝ) : ℂ) = 0

/-- Defining equation for `IsAtheroDispersionRoot`. -/
theorem isAtheroDispersionRoot_def (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ κ : ℝ) (μ : ℂ) :
    IsAtheroDispersionRoot J D₁ D₂ κ μ =
      (μ ^ 2 - ((atheroDispersionTrace J D₁ D₂ κ : ℝ) : ℂ) * μ +
        ((atheroDispersionDet J D₁ D₂ κ : ℝ) : ℂ) = 0) := rfl

/-- Equivalence characterization for `IsAtheroDispersionRoot`. -/
@[simp, grind =] theorem isAtheroDispersionRoot_iff {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D₁ D₂ κ : ℝ} {μ : ℂ} :
    IsAtheroDispersionRoot J D₁ D₂ κ μ ↔
      μ ^ 2 - ((atheroDispersionTrace J D₁ D₂ κ : ℝ) : ℂ) * μ +
        ((atheroDispersionDet J D₁ D₂ κ : ℝ) : ℂ) = 0 := Iff.rfl

/-- **Exact bridge to `TauCeti.PDE.IsDispersionRoot`**: for `0 < D₁`, `IsAtheroDispersionRoot`
at `(D₁, D₂, κ)` coincides with `TauCeti.PDE.IsDispersionRoot` at diffusivity ratio `D₂ / D₁` and
rescaled squared wavenumber `D₁ * κ`. -/
theorem isAtheroDispersionRoot_iff_tauCeti {J : Matrix (Fin 2) (Fin 2) ℝ}
    {D₁ D₂ κ : ℝ} (hD₁ : 0 < D₁) (μ : ℂ) :
    IsAtheroDispersionRoot J D₁ D₂ κ μ ↔
      TauCeti.PDE.IsDispersionRoot J (D₂ / D₁) (D₁ * κ) μ := by
  have htr : atheroDispersionTrace J D₁ D₂ κ =
      TauCeti.PDE.dispersionAlpha J (D₂ / D₁) (D₁ * κ) := by
    rw [atheroDispersionTrace_apply, TauCeti.PDE.dispersionAlpha_apply]
    field_simp [hD₁.ne']
  have hdet : atheroDispersionDet J D₁ D₂ κ =
      TauCeti.PDE.dispersionBeta J (D₂ / D₁) (D₁ * κ) := by
    rw [atheroDispersionDet_apply, TauCeti.PDE.dispersionBeta_apply]
    field_simp [hD₁.ne']; ring
  rw [isAtheroDispersionRoot_iff, TauCeti.PDE.isDispersionRoot_iff, htr, hdet]

/-- At the spatially homogeneous Neumann mode `κ = 0`, `IsAtheroDispersionRoot` coincides with being
a root of `(J.map Complex.ofReal).charpoly`. -/
theorem isAtheroDispersionRoot_zero_iff_charpoly (J : Matrix (Fin 2) (Fin 2) ℝ) (D₁ D₂ : ℝ)
    (μ : ℂ) :
    IsAtheroDispersionRoot J D₁ D₂ 0 μ ↔
      (J.map Complex.ofReal).charpoly.eval μ = 0 := by
  rw [isAtheroDispersionRoot_iff, atheroDispersionTrace_apply, atheroDispersionDet_apply,
    ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_add]

/-- **Uniform Linear Diffusive Stability & Absence of Turing Instability**: whenever `J.trace < 0`,
`0 < J.det`, `0 ≤ J 0 0` (monocyte self-activation), and `0 < D₂ ≤ D₁`, then:
(a) `(J, D₂ / D₁)` is not Turing unstable, and
(b) for every `κ ≥ 0`, `atheroDispersionTrace J D₁ D₂ κ < 0`, `0 < atheroDispersionDet J D₁ D₂ κ`,
and every complex root `μ` of `IsAtheroDispersionRoot J D₁ D₂ κ μ` satisfies `μ.re < 0`. -/
theorem atheroDispersion_hurwitz_of_D2_le_D1 {J : Matrix (Fin 2) (Fin 2) ℝ} {D₁ D₂ : ℝ}
    (htr : J.trace < 0) (hdet : 0 < J.det) (h00 : 0 ≤ J 0 0) (hD₂ : 0 < D₂) (hle : D₂ ≤ D₁) :
    ¬ TauCeti.PDE.IsTuringUnstable J (D₂ / D₁) ∧
      ∀ κ ≥ 0, atheroDispersionTrace J D₁ D₂ κ < 0 ∧
        0 < atheroDispersionDet J D₁ D₂ κ ∧
        ∀ μ : ℂ, IsAtheroDispersionRoot J D₁ D₂ κ μ → μ.re < 0 := by
  have hD₁ : 0 < D₁ := hD₂.trans_le hle
  have hd_pos : 0 < D₂ / D₁ := div_pos hD₂ hD₁
  have hd_le : D₂ / D₁ ≤ 1 := (div_le_one hD₁).mpr hle
  rw [Matrix.trace_fin_two] at htr
  have h11_neg : J 1 1 < 0 := by linarith
  have hlin : D₁ * J 1 1 + D₂ * J 0 0 < 0 := by
    have hcmp1 : D₂ * J 1 1 < 0 := mul_neg_of_pos_of_neg hD₂ h11_neg
    have hcmp2 : D₁ * J 1 1 ≤ D₂ * J 1 1 := mul_le_mul_of_nonpos_right hle h11_neg.le
    have hcmp3 : D₂ * J 0 0 + D₂ * J 1 1 < 0 := by nlinarith
    linarith
  have hnot_turing : ¬ TauCeti.PDE.IsTuringUnstable J (D₂ / D₁) := by
    intro hT
    obtain ⟨_, _, _, hlin', _⟩ := TauCeti.PDE.isTuringUnstable_iff.mp hT
    have hmul : (D₂ / D₁) * J 0 0 + J 1 1 ≤ J 0 0 + J 1 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hd_le h00]
    linarith
  refine ⟨hnot_turing, fun κ hκ ↦ ?_⟩
  have htr_κ : atheroDispersionTrace J D₁ D₂ κ < 0 := by
    rw [atheroDispersionTrace_apply, Matrix.trace_fin_two]
    nlinarith [mul_nonneg hκ (add_pos hD₁ hD₂).le]
  have hdet_κ : 0 < atheroDispersionDet J D₁ D₂ κ := by
    rw [atheroDispersionDet_apply]
    have h1 : 0 ≤ D₁ * D₂ * κ ^ 2 := mul_nonneg (mul_nonneg hD₁.le hD₂.le) (sq_nonneg κ)
    have h2 : 0 ≤ -(D₁ * J 1 1 + D₂ * J 0 0) * κ := mul_nonneg (by linarith) hκ
    linarith
  refine ⟨htr_κ, hdet_κ, fun μ hμ ↦ ?_⟩
  rw [isAtheroDispersionRoot_iff] at hμ
  have hq := (ODE.forall_re_neg_of_quadratic_iff
    (-atheroDispersionTrace J D₁ D₂ κ) (atheroDispersionDet J D₁ D₂ κ)).mpr
    ⟨by linarith, hdet_κ⟩ μ
  refine hq ?_
  simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hμ

/-- Symmetric-interval Neumann mode specialization of uniform diffusive stability on `[-L, L]`:
for every `L > 0` and mode `n : ℕ` with squared wavenumber `κ = (n * π / (2 * L)) ^ 2`, every
dispersion root has strictly negative real part when `J.trace < 0`, `0 < J.det`, `0 ≤ J 0 0`, and
`0 < D₂ ≤ D₁`. -/
theorem atheroDispersion_hurwitz_symmNeumann {J : Matrix (Fin 2) (Fin 2) ℝ} {D₁ D₂ L : ℝ}
    (htr : J.trace < 0) (hdet : 0 < J.det) (h00 : 0 ≤ J 0 0) (hD₂ : 0 < D₂) (hle : D₂ ≤ D₁)
    (n : ℕ) :
    let κ : ℝ := ((n : ℝ) * Real.pi / (2 * L)) ^ 2
    atheroDispersionTrace J D₁ D₂ κ < 0 ∧
      0 < atheroDispersionDet J D₁ D₂ κ ∧
      ∀ μ : ℂ, IsAtheroDispersionRoot J D₁ D₂ κ μ → μ.re < 0 :=
  (atheroDispersion_hurwitz_of_D2_le_D1 htr hdet h00 hD₂ hle).2 _ (sq_nonneg _)

/-- **Strict monotonicity of nonconstant Neumann mode damping with respect to `(D₁, D₂)`**: for any
`L > 0` and nonconstant spatial mode `n ≥ 1` on `[-L, L]` (`κ_n = (n * π / (2 * L)) ^ 2 > 0`),
increasing `(D₁, D₂)` (`D₁ < D₁'` and `D₂ ≤ D₂'`) strictly decreases the dispersion trace
`atheroDispersionTrace`, whereas at the homogeneous mode `n = 0` (`κ_0 = 0`) the dispersion
relation is independent of `(D₁, D₂)`. -/
theorem atheroDispersionTrace_strictAnti_diffusivity (J : Matrix (Fin 2) (Fin 2) ℝ)
    {D₁ D₂ D₁' D₂' L : ℝ} (hL : 0 < L) (hD₁ : D₁ < D₁') (hD₂ : D₂ ≤ D₂') :
    (∀ n : ℕ, 1 ≤ n →
      atheroDispersionTrace J D₁' D₂' (((n : ℝ) * Real.pi / (2 * L)) ^ 2) <
        atheroDispersionTrace J D₁ D₂ (((n : ℝ) * Real.pi / (2 * L)) ^ 2)) ∧
      (atheroDispersionTrace J D₁' D₂' 0 = atheroDispersionTrace J D₁ D₂ 0 ∧
       atheroDispersionDet J D₁' D₂' 0 = atheroDispersionDet J D₁ D₂ 0) := by
  refine ⟨fun n hn ↦ ?_, by simp⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < ((n : ℝ) * Real.pi / (2 * L)) ^ 2 :=
    sq_pos_of_pos (div_pos (mul_pos hn_pos Real.pi_pos) (mul_pos two_pos hL))
  rw [atheroDispersionTrace_apply, atheroDispersionTrace_apply]
  nlinarith

/-- **Section 4 diffusivity regimes**: all three numerical parameter pairs of Section 4,
`(10⁻⁴, 10⁻⁵)`, `(10⁻², 10⁻⁴)`, and `(10⁻¹, 10⁻³)`, satisfy `0 < D₂ ≤ D₁`, exclude Turing
instability whenever `J.trace < 0`, `0 < J.det`, and `0 ≤ J 0 0`, and exhibit strictly stronger
nonconstant Neumann mode damping along the ordered hierarchy
`(10⁻⁴, 10⁻⁵) < (10⁻², 10⁻⁴) < (10⁻¹, 10⁻³)`. -/
theorem atheroDispersion_section4_regimes {J : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : J.trace < 0) (hdet : 0 < J.det) (h00 : 0 ≤ J 0 0) {L : ℝ} (hL : 0 < L) :
    (¬ TauCeti.PDE.IsTuringUnstable J ((1e-5 : ℝ) / 1e-4)) ∧
    (¬ TauCeti.PDE.IsTuringUnstable J ((1e-4 : ℝ) / 1e-2)) ∧
    (¬ TauCeti.PDE.IsTuringUnstable J ((1e-3 : ℝ) / 1e-1)) ∧
    (∀ κ ≥ 0, ∀ μ : ℂ,
      (IsAtheroDispersionRoot J 1e-4 1e-5 κ μ → μ.re < 0) ∧
      (IsAtheroDispersionRoot J 1e-2 1e-4 κ μ → μ.re < 0) ∧
      (IsAtheroDispersionRoot J 1e-1 1e-3 κ μ → μ.re < 0)) ∧
    (∀ n : ℕ, 1 ≤ n →
      let κ := ((n : ℝ) * Real.pi / (2 * L)) ^ 2
      atheroDispersionTrace J 1e-1 1e-3 κ < atheroDispersionTrace J 1e-2 1e-4 κ ∧
      atheroDispersionTrace J 1e-2 1e-4 κ < atheroDispersionTrace J 1e-4 1e-5 κ) := by
  have hA := atheroDispersion_hurwitz_of_D2_le_D1 htr hdet h00
    (D₁ := 1e-4) (D₂ := 1e-5) (by norm_num) (by norm_num)
  have hB := atheroDispersion_hurwitz_of_D2_le_D1 htr hdet h00
    (D₁ := 1e-2) (D₂ := 1e-4) (by norm_num) (by norm_num)
  have hC := atheroDispersion_hurwitz_of_D2_le_D1 htr hdet h00
    (D₁ := 1e-1) (D₂ := 1e-3) (by norm_num) (by norm_num)
  have hAB := (atheroDispersionTrace_strictAnti_diffusivity J (D₁ := 1e-4) (D₂ := 1e-5)
    (D₁' := 1e-2) (D₂' := 1e-4) hL (by norm_num) (by norm_num)).1
  have hBC := (atheroDispersionTrace_strictAnti_diffusivity J (D₁ := 1e-2) (D₂ := 1e-4)
    (D₁' := 1e-1) (D₂' := 1e-3) hL (by norm_num) (by norm_num)).1
  refine ⟨hA.1, hB.1, hC.1, fun κ hκ μ ↦
    ⟨(hA.2 κ hκ).2.2 μ, (hB.2 κ hκ).2.2 μ, (hC.2 κ hκ).2.2 μ⟩,
    fun n hn ↦ ⟨hBC n hn, hAB n hn⟩⟩

end Papers.arxiv_2205_14982

end
