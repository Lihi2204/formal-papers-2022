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

public import Papers.arxiv_2205_14982.AtheroHopfAndPDE
public import Papers.arxiv_2205_14982.LinearStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Parameter Bifurcation Analysis, General Hopf Formulas, and Stability Regimes

Formalization of the rational `Real.sqrt`-free Hopf first Lyapunov coefficient and MATCONT `α`
formulas, general `(d, e)` interior Jacobian and Hopf cubic formulas (`table1_gen_jac` and
`atheroHopfCubicFromDet_table1_gen`), the complete one-parameter (`b`) bifurcation and bistability
analysis at `d = 3, e = 1`, and the clinical (`b ≥ 1`) and benchmark spatiotemporal PDE stability
regimes of Mukherjee, Muni, and Fatoyinbo, *Dynamical Model of Mild Atherosclerosis: Applied
Mathematical Aspects* (`arXiv:2205.14982`), proved in Lean with standard axioms. In Region I
(`table1SaddleNodeB < b < table1HopfB`), the stable equilibrium is the monocyte-free boundary
branch `(0, M₁)` while `upperEquil` is an unstable focus/node prior to gaining local asymptotic
stability across the subcritical Hopf bifurcation at `table1HopfB`
(`table1_regionI_instability`, `table1_postHopf_bistability_and_pde`). The two-parameter `(b, d)`
codimension-two Bogdanov–Takens (`BT`) and Generalized Hopf (`GH`) bifurcations are formalized in
`CodimTwoBifurcation.lean`.

## Main declarations

* **Rational `Real.sqrt`-free Hopf cubic & MATCONT `α` formulas**: `atheroHopfCubicFromDet`,
  `atheroHopfCubicFromDet_def`, `atheroHopfCubicFormula_eq_fromDet`,
  `planarHopfCubicCoeff_reducedField_eq_fromDet`, `matcontHopfAlpha_reducedField_eq_fromDet`.
* **General `(d, e)` interior Jacobian & Hopf cubic formulas**: `table1_gen_jac`,
  `atheroHopfCubicFromDet_table1_gen`.
* **One-parameter (`b`) bifurcation analysis for `table1Params b 3 1`**: `table1EquilB`,
  `table1EquilMonocyte`, `table1Equil_pos_and_isEquil`, `table1SaddleNodeM`,
  `table1SaddleNodeM_mem_Ioo`, `table1SaddleNodeB`, `table1SaddleNodeB_eq`,
  `table1SaddleNodeB_mem_Ioo`, `strictAntiOn_table1EquilB`, `strictMonoOn_table1EquilB`,
  `table1_no_interior_equil_of_lt_saddleNodeB`, `table1_at_saddleNodeB`,
  `table1_two_equil_of_gt_saddleNodeB`, `table1TraceCubic`, `table1Equil_trace_and_det`,
  `table1TraceCubic_roots_factorization`, `table1NeutralSaddleM`, `table1NeutralSaddleB`,
  `table1_unique_neutralSaddle`, `table1NeutralSaddle_properties`, `table1HopfM`, `table1HopfB`,
  `table1_unique_hopfBifurcation`, `table1Hopf_properties`, `table1Hopf_matcontAlpha_eq_rat`,
  `table1Hopf_subcritical_bounds`, `table1_regionI_instability`,
  `defaultTable1Params_regionI_instability`, `table1_postHopf_bistability_and_pde`,
  `table1_clinical_and_benchmark_regimes`.

## Source correspondence

* `Athero.tex`:
  - Section 3.1 (`\label{ss22}`), phase-plane series (`\label{fig:TT_Pplane}`), Hopf and
    saddle-node eigenvalue continuation (`\label{fig:Hopfd3}`, `\label{fig:SNbifurcat}`):
    `table1SaddleNodeM`, `table1SaddleNodeB`, `table1TraceCubic`, `table1HopfM`, `table1HopfB`,
    `table1_postHopf_bistability_and_pde`, `table1_clinical_and_benchmark_regimes`.
  - Section 3.2 (`\label{sec:bifurcation}`), MATCONT one-parameter continuation
    (`\label{fig:1pard=3}`, `\label{table:codim2sym}`) and general `(d, e)` interior Jacobian and
    Hopf cubic formulas supporting the two-parameter `(b, d)` codimension-two `BT` and `GH`
    analysis in `CodimTwoBifurcation.lean`: `atheroHopfCubicFromDet`,
    `matcontHopfAlpha_reducedField_eq_fromDet`, `table1_gen_jac`,
    `atheroHopfCubicFromDet_table1_gen`, `table1NeutralSaddleM`, `table1NeutralSaddleB`,
    `table1Hopf_matcontAlpha_eq_rat`, `table1Hopf_subcritical_bounds`, `table1_regionI_instability`.
  - Section 4 (`\label{s3}`) and Section 5 (`\label{s4}`), spatiotemporal PDE parameter values
    `b ∈ {0.25, 0.5, 0.51, 0.55, 0.8, 2.0}` and clinical regime `b ≥ 1`:
    `table1_postHopf_bistability_and_pde`, `table1_clinical_and_benchmark_regimes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14982

open Filter Matrix Metric ODE Polynomial Set
open scoped ContDiff NNReal Topology

/-! ### 1. `Real.sqrt`-Free Rational Hopf Cubic Coefficient & MATCONT Alpha Formula -/

/-- Purely rational (`Real.sqrt`-free) Guckenheimer–Holmes cubic Hopf coefficient for
`reducedField p` at `(m₀, M₀)` expressed directly in terms of `omSq = ω ^ 2`, dividing only by
`reducedDenom p m₀ M₀`, `1 + p.σ`, `a₁₂`, `omSq`, and `16`. -/
noncomputable def atheroHopfCubicFromDet (p : AtheroParams) (m₀ M₀ a₁₁ a₁₂ omSq : ℝ) : ℝ :=
  let α := -a₁₁ / a₁₂; let β₁ := -1 / a₁₂; let D₀ := reducedDenom p m₀ M₀
  let l₁ := (M₀ * p.e + 1 + p.d + (p.f + m₀) * p.e * α) / D₀
  let l₂₁ := (p.f + m₀) * p.e * β₁ / D₀
  let q₁ := p.e * α / D₀; let q₂₁ := p.e * β₁ / D₀; let k₁ := p.a * p.d / (1 + p.σ)
  let n1_00 := k₁ * m₀ ^ 2; let n1_10 := 2 * k₁ * m₀; let n1_20 := k₁
  let p1_00 := n1_00 / D₀; let p1_10 := n1_10 / D₀ - l₁ * p1_00; let p1_01_1 := -(l₂₁ * p1_00)
  let p1_20 := n1_20 / D₀ - (l₁ * p1_10 + q₁ * p1_00)
  let p1_11_1 := -(l₁ * p1_01_1 + l₂₁ * p1_10 + q₂₁ * p1_00); let p1_02_2 := -(l₂₁ * p1_01_1)
  let p1_30 := -(l₁ * p1_20 + q₁ * p1_10)
  let p1_12_2 := -(l₁ * p1_02_2 + l₂₁ * p1_11_1 + q₂₁ * p1_01_1)
  let d1_g20 := 2 * p1_20; let d1_g11_1 := p1_11_1; let d1_g02 := 2 * omSq * p1_02_2
  let d1_g30 := 6 * p1_30; let d1_g12 := 2 * omSq * p1_12_2
  let k₂ := -p.b * p.d; let n2_00 := k₂ * m₀ * M₀; let n2_10 := k₂ * (M₀ + m₀ * α)
  let n2_20 := k₂ * α; let n2_01_1 := k₂ * m₀ * β₁; let n2_11_1 := k₂ * β₁
  let ng_00_m1 := -(a₁₁ * n1_00 + a₁₂ * n2_00); let ng_10_m1 := -(a₁₁ * n1_10 + a₁₂ * n2_10)
  let ng_01_0 := -(a₁₂ * n2_01_1); let ng_20_m1 := -(a₁₁ * n1_20 + a₁₂ * n2_20)
  let ng_11_0 := -(a₁₂ * n2_11_1); let p2_00_m1 := ng_00_m1 / D₀
  let p2_10_m1 := ng_10_m1 / D₀ - l₁ * p2_00_m1; let p2_01_0 := ng_01_0 / D₀ - l₂₁ * p2_00_m1
  let p2_20_m1 := ng_20_m1 / D₀ - (l₁ * p2_10_m1 + q₁ * p2_00_m1)
  let p2_11_0 := ng_11_0 / D₀ - (l₁ * p2_01_0 + l₂₁ * p2_10_m1 + q₂₁ * p2_00_m1)
  let p2_02_1 := -(l₂₁ * p2_01_0)
  let p2_21_0 := -(l₁ * p2_11_0 + l₂₁ * p2_20_m1 + q₁ * p2_01_0 + q₂₁ * p2_10_m1)
  let p2_03_2 := -(l₂₁ * p2_02_1)
  let d2_g20_m1 := 2 * p2_20_m1; let d2_g11_0 := p2_11_0; let d2_g02_1 := 2 * p2_02_1
  let d2_g21 := 2 * p2_21_0; let d2_g03 := 6 * omSq * p2_03_2
  ((d1_g30 + d1_g12 + d2_g21 + d2_g03) +
    (d1_g11_1 * (d1_g20 + d1_g02) - d2_g11_0 * (d2_g20_m1 / omSq + d2_g02_1) -
      d1_g20 * d2_g20_m1 / omSq + d1_g02 * d2_g02_1)) / 16

/-- Explicit defining formula for `atheroHopfCubicFromDet`. -/
theorem atheroHopfCubicFromDet_def (p : AtheroParams) (m₀ M₀ a₁₁ a₁₂ omSq : ℝ) :
    atheroHopfCubicFromDet p m₀ M₀ a₁₁ a₁₂ omSq =
      let α := -a₁₁ / a₁₂; let β₁ := -1 / a₁₂; let D₀ := reducedDenom p m₀ M₀
      let l₁ := (M₀ * p.e + 1 + p.d + (p.f + m₀) * p.e * α) / D₀
      let l₂₁ := (p.f + m₀) * p.e * β₁ / D₀
      let q₁ := p.e * α / D₀; let q₂₁ := p.e * β₁ / D₀; let k₁ := p.a * p.d / (1 + p.σ)
      let n1_00 := k₁ * m₀ ^ 2; let n1_10 := 2 * k₁ * m₀; let n1_20 := k₁
      let p1_00 := n1_00 / D₀; let p1_10 := n1_10 / D₀ - l₁ * p1_00
      let p1_01_1 := -(l₂₁ * p1_00); let p1_20 := n1_20 / D₀ - (l₁ * p1_10 + q₁ * p1_00)
      let p1_11_1 := -(l₁ * p1_01_1 + l₂₁ * p1_10 + q₂₁ * p1_00); let p1_02_2 := -(l₂₁ * p1_01_1)
      let p1_30 := -(l₁ * p1_20 + q₁ * p1_10)
      let p1_12_2 := -(l₁ * p1_02_2 + l₂₁ * p1_11_1 + q₂₁ * p1_01_1)
      let d1_g20 := 2 * p1_20; let d1_g11_1 := p1_11_1; let d1_g02 := 2 * omSq * p1_02_2
      let d1_g30 := 6 * p1_30; let d1_g12 := 2 * omSq * p1_12_2
      let k₂ := -p.b * p.d; let n2_00 := k₂ * m₀ * M₀; let n2_10 := k₂ * (M₀ + m₀ * α)
      let n2_20 := k₂ * α; let n2_01_1 := k₂ * m₀ * β₁; let n2_11_1 := k₂ * β₁
      let ng_00_m1 := -(a₁₁ * n1_00 + a₁₂ * n2_00); let ng_10_m1 := -(a₁₁ * n1_10 + a₁₂ * n2_10)
      let ng_01_0 := -(a₁₂ * n2_01_1); let ng_20_m1 := -(a₁₁ * n1_20 + a₁₂ * n2_20)
      let ng_11_0 := -(a₁₂ * n2_11_1); let p2_00_m1 := ng_00_m1 / D₀
      let p2_10_m1 := ng_10_m1 / D₀ - l₁ * p2_00_m1; let p2_01_0 := ng_01_0 / D₀ - l₂₁ * p2_00_m1
      let p2_20_m1 := ng_20_m1 / D₀ - (l₁ * p2_10_m1 + q₁ * p2_00_m1)
      let p2_11_0 := ng_11_0 / D₀ - (l₁ * p2_01_0 + l₂₁ * p2_10_m1 + q₂₁ * p2_00_m1)
      let p2_02_1 := -(l₂₁ * p2_01_0)
      let p2_21_0 := -(l₁ * p2_11_0 + l₂₁ * p2_20_m1 + q₁ * p2_01_0 + q₂₁ * p2_10_m1)
      let p2_03_2 := -(l₂₁ * p2_02_1)
      let d2_g20_m1 := 2 * p2_20_m1; let d2_g11_0 := p2_11_0; let d2_g02_1 := 2 * p2_02_1
      let d2_g21 := 2 * p2_21_0; let d2_g03 := 6 * omSq * p2_03_2
      ((d1_g30 + d1_g12 + d2_g21 + d2_g03) +
        (d1_g11_1 * (d1_g20 + d1_g02) - d2_g11_0 * (d2_g20_m1 / omSq + d2_g02_1) -
          d1_g20 * d2_g20_m1 / omSq + d1_g02 * d2_g02_1)) / 16 := rfl

private lemma rationalJetDerivs_mk_eq (D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁ : ℝ) :
    let p₀₀ := n₀₀ / D₀; let p₁₀ := n₁₀ / D₀ - l₁ * p₀₀; let p₀₁ := n₀₁ / D₀ - l₂ * p₀₀
    let p₂₀ := n₂₀ / D₀ - (l₁ * p₁₀ + q₁ * p₀₀)
    let p₁₁ := n₁₁ / D₀ - (l₁ * p₀₁ + l₂ * p₁₀ + q₂ * p₀₀); let p₀₂ := -(l₂ * p₀₁)
    let p₃₀ := -(l₁ * p₂₀ + q₁ * p₁₀)
    let p₂₁ := -(l₁ * p₁₁ + l₂ * p₂₀ + q₁ * p₀₁ + q₂ * p₁₀)
    let p₁₂ := -(l₁ * p₀₂ + l₂ * p₁₁ + q₂ * p₀₁); let p₀₃ := -(l₂ * p₀₂)
    rationalJetDerivs D₀ l₁ l₂ q₁ q₂ n₀₀ n₁₀ n₀₁ n₂₀ n₁₁ =
      ⟨2 * p₂₀, p₁₁, 2 * p₀₂, 6 * p₃₀, 2 * p₂₁, 2 * p₁₂, 6 * p₀₃⟩ := rfl

private lemma rationalJet_cubic_eq_fromDet {om D₀ l₁ l₂₁ q₁ q₂₁
    n1_00 n1_10 n1_20 ng_00_m1 ng_10_m1 ng_01_0 ng_20_m1 ng_11_0 : ℝ} (hom : om ≠ 0) :
    let d1 := rationalJetDerivs D₀ l₁ (om * l₂₁) q₁ (om * q₂₁) n1_00 n1_10 0 n1_20 0
    let d2 := rationalJetDerivs D₀ l₁ (om * l₂₁) q₁ (om * q₂₁)
      (ng_00_m1 / om) (ng_10_m1 / om) ng_01_0 (ng_20_m1 / om) ng_11_0
    let p1_00 := n1_00 / D₀; let p1_10 := n1_10 / D₀ - l₁ * p1_00
    let p1_01_1 := -(l₂₁ * p1_00); let p1_20 := n1_20 / D₀ - (l₁ * p1_10 + q₁ * p1_00)
    let p1_11_1 := -(l₁ * p1_01_1 + l₂₁ * p1_10 + q₂₁ * p1_00); let p1_02_2 := -(l₂₁ * p1_01_1)
    let p1_30 := -(l₁ * p1_20 + q₁ * p1_10)
    let p1_12_2 := -(l₁ * p1_02_2 + l₂₁ * p1_11_1 + q₂₁ * p1_01_1)
    let d1_g20 := 2 * p1_20; let d1_g11_1 := p1_11_1; let d1_g02 := 2 * om ^ 2 * p1_02_2
    let d1_g30 := 6 * p1_30; let d1_g12 := 2 * om ^ 2 * p1_12_2
    let p2_00_m1 := ng_00_m1 / D₀; let p2_10_m1 := ng_10_m1 / D₀ - l₁ * p2_00_m1
    let p2_01_0 := ng_01_0 / D₀ - l₂₁ * p2_00_m1
    let p2_20_m1 := ng_20_m1 / D₀ - (l₁ * p2_10_m1 + q₁ * p2_00_m1)
    let p2_11_0 := ng_11_0 / D₀ - (l₁ * p2_01_0 + l₂₁ * p2_10_m1 + q₂₁ * p2_00_m1)
    let p2_02_1 := -(l₂₁ * p2_01_0)
    let p2_21_0 := -(l₁ * p2_11_0 + l₂₁ * p2_20_m1 + q₁ * p2_01_0 + q₂₁ * p2_10_m1)
    let p2_03_2 := -(l₂₁ * p2_02_1)
    let d2_g20_m1 := 2 * p2_20_m1; let d2_g11_0 := p2_11_0; let d2_g02_1 := 2 * p2_02_1
    let d2_g21 := 2 * p2_21_0; let d2_g03 := 6 * om ^ 2 * p2_03_2
    ((d1.g30 + d1.g12 + d2.g21 + d2.g03) +
        (d1.g11 * (d1.g20 + d1.g02) - d2.g11 * (d2.g20 + d2.g02) -
          d1.g20 * d2.g20 + d1.g02 * d2.g02) / om) / 16 =
      ((d1_g30 + d1_g12 + d2_g21 + d2_g03) +
        (d1_g11_1 * (d1_g20 + d1_g02) - d2_g11_0 * (d2_g20_m1 / om ^ 2 + d2_g02_1) -
          d1_g20 * d2_g20_m1 / om ^ 2 + d1_g02 * d2_g02_1)) / 16 := by
  intro d1 d2 p1_00 p1_10 p1_01_1 p1_20 p1_11_1 p1_02_2 p1_30 p1_12_2
    d1_g20 d1_g11_1 d1_g02 d1_g30 d1_g12
    p2_00_m1 p2_10_m1 p2_01_0 p2_20_m1 p2_11_0 p2_02_1 p2_21_0 p2_03_2
    d2_g20_m1 d2_g11_0 d2_g02_1 d2_g21 d2_g03
  rw [show d1 = rationalJetDerivs D₀ l₁ (om * l₂₁) q₁ (om * q₂₁) n1_00 n1_10 0 n1_20 0 from rfl,
    rationalJetDerivs_mk_eq,
    show d2 = rationalJetDerivs D₀ l₁ (om * l₂₁) q₁ (om * q₂₁) (ng_00_m1 / om) (ng_10_m1 / om)
      ng_01_0 (ng_20_m1 / om) ng_11_0 from rfl, rationalJetDerivs_mk_eq]
  simp only [d1_g30, d1_g12, d1_g20, d1_g11_1, d1_g02, p1_30, p1_12_2, p1_02_2, p1_11_1,
    p1_20, p1_01_1, p1_10, p1_00, d2_g21, d2_g03, d2_g20_m1, d2_g11_0, d2_g02_1, p2_21_0,
    p2_03_2, p2_02_1, p2_11_0, p2_20_m1, p2_01_0, p2_10_m1, p2_00_m1, zero_div, zero_sub]
  field_simp [hom]

/-- **Even-parity `om ^ 2` reduction of `atheroHopfCubicFormula`**: for every `om ≠ 0`,
`atheroHopfCubicFormula p m₀ M₀ a₁₁ a₁₂ om` depends on `om` solely through `om ^ 2` and coincides
with `atheroHopfCubicFromDet p m₀ M₀ a₁₁ a₁₂ (om ^ 2)`. -/
theorem atheroHopfCubicFormula_eq_fromDet (p : AtheroParams) (m₀ M₀ a₁₁ a₁₂ : ℝ) {om : ℝ}
    (hom : om ≠ 0) :
    atheroHopfCubicFormula p m₀ M₀ a₁₁ a₁₂ om =
      atheroHopfCubicFromDet p m₀ M₀ a₁₁ a₁₂ (om ^ 2) := by
  rw [atheroHopfCubicFormula_def, atheroHopfCubicFromDet_def]
  set D₀ : ℝ := reducedDenom p m₀ M₀; set α : ℝ := -a₁₁ / a₁₂; set β₁ : ℝ := -1 / a₁₂
  have hβ : -om / a₁₂ = om * β₁ := by dsimp only [β₁]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  set l₁ : ℝ := (M₀ * p.e + 1 + p.d + (p.f + m₀) * p.e * α) / D₀
  set l₂₁ : ℝ := (p.f + m₀) * p.e * β₁ / D₀
  have hl₂ : (p.f + m₀) * p.e * (-om / a₁₂) / D₀ = om * l₂₁ := by
    rw [hβ]; dsimp only [l₂₁]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  set q₁ : ℝ := p.e * α / D₀; set q₂₁ : ℝ := p.e * β₁ / D₀
  have hq₂ : p.e * (-om / a₁₂) / D₀ = om * q₂₁ := by
    rw [hβ]; dsimp only [q₂₁]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  set k₁ : ℝ := p.a * p.d / (1 + p.σ); set n1_00 : ℝ := k₁ * m₀ ^ 2
  set n1_10 : ℝ := 2 * k₁ * m₀; set n1_20 : ℝ := k₁
  set k₂ : ℝ := -p.b * p.d; set n2_00 : ℝ := k₂ * m₀ * M₀
  set n2_10 : ℝ := k₂ * (M₀ + m₀ * α); set n2_20 : ℝ := k₂ * α
  set n2_01_1 : ℝ := k₂ * m₀ * β₁; set n2_11_1 : ℝ := k₂ * β₁
  set ng_00_m1 : ℝ := -(a₁₁ * n1_00 + a₁₂ * n2_00)
  set ng_10_m1 : ℝ := -(a₁₁ * n1_10 + a₁₂ * n2_10)
  set ng_01_0 : ℝ := -(a₁₂ * n2_01_1)
  set ng_20_m1 : ℝ := -(a₁₁ * n1_20 + a₁₂ * n2_20); set ng_11_0 : ℝ := -(a₁₂ * n2_11_1)
  have hng01 : -(a₁₁ * (0 : ℝ) + a₁₂ * (k₂ * m₀ * (-om / a₁₂))) / om = ng_01_0 := by
    rw [hβ]; dsimp only [ng_01_0, n2_01_1]; field_simp [hom]; ring
  have hng11 : -(a₁₁ * (0 : ℝ) + a₁₂ * (k₂ * (-om / a₁₂))) / om = ng_11_0 := by
    rw [hβ]; dsimp only [ng_11_0, n2_11_1]; field_simp [hom]; ring
  dsimp only; rw [hl₂, hq₂, hng01, hng11]
  exact rationalJet_cubic_eq_fromDet hom

/-- **Square-root-free `planarHopfCubicCoeff` formula for `reducedField p`**: whenever
`(m₀, M₀) ∈ admissibleDom p`, `1 + p.σ ≠ 0`, `J := reducedJacobian p m₀ M₀`, `J 0 1 ≠ 0`, and
`0 < J.det`, `planarHopfCubicCoeff (reducedField p) (m₀, M₀) J` equals the purely rational
expression `atheroHopfCubicFromDet p m₀ M₀ (J 0 0) (J 0 1) J.det`. -/
theorem planarHopfCubicCoeff_reducedField_eq_fromDet {p : AtheroParams} {m₀ M₀ : ℝ}
    (hq : (m₀, M₀) ∈ admissibleDom p) (hσ : 1 + p.σ ≠ 0)
    (h01 : reducedJacobian p m₀ M₀ 0 1 ≠ 0) (hdet : 0 < (reducedJacobian p m₀ M₀).det) :
    let J := reducedJacobian p m₀ M₀
    planarHopfCubicCoeff (reducedField p) (m₀, M₀) J =
      atheroHopfCubicFromDet p m₀ M₀ (J 0 0) (J 0 1) J.det := by
  intro J
  have hom : Real.sqrt J.det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  rw [planarHopfCubicCoeff_def, canonicalHopfCubicCoeff_reducedField_eq p hq hσ h01 hom,
    atheroHopfCubicFormula_eq_fromDet p m₀ M₀ (J 0 0) (J 0 1) hom, Real.sq_sqrt hdet.le]

/-- **Square-root-free MATCONT `α = Re(c₁(0))` formula for `reducedField p`**: whenever
`(m₀, M₀) ∈ admissibleDom p`, `1 + p.σ ≠ 0`, `J := reducedJacobian p m₀ M₀`, `J 0 1 ≠ 0`, and
`0 < J.det`, `matcontHopfAlpha (reducedField p) (m₀, M₀) J` equals
`4 * atheroHopfCubicFromDet p m₀ M₀ (J 0 0) (J 0 1) J.det / (1 - J 1 0 / J 0 1)`. -/
theorem matcontHopfAlpha_reducedField_eq_fromDet {p : AtheroParams} {m₀ M₀ : ℝ}
    (hq : (m₀, M₀) ∈ admissibleDom p) (hσ : 1 + p.σ ≠ 0)
    (h01 : reducedJacobian p m₀ M₀ 0 1 ≠ 0) (hdet : 0 < (reducedJacobian p m₀ M₀).det) :
    let J := reducedJacobian p m₀ M₀
    matcontHopfAlpha (reducedField p) (m₀, M₀) J =
      4 * atheroHopfCubicFromDet p m₀ M₀ (J 0 0) (J 0 1) J.det / (1 - J 1 0 / J 0 1) := by
  intro J
  rw [matcontHopfAlpha_def, planarHopfCubicCoeff_reducedField_eq_fromDet hq hσ h01 hdet]

/-! ### 2. One-Parameter (`b`) Bifurcation Analysis for `table1Params b 3 1` -/

/-- Bifurcation parameter `b(M) = 5 * (M + 1) / (12 * M * (21 - M))` parameterizing the positive
interior equilibrium curve of `table1Params b 3 1` over `M ∈ (0, 21)`. -/
noncomputable def table1EquilB (M : ℝ) : ℝ :=
  5 * (M + 1) / (12 * M * (21 - M))

/-- Explicit defining formula for `table1EquilB`. -/
theorem table1EquilB_def (M : ℝ) :
    table1EquilB M = 5 * (M + 1) / (12 * M * (21 - M)) := rfl

/-- Equational unfolding of `table1EquilB`. -/
@[simp, grind =] theorem table1EquilB_apply (M : ℝ) :
    table1EquilB M = 5 * (M + 1) / (12 * M * (21 - M)) := rfl

/-- Monocyte equilibrium component `m(M) = (M + 1) / (21 - M)` along the positive interior
equilibrium curve of `table1Params b 3 1` over `M ∈ (0, 21)`. -/
noncomputable def table1EquilMonocyte (M : ℝ) : ℝ :=
  (M + 1) / (21 - M)

/-- Explicit defining formula for `table1EquilMonocyte`. -/
theorem table1EquilMonocyte_def (M : ℝ) :
    table1EquilMonocyte M = (M + 1) / (21 - M) := rfl

/-- Equational unfolding of `table1EquilMonocyte`. -/
@[simp, grind =] theorem table1EquilMonocyte_apply (M : ℝ) :
    table1EquilMonocyte M = (M + 1) / (21 - M) := rfl

/-- **Positive interior equilibrium curve for `d = 3, e = 1`**: for every `M ∈ Ioo 0 21`,
`0 < table1EquilMonocyte M`, `0 < table1EquilB M`, `(table1EquilMonocyte M, M)` belongs to
`admissibleDom (table1Params (table1EquilB M) 3 1)`, and `reducedField` vanishes at
`(table1EquilMonocyte M, M)`. -/
theorem table1Equil_pos_and_isEquil {M : ℝ} (hM : M ∈ Ioo (0 : ℝ) 21) :
    let p := table1Params (table1EquilB M) 3 1
    0 < table1EquilMonocyte M ∧
      0 < table1EquilB M ∧
      p.IsPositive ∧
      reducedDenom p (table1EquilMonocyte M) M = 25 * (M + 1) / (21 - M) ∧
      (table1EquilMonocyte M, M) ∈ admissibleDom p ∧
      reducedField p (table1EquilMonocyte M, M) = (0, 0) := by
  intro p
  have hM0 : 0 < M := hM.1
  have h21 : 0 < 21 - M := sub_pos.mpr hM.2
  have hM1 : 0 < M + 1 := by linarith
  have hm_pos : 0 < table1EquilMonocyte M := div_pos hM1 h21
  have hb_pos : 0 < table1EquilB M :=
    div_pos (mul_pos (by norm_num) hM1) (mul_pos (mul_pos (by norm_num) hM0) h21)
  have hp : p.IsPositive := isPositive_table1Params hb_pos (by norm_num) (by norm_num)
  have hD : reducedDenom p (table1EquilMonocyte M) M = 25 * (M + 1) / (21 - M) := by
    rw [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d,
      table1EquilMonocyte_apply]
    field_simp [h21.ne']; ring
  have hdom : (table1EquilMonocyte M, M) ∈ admissibleDom p :=
    nonneg_quadrant_subset_admissibleDom hp ⟨hm_pos.le, hM0.le⟩
  refine ⟨hm_pos, hb_pos, hp, hD, hdom, ?_⟩
  rw [reducedField_apply, reducedField1_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne',
    reducedField2_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne', hD,
    table1Params_a, table1Params_b, table1Params_c, table1Params_d, table1Params_ε,
    table1Params_σ, table1EquilB_apply, table1EquilMonocyte_apply]
  have hD_ne : 25 * (M + 1) / (21 - M) ≠ 0 := (div_pos (by positivity) h21).ne'
  ext <;> dsimp only <;>
    field_simp [hM0.ne', h21.ne', hM1.ne', hD_ne] <;> ring

/-- Exact macrophage concentration `M_LP = -1 + √22` at the saddle-node (`LP`) fold for
`d = 3, e = 1`. -/
noncomputable def table1SaddleNodeM : ℝ := -1 + Real.sqrt 22

/-- Explicit defining formula for `table1SaddleNodeM`. -/
theorem table1SaddleNodeM_def : table1SaddleNodeM = -1 + Real.sqrt 22 := rfl

/-- Tight rational enclosure `3.69 < table1SaddleNodeM < 3.70` (hence
`table1SaddleNodeM ∈ (0, 21)`). -/
theorem table1SaddleNodeM_mem_Ioo :
    table1SaddleNodeM ∈ Ioo (369 / 100 : ℝ) (370 / 100 : ℝ) := by
  rw [table1SaddleNodeM_def, mem_Ioo]
  have hlo : (469 / 100 : ℝ) < Real.sqrt 22 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 469 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 22 < (470 / 100 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 470 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma table1SaddleNodeM_sq : table1SaddleNodeM ^ 2 + 2 * table1SaddleNodeM - 21 = 0 := by
  have hs : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  rw [table1SaddleNodeM_def]
  linear_combination hs

/-- Exact bifurcation value `b_LP = table1EquilB table1SaddleNodeM` of the saddle-node (`LP`) fold
for `d = 3, e = 1`. -/
noncomputable def table1SaddleNodeB : ℝ := table1EquilB table1SaddleNodeM

/-- Explicit defining formula for `table1SaddleNodeB`. -/
theorem table1SaddleNodeB_def : table1SaddleNodeB = table1EquilB table1SaddleNodeM := rfl

/-- Closed-form radical simplification `table1SaddleNodeB = (115 + 10 * √22) / 5292`. -/
theorem table1SaddleNodeB_eq :
    table1SaddleNodeB = (115 + 10 * Real.sqrt 22) / 5292 := by
  have hM := table1SaddleNodeM_mem_Ioo
  have hM0 : table1SaddleNodeM ≠ 0 := by linarith [hM.1]
  have h21 : 21 - table1SaddleNodeM ≠ 0 := by linarith [hM.2]
  have hs : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  rw [table1SaddleNodeB_def, table1EquilB_apply, div_eq_div_iff (by positivity) (by norm_num),
    table1SaddleNodeM_def]
  linear_combination (120 * Real.sqrt 22 - 1380) * hs

/-- Tight rational enclosure `0.03059 < table1SaddleNodeB < 0.03060` matching the MATCONT fold
value `b = 0.03059`. -/
theorem table1SaddleNodeB_mem_Ioo :
    3059 / 100000 < table1SaddleNodeB ∧ table1SaddleNodeB < 3060 / 100000 := by
  rw [table1SaddleNodeB_eq]
  have hlo : (4688228 / 1000000 : ℝ) < Real.sqrt 22 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4688228 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 22 < (4693520 / 1000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4693520 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma table1EquilB_sub_factor {M₁ M₂ : ℝ}
    (h₁ : M₁ ∈ Ioo (0 : ℝ) 21) (h₂ : M₂ ∈ Ioo (0 : ℝ) 21) :
    table1EquilB M₂ - table1EquilB M₁ =
      5 * (M₂ - M₁) * (M₁ * M₂ + M₁ + M₂ - 21) /
        (12 * M₁ * (21 - M₁) * M₂ * (21 - M₂)) := by
  have hM1 : M₁ ≠ 0 := h₁.1.ne'
  have hM2 : M₂ ≠ 0 := h₂.1.ne'
  have h21_1 : 21 - M₁ ≠ 0 := (sub_pos.mpr h₁.2).ne'
  have h21_2 : 21 - M₂ ≠ 0 := (sub_pos.mpr h₂.2).ne'
  rw [table1EquilB_apply, table1EquilB_apply]
  field_simp [hM1, hM2, h21_1, h21_2]; ring

/-- Strict decrease of `table1EquilB` along the lower saddle branch `Ioo 0 table1SaddleNodeM`. -/
theorem strictAntiOn_table1EquilB :
    StrictAntiOn table1EquilB (Ioo 0 table1SaddleNodeM) := by
  intro M₁ h₁ M₂ h₂ hlt
  have hSN_21 : table1SaddleNodeM < 21 := by linarith [table1SaddleNodeM_mem_Ioo.2]
  have h₁' : M₁ ∈ Ioo (0 : ℝ) 21 := ⟨h₁.1, h₁.2.trans hSN_21⟩
  have h₂' : M₂ ∈ Ioo (0 : ℝ) 21 := ⟨h₂.1, h₂.2.trans hSN_21⟩
  have hsq := table1SaddleNodeM_sq
  have hSN_pos : 0 < table1SaddleNodeM := by linarith [table1SaddleNodeM_mem_Ioo.1]
  have hfac_neg : M₁ * M₂ + M₁ + M₂ - 21 < 0 := by
    have hmul : M₁ * M₂ < table1SaddleNodeM ^ 2 := by nlinarith [h₁.1, h₁.2, h₂.2]
    linarith [h₁.2, h₂.2]
  have hden_pos : 0 < 12 * M₁ * (21 - M₁) * M₂ * (21 - M₂) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h₁'.1) (sub_pos.mpr h₁'.2)) h₂'.1)
      (sub_pos.mpr h₂'.2)
  have hsub : table1EquilB M₂ - table1EquilB M₁ < 0 := by
    rw [table1EquilB_sub_factor h₁' h₂']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr hlt)) hfac_neg) hden_pos
  linarith

/-- Strict increase of `table1EquilB` along the upper equilibrium branch
`Ioo table1SaddleNodeM 21`. -/
theorem strictMonoOn_table1EquilB :
    StrictMonoOn table1EquilB (Ioo table1SaddleNodeM 21) := by
  intro M₁ h₁ M₂ h₂ hlt
  have hSN_pos : 0 < table1SaddleNodeM := by linarith [table1SaddleNodeM_mem_Ioo.1]
  have h₁' : M₁ ∈ Ioo (0 : ℝ) 21 := ⟨hSN_pos.trans h₁.1, h₁.2⟩
  have h₂' : M₂ ∈ Ioo (0 : ℝ) 21 := ⟨hSN_pos.trans h₂.1, h₂.2⟩
  have hsq := table1SaddleNodeM_sq
  have hfac_pos : 0 < M₁ * M₂ + M₁ + M₂ - 21 := by
    have hmul : table1SaddleNodeM ^ 2 < M₁ * M₂ := by nlinarith [hSN_pos, h₁.1, h₂.1]
    linarith [h₁.1, h₂.1]
  have hden_pos : 0 < 12 * M₁ * (21 - M₁) * M₂ * (21 - M₂) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) h₁'.1) (sub_pos.mpr h₁'.2)) h₂'.1)
      (sub_pos.mpr h₂'.2)
  have hsub : 0 < table1EquilB M₂ - table1EquilB M₁ := by
    rw [table1EquilB_sub_factor h₁' h₂']
    exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) hfac_pos) hden_pos
  linarith

private lemma table1_quad_coeffs (b : ℝ) :
    let p := table1Params b 3 1
    quadA p = (3 / 25) * b ∧
      quadB p = 1 / 20 - (63 / 25) * b ∧
      quadC p = 1 / 20 ∧
      quadDisc p = (3969 / 625) * b ^ 2 - (69 / 250) * b + 1 / 400 ∧
      quadDisc p = (3969 / 625) * (b - table1SaddleNodeB) *
        (b - (115 - 10 * Real.sqrt 22) / 5292) := by
  intro p
  have hA : quadA p = (3 / 25) * b := by
    rw [quadA_eq, table1Params_b, table1Params_e, table1Params_ε, table1Params_c, table1Params_σ]
    ring
  have hB : quadB p = 1 / 20 - (63 / 25) * b := by
    rw [quadB_eq, table1Params_a, table1Params_b, table1Params_c, table1Params_d, table1Params_e,
      table1Params_f, table1Params_ε, table1Params_σ]
    ring
  have hC : quadC p = 1 / 20 := by
    rw [quadC_apply, table1Params_a, table1Params_c, table1Params_f]; ring
  have hD : quadDisc p = (3969 / 625) * b ^ 2 - (69 / 250) * b + 1 / 400 := by
    rw [quadDisc_def, hA, hB, hC]; ring
  refine ⟨hA, hB, hC, hD, ?_⟩
  have hs : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  rw [hD, table1SaddleNodeB_eq]
  linear_combination (1 / 44100 : ℝ) * hs

/-- **Pre-fold nonexistence of interior equilibria (`0 < b < table1SaddleNodeB`)**: for every
`0 < b < table1SaddleNodeB`, every state `(m, M) ∈ admissibleDom (table1Params b 3 1)` (including
every nonnegative `(m, M)`) satisfies `reducedField (table1Params b 3 1) (m, M) = (0, 0) ↔ m = 0`
(no interior equilibrium with `m ≠ 0` exists), and whenever `(115 - 10 * √22) / 5292 < b <
table1SaddleNodeB`, `quadDisc (table1Params b 3 1) < 0`. -/
theorem table1_no_interior_equil_of_lt_saddleNodeB {b : ℝ}
    (hb0 : 0 < b) (hblt : b < table1SaddleNodeB) :
    let p := table1Params b 3 1
    ((115 - 10 * Real.sqrt 22) / 5292 < b → quadDisc p < 0) ∧
      ∀ m M : ℝ, (m, M) ∈ admissibleDom p →
        (reducedField p (m, M) = (0, 0) ↔ m = 0) := by
  intro p
  have hp : p.IsPositive := isPositive_table1Params hb0 (by norm_num) (by norm_num)
  obtain ⟨hA, hB, hC, -, hfac⟩ := table1_quad_coeffs b
  have hdisc_of : (115 - 10 * Real.sqrt 22) / 5292 < b → quadDisc p < 0 := fun hlo ↦ by
    rw [hfac]; nlinarith
  refine ⟨hdisc_of, fun m M hq ↦ ?_⟩
  have hhi : Real.sqrt 22 > 468 / 100 := by
    rw [gt_iff_lt, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 468 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hroot_lt : (115 - 10 * Real.sqrt 22) / 5292 < 14 / 1000 := by linarith
  by_cases hb_mid : (14 / 1000 : ℝ) ≤ b
  · exact no_interior_equil_of_quadDisc_neg hp (hdisc_of (hroot_lt.trans_le hb_mid)) hq
  · push Not at hb_mid
    rw [reducedField_eq_zero_iff hp hq]
    refine ⟨fun h ↦ h.elim id fun ⟨_, hquad⟩ ↦ ?_, Or.inl⟩
    exfalso
    have hu : 0 < M + 1 := by
      have hMe := hq.2.1
      rw [table1Params_e] at hMe
      linarith
    have hid : quadA p * M ^ 2 + quadB p * M + quadC p =
        (3 / 25) * b * (M + 1) ^ 2 + (1 / 20 - (69 / 25) * b) * (M + 1) + (66 / 25) * b := by
      rw [hA, hB, hC]; ring
    rw [hid] at hquad
    nlinarith [sq_pos_of_pos hu, mul_pos hb0 (sq_pos_of_pos hu),
      mul_pos (show (0 : ℝ) < 1 / 20 - (69 / 25) * b by linarith) hu]

private lemma table1_quad_at_equil {b M : ℝ} (hM : M ∈ Ioo (0 : ℝ) 21) :
    let p := table1Params b 3 1
    quadA p * M ^ 2 + quadB p * M + quadC p =
      (3 / 25) * M * (21 - M) * (table1EquilB M - b) := by
  intro p
  obtain ⟨hA, hB, hC, -, -⟩ := table1_quad_coeffs b
  have hM0 : M ≠ 0 := hM.1.ne'
  have h21 : 21 - M ≠ 0 := (sub_pos.mpr hM.2).ne'
  rw [hA, hB, hC, table1EquilB_apply]
  field_simp [hM0, h21]; ring

/-- Cubic numerator `6 * M ^ 3 - 252 * M ^ 2 + 2631 * M - 125` governing the sign of the
Jacobian trace along the `d = 3, e = 1` interior equilibrium curve. -/
def table1TraceCubic (M : ℝ) : ℝ :=
  6 * M ^ 3 - 252 * M ^ 2 + 2631 * M - 125

/-- Explicit defining formula for `table1TraceCubic`. -/
theorem table1TraceCubic_def (M : ℝ) :
    table1TraceCubic M = 6 * M ^ 3 - 252 * M ^ 2 + 2631 * M - 125 := rfl

/-- Equational unfolding of `table1TraceCubic`. -/
@[simp, grind =] theorem table1TraceCubic_apply (M : ℝ) :
    table1TraceCubic M = 6 * M ^ 3 - 252 * M ^ 2 + 2631 * M - 125 := rfl

/-- **General `(d, e)` interior equilibrium and Jacobian entries**: for any `0 < d`, `0 < e`,
`0 < M`, and `0 < 22 * d - 3 * (M * e + 1)`, setting `X := M * e + 1`, `W := 22 * d - 3 * X`,
`m := 3 * X / W`, and `b := 5 * X / (4 * M * W)` gives a positive interior equilibrium `(m, M)` of
`table1Params b d e` with closed-form rational Jacobian entries, trace, determinant, and MATCONT
normalization factor. -/
theorem table1_gen_jac {d e M : ℝ} (hd : 0 < d) (he : 0 < e) (hM : 0 < M)
    (hW : 0 < 22 * d - 3 * (M * e + 1)) :
    let X := M * e + 1; let W := 22 * d - 3 * X
    let m := 3 * X / W; let b := 5 * X / (4 * M * W)
    let p := table1Params b d e; let J := reducedJacobian p m M
    0 < m ∧ 0 < b ∧ p.IsPositive ∧ reducedDenom p m M = 25 * d * X / W ∧
      (m, M) ∈ admissibleDom p ∧ reducedField p (m, M) = (0, 0) ∧
      J 0 0 = 3 * W / (1250 * d) ∧ J 0 1 = -99 * e / (625 * W) ∧
      J 1 0 = 3 * (d + X) / (500 * d) ∧ J 1 1 = -3 * (3 * X + 22) / (500 * M * W) ∧
      J.trace = 3 * (2 * M * W ^ 2 - 5 * d * (3 * X + 22)) / (2500 * d * M * W) ∧
      J.det = 9 * (3 * X ^ 2 - 22 * d) / (25000 * d * M * W) ∧
      1 - J 1 0 / J 0 1 = 1 + 5 * (d + X) * W / (132 * d * e) := by
  intro X W m b p J
  have hX : 0 < X := add_pos_of_nonneg_of_pos (mul_nonneg hM.le he.le) zero_lt_one
  have hm : 0 < m := div_pos (mul_pos (by norm_num) hX) hW
  have hb : 0 < b := div_pos (mul_pos (by norm_num) hX) (mul_pos (mul_pos (by norm_num) hM) hW)
  have hp : p.IsPositive := isPositive_table1Params hb hd he
  have hD : reducedDenom p m M = 25 * d * X / W := by
    rw [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d]
    dsimp only [m, X, W]
    generalize hW_eq : (22 * d - 3 * (M * e + 1)) = W'
    have hW' : W' ≠ 0 := hW_eq ▸ hW.ne'
    field_simp [hW']; rw [← hW_eq]; ring
  have hdom : (m, M) ∈ admissibleDom p := nonneg_quadrant_subset_admissibleDom hp ⟨hm.le, hM.le⟩
  have hD_ne : 25 * d * X / W ≠ 0 :=
    (div_pos (mul_pos (mul_pos (by norm_num) hd) hX) hW).ne'
  have heq : reducedField p (m, M) = (0, 0) := by
    rw [reducedField_apply, reducedField1_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne',
      reducedField2_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne', hD, table1Params_a,
      table1Params_b, table1Params_c, table1Params_d, table1Params_ε, table1Params_σ]
    ext <;> dsimp only [m, b, X, W] <;>
      generalize hW_eq : (22 * d - 3 * (M * e + 1)) = W' <;>
      have hW' : W' ≠ 0 := hW_eq ▸ hW.ne' <;>
      field_simp [hd.ne', he.ne', hM.ne', hW', hD_ne] <;> rw [← hW_eq] <;> ring
  have hden_sq : reducedDenom p m M ^ 2 = 625 * d ^ 2 * X ^ 2 / W ^ 2 := by rw [hD]; ring
  have hden0 : ((M * e * 1 + M * e * m + d * m + 1 + m) ^ 2 * (1 + 1)) =
      1250 * d ^ 2 * X ^ 2 / W ^ 2 := by
    have : M * e * 1 + M * e * m + d * m + 1 + m = reducedDenom p m M := by
      rw [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d]; ring
    rw [this, hden_sq]; ring
  have hden1 : ((1 + 1) * ((M * e + d + 1) * m + 1 * (M * e + 1)) ^ 2) =
      1250 * d ^ 2 * X ^ 2 / W ^ 2 := by
    have : (M * e + d + 1) * m + 1 * (M * e + 1) = reducedDenom p m M := by
      rw [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d]; ring
    rw [this, hden_sq]; ring
  have hden2 : (e * (1 + m) * M + 1 + (d + 1) * m) ^ 2 = 625 * d ^ 2 * X ^ 2 / W ^ 2 := by
    have : e * (1 + m) * M + 1 + (d + 1) * m = reducedDenom p m M := by
      rw [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d]; ring
    rw [this, hden_sq]
  have hden3 : (M * e * 1 + M * e * m + d * m + 1 + m) ^ 2 = 625 * d ^ 2 * X ^ 2 / W ^ 2 := by
    have : M * e * 1 + M * e * m + d * m + 1 + m = reducedDenom p m M := by
      rw [reducedDenom_apply, table1Params_f, table1Params_e, table1Params_d]; ring
    rw [this, hden_sq]
  have h00 : J 0 0 = 3 * W / (1250 * d) := by
    dsimp only [J]; rw [reducedJacobian_00, table1Params_a, table1Params_d, table1Params_e,
      table1Params_f, table1Params_ε, table1Params_c, table1Params_σ, hden0]
    dsimp only [m, X, W]; generalize hW_eq : (22 * d - 3 * (M * e + 1)) = W'
    have hW' : W' ≠ 0 := hW_eq ▸ hW.ne'; field_simp [hd.ne', hW']; rw [← hW_eq]; ring
  have h01 : J 0 1 = -99 * e / (625 * W) := by
    dsimp only [J]; rw [reducedJacobian_01, table1Params_a, table1Params_d, table1Params_e,
      table1Params_f, table1Params_σ, hden1]
    dsimp only [m, X, W]; generalize hW_eq : (22 * d - 3 * (M * e + 1)) = W'
    have hW' : W' ≠ 0 := hW_eq ▸ hW.ne'; field_simp [hd.ne', hW']; rw [← hW_eq]; ring
  have h10 : J 1 0 = 3 * (d + X) / (500 * d) := by
    dsimp only [J]; rw [reducedJacobian_10, table1Params_b, table1Params_c, table1Params_d,
      table1Params_e, table1Params_f, hden2]
    dsimp only [m, b, X, W]; generalize hW_eq : (22 * d - 3 * (M * e + 1)) = W'
    have hW' : W' ≠ 0 := hW_eq ▸ hW.ne'; field_simp [hd.ne', hM.ne', hW']; rw [← hW_eq]; ring
  have h11 : J 1 1 = -3 * (3 * X + 22) / (500 * M * W) := by
    dsimp only [J]; rw [reducedJacobian_11, table1Params_b, table1Params_d, table1Params_e,
      table1Params_f, hden3]
    dsimp only [m, b, X, W]; generalize hW_eq : (22 * d - 3 * (M * e + 1)) = W'
    have hW' : W' ≠ 0 := hW_eq ▸ hW.ne'; field_simp [hd.ne', hM.ne', hW']; rw [← hW_eq]; ring
  refine ⟨hm, hb, hp, hD, hdom, heq, h00, h01, h10, h11, ?_, ?_, ?_⟩
  · rw [Matrix.trace_fin_two, h00, h11]; field_simp [hd.ne', hM.ne', hW.ne']; ring
  · rw [Matrix.det_fin_two, h00, h01, h10, h11]; field_simp [hd.ne', hM.ne', hW.ne']; ring
  · rw [h10, h01]; field_simp [hd.ne', he.ne', hW.ne']; ring

/-- **Exact Jacobian entries, trace, determinant, and MATCONT normalization factor along
`table1Equil`**: for every `M ∈ Ioo 0 21`, setting `p := table1Params (table1EquilB M) 3 1` and
`J := reducedJacobian p (table1EquilMonocyte M) M`, every Jacobian entry simplifies to a low-degree
rational function of `M`. -/
theorem table1Equil_trace_and_det {M : ℝ} (hM : M ∈ Ioo (0 : ℝ) 21) :
    let p := table1Params (table1EquilB M) 3 1
    let J := reducedJacobian p (table1EquilMonocyte M) M
    J 0 0 = 3 * (21 - M) / 1250 ∧
      J 0 1 = -33 / (625 * (21 - M)) ∧
      J 1 0 = (M + 4) / 500 ∧
      J 1 1 = -(3 * M + 25) / (500 * M * (21 - M)) ∧
      J.trace = table1TraceCubic M / (2500 * M * (21 - M)) ∧
      J.det = 3 * (M ^ 2 + 2 * M - 21) / (25000 * M * (21 - M)) ∧
      1 - J 1 0 / J 0 1 = (-5 * M ^ 2 + 85 * M + 552) / 132 := by
  intro p J
  have h21 : 0 < 21 - M := sub_pos.mpr hM.2
  have hg := table1_gen_jac (d := 3) (e := 1) (by norm_num) (by norm_num) hM.1 (by linarith)
  dsimp only at hg
  rw [show 22 * 3 - 3 * (M * 1 + 1) = 3 * (21 - M) by ring, show M * 1 + 1 = M + 1 by ring] at hg
  have hm : 3 * (M + 1) / (3 * (21 - M)) = table1EquilMonocyte M := by
    rw [table1EquilMonocyte_apply]; field_simp [h21.ne']
  have hb : 5 * (M + 1) / (4 * M * (3 * (21 - M))) = table1EquilB M := by
    rw [table1EquilB_apply]; field_simp [hM.1.ne', h21.ne']; ring
  rw [hm, hb] at hg
  obtain ⟨-, -, -, -, -, -, h00, h01, h10, h11, htr, hdet, hnorm⟩ := hg
  dsimp only [J, p]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h00]; ring
  · rw [h01]; field_simp [h21.ne']; ring
  · rw [h10]; ring
  · rw [h11]; field_simp [hM.1.ne', h21.ne']; ring
  · rw [htr, table1TraceCubic_apply]; field_simp [hM.1.ne', h21.ne']; ring
  · rw [hdet]; field_simp [hM.1.ne', h21.ne']; ring
  · rw [hnorm]; ring

/-- **Saddle-node (`LP`) fold at `b = table1SaddleNodeB`**: for `p := table1Params
table1SaddleNodeB 3 1`, `quadDisc p = 0`, `quadB p < 0`, the upper and lower interior equilibria
coalesce at `(table1EquilMonocyte table1SaddleNodeM, table1SaddleNodeM)`, and the Jacobian has a
zero eigenvalue (`det = 0`). -/
theorem table1_at_saddleNodeB :
    let p := table1Params table1SaddleNodeB 3 1
    quadDisc p = 0 ∧
      quadB p < 0 ∧
      upperEquilM p = table1SaddleNodeM ∧
      lowerEquilM p = table1SaddleNodeM ∧
      upperEquil p = (table1EquilMonocyte table1SaddleNodeM, table1SaddleNodeM) ∧
      lowerEquil p = upperEquil p ∧
      reducedField p (upperEquil p) = (0, 0) ∧
      (reducedJacobian p (table1EquilMonocyte table1SaddleNodeM) table1SaddleNodeM).det = 0 := by
  intro p
  have hM := table1SaddleNodeM_mem_Ioo
  have hM_Ioo : table1SaddleNodeM ∈ Ioo (0 : ℝ) 21 := ⟨by linarith [hM.1], by linarith [hM.2]⟩
  have hB_mem := table1SaddleNodeB_mem_Ioo
  obtain ⟨hA, hB, -, -, hfac⟩ := table1_quad_coeffs table1SaddleNodeB
  have hdisc : quadDisc p = 0 := by rw [hfac, sub_self, mul_zero, zero_mul]
  have hBneg : quadB p < 0 := by rw [hB]; linarith [hB_mem.1]
  have hApos : 0 < quadA p := by rw [hA]; linarith [hB_mem.1]
  have hquad := table1_quad_at_equil (b := table1SaddleNodeB) hM_Ioo
  dsimp only at hquad; rw [table1SaddleNodeB_def, sub_self, mul_zero] at hquad
  have hquad' : quadA p * table1SaddleNodeM ^ 2 + quadB p * table1SaddleNodeM + quadC p = 0 := by
    simpa only [p, table1SaddleNodeB_def] using hquad
  have hlin : 2 * quadA p * table1SaddleNodeM + quadB p = 0 := by
    apply sq_eq_zero_iff.mp
    have hid : (2 * quadA p * table1SaddleNodeM + quadB p) ^ 2 = quadDisc p + 4 * quadA p *
        (quadA p * table1SaddleNodeM ^ 2 + quadB p * table1SaddleNodeM + quadC p) := by
      rw [quadDisc_def]; ring
    rw [hid, hdisc, hquad', mul_zero, add_zero]
  have hu : upperEquilM p = table1SaddleNodeM := by
    rw [upperEquilM_def, hdisc, Real.sqrt_zero, add_zero, div_eq_iff (by linarith)]; linarith
  have hl : lowerEquilM p = table1SaddleNodeM := by
    rw [lowerEquilM_def, hdisc, Real.sqrt_zero, sub_zero, div_eq_iff (by linarith)]; linarith
  obtain ⟨hm_pos, -, -, -, hdom, heq⟩ := table1Equil_pos_and_isEquil hM_Ioo
  obtain ⟨-, -, -, -, -, hdet, -⟩ := table1Equil_trace_and_det hM_Ioo
  have hdom' : (table1EquilMonocyte table1SaddleNodeM, table1SaddleNodeM) ∈ admissibleDom p := by
    simpa only [p, table1SaddleNodeB_def] using hdom
  have heq' : reducedField p (table1EquilMonocyte table1SaddleNodeM, table1SaddleNodeM) =
      (0, 0) := by simpa only [p, table1SaddleNodeB_def] using heq
  have hm_eq : interiorMonocyte p table1SaddleNodeM = table1EquilMonocyte table1SaddleNodeM := by
    have hp : p.IsPositive := isPositive_table1Params (by linarith [hB_mem.1])
      (by norm_num) (by norm_num)
    have hrat := monocyte_ratio_at_interior_equil hp hdom' hm_pos.ne' heq'
    have hid : p.a * (-table1SaddleNodeM * p.c * p.e * p.f +
          table1SaddleNodeM * p.b * p.d - p.c * p.f) +
        (quadA p * table1SaddleNodeM ^ 2 + quadB p * table1SaddleNodeM + quadC p) =
        (p.ε + p.c) * (1 + p.σ) * p.b * table1SaddleNodeM *
          (table1SaddleNodeM * p.e + p.d + 1) := by rw [quadA_eq, quadB_eq, quadC_apply]; ring
    rw [hquad', add_zero, ← hrat] at hid
    rw [interiorMonocyte_def, div_eq_iff (by
      rw [table1Params_c, table1Params_e, table1Params_d]; linarith [hM_Ioo.1])]
    exact mul_left_cancel₀ (by rw [table1Params_a]; norm_num : p.a ≠ 0)
      (by linear_combination hid)
  have hup_eq : upperEquil p = (table1EquilMonocyte table1SaddleNodeM, table1SaddleNodeM) := by
    rw [upperEquil_def, hu, hm_eq]
  exact ⟨hdisc, hBneg, hu, hl, hup_eq, by rw [lowerEquil_def, hl, hup_eq, hm_eq],
    by rw [hup_eq]; exact heq',
    by dsimp only [p]; rw [table1SaddleNodeB_def, hdet, table1SaddleNodeM_sq, mul_zero, zero_div]⟩

/-- **Post-fold equilibrium branches (`b > table1SaddleNodeB`)**: for every `b > table1SaddleNodeB`,
both `lowerEquil p` and `upperEquil p` (`p := table1Params b 3 1`) lie strictly in `(0, ∞) × (0, ∞)`
with `0 < lowerEquilM p < table1SaddleNodeM < upperEquilM p < 21`, parameterize
`(table1EquilMonocyte M, M)` (`table1EquilB (lowerEquilM p) = b` and `upperEquilM`), and satisfy
`(reducedJacobian p ...).det < 0` at `lowerEquil p` and `0 < (reducedJacobian p ...).det` at
`upperEquil p`. -/
theorem table1_two_equil_of_gt_saddleNodeB {b : ℝ} (hb : table1SaddleNodeB < b) :
    let p := table1Params b 3 1
    quadB p < 0 ∧ 0 < quadDisc p ∧
      lowerEquilM p ∈ Ioo 0 table1SaddleNodeM ∧ upperEquilM p ∈ Ioo table1SaddleNodeM 21 ∧
      table1EquilB (lowerEquilM p) = b ∧ table1EquilB (upperEquilM p) = b ∧
      lowerEquil p = (table1EquilMonocyte (lowerEquilM p), lowerEquilM p) ∧
      upperEquil p = (table1EquilMonocyte (upperEquilM p), upperEquilM p) ∧
      0 < (lowerEquil p).1 ∧ 0 < (lowerEquil p).2 ∧
      0 < (upperEquil p).1 ∧ 0 < (upperEquil p).2 ∧
      reducedField p (lowerEquil p) = (0, 0) ∧ reducedField p (upperEquil p) = (0, 0) ∧
      (reducedJacobian p (lowerEquil p).1 (lowerEquil p).2).det < 0 ∧
      0 < (reducedJacobian p (upperEquil p).1 (upperEquil p).2).det := by
  intro p
  have hB_mem := table1SaddleNodeB_mem_Ioo
  have hb_pos : 0 < b := by linarith [hB_mem.1]
  have hp : p.IsPositive := isPositive_table1Params hb_pos (by norm_num) (by norm_num)
  obtain ⟨hA, hB, hC, -, hfac⟩ := table1_quad_coeffs b
  have hBneg : quadB p < 0 := by rw [hB]; linarith [hB_mem.1]
  have hApos : 0 < quadA p := by rw [hA]; linarith
  have hlo_lt_SN : (115 - 10 * Real.sqrt 22) / 5292 < table1SaddleNodeB := by
    rw [table1SaddleNodeB_eq]; have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 22); linarith
  have hdisc : 0 < quadDisc p := by
    rw [hfac]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  obtain ⟨hml, hMl, -, heql, hquadl⟩ := lowerEquil_pos_and_isEquil hp hBneg hdisc.le
  obtain ⟨hmu, hMu, -, hequ, hquadu⟩ := upperEquil_pos_and_isEquil hp hBneg hdisc.le
  simp only [lowerEquil_snd] at hMl; simp only [upperEquil_snd] at hMu
  have h21_lt : ∀ M : ℝ, 0 < M → quadA p * M ^ 2 + quadB p * M + quadC p = 0 → M < 21 := by
    intro M hM0 hq
    have hid : quadA p * M ^ 2 + quadB p * M + quadC p =
        (1 / 20) * (M + 1) - (3 / 25) * b * M * (21 - M) := by rw [hA, hB, hC]; ring
    rw [hq] at hid
    have h21_pos : 0 < 21 - M :=
      (mul_pos_iff_of_pos_left (by positivity : 0 < (3 / 25) * b * M)).mp (by linarith)
    linarith
  have hMl_21 : lowerEquilM p < 21 := h21_lt _ hMl hquadl
  have hMu_21 : upperEquilM p < 21 := h21_lt _ hMu hquadu
  have hb_of_root : ∀ M ∈ Ioo (0 : ℝ) 21,
      quadA p * M ^ 2 + quadB p * M + quadC p = 0 → table1EquilB M = b := by
    intro M hM hq
    have hqe := table1_quad_at_equil (b := b) hM; dsimp only at hqe; rw [hq, eq_comm] at hqe
    linarith [(mul_eq_zero.mp hqe).resolve_left
      (mul_pos (mul_pos (by norm_num) hM.1) (sub_pos.mpr hM.2)).ne']
  have hb_l := hb_of_root _ ⟨hMl, hMl_21⟩ hquadl
  have hb_u := hb_of_root _ ⟨hMu, hMu_21⟩ hquadu
  have hSN := table1SaddleNodeM_mem_Ioo
  have hSN_Ioo : table1SaddleNodeM ∈ Ioo (0 : ℝ) 21 := ⟨by linarith [hSN.1], by linarith [hSN.2]⟩
  have hqSN : quadA p * table1SaddleNodeM ^ 2 + quadB p * table1SaddleNodeM + quadC p < 0 := by
    rw [table1_quad_at_equil hSN_Ioo, ← table1SaddleNodeB_def]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (by norm_num) hSN_Ioo.1) (sub_pos.mpr hSN_Ioo.2)) (by linarith)
  have habs : |2 * quadA p * table1SaddleNodeM + quadB p| < Real.sqrt (quadDisc p) := by
    have hid : (2 * quadA p * table1SaddleNodeM + quadB p) ^ 2 = quadDisc p + 4 * quadA p *
        (quadA p * table1SaddleNodeM ^ 2 + quadB p * table1SaddleNodeM + quadC p) := by
      rw [quadDisc_def]; ring
    have hlin_sq :
        (2 * quadA p * table1SaddleNodeM + quadB p) ^ 2 < Real.sqrt (quadDisc p) ^ 2 := by
      rw [Real.sq_sqrt hdisc.le, hid]; nlinarith
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hlin_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.sqrt_nonneg _)] at hrt
  have hm_eq : ∀ M ∈ Ioo (0 : ℝ) 21, table1EquilB M = b →
      interiorMonocyte p M = table1EquilMonocyte M := by
    intro M hM hBM
    rw [interiorMonocyte_def, table1Params_b, table1Params_c, table1Params_d, table1Params_e,
      table1Params_f, ← hBM, table1EquilB_apply, table1EquilMonocyte_apply,
      show M * 1 + 3 + 1 = 4 + M by ring]
    field_simp [hM.1.ne', (sub_pos.mpr hM.2).ne', (by linarith [hM.1] : 4 + M ≠ 0)]; ring
  exact ⟨hBneg, hdisc,
    ⟨hMl, by rw [lowerEquilM_def, div_lt_iff₀ (by linarith)]; linarith [(abs_lt.mp habs).1]⟩,
    ⟨by rw [upperEquilM_def, lt_div_iff₀ (by linarith)]; linarith [(abs_lt.mp habs).2], hMu_21⟩,
    hb_l, hb_u, by rw [lowerEquil_def, hm_eq (lowerEquilM p) ⟨hMl, hMl_21⟩ hb_l],
    by rw [upperEquil_def, hm_eq (upperEquilM p) ⟨hMu, hMu_21⟩ hb_u],
    hml, hMl, hmu, hMu, heql, hequ, reducedJacobian_det_lowerEquil_neg hp hBneg hdisc,
    reducedJacobian_det_upperEquil_pos hp hBneg hdisc⟩

/-- **Exact 3-real-root factorization of `table1TraceCubic`**: `table1TraceCubic` has three simple
real roots `r₁ ∈ (4772/100000, 4773/100000)`, `r₂ ∈ (191051/10000, 191052/10000)`, and
`r₃ ∈ (21, 23)`, factors identically as `table1TraceCubic M = 6 * (M - r₁) * (M - r₂) * (M - r₃)`,
and therefore has no other real roots. -/
theorem table1TraceCubic_roots_factorization :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ ∈ Ioo (4772 / 100000 : ℝ) (4773 / 100000 : ℝ) ∧
      r₂ ∈ Ioo (191051 / 10000 : ℝ) (191052 / 10000 : ℝ) ∧ r₃ ∈ Ioo (21 : ℝ) 23 ∧
      table1TraceCubic r₁ = 0 ∧ table1TraceCubic r₂ = 0 ∧ table1TraceCubic r₃ = 0 ∧
      ∀ M : ℝ, table1TraceCubic M = 6 * (M - r₁) * (M - r₂) * (M - r₃) := by
  have hcont : Continuous table1TraceCubic := by
    rw [show table1TraceCubic = fun M : ℝ ↦ 6 * M ^ 3 - 252 * M ^ 2 + 2631 * M - 125 from rfl]
    fun_prop
  have hivt_inc : ∀ u v : ℝ, u ≤ v → table1TraceCubic u < 0 → 0 < table1TraceCubic v →
      ∃ r ∈ Ioo u v, table1TraceCubic r = 0 := fun u v huv hu hv ↦ by
    obtain ⟨r, hr, hzr⟩ := intermediate_value_Icc huv hcont.continuousOn ⟨hu.le, hv.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ by rw [← h] at hzr; linarith,
      lt_of_le_of_ne hr.2 fun h ↦ by rw [h] at hzr; linarith⟩, hzr⟩
  obtain ⟨r₁, hr1, hz1⟩ := hivt_inc (4772 / 100000) (4773 / 100000) (by norm_num)
    (by rw [table1TraceCubic_apply]; norm_num) (by rw [table1TraceCubic_apply]; norm_num)
  have h2a : table1TraceCubic (191052 / 10000) ≤ 0 := by rw [table1TraceCubic_apply]; norm_num
  have h2b : 0 ≤ table1TraceCubic (191051 / 10000) := by rw [table1TraceCubic_apply]; norm_num
  obtain ⟨r₂, hr2m, hz2⟩ := intermediate_value_Icc'
    (by norm_num : (191051 / 10000 : ℝ) ≤ 191052 / 10000) hcont.continuousOn ⟨h2a, h2b⟩
  have hr2 : r₂ ∈ Ioo (191051 / 10000 : ℝ) (191052 / 10000 : ℝ) :=
    ⟨lt_of_le_of_ne hr2m.1 fun h ↦ by rw [← h, table1TraceCubic_apply] at hz2; norm_num at hz2,
     lt_of_le_of_ne hr2m.2 fun h ↦ by rw [h, table1TraceCubic_apply] at hz2; norm_num at hz2⟩
  obtain ⟨r₃, hr3, hz3⟩ := hivt_inc 21 23 (by norm_num)
    (by rw [table1TraceCubic_apply]; norm_num) (by rw [table1TraceCubic_apply]; norm_num)
  refine ⟨r₁, r₂, r₃, hr1, hr2, hr3, hz1, hz2, hz3, fun M ↦ ?_⟩
  let A : ℝ := 6 * (r₁ + r₂ + r₃) - 252
  let B : ℝ := 2631 - 6 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)
  let C : ℝ := 6 * r₁ * r₂ * r₃ - 125
  have hpoly : ∀ x : ℝ, table1TraceCubic x - 6 * (x - r₁) * (x - r₂) * (x - r₃) =
      A * x ^ 2 + B * x + C := fun x ↦ by rw [table1TraceCubic_apply]; dsimp only [A, B, C]; ring
  have hd1 : A * r₁ ^ 2 + B * r₁ + C = 0 := by rw [← hpoly r₁, hz1]; ring
  have hd2 : A * r₂ ^ 2 + B * r₂ + C = 0 := by rw [← hpoly r₂, hz2]; ring
  have hd3 : A * r₃ ^ 2 + B * r₃ + C = 0 := by rw [← hpoly r₃, hz3]; ring
  have h12 : A * (r₂ + r₁) + B = 0 := (mul_eq_zero.mp (by
    linear_combination hd2 - hd1 : (r₂ - r₁) * (A * (r₂ + r₁) + B) = 0)).resolve_left
    (by linarith [hr1.2, hr2.1])
  have h13 : A * (r₃ + r₁) + B = 0 := (mul_eq_zero.mp (by
    linear_combination hd3 - hd1 : (r₃ - r₁) * (A * (r₃ + r₁) + B) = 0)).resolve_left
    (by linarith [hr1.2, hr3.1])
  have hA0 : A = 0 := (mul_eq_zero.mp (by linear_combination h13 - h12 :
    A * (r₃ - r₂) = 0)).resolve_right (by linarith [hr2.2, hr3.1])
  have hB0 : B = 0 := by linear_combination h12 - (r₂ + r₁) * hA0
  have hC0 : C = 0 := by linear_combination hd1 - r₁ ^ 2 * hA0 - r₁ * hB0
  linear_combination hpoly M + M ^ 2 * hA0 + M * hB0 + hC0

/-- Unique macrophage concentration `M_NS ∈ (0, table1SaddleNodeM)` at the Neutral Saddle (`NS`)
point for `d = 3, e = 1`. -/
noncomputable def table1NeutralSaddleM : ℝ := Classical.choose table1TraceCubic_roots_factorization

/-- Unique bifurcation value `b_NS = table1EquilB table1NeutralSaddleM` of the Neutral Saddle (`NS`)
point for `d = 3, e = 1` (matching MATCONT `b = 0.43656`). -/
noncomputable def table1NeutralSaddleB : ℝ := table1EquilB table1NeutralSaddleM

/-- Explicit defining formula for `table1NeutralSaddleB`. -/
theorem table1NeutralSaddleB_def : table1NeutralSaddleB = table1EquilB table1NeutralSaddleM := rfl

/-- Unique macrophage concentration `M_HB ∈ (table1SaddleNodeM, 21)` at the Hopf Bifurcation (`HB`)
point for `d = 3, e = 1`. -/
noncomputable def table1HopfM : ℝ :=
  Classical.choose (Classical.choose_spec table1TraceCubic_roots_factorization)

/-- Unique bifurcation value `b_HB = table1EquilB table1HopfM` of the Hopf Bifurcation (`HB`) point
for `d = 3, e = 1` (matching MATCONT `b = 0.2314`). -/
noncomputable def table1HopfB : ℝ := table1EquilB table1HopfM

/-- Explicit defining formula for `table1HopfB`. -/
theorem table1HopfB_def : table1HopfB = table1EquilB table1HopfM := rfl

private noncomputable def table1ThirdTraceRoot : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    table1TraceCubic_roots_factorization))

private lemma table1TraceCubic_three_roots_spec :
    table1NeutralSaddleM ∈ Ioo (4772 / 100000 : ℝ) (4773 / 100000 : ℝ) ∧
      table1HopfM ∈ Ioo (191051 / 10000 : ℝ) (191052 / 10000 : ℝ) ∧
      table1ThirdTraceRoot ∈ Ioo (21 : ℝ) 23 ∧
      table1TraceCubic table1NeutralSaddleM = 0 ∧ table1TraceCubic table1HopfM = 0 ∧
      table1TraceCubic table1ThirdTraceRoot = 0 ∧
      ∀ M : ℝ, table1TraceCubic M =
        6 * (M - table1NeutralSaddleM) * (M - table1HopfM) * (M - table1ThirdTraceRoot) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    table1TraceCubic_roots_factorization))

/-- **Unique Neutral Saddle (`NS`) characterization**: `table1NeutralSaddleM` is the unique root
of `J.trace = 0` on `Ioo 0 table1SaddleNodeM`, satisfying `table1NeutralSaddleM ∈
Ioo (4772/100000) (4773/100000)` and `table1NeutralSaddleB ∈ Ioo (4365/10000) (4367/10000)`. -/
theorem table1_unique_neutralSaddle :
    table1NeutralSaddleM ∈ Ioo (4772 / 100000 : ℝ) (4773 / 100000 : ℝ) ∧
      table1NeutralSaddleM ∈ Ioo 0 table1SaddleNodeM ∧
      table1NeutralSaddleB ∈ Ioo (4365 / 10000 : ℝ) (4367 / 10000 : ℝ) ∧
      table1SaddleNodeB < table1NeutralSaddleB ∧
      ∀ M ∈ Ioo 0 table1SaddleNodeM,
        (reducedJacobian (table1Params (table1EquilB M) 3 1)
          (table1EquilMonocyte M) M).trace = 0 ↔ M = table1NeutralSaddleM := by
  obtain ⟨hNS, hHB, h3, _, _, _, hfac⟩ := table1TraceCubic_three_roots_spec
  have hSN := table1SaddleNodeM_mem_Ioo; have hSN_B := table1SaddleNodeB_mem_Ioo
  have hNS_Ioo : table1NeutralSaddleM ∈ Ioo 0 table1SaddleNodeM :=
    ⟨by linarith [hNS.1], by linarith [hNS.2, hSN.1]⟩
  have hB_mem : table1NeutralSaddleB ∈ Ioo (4365 / 10000 : ℝ) (4367 / 10000 : ℝ) := by
    rw [table1NeutralSaddleB_def]
    exact ⟨(by rw [table1EquilB_apply]; norm_num : (4365 / 10000 : ℝ) < _).trans
        (strictAntiOn_table1EquilB hNS_Ioo ⟨by norm_num, by linarith [hSN.1]⟩ hNS.2),
      (strictAntiOn_table1EquilB ⟨by norm_num, by linarith [hSN.1]⟩ hNS_Ioo hNS.1).trans
        (by rw [table1EquilB_apply]; norm_num)⟩
  refine ⟨hNS, hNS_Ioo, hB_mem, by linarith [hB_mem.1, hSN_B.2], fun M hM ↦ ?_⟩
  have hM_21 : M ∈ Ioo (0 : ℝ) 21 := ⟨hM.1, by linarith [hM.2, hSN.2]⟩
  obtain ⟨-, -, -, -, htr, -, -⟩ := table1Equil_trace_and_det hM_21
  rw [htr, div_eq_zero_iff, or_iff_left
    (mul_pos (mul_pos (by norm_num) hM_21.1) (sub_pos.mpr hM_21.2)).ne', hfac]
  refine ⟨fun hm ↦ ?_, fun h ↦ by rw [h]; ring⟩
  rcases mul_eq_zero.mp hm with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · linarith [(mul_eq_zero.mp h1').resolve_left (by norm_num : (6 : ℝ) ≠ 0)]
    · exfalso; linarith [hM.2, hSN.2, hHB.1]
  · exfalso; linarith [hM_21.2, h3.1]

/-- **Dynamical properties at the Neutral Saddle (`NS`) point `b = table1NeutralSaddleB`**:
`lowerEquil (table1Params table1NeutralSaddleB 3 1)` equals `(table1EquilMonocyte
table1NeutralSaddleM, table1NeutralSaddleM)` and has `J.trace = 0`, `J.det < 0`, opposite real
characteristic roots `± √(-J.det)` summing to zero, and `¬ ODE.IsLyapunovStable`. -/
theorem table1NeutralSaddle_properties :
    let p := table1Params table1NeutralSaddleB 3 1
    let J := reducedJacobian p (lowerEquil p).1 (lowerEquil p).2
    lowerEquil p = (table1EquilMonocyte table1NeutralSaddleM, table1NeutralSaddleM) ∧
      J.trace = 0 ∧ J.det < 0 ∧
      (∀ μ : ℂ, (J.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = ((Real.sqrt (-J.det) : ℝ) : ℂ) ∨ μ = ((-Real.sqrt (-J.det) : ℝ) : ℂ)) ∧
      ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) := by
  intro p J
  obtain ⟨_, hNS_Ioo, _, hgt_SN, huniq⟩ := table1_unique_neutralSaddle
  have htwo := table1_two_equil_of_gt_saddleNodeB hgt_SN
  have hMl_eq : lowerEquilM p = table1NeutralSaddleM := by
    by_contra hne
    rcases lt_trichotomy (lowerEquilM p) table1NeutralSaddleM with hlt | heq | hgt
    · have := strictAntiOn_table1EquilB htwo.2.2.1 hNS_Ioo hlt
      rw [htwo.2.2.2.2.1, ← table1NeutralSaddleB_def] at this; linarith
    · exact hne heq
    · have := strictAntiOn_table1EquilB hNS_Ioo htwo.2.2.1 hgt
      rw [htwo.2.2.2.2.1, ← table1NeutralSaddleB_def] at this; linarith
  have hlo : lowerEquil p = (table1EquilMonocyte table1NeutralSaddleM, table1NeutralSaddleM) := by
    rw [htwo.2.2.2.2.2.2.1, hMl_eq]
  have htr0 : J.trace = 0 := by
    dsimp only [J, p]; rw [hlo, table1NeutralSaddleB_def]; exact (huniq _ hNS_Ioo).mpr rfl
  have hdet_neg := htwo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsq : ((Real.sqrt (-J.det) : ℝ) : ℂ) ^ 2 = -(J.det : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by linarith)
  refine ⟨hlo, htr0, hdet_neg, fun μ ↦ ?_, not_isLyapunovStable_lowerEquil
    (isPositive_table1Params (by have := table1SaddleNodeB_mem_Ioo; linarith)
      (by norm_num) (by norm_num)) htwo.1 htwo.2.1⟩
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two, htr0]
  have hfac : μ ^ 2 - ((0 : ℝ) : ℂ) * μ + (J.det : ℂ) =
      (μ - ((Real.sqrt (-J.det) : ℝ) : ℂ)) * (μ - ((-Real.sqrt (-J.det) : ℝ) : ℂ)) := by
    push_cast; linear_combination hsq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Unique Hopf Bifurcation (`HB`) characterization**: `table1HopfM` is the unique root of
`J.trace = 0` on `Ioo table1SaddleNodeM 21`, satisfying `table1HopfM ∈ Ioo (191051/10000)
(191052/10000)` and `table1HopfB ∈ Ioo (23139/100000) (23142/100000)`. -/
theorem table1_unique_hopfBifurcation :
    table1HopfM ∈ Ioo (191051 / 10000 : ℝ) (191052 / 10000 : ℝ) ∧
      table1HopfM ∈ Ioo table1SaddleNodeM 21 ∧
      table1HopfB ∈ Ioo (23139 / 100000 : ℝ) (23142 / 100000 : ℝ) ∧
      table1SaddleNodeB < table1HopfB ∧
      ∀ M ∈ Ioo table1SaddleNodeM 21,
        (reducedJacobian (table1Params (table1EquilB M) 3 1)
          (table1EquilMonocyte M) M).trace = 0 ↔ M = table1HopfM := by
  obtain ⟨hNS, hHB, h3, _, _, _, hfac⟩ := table1TraceCubic_three_roots_spec
  have hSN := table1SaddleNodeM_mem_Ioo; have hSN_B := table1SaddleNodeB_mem_Ioo
  have hHB_Ioo : table1HopfM ∈ Ioo table1SaddleNodeM 21 :=
    ⟨by linarith [hSN.2, hHB.1], by linarith [hHB.2]⟩
  have hB_mem : table1HopfB ∈ Ioo (23139 / 100000 : ℝ) (23142 / 100000 : ℝ) := by
    rw [table1HopfB_def]
    exact ⟨(by rw [table1EquilB_apply]; norm_num : (23139 / 100000 : ℝ) < _).trans
        (strictMonoOn_table1EquilB ⟨by linarith [hSN.2], by norm_num⟩ hHB_Ioo hHB.1),
      (strictMonoOn_table1EquilB hHB_Ioo ⟨by linarith [hSN.2], by norm_num⟩ hHB.2).trans
        (by rw [table1EquilB_apply]; norm_num)⟩
  refine ⟨hHB, hHB_Ioo, hB_mem, by linarith [hB_mem.1, hSN_B.2], fun M hM ↦ ?_⟩
  have hM_21 : M ∈ Ioo (0 : ℝ) 21 := ⟨by linarith [hSN.1, hM.1], hM.2⟩
  obtain ⟨-, -, -, -, htr, -, -⟩ := table1Equil_trace_and_det hM_21
  rw [htr, div_eq_zero_iff, or_iff_left
    (mul_pos (mul_pos (by norm_num) hM_21.1) (sub_pos.mpr hM_21.2)).ne', hfac]
  refine ⟨fun hm ↦ ?_, fun h ↦ by rw [h]; ring⟩
  rcases mul_eq_zero.mp hm with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · exfalso; linarith [(mul_eq_zero.mp h1').resolve_left (by norm_num : (6 : ℝ) ≠ 0),
        hM.1, hSN.1, hNS.2]
    · linarith
  · exfalso; linarith [hM_21.2, h3.1]

private lemma table1_upperEquilM_of_equilB {b : ℝ} (hb : table1SaddleNodeB < b) :
    let p := table1Params b 3 1
    (b < table1HopfB → upperEquilM p ∈ Ioo table1SaddleNodeM table1HopfM) ∧
      (b = table1HopfB → upperEquilM p = table1HopfM) ∧
      (table1HopfB < b → upperEquilM p ∈ Ioo table1HopfM 21) := by
  intro p
  have hHB_Ioo := table1_unique_hopfBifurcation.2.1
  have htwo := table1_two_equil_of_gt_saddleNodeB hb
  have hMu := htwo.2.2.2.1; have hbu := htwo.2.2.2.2.2.1
  refine ⟨fun hlt ↦ ⟨hMu.1, ?_⟩, fun heq ↦ ?_, fun hgt ↦ ⟨?_, hMu.2⟩⟩
  · by_contra hge; push Not at hge
    have hm := strictMonoOn_table1EquilB.monotoneOn hHB_Ioo hMu hge
    rw [hbu, ← table1HopfB_def] at hm; linarith
  · by_contra hne
    rcases lt_trichotomy (upperEquilM p) table1HopfM with h1 | h2 | h3
    · have := strictMonoOn_table1EquilB hMu hHB_Ioo h1
      rw [hbu, ← table1HopfB_def] at this; linarith
    · exact hne h2
    · have := strictMonoOn_table1EquilB hHB_Ioo hMu h3
      rw [hbu, ← table1HopfB_def] at this; linarith
  · by_contra hle; push Not at hle
    have hm := strictMonoOn_table1EquilB.monotoneOn hMu hHB_Ioo hle
    rw [hbu, ← table1HopfB_def] at hm; linarith

/-- **Hopf Bifurcation (`HB`) spectrum and transversality sign change at `b = table1HopfB`**:
at `upperEquil (table1Params table1HopfB 3 1) = (table1EquilMonocyte table1HopfM, table1HopfM)`,
one has `J.trace = 0`, `0 < J.det`, purely imaginary conjugate characteristic roots
`± i √(J.det)`, and strict trace sign change across `table1HopfB` (`0 < J.trace` for
`b ∈ Ioo table1SaddleNodeB table1HopfB`, `J.trace < 0` for `b > table1HopfB`). -/
theorem table1Hopf_properties :
    let p_HB := table1Params table1HopfB 3 1
    let J_HB := reducedJacobian p_HB (upperEquil p_HB).1 (upperEquil p_HB).2
    upperEquil p_HB = (table1EquilMonocyte table1HopfM, table1HopfM) ∧
      J_HB.trace = 0 ∧ 0 < J_HB.det ∧
      (∀ μ : ℂ, (J_HB.map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ) ∨
          μ = -Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) ∧
      (∀ b ∈ Ioo table1SaddleNodeB table1HopfB,
        0 < (reducedJacobian (table1Params b 3 1) (upperEquil (table1Params b 3 1)).1
          (upperEquil (table1Params b 3 1)).2).trace) ∧
      (∀ b > table1HopfB,
        (reducedJacobian (table1Params b 3 1) (upperEquil (table1Params b 3 1)).1
          (upperEquil (table1Params b 3 1)).2).trace < 0) := by
  intro p_HB J_HB
  obtain ⟨hNS, _, h3, _, _, _, hfac⟩ := table1TraceCubic_three_roots_spec
  obtain ⟨_, hHB_Ioo, _, hgt_SN, huniq⟩ := table1_unique_hopfBifurcation
  have htwo := table1_two_equil_of_gt_saddleNodeB hgt_SN
  have hup_exact : upperEquil p_HB = (table1EquilMonocyte table1HopfM, table1HopfM) := by
    rw [htwo.2.2.2.2.2.2.2.1, (table1_upperEquilM_of_equilB hgt_SN).2.1 rfl]
  have htr0 : J_HB.trace = 0 := by
    dsimp only [J_HB, p_HB]; rw [hup_exact, table1HopfB_def]; exact (huniq _ hHB_Ioo).mpr rfl
  have hdet_pos : 0 < J_HB.det := htwo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsqC : ((Real.sqrt J_HB.det : ℝ) : ℂ) ^ 2 = (J_HB.det : ℂ) := by
    exact_mod_cast Real.sq_sqrt hdet_pos.le
  refine ⟨hup_exact, htr0, hdet_pos, fun μ ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
      ← Matrix.trace_fin_two, ← Matrix.det_fin_two, htr0]
    have hfacC : μ ^ 2 - ((0 : ℝ) : ℂ) * μ + (J_HB.det : ℂ) =
        (μ - Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) *
          (μ - -Complex.I * ((Real.sqrt J_HB.det : ℝ) : ℂ)) := by
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; linear_combination -hsqC + ((Real.sqrt J_HB.det : ℝ) : ℂ) ^ 2 * hI
    rw [hfacC, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have htwo_b := table1_two_equil_of_gt_saddleNodeB hb.1
    have hMu := htwo_b.2.2.2.1; have hSN := table1SaddleNodeM_mem_Ioo
    have hMu_21 : upperEquilM (table1Params b 3 1) ∈ Ioo (0 : ℝ) 21 :=
      ⟨by linarith [hSN.1, hMu.1], hMu.2⟩
    have hMu_lt := (table1_upperEquilM_of_equilB hb.1).1 hb.2
    rw [htwo_b.2.2.2.2.2.2.2.1]; nth_rw 1 [← htwo_b.2.2.2.2.2.1]
    rw [(table1Equil_trace_and_det hMu_21).2.2.2.2.1]
    refine div_pos ?_ (mul_pos (mul_pos (by norm_num) hMu_21.1) (sub_pos.mpr hMu_21.2))
    rw [hfac]; exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos (by norm_num)
      (by linarith [hNS.2, hSN.1, hMu_lt.1])) (by linarith [hMu_lt.2]))
      (by linarith [hMu_21.2, h3.1])
  · have hb_sn := hgt_SN.trans hb
    have htwo_b := table1_two_equil_of_gt_saddleNodeB hb_sn
    have hMu := htwo_b.2.2.2.1; have hSN := table1SaddleNodeM_mem_Ioo
    have hMu_21 : upperEquilM (table1Params b 3 1) ∈ Ioo (0 : ℝ) 21 :=
      ⟨by linarith [hSN.1, hMu.1], hMu.2⟩
    have hMu_gt := (table1_upperEquilM_of_equilB hb_sn).2.2 hb
    rw [htwo_b.2.2.2.2.2.2.2.1]; nth_rw 1 [← htwo_b.2.2.2.2.2.1]
    rw [(table1Equil_trace_and_det hMu_21).2.2.2.2.1]
    refine div_neg_of_neg_of_pos ?_
      (mul_pos (mul_pos (by norm_num) hMu_21.1) (sub_pos.mpr hMu_21.2))
    rw [hfac]; exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num)
      (by linarith [hNS.2, hSN.1, hMu.1])) (by linarith [hMu_gt.1]))
      (by linarith [hMu_21.2, h3.1])

/-- **General `(d, e)` rational Hopf cubic coefficient along `table1Params`**: for any `0 < d`,
`0 < e`, `0 < M`, and `0 < 22 * d - 3 * (M * e + 1)` on the Hopf locus (`J.trace = 0`),
`atheroHopfCubicFromDet` evaluates to a compact algebraic combination of `J.det` and the Taylor
jet coefficients. -/
theorem atheroHopfCubicFromDet_table1_gen {d e M : ℝ} (hd : 0 < d) (he : 0 < e) (hM : 0 < M)
    (hW : 0 < 22 * d - 3 * (M * e + 1))
    (htr : (reducedJacobian
      (table1Params (5 * (M * e + 1) / (4 * M * (22 * d - 3 * (M * e + 1)))) d e)
      (3 * (M * e + 1) / (22 * d - 3 * (M * e + 1))) M).trace = 0) :
    let X := M * e + 1; let W := 22 * d - 3 * X
    let m := 3 * X / W; let b := 5 * X / (4 * M * W)
    let p := table1Params b d e; let J := reducedJacobian p m M
    let l₁ := W / (3 * X); let l₂₁ := 50 * W / (9 * X); let q₂₁ := 25 * W ^ 2 / (99 * d * X)
    let p1_20 := -3 * W ^ 2 / (27500 * d ^ 2); let p1_11_1 := -W / (22 * d)
    let p1_02_2 := 50 * W / (9 * X)
    let p1_12_2 := 50 * W ^ 2 * (3 * X - 11 * d) / (297 * d * X ^ 2)
    let p2_20_m1 := 9 * W * (W ^ 2 + 55 * d * e) / (34375000 * d ^ 3)
    let p2_10_m1 := -9 * (2 * M * W + 5 * X) / (125000 * d * M)
    let p2_11_0 := -1 / (20 * M) + W * (2 * M * W + 5 * X) / (2500 * d * M * X) +
      3 * (W ^ 2 + 55 * d * e) / (27500 * d ^ 2)
    let p2_21_0 := -(l₁ * p2_11_0 + l₂₁ * p2_20_m1 + q₂₁ * p2_10_m1)
    atheroHopfCubicFromDet p m M (J 0 0) (J 0 1) J.det =
      (2 * J.det * p1_12_2 + 2 * p2_21_0 + p1_11_1 * (2 * p1_20 + 2 * J.det * p1_02_2) -
        p2_11_0 * (2 * p2_20_m1 / J.det) - 2 * p1_20 * (2 * p2_20_m1) / J.det) / 16 := by
  intro X W m b p J l₁ l₂₁ q₂₁ p1_20 p1_11_1 p1_02_2 p1_12_2 p2_20_m1 p2_10_m1 p2_11_0 p2_21_0
  have hX : X ≠ 0 := (add_pos_of_nonneg_of_pos (mul_nonneg hM.le he.le) zero_lt_one).ne'
  have hW0 : W ≠ 0 := hW.ne'; have hd0 := hd.ne'; have he0 := he.ne'; have hM0 := hM.ne'
  obtain ⟨-, -, -, hD, -, -, h00, h01, -, -, htr_eq, -, -⟩ := table1_gen_jac hd he hM hW
  rw [atheroHopfCubicFromDet_def]; dsimp only [p, J]; rw [hD, h00, h01]
  have halp : -(3 * W / (1250 * d)) / (-99 * e / (625 * W)) = W ^ 2 / (66 * d * e) := by
    field_simp [hd0, he0, hW0]; ring
  have hbet1 : -(1 : ℝ) / (-99 * e / (625 * W)) = 625 * W / (99 * e) := by
    field_simp [he0, hW0]
  have hden25 : 25 * d * X / W ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd0) hX) hW0
  have hl1 : (M * (table1Params b d e).e + 1 + (table1Params b d e).d +
      ((table1Params b d e).f + m) * (table1Params b d e).e * (W ^ 2 / (66 * d * e))) /
      (25 * d * X / W) = l₁ := by
    rw [table1Params_d, table1Params_e, table1Params_f]; dsimp only [l₁]
    rw [div_eq_div_iff hden25 (mul_ne_zero (by norm_num) hX)]
    dsimp only [m]; field_simp [hd0, he0, hW0, hX]; dsimp only [X, W]; ring
  have hl21 : ((table1Params b d e).f + m) * (table1Params b d e).e * (625 * W / (99 * e)) /
      (25 * d * X / W) = l₂₁ := by
    rw [table1Params_e, table1Params_f]; dsimp only [l₂₁]
    rw [div_eq_div_iff hden25 (mul_ne_zero (by norm_num) hX)]
    dsimp only [m]; field_simp [hd0, he0, hW0, hX]; dsimp only [X, W]; ring
  have hq1 : (table1Params b d e).e * (W ^ 2 / (66 * d * e)) / (25 * d * X / W) =
      W ^ 3 / (1650 * d ^ 2 * X) := by
    rw [table1Params_e]; field_simp [hd0, he0, hW0, hX]; ring
  have hq21 : (table1Params b d e).e * (625 * W / (99 * e)) / (25 * d * X / W) = q₂₁ := by
    rw [table1Params_e]; dsimp only [q₂₁]; field_simp [hd0, he0, hW0, hX]; ring
  rw [halp, hbet1, hl1, hl21, hq1, hq21]
  have hk1 : (table1Params b d e).a * (table1Params b d e).d / (1 + (table1Params b d e).σ) =
      d / 2 := by rw [table1Params_a, table1Params_d, table1Params_σ]; ring
  have hk2 : -(table1Params b d e).b * (table1Params b d e).d = -5 * d * X / (4 * M * W) := by
    rw [table1Params_b, table1Params_d]; dsimp only [b]; ring
  have hp1_00 : d / 2 * m ^ 2 / (25 * d * X / W) = 9 * X / (50 * W) := by
    dsimp only [m]; field_simp [hd0, hW0, hX]; ring
  have hp1_10 : 2 * (d / 2) * m / (25 * d * X / W) - l₁ * (9 * X / (50 * W)) = 3 / 50 := by
    dsimp only [m, l₁]; field_simp [hd0, hW0, hX]; ring
  have hp1_01 : -(l₂₁ * (9 * X / (50 * W))) = -1 := by dsimp only [l₂₁]; field_simp [hW0, hX]
  have hp1_20 : d / 2 / (25 * d * X / W) -
      (l₁ * (3 / 50) + W ^ 3 / (1650 * d ^ 2 * X) * (9 * X / (50 * W))) = p1_20 := by
    dsimp only [l₁, p1_20]; field_simp [hd0, hW0, hX]; ring
  have hp1_11 : -(l₁ * -1 + l₂₁ * (3 / 50) + q₂₁ * (9 * X / (50 * W))) = p1_11_1 := by
    dsimp only [l₁, l₂₁, q₂₁, p1_11_1]; field_simp [hd0, hW0, hX]; ring
  have hp1_02 : -(l₂₁ * (-1 : ℝ)) = p1_02_2 := by dsimp only [l₂₁, p1_02_2]; ring
  have hp1_30 : -(l₁ * p1_20 + W ^ 3 / (1650 * d ^ 2 * X) * (3 / 50)) = 0 := by
    dsimp only [l₁, p1_20]; field_simp [hd0, hX]; ring
  have hp1_12 : -(l₁ * p1_02_2 + l₂₁ * p1_11_1 + q₂₁ * (-1 : ℝ)) = p1_12_2 := by
    dsimp only [l₁, l₂₁, q₂₁, p1_02_2, p1_11_1, p1_12_2]; field_simp [hd0, hX]; ring
  have hp2_00 : -(3 * W / (1250 * d) * (d / 2 * m ^ 2) +
        -99 * e / (625 * W) * (-5 * d * X / (4 * M * W) * m * M)) / (25 * d * X / W) =
      -27 * X * (W ^ 2 + 55 * d * e) / (62500 * d * W ^ 2) := by
    dsimp only [m]; field_simp [hd0, hM0, hW0, hX]; ring
  have hp2_10 : -(3 * W / (1250 * d) * (2 * (d / 2) * m) +
        -99 * e / (625 * W) * (-5 * d * X / (4 * M * W) * (M + m * (W ^ 2 / (66 * d * e))))) /
      (25 * d * X / W) - l₁ * (-27 * X * (W ^ 2 + 55 * d * e) / (62500 * d * W ^ 2)) =
      p2_10_m1 := by
    dsimp only [m, l₁, p2_10_m1]; field_simp [hd0, he0, hM0, hW0, hX]; ring
  have hp2_01 : -(-99 * e / (625 * W) * (-5 * d * X / (4 * M * W) * m * (625 * W / (99 * e)))) /
      (25 * d * X / W) - l₂₁ * (-27 * X * (W ^ 2 + 55 * d * e) / (62500 * d * W ^ 2)) = 0 := by
    have htr_num : 3 * (2 * M * W ^ 2 - 5 * d * (3 * X + 22)) = 0 := by
      have htr0 : (reducedJacobian p m M).trace = 0 := htr
      rw [htr_eq] at htr0
      exact (div_eq_zero_iff.mp htr0).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd0) hM0) hW0)
    dsimp only [W, X] at htr_num
    dsimp only [m, l₂₁]; field_simp [hd0, he0, hM0, hW0, hX]
    linear_combination 22500 * htr_num
  have hp2_20 : -(3 * W / (1250 * d) * (d / 2) +
        -99 * e / (625 * W) * (-5 * d * X / (4 * M * W) * (W ^ 2 / (66 * d * e)))) /
      (25 * d * X / W) - (l₁ * p2_10_m1 + W ^ 3 / (1650 * d ^ 2 * X) *
        (-27 * X * (W ^ 2 + 55 * d * e) / (62500 * d * W ^ 2))) = p2_20_m1 := by
    dsimp only [l₁, p2_10_m1, p2_20_m1]; field_simp [hd0, he0, hM0, hW0, hX]; ring
  have hp2_11 : -(-99 * e / (625 * W) * (-5 * d * X / (4 * M * W) * (625 * W / (99 * e)))) /
      (25 * d * X / W) - (l₁ * 0 + l₂₁ * p2_10_m1 +
        q₂₁ * (-27 * X * (W ^ 2 + 55 * d * e) / (62500 * d * W ^ 2))) = p2_11_0 := by
    dsimp only [l₂₁, q₂₁, p2_10_m1, p2_11_0]; field_simp [hd0, he0, hM0, hW0, hX]; ring
  rw [hk1, hk2, hp1_00, hp1_10, hp1_01, hp1_20, hp1_11, hp1_02, hp1_30, hp1_12,
    hp2_00, hp2_10, hp2_01, hp2_20, hp2_11]
  simp only [mul_zero, neg_zero, add_zero, zero_add]; ring

/-- **Exact rational MATCONT `α = Re(c₁(0))` formula at the Hopf bifurcation (`HB`)**: at
`M = table1HopfM`, `matcontHopfAlpha` reduces modulo `table1TraceCubic M = 0` to the ratio of two
quadratics in `M`. -/
theorem table1Hopf_matcontAlpha_eq_rat :
    let p_HB := table1Params table1HopfB 3 1
    let J_HB := reducedJacobian p_HB (upperEquil p_HB).1 (upperEquil p_HB).2
    matcontHopfAlpha (reducedField p_HB) (upperEquil p_HB) J_HB =
      ((189 / 80) - (497017 / 10000) * table1HopfM + (6223 / 2500) * table1HopfM ^ 2) /
        ((8333875 / 36) - (72879214 / 15) * table1HopfM + (2705359 / 12) * table1HopfM ^ 2) := by
  intro p_HB J_HB
  obtain ⟨hHB_mem, hHB_Ioo, _, _, _⟩ := table1_unique_hopfBifurcation
  have htr : table1TraceCubic table1HopfM = 0 := table1TraceCubic_three_roots_spec.2.2.2.2.1
  have hprop := table1Hopf_properties
  have hup := hprop.1; have hdet_pos := hprop.2.2.1; have hSN := table1SaddleNodeM_mem_Ioo
  have hM_21 : table1HopfM ∈ Ioo (0 : ℝ) 21 := ⟨by linarith [hSN.1, hHB_Ioo.1], hHB_Ioo.2⟩
  have h21 : 0 < 21 - table1HopfM := sub_pos.mpr hM_21.2
  have hm : 3 * (table1HopfM + 1) / (3 * (21 - table1HopfM)) =
      table1EquilMonocyte table1HopfM := by
    rw [table1EquilMonocyte_apply]; field_simp [h21.ne']
  have hb : 5 * (table1HopfM + 1) / (4 * table1HopfM * (3 * (21 - table1HopfM))) =
      table1EquilB table1HopfM := by
    rw [table1EquilB_apply]; field_simp [hM_21.1.ne', h21.ne']; ring
  have htr_gen : (reducedJacobian
      (table1Params (5 * (table1HopfM * 1 + 1) /
        (4 * table1HopfM * (22 * 3 - 3 * (table1HopfM * 1 + 1)))) 3 1)
      (3 * (table1HopfM * 1 + 1) / (22 * 3 - 3 * (table1HopfM * 1 + 1))) table1HopfM).trace =
      0 := by
    rw [show 22 * 3 - 3 * (table1HopfM * 1 + 1) = 3 * (21 - table1HopfM) by ring,
      show table1HopfM * 1 + 1 = table1HopfM + 1 by ring, hm, hb,
      (table1Equil_trace_and_det hM_21).2.2.2.2.1, htr, zero_div]
  have hg := atheroHopfCubicFromDet_table1_gen (d := 3) (e := 1)
    (by norm_num) (by norm_num) hM_21.1 (by linarith) htr_gen
  dsimp only at hg
  rw [show 22 * 3 - 3 * (table1HopfM * 1 + 1) = 3 * (21 - table1HopfM) by ring,
    show table1HopfM * 1 + 1 = table1HopfM + 1 by ring, hm, hb] at hg
  have hdet_pos' : 0 < (reducedJacobian (table1Params (table1EquilB table1HopfM) 3 1)
      (table1EquilMonocyte table1HopfM) table1HopfM).det := by
    rwa [hup, table1HopfB_def] at hdet_pos
  obtain ⟨-, h01, -, -, -, hdet_eq, hnorm⟩ := table1Equil_trace_and_det hM_21
  have hdom : (table1EquilMonocyte table1HopfM, table1HopfM) ∈
      admissibleDom (table1Params (table1EquilB table1HopfM) 3 1) :=
    (table1Equil_pos_and_isEquil hM_21).2.2.2.2.1
  have h01_ne : reducedJacobian (table1Params (table1EquilB table1HopfM) 3 1)
      (table1EquilMonocyte table1HopfM) table1HopfM 0 1 ≠ 0 := by
    rw [h01]; exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) h21.ne')
  dsimp only [J_HB, p_HB]; rw [hup, table1HopfB_def]
  rw [matcontHopfAlpha_reducedField_eq_fromDet hdom (by rw [table1Params_σ]; norm_num)
    h01_ne hdet_pos', hg, hdet_eq, hnorm]
  set M := table1HopfM; set q : ℝ := M ^ 2 + 2 * M - 21; set r : ℝ := -5 * M ^ 2 + 85 * M + 552
  have hM0 : M ≠ 0 := hM_21.1.ne'; have hs0 : 21 - M ≠ 0 := h21.ne'
  have hM1 : M + 1 ≠ 0 := by linarith [hM_21.1]
  have hq0 : q ≠ 0 := by have := table1SaddleNodeM_sq; dsimp only [q]; nlinarith [hSN.1, hHB_Ioo.1]
  have hq1 : r ≠ 0 := by
    have : 19 < M := by linarith [hHB_mem.1]
    have : M < 20 := by linarith [hHB_mem.2]
    dsimp only [r]; nlinarith
  have hden_id : M * (M + 1) * q * (-r) / 5 =
      ((8333875 / 36) - (72879214 / 15) * M + (2705359 / 12) * M ^ 2) := by
    have h := show M * (M + 1) * q * (-r) / 5 = table1TraceCubic M * ((66671 / 36 : ℝ) +
        (1857 / 20) * M + (14 / 3) * M ^ 2 + (1 / 6) * M ^ 3) +
        ((8333875 / 36) - (72879214 / 15) * M + (2705359 / 12) * M ^ 2) by
      dsimp only [q, r]; rw [table1TraceCubic_apply]; ring
    rw [htr, zero_mul, zero_add] at h; exact h
  have hden_nz : M * (M + 1) * q * (-r) / 5 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hM0 hM1) hq0) (neg_ne_zero.mpr hq1))
      (by norm_num)
  rw [← hden_id, eq_div_iff hden_nz]
  apply mul_left_cancel₀ hM1
  trans (table1TraceCubic M * (-(115479 / 50000 : ℝ) + (177612641 / 68750000) * M +
      (7791996 / 4296875) * M ^ 2 - (3269441 / 6875000) * M ^ 3 +
      (158991 / 3437500) * M ^ 4 - (1929 / 859375) * M ^ 5 +
      (234 / 4296875) * M ^ 6 - (9 / 17187500) * M ^ 7) +
    (M + 1) * ((189 / 80) - (497017 / 10000) * M + (6223 / 2500) * M ^ 2))
  · field_simp [hM0, hs0, hM1, hq0, hq1]
    dsimp only [q, r]; rw [table1TraceCubic_apply]; ring
  · rw [htr, zero_mul, zero_add]

/-- **Subcriticality of the `d = 3, e = 1` Hopf bifurcation (`α = 3.7483 × 10⁻⁶ > 0`)**:
at `b = table1HopfB`, `matcontHopfAlpha` lies strictly in `(0.000003748, 0.000003749)`, and
both `planarHopfCubicCoeff` and `kuznetsovFirstLyapunov` are strictly positive. -/
theorem table1Hopf_subcritical_bounds :
    let p_HB := table1Params table1HopfB 3 1
    let J_HB := reducedJacobian p_HB (upperEquil p_HB).1 (upperEquil p_HB).2
    3748 / 1000000000 < matcontHopfAlpha (reducedField p_HB) (upperEquil p_HB) J_HB ∧
      matcontHopfAlpha (reducedField p_HB) (upperEquil p_HB) J_HB < 3749 / 1000000000 ∧
      0 < planarHopfCubicCoeff (reducedField p_HB) (upperEquil p_HB) J_HB ∧
      0 < kuznetsovFirstLyapunov (reducedField p_HB) (upperEquil p_HB) J_HB := by
  intro p_HB J_HB
  obtain ⟨hHB_mem, hHB_Ioo, _, _, _⟩ := table1_unique_hopfBifurcation
  have hprop := table1Hopf_properties
  have hM_21 : table1HopfM ∈ Ioo (0 : ℝ) 21 :=
    ⟨by linarith [table1SaddleNodeM_mem_Ioo.1, hHB_Ioo.1], hHB_Ioo.2⟩
  have h01_ne : J_HB 0 1 ≠ 0 := by
    dsimp only [J_HB, p_HB]; rw [hprop.1, table1HopfB_def, (table1Equil_trace_and_det hM_21).2.1]
    exact div_ne_zero (by norm_num) (by linarith [hM_21.2])
  have hα := table1Hopf_matcontAlpha_eq_rat
  set M := table1HopfM
  have hlo : (191051 / 10000 : ℝ) < M := hHB_mem.1
  have hhi : M < (191052 / 10000 : ℝ) := hHB_mem.2
  have hnum_hi : ((189 / 80 : ℝ) - (497017 / 10000) * M + (6223 / 2500) * M ^ 2) ≤
      ((189 / 80 : ℝ) - (497017 / 10000) * (191052 / 10000) +
        (6223 / 2500) * (191052 / 10000) ^ 2) := by nlinarith
  have hnum_lo : ((189 / 80 : ℝ) - (497017 / 10000) * (191051 / 10000) +
        (6223 / 2500) * (191051 / 10000) ^ 2) ≤
      ((189 / 80 : ℝ) - (497017 / 10000) * M + (6223 / 2500) * M ^ 2) := by nlinarith
  have hden_hi : ((8333875 / 36 : ℝ) - (72879214 / 15) * M + (2705359 / 12) * M ^ 2) ≤
      ((8333875 / 36 : ℝ) - (72879214 / 15) * (191052 / 10000) +
        (2705359 / 12) * (191052 / 10000) ^ 2) := by nlinarith
  have hden_lo : ((8333875 / 36 : ℝ) - (72879214 / 15) * (191051 / 10000) +
        (2705359 / 12) * (191051 / 10000) ^ 2) ≤
      ((8333875 / 36 : ℝ) - (72879214 / 15) * M + (2705359 / 12) * M ^ 2) := by nlinarith
  have hden_neg : (8333875 / 36 : ℝ) - (72879214 / 15) * M + (2705359 / 12) * M ^ 2 < 0 := by
    linarith [show ((8333875 / 36 : ℝ) - (72879214 / 15) * (191052 / 10000) +
      (2705359 / 12) * (191052 / 10000) ^ 2) < 0 by norm_num]
  have hα_lo : 3748 / 1000000000 < matcontHopfAlpha (reducedField p_HB) (upperEquil p_HB) J_HB := by
    rw [hα, lt_div_iff_of_neg hden_neg]; nlinarith
  have hα_hi : matcontHopfAlpha (reducedField p_HB) (upperEquil p_HB) J_HB < 3749 / 1000000000 := by
    rw [hα, div_lt_iff_of_neg hden_neg]; nlinarith
  have hcub := (matcontHopfAlpha_pos_iff (reducedField p_HB) (upperEquil p_HB) hprop.2.1
    hprop.2.2.1 h01_ne).mp (by linarith)
  exact ⟨hα_lo, hα_hi, hcub, (kuznetsovFirstLyapunov_pos_iff (reducedField p_HB) (upperEquil p_HB)
    hprop.2.1 hprop.2.2.1 h01_ne).mpr hcub⟩

/-- **Region I instability (`table1SaddleNodeB < b < table1HopfB`)**: for every `b` in Region I,
both positive interior equilibria `upperEquil (table1Params b 3 1)` and
`lowerEquil (table1Params b 3 1)` are unstable (`¬ ODE.IsLyapunovStable`), while every boundary
equilibrium `(0, M₁)` with `M₁ ≥ 0` is nonlinearly Lyapunov stable. -/
theorem table1_regionI_instability {b : ℝ} (hb : b ∈ Ioo table1SaddleNodeB table1HopfB) :
    let p := table1Params b 3 1
    ¬ ODE.IsLyapunovStable (reducedField p) (upperEquil p) ∧
      ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField p) (0, M₁) := by
  intro p
  have hp : p.IsPositive :=
    isPositive_table1Params (by linarith [table1SaddleNodeB_mem_Ioo.1, hb.1])
      (by norm_num) (by norm_num)
  have htwo := table1_two_equil_of_gt_saddleNodeB hb.1
  have hdom_u : upperEquil p ∈ admissibleDom p := nonneg_quadrant_subset_admissibleDom hp
    ⟨htwo.2.2.2.2.2.2.2.2.2.2.1.le, htwo.2.2.2.2.2.2.2.2.2.2.2.1.le⟩
  exact ⟨not_isLyapunovStable_of_trace_pos_det_pos hp.one_add_σ_pos.ne' hdom_u
      htwo.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (table1Hopf_properties.2.2.2.2.1 b hb)
      htwo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    not_isLyapunovStable_lowerEquil hp htwo.1 htwo.2.1, fun M₁ hM₁ ↦
    isLyapunovStable_boundaryEquil hp.f_pos (by rw [table1Params_e]; linarith)
      hp.one_add_σ_pos (add_pos hp.ε_pos hp.c_pos)⟩

/-- **Region I instability for `defaultTable1Params` (`b = 1 / 5`)**: `1 / 5` lies strictly inside
`(table1SaddleNodeB, table1HopfB)`, so both interior equilibria of `defaultTable1Params` fail
Lyapunov stability while all boundary equilibria `(0, M₁)` (`M₁ ≥ 0`) are Lyapunov stable. -/
theorem defaultTable1Params_regionI_instability :
    (1 / 5 : ℝ) ∈ Ioo table1SaddleNodeB table1HopfB ∧
      ¬ ODE.IsLyapunovStable (reducedField defaultTable1Params) (upperEquil defaultTable1Params) ∧
      ¬ ODE.IsLyapunovStable (reducedField defaultTable1Params) (lowerEquil defaultTable1Params) ∧
      ∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField defaultTable1Params) (0, M₁) := by
  have hmem : (1 / 5 : ℝ) ∈ Ioo table1SaddleNodeB table1HopfB :=
    ⟨by linarith [table1SaddleNodeB_mem_Ioo.2], by linarith [table1_unique_hopfBifurcation.2.2.1.1]⟩
  have hreg := table1_regionI_instability hmem
  simpa only [defaultTable1Params_def] using ⟨hmem, hreg.1, hreg.2.1, hreg.2.2⟩

/-- **Post-Hopf bistability and uniform diffusive PDE stability (`b > table1HopfB`)**: for every
`b > table1HopfB`, `upperEquil (table1Params b 3 1)` is locally asymptotically stable,
`lowerEquil (table1Params b 3 1)` is an unstable saddle (`¬ ODE.IsLyapunovStable`), every
boundary equilibrium `(0, M₁)` (`M₁ ≥ 0`) is nonlinearly Lyapunov stable (bistability), and for
every `0 < D₂ ≤ D₁` the linearization at `upperEquil` excludes Turing instability and satisfies
`μ.re < 0` on every dispersion root `IsAtheroDispersionRoot` for all `κ ≥ 0`. -/
theorem table1_postHopf_bistability_and_pde {b : ℝ} (hb : table1HopfB < b) :
    let p := table1Params b 3 1
    let J := reducedJacobian p (upperEquil p).1 (upperEquil p).2
    ODE.IsLocallyAsymptoticallyStable (reducedField p) (upperEquil p) ∧
      ¬ ODE.IsLyapunovStable (reducedField p) (lowerEquil p) ∧
      (∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField p) (0, M₁)) ∧
      ∀ {D₁ D₂ : ℝ}, 0 < D₂ → D₂ ≤ D₁ →
        ¬ TauCeti.PDE.IsTuringUnstable J (D₂ / D₁) ∧
          ∀ κ ≥ 0, atheroDispersionTrace J D₁ D₂ κ < 0 ∧
            0 < atheroDispersionDet J D₁ D₂ κ ∧
            ∀ μ : ℂ, IsAtheroDispersionRoot J D₁ D₂ κ μ → μ.re < 0 := by
  intro p J
  have hb_SN := table1_unique_hopfBifurcation.2.2.2.1.trans hb
  have hp : p.IsPositive := isPositive_table1Params (by linarith [table1SaddleNodeB_mem_Ioo.1])
    (by norm_num) (by norm_num)
  have htwo := table1_two_equil_of_gt_saddleNodeB hb_SN
  have htr_neg : J.trace < 0 := table1Hopf_properties.2.2.2.2.2 b hb
  have hJ00_pos : 0 ≤ J 0 0 := (not_thm2Cond1_at_pos_interior_equil hp
    htwo.2.2.2.2.2.2.2.2.2.2.1 htwo.2.2.2.2.2.2.2.2.2.2.2.1.le
    htwo.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.le
  refine ⟨isLocallyAsymptoticallyStable_upperEquil_of_trace_neg hp htwo.1 htwo.2.1 htr_neg,
    not_isLyapunovStable_lowerEquil hp htwo.1 htwo.2.1, fun M₁ hM₁ ↦
      isLyapunovStable_boundaryEquil hp.f_pos (by rw [table1Params_e]; linarith)
        hp.one_add_σ_pos (add_pos hp.ε_pos hp.c_pos), fun hD₂ hle ↦
      atheroDispersion_hurwitz_of_D2_le_D1 htr_neg htwo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hJ00_pos
        hD₂ hle⟩

/-- **Clinical regime `b ≥ 1` and all phase-plane / PDE benchmark parameters**: every
`b ∈ {1/4, 3/10, 9/20, 1/2, 51/100, 11/20, 4/5, 3/2, 2}` as well as every `b ≥ 1` satisfies
`table1HopfB < b`, hence enjoys local asymptotic stability of `upperEquil`, bistability with the
monocyte-free boundary branch, and uniform linear diffusive stability with no Turing instability
for all `0 < D₂ ≤ D₁`. -/
theorem table1_clinical_and_benchmark_regimes :
    (∀ b : ℝ, 1 ≤ b → table1HopfB < b ∧
      ODE.IsLocallyAsymptoticallyStable (reducedField (table1Params b 3 1))
        (upperEquil (table1Params b 3 1)) ∧
      ¬ ODE.IsLyapunovStable (reducedField (table1Params b 3 1))
        (lowerEquil (table1Params b 3 1)) ∧
      (∀ M₁ ≥ 0, ODE.IsLyapunovStable (reducedField (table1Params b 3 1)) (0, M₁))) ∧
    (∀ b ∈ ({1 / 4, 3 / 10, 9 / 20, 1 / 2, 51 / 100, 11 / 20, 4 / 5, 3 / 2, 2} : Set ℝ),
      table1HopfB < b ∧
      ODE.IsLocallyAsymptoticallyStable (reducedField (table1Params b 3 1))
        (upperEquil (table1Params b 3 1)) ∧
      (∀ {D₁ D₂ : ℝ}, 0 < D₂ → D₂ ≤ D₁ →
        ¬ TauCeti.PDE.IsTuringUnstable
          (reducedJacobian (table1Params b 3 1) (upperEquil (table1Params b 3 1)).1
            (upperEquil (table1Params b 3 1)).2) (D₂ / D₁) ∧
          ∀ κ ≥ 0, ∀ μ : ℂ, IsAtheroDispersionRoot
            (reducedJacobian (table1Params b 3 1) (upperEquil (table1Params b 3 1)).1
              (upperEquil (table1Params b 3 1)).2) D₁ D₂ κ μ → μ.re < 0)) := by
  have hHB_B := table1_unique_hopfBifurcation.2.2.1
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : table1HopfB < b := by linarith [hHB_B.2]
    have hpost := table1_postHopf_bistability_and_pde hlt
    exact ⟨hlt, hpost.1, hpost.2.1, hpost.2.2.1⟩
  · have hlt : table1HopfB < b := by
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hHB_B.2]
    have hpost := table1_postHopf_bistability_and_pde hlt
    exact ⟨hlt, hpost.1, fun hD₂ hle ↦
      ⟨(hpost.2.2.2 hD₂ hle).1, fun κ hκ μ hμ ↦ (hpost.2.2.2 hD₂ hle).2 κ hκ |>.2.2 μ hμ⟩⟩

end Papers.arxiv_2205_14982

end
