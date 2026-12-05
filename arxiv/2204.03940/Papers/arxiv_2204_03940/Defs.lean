module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Shared Definitions for 3D Multi-Patch Helmholtz IgA-BEM

This module defines the shared geometric, analytic, and boundary-integral carriers and kernels
used across the formalization of `arXiv:2204.03940v1` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` types (`EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `μHE[2]`, `Δ`,
`ParametricSurface`, `BSpline`, and `NURBS`):

1. **Parametric surface patches and fundamental forms**: reference square `unitSquare = [0, 1]^2`,
   axis-aligned subrectangles `paramRect`, unit directional vectors `unitDir`, regular $C^2$
   injective surface patches `IsRegularPatch`, first fundamental form coefficients `coeffE`,
   `coeffF`, `coeffG` and quadratic form `firstFundQuad`, unnormalized second fundamental form
   coefficients `coeffL`, `coeffM`, `coeffN` and quadratic form `secondFundQuad`, metric radius
   `metricRadius`, relative chord displacement `relDisp`, chord distance `chordDist`, directional
   quotients `g1` and `g2`, and weakly singular parametric kernels `singleLayerParamKernel` and
   `doubleLayerParamKernel` (with on-patch specializations `singleLayerSelfKernel` and
   `doubleLayerSelfKernel`).
2. **3D Helmholtz equation and boundary integral operators**: interior/exterior Helmholtz PDE
   solutions `IsHelmholtzSolution`, radial derivative `radialDeriv`, Sommerfeld radiation condition
   `SatisfiesSommerfeld`, fundamental solution `helmholtzGreen` and normal derivative kernel
   `helmholtzNormalGreen`, single- and double-layer surface potential operators `singleLayerOp` and
   `doubleLayerOp`, geometric solid-angle coefficient `geomCoeff`, boundary representation
   potential `repPotential`, and exterior far-field pattern `farFieldPattern`.

## Main declarations

* `Papers.arxiv_2204_03940.unitSquare`, `Papers.arxiv_2204_03940.paramRect`,
  `Papers.arxiv_2204_03940.unitDir`, `Papers.arxiv_2204_03940.IsRegularPatch`
* `Papers.arxiv_2204_03940.coeffE`, `Papers.arxiv_2204_03940.coeffF`,
  `Papers.arxiv_2204_03940.coeffG`, `Papers.arxiv_2204_03940.coeffL`,
  `Papers.arxiv_2204_03940.coeffM`, `Papers.arxiv_2204_03940.coeffN`
* `Papers.arxiv_2204_03940.firstFundQuad`, `Papers.arxiv_2204_03940.secondFundQuad`,
  `Papers.arxiv_2204_03940.metricRadius`, `Papers.arxiv_2204_03940.relDisp`,
  `Papers.arxiv_2204_03940.chordDist`, `Papers.arxiv_2204_03940.g1`,
  `Papers.arxiv_2204_03940.g2`
* `Papers.arxiv_2204_03940.singleLayerParamKernel`,
  `Papers.arxiv_2204_03940.doubleLayerParamKernel`,
  `Papers.arxiv_2204_03940.singleLayerSelfKernel`,
  `Papers.arxiv_2204_03940.doubleLayerSelfKernel`
* `Papers.arxiv_2204_03940.IsHelmholtzSolution`, `Papers.arxiv_2204_03940.radialDeriv`,
  `Papers.arxiv_2204_03940.SatisfiesSommerfeld`, `Papers.arxiv_2204_03940.helmholtzGreen`,
  `Papers.arxiv_2204_03940.helmholtzNormalGreen`, `Papers.arxiv_2204_03940.singleLayerOp`,
  `Papers.arxiv_2204_03940.doubleLayerOp`, `Papers.arxiv_2204_03940.geomCoeff`,
  `Papers.arxiv_2204_03940.repPotential`, `Papers.arxiv_2204_03940.farFieldPattern`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`):
* Section 2 (, lines 197–283, , ,
  , , , , ,
  ): `IsHelmholtzSolution`, `radialDeriv`, `SatisfiesSommerfeld`, `helmholtzGreen`,
  `helmholtzNormalGreen`, `singleLayerOp`, `doubleLayerOp`, `geomCoeff`, `repPotential`,
  `farFieldPattern`.
* Section 3 & Section 4.1 (, , lines 300–305, 425–430, 456,
  , ): `unitSquare`, `paramRect`, `IsRegularPatch`,
  `metricRadius`, `singleLayerParamKernel`, `doubleLayerParamKernel`, `singleLayerSelfKernel`,
  `doubleLayerSelfKernel`.
* Section 7 Appendix (, lines 905–943, , ,
  ): `unitDir`, `relDisp`, `chordDist`, `coeffE`, `coeffF`, `coeffG`, `coeffL`,
  `coeffM`, `coeffN`, `firstFundQuad`, `secondFundQuad`, `g1`, `g2`.

## Formalization notes

None in this module (see `Papers/arxiv_2204_03940/README.md#formalization-notes` for inline
display notes in downstream modules).
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace Laplacian MeasureTheory ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Parametric Domains, Regular Surface Patches, and Fundamental Form Quantities -/

/-- The reference parametric square $D = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set ℝ² :=
  {p : ℝ² | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1}

theorem unitSquare_def :
    unitSquare = {p : ℝ² | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_unitSquare_iff (p : ℝ²) :
    p ∈ unitSquare ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 := by rfl

/-- Axis-aligned parametric rectangle
$[a_1, a_1 + H_1] \times [a_2, a_2 + H_2] \subset \mathbb{R}^2$ with lower-left corner
$(a_1, a_2)$ and edge lengths $H_1, H_2$. -/
def paramRect (a₁ a₂ H₁ H₂ : ℝ) : Set ℝ² :=
  {p : ℝ² | p 0 ∈ Icc a₁ (a₁ + H₁) ∧ p 1 ∈ Icc a₂ (a₂ + H₂)}

theorem paramRect_def (a₁ a₂ H₁ H₂ : ℝ) :
    paramRect a₁ a₂ H₁ H₂ =
      {p : ℝ² | p 0 ∈ Icc a₁ (a₁ + H₁) ∧ p 1 ∈ Icc a₂ (a₂ + H₂)} := by rfl

@[simp]
theorem mem_paramRect_iff (a₁ a₂ H₁ H₂ : ℝ) (p : ℝ²) :
    p ∈ paramRect a₁ a₂ H₁ H₂ ↔
      p 0 ∈ Icc a₁ (a₁ + H₁) ∧ p 1 ∈ Icc a₂ (a₂ + H₂) := by rfl

/-- Unit directional vector $\mathbf{u}(\theta) = (\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
def unitDir (θ : ℝ) : ℝ² :=
  toLp 2 ![Real.cos θ, Real.sin θ]

theorem unitDir_def (θ : ℝ) : unitDir θ = toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

@[simp]
theorem unitDir_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := by rfl

@[simp]
theorem unitDir_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := by rfl

/-- A regular $C^2$ injective surface patch parametrization $\mathbf{F} : \mathbb{R}^2 \to
\mathbb{R}^3$ on $D = [0, 1]^2$: $C^2$ smooth at every point of $D$, regular with nonvanishing
normal cross product $\partial_{t_1}\mathbf{F} \times \partial_{t_2}\mathbf{F} \ne 0$ on $D$, and
injective (without self-intersections) on $D$. -/
def IsRegularPatch (F : ℝ² → ℝ³) : Prop :=
  (∀ p ∈ unitSquare, ContDiffAt ℝ 2 F p) ∧
    (∀ p ∈ unitSquare, normalCross F p ≠ 0) ∧
    InjOn F unitSquare

theorem isRegularPatch_def (F : ℝ² → ℝ³) :
    IsRegularPatch F =
      ((∀ p ∈ unitSquare, ContDiffAt ℝ 2 F p) ∧
        (∀ p ∈ unitSquare, normalCross F p ≠ 0) ∧
        InjOn F unitSquare) := by rfl

@[simp]
theorem isRegularPatch_iff (F : ℝ² → ℝ³) :
    IsRegularPatch F ↔
      (∀ p ∈ unitSquare, ContDiffAt ℝ 2 F p) ∧
        (∀ p ∈ unitSquare, normalCross F p ≠ 0) ∧
        InjOn F unitSquare := by rfl

/-- First fundamental form coefficient $E(\mathbf{s}) = \partial_{t_1}\mathbf{F}(\mathbf{s}) \cdot
\partial_{t_1}\mathbf{F}(\mathbf{s})$. -/
def coeffE (F : ℝ² → ℝ³) (s : ℝ²) : ℝ :=
  inner ℝ (paramTangent F s 0) (paramTangent F s 0)

theorem coeffE_def (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffE F s = inner ℝ (paramTangent F s 0) (paramTangent F s 0) := by rfl

@[simp]
theorem coeffE_apply (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffE F s = firstFundForm F s 0 0 := by
  exact (firstFundForm_apply F s 0 0).symm

/-- First fundamental form coefficient $F(\mathbf{s}) = \partial_{t_1}\mathbf{F}(\mathbf{s}) \cdot
\partial_{t_2}\mathbf{F}(\mathbf{s})$. -/
def coeffF (F : ℝ² → ℝ³) (s : ℝ²) : ℝ :=
  inner ℝ (paramTangent F s 0) (paramTangent F s 1)

theorem coeffF_def (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffF F s = inner ℝ (paramTangent F s 0) (paramTangent F s 1) := by rfl

@[simp]
theorem coeffF_apply (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffF F s = firstFundForm F s 0 1 := by
  exact (firstFundForm_apply F s 0 1).symm

/-- First fundamental form coefficient $G(\mathbf{s}) = \partial_{t_2}\mathbf{F}(\mathbf{s}) \cdot
\partial_{t_2}\mathbf{F}(\mathbf{s})$. -/
def coeffG (F : ℝ² → ℝ³) (s : ℝ²) : ℝ :=
  inner ℝ (paramTangent F s 1) (paramTangent F s 1)

theorem coeffG_def (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffG F s = inner ℝ (paramTangent F s 1) (paramTangent F s 1) := by rfl

@[simp]
theorem coeffG_apply (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffG F s = firstFundForm F s 1 1 := by
  exact (firstFundForm_apply F s 1 1).symm

/-- Unnormalized second fundamental form coefficient $L(\mathbf{s}) =
\boldsymbol{\nu}(\mathbf{s}) \cdot \partial_{t_1}^2 \mathbf{F}(\mathbf{s})$ with respect to the
cross-product normal $\boldsymbol{\nu} = \partial_{t_1}\mathbf{F} \times
\partial_{t_2}\mathbf{F}$. -/
def coeffL (F : ℝ² → ℝ³) (s : ℝ²) : ℝ :=
  inner ℝ (normalCross F s) (paramSecondDeriv F s 0 0)

theorem coeffL_def (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffL F s = inner ℝ (normalCross F s) (paramSecondDeriv F s 0 0) := by rfl

/-- Unnormalized second fundamental form coefficient $M(\mathbf{s}) =
\boldsymbol{\nu}(\mathbf{s}) \cdot \partial_{t_1}\partial_{t_2} \mathbf{F}(\mathbf{s})$ with
respect to $\boldsymbol{\nu} = \partial_{t_1}\mathbf{F} \times \partial_{t_2}\mathbf{F}$. -/
def coeffM (F : ℝ² → ℝ³) (s : ℝ²) : ℝ :=
  inner ℝ (normalCross F s) (paramSecondDeriv F s 0 1)

theorem coeffM_def (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffM F s = inner ℝ (normalCross F s) (paramSecondDeriv F s 0 1) := by rfl

/-- Unnormalized second fundamental form coefficient $N(\mathbf{s}) =
\boldsymbol{\nu}(\mathbf{s}) \cdot \partial_{t_2}^2 \mathbf{F}(\mathbf{s})$ with respect to
$\boldsymbol{\nu} = \partial_{t_1}\mathbf{F} \times \partial_{t_2}\mathbf{F}$. -/
def coeffN (F : ℝ² → ℝ³) (s : ℝ²) : ℝ :=
  inner ℝ (normalCross F s) (paramSecondDeriv F s 1 1)

theorem coeffN_def (F : ℝ² → ℝ³) (s : ℝ²) :
    coeffN F s = inner ℝ (normalCross F s) (paramSecondDeriv F s 1 1) := by rfl

/-- Bivariate homogeneous quadratic form $\mathbf{z}^\top M_{\mathbf{s}} \mathbf{z} =
E z_1^2 + 2 F z_1 z_2 + G z_2^2$ associated with the first fundamental form at $\mathbf{s}$. -/
def firstFundQuad (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  coeffE F s * z 0 ^ 2 + 2 * coeffF F s * z 0 * z 1 + coeffG F s * z 1 ^ 2

theorem firstFundQuad_def (F : ℝ² → ℝ³) (s z : ℝ²) :
    firstFundQuad F s z =
      coeffE F s * z 0 ^ 2 + 2 * coeffF F s * z 0 * z 1 + coeffG F s * z 1 ^ 2 := by rfl

/-- Bivariate homogeneous quadratic form $L z_1^2 + 2 M z_1 z_2 + N z_2^2$ associated with the
unnormalized second fundamental form at $\mathbf{s}$. -/
def secondFundQuad (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  coeffL F s * z 0 ^ 2 + 2 * coeffM F s * z 0 * z 1 + coeffN F s * z 1 ^ 2

theorem secondFundQuad_def (F : ℝ² → ℝ³) (s z : ℝ²) :
    secondFundQuad F s z =
      coeffL F s * z 0 ^ 2 + 2 * coeffM F s * z 0 * z 1 + coeffN F s * z 1 ^ 2 := by rfl

/-- Intrinsic tangent metric radius $R_{\mathbf{s}}(\mathbf{z}) =
\sqrt{\mathbf{z}^\top M_{\mathbf{s}} \mathbf{z}}$. -/
def metricRadius (F : ℝ² → ℝ³) (s z : ℝ²) : ℝ :=
  Real.sqrt (firstFundQuad F s z)

theorem metricRadius_def (F : ℝ² → ℝ³) (s z : ℝ²) :
    metricRadius F s z = Real.sqrt (firstFundQuad F s z) := by rfl

@[simp]
theorem metricRadius_apply (F : ℝ² → ℝ³) (s z : ℝ²) :
    metricRadius F s z = Real.sqrt (firstFundQuad F s z) := by rfl

/-- Relative chord vector $\mathbf{r}_{\mathbf{s}}(\mathbf{t}) = \mathbf{F}(\mathbf{t}) -
\mathbf{F}(\mathbf{s})$. -/
def relDisp (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ³ :=
  F t - F s

theorem relDisp_def (F : ℝ² → ℝ³) (s t : ℝ²) : relDisp F s t = F t - F s := by rfl

@[simp]
theorem relDisp_apply (F : ℝ² → ℝ³) (s t : ℝ²) : relDisp F s t = F t - F s := by rfl

/-- Euclidean chord distance $r_{\mathbf{s}}(\mathbf{t}) =
\|\mathbf{F}(\mathbf{t}) - \mathbf{F}(\mathbf{s})\|_2$. -/
def chordDist (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  ‖relDisp F s t‖

theorem chordDist_def (F : ℝ² → ℝ³) (s t : ℝ²) : chordDist F s t = ‖relDisp F s t‖ := by rfl

@[simp]
theorem chordDist_apply (F : ℝ² → ℝ³) (s t : ℝ²) : chordDist F s t = ‖F t - F s‖ := by rfl

/-- Parametric-to-physical distance quotient $g_{1,\mathbf{s}}(\mathbf{t}) =
\|\mathbf{t} - \mathbf{s}\|_2 / r_{\mathbf{s}}(\mathbf{t})$. -/
def g1 (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  ‖t - s‖ / chordDist F s t

theorem g1_def (F : ℝ² → ℝ³) (s t : ℝ²) : g1 F s t = ‖t - s‖ / chordDist F s t := by rfl

@[simp]
theorem g1_apply (F : ℝ² → ℝ³) (s t : ℝ²) : g1 F s t = ‖t - s‖ / ‖F t - F s‖ := by rfl

/-- Normal-chord quotient $g_{2,\mathbf{s}}(\mathbf{t}) =
(\mathbf{r}_{\mathbf{s}}(\mathbf{t}) \cdot \boldsymbol{\nu}(\mathbf{t})) /
r_{\mathbf{s}}(\mathbf{t})^2$. -/
def g2 (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  inner ℝ (relDisp F s t) (normalCross F t) / chordDist F s t ^ 2

theorem g2_def (F : ℝ² → ℝ³) (s t : ℝ²) :
    g2 F s t = inner ℝ (relDisp F s t) (normalCross F t) / chordDist F s t ^ 2 := by rfl

@[simp]
theorem g2_apply (F : ℝ² → ℝ³) (s t : ℝ²) :
    g2 F s t = inner ℝ (F t - F s) (normalCross F t) / ‖F t - F s‖ ^ 2 := by rfl

/-- Weakly singular single-layer parametric kernel $U_{\mathrm{SL}}(\mathbf{x}, \mathbf{t}) =
1 / \|\mathbf{x} - \mathbf{F}(\mathbf{t})\|_2$ for a physical source point $\mathbf{x} \in
\mathbb{R}^3$ and patch map $\mathbf{F}$. -/
def singleLayerParamKernel (x : ℝ³) (F : ℝ² → ℝ³) (t : ℝ²) : ℝ :=
  ‖x - F t‖⁻¹

theorem singleLayerParamKernel_def (x : ℝ³) (F : ℝ² → ℝ³) (t : ℝ²) :
    singleLayerParamKernel x F t = ‖x - F t‖⁻¹ := by rfl

@[simp]
theorem singleLayerParamKernel_apply (x : ℝ³) (F : ℝ² → ℝ³) (t : ℝ²) :
    singleLayerParamKernel x F t = ‖x - F t‖⁻¹ := by rfl

/-- Weakly singular double-layer parametric kernel $U_{\mathrm{DL}}(\mathbf{x}, \mathbf{t}) =
((\mathbf{x} - \mathbf{F}(\mathbf{t})) \cdot \boldsymbol{\nu}(\mathbf{t})) /
\|\mathbf{x} - \mathbf{F}(\mathbf{t})\|_2^3$ for a physical source point $\mathbf{x} \in
\mathbb{R}^3$ and patch map $\mathbf{F}$. -/
def doubleLayerParamKernel (x : ℝ³) (F : ℝ² → ℝ³) (t : ℝ²) : ℝ :=
  inner ℝ (x - F t) (normalCross F t) / ‖x - F t‖ ^ 3

theorem doubleLayerParamKernel_def (x : ℝ³) (F : ℝ² → ℝ³) (t : ℝ²) :
    doubleLayerParamKernel x F t = inner ℝ (x - F t) (normalCross F t) / ‖x - F t‖ ^ 3 := by rfl

@[simp]
theorem doubleLayerParamKernel_apply (x : ℝ³) (F : ℝ² → ℝ³) (t : ℝ²) :
    doubleLayerParamKernel x F t = inner ℝ (x - F t) (normalCross F t) / ‖x - F t‖ ^ 3 := by rfl

/-- On-patch single-layer parametric kernel $U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t}) =
1 / \|\mathbf{F}(\mathbf{s}) - \mathbf{F}(\mathbf{t})\|_2$. -/
def singleLayerSelfKernel (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  singleLayerParamKernel (F s) F t

theorem singleLayerSelfKernel_def (F : ℝ² → ℝ³) (s t : ℝ²) :
    singleLayerSelfKernel F s t = singleLayerParamKernel (F s) F t := by rfl

@[simp]
theorem singleLayerSelfKernel_apply (F : ℝ² → ℝ³) (s t : ℝ²) :
    singleLayerSelfKernel F s t = ‖F s - F t‖⁻¹ := by rfl

/-- On-patch double-layer parametric kernel $U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t}) =
((\mathbf{F}(\mathbf{s}) - \mathbf{F}(\mathbf{t})) \cdot \boldsymbol{\nu}(\mathbf{t})) /
\|\mathbf{F}(\mathbf{s}) - \mathbf{F}(\mathbf{t})\|_2^3$. -/
def doubleLayerSelfKernel (F : ℝ² → ℝ³) (s t : ℝ²) : ℝ :=
  doubleLayerParamKernel (F s) F t

theorem doubleLayerSelfKernel_def (F : ℝ² → ℝ³) (s t : ℝ²) :
    doubleLayerSelfKernel F s t = doubleLayerParamKernel (F s) F t := by rfl

@[simp]
theorem doubleLayerSelfKernel_apply (F : ℝ² → ℝ³) (s t : ℝ²) :
    doubleLayerSelfKernel F s t = inner ℝ (F s - F t) (normalCross F t) / ‖F s - F t‖ ^ 3 := by rfl

/-! ### 2. 3D Helmholtz Equation, Fundamental Solution, and Boundary Integral Operators -/

/-- Pointwise satisfaction of the homogeneous 3D Helmholtz equation $\Delta u + \kappa^2 u = 0$
on a domain $\Omega \subset \mathbb{R}^3$. -/
def IsHelmholtzSolution (κ : ℝ) (Ω : Set ℝ³) (u : ℝ³ → ℂ) : Prop :=
  ∀ x ∈ Ω, Δ u x + (κ : ℂ) ^ 2 * u x = 0

theorem isHelmholtzSolution_def (κ : ℝ) (Ω : Set ℝ³) (u : ℝ³ → ℂ) :
    IsHelmholtzSolution κ Ω u = (∀ x ∈ Ω, Δ u x + (κ : ℂ) ^ 2 * u x = 0) := by rfl

@[simp]
theorem isHelmholtzSolution_iff (κ : ℝ) (Ω : Set ℝ³) (u : ℝ³ → ℂ) :
    IsHelmholtzSolution κ Ω u ↔ ∀ x ∈ Ω, Δ u x + (κ : ℂ) ^ 2 * u x = 0 := by rfl

/-- Outward radial directional derivative $\partial u / \partial r (\mathbf{x}) =
D u(\mathbf{x})(\mathbf{x} / \|\mathbf{x}\|_2)$ in $\mathbb{R}^3$. -/
def radialDeriv (u : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  fderiv ℝ u x (‖x‖⁻¹ • x)

theorem radialDeriv_def (u : ℝ³ → ℂ) (x : ℝ³) :
    radialDeriv u x = fderiv ℝ u x (‖x‖⁻¹ • x) := by rfl

@[simp]
theorem radialDeriv_apply (u : ℝ³ → ℂ) (x : ℝ³) :
    radialDeriv u x = fderiv ℝ u x (‖x‖⁻¹ • x) := by rfl

/-- Outgoing 3D Sommerfeld radiation condition $\partial u / \partial r - i\kappa u = o(1 / r)$ as
$r = \|\mathbf{x}\|_2 \to \infty$, stated along `Filter.cocompact ℝ³`. -/
def SatisfiesSommerfeld (κ : ℝ) (u : ℝ³ → ℂ) : Prop :=
  Tendsto (fun x : ℝ³ ↦ ‖x‖ * ‖radialDeriv u x - Complex.I * (κ : ℂ) * u x‖)
    (cocompact ℝ³) (nhds 0)

theorem satisfiesSommerfeld_def (κ : ℝ) (u : ℝ³ → ℂ) :
    SatisfiesSommerfeld κ u =
      Tendsto (fun x : ℝ³ ↦ ‖x‖ * ‖radialDeriv u x - Complex.I * (κ : ℂ) * u x‖)
        (cocompact ℝ³) (nhds 0) := by rfl

@[simp]
theorem satisfiesSommerfeld_iff (κ : ℝ) (u : ℝ³ → ℂ) :
    SatisfiesSommerfeld κ u ↔
      Tendsto (fun x : ℝ³ ↦ ‖x‖ * ‖radialDeriv u x - Complex.I * (κ : ℂ) * u x‖)
        (cocompact ℝ³) (nhds 0) := by rfl

/-- Outgoing 3D Helmholtz fundamental solution $\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) =
e^{i\kappa \|\mathbf{x} - \mathbf{y}\|_2} / (4\pi \|\mathbf{x} - \mathbf{y}\|_2)$. -/
def helmholtzGreen (κ : ℝ) (x y : ℝ³) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) /
    (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ))

theorem helmholtzGreen_def (κ : ℝ) (x y : ℝ³) :
    helmholtzGreen κ x y =
      Complex.exp (Complex.I * (κ : ℂ) * (‖x - y‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖x - y‖ : ℂ)) := by rfl

@[simp]
theorem helmholtzGreen_self (κ : ℝ) (x : ℝ³) : helmholtzGreen κ x x = 0 := by
  simp [helmholtzGreen]

/-- Normal derivative $\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}}(\mathbf{x},
\mathbf{y})$ of the 3D Helmholtz fundamental solution with respect to $\mathbf{y}$ along a vector
$\mathbf{n}_{\mathbf{y}} \in \mathbb{R}^3$. -/
def helmholtzNormalGreen (κ : ℝ) (x y ny : ℝ³) : ℂ :=
  helmholtzGreen κ x y * (-(‖x - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)) *
    (-(inner ℝ (x - y) ny : ℂ) / (‖x - y‖ : ℂ))

theorem helmholtzNormalGreen_def (κ : ℝ) (x y ny : ℝ³) :
    helmholtzNormalGreen κ x y ny =
      helmholtzGreen κ x y * (-(‖x - y‖ : ℂ)⁻¹ + Complex.I * (κ : ℂ)) *
        (-(inner ℝ (x - y) ny : ℂ) / (‖x - y‖ : ℂ)) := by rfl

@[simp]
theorem helmholtzNormalGreen_self (κ : ℝ) (x ny : ℝ³) :
    helmholtzNormalGreen κ x x ny = 0 := by
  simp [helmholtzNormalGreen]

/-- Single-layer potential operator $V_\kappa \phi(\mathbf{x}) = \int_\Gamma
\mathcal{G}_\kappa(\mathbf{x}, \mathbf{y}) \phi(\mathbf{y})\, d\Gamma_{\mathbf{y}}$ with respect
to $2$-dimensional Hausdorff measure `μHE[2]`. -/
def singleLayerOp (κ : ℝ) (Γ : Set ℝ³) (φ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  ∫ y in Γ, helmholtzGreen κ x y * φ y ∂μHE[2]

theorem singleLayerOp_def (κ : ℝ) (Γ : Set ℝ³) (φ : ℝ³ → ℂ) (x : ℝ³) :
    singleLayerOp κ Γ φ x = ∫ y in Γ, helmholtzGreen κ x y * φ y ∂μHE[2] := by rfl

@[simp]
theorem singleLayerOp_apply (κ : ℝ) (Γ : Set ℝ³) (φ : ℝ³ → ℂ) (x : ℝ³) :
    singleLayerOp κ Γ φ x = ∫ y in Γ, helmholtzGreen κ x y * φ y ∂μHE[2] := by rfl

/-- Double-layer potential operator $K_\kappa \phi(\mathbf{x}) = \int_\Gamma
(\partial \mathcal{G}_\kappa / \partial \mathbf{n}_{\mathbf{y}})(\mathbf{x}, \mathbf{y})
\phi(\mathbf{y})\, d\Gamma_{\mathbf{y}}$ with respect to `μHE[2]`. -/
def doubleLayerOp (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (φ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  ∫ y in Γ, helmholtzNormalGreen κ x y (n y) * φ y ∂μHE[2]

theorem doubleLayerOp_def (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (φ : ℝ³ → ℂ) (x : ℝ³) :
    doubleLayerOp κ Γ n φ x =
      ∫ y in Γ, helmholtzNormalGreen κ x y (n y) * φ y ∂μHE[2] := by rfl

@[simp]
theorem doubleLayerOp_apply (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (φ : ℝ³ → ℂ) (x : ℝ³) :
    doubleLayerOp κ Γ n φ x =
      ∫ y in Γ, helmholtzNormalGreen κ x y (n y) * φ y ∂μHE[2] := by rfl

/-- Geometric solid-angle boundary coefficient $c(\mathbf{x}) = -\int_\Gamma
(\partial \mathcal{G}_0 / \partial \mathbf{n}_{\mathbf{y}})(\mathbf{x}, \mathbf{y})\,
d\Gamma_{\mathbf{y}}$. -/
def geomCoeff (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (x : ℝ³) : ℂ :=
  -doubleLayerOp 0 Γ n (fun _ ↦ 1) x

theorem geomCoeff_def (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (x : ℝ³) :
    geomCoeff Γ n x = -doubleLayerOp 0 Γ n (fun _ ↦ 1) x := by rfl

/-- Direct Green representation potential $\pm (V_\kappa (\partial_{\mathbf{n}} u)(\mathbf{x}) -
K_\kappa u(\mathbf{x}))$ for interior (`sign = 1`) and exterior (`sign = -1`) domains. -/
def repPotential (sign : ℝ) (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (u dudn : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  (sign : ℂ) * (singleLayerOp κ Γ dudn x - doubleLayerOp κ Γ n u x)

theorem repPotential_def (sign : ℝ) (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (u dudn : ℝ³ → ℂ)
    (x : ℝ³) :
    repPotential sign κ Γ n u dudn x =
      (sign : ℂ) * (singleLayerOp κ Γ dudn x - doubleLayerOp κ Γ n u x) := by rfl

/-- Exterior far-field integral pattern $u_\infty(\mathbf{w}) = \frac{1}{4\pi} \int_\Gamma
(i\kappa u(\mathbf{y}) (\mathbf{w} \cdot \mathbf{n}(\mathbf{y})) +
(\partial_{\mathbf{n}} u)(\mathbf{y})) e^{-i\kappa (\mathbf{w} \cdot \mathbf{y})}\,
d\Gamma_{\mathbf{y}}$ for $\mathbf{w} \in S^2$. -/
def farFieldPattern (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (u dudn : ℝ³ → ℂ) (w : ℝ³) : ℂ :=
  (4 * (Real.pi : ℂ))⁻¹ *
    ∫ y in Γ,
      (Complex.I * (κ : ℂ) * u y * (inner ℝ w (n y) : ℂ) + dudn y) *
        Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)) ∂μHE[2]

theorem farFieldPattern_def (κ : ℝ) (Γ : Set ℝ³) (n : ℝ³ → ℝ³) (u dudn : ℝ³ → ℂ) (w : ℝ³) :
    farFieldPattern κ Γ n u dudn w =
      (4 * (Real.pi : ℂ))⁻¹ *
        ∫ y in Γ,
          (Complex.I * (κ : ℂ) * u y * (inner ℝ w (n y) : ℂ) + dudn y) *
            Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ w y : ℂ)) ∂μHE[2] := by rfl

end

end Papers.arxiv_2204_03940
