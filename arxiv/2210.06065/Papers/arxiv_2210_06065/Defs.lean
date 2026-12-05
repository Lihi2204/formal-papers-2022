module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Harpreet
   S. Dhillon, "Matern Cluster Process with Holes at the Cluster Centers", arXiv:2210.06065
   (v1), https://arxiv.org/abs/2210.06065. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.RandomMeasure.CoxProcess
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Definitions for 3D Matérn Cluster Processes with Holes at the Cluster Centers

Core mathematical definitions and canonical point-process constructions for the three-dimensional
Matérn cluster process (MCP) and Matérn cluster process with holes at the cluster centers (MCP-H)
on `EuclideanSpace ℝ (Fin 3)`:

* **3D sphere-sphere intersection volume (`sphereInterVol`)**: the closed-form volume
  $\mathcal{V}_v(r, R)$ of $\mathbf{b}(\mathbf{o}, r) \cap \mathbf{b}(\mathbf{x}, R)$ for
  $\|\mathbf{x}\| = v$ and $|R - v| \le r \le R + v$, together with its radial derivative
  `sphereInterVolDeriv`.
* **Conditional distance CDFs and PDFs (`mcpCondCdf`, `mcpCondPdf`, `mcphUpperCondCdf`,
  `mcphUpperCondPdf`)**: the exact conditional distance distribution of an offspring point to the
  origin given the parent distance $v = \|\mathbf{x}\|$ for 3D MCP, and the six-regime self-hole
  upper-bound conditional distance distribution for 3D MCP-H.
* **Closed-form PGFs, contact distance distributions, and PGFLs**: `mcpContactPgf`,
  `mcpContactCdf`, `mcphAuxP`, `mcphBranchA`–`mcphBranchF`, `mcphUpperContactPgf`,
  `mcphUpperContactCdf`, `mcpPgflClosedForm`, `mcphUpperPgflClosedForm`, and their radial forms.
* **Canonical Cox-process constructions (`mcpProcessLaw`, `mcphSelfHoleProcessLaw`)**: directed
  Cox-process laws on `PointConfig (EuclideanSpace ℝ (Fin 3)) × Measure (EuclideanSpace ℝ (Fin 3))`
  built from a homogeneous Poisson parent process of intensity $\lambda_{\mathrm{p}}$ and
  conditionally independent Poisson offspring clusters.

## Main declarations

* `Papers.«arxiv-2210.06065».E3`
* `Papers.«arxiv-2210.06065».sphereInterVol`, `Papers.«arxiv-2210.06065».sphereInterVolDeriv`,
  `Papers.«arxiv-2210.06065».hasDerivAt_sphereInterVol`
* `Papers.«arxiv-2210.06065».mcpCondCdf`, `Papers.«arxiv-2210.06065».mcpCondPdf`
* `Papers.«arxiv-2210.06065».mcphUpperCondCdf`, `Papers.«arxiv-2210.06065».mcphUpperCondPdf`
* `Papers.«arxiv-2210.06065».mcpInnerIntegral`, `Papers.«arxiv-2210.06065».mcpContactPgf`,
  `Papers.«arxiv-2210.06065».mcpContactCdf`
* `Papers.«arxiv-2210.06065».mcphAuxP`, `Papers.«arxiv-2210.06065».mcphBranchA`,
  `Papers.«arxiv-2210.06065».mcphBranchB`, `Papers.«arxiv-2210.06065».mcphBranchC`,
  `Papers.«arxiv-2210.06065».mcphBranchD`, `Papers.«arxiv-2210.06065».mcphBranchE`,
  `Papers.«arxiv-2210.06065».mcphBranchF`
* `Papers.«arxiv-2210.06065».mcphUpperContactPgf`, `Papers.«arxiv-2210.06065».mcphUpperContactCdf`
* `Papers.«arxiv-2210.06065».mcpPgflClosedForm`,
  `Papers.«arxiv-2210.06065».mcphUpperPgflClosedForm`,
  `Papers.«arxiv-2210.06065».mcpRadialPgflClosedForm`,
  `Papers.«arxiv-2210.06065».mcphUpperRadialPgflClosedForm`
* `Papers.«arxiv-2210.06065».mcpOffspringKernel`, `Papers.«arxiv-2210.06065».mcphSelfHoleKernel`,
  `Papers.«arxiv-2210.06065».mcphExactKernel`, `Papers.«arxiv-2210.06065».parentPoissonLaw`,
  `Papers.«arxiv-2210.06065».mcpDirectingMeasure`,
  `Papers.«arxiv-2210.06065».mcphSelfHoleDirectingMeasure`,
  `Papers.«arxiv-2210.06065».mcphExactDirectingMeasure`
* `Papers.«arxiv-2210.06065».radialShellSet`,
  `Papers.«arxiv-2210.06065».measurableSet_radialShellSet`,
  `Papers.«arxiv-2210.06065».isBounded_radialShellSet`,
  `Papers.«arxiv-2210.06065».pairwise_disjoint_radialShellSet`,
  `Papers.«arxiv-2210.06065».iUnion_radialShellSet`,
  `Papers.«arxiv-2210.06065».mcphExactDirectingMeasure_le_selfHole`

## Source correspondence

* `MCPHole_Arxiv.tex` (`arXiv:2210.06065v1`):
  - Section II (`Spatial Model`, Eq. (1), lines 187–199): `E3`, `parentPoissonLaw`,
    `mcpOffspringKernel`, `mcphSelfHoleKernel`, `mcphExactKernel`, `mcpDirectingMeasure`,
    `mcphSelfHoleDirectingMeasure`, `mcphExactDirectingMeasure`.
  - Theorem 1 (`\label{thm:MCP}`, Eqs. (2)–(3), lines 205–229) and Appendix A (Eqs. (25)–(28),
    lines 428–473): `sphereInterVol`, `sphereInterVolDeriv`, `mcpCondCdf`, `mcpCondPdf`.
  - Theorem 2 (`\label{thm:MCP-H-UpperBound}`, Eqs. (4)–(9), lines 235–302) and Appendix B
    (`\label{appendix:B}`, Eqs. (29)–(34), lines 475–568): `mcphUpperCondCdf`, `mcphUpperCondPdf`.
  - Section IV-A (`Contact Distance Distribution`, `\label{contact}`, Eqs. (10)–(22),
    lines 315–393): `mcpInnerIntegral`, `mcpContactPgf`, `mcpContactCdf`, `mcphAuxP`,
    `mcphBranchA`–`mcphBranchF`, `mcphUpperContactPgf`, `mcphUpperContactCdf`.
  - Section IV-B (`Probability Generating Functional`, Eqs. (23)–(24), lines 404–419):
    `mcpPgflClosedForm`, `mcphUpperPgflClosedForm`, `mcpRadialPgflClosedForm`,
    `mcphUpperRadialPgflClosedForm`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2210_06065

noncomputable section

/-- Ambient three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Sphere-Sphere Intersection Volume in 3D -/

/-- Closed-form 3D volume $\mathcal{V}_v(r, R)$ of the intersection of two balls of radii $r$
and $R$ whose centers are separated by distance $v > 0$, valid in the overlap regime
$|R - v| \le r \le R + v$. -/
def sphereInterVol (v r R : ℝ) : ℝ :=
  (Real.pi * (R + r - v) ^ 2 / (12 * v)) *
    (v ^ 2 + 2 * v * r - 3 * r ^ 2 + 2 * v * R + 6 * r * R - 3 * R ^ 2)

/-- Defining equation for `sphereInterVol`. -/
theorem sphereInterVol_def (v r R : ℝ) :
    sphereInterVol v r R = (Real.pi * (R + r - v) ^ 2 / (12 * v)) *
      (v ^ 2 + 2 * v * r - 3 * r ^ 2 + 2 * v * R + 6 * r * R - 3 * R ^ 2) := by
  rw [sphereInterVol]

/-- Radial derivative $\frac{\partial}{\partial r}\mathcal{V}_v(r, R)$ of the 3D sphere-sphere
intersection volume formula. -/
def sphereInterVolDeriv (v r R : ℝ) : ℝ :=
  (Real.pi * r / v) * (R + r - v) * (R - r + v)

/-- Defining equation for `sphereInterVolDeriv`. -/
theorem sphereInterVolDeriv_def (v r R : ℝ) :
    sphereInterVolDeriv v r R = (Real.pi * r / v) * (R + r - v) * (R - r + v) := by
  rw [sphereInterVolDeriv]

/-- Exact radial derivative of `r ↦ sphereInterVol v r R` for `v ≠ 0`. -/
theorem hasDerivAt_sphereInterVol {v r R : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun t ↦ sphereInterVol v t R) (sphereInterVolDeriv v r R) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ R + t - v) 1 r := by
    have h1a : HasDerivAt (fun t : ℝ ↦ R + t) (0 + 1) r :=
      (hasDerivAt_const r R).add (hasDerivAt_id r)
    convert h1a.sub (hasDerivAt_const r v) using 1
    norm_num
  have h2 : HasDerivAt (fun t ↦ Real.pi * (R + t - v) ^ 2 / (12 * v))
      (Real.pi * (2 * (R + r - v) ^ 1 * 1) / (12 * v)) r :=
    ((h1.pow 2).const_mul Real.pi).div_const (12 * v)
  have ha : HasDerivAt (fun t : ℝ ↦ v ^ 2 + 2 * v * t) (0 + 2 * v * 1) r :=
    (hasDerivAt_const r (v ^ 2)).add ((hasDerivAt_id r).const_mul (2 * v))
  have hb : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * r ^ 1 * 1)) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_mul 3
  have hc : HasDerivAt (fun t : ℝ ↦ 6 * t * R) (6 * 1 * R) r :=
    ((hasDerivAt_id r).const_mul 6).mul_const R
  have h3 : HasDerivAt
      (fun t ↦ v ^ 2 + 2 * v * t - 3 * t ^ 2 + 2 * v * R + 6 * t * R - 3 * R ^ 2)
      ((0 + 2 * v * 1 - 3 * (2 * r ^ 1 * 1)) + 0 + 6 * 1 * R - 0) r :=
    (((ha.sub hb).add (hasDerivAt_const r (2 * v * R))).add hc).sub
      (hasDerivAt_const r (3 * R ^ 2))
  have hprod := h2.mul h3
  have heq : (fun t ↦ sphereInterVol v t R) = fun t ↦
      (Real.pi * (R + t - v) ^ 2 / (12 * v)) *
        (v ^ 2 + 2 * v * t - 3 * t ^ 2 + 2 * v * R + 6 * t * R - 3 * R ^ 2) := by
    funext t; exact sphereInterVol_def v t R
  rw [heq]
  convert hprod using 1
  rw [sphereInterVolDeriv_def]
  field_simp [hv]
  ring

/-! ### 2. Conditional Distance CDFs and PDFs for 3D MCP (Theorem 1 & Appendix A) -/

/-- Conditional cumulative distribution function $F_{d,\mathrm{MCP}}(r \mid v)$ of the distance
$d = \|\mathbf{y} + \mathbf{x}\|$ from the origin to a uniform offspring point in
$\mathbf{b}(\mathbf{x}, R)$, conditioned on $v = \|\mathbf{x}\|$. -/
def mcpCondCdf (R v r : ℝ) : ℝ :=
  if v ≤ R then
    if r < 0 then 0
    else if r < R - v then r ^ 3 / R ^ 3
    else if r < R + v then sphereInterVol v r R / ((4 / 3) * Real.pi * R ^ 3)
    else 1
  else
    if r < v - R then 0
    else if r < R + v then sphereInterVol v r R / ((4 / 3) * Real.pi * R ^ 3)
    else 1

/-- Defining equation for `mcpCondCdf`. -/
theorem mcpCondCdf_def (R v r : ℝ) :
    mcpCondCdf R v r =
      if v ≤ R then
        if r < 0 then 0
        else if r < R - v then r ^ 3 / R ^ 3
        else if r < R + v then sphereInterVol v r R / ((4 / 3) * Real.pi * R ^ 3)
        else 1
      else
        if r < v - R then 0
        else if r < R + v then sphereInterVol v r R / ((4 / 3) * Real.pi * R ^ 3)
        else 1 := by
  rw [mcpCondCdf]

/-- Conditional probability density function $f_{d,\mathrm{MCP}}(r \mid v)$ of the distance
$d = \|\mathbf{y} + \mathbf{x}\|$ from the origin to a uniform offspring point in
$\mathbf{b}(\mathbf{x}, R)$, conditioned on $v = \|\mathbf{x}\|$. -/
def mcpCondPdf (R v r : ℝ) : ℝ :=
  if v ≤ R then
    if 0 ≤ r ∧ r < R - v then 3 * r ^ 2 / R ^ 3
    else if R - v ≤ r ∧ r < R + v then
      (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
    else 0
  else
    if v - R ≤ r ∧ r < R + v then
      (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
    else 0

/-- Defining equation for `mcpCondPdf`. -/
theorem mcpCondPdf_def (R v r : ℝ) :
    mcpCondPdf R v r =
      if v ≤ R then
        if 0 ≤ r ∧ r < R - v then 3 * r ^ 2 / R ^ 3
        else if R - v ≤ r ∧ r < R + v then
          (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
        else 0
      else
        if v - R ≤ r ∧ r < R + v then
          (3 / 4) * (r * (R - v + r) * (R + v - r)) / (R ^ 3 * v)
        else 0 := by
  rw [mcpCondPdf]

/-! ### 3. Conditional Distance CDFs and PDFs for 3D MCP-H (Theorem 2 & Appendix B) -/

/-- Self-hole upper-bound conditional CDF $F_{d,\mathrm{MCP-H}}^{\mathrm{u}}(r \mid v)$ across
the six radial regimes for $v = \|\mathbf{x}\|$, outer radius $R$, and hole radius $r_0$. -/
def mcphUpperCondCdf (R r₀ v r : ℝ) : ℝ :=
  let volAnn := (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)
  if v < min r₀ ((R - r₀) / 2) then
    if r < r₀ - v then 0
    else if r < r₀ + v then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
    else if r < R - v then (r ^ 3 - r₀ ^ 3) / (R ^ 3 - r₀ ^ 3)
    else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
    else 1
  else if v < r₀ then
    if r < r₀ - v then 0
    else if r < R - v then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
    else if r < r₀ + v then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
    else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
    else 1
  else if v < max r₀ ((R - r₀) / 2) then
    if r < 0 then 0
    else if r < v - r₀ then r ^ 3 / (R ^ 3 - r₀ ^ 3)
    else if r < v + r₀ then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
    else if r < R - v then (r ^ 3 - r₀ ^ 3) / (R ^ 3 - r₀ ^ 3)
    else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
    else 1
  else if v < (R + r₀) / 2 then
    if r < 0 then 0
    else if r < v - r₀ then r ^ 3 / (R ^ 3 - r₀ ^ 3)
    else if r < R - v then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
    else if r < v + r₀ then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
    else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
    else 1
  else if v < R then
    if r < 0 then 0
    else if r < R - v then r ^ 3 / (R ^ 3 - r₀ ^ 3)
    else if r < v - r₀ then sphereInterVol v r R / volAnn
    else if r < v + r₀ then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
    else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
    else 1
  else
    if r < v - R then 0
    else if r < v - r₀ then sphereInterVol v r R / volAnn
    else if r < v + r₀ then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
    else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
    else 1

/-- Defining equation for `mcphUpperCondCdf`. -/
theorem mcphUpperCondCdf_def (R r₀ v r : ℝ) :
    mcphUpperCondCdf R r₀ v r =
      let volAnn := (4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3)
      if v < min r₀ ((R - r₀) / 2) then
        if r < r₀ - v then 0
        else if r < r₀ + v then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
        else if r < R - v then (r ^ 3 - r₀ ^ 3) / (R ^ 3 - r₀ ^ 3)
        else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
        else 1
      else if v < r₀ then
        if r < r₀ - v then 0
        else if r < R - v then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
        else if r < r₀ + v then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
        else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
        else 1
      else if v < max r₀ ((R - r₀) / 2) then
        if r < 0 then 0
        else if r < v - r₀ then r ^ 3 / (R ^ 3 - r₀ ^ 3)
        else if r < v + r₀ then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
        else if r < R - v then (r ^ 3 - r₀ ^ 3) / (R ^ 3 - r₀ ^ 3)
        else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
        else 1
      else if v < (R + r₀) / 2 then
        if r < 0 then 0
        else if r < v - r₀ then r ^ 3 / (R ^ 3 - r₀ ^ 3)
        else if r < R - v then ((4 / 3) * Real.pi * r ^ 3 - sphereInterVol v r r₀) / volAnn
        else if r < v + r₀ then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
        else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
        else 1
      else if v < R then
        if r < 0 then 0
        else if r < R - v then r ^ 3 / (R ^ 3 - r₀ ^ 3)
        else if r < v - r₀ then sphereInterVol v r R / volAnn
        else if r < v + r₀ then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
        else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
        else 1
      else
        if r < v - R then 0
        else if r < v - r₀ then sphereInterVol v r R / volAnn
        else if r < v + r₀ then (sphereInterVol v r R - sphereInterVol v r r₀) / volAnn
        else if r < R + v then (sphereInterVol v r R - (4 / 3) * Real.pi * r₀ ^ 3) / volAnn
        else 1 := by
  rw [mcphUpperCondCdf]

/-- Self-hole upper-bound conditional PDF $f_{d,\mathrm{MCP-H}}^{\mathrm{u}}(r \mid v)$ across
the six radial regimes for $v = \|\mathbf{x}\|$, outer radius $R$, and hole radius $r_0$. -/
def mcphUpperCondPdf (R r₀ v r : ℝ) : ℝ :=
  let pdfBall := 3 * r ^ 2 / (R ^ 3 - r₀ ^ 3)
  let pdfCap := (3 * r * (R - v + r) * (R + v - r)) / (4 * v * (R ^ 3 - r₀ ^ 3))
  let pdfDiff := (3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r)) / (R ^ 3 - r₀ ^ 3)
  let pdfBand := (3 / 4) * (r * (R ^ 2 - r₀ ^ 2)) / ((R ^ 3 - r₀ ^ 3) * v)
  if v < min r₀ ((R - r₀) / 2) then
    if r₀ - v ≤ r ∧ r < r₀ + v then pdfDiff
    else if v + r₀ ≤ r ∧ r < R - v then pdfBall
    else if R - v ≤ r ∧ r < R + v then pdfCap
    else 0
  else if v < r₀ then
    if r₀ - v ≤ r ∧ r < R - v then pdfDiff
    else if R - v ≤ r ∧ r < r₀ + v then pdfBand
    else if r₀ + v ≤ r ∧ r < R + v then pdfCap
    else 0
  else if v < max r₀ ((R - r₀) / 2) then
    if (0 ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R - v) then pdfBall
    else if v - r₀ ≤ r ∧ r < v + r₀ then pdfDiff
    else if R - v ≤ r ∧ r < R + v then pdfCap
    else 0
  else if v < (R + r₀) / 2 then
    if 0 ≤ r ∧ r < v - r₀ then pdfBall
    else if v - r₀ ≤ r ∧ r < R - v then pdfDiff
    else if R - v ≤ r ∧ r < v + r₀ then pdfBand
    else if v + r₀ ≤ r ∧ r < R + v then pdfCap
    else 0
  else if v < R then
    if 0 ≤ r ∧ r < R - v then pdfBall
    else if (R - v ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then pdfCap
    else if v - r₀ ≤ r ∧ r < v + r₀ then pdfBand
    else 0
  else
    if (v - R ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then pdfCap
    else if v - r₀ ≤ r ∧ r < v + r₀ then pdfBand
    else 0

/-- Defining equation for `mcphUpperCondPdf`. -/
theorem mcphUpperCondPdf_def (R r₀ v r : ℝ) :
    mcphUpperCondPdf R r₀ v r =
      let pdfBall := 3 * r ^ 2 / (R ^ 3 - r₀ ^ 3)
      let pdfCap := (3 * r * (R - v + r) * (R + v - r)) / (4 * v * (R ^ 3 - r₀ ^ 3))
      let pdfDiff :=
        (3 * r ^ 2 - (3 * r / (4 * v)) * (r₀ - v + r) * (r₀ + v - r)) / (R ^ 3 - r₀ ^ 3)
      let pdfBand := (3 / 4) * (r * (R ^ 2 - r₀ ^ 2)) / ((R ^ 3 - r₀ ^ 3) * v)
      if v < min r₀ ((R - r₀) / 2) then
        if r₀ - v ≤ r ∧ r < r₀ + v then pdfDiff
        else if v + r₀ ≤ r ∧ r < R - v then pdfBall
        else if R - v ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < r₀ then
        if r₀ - v ≤ r ∧ r < R - v then pdfDiff
        else if R - v ≤ r ∧ r < r₀ + v then pdfBand
        else if r₀ + v ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < max r₀ ((R - r₀) / 2) then
        if (0 ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R - v) then pdfBall
        else if v - r₀ ≤ r ∧ r < v + r₀ then pdfDiff
        else if R - v ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < (R + r₀) / 2 then
        if 0 ≤ r ∧ r < v - r₀ then pdfBall
        else if v - r₀ ≤ r ∧ r < R - v then pdfDiff
        else if R - v ≤ r ∧ r < v + r₀ then pdfBand
        else if v + r₀ ≤ r ∧ r < R + v then pdfCap
        else 0
      else if v < R then
        if 0 ≤ r ∧ r < R - v then pdfBall
        else if (R - v ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then pdfCap
        else if v - r₀ ≤ r ∧ r < v + r₀ then pdfBand
        else 0
      else
        if (v - R ≤ r ∧ r < v - r₀) ∨ (v + r₀ ≤ r ∧ r < R + v) then pdfCap
        else if v - r₀ ≤ r ∧ r < v + r₀ then pdfBand
        else 0 := by
  rw [mcphUpperCondPdf]

/-! ### 4. Closed-Form Contact Distance PGF, CDF, and PGFL Formulas (Section IV) -/

/-- Auxiliary polynomial integral $P(a, b, c, d)$ from Eq. (14) (`MCPHole_Arxiv.tex:357`),
representing $\int_{\min\{r, b\}}^{\min\{r, a\}} \frac{3u(d - v + u)(d + v - u)}{4cv}\,du$. -/
def mcphAuxP (v r a b c d : ℝ) : ℝ :=
  (3 / (4 * c * v)) *
    ((d ^ 2 - v ^ 2) * (min r a ^ 2 - min r b ^ 2) / 2 +
      2 * v * (min r a ^ 3 - min r b ^ 3) / 3 -
      (min r a ^ 4 - min r b ^ 4) / 4)

/-- Defining equation for `mcphAuxP`. -/
theorem mcphAuxP_def (v r a b c d : ℝ) :
    mcphAuxP v r a b c d = (3 / (4 * c * v)) *
      ((d ^ 2 - v ^ 2) * (min r a ^ 2 - min r b ^ 2) / 2 +
        2 * v * (min r a ^ 3 - min r b ^ 3) / 3 -
        (min r a ^ 4 - min r b ^ 4) / 4) := by
  rw [mcphAuxP]

/-- Case-1 inner radial integral $A_1(r)$ for 3D MCP-H (Eq. (16), `MCPHole_Arxiv.tex:367`). -/
def mcphBranchA (R r₀ v r : ℝ) : ℝ :=
  min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
    min r (r₀ - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
    mcphAuxP v r (v + r₀) (r₀ - v) (R ^ 3 - r₀ ^ 3) r₀ +
    mcphAuxP v r (R + v) (R - v) (R ^ 3 - r₀ ^ 3) R

/-- Defining equation for `mcphBranchA`. -/
theorem mcphBranchA_def (R r₀ v r : ℝ) :
    mcphBranchA R r₀ v r =
      min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
        min r (r₀ - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
        mcphAuxP v r (v + r₀) (r₀ - v) (R ^ 3 - r₀ ^ 3) r₀ +
        mcphAuxP v r (R + v) (R - v) (R ^ 3 - r₀ ^ 3) R := by
  rw [mcphBranchA]

/-- Case-2 inner radial integral $B_1(r)$ for 3D MCP-H (Eq. (17), `MCPHole_Arxiv.tex:370`). -/
def mcphBranchB (R r₀ v r : ℝ) : ℝ :=
  min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
    min r (r₀ - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
    mcphAuxP v r (R - v) (r₀ - v) (R ^ 3 - r₀ ^ 3) r₀ +
    mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
    (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (R - v) r ^ 2)) /
      ((R ^ 3 - r₀ ^ 3) * v)

/-- Defining equation for `mcphBranchB`. -/
theorem mcphBranchB_def (R r₀ v r : ℝ) :
    mcphBranchB R r₀ v r =
      min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
        min r (r₀ - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
        mcphAuxP v r (R - v) (r₀ - v) (R ^ 3 - r₀ ^ 3) r₀ +
        mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
        (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (R - v) r ^ 2)) /
          ((R ^ 3 - r₀ ^ 3) * v) := by
  rw [mcphBranchB]

/-- Case-3 inner radial integral $C_1(r)$ for 3D MCP-H (Eq. (18), `MCPHole_Arxiv.tex:374`). -/
def mcphBranchC (R r₀ v r : ℝ) : ℝ :=
  min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
    mcphAuxP v r (v + r₀) (v - r₀) (R ^ 3 - r₀ ^ 3) r₀ +
    mcphAuxP v r (R + v) (R - v) (R ^ 3 - r₀ ^ 3) R

/-- Defining equation for `mcphBranchC`. -/
theorem mcphBranchC_def (R r₀ v r : ℝ) :
    mcphBranchC R r₀ v r =
      min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
        mcphAuxP v r (v + r₀) (v - r₀) (R ^ 3 - r₀ ^ 3) r₀ +
        mcphAuxP v r (R + v) (R - v) (R ^ 3 - r₀ ^ 3) R := by
  rw [mcphBranchC]

/-- Case-4 inner radial integral $D_1(r)$ for 3D MCP-H (Eq. (19), `MCPHole_Arxiv.tex:378`). -/
def mcphBranchD (R r₀ v r : ℝ) : ℝ :=
  min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
    mcphAuxP v r (R - v) (v - r₀) (R ^ 3 - r₀ ^ 3) r₀ +
    mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
    (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (R - v) r ^ 2)) /
      ((R ^ 3 - r₀ ^ 3) * v)

/-- Defining equation for `mcphBranchD`. -/
theorem mcphBranchD_def (R r₀ v r : ℝ) :
    mcphBranchD R r₀ v r =
      min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) -
        mcphAuxP v r (R - v) (v - r₀) (R ^ 3 - r₀ ^ 3) r₀ +
        mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
        (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (R - v) r ^ 2)) /
          ((R ^ 3 - r₀ ^ 3) * v) := by
  rw [mcphBranchD]

/-- Case-5 inner radial integral $E_1(r)$ for 3D MCP-H (Eq. (20), `MCPHole_Arxiv.tex:381`). -/
def mcphBranchE (R r₀ v r : ℝ) : ℝ :=
  min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) +
    mcphAuxP v r (v - r₀) (R - v) (R ^ 3 - r₀ ^ 3) R +
    mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
    (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (v - r₀) r ^ 2)) /
      ((R ^ 3 - r₀ ^ 3) * v)

/-- Defining equation for `mcphBranchE`. -/
theorem mcphBranchE_def (R r₀ v r : ℝ) :
    mcphBranchE R r₀ v r =
      min r (R - v) ^ 3 / (R ^ 3 - r₀ ^ 3) +
        mcphAuxP v r (v - r₀) (R - v) (R ^ 3 - r₀ ^ 3) R +
        mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
        (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (v - r₀) r ^ 2)) /
          ((R ^ 3 - r₀ ^ 3) * v) := by
  rw [mcphBranchE]

/-- Case-6 inner radial integral $F_1(r)$ for 3D MCP-H (Eq. (21), `MCPHole_Arxiv.tex:384`). -/
def mcphBranchF (R r₀ v r : ℝ) : ℝ :=
  mcphAuxP v r (v - r₀) (v - R) (R ^ 3 - r₀ ^ 3) R +
    mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
    (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (v - r₀) r ^ 2)) /
      ((R ^ 3 - r₀ ^ 3) * v)

/-- Defining equation for `mcphBranchF`. -/
theorem mcphBranchF_def (R r₀ v r : ℝ) :
    mcphBranchF R r₀ v r =
      mcphAuxP v r (v - r₀) (v - R) (R ^ 3 - r₀ ^ 3) R +
        mcphAuxP v r (R + v) (v + r₀) (R ^ 3 - r₀ ^ 3) R +
        (3 / 8) * ((R ^ 2 - r₀ ^ 2) * (min (v + r₀) r ^ 2 - min (v - r₀) r ^ 2)) /
          ((R ^ 3 - r₀ ^ 3) * v) := by
  rw [mcphBranchF]

/-- Closed-form inner radial integral $\int_0^r f_{d,\mathrm{MCP}}(u \mid v)\,du$ for 3D MCP
(Eq. (13), `MCPHole_Arxiv.tex:350`). -/
def mcpInnerIntegral (R v r : ℝ) : ℝ :=
  if v ≤ R then
    min r (R - v) ^ 3 / R ^ 3 + mcphAuxP v r (R + v) (R - v) (R ^ 3) R
  else
    mcphAuxP v r (R + v) (v - R) (R ^ 3) R

/-- Defining equation for `mcpInnerIntegral`. -/
theorem mcpInnerIntegral_def (R v r : ℝ) :
    mcpInnerIntegral R v r =
      if v ≤ R then
        min r (R - v) ^ 3 / R ^ 3 + mcphAuxP v r (R + v) (R - v) (R ^ 3) R
      else
        mcphAuxP v r (R + v) (v - R) (R ^ 3) R := by
  rw [mcpInnerIntegral]

/-- Closed-form probability generating function $G_{N,\mathrm{MCP}}(\theta)$ of the number of
3D MCP points inside $\mathbf{b}(\mathbf{o}, r)$ (Eq. (13), `MCPHole_Arxiv.tex:349–352`). -/
def mcpContactPgf (lamP M₁ R r theta : ℝ) : ℝ :=
  Real.exp
    (-4 * Real.pi * lamP *
      ((∫ v in (0 : ℝ)..R,
          (1 - Real.exp (-M₁ * (1 - theta) * mcpInnerIntegral R v r)) * v ^ 2) +
       ∫ v in Ioi R,
          (1 - Real.exp (-M₁ * (1 - theta) * mcpInnerIntegral R v r)) * v ^ 2))

/-- Defining equation for `mcpContactPgf`. -/
theorem mcpContactPgf_def (lamP M₁ R r theta : ℝ) :
    mcpContactPgf lamP M₁ R r theta =
      Real.exp
        (-4 * Real.pi * lamP *
          ((∫ v in (0 : ℝ)..R,
              (1 - Real.exp (-M₁ * (1 - theta) * mcpInnerIntegral R v r)) * v ^ 2) +
           ∫ v in Ioi R,
              (1 - Real.exp (-M₁ * (1 - theta) * mcpInnerIntegral R v r)) * v ^ 2)) := by
  rw [mcpContactPgf]

/-- Closed-form contact distance distribution $F_{\mathrm{CD},\mathrm{MCP}}(r) =
1 - G_{N,\mathrm{MCP}}(0)$ for the 3D MCP (Eq. (22), `MCPHole_Arxiv.tex:391`). -/
def mcpContactCdf (lamP M₁ R r : ℝ) : ℝ :=
  1 - mcpContactPgf lamP M₁ R r 0

/-- Defining equation for `mcpContactCdf`. -/
theorem mcpContactCdf_def (lamP M₁ R r : ℝ) :
    mcpContactCdf lamP M₁ R r = 1 - mcpContactPgf lamP M₁ R r 0 := by
  rw [mcpContactCdf]

/-- Closed-form self-hole upper-bound PGF $G_{N,\mathrm{MCP-H}}(\theta)$ of the number of
3D MCP-H points inside $\mathbf{b}(\mathbf{o}, r)$ across the six radial intervals
(Eq. (15), `MCPHole_Arxiv.tex:360–364`). -/
def mcphUpperContactPgf (lamP M₂ R r₀ r theta : ℝ) : ℝ :=
  let b₁ := min r₀ ((R - r₀) / 2)
  let b₂ := r₀
  let b₃ := max r₀ ((R - r₀) / 2)
  let b₄ := (R + r₀) / 2
  Real.exp
    (-4 * Real.pi * lamP *
      ((∫ v in (0 : ℝ)..b₁,
          (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchA R r₀ v r)) * v ^ 2) +
       (∫ v in b₁..b₂,
          (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchB R r₀ v r)) * v ^ 2) +
       (∫ v in b₂..b₃,
          (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchC R r₀ v r)) * v ^ 2) +
       (∫ v in b₃..b₄,
          (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchD R r₀ v r)) * v ^ 2) +
       (∫ v in b₄..R,
          (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchE R r₀ v r)) * v ^ 2) +
       ∫ v in Ioi R,
          (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchF R r₀ v r)) * v ^ 2))

/-- Defining equation for `mcphUpperContactPgf`. -/
theorem mcphUpperContactPgf_def (lamP M₂ R r₀ r theta : ℝ) :
    mcphUpperContactPgf lamP M₂ R r₀ r theta =
      let b₁ := min r₀ ((R - r₀) / 2)
      let b₂ := r₀
      let b₃ := max r₀ ((R - r₀) / 2)
      let b₄ := (R + r₀) / 2
      Real.exp
        (-4 * Real.pi * lamP *
          ((∫ v in (0 : ℝ)..b₁,
              (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchA R r₀ v r)) * v ^ 2) +
           (∫ v in b₁..b₂,
              (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchB R r₀ v r)) * v ^ 2) +
           (∫ v in b₂..b₃,
              (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchC R r₀ v r)) * v ^ 2) +
           (∫ v in b₃..b₄,
              (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchD R r₀ v r)) * v ^ 2) +
           (∫ v in b₄..R,
              (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchE R r₀ v r)) * v ^ 2) +
           ∫ v in Ioi R,
              (1 - Real.exp (-M₂ * (1 - theta) * mcphBranchF R r₀ v r)) * v ^ 2)) := by
  rw [mcphUpperContactPgf]

/-- Closed-form self-hole contact distance distribution $F_{\mathrm{CD},\mathrm{MCP-H}}(r) =
1 - G_{N,\mathrm{MCP-H}}(0)$ for the 3D MCP-H (Eq. (22), `MCPHole_Arxiv.tex:391`). -/
def mcphUpperContactCdf (lamP M₂ R r₀ r : ℝ) : ℝ :=
  1 - mcphUpperContactPgf lamP M₂ R r₀ r 0

/-- Defining equation for `mcphUpperContactCdf`. -/
theorem mcphUpperContactCdf_def (lamP M₂ R r₀ r : ℝ) :
    mcphUpperContactCdf lamP M₂ R r₀ r = 1 - mcphUpperContactPgf lamP M₂ R r₀ r 0 := by
  rw [mcphUpperContactCdf]

/-- Exact PGFL formula for the 3D MCP on a measurable test function $v : \mathbb{R}^3 \to [0, 1]$,
integrating against the uniform 3D spatial density on $\mathbf{b}(\mathbf{z}, R)$ (corrected form
of Eq. (24), `MCPHole_Arxiv.tex:415`). -/
def mcpPgflClosedForm (lamP M₁ R : ℝ) (v : E3 → ℝ) : ℝ :=
  Real.exp
    (-lamP * ∫ z : E3,
      (1 - Real.exp
        (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ * ∫ y in Metric.ball z R, v y))))

/-- Defining equation for `mcpPgflClosedForm`. -/
theorem mcpPgflClosedForm_def (lamP M₁ R : ℝ) (v : E3 → ℝ) :
    mcpPgflClosedForm lamP M₁ R v =
      Real.exp
        (-lamP * ∫ z : E3,
          (1 - Real.exp
            (-M₁ * (1 - ((4 / 3) * Real.pi * R ^ 3)⁻¹ * ∫ y in Metric.ball z R, v y)))) := by
  rw [mcpPgflClosedForm]

/-- Self-hole PGFL formula for the 3D MCP-H on a measurable test function $v : \mathbb{R}^3 \to
[0, 1]$, integrating against the uniform 3D spatial density on
$\mathbf{b}(\mathbf{z}, R) \setminus \mathbf{b}(\mathbf{z}, r_0)$ (corrected form of Eq. (24),
`MCPHole_Arxiv.tex:415`). -/
def mcphUpperPgflClosedForm (lamP M₂ R r₀ : ℝ) (v : E3 → ℝ) : ℝ :=
  Real.exp
    (-lamP * ∫ z : E3,
      (1 - Real.exp
        (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
          ∫ y in Metric.ball z R \ Metric.ball z r₀, v y))))

/-- Defining equation for `mcphUpperPgflClosedForm`. -/
theorem mcphUpperPgflClosedForm_def (lamP M₂ R r₀ : ℝ) (v : E3 → ℝ) :
    mcphUpperPgflClosedForm lamP M₂ R r₀ v =
      Real.exp
        (-lamP * ∫ z : E3,
          (1 - Real.exp
            (-M₂ * (1 - ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))⁻¹ *
              ∫ y in Metric.ball z R \ Metric.ball z r₀, v y)))) := by
  rw [mcphUpperPgflClosedForm]

/-- Radial-test-function form of the 3D MCP PGFL for
$v(\mathbf{y}) = v_{\mathrm{rad}}(\|\mathbf{y}\|)$ in terms of `mcpCondPdf`
(Eq. (24), `MCPHole_Arxiv.tex:415`). -/
def mcpRadialPgflClosedForm (lamP M₁ R : ℝ) (vRad : ℝ → ℝ) : ℝ :=
  Real.exp
    (-4 * Real.pi * lamP * ∫ r : ℝ in Ioi 0,
      (1 - Real.exp (-M₁ * (1 - ∫ u : ℝ in Ioi 0, vRad u * mcpCondPdf R r u))) * r ^ 2)

/-- Defining equation for `mcpRadialPgflClosedForm`. -/
theorem mcpRadialPgflClosedForm_def (lamP M₁ R : ℝ) (vRad : ℝ → ℝ) :
    mcpRadialPgflClosedForm lamP M₁ R vRad =
      Real.exp
        (-4 * Real.pi * lamP * ∫ r : ℝ in Ioi 0,
          (1 - Real.exp (-M₁ * (1 - ∫ u : ℝ in Ioi 0, vRad u * mcpCondPdf R r u))) * r ^ 2) := by
  rw [mcpRadialPgflClosedForm]

/-- Radial-test-function form of the 3D MCP-H self-hole PGFL for
$v(\mathbf{y}) = v_{\mathrm{rad}}(\|\mathbf{y}\|)$ in terms of `mcphUpperCondPdf`
(Eq. (24), `MCPHole_Arxiv.tex:415`). -/
def mcphUpperRadialPgflClosedForm (lamP M₂ R r₀ : ℝ) (vRad : ℝ → ℝ) : ℝ :=
  Real.exp
    (-4 * Real.pi * lamP * ∫ r : ℝ in Ioi 0,
      (1 - Real.exp
        (-M₂ * (1 - ∫ u : ℝ in Ioi 0, vRad u * mcphUpperCondPdf R r₀ r u))) * r ^ 2)

/-- Defining equation for `mcphUpperRadialPgflClosedForm`. -/
theorem mcphUpperRadialPgflClosedForm_def (lamP M₂ R r₀ : ℝ) (vRad : ℝ → ℝ) :
    mcphUpperRadialPgflClosedForm lamP M₂ R r₀ vRad =
      Real.exp
        (-4 * Real.pi * lamP * ∫ r : ℝ in Ioi 0,
          (1 - Real.exp
            (-M₂ * (1 - ∫ u : ℝ in Ioi 0, vRad u * mcphUpperCondPdf R r₀ r u))) * r ^ 2) := by
  rw [mcphUpperRadialPgflClosedForm]

/-! ### 5. Canonical 3D MCP and MCP-H Cox-Process Constructions (Section II) -/

/-- Offspring intensity measure of a single MCP cluster centered at $x \in \mathbb{R}^3$: uniform
with total mean $M_1$ on $\mathbf{b}(x, R)$. -/
def mcpOffspringKernel (M₁ R : ℝ) (x : E3) : Measure E3 :=
  ENNReal.ofReal (M₁ / ((4 / 3) * Real.pi * R ^ 3)) • volume.restrict (Metric.ball x R)

/-- Defining equation for `mcpOffspringKernel`. -/
theorem mcpOffspringKernel_def (M₁ R : ℝ) (x : E3) :
    mcpOffspringKernel M₁ R x =
      ENNReal.ofReal (M₁ / ((4 / 3) * Real.pi * R ^ 3)) • volume.restrict (Metric.ball x R) := by
  rw [mcpOffspringKernel]

/-- Self-hole offspring intensity measure of a single MCP-H cluster centered at
$x \in \mathbb{R}^3$: uniform with total mean $M_2$ on
$\mathbf{b}(x, R) \setminus \mathbf{b}(x, r_0)$. -/
def mcphSelfHoleKernel (M₂ R r₀ : ℝ) (x : E3) : Measure E3 :=
  ENNReal.ofReal (M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))) •
    volume.restrict (Metric.ball x R \ Metric.ball x r₀)

/-- Defining equation for `mcphSelfHoleKernel`. -/
theorem mcphSelfHoleKernel_def (M₂ R r₀ : ℝ) (x : E3) :
    mcphSelfHoleKernel M₂ R r₀ x =
      ENNReal.ofReal (M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))) •
        volume.restrict (Metric.ball x R \ Metric.ball x r₀) := by
  rw [mcphSelfHoleKernel]

/-- Exact thinned offspring intensity measure of an MCP-H cluster centered at $x \in \mathbb{R}^3$
given parent configuration $\omega$, removing all exclusion balls $\mathbf{b}(z, r_0)$ for
$z \in \omega.\mathrm{pts}$. -/
def mcphExactKernel (M₂ R r₀ : ℝ) (ω : PointConfig E3) (x : E3) : Measure E3 :=
  ENNReal.ofReal (M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))) •
    volume.restrict (Metric.ball x R \ ⋃ z ∈ ω.pts, Metric.ball z r₀)

/-- Defining equation for `mcphExactKernel`. -/
theorem mcphExactKernel_def (M₂ R r₀ : ℝ) (ω : PointConfig E3) (x : E3) :
    mcphExactKernel M₂ R r₀ ω x =
      ENNReal.ofReal (M₂ / ((4 / 3) * Real.pi * (R ^ 3 - r₀ ^ 3))) •
        volume.restrict (Metric.ball x R \ ⋃ z ∈ ω.pts, Metric.ball z r₀) := by
  rw [mcphExactKernel]

/-- Homogeneous parent Poisson point process law $\Phi_{\mathrm{p}}$ on $\mathbb{R}^3$ with
spatial intensity $\lambda_{\mathrm{p}}$. -/
def parentPoissonLaw (lamP : ℝ) : Measure (PointConfig E3) :=
  poissonConfigMeasure (Real.toNNReal lamP) (volume : Measure E3)

/-- Defining equation for `parentPoissonLaw`. -/
theorem parentPoissonLaw_def (lamP : ℝ) :
    parentPoissonLaw lamP = poissonConfigMeasure (Real.toNNReal lamP) (volume : Measure E3) := by
  rw [parentPoissonLaw]

/-- Random directing intensity measure $\Lambda_{\mathrm{MCP}}(\omega)$ summing
`mcpOffspringKernel` over all parent points $x \in \omega.\mathrm{pts}$. -/
def mcpDirectingMeasure (M₁ R : ℝ) (ω : PointConfig E3) : Measure E3 :=
  Measure.sum fun x : ω.pts ↦ mcpOffspringKernel M₁ R x.1

/-- Defining equation for `mcpDirectingMeasure`. -/
theorem mcpDirectingMeasure_def (M₁ R : ℝ) (ω : PointConfig E3) :
    mcpDirectingMeasure M₁ R ω = Measure.sum fun x : ω.pts ↦ mcpOffspringKernel M₁ R x.1 := by
  rw [mcpDirectingMeasure]

/-- Random directing intensity measure $\Lambda_{\mathrm{MCP-H}}^{\mathrm{u}}(\omega)$ summing
`mcphSelfHoleKernel` over all parent points $x \in \omega.\mathrm{pts}$. -/
def mcphSelfHoleDirectingMeasure (M₂ R r₀ : ℝ) (ω : PointConfig E3) : Measure E3 :=
  Measure.sum fun x : ω.pts ↦ mcphSelfHoleKernel M₂ R r₀ x.1

/-- Defining equation for `mcphSelfHoleDirectingMeasure`. -/
theorem mcphSelfHoleDirectingMeasure_def (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    mcphSelfHoleDirectingMeasure M₂ R r₀ ω =
      Measure.sum fun x : ω.pts ↦ mcphSelfHoleKernel M₂ R r₀ x.1 := by
  rw [mcphSelfHoleDirectingMeasure]

/-- Random directing intensity measure $\Lambda_{\mathrm{MCP-H}}(\omega)$ summing
`mcphExactKernel` over all parent points $x \in \omega.\mathrm{pts}$. -/
def mcphExactDirectingMeasure (M₂ R r₀ : ℝ) (ω : PointConfig E3) : Measure E3 :=
  Measure.sum fun x : ω.pts ↦ mcphExactKernel M₂ R r₀ ω x.1

/-- Defining equation for `mcphExactDirectingMeasure`. -/
theorem mcphExactDirectingMeasure_def (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    mcphExactDirectingMeasure M₂ R r₀ ω =
      Measure.sum fun x : ω.pts ↦ mcphExactKernel M₂ R r₀ ω x.1 := by
  rw [mcphExactDirectingMeasure]

/-- Half-open spherical shell partition $D_n = \mathbf{b}(0, n+1) \setminus \mathbf{b}(0, n)$
of $\mathbb{R}^3$ used to realize $\sigma$-finite Poisson offspring sampling as a Markov kernel. -/
def radialShellSet (n : ℕ) : Set E3 :=
  Metric.ball (0 : E3) (n + 1 : ℝ) \ Metric.ball (0 : E3) (n : ℝ)

/-- Defining equation for `radialShellSet`. -/
theorem radialShellSet_def (n : ℕ) :
    radialShellSet n = Metric.ball (0 : E3) (n + 1 : ℝ) \ Metric.ball (0 : E3) (n : ℝ) := by
  rw [radialShellSet]

/-- Measurability of `radialShellSet n`. -/
theorem measurableSet_radialShellSet (n : ℕ) : MeasurableSet (radialShellSet n) :=
  Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet

/-- Boundedness of `radialShellSet n`. -/
theorem isBounded_radialShellSet (n : ℕ) : Bornology.IsBounded (radialShellSet n) :=
  Metric.isBounded_ball.subset Set.sdiff_subset

/-- Pairwise disjointness of the spherical shells `radialShellSet n`. -/
theorem pairwise_disjoint_radialShellSet : Pairwise (Disjoint on radialShellSet) := by
  intro m n hmn
  change Disjoint (radialShellSet m) (radialShellSet n)
  rw [Set.disjoint_left]
  intro x hxm hxn
  simp only [radialShellSet_def, Set.mem_sdiff, Metric.mem_ball, dist_zero_right] at hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have h1 : (m + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxm.1, hxn.2]
  · have h1 : (n + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hxn.1, hxm.2]

/-- The spherical shells `radialShellSet n` cover all of `E3`. -/
theorem iUnion_radialShellSet : (⋃ n : ℕ, radialShellSet n) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨⌊‖x‖⌋₊, ?_⟩
  simp only [radialShellSet_def, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
  exact ⟨Nat.lt_floor_add_one ‖x‖, Nat.floor_le (norm_nonneg x)⟩

/-- Pointwise domination: the exact thinned MCP-H directing intensity measure is bounded above by
the self-hole upper-bound directing intensity measure. -/
theorem mcphExactDirectingMeasure_le_selfHole (M₂ R r₀ : ℝ) (ω : PointConfig E3) :
    mcphExactDirectingMeasure M₂ R r₀ ω ≤ mcphSelfHoleDirectingMeasure M₂ R r₀ ω := by
  rw [mcphExactDirectingMeasure_def, mcphSelfHoleDirectingMeasure_def, Measure.le_iff]
  intro s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  refine tsum_le_tsum fun x ↦ ?_
  rw [mcphExactKernel_def, mcphSelfHoleKernel_def, smul_apply, smul_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Measure.restrict_mono
    (Set.sdiff_subset_sdiff_right (Set.subset_biUnion_of_mem x.2)) le_rfl s

end

end Papers.arxiv_2210_06065
