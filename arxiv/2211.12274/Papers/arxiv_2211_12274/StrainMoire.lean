module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.DomainWallModel
public import Papers.arxiv_2211_12274.Geometry
public import Papers.arxiv_2211_12274.PeriodicLatticeSobolev
public import Papers.arxiv_2211_12274.TwistEstimate
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Isotropic Dilation, Pure Shear Moiré Systems, and Vortex/Anti-Vortex Topology

This module formalizes isotropic strain (dilation), pure shear moiré geometry, domain-wall
character and width ordering across twist, dilation, and pure shear, and the vortex (`RGBRGB`)
versus anti-vortex (`RBGRBG`) cyclic domain-wall orientation around AA stacking nodes from
Sections 4.2, 4.3, and 5.2 of Cazeaux, Clark, Engelke, Kim, and Luskin (`arXiv:2211.12274v2`),
under standard Lean axioms.

## Main declarations

* `dilatedLayer1`, `dilatedLayer2`, `det_dilatedLayer1`, `det_dilatedLayer2`,
  `dilatedLayer1_inv_sub_dilatedLayer2_inv`, `dilatedMoireMatrix_eq`,
  `dilatedDisregistry12_eq`, `dilatedDisregistry21_eq`, `curl2D_dilatedDisregistry12`,
  `curl2D_dilatedDisregistry21`, `dilatedDisregistry_pullback_eq`: isotropically strained layer
  matrices $A_{1,2} = (1 \mp \varepsilon/2) A$, moiré matrix
  $\mathcal{A}_{\mathcal{M}} = \frac{1 - (\varepsilon/2)^2}{\varepsilon} A$, irrotational radial
  disregistries, and rescaled GSFE pullback onto $\Gamma = \mathbb{R}^2 / A\mathbb{Z}^2$.
* `latticeIntralayerEnergy_smul`, `lattice_korn_poincare_any`,
  `exists_coercive_latticeIntralayerEnergy_any`, `dilatedInterlayerEnergy`, `dilatedTotalEnergy`,
  `exists_dilatedBilayerMinimizer`, `dilatedBilayerMinimizer_norm_le`,
  `exists_dilatedBilayerMinimizer_and_norm_le`,
  `exists_dilatedBilayerMinimizer_and_norm_le_of_pos`: scale invariance of intralayer elastic
  energy, general Korn--Poincaré coercivity on any invertible lattice basis $A$, direct-method
  existence of periodic relaxation minimizers in $W^{1,2}_0(\Gamma)$, and the
  $O(|\varepsilon|^{-1})$ Sobolev norm estimate.
* `pureShearDiag`, `horizReflect2D`, `trace_pureShearDiag_sub_one`, `pureShearLayer1`,
  `pureShearLayer2`, `pureShearLayer1_inv_sub_pureShearLayer2_inv`, `pureShearMoireMatrix_eq`,
  `pureShearDisregistry12_eq`, `pureShearDisregistry21_eq`: trace-free pure shear strain,
  horizontal mirror matrix, deformed layer matrices, and reflected moiré matrix
  $A_{\mathcal{M}} = \frac{1 - (\varepsilon/2)^2}{\varepsilon} \mathrm{diag}(1, -1) A$.
* `bernalRefWallTangent`, `wallNormal2D`, `twist_wall_pure_shear`, `dilation_wall_pure_tensile`,
  `pureShear_vertical_wall_fst_zero`, `pureShear_vertical_wall_pure_tensile`,
  `pureShear_diag1_wall_cos_sq`, `pureShear_diag2_wall_cos_sq`,
  `pureShear_diag_width_strict_between`: pure-shear twist walls ($\cos\alpha = 0$), pure-tensile
  dilation walls ($\cos^2\alpha = 1$), pure-shear vertical tensile wall ($\cos^2\alpha = 1$) vs.
  oblique mixed walls ($\cos^2\alpha = 1/4 = \cos^2(\pi/3) \neq 0$), and strict width hierarchy
  $l_\perp < l_{\pi/3} < l_\parallel$.
* `aaHalfWallRay`, `aaRayFamily`, `aaHalfWallRay_orthog_bernalBurgersHalf`, `clockwiseWedge2D`,
  `antiVortexOrder`, `clockwiseWedge2D_aaHalfWallRay_succ`, `clockwiseWedge2D_mulVec`,
  `twist_aaRays_clockwise_vortex`, `dilation_aaRays_clockwise_vortex`,
  `pureShear_aaRays_clockwise_antiVortex`, `vortex_family_cycle_eq`,
  `antiVortex_family_cycle_eq`: vortex (`[0, 1, 2, 0, 1, 2]`, `RGBRGB`) clockwise Bernal
  domain-wall family sequence for twist and dilation ($\det > 0$) versus anti-vortex
  (`[0, 2, 1, 0, 2, 1]`, `RBGRBG`) clockwise sequence for pure shear ($\det < 0$).

## Source correspondence

* `Revision.tex`, Section 4.2 (`Revision.tex:629--657`,
  `figures/figure11c.pdf`): `dilatedLayer1`, `dilatedLayer2`, `dilatedMoireMatrix_eq`,
  `dilatedTotalEnergy`, `exists_dilatedBilayerMinimizer`, `dilatedBilayerMinimizer_norm_le`,
  `dilation_wall_pure_tensile`.
* `Revision.tex`, Section 4.3 & Section 5.2
  (`Revision.tex:659--720, 846--851`, `figures/figure9c.pdf`, `figures/figure12c.pdf`):
  `pureShearDiag`, `horizReflect2D`, `trace_pureShearDiag_sub_one`, `pureShearLayer1`,
  `pureShearLayer2`, `pureShearMoireMatrix_eq`, `bernalRefWallTangent`, `wallNormal2D`,
  `twist_wall_pure_shear`, `pureShear_vertical_wall_pure_tensile`,
  `pureShear_diag1_wall_cos_sq`, `pureShear_diag2_wall_cos_sq`,
  `pureShear_diag_width_strict_between`.
* `Revision.tex`, Remark 4.2 (`Revision.tex:722--724`):
  `aaHalfWallRay`, `aaRayFamily`, `aaHalfWallRay_orthog_bernalBurgersHalf`, `clockwiseWedge2D`,
  `antiVortexOrder`, `twist_aaRays_clockwise_vortex`, `dilation_aaRays_clockwise_vortex`,
  `pureShear_aaRays_clockwise_antiVortex`, `vortex_family_cycle_eq`,
  `antiVortex_family_cycle_eq`.

## Formalization Notes

* In `Revision.tex` Section 4.3 (`Revision.tex:718`), the prose informally refers to the oblique
  domain walls in a pure shear graphene moiré pattern as "shear boundaries", whereas the caption
  of Figure 13c (`Revision.tex:690`) and Section 5.2 (`Revision.tex:850`) state accurately that
  these oblique walls are mixed boundaries whose interlayer translation makes an angle
  $\theta_0 + \phi = \pi/3$ with the domain-wall normal. Explicitly, reflecting the diagonal
  reference wall tangents $\mathbf{t}_{1,2} = (\frac{\sqrt{3}}{2} a_0, \pm \frac{1}{2} a_0)$ across
  the horizontal axis gives normalized squared inner product
  $\frac{(\Delta\mathbf{b}_i \cdot \mathbf{n}_i)^2}{\|\Delta\mathbf{b}_i\|^2 \|\mathbf{n}_i\|^2} =
  \frac{1}{4} = \cos^2(\pi/3) \neq 0$ (`pureShear_diag1_wall_cos_sq`,
  `pureShear_diag2_wall_cos_sq`), yielding the strict width ordering
  $l_\perp < l_{\pi/3} < l_\parallel$ (`pureShear_diag_width_strict_between`) so vertical tensile
  walls remain strictly thicker than diagonal walls (`Revision.tex:719`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2211_12274

private lemma strain_denoms_ne_zero {ε : ℝ} (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    2 - ε ≠ 0 ∧ 2 + ε ≠ 0 ∧ 1 - (ε / 2) ^ 2 ≠ 0 ∧ 4 - ε ^ 2 ≠ 0 ∧ 2 ^ 2 - ε ^ 2 ≠ 0 := by
  have h2m : 2 - ε ≠ 0 := fun h ↦ hε1 (by linarith)
  have h2p : 2 + ε ≠ 0 := fun h ↦ hε2 (by linarith)
  refine ⟨h2m, h2p, ?_, ?_, ?_⟩
  · rw [show 1 - (ε / 2) ^ 2 = (1 - ε / 2) * (1 + ε / 2) by ring]; exact mul_ne_zero hε1 hε2
  · rw [show 4 - ε ^ 2 = (2 - ε) * (2 + ε) by ring]; exact mul_ne_zero h2m h2p
  · rw [show 2 ^ 2 - ε ^ 2 = (2 - ε) * (2 + ε) by ring]; exact mul_ne_zero h2m h2p

/-! ### 1. Isotropic Strain (Dilation) Geometry & Disregistry -/

section IsotropicGeometry

/-- Contracted layer-1 lattice fundamental matrix $A_1(\varepsilon) = (1 - \varepsilon / 2) A$
under isotropic strain $\varepsilon$. -/
def dilatedLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - ε / 2) • A

/-- Definitional unfolding of `dilatedLayer1`. -/
theorem dilatedLayer1_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    dilatedLayer1 A ε = (1 - ε / 2) • A := by rfl

/-- Entrywise evaluation of `dilatedLayer1`. -/
@[simp] theorem dilatedLayer1_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (i j : Fin 2) :
    dilatedLayer1 A ε i j = (1 - ε / 2) * A i j := by rfl

/-- Dilated layer-2 lattice fundamental matrix $A_2(\varepsilon) = (1 + \varepsilon / 2) A$
under isotropic strain $\varepsilon$. -/
def dilatedLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + ε / 2) • A

/-- Definitional unfolding of `dilatedLayer2`. -/
theorem dilatedLayer2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    dilatedLayer2 A ε = (1 + ε / 2) • A := by rfl

/-- Entrywise evaluation of `dilatedLayer2`. -/
@[simp] theorem dilatedLayer2_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (i j : Fin 2) :
    dilatedLayer2 A ε i j = (1 + ε / 2) * A i j := by rfl

/-- Determinant of `dilatedLayer1 A ε` equals $(1 - \varepsilon / 2)^2 \det A$. -/
@[simp] theorem det_dilatedLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    (dilatedLayer1 A ε).det = (1 - ε / 2) ^ 2 * A.det := by
  rw [dilatedLayer1_def, Matrix.det_smul, Fintype.card_fin]

/-- Determinant of `dilatedLayer2 A ε` equals $(1 + \varepsilon / 2)^2 \det A$. -/
@[simp] theorem det_dilatedLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    (dilatedLayer2 A ε).det = (1 + ε / 2) ^ 2 * A.det := by
  rw [dilatedLayer2_def, Matrix.det_smul, Fintype.card_fin]

/-- `dilatedLayer1 A ε` is nonsingular whenever $\det A \neq 0$ and $1 - \varepsilon / 2 \neq 0$. -/
theorem det_dilatedLayer1_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    (hA : A.det ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) : (dilatedLayer1 A ε).det ≠ 0 := by
  rw [det_dilatedLayer1]; exact mul_ne_zero (pow_ne_zero 2 hε1) hA

/-- `dilatedLayer2 A ε` is nonsingular whenever $\det A \neq 0$ and $1 + \varepsilon / 2 \neq 0$. -/
theorem det_dilatedLayer2_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} {ε : ℝ}
    (hA : A.det ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) : (dilatedLayer2 A ε).det ≠ 0 := by
  rw [det_dilatedLayer2]; exact mul_ne_zero (pow_ne_zero 2 hε2) hA

private lemma inv_smul_matrix {A : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ}
    (hA : A.det ≠ 0) (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]

/-- Difference of inverse isotropically strained layer matrices:
$A_1(\varepsilon)^{-1} - A_2(\varepsilon)^{-1} =
\frac{\varepsilon}{1 - (\varepsilon / 2)^2} A^{-1}$. -/
theorem dilatedLayer1_inv_sub_dilatedLayer2_inv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    (dilatedLayer1 A ε)⁻¹ - (dilatedLayer2 A ε)⁻¹ =
      (ε / (1 - (ε / 2) ^ 2)) • A⁻¹ := by
  have hprod : 1 - (ε / 2) ^ 2 = (1 - ε / 2) * (1 + ε / 2) := by ring
  rw [dilatedLayer1_def, dilatedLayer2_def, inv_smul_matrix hA hε1, inv_smul_matrix hA hε2,
    ← sub_smul, hprod, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hε1 hε2]
  congr 1; ring

/-- Moiré fundamental matrix for isotropic dilation:
$\mathcal{A}_{\mathcal{M}} = \frac{1 - (\varepsilon / 2)^2}{\varepsilon} A$, aligned with $A$
and scaling as $O(\varepsilon^{-1})$. -/
theorem dilatedMoireMatrix_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    moireMatrix (dilatedLayer1 A ε) (dilatedLayer2 A ε) =
      ((1 - (ε / 2) ^ 2) / ε) • A := by
  obtain ⟨-, -, h12, -⟩ := strain_denoms_ne_zero hε1 hε2
  rw [moireMatrix_def, dilatedLayer1_inv_sub_dilatedLayer2_inv A hA ε hε1 hε2]
  refine Matrix.inv_eq_right_inv ?_
  have hscalar : (ε / (1 - (ε / 2) ^ 2)) * ((1 - (ε / 2) ^ 2) / ε) = 1 :=
    (div_mul_div_cancel₀ h12).trans (div_self hε0)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscalar, one_smul,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]

/-- Relative deformation matrix $A_2(\varepsilon) A_1(\varepsilon)^{-1} =
\frac{1 + \varepsilon / 2}{1 - \varepsilon / 2} I$ under isotropic dilation. -/
theorem dilatedLayer2_mul_inv_dilatedLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) :
    dilatedLayer2 A ε * (dilatedLayer1 A ε)⁻¹ = ((1 + ε / 2) / (1 - ε / 2)) • 1 := by
  rw [dilatedLayer2_def, dilatedLayer1_def, inv_smul_matrix hA hε1, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    ← div_eq_mul_inv]

/-- Relative deformation matrix $A_1(\varepsilon) A_2(\varepsilon)^{-1} =
\frac{1 - \varepsilon / 2}{1 + \varepsilon / 2} I$ under isotropic dilation. -/
theorem dilatedLayer1_mul_inv_dilatedLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε2 : 1 + ε / 2 ≠ 0) :
    dilatedLayer1 A ε * (dilatedLayer2 A ε)⁻¹ = ((1 - ε / 2) / (1 + ε / 2)) • 1 := by
  rw [dilatedLayer1_def, dilatedLayer2_def, inv_smul_matrix hA hε2, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    ← div_eq_mul_inv]

/-- Linear disregistry of layer 1 relative to layer 2 under isotropic dilation:
$\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x}) =
\frac{-\varepsilon}{1 - \varepsilon / 2} \mathbf{x}$. -/
theorem dilatedDisregistry12_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) (x : Fin 2 → ℝ) :
    disregistryLin12 (dilatedLayer1 A ε) (dilatedLayer2 A ε) x =
      (-ε / (1 - ε / 2)) • x := by
  have h2m : 2 - ε ≠ 0 := fun h ↦ hε1 (by linarith)
  rw [disregistryLin12_apply, dilatedLayer2_mul_inv_dilatedLayer1 A hA ε hε1,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) - ((1 + ε / 2) / (1 - ε / 2)) • 1 =
      (-ε / (1 - ε / 2)) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Linear disregistry of layer 2 relative to layer 1 under isotropic dilation:
$\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x}) =
\frac{\varepsilon}{1 + \varepsilon / 2} \mathbf{x}$. -/
theorem dilatedDisregistry21_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε2 : 1 + ε / 2 ≠ 0) (x : Fin 2 → ℝ) :
    disregistryLin21 (dilatedLayer1 A ε) (dilatedLayer2 A ε) x =
      (ε / (1 + ε / 2)) • x := by
  have h2p : 2 + ε ≠ 0 := fun h ↦ hε2 (by linarith)
  rw [disregistryLin21_apply, dilatedLayer1_mul_inv_dilatedLayer2 A hA ε hε2,
    show (1 : Matrix (Fin 2) (Fin 2) ℝ) - ((1 - ε / 2) / (1 + ε / 2)) • 1 =
      (ε / (1 + ε / 2)) • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring,
    Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Irrotationality (zero 2D curl) of $\mathbf{b}_{1 \to 2}^{\mathrm{lin}}$ under isotropic
dilation. -/
theorem curl2D_dilatedDisregistry12 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) :
    curl2D (1 - dilatedLayer2 A ε * (dilatedLayer1 A ε)⁻¹) = 0 := by
  rw [dilatedLayer2_mul_inv_dilatedLayer1 A hA ε hε1, curl2D_def]; simp

/-- Irrotationality (zero 2D curl) of $\mathbf{b}_{2 \to 1}^{\mathrm{lin}}$ under isotropic
dilation. -/
theorem curl2D_dilatedDisregistry21 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε2 : 1 + ε / 2 ≠ 0) :
    curl2D (1 - dilatedLayer1 A ε * (dilatedLayer2 A ε)⁻¹) = 0 := by
  rw [dilatedLayer1_mul_inv_dilatedLayer2 A hA ε hε2, curl2D_def]; simp

/-- Pullback of the local interlayer stacking-fault energy onto the unstrained reference cell
$\Gamma = \mathbb{R}^2 / A\mathbb{Z}^2$ under $\widehat{\mathbf{x}} =
\frac{\varepsilon}{1 - (\varepsilon / 2)^2} \mathbf{x}$. -/
theorem dilatedDisregistry_pullback_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0)
    (Φ₀ Φ₁ Φ₂ Ψ₀ : (Fin 2 → ℝ) → ℝ)
    (h₁ : ∀ y, Φ₀ y = Φ₁ ((-ε / (1 - ε / 2)) • y))
    (h₂ : ∀ y, Φ₀ y = Φ₂ ((ε / (1 + ε / 2)) • y))
    (hΨ : ∀ xHat, Ψ₀ xHat = Φ₀ (((1 - (ε / 2) ^ 2) / ε) • xHat))
    (x v : Fin 2 → ℝ) :
    Φ₁ (disregistryLin12 (dilatedLayer1 A ε) (dilatedLayer2 A ε) x + v) +
        Φ₂ (disregistryLin21 (dilatedLayer1 A ε) (dilatedLayer2 A ε) x - v) =
      Ψ₀ ((ε / (1 - (ε / 2) ^ 2)) • x - (1 + ε / 2)⁻¹ • v) +
        Ψ₀ ((ε / (1 - (ε / 2) ^ 2)) • x - (1 - ε / 2)⁻¹ • v) := by
  obtain ⟨h2m, h2p, h12, -⟩ := strain_denoms_ne_zero hε1 hε2
  let κ : ℝ := ε / (1 - (ε / 2) ^ 2)
  let xHat : Fin 2 → ℝ := κ • x
  have hinv_κ : ((1 - (ε / 2) ^ 2) / ε) * κ = 1 :=
    (div_mul_div_cancel₀ hε0).trans (div_self h12)
  have hc1 : (-ε / (1 - ε / 2)) * ((1 - (ε / 2) ^ 2) / ε) * (1 + ε / 2)⁻¹ = -1 := by
    field_simp; ring
  have hc2 : (ε / (1 + ε / 2)) * ((1 - (ε / 2) ^ 2) / ε) * (1 - ε / 2)⁻¹ = 1 := by
    field_simp; ring
  have harg1 : (-ε / (1 - ε / 2)) • (((1 - (ε / 2) ^ 2) / ε) • (xHat - (1 + ε / 2)⁻¹ • v)) =
      disregistryLin12 (dilatedLayer1 A ε) (dilatedLayer2 A ε) x + v := by
    rw [dilatedDisregistry12_eq A hA ε hε1 x]
    dsimp only [xHat]
    rw [smul_sub, smul_smul, hinv_κ, one_smul, smul_sub, smul_smul, smul_smul, hc1,
      neg_one_smul, sub_neg_eq_add]
  have harg2 : (ε / (1 + ε / 2)) • (((1 - (ε / 2) ^ 2) / ε) • (xHat - (1 - ε / 2)⁻¹ • v)) =
      disregistryLin21 (dilatedLayer1 A ε) (dilatedLayer2 A ε) x - v := by
    rw [dilatedDisregistry21_eq A hA ε hε2 x]
    dsimp only [xHat]
    rw [smul_sub, smul_smul, hinv_κ, one_smul, smul_sub, smul_smul, smul_smul, hc2, one_smul]
  rw [hΨ (xHat - (1 + ε / 2)⁻¹ • v), hΨ (xHat - (1 - ε / 2)⁻¹ • v), h₁ _, h₂ _, harg1, harg2]

end IsotropicGeometry

/-! ### 2. Rescaled Isotropic Dilation Variational Relaxation & `O(|ε|⁻¹)` Norm Estimate -/

section IsotropicRelaxation

/-- Scale invariance of the 2D intralayer elastic energy under uniform lattice rescaling
$A \mapsto c A$ for any $c \neq 0$ and $\det A \neq 0$. -/
theorem latticeIntralayerEnergy_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (lam mu : ℝ) (u : PeriodicVecH1) :
    latticeIntralayerEnergy (c • A) lam mu u = latticeIntralayerEnergy A lam mu u := by
  have hgrad : ∀ i j : Fin 2,
      latticeGradEntry (c • A) u i j = c⁻¹ • latticeGradEntry A u i j := fun i j ↦ by
    rw [latticeGradEntry_def, latticeGradEntry_def, inv_smul_matrix hA hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, smul_smul]
  have hdiv : latticeDiv (c • A) u = c⁻¹ • latticeDiv A u := by
    rw [latticeDiv_def, latticeDiv_def, hgrad 0 0, hgrad 1 1, ← smul_add]
  have hstrain : ∀ i j : Fin 2,
      latticeStrainEntry (c • A) u i j = c⁻¹ • latticeStrainEntry A u i j := fun i j ↦ by
    rw [latticeStrainEntry_def, latticeStrainEntry_def, hgrad i j, hgrad j i, ← smul_add,
      smul_comm]
  have hdet : |(c • A).det| = c ^ 2 * |A.det| := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, sq_abs]
  have hdiv_sq : ‖latticeDiv (c • A) u‖ ^ 2 = c⁻¹ ^ 2 * ‖latticeDiv A u‖ ^ 2 := by
    rw [hdiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hstrain_sq : ∀ i j : Fin 2,
      ‖latticeStrainEntry (c • A) u i j‖ ^ 2 = c⁻¹ ^ 2 * ‖latticeStrainEntry A u i j‖ ^ 2 :=
    fun i j ↦ by rw [hstrain i j, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [latticeIntralayerEnergy_def, latticeIntralayerEnergy_def, hdet, hdiv_sq]
  simp_rw [hstrain_sq, ← Finset.mul_sum]
  have hcancel : c ^ 2 * c⁻¹ ^ 2 = 1 := by field_simp
  linear_combination
    |A.det| * ((lam / 2) * ‖latticeDiv A u‖ ^ 2 +
      mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeStrainEntry A u i j‖ ^ 2) * hcancel

/-- General lattice Korn--Poincaré inequality on any invertible 2D lattice basis $B$:
$\mu C_B^1 \|\mathbf{u}\|_{1,2}^2 \le 2 \mathcal{E}_{\mathrm{intra}}^B[\mathbf{u}]$ for all
$\mathbf{u} \in W^{1,2}_0(\Gamma_B)$. -/
theorem lattice_korn_poincare_any (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    {u : PeriodicVecH1} (hu : u ∈ PeriodicVecZeroMeanH1) :
    mu * kornPoincareConst B * latticeH1NormSq B u ≤
      2 * latticeIntralayerEnergy B lam mu u := by
  let B' : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0] * B
  have hmul : !![0, 1; -1, 0] * B' = B := by
    dsimp only [B']; rw [← mul_assoc]
    have hid : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hid, one_mul]
  have hB'_det : B'.det ≠ 0 := by
    dsimp only [B']; rw [Matrix.det_mul, Matrix.det_fin_two_of]; simpa using hB
  have hkp_const : kornPoincareConst B' = kornPoincareConst B := by
    rw [kornPoincareConst_def, kornPoincareConst_def]; congr 3
    simp only [B', Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := lattice_korn_poincare B' hB'_det lam mu hmu hlam hu
  rwa [hmul, hkp_const] at h

/-- Hilbert-norm coercivity of `2 * latticeIntralayerEnergy B lam mu` on `PeriodicVecZeroMeanH1`
for any invertible $2 \times 2$ lattice basis $B$. -/
theorem exists_coercive_latticeIntralayerEnergy_any (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (lam mu : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) :
    ∃ c > 0, ∀ {u : PeriodicVecH1}, u ∈ PeriodicVecZeroMeanH1 →
      c * ‖u‖ ^ 2 ≤ 2 * latticeIntralayerEnergy B lam mu u := by
  obtain ⟨d₁, _, hd₁, _, hnorm⟩ := exists_norm_sq_equiv_latticeH1NormSq B hB
  have hC : 0 < kornPoincareConst B := kornPoincareConst_pos B
  refine ⟨mu * kornPoincareConst B * d₁, mul_pos (mul_pos hmu hC) hd₁, fun {u} hu ↦ ?_⟩
  calc
    (mu * kornPoincareConst B * d₁) * ‖u‖ ^ 2
        = (mu * kornPoincareConst B) * (d₁ * ‖u‖ ^ 2) := by ring
    _ ≤ (mu * kornPoincareConst B) * latticeH1NormSq B u :=
        mul_le_mul_of_nonneg_left (hnorm u).1 (mul_nonneg hmu.le hC.le)
    _ ≤ 2 * latticeIntralayerEnergy B lam mu u :=
        lattice_korn_poincare_any B hB lam mu hmu hlam hu

/-- Rescaled interlayer misfit energy $\mathcal{E}_{\mathrm{inter}}^{\varepsilon}[\mathbf{v}]$
on `PeriodicVecH1` over $\Gamma = \mathbb{R}^2 / A\mathbb{Z}^2$ for isotropic dilation. -/
def dilatedInterlayerEnergy (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) : ℝ :=
  ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| *
    ∫ z : UnitAddTorus (Fin 2), (1 / 2 : ℝ) *
      (torusPotential A Ψ₀
        (z - fun i ↦ (((1 + ε / 2)⁻¹ • A⁻¹.mulVec ![v.fst.val z, v.snd.val z]) i :
          UnitAddCircle)) +
       torusPotential A Ψ₀
        (z - fun i ↦ (((1 - ε / 2)⁻¹ • A⁻¹.mulVec ![v.fst.val z, v.snd.val z]) i :
          UnitAddCircle)))

/-- Definitional unfolding of `dilatedInterlayerEnergy`. -/
theorem dilatedInterlayerEnergy_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) :
    dilatedInterlayerEnergy A ε Ψ₀ v =
      ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| *
        ∫ z : UnitAddTorus (Fin 2), (1 / 2 : ℝ) *
          (torusPotential A Ψ₀
            (z - fun i ↦ (((1 + ε / 2)⁻¹ • A⁻¹.mulVec ![v.fst.val z, v.snd.val z]) i :
              UnitAddCircle)) +
           torusPotential A Ψ₀
            (z - fun i ↦ (((1 - ε / 2)⁻¹ • A⁻¹.mulVec ![v.fst.val z, v.snd.val z]) i :
              UnitAddCircle))) := by rfl

/-- Total rescaled isotropic-dilation bilayer energy
$\mathcal{E}_0^{\varepsilon}[\mathbf{u}] = 2 \mathcal{E}_{\mathrm{intra}}^A[\mathbf{u}] +
\mathcal{E}_{\mathrm{inter}}^{\varepsilon}[2\mathbf{u}]$ on `PeriodicVecH1`. -/
def dilatedTotalEnergy (A : Matrix (Fin 2) (Fin 2) ℝ) (lam mu ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (u : PeriodicVecH1) : ℝ :=
  2 * latticeIntralayerEnergy A lam mu u +
    dilatedInterlayerEnergy A ε Ψ₀ ((2 : ℝ) • u)

/-- Definitional unfolding of `dilatedTotalEnergy`. -/
theorem dilatedTotalEnergy_def (A : Matrix (Fin 2) (Fin 2) ℝ) (lam mu ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (u : PeriodicVecH1) :
    dilatedTotalEnergy A lam mu ε Ψ₀ u =
      2 * latticeIntralayerEnergy A lam mu u +
        dilatedInterlayerEnergy A ε Ψ₀ ((2 : ℝ) • u) := by rfl

private lemma periodicBoxMeasure_two_one_eq_volume :
    UnitAddTorus.periodicBoxMeasure 2 1 = volume := by
  rw [UnitAddTorus.periodicBoxMeasure_def, one_pow, ENNReal.ofReal_one, one_smul]

private lemma lp_zero_ae_volume
    (f : MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (hf : f = 0) :
    (f : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] 0 := by
  rw [hf, ← periodicBoxMeasure_two_one_eq_volume]
  exact Lp.coeFn_zero ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)

private lemma sInf_range_le_torusPotential_any (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A Ψ₀)
    (z : UnitAddTorus (Fin 2)) : sInf (Set.range Ψ₀) ≤ torusPotential A Ψ₀ z := by
  rw [sInf_range_Ψ₀_eq A hA hper]
  exact csInf_le (isCompact_range (continuous_torusPotential A hcont hper)).bddBelow ⟨z, rfl⟩

/-- Evaluation of `dilatedInterlayerEnergy` at zero displacement `v = 0`. -/
theorem dilatedInterlayerEnergy_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) :
    dilatedInterlayerEnergy A ε Ψ₀ 0 =
      ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| *
        ∫ z : UnitAddTorus (Fin 2), torusPotential A Ψ₀ z := by
  rw [dilatedInterlayerEnergy_def]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [lp_zero_ae_volume (0 : PeriodicVecH1).fst.val rfl,
    lp_zero_ae_volume (0 : PeriodicVecH1).snd.val rfl] with z hz0 hz1
  simp only [Pi.zero_apply] at hz0 hz1
  have hvec : ![((0 : PeriodicVecH1).fst.val z), ((0 : PeriodicVecH1).snd.val z)] = 0 := by
    ext i; fin_cases i <;> assumption
  simp only [hvec, Matrix.mulVec_zero, smul_zero, Pi.zero_apply, AddCircle.coe_zero]
  rw [show z - (fun _ : Fin 2 ↦ (0 : UnitAddCircle)) = z from sub_zero z]; ring

/-- Evaluation of `dilatedTotalEnergy` at zero displacement `u = 0`. -/
theorem dilatedTotalEnergy_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (lam mu ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) :
    dilatedTotalEnergy A lam mu ε Ψ₀ 0 =
      ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| *
        ∫ z : UnitAddTorus (Fin 2), torusPotential A Ψ₀ z := by
  rw [dilatedTotalEnergy_def, smul_zero, dilatedInterlayerEnergy_zero,
    latticeIntralayerEnergy_def, latticeDiv_def]
  have hgrad0 : ∀ i j : Fin 2, latticeGradEntry A 0 i j = 0 := fun i j ↦ by
    rw [latticeGradEntry_def]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hcomp : (if i = 0 then (0 : PeriodicVecH1).fst else (0 : PeriodicVecH1).snd) = 0 := by
      split_ifs <;> rfl
    rw [hcomp, map_zero, smul_zero]
  have hstrain0 : ∀ i j : Fin 2, latticeStrainEntry A 0 i j = 0 := fun i j ↦ by
    rw [latticeStrainEntry_def, hgrad0 i j, hgrad0 j i, add_zero, smul_zero]
  simp [hgrad0, hstrain0]

private def dilatedShiftVec (A : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ)
    (v : PeriodicVecH1) (z : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) :=
  z - fun i ↦ ((σ • A⁻¹.mulVec ![v.fst.val z, v.snd.val z]) i : UnitAddCircle)

private def dilatedInterlayerIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) (z : UnitAddTorus (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (torusPotential A Ψ₀ (dilatedShiftVec A (1 + ε / 2)⁻¹ v z) +
    torusPotential A Ψ₀ (dilatedShiftVec A (1 - ε / 2)⁻¹ v z))

private lemma dilatedInterlayerEnergy_eq_integral (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) :
    dilatedInterlayerEnergy A ε Ψ₀ v =
      ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| *
        ∫ z : UnitAddTorus (Fin 2), dilatedInterlayerIntegrand A ε Ψ₀ v z := rfl

private lemma continuous_dilatedTorusMap (A : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      (fun i : Fin 2 ↦ ((σ • A⁻¹.mulVec ![p.1, p.2]) i : UnitAddCircle))) := by
  refine continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp ?_
  simp only [Matrix.mulVec_eq_sum, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  fun_prop

private lemma abs_dilatedInterlayerIntegrand_le (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ w : UnitAddTorus (Fin 2), |torusPotential A Ψ₀ w| ≤ M)
    (v : PeriodicVecH1) (z : UnitAddTorus (Fin 2)) :
    |dilatedInterlayerIntegrand A ε Ψ₀ v z| ≤ M := by
  rw [dilatedInterlayerIntegrand, abs_mul, abs_of_nonneg (by norm_num)]
  linarith [abs_add_le (torusPotential A Ψ₀ (dilatedShiftVec A (1 + ε / 2)⁻¹ v z))
    (torusPotential A Ψ₀ (dilatedShiftVec A (1 - ε / 2)⁻¹ v z)),
    hM (dilatedShiftVec A (1 + ε / 2)⁻¹ v z), hM (dilatedShiftVec A (1 - ε / 2)⁻¹ v z)]

private lemma integrable_dilatedInterlayerIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic A Ψ₀) (v : PeriodicVecH1) :
    Integrable (dilatedInterlayerIntegrand A ε Ψ₀ v) volume := by
  have hcont_pot := continuous_torusPotential A hcont hper
  obtain ⟨M, hM⟩ := bounded_torusPotential A hcont hper
  have hfst : AEStronglyMeasurable (v.fst.val : UnitAddTorus (Fin 2) → ℝ) volume := by
    simpa only [periodicBoxMeasure_two_one_eq_volume] using
      MeasureTheory.Lp.aestronglyMeasurable v.fst.val
  have hsnd : AEStronglyMeasurable (v.snd.val : UnitAddTorus (Fin 2) → ℝ) volume := by
    simpa only [periodicBoxMeasure_two_one_eq_volume] using
      MeasureTheory.Lp.aestronglyMeasurable v.snd.val
  have hterm : ∀ σ : ℝ, AEStronglyMeasurable (fun z : UnitAddTorus (Fin 2) ↦
      torusPotential A Ψ₀ (dilatedShiftVec A σ v z)) volume := fun σ ↦
    (hcont_pot.measurable.comp_aemeasurable
      (aemeasurable_id.sub ((continuous_dilatedTorusMap A σ).measurable.comp_aemeasurable
        (hfst.prodMk hsnd).aemeasurable))).aestronglyMeasurable
  refine Integrable.of_bound
    (((hterm (1 + ε / 2)⁻¹).add (hterm (1 - ε / 2)⁻¹)).const_mul (1 / 2 : ℝ)) M
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_dilatedInterlayerIntegrand_le A ε hM v z

/-- Global minimum lower bound on `dilatedInterlayerEnergy`:
$\bigl(\frac{1 - (\varepsilon / 2)^2}{\varepsilon}\bigr)^2 |\det A| \inf \Psi_0 \le
\mathcal{E}_{\mathrm{inter}}^{\varepsilon}[\mathbf{v}]$. -/
theorem dilatedInterlayerEnergy_ge_min (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A Ψ₀)
    (v : PeriodicVecH1) :
    ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| * sInf (Set.range Ψ₀) ≤
      dilatedInterlayerEnergy A ε Ψ₀ v := by
  obtain ⟨-, -, h12, -⟩ := strain_denoms_ne_zero hε1 hε2
  have hpref : 0 ≤ ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| :=
    mul_nonneg (sq_pos_of_ne_zero (div_ne_zero h12 hε0)).le (abs_nonneg _)
  have hint_le : sInf (Set.range Ψ₀) ≤ ∫ z : UnitAddTorus (Fin 2),
      dilatedInterlayerIntegrand A ε Ψ₀ v z := by
    have hconst : ∫ _ : UnitAddTorus (Fin 2), sInf (Set.range Ψ₀) = sInf (Set.range Ψ₀) := by
      rw [integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono (integrable_const _)
      (integrable_dilatedInterlayerIntegrand A ε hcont hper v) fun z ↦ ?_
    have h1 := sInf_range_le_torusPotential_any A hA hcont hper
      (dilatedShiftVec A (1 + ε / 2)⁻¹ v z)
    have h2 := sInf_range_le_torusPotential_any A hA hcont hper
      (dilatedShiftVec A (1 - ε / 2)⁻¹ v z)
    rw [dilatedInterlayerIntegrand]; linarith
  rw [dilatedInterlayerEnergy_eq_integral]
  exact mul_le_mul_of_nonneg_left hint_le hpref

private lemma tendsto_lp_of_tendsto_toWeakSpace {u : ℕ → PeriodicVecH1} {uStar : PeriodicVecH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ PeriodicVecH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ PeriodicVecH1 uStar))) :
    Tendsto (fun n ↦ (u n).fst.val) atTop (𝓝 uStar.fst.val) ∧
      Tendsto (fun n ↦ (u n).snd.val) atTop (𝓝 uStar.snd.val) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hcomp : IsCompact (closure (UnitAddTorus.PeriodicSobolev.toLower (d := 2) (L := 1)
      zero_le_one '' closedBall 0 M)) :=
    (UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower
      zero_lt_one).isCompact_closure_image_closedBall M
  have hproj : ∀ (P : PeriodicVecH1 →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 1),
      (∀ v : PeriodicVecH1, ‖P v‖ ≤ ‖v‖) →
      Tendsto (fun n ↦ (P (u n)).val) atTop (𝓝 (P uStar).val) := fun P hP ↦ by
    let T := (UnitAddTorus.PeriodicSobolev.toLower zero_le_one).comp P
    have hweak_T : Tendsto (fun n ↦ toWeakSpace ℝ (UnitAddTorus.PeriodicSobolev 2 1 0) (T (u n)))
        atTop (𝓝 (toWeakSpace ℝ (UnitAddTorus.PeriodicSobolev 2 1 0) (T uStar))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f; exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (f.comp T)
    have hmem : ∀ n, T (u n) ∈ closure (UnitAddTorus.PeriodicSobolev.toLower (d := 2) (L := 1)
        zero_le_one '' closedBall 0 M) := fun n ↦
      subset_closure ⟨P (u n), mem_closedBall_zero_iff.2
        ((hP (u n)).trans (hM (u n) (mem_range_self n))), rfl⟩
    have hstrong := TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hcomp
      (Filter.Eventually.of_forall hmem) hweak_T
    rw [Metric.tendsto_atTop] at hstrong ⊢
    intro δ hδ; obtain ⟨N, hN⟩ := hstrong δ hδ; refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [dist_eq_norm, ← map_sub] at hdist
    dsimp only [T, ContinuousLinearMap.comp_apply] at hdist
    rwa [UnitAddTorus.PeriodicSobolev.norm_zero_order, UnitAddTorus.PeriodicSobolev.toL2_apply,
      UnitAddTorus.PeriodicSobolev.val_toLower, map_sub, UnitAddTorus.PeriodicSobolev.val_sub,
      ← dist_eq_norm] at hdist
  refine ⟨hproj (WithLp.fstL 2 ℝ _ _) fun v ↦ ?_, hproj (WithLp.sndL 2 ℝ _ _) fun v ↦ ?_⟩
  · rw [WithLp.fstL_apply]
    have hsq : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg v.fst, norm_nonneg v]
  · rw [WithLp.sndL_apply]
    have hsq : ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [norm_nonneg v.snd, norm_nonneg v]

private lemma two_smul_proj_val_ae (P : PeriodicVecH1 →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 1)
    (v : PeriodicVecH1) :
    ((P ((2 : ℝ) • v)).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
      fun z ↦ (2 : ℝ) * (P v).val z := by
  have h : (P ((2 : ℝ) • v)).val = (2 : ℝ) • (P v).val := by
    rw [P.map_smul, UnitAddTorus.PeriodicSobolev.val_smul]
  rw [h, ← periodicBoxMeasure_two_one_eq_volume]
  exact Lp.coeFn_smul (2 : ℝ) (P v).val

/-- Sequential weak continuity of the rescaled interlayer energy under isotropic dilation. -/
theorem tendsto_dilatedInterlayerEnergy_of_weak_tendsto (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A Ψ₀)
    {u : ℕ → PeriodicVecH1} {uStar : PeriodicVecH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ PeriodicVecH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ PeriodicVecH1 uStar))) :
    Tendsto (fun n ↦ dilatedInterlayerEnergy A ε Ψ₀ ((2 : ℝ) • u n)) atTop
      (𝓝 (dilatedInterlayerEnergy A ε Ψ₀ ((2 : ℝ) • uStar))) := by
  have hcont_pot := continuous_torusPotential A hcont hper
  obtain ⟨M, hM⟩ := bounded_torusPotential A hcont hper
  obtain ⟨hfst_L2, hsnd_L2⟩ := tendsto_lp_of_tendsto_toWeakSpace hweak
  have hint_tendsto : Tendsto (fun n ↦ ∫ z : UnitAddTorus (Fin 2),
      dilatedInterlayerIntegrand A ε Ψ₀ ((2 : ℝ) • u n) z) atTop
      (𝓝 (∫ z : UnitAddTorus (Fin 2),
        dilatedInterlayerIntegrand A ε Ψ₀ ((2 : ℝ) • uStar) z)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨τ₁, hτ₁_mono, hτ₁⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hfst_L2.comp hν)).exists_seq_tendsto_ae
    obtain ⟨τ₂, hτ₂_mono, hτ₂⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        ((hsnd_L2.comp hν).comp hτ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
    let ρ : ℕ → ℕ := fun r ↦ τ₁ (τ₂ r)
    have hfst_ae : ∀ᵐ z : UnitAddTorus (Fin 2),
        Tendsto (fun r ↦ (u (ν (ρ r))).fst.val z) atTop (𝓝 (uStar.fst.val z)) := by
      rw [← periodicBoxMeasure_two_one_eq_volume]
      filter_upwards [hτ₁] with z hz; exact hz.comp hτ₂_mono.tendsto_atTop
    have hsnd_ae : ∀ᵐ z : UnitAddTorus (Fin 2),
        Tendsto (fun r ↦ (u (ν (ρ r))).snd.val z) atTop (𝓝 (uStar.snd.val z)) := by
      rw [← periodicBoxMeasure_two_one_eq_volume]; exact hτ₂
    have hF_ae : ∀ᵐ z : UnitAddTorus (Fin 2),
        Tendsto (fun r ↦ dilatedInterlayerIntegrand A ε Ψ₀ ((2 : ℝ) • u (ν (ρ r))) z) atTop
          (𝓝 (dilatedInterlayerIntegrand A ε Ψ₀ ((2 : ℝ) • uStar) z)) := by
      filter_upwards [hfst_ae, hsnd_ae,
        ae_all_iff.mpr (fun r ↦ two_smul_proj_val_ae (WithLp.fstL 2 ℝ _ _) (u (ν (ρ r)))),
        ae_all_iff.mpr (fun r ↦ two_smul_proj_val_ae (WithLp.sndL 2 ℝ _ _) (u (ν (ρ r)))),
        two_smul_proj_val_ae (WithLp.fstL 2 ℝ _ _) uStar,
        two_smul_proj_val_ae (WithLp.sndL 2 ℝ _ _) uStar] with z hz1 hz2 hsf1 hsf2 hst1 hst2
      have hterm_lim : ∀ σ : ℝ, Tendsto (fun r ↦ torusPotential A Ψ₀
          (z - fun i ↦ ((σ • A⁻¹.mulVec
            ![((2 : ℝ) • u (ν (ρ r))).fst.val z, ((2 : ℝ) • u (ν (ρ r))).snd.val z]) i :
            UnitAddCircle))) atTop
          (𝓝 (torusPotential A Ψ₀
            (z - fun i ↦ ((σ • A⁻¹.mulVec
              ![((2 : ℝ) • uStar).fst.val z, ((2 : ℝ) • uStar).snd.val z]) i :
              UnitAddCircle)))) := fun σ ↦ by
        let g : (ℝ × ℝ) → ℝ := fun p ↦ torusPotential A Ψ₀
          (z - fun i ↦ ((σ • A⁻¹.mulVec ![p.1, p.2]) i : UnitAddCircle))
        have hg_cont : Continuous g :=
          hcont_pot.comp (continuous_const.sub (continuous_dilatedTorusMap A σ))
        have hg_lim := (hg_cont.tendsto (2 * uStar.fst.val z, 2 * uStar.snd.val z)).comp
          ((hz1.const_mul 2).prodMk_nhds (hz2.const_mul 2))
        simp only [WithLp.fstL_apply] at hsf1 hst1
        simp only [WithLp.sndL_apply] at hsf2 hst2
        simp only [g, ← hst1, ← hst2] at hg_lim
        exact hg_lim.congr fun r ↦ by simp only [Function.comp_apply, ← hsf1 r, ← hsf2 r]
      exact ((hterm_lim (1 + ε / 2)⁻¹).add (hterm_lim (1 - ε / 2)⁻¹)).const_mul (1 / 2 : ℝ)
    exact ⟨ρ, tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun r ↦ (integrable_dilatedInterlayerIntegrand A ε hcont hper ((2 : ℝ) • u (ν (ρ r)))).1)
      (integrable_const M)
      (fun r ↦ Filter.Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using
          abs_dilatedInterlayerIntegrand_le A ε hM ((2 : ℝ) • u (ν (ρ r))) z)
      hF_ae⟩
  simp_rw [dilatedInterlayerEnergy_eq_integral]
  exact hint_tendsto.const_mul (((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det|)

/-- Sequential weak lower semicontinuity of `dilatedTotalEnergy`. -/
theorem isWeakSeqLowerSemicontinuous_dilatedTotalEnergy (A : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (ε : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A Ψ₀) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : PeriodicVecH1 ↦ ((dilatedTotalEnergy A lam mu ε Ψ₀ u : ℝ) : EReal)) := by
  have hintra := isWeakSeqLowerSemicontinuous_latticeIntralayerEnergy A hmu hlam
  have hinter : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : PeriodicVecH1 ↦
        ((dilatedInterlayerEnergy A ε Ψ₀ ((2 : ℝ) • u) : ℝ) : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro uStar u hweak
    exact ((continuous_coe_real_ereal.tendsto _).comp
      (tendsto_dilatedInterlayerEnergy_of_weak_tendsto A ε hcont hper hweak)).liminf_eq.ge
  simpa only [dilatedTotalEnergy_def, EReal.coe_add] using hintra.add hinter

/-- Direct-method existence of a global minimizer $\mathbf{u}^* \in W^{1,2}_0(\Gamma)$ of
`dilatedTotalEnergy` for any continuous $A$-periodic stacking-fault potential $\Psi_0$. -/
theorem exists_dilatedBilayerMinimizer (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu ε : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (dilatedTotalEnergy A lam mu ε Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star := by
  let C : Set PeriodicVecH1 := PeriodicVecZeroMeanH1
  let φ : PeriodicVecH1 → EReal := fun u ↦ (dilatedTotalEnergy A lam mu ε Ψ₀ u : EReal)
  obtain ⟨c, hc, hcoerc_intra⟩ := exists_coercive_latticeIntralayerEnergy_any A hA lam mu hmu hlam
  let β : ℝ := -(((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| * sInf (Set.range Ψ₀))
  have hcoerc : TauCeti.IsNormCoerciveOn φ C := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (β := β) hc (by norm_num : (1 : ℝ) ≤ 2)
      fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
    have hi1 : c * ‖u‖ ^ 2 ≤ 2 * latticeIntralayerEnergy A lam mu u := hcoerc_intra hu
    have hi2 : -β ≤ dilatedInterlayerEnergy A ε Ψ₀ ((2 : ℝ) • u) := by
      simpa only [β, neg_neg] using
        dilatedInterlayerEnergy_ge_min A hA ε hε0 hε1 hε2 hcont hper ((2 : ℝ) • u)
    rw [Real.rpow_two, dilatedTotalEnergy_def]; linarith
  obtain ⟨u_star, hu_mem, hmin, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      ⟨0, PeriodicVecZeroMeanH1.zero_mem⟩
      (isClosed_periodicVecZeroMeanH1.isWeakSeqClosed_of_convex PeriodicVecZeroMeanH1.convex)
      ((isWeakSeqLowerSemicontinuous_dilatedTotalEnergy A hmu hlam ε hcont
        hper).isWeakSeqLowerSemicontinuousOn C)
      (Or.inr hcoerc)
  exact ⟨u_star, hu_mem, isMinOn_iff.mpr fun v hv ↦
    EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin v hv)⟩

/-- Direct-method existence of a global minimizer $\mathbf{u}^* \in W^{1,2}_0(\Gamma)$ of
`dilatedTotalEnergy` for any $C^2$ $A$-periodic stacking-fault potential $\Psi_0$. -/
theorem exists_dilatedBilayerMinimizer_of_contDiff (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu ε : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀) (hper : IsLatticePeriodic A Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (dilatedTotalEnergy A lam mu ε Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star :=
  exists_dilatedBilayerMinimizer A hA lam mu ε hmu hlam hε0 hε1 hε2 hΨ₀.continuous hper

/-- Inverse-dilation $W^{1,2}(\Gamma)$ Sobolev norm bound for any mean-zero periodic minimizer
$\mathbf{u}^* \in W^{1,2}_0(\Gamma)$ of `dilatedTotalEnergy`:
$\|\mathbf{u}^*\|_{1,2} \le \left|\frac{1 - (\varepsilon / 2)^2}{\varepsilon}\right|
\bigl(\frac{1}{\mu C_A^1} \int_\Gamma (\Psi_0 - \Psi_{\min})\bigr)^{1/2}$. -/
theorem dilatedBilayerMinimizer_norm_le (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu ε : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A Ψ₀)
    {u_star : PeriodicVecH1} (hu_mem : u_star ∈ PeriodicVecZeroMeanH1)
    (hu_min : IsMinOn (dilatedTotalEnergy A lam mu ε Ψ₀)
      (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star) :
    latticeH1Norm A u_star ≤
      |(1 - (ε / 2) ^ 2) / ε| *
        Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
          (|A.det| * ∫ z : UnitAddTorus (Fin 2),
            (torusPotential A Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  let c_min : ℝ := sInf (Set.range Ψ₀)
  let I_diff : ℝ := ∫ z : UnitAddTorus (Fin 2), (torusPotential A Ψ₀ z - c_min)
  have hint_pot : Integrable (torusPotential A Ψ₀) volume :=
    (continuous_torusPotential A hcont hper).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_diff_eq : I_diff = (∫ z : UnitAddTorus (Fin 2), torusPotential A Ψ₀ z) - c_min := by
    rw [show I_diff = ∫ z : UnitAddTorus (Fin 2), (torusPotential A Ψ₀ z - c_min) from rfl,
      integral_sub hint_pot (integrable_const c_min), integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have hI_diff_nonneg : 0 ≤ I_diff := integral_nonneg fun z ↦
    sub_nonneg.2 (sInf_range_le_torusPotential_any A hA hcont hper z)
  have henergy_le : dilatedTotalEnergy A lam mu ε Ψ₀ u_star ≤
      dilatedTotalEnergy A lam mu ε Ψ₀ 0 :=
    isMinOn_iff.mp hu_min 0 PeriodicVecZeroMeanH1.zero_mem
  have hinter_ge := dilatedInterlayerEnergy_ge_min A hA ε hε0 hε1 hε2 hcont hper ((2 : ℝ) • u_star)
  have hintra_le : 2 * latticeIntralayerEnergy A lam mu u_star ≤
      ((1 - (ε / 2) ^ 2) / ε) ^ 2 * |A.det| * I_diff := by
    rw [dilatedTotalEnergy_zero A lam mu ε Ψ₀, dilatedTotalEnergy_def] at henergy_le
    rw [hI_diff_eq]; linarith
  have hkp := lattice_korn_poincare_any A hA lam mu hmu hlam hu_mem
  have hmuC_pos : 0 < mu * kornPoincareConst A := mul_pos hmu (kornPoincareConst_pos A)
  let R : ℝ := (mu * kornPoincareConst A)⁻¹ * (|A.det| * I_diff)
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (inv_nonneg.2 hmuC_pos.le) (mul_nonneg (abs_nonneg _) hI_diff_nonneg)
  have hnorm_sq_le : latticeH1NormSq A u_star ≤
      (|(1 - (ε / 2) ^ 2) / ε| * Real.sqrt R) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hkp.trans hintra_le) (inv_nonneg.2 hmuC_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hmuC_pos.ne', one_mul] at h1
    refine h1.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hR_nonneg, sq_abs]; dsimp only [R]; ring
  rw [latticeH1Norm_def]
  exact (Real.sqrt_le_sqrt hnorm_sq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg R)))

/-- Combined existence and $O(|\varepsilon|^{-1})$ $W^{1,2}(\Gamma)$ norm bound for minimizers of
`dilatedTotalEnergy` with $C^2$ potential. -/
theorem exists_dilatedBilayerMinimizer_and_norm_le
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu ε : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀) (hper : IsLatticePeriodic A Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (dilatedTotalEnergy A lam mu ε Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star ∧
      latticeH1Norm A u_star ≤
        |(1 - (ε / 2) ^ 2) / ε| *
          Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
            (|A.det| * ∫ z : UnitAddTorus (Fin 2),
              (torusPotential A Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  obtain ⟨u_star, hu_mem, hu_min⟩ :=
    exists_dilatedBilayerMinimizer_of_contDiff A hA lam mu ε hmu hlam hε0 hε1 hε2 hΨ₀ hper
  exact ⟨u_star, hu_mem, hu_min, dilatedBilayerMinimizer_norm_le A hA lam mu ε hmu hlam
    hε0 hε1 hε2 hΨ₀.continuous hper hu_mem hu_min⟩

/-- Corollary without absolute values for physical positive dilation strain
$0 < \varepsilon < 2$. -/
theorem exists_dilatedBilayerMinimizer_and_norm_le_of_pos
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu ε : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (hε_pos : 0 < ε) (hε_lt : ε < 2)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀) (hper : IsLatticePeriodic A Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (dilatedTotalEnergy A lam mu ε Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star ∧
      latticeH1Norm A u_star ≤
        ((1 - (ε / 2) ^ 2) / ε) *
          Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
            (|A.det| * ∫ z : UnitAddTorus (Fin 2),
              (torusPotential A Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  have hscale_pos : 0 < (1 - (ε / 2) ^ 2) / ε := by
    refine div_pos ?_ hε_pos
    rw [show 1 - (ε / 2) ^ 2 = (1 - ε / 2) * (1 + ε / 2) by ring]
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨u_star, hu_mem, hu_min, hbound⟩ :=
    exists_dilatedBilayerMinimizer_and_norm_le A hA lam mu ε hmu hlam
      hε_pos.ne' (by linarith) (by linarith) hΨ₀ hper
  rw [abs_of_pos hscale_pos] at hbound
  exact ⟨u_star, hu_mem, hu_min, hbound⟩

end IsotropicRelaxation

/-! ### 3. Pure Shear Moiré Geometry & Trace-Free Strain -/

section PureShearGeometry

/-- Diagonal pure-shear deformation gradient $\mathrm{diag}(1 - \varepsilon / 2,\,
1 + \varepsilon / 2)$. -/
def pureShearDiag (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - ε / 2, 0; 0, 1 + ε / 2]

/-- Definitional unfolding of `pureShearDiag`. -/
theorem pureShearDiag_def (ε : ℝ) :
    pureShearDiag ε = !![1 - ε / 2, 0; 0, 1 + ε / 2] := by rfl

/-- Top-left entry of `pureShearDiag`. -/
@[simp] theorem pureShearDiag_apply_zero_zero (ε : ℝ) : pureShearDiag ε 0 0 = 1 - ε / 2 := by rfl

/-- Top-right entry of `pureShearDiag`. -/
@[simp] theorem pureShearDiag_apply_zero_one (ε : ℝ) : pureShearDiag ε 0 1 = 0 := by rfl

/-- Bottom-left entry of `pureShearDiag`. -/
@[simp] theorem pureShearDiag_apply_one_zero (ε : ℝ) : pureShearDiag ε 1 0 = 0 := by rfl

/-- Bottom-right entry of `pureShearDiag`. -/
@[simp] theorem pureShearDiag_apply_one_one (ε : ℝ) : pureShearDiag ε 1 1 = 1 + ε / 2 := by rfl

/-- Trace-free linear strain property
$\mathrm{tr}(\mathrm{pureShearDiag}(\varepsilon) - I) = 0$. -/
theorem trace_pureShearDiag_sub_one (ε : ℝ) :
    Matrix.trace (pureShearDiag ε - 1) = 0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, pureShearDiag_apply_zero_zero, pureShearDiag_apply_one_one]
  ring

/-- Determinant of `pureShearDiag ε` equals $1 - (\varepsilon / 2)^2$. -/
@[simp] theorem det_pureShearDiag (ε : ℝ) : (pureShearDiag ε).det = 1 - (ε / 2) ^ 2 := by
  rw [pureShearDiag_def, Matrix.det_fin_two_of]; ring

/-- Mirror reflection matrix $\mathrm{diag}(1, -1)$ across the horizontal axis. -/
def horizReflect2D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Definitional unfolding of `horizReflect2D`. -/
theorem horizReflect2D_def : horizReflect2D = !![1, 0; 0, -1] := by rfl

/-- Top-left entry of `horizReflect2D`. -/
@[simp] theorem horizReflect2D_apply_zero_zero : horizReflect2D 0 0 = 1 := by rfl

/-- Top-right entry of `horizReflect2D`. -/
@[simp] theorem horizReflect2D_apply_zero_one : horizReflect2D 0 1 = 0 := by rfl

/-- Bottom-left entry of `horizReflect2D`. -/
@[simp] theorem horizReflect2D_apply_one_zero : horizReflect2D 1 0 = 0 := by rfl

/-- Bottom-right entry of `horizReflect2D`. -/
@[simp] theorem horizReflect2D_apply_one_one : horizReflect2D 1 1 = -1 := by rfl

/-- Involution identity $\mathrm{diag}(1, -1)^2 = I$. -/
@[simp] theorem horizReflect2D_mul_self : horizReflect2D * horizReflect2D = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [horizReflect2D_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Orientation-reversing determinant $\det(\mathrm{diag}(1, -1)) = -1$. -/
@[simp] theorem det_horizReflect2D : horizReflect2D.det = -1 := by
  rw [horizReflect2D_def, Matrix.det_fin_two_of]; ring

/-- Action of `horizReflect2D` on a 2D vector negates the vertical coordinate. -/
theorem horizReflect2D_mulVec (v : Fin 2 → ℝ) : horizReflect2D.mulVec v = ![v 0, -v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Layer-1 fundamental matrix $A_1(\varepsilon) = \mathrm{diag}(1 - \varepsilon/2,
1 + \varepsilon/2) A$ under pure shear. -/
def pureShearLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pureShearDiag ε * A

/-- Definitional unfolding of `pureShearLayer1`. -/
theorem pureShearLayer1_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    pureShearLayer1 A ε = pureShearDiag ε * A := by rfl

/-- Layer-2 fundamental matrix $A_2(\varepsilon) = \mathrm{diag}(1 + \varepsilon/2,
1 - \varepsilon/2) A$ under pure shear. -/
def pureShearLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pureShearDiag (-ε) * A

/-- Definitional unfolding of `pureShearLayer2`. -/
theorem pureShearLayer2_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    pureShearLayer2 A ε = pureShearDiag (-ε) * A := by rfl

/-- Explicit diagonal-matrix representation of `pureShearLayer2 A ε`. -/
theorem pureShearLayer2_eq_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    pureShearLayer2 A ε = !![1 + ε / 2, 0; 0, 1 - ε / 2] * A := by
  rw [pureShearLayer2_def]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Determinant of `pureShearLayer1 A ε` equals $(1 - (\varepsilon / 2)^2) \det A$. -/
@[simp] theorem det_pureShearLayer1 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    (pureShearLayer1 A ε).det = (1 - (ε / 2) ^ 2) * A.det := by
  rw [pureShearLayer1_def, Matrix.det_mul, det_pureShearDiag]

/-- Determinant of `pureShearLayer2 A ε` equals $(1 - (\varepsilon / 2)^2) \det A$. -/
@[simp] theorem det_pureShearLayer2 (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    (pureShearLayer2 A ε).det = (1 - (ε / 2) ^ 2) * A.det := by
  rw [pureShearLayer2_def, Matrix.det_mul, det_pureShearDiag]; ring

private lemma inv_pureShearDiag {ε : ℝ} (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    (pureShearDiag ε)⁻¹ = !![(1 - ε / 2)⁻¹, 0; 0, (1 + ε / 2)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pureShearDiag_def, Matrix.mul_apply, Fin.sum_univ_two, hε1, hε2]

private lemma inv_pureShearDiag_neg {ε : ℝ} (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    (pureShearDiag (-ε))⁻¹ = !![(1 + ε / 2)⁻¹, 0; 0, (1 - ε / 2)⁻¹] := by
  have h1 : 1 - -ε / 2 = 1 + ε / 2 := by ring
  have h2 : 1 + -ε / 2 = 1 - ε / 2 := by ring
  rw [inv_pureShearDiag (h1 ▸ hε2) (h2 ▸ hε1), h1, h2]

private lemma inv_pureShearDiag_mul {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {δ : ℝ}
    (hδ1 : 1 - δ / 2 ≠ 0) (hδ2 : 1 + δ / 2 ≠ 0) :
    (pureShearDiag δ * A)⁻¹ = A⁻¹ * (pureShearDiag δ)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_assoc, ← mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    one_mul, Matrix.mul_nonsing_inv (pureShearDiag δ) (isUnit_iff_ne_zero.mpr ?_)]
  rw [det_pureShearDiag, show 1 - (δ / 2) ^ 2 = (1 - δ / 2) * (1 + δ / 2) by ring]
  exact mul_ne_zero hδ1 hδ2

/-- Difference of inverse purely sheared layer matrices:
$A_1(\varepsilon)^{-1} - A_2(\varepsilon)^{-1} =
\frac{\varepsilon}{1 - (\varepsilon / 2)^2} A^{-1} \mathrm{diag}(1, -1)$. -/
theorem pureShearLayer1_inv_sub_pureShearLayer2_inv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    (pureShearLayer1 A ε)⁻¹ - (pureShearLayer2 A ε)⁻¹ =
      (ε / (1 - (ε / 2) ^ 2)) • (A⁻¹ * horizReflect2D) := by
  have h1m : 1 - -ε / 2 ≠ 0 := by simpa [sub_neg_eq_add, neg_div] using hε2
  have h1p : 1 + -ε / 2 ≠ 0 := by simpa [neg_div, ← sub_eq_add_neg] using hε1
  have hprod : 1 - (ε / 2) ^ 2 = (1 - ε / 2) * (1 + ε / 2) := by ring
  have hsub1 : (1 - ε / 2)⁻¹ - (1 + ε / 2)⁻¹ = ε / ((1 - ε / 2) * (1 + ε / 2)) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hε1 hε2]; ring
  have hsub2 : (1 + ε / 2)⁻¹ - (1 - ε / 2)⁻¹ = -(ε / ((1 - ε / 2) * (1 + ε / 2))) := by linarith
  rw [pureShearLayer1_def, pureShearLayer2_def, inv_pureShearDiag_mul hA hε1 hε2,
    inv_pureShearDiag_mul hA h1m h1p, ← mul_sub, inv_pureShearDiag hε1 hε2,
    inv_pureShearDiag_neg hε1 hε2, ← Matrix.mul_smul, hprod]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [horizReflect2D_def, hsub1, hsub2]

/-- Moiré fundamental matrix for pure shear:
$A_{\mathcal{M}} = \frac{1 - (\varepsilon / 2)^2}{\varepsilon} \mathrm{diag}(1, -1) A$, obtained
from $A$ by horizontal mirror reflection and $O(\varepsilon^{-1})$ scaling. -/
theorem pureShearMoireMatrix_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    moireMatrix (pureShearLayer1 A ε) (pureShearLayer2 A ε) =
      ((1 - (ε / 2) ^ 2) / ε) • (horizReflect2D * A) := by
  obtain ⟨-, -, h12, -⟩ := strain_denoms_ne_zero hε1 hε2
  rw [moireMatrix_def, pureShearLayer1_inv_sub_pureShearLayer2_inv A hA ε hε1 hε2]
  refine Matrix.inv_eq_right_inv ?_
  have hscalar : (ε / (1 - (ε / 2) ^ 2)) * ((1 - (ε / 2) ^ 2) / ε) = 1 :=
    (div_mul_div_cancel₀ h12).trans (div_self hε0)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscalar, one_smul,
    mul_assoc A⁻¹ horizReflect2D (horizReflect2D * A),
    ← mul_assoc horizReflect2D horizReflect2D A, horizReflect2D_mul_self, one_mul,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]

/-- Linear disregistry $\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x})$ under pure shear. -/
theorem pureShearDisregistry12_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) (x : Fin 2 → ℝ) :
    disregistryLin12 (pureShearLayer1 A ε) (pureShearLayer2 A ε) x =
      ![(-ε / (1 - ε / 2)) * x 0, (ε / (1 + ε / 2)) * x 1] := by
  obtain ⟨h2m, h2p, -⟩ := strain_denoms_ne_zero hε1 hε2
  have hmat : 1 - pureShearDiag (-ε) * (pureShearDiag ε)⁻¹ =
      !![-ε / (1 - ε / 2), 0; 0, ε / (1 + ε / 2)] := by
    rw [inv_pureShearDiag hε1 hε2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pureShearDiag_def] <;> field_simp <;> ring
  rw [disregistryLin12_apply, pureShearLayer1_def, pureShearLayer2_def,
    inv_pureShearDiag_mul hA hε1 hε2, mul_assoc, ← mul_assoc A A⁻¹,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul, hmat]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Linear disregistry $\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x})$ under pure shear. -/
theorem pureShearDisregistry21_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (ε : ℝ) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) (x : Fin 2 → ℝ) :
    disregistryLin21 (pureShearLayer1 A ε) (pureShearLayer2 A ε) x =
      ![(ε / (1 + ε / 2)) * x 0, (-ε / (1 - ε / 2)) * x 1] := by
  obtain ⟨h2m, h2p, -⟩ := strain_denoms_ne_zero hε1 hε2
  have h1m : 1 - -ε / 2 ≠ 0 := by simpa [sub_neg_eq_add, neg_div] using hε2
  have h1p : 1 + -ε / 2 ≠ 0 := by simpa [neg_div, ← sub_eq_add_neg] using hε1
  have hmat : 1 - pureShearDiag ε * (pureShearDiag (-ε))⁻¹ =
      !![ε / (1 + ε / 2), 0; 0, -ε / (1 - ε / 2)] := by
    rw [inv_pureShearDiag_neg hε1 hε2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pureShearDiag_def] <;> field_simp <;> ring
  rw [disregistryLin21_apply, pureShearLayer1_def, pureShearLayer2_def,
    inv_pureShearDiag_mul hA h1m h1p, mul_assoc, ← mul_assoc A A⁻¹,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul, hmat]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end PureShearGeometry

/-! ### 4. Domain Wall Orientations & Width Ordering Across Twist, Dilation, and Pure Shear -/

section DomainWallComparison

/-- The three primitive graphene domain-wall tangent vectors in disregistry space connecting
nearest-neighbor AA lattice sites through `bernalSaddlePoint a₀ i`. -/
def bernalRefWallTangent (a₀ : ℝ) : Fin 3 → Fin 2 → ℝ
  | 0 => ![0, a₀]
  | 1 => ![Real.sqrt 3 / 2 * a₀, 1 / 2 * a₀]
  | 2 => ![Real.sqrt 3 / 2 * a₀, -(1 / 2) * a₀]

/-- Definitional unfolding of `bernalRefWallTangent` at `0`. -/
@[simp] theorem bernalRefWallTangent_zero (a₀ : ℝ) :
    bernalRefWallTangent a₀ 0 = ![0, a₀] := by rfl

/-- Definitional unfolding of `bernalRefWallTangent` at `1`. -/
@[simp] theorem bernalRefWallTangent_one (a₀ : ℝ) :
    bernalRefWallTangent a₀ 1 = ![Real.sqrt 3 / 2 * a₀, 1 / 2 * a₀] := by rfl

/-- Definitional unfolding of `bernalRefWallTangent` at `2`. -/
@[simp] theorem bernalRefWallTangent_two (a₀ : ℝ) :
    bernalRefWallTangent a₀ 2 = ![Real.sqrt 3 / 2 * a₀, -(1 / 2) * a₀] := by rfl

/-- Each saddle point `bernalSaddlePoint a₀ i` is the midpoint of `bernalRefWallTangent a₀ i`. -/
theorem half_smul_bernalRefWallTangent (a₀ : ℝ) (i : Fin 3) :
    (1 / 2 : ℝ) • bernalRefWallTangent a₀ i = bernalSaddlePoint a₀ i := by
  fin_cases i <;> ext k <;> fin_cases k <;> simp <;> ring

/-- Each primitive tangent `bernalRefWallTangent a₀ i` belongs to the graphene Bravais lattice
`latticeSubgroup (grapheneLatticeMatrix a₀)`. -/
theorem bernalRefWallTangent_mem_latticeSubgroup (a₀ : ℝ) (i : Fin 3) :
    bernalRefWallTangent a₀ i ∈ latticeSubgroup (grapheneLatticeMatrix a₀) := by
  fin_cases i
  · refine (mem_latticeSubgroup _ _).mpr ⟨![0, 1], ?_⟩
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine (mem_latticeSubgroup _ _).mpr ⟨![1, 1], ?_⟩
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · refine (mem_latticeSubgroup _ _).mpr ⟨![1, 0], ?_⟩
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Squared Euclidean length $\|\mathbf{t}_i\|^2 = a_0^2$ of each primitive domain-wall tangent. -/
theorem bernalRefWallTangent_norm_sq (a₀ : ℝ) (i : Fin 3) :
    dotProduct (bernalRefWallTangent a₀ i) (bernalRefWallTangent a₀ i) = a₀ ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, bernalRefWallTangent_zero,
      bernalRefWallTangent_one, bernalRefWallTangent_two, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · ring_nf; rw [hsq3]; ring
  · ring_nf; rw [hsq3]; ring

/-- Right-handed 2D normal vector $\mathbf{n}(\mathbf{t}) = J \mathbf{t} = (t_1, -t_0)$ to a
domain-wall tangent $\mathbf{t} \in \mathbb{R}^2$. -/
def wallNormal2D (t : Fin 2 → ℝ) : Fin 2 → ℝ := rotNegHalfPi.mulVec t

/-- Definitional unfolding of `wallNormal2D`. -/
theorem wallNormal2D_def (t : Fin 2 → ℝ) : wallNormal2D t = rotNegHalfPi.mulVec t := by rfl

/-- Explicit coordinate formula `wallNormal2D t = ![t 1, -t 0]`. -/
theorem wallNormal2D_eq (t : Fin 2 → ℝ) : wallNormal2D t = ![t 1, -t 0] := by
  ext k; fin_cases k <;> simp [wallNormal2D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Orthogonality $\mathbf{t} \cdot \mathbf{n}(\mathbf{t}) = 0$. -/
theorem dotProduct_wallNormal2D_self (t : Fin 2 → ℝ) :
    dotProduct t (wallNormal2D t) = 0 := by
  rw [wallNormal2D_eq]; simp [dotProduct, Fin.sum_univ_two]; ring

/-- Norm preservation $\|\mathbf{n}(\mathbf{t})\|^2 = \|\mathbf{t}\|^2$. -/
theorem wallNormal2D_norm_sq (t : Fin 2 → ℝ) :
    dotProduct (wallNormal2D t) (wallNormal2D t) = dotProduct t t := by
  rw [wallNormal2D_eq]; simp [dotProduct, Fin.sum_univ_two]; ring

private lemma dotProduct_bernalBurgersHalf_norm_sq (a₀ : ℝ) (i : Fin 3) :
    dotProduct (bernalBurgersHalf a₀ i) (bernalBurgersHalf a₀ i) = a₀ ^ 2 / 12 := by
  simpa only [dotProduct, sq] using bernalBurgersHalf_norm_sq a₀ i

private lemma sqrt_three_pows :
    Real.sqrt 3 ^ 2 = 3 ∧ Real.sqrt 3 ^ 4 = 9 ∧ Real.sqrt 3 ^ 6 = 27 := by
  have h2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨h2, ?_, ?_⟩
  · rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, h2]; norm_num
  · rw [show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring, h2]; norm_num

/-- **Twist domain walls are pure shear boundaries**: for all three wall orientations $i$,
$\Delta\mathbf{b}_i$ is orthogonal to the normal of the quarter-turned twist wall
$J \mathbf{t}_i$ ($\cos\alpha = 0$). -/
theorem twist_wall_pure_shear (a₀ : ℝ) (i : Fin 3) :
    dotProduct (bernalBurgersHalf a₀ i)
      (wallNormal2D (rotNegHalfPi.mulVec (bernalRefWallTangent a₀ i))) = 0 := by
  rw [wallNormal2D_def, Matrix.mulVec_mulVec, rotNegHalfPi_mul_self, Matrix.neg_mulVec,
    Matrix.one_mulVec]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, bernalBurgersHalf_zero,
      bernalBurgersHalf_one, bernalBurgersHalf_two, bernalRefWallTangent_zero,
      bernalRefWallTangent_one, bernalRefWallTangent_two, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
    ring

/-- **Isotropic dilation domain walls are pure tensile boundaries**: for all three wall
orientations $i$, $(\Delta\mathbf{b}_i \cdot \mathbf{n}(\mathbf{t}_i))^2 =
\|\Delta\mathbf{b}_i\|^2 \|\mathbf{n}(\mathbf{t}_i)\|^2$ ($\cos^2\alpha = 1$). -/
theorem dilation_wall_pure_tensile (a₀ : ℝ) (i : Fin 3) :
    (dotProduct (bernalBurgersHalf a₀ i) (wallNormal2D (bernalRefWallTangent a₀ i))) ^ 2 =
      dotProduct (bernalBurgersHalf a₀ i) (bernalBurgersHalf a₀ i) *
        dotProduct (wallNormal2D (bernalRefWallTangent a₀ i))
          (wallNormal2D (bernalRefWallTangent a₀ i)) := by
  obtain ⟨h2, h4, h6⟩ := sqrt_three_pows
  rw [dotProduct_bernalBurgersHalf_norm_sq, wallNormal2D_norm_sq, bernalRefWallTangent_norm_sq,
    wallNormal2D_eq]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, bernalBurgersHalf_zero,
      bernalBurgersHalf_one, bernalBurgersHalf_two, bernalRefWallTangent_zero,
      bernalRefWallTangent_one, bernalRefWallTangent_two, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  · ring_nf; rw [h2]; ring
  · ring_nf; simp only [h2, h4, h6]; ring
  · ring_nf; simp only [h2, h4, h6]; ring

/-- Normalized cosine-squared identity $\cos^2\alpha = 1$ for all three isotropic-dilation
domain walls when $a_0 \neq 0$. -/
theorem dilation_wall_cos_sq_eq_one {a₀ : ℝ} (ha : a₀ ≠ 0) (i : Fin 3) :
    (dotProduct (bernalBurgersHalf a₀ i) (wallNormal2D (bernalRefWallTangent a₀ i))) ^ 2 /
      (dotProduct (bernalBurgersHalf a₀ i) (bernalBurgersHalf a₀ i) *
        dotProduct (wallNormal2D (bernalRefWallTangent a₀ i))
          (wallNormal2D (bernalRefWallTangent a₀ i))) = 1 := by
  rw [dilation_wall_pure_tensile]
  refine div_self ?_
  rw [dotProduct_bernalBurgersHalf_norm_sq, wallNormal2D_norm_sq, bernalRefWallTangent_norm_sq]
  positivity

/-- Isotropic dilation's tensile domain walls are strictly thicker than twist's shear domain walls
whenever $\lambda + \mu > 0$, $\mu > 0$, $k_{\min} > 0$, and $\|\Delta\mathbf{b}\| > 0$. -/
theorem twist_wall_width_lt_dilation_wall_width {lam mu k_min normΔb : ℝ}
    (hbulk : 0 < lam + mu) (hmu : 0 < mu) (hk : 0 < k_min) (hb : 0 < normΔb) :
    domainWallShearWidth mu k_min normΔb < domainWallTensileWidth lam mu k_min normΔb :=
  domainWallShearWidth_lt_domainWallTensileWidth hbulk hmu.le hk hb

/-- Under pure shear, the reflected $i = 0$ domain-wall tangent is vertical
(`![0, -a₀]`, first coordinate $0$). -/
theorem pureShear_vertical_wall_fst_zero (a₀ : ℝ) :
    horizReflect2D.mulVec (bernalRefWallTangent a₀ 0) = ![0, -a₀] ∧
      horizReflect2D.mulVec (bernalRefWallTangent a₀ 0) 0 = 0 := by
  rw [horizReflect2D_mulVec, bernalRefWallTangent_zero]; exact ⟨rfl, rfl⟩

/-- **Pure shear vertical domain wall ($i = 0$) is a pure tensile boundary**: its normal
`![-a₀, 0]` is parallel to $\Delta\mathbf{b}_0$, giving $\cos^2\alpha = 1$. -/
theorem pureShear_vertical_wall_pure_tensile {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (dotProduct (bernalBurgersHalf a₀ 0)
        (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 0)))) ^ 2 /
      (dotProduct (bernalBurgersHalf a₀ 0) (bernalBurgersHalf a₀ 0) *
        dotProduct (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 0)))
          (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 0)))) = 1 := by
  obtain ⟨h2, _, _⟩ := sqrt_three_pows
  rw [dotProduct_bernalBurgersHalf_norm_sq, wallNormal2D_norm_sq, horizReflect2D_mulVec,
    wallNormal2D_eq, bernalRefWallTangent_zero, bernalBurgersHalf_zero]
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  have ha4 : a₀ ^ 4 ≠ 0 := pow_ne_zero 4 ha
  field_simp; ring_nf; rw [h2]; ring

/-- **Pure shear diagonal wall $i = 1$ is a mixed boundary at angle $\pi / 3$**: its normalized
squared inner product equals $1 / 4 = \cos^2(\pi / 3) \neq 0$. -/
theorem pureShear_diag1_wall_cos_sq {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (dotProduct (bernalBurgersHalf a₀ 1)
        (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 1)))) ^ 2 /
      (dotProduct (bernalBurgersHalf a₀ 1) (bernalBurgersHalf a₀ 1) *
        dotProduct (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 1)))
          (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 1)))) =
      Real.cos (Real.pi / 3) ^ 2 ∧
    Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
  obtain ⟨h2, h4, h6⟩ := sqrt_three_pows
  have hcos : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by rw [Real.cos_pi_div_three]; norm_num
  refine ⟨?_, hcos⟩
  rw [hcos, dotProduct_bernalBurgersHalf_norm_sq, wallNormal2D_norm_sq, horizReflect2D_mulVec,
    wallNormal2D_eq, bernalRefWallTangent_one, bernalBurgersHalf_one]
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  have hnum : ((Real.sqrt 3 / 6 * a₀ * (-1 / 2) * -(1 / 2 * a₀) +
      Real.sqrt 3 / 6 * a₀ * (Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2 * a₀))) ^ 2 =
      a₀ ^ 4 / 48 := by ring_nf; simp only [h2, h4, h6]; ring
  have hden : a₀ ^ 2 / 12 * ((Real.sqrt 3 / 2 * a₀) * (Real.sqrt 3 / 2 * a₀) +
      -(1 / 2 * a₀) * -(1 / 2 * a₀)) = a₀ ^ 4 / 12 := by ring_nf; rw [h2]; ring
  have ha4 : a₀ ^ 4 ≠ 0 := pow_ne_zero 4 ha
  rw [hnum, hden]; field_simp; ring

/-- **Pure shear diagonal wall $i = 2$ is a mixed boundary at angle $\pi / 3$**: its normalized
squared inner product equals $1 / 4 = \cos^2(\pi / 3) \neq 0$. -/
theorem pureShear_diag2_wall_cos_sq {a₀ : ℝ} (ha : a₀ ≠ 0) :
    (dotProduct (bernalBurgersHalf a₀ 2)
        (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 2)))) ^ 2 /
      (dotProduct (bernalBurgersHalf a₀ 2) (bernalBurgersHalf a₀ 2) *
        dotProduct (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 2)))
          (wallNormal2D (horizReflect2D.mulVec (bernalRefWallTangent a₀ 2)))) =
      Real.cos (Real.pi / 3) ^ 2 ∧
    Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by
  obtain ⟨h2, h4, h6⟩ := sqrt_three_pows
  have hcos : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by rw [Real.cos_pi_div_three]; norm_num
  refine ⟨?_, hcos⟩
  rw [hcos, dotProduct_bernalBurgersHalf_norm_sq, wallNormal2D_norm_sq, horizReflect2D_mulVec,
    wallNormal2D_eq, bernalRefWallTangent_two, bernalBurgersHalf_two]
  simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  have hnum : ((Real.sqrt 3 / 6 * a₀ * (-1 / 2) * -(-(1 / 2) * a₀) +
      Real.sqrt 3 / 6 * a₀ * (-Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2 * a₀))) ^ 2 =
      a₀ ^ 4 / 48 := by ring_nf; simp only [h2, h4, h6]; ring
  have hden : a₀ ^ 2 / 12 * ((Real.sqrt 3 / 2 * a₀) * (Real.sqrt 3 / 2 * a₀) +
      -(-(1 / 2) * a₀) * -(-(1 / 2) * a₀)) = a₀ ^ 4 / 12 := by ring_nf; rw [h2]; ring
  have ha4 : a₀ ^ 4 ≠ 0 := pow_ne_zero 4 ha
  rw [hnum, hden]; field_simp; ring

/-- **Strict domain-wall width hierarchy** $l_\perp < l_{\pi / 3} < l_\parallel$: the oblique
pure-shear mixed walls are strictly thicker than twist's pure-shear walls and strictly thinner
than pure-shear's vertical (and dilation's) tensile walls. -/
theorem pureShear_diag_width_strict_between {lam mu k_min normΔb : ℝ}
    (hbulk : 0 < lam + mu) (hmu : 0 < mu) (hk : 0 < k_min) (hb : 0 < normΔb) :
    domainWallShearWidth mu k_min normΔb <
      domainWallWidth lam mu k_min (Real.pi / 3) normΔb ∧
    domainWallWidth lam mu k_min (Real.pi / 3) normΔb <
      domainWallTensileWidth lam mu k_min normΔb := by
  have hcos : Real.cos (Real.pi / 3) ^ 2 = 1 / 4 := by rw [Real.cos_pi_div_three]; norm_num
  rw [domainWallShearWidth_def, domainWallWidth_def, domainWallTensileWidth_def, hcos]
  refine ⟨mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) hb,
    mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) hb⟩
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)

end DomainWallComparison

/-! ### 5. Vortex (`RGBRGB`) vs. Anti-Vortex (`RBGRBG`) Cyclic Topology Around AA Nodes -/

section VortexAntiVortexTopology

/-- Six directed half-wall rays around an AA stacking node ordered clockwise in disregistry
space. -/
def aaHalfWallRay (a₀ : ℝ) : Fin 6 → Fin 2 → ℝ
  | 0 => ![0, a₀]
  | 1 => ![Real.sqrt 3 / 2 * a₀, 1 / 2 * a₀]
  | 2 => ![Real.sqrt 3 / 2 * a₀, -(1 / 2) * a₀]
  | 3 => ![0, -a₀]
  | 4 => ![-(Real.sqrt 3 / 2) * a₀, -(1 / 2) * a₀]
  | 5 => ![-(Real.sqrt 3 / 2) * a₀, 1 / 2 * a₀]

/-- Assignment of each AA half-wall ray to its Bernal interlayer-translation family
`bernalBurgersHalf a₀ i` (`0, 1, 2` corresponding to the three orientations `R, G, B`). -/
def aaRayFamily : Fin 6 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2

/-- Opposite rays across an AA node belong to the same domain-wall line and share the same Bernal
Burgers-vector family. -/
@[simp] theorem aaRayFamily_add_three (k : Fin 6) : aaRayFamily (k + 3) = aaRayFamily k := by
  fin_cases k <;> rfl

/-- In disregistry space, every AA half-wall ray `aaHalfWallRay a₀ k` is orthogonal to its
assigned Bernal half-Burgers vector `bernalBurgersHalf a₀ (aaRayFamily k)`. -/
theorem aaHalfWallRay_orthog_bernalBurgersHalf (a₀ : ℝ) (k : Fin 6) :
    dotProduct (aaHalfWallRay a₀ k) (bernalBurgersHalf a₀ (aaRayFamily k)) = 0 := by
  fin_cases k
  · simp [aaHalfWallRay, aaRayFamily, dotProduct, Fin.sum_univ_two]
  · simp only [aaHalfWallRay, aaRayFamily, bernalBurgersHalf_one, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  · change dotProduct (aaHalfWallRay a₀ 2) (bernalBurgersHalf a₀ 2) = 0
    simp only [aaHalfWallRay, bernalBurgersHalf_two, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  · change dotProduct (aaHalfWallRay a₀ 3) (bernalBurgersHalf a₀ 0) = 0
    simp [aaHalfWallRay, dotProduct, Fin.sum_univ_two]
  · change dotProduct (aaHalfWallRay a₀ 4) (bernalBurgersHalf a₀ 1) = 0
    simp only [aaHalfWallRay, bernalBurgersHalf_one, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring
  · change dotProduct (aaHalfWallRay a₀ 5) (bernalBurgersHalf a₀ 2) = 0
    simp only [aaHalfWallRay, bernalBurgersHalf_two, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring

/-- Clockwise 2D wedge product $u_1 v_0 - u_0 v_1 = -\det[\mathbf{u}, \mathbf{v}]$, strictly
positive when $\mathbf{v}$ lies within $(0, \pi)$ clockwise from $\mathbf{u}$. -/
def clockwiseWedge2D (u v : Fin 2 → ℝ) : ℝ := u 1 * v 0 - u 0 * v 1

/-- Definitional unfolding of `clockwiseWedge2D`. -/
theorem clockwiseWedge2D_def (u v : Fin 2 → ℝ) :
    clockwiseWedge2D u v = u 1 * v 0 - u 0 * v 1 := by rfl

/-- Antisymmetry of `clockwiseWedge2D`. -/
theorem clockwiseWedge2D_swap (u v : Fin 2 → ℝ) :
    clockwiseWedge2D v u = -clockwiseWedge2D u v := by
  rw [clockwiseWedge2D_def, clockwiseWedge2D_def]; ring

/-- Determinant covariance of `clockwiseWedge2D`:
$\mathrm{wedge}(M\mathbf{u}, M\mathbf{v}) = (\det M)\,\mathrm{wedge}(\mathbf{u}, \mathbf{v})$. -/
theorem clockwiseWedge2D_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    clockwiseWedge2D (M.mulVec u) (M.mulVec v) = M.det * clockwiseWedge2D u v := by
  rw [Matrix.det_fin_two, clockwiseWedge2D_def, clockwiseWedge2D_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Every consecutive pair `(aaHalfWallRay a₀ k, aaHalfWallRay a₀ (k + 1))` in `Fin 6` has
positive clockwise wedge $\frac{\sqrt{3}}{2} a_0^2$. -/
theorem clockwiseWedge2D_aaHalfWallRay_succ (a₀ : ℝ) (k : Fin 6) :
    clockwiseWedge2D (aaHalfWallRay a₀ k) (aaHalfWallRay a₀ (k + 1)) =
      Real.sqrt 3 / 2 * a₀ ^ 2 := by
  fin_cases k <;> (simp [aaHalfWallRay, clockwiseWedge2D_def]; ring)

/-- For $a_0 \neq 0$, the six reference rays `aaHalfWallRay a₀` are strictly clockwise around the
AA node. -/
theorem clockwiseWedge2D_aaHalfWallRay_succ_pos {a₀ : ℝ} (ha : a₀ ≠ 0) (k : Fin 6) :
    0 < clockwiseWedge2D (aaHalfWallRay a₀ k) (aaHalfWallRay a₀ (k + 1)) := by
  rw [clockwiseWedge2D_aaHalfWallRay_succ]; positivity

/-- Reversed cyclic index map `![0, 5, 4, 3, 2, 1]` restoring clockwise traversal under an
orientation-reversing moiré map. -/
def antiVortexOrder : Fin 6 → Fin 6 := ![0, 5, 4, 3, 2, 1]

/-- Bijectivity of `antiVortexOrder`. -/
theorem bijective_antiVortexOrder : Function.Bijective antiVortexOrder :=
  (show Function.Involutive antiVortexOrder from fun k ↦ by fin_cases k <;> rfl).bijective

private lemma clockwiseWedge2D_aaHalfWallRay_antiVortexOrder_succ (a₀ : ℝ) (k : Fin 6) :
    clockwiseWedge2D (aaHalfWallRay a₀ (antiVortexOrder k))
      (aaHalfWallRay a₀ (antiVortexOrder (k + 1))) = -(Real.sqrt 3 / 2 * a₀ ^ 2) := by
  have hstep : antiVortexOrder k = antiVortexOrder (k + 1) + 1 := by fin_cases k <;> rfl
  rw [hstep, clockwiseWedge2D_swap, clockwiseWedge2D_aaHalfWallRay_succ]

/-- Vortex clockwise Bernal domain-wall family cycle `[0, 1, 2, 0, 1, 2]` (`RGBRGB`). -/
theorem vortex_family_cycle_eq :
    List.ofFn aaRayFamily = [(0 : Fin 3), 1, 2, 0, 1, 2] := by rfl

/-- Anti-vortex clockwise Bernal domain-wall family cycle `[0, 2, 1, 0, 2, 1]` (`RBGRBG`). -/
theorem antiVortex_family_cycle_eq :
    List.ofFn (fun k : Fin 6 ↦ aaRayFamily (antiVortexOrder k)) =
      [(0 : Fin 3), 2, 1, 0, 2, 1] := by rfl

/-- Distinctness of the vortex (`RGBRGB`) and anti-vortex (`RBGRBG`) clockwise cycles. -/
theorem vortex_family_cycle_ne_antiVortex_family_cycle :
    List.ofFn aaRayFamily ≠ List.ofFn (fun k : Fin 6 ↦ aaRayFamily (antiVortexOrder k)) := by
  decide

/-- Strictly positive determinant of the twist moiré-to-reference transition matrix
$A_{\mathcal{M}}(\theta) A^{-1} = (2\sin(\theta/2))^{-1} J$. -/
theorem det_twistedMoireTransition_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) :
    0 < (moireMatrix (twistedLayer1 A θ) (twistedLayer2 A θ) * A⁻¹).det := by
  rw [twistedMoireMatrix_eq A hA θ hsin, twistedRefMatrix_def, Matrix.smul_mul, mul_assoc,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), mul_one, Matrix.det_smul,
    Fintype.card_fin, rotNegHalfPi_def, det_rot2D, mul_one]
  exact sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hsin))

/-- **Twist AA nodes are vortices (`RGBRGB`)**: the real-space rays mapped by
$A_{\mathcal{M}}(\theta) A^{-1}$ traverse strictly clockwise in the `[0, 1, 2, 0, 1, 2]` order. -/
theorem twist_aaRays_clockwise_vortex {a₀ θ : ℝ} (ha : a₀ ≠ 0)
    (hsin : Real.sin (θ / 2) ≠ 0) :
    let A := grapheneLatticeMatrix a₀
    let M := moireMatrix (twistedLayer1 A θ) (twistedLayer2 A θ) * A⁻¹
    (∀ k : Fin 6, 0 < clockwiseWedge2D (M.mulVec (aaHalfWallRay a₀ k))
      (M.mulVec (aaHalfWallRay a₀ (k + 1)))) ∧
    List.ofFn aaRayFamily = [(0 : Fin 3), 1, 2, 0, 1, 2] := by
  refine ⟨fun k ↦ ?_, by rfl⟩
  rw [clockwiseWedge2D_mulVec]
  exact mul_pos (det_twistedMoireTransition_pos _ (det_grapheneLatticeMatrix_ne_zero ha) hsin)
    (clockwiseWedge2D_aaHalfWallRay_succ_pos ha k)

/-- Strictly positive determinant of the isotropic-dilation moiré-to-reference transition matrix
$\mathcal{A}_{\mathcal{M}}(\varepsilon) A^{-1} = \frac{1 - (\varepsilon/2)^2}{\varepsilon} I$. -/
theorem det_dilatedMoireTransition_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    0 < (moireMatrix (dilatedLayer1 A ε) (dilatedLayer2 A ε) * A⁻¹).det := by
  obtain ⟨-, -, h12, -⟩ := strain_denoms_ne_zero hε1 hε2
  rw [dilatedMoireMatrix_eq A hA ε hε0 hε1 hε2, Matrix.smul_mul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one]
  exact sq_pos_of_ne_zero (div_ne_zero h12 hε0)

/-- **Isotropic dilation AA nodes are vortices (`RGBRGB`)**: the real-space rays mapped by
$\mathcal{A}_{\mathcal{M}}(\varepsilon) A^{-1}$ traverse strictly clockwise in the
`[0, 1, 2, 0, 1, 2]` order. -/
theorem dilation_aaRays_clockwise_vortex {a₀ ε : ℝ} (ha : a₀ ≠ 0)
    (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    let A := grapheneLatticeMatrix a₀
    let M := moireMatrix (dilatedLayer1 A ε) (dilatedLayer2 A ε) * A⁻¹
    (∀ k : Fin 6, 0 < clockwiseWedge2D (M.mulVec (aaHalfWallRay a₀ k))
      (M.mulVec (aaHalfWallRay a₀ (k + 1)))) ∧
    List.ofFn aaRayFamily = [(0 : Fin 3), 1, 2, 0, 1, 2] := by
  refine ⟨fun k ↦ ?_, by rfl⟩
  rw [clockwiseWedge2D_mulVec]
  exact mul_pos
    (det_dilatedMoireTransition_pos _ (det_grapheneLatticeMatrix_ne_zero ha) hε0 hε1 hε2)
    (clockwiseWedge2D_aaHalfWallRay_succ_pos ha k)

/-- Strictly negative determinant of the pure-shear moiré-to-reference transition matrix
$A_{\mathcal{M}}(\varepsilon) A^{-1} = \frac{1 - (\varepsilon/2)^2}{\varepsilon}
\mathrm{diag}(1, -1)$. -/
theorem det_pureShearMoireTransition_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    (moireMatrix (pureShearLayer1 A ε) (pureShearLayer2 A ε) * A⁻¹).det =
      -(((1 - (ε / 2) ^ 2) / ε) ^ 2) ∧
    (moireMatrix (pureShearLayer1 A ε) (pureShearLayer2 A ε) * A⁻¹).det < 0 := by
  obtain ⟨-, -, h12, -⟩ := strain_denoms_ne_zero hε1 hε2
  have hdet : (moireMatrix (pureShearLayer1 A ε) (pureShearLayer2 A ε) * A⁻¹).det =
      -(((1 - (ε / 2) ^ 2) / ε) ^ 2) := by
    rw [pureShearMoireMatrix_eq A hA ε hε0 hε1 hε2, Matrix.smul_mul, mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), mul_one, Matrix.det_smul,
      Fintype.card_fin, det_horizReflect2D, mul_neg_one]
  exact ⟨hdet, hdet ▸ neg_lt_zero.mpr (sq_pos_of_ne_zero (div_ne_zero h12 hε0))⟩

/-- **Pure shear AA nodes are anti-vortices (`RBGRBG`)**: because
$\det(A_{\mathcal{M}}(\varepsilon) A^{-1}) < 0$, reindexing by `antiVortexOrder` makes the six
mapped real-space rays strictly clockwise with Bernal family sequence `[0, 2, 1, 0, 2, 1]`. -/
theorem pureShear_aaRays_clockwise_antiVortex {a₀ ε : ℝ} (ha : a₀ ≠ 0)
    (hε0 : ε ≠ 0) (hε1 : 1 - ε / 2 ≠ 0) (hε2 : 1 + ε / 2 ≠ 0) :
    let A := grapheneLatticeMatrix a₀
    let M := moireMatrix (pureShearLayer1 A ε) (pureShearLayer2 A ε) * A⁻¹
    (∀ k : Fin 6, 0 < clockwiseWedge2D (M.mulVec (aaHalfWallRay a₀ (antiVortexOrder k)))
      (M.mulVec (aaHalfWallRay a₀ (antiVortexOrder (k + 1))))) ∧
    List.ofFn (fun k : Fin 6 ↦ aaRayFamily (antiVortexOrder k)) =
      [(0 : Fin 3), 2, 1, 0, 2, 1] := by
  refine ⟨fun k ↦ ?_, by rfl⟩
  rw [clockwiseWedge2D_mulVec, clockwiseWedge2D_aaHalfWallRay_antiVortexOrder_succ]
  have hneg := (det_pureShearMoireTransition_neg _
    (det_grapheneLatticeMatrix_ne_zero ha) hε0 hε1 hε2).2
  have hpos : 0 < Real.sqrt 3 / 2 * a₀ ^ 2 := by positivity
  nlinarith

end VortexAntiVortexTopology

end Papers.arxiv_2211_12274

end
