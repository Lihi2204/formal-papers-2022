module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Alessandro Coclite, Giuseppe
   Fanizza, Tiziano Politi, "Bond-based peridynamics, a survey prospecting nonlocal theories of
   fluid-dynamics", arXiv:2207.06194, https://arxiv.org/abs/2207.06194. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  Title: "Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics"
  Source: arXiv:2207.06194 (v2), https://arxiv.org/abs/2207.06194
  Copyright © 2022 Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi
  License: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties (CC BY 4.0, Section 5).
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2207_06194.Defs

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Hyperelastic Peridynamic Models, Calibration, and Micro-Moduli

This module establishes the constitutive, variational, and geometric properties of the bond-based
peridynamic models surveyed on Euclidean space `EuclideanSpace ℝ (Fin n)`: potential-to-force
gradients and invariance laws for all surveyed models; three-dimensional Silling–Askari
bulk-modulus calibration ($c = 18k/(\pi\delta^4)$); micro-modulus symmetry, boundary behavior,
and Dirac-delta approximate identity; and finite initial elastic energy of
`singularPowerPotential` for Lipschitz displacements on bounded measurable domains.

## Main declarations

* Constitutive gradients & symmetries:
  `Papers.arxiv_2207_06194.hasGradientAt_antiPlaneShearPotential`,
  `Papers.arxiv_2207_06194.isHyperelasticWith_quarticBondKernel`,
  `Papers.arxiv_2207_06194.hasGradientAt_pmbUnbrokenPotential`,
  `Papers.arxiv_2207_06194.antitone_pmbDamage`,
  `Papers.arxiv_2207_06194.blatzKoPotential`,
  `Papers.arxiv_2207_06194.hasGradientAt_blatzKoPotential`,
  `Papers.arxiv_2207_06194.vanDerWaalsNanofiberPotential`,
  `Papers.arxiv_2207_06194.hasGradientAt_vanDerWaalsNanofiberPotential`,
  `Papers.arxiv_2207_06194.hasGradientAt_constructiveRodPotential`,
  `Papers.arxiv_2207_06194.oddPowerKernel1D_neg_neg`,
  `Papers.arxiv_2207_06194.hasGradientAt_singularPowerPotential`.
* 3D Silling–Askari calibration: `Papers.arxiv_2207_06194.integral_norm_closedBall_3D`,
  `Papers.arxiv_2207_06194.strainEnergyDensity_pmb_isotropicExpansion_3D`,
  `Papers.arxiv_2207_06194.pmbMicroModulusConst_calibration_iff_3D`.
* Micro-moduli & approximate identity: `Papers.arxiv_2207_06194.normalizedModulus`,
  `Papers.arxiv_2207_06194.integral_normalizedModulus`,
  `Papers.arxiv_2207_06194.tendsto_integral_normalizedModulus_mul`,
  `Papers.arxiv_2207_06194.tendsto_integral_normalizedCylindricalModulus_mul`,
  `Papers.arxiv_2207_06194.tendsto_integral_normalizedTriangularModulus_mul`,
  `Papers.arxiv_2207_06194.tendsto_integral_normalizedNormalModulus_mul`,
  `Papers.arxiv_2207_06194.tendsto_integral_normalizedQuarticModulus_mul`.
* Singular power-law initial energy:
  `Papers.arxiv_2207_06194.integrableOn_singularPowerPotential_prod`.

## Source correspondence

* `sec:PD models` and `table:list` — `mod1`, `pot2`/`mod2`, `mod3`/`brittle`, `nanoplane`,
  `nanofibre`, `mod4`, `mod5`, `pot6`/`mod6`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2207_06194

/-! ### 1. Hyperelastic Potential Gradients and Symmetry Properties of Constitutive Models -/

section GradientHelpers

private lemma hasGradientAt_const_real {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const c x
private lemma hasGradientAt_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt
private lemma hasGradientAt_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf.hasFDerivAt.sub hg.hasFDerivAt
private lemma hasGradientAt_const_mul {n : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' x : EuclideanSpace ℝ (Fin n)} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c
private lemma hasGradientAt_comp_hasDerivAt {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℝ → ℝ} {g' x : EuclideanSpace ℝ (Fin n)} {φ' : ℝ}
    (hg : HasGradientAt g g' x) (hφ : HasDerivAt φ φ' (g x)) :
    HasGradientAt (fun y ↦ φ (g y)) (φ' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hφ.comp_hasFDerivAt x hg.hasFDerivAt).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]
private lemma hasGradientAt_norm_sq_add {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ ‖ξ + y‖ ^ 2) ((2 : ℝ) • (ξ + η)) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasStrictFDerivAt_norm_sq (ξ + η)).hasFDerivAt.comp η
    ((hasFDerivAt_id η).const_add ξ)).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]
private lemma hasGradientAt_norm_add {n : ℕ} {ξ η : EuclideanSpace ℝ (Fin n)} (h : ξ + η ≠ 0) :
    HasGradientAt (fun y ↦ ‖ξ + y‖) (deformedBondDir ξ η) η := by
  have hpos : 0 < ‖ξ + η‖ := norm_pos_iff.mpr h
  have hgrad := hasGradientAt_comp_hasDerivAt (hasGradientAt_norm_sq_add ξ η)
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne'))
  have hcongr : (fun y ↦ Real.sqrt (‖ξ + y‖ ^ 2)) = (fun y ↦ ‖ξ + y‖) := by
    ext y; exact Real.sqrt_sq (norm_nonneg _)
  rw [hcongr, Real.sqrt_sq hpos.le, smul_smul] at hgrad
  have hmul : 1 / (2 * ‖ξ + η‖) * 2 = ‖ξ + η‖⁻¹ := by field_simp [hpos.ne']
  rw [hmul, ← deformedBondDir_def] at hgrad; exact hgrad
private lemma hasGradientAt_norm_rpow_add {n : ℕ} (ξ η : EuclideanSpace ℝ (Fin n))
    {p : ℝ} (hp : 1 < p) :
    HasGradientAt (fun y ↦ ‖ξ + y‖ ^ p) ((p * ‖ξ + η‖ ^ (p - 2)) • (ξ + η)) η := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_norm_rpow (ξ + η) hp).comp η
    ((hasFDerivAt_id η).const_add ξ)).congr_fderiv ?_
  ext v; simp [InnerProductSpace.toDual_apply_apply]

end GradientHelpers

/-- At any non-collapsed deformed bond ($\xi + \eta \neq 0$), the gradient of
`antiPlaneShearPotential c ξ` with respect to $\eta$ is `antiPlaneUnbrokenKernel c ξ η`. -/
theorem hasGradientAt_antiPlaneShearPotential {n : ℕ} (c : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (h : ξ + η ≠ 0) :
    HasGradientAt (antiPlaneShearPotential c ξ) (antiPlaneUnbrokenKernel c ξ η) η := by
  have hg : HasGradientAt (fun y ↦ ‖ξ + y‖ - ‖ξ‖) (deformedBondDir ξ η) η := by
    simpa only [sub_zero] using
      hasGradientAt_sub (hasGradientAt_norm_add h) (hasGradientAt_const_real ‖ξ‖ η)
  have hφ : HasDerivAt (fun t : ℝ ↦ (c / 2) * t ^ 2)
      ((c / 2) * ((2 : ℕ) * (‖ξ + η‖ - ‖ξ‖) ^ 1)) (‖ξ + η‖ - ‖ξ‖) := by
    simpa using ((hasDerivAt_pow 2 (‖ξ + η‖ - ‖ξ‖)).const_mul (c / 2))
  have hcomp := hasGradientAt_comp_hasDerivAt hg hφ
  have hfun : (fun y ↦ (c / 2) * (‖ξ + y‖ - ‖ξ‖) ^ 2) = antiPlaneShearPotential c ξ := by
    ext y; exact (antiPlaneShearPotential_def c ξ y).symm
  rw [hfun] at hcomp; rw [antiPlaneUnbrokenKernel_def]; convert hcomp using 2; push_cast; ring

/-- Action-reaction antisymmetry (`IsActioReactio`) of `antiPlaneUnbrokenKernel c`. -/
theorem isActioReactio_antiPlaneUnbrokenKernel {n : ℕ} (c : ℝ) :
    IsActioReactio (antiPlaneUnbrokenKernel c (n := n)) := by
  rw [isActioReactio_iff]; exact antiPlaneUnbrokenKernel_neg_neg c

/-- Collinearity (`IsCollinearWithDeformedBond`) of `antiPlaneUnbrokenKernel c` with the deformed
bond vector. -/
theorem isCollinearWithDeformedBond_antiPlaneUnbrokenKernel {n : ℕ} (c : ℝ) :
    IsCollinearWithDeformedBond (antiPlaneUnbrokenKernel c (n := n)) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ c * (‖ξ + η‖ - ‖ξ‖) * ‖ξ + η‖⁻¹, fun ξ η ↦ ?_⟩
  rw [antiPlaneUnbrokenKernel_def, deformedBondDir_def, smul_smul]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `antiPlaneUnbrokenKernel c`. -/
theorem isIsotropicKernel_antiPlaneUnbrokenKernel {n : ℕ} (c : ℝ) :
    IsIsotropicKernel (antiPlaneUnbrokenKernel c (n := n)) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [antiPlaneUnbrokenKernel_def, antiPlaneUnbrokenKernel_def, map_deformedBondDir,
    ← map_add, Q.norm_map, Q.norm_map, map_smul]

/-- Action-reaction antisymmetry (`IsActioReactio`) of `antiPlaneShearKernel c uStar δ`. -/
theorem isActioReactio_antiPlaneShearKernel {n : ℕ} (c uStar δ : ℝ) :
    IsActioReactio (antiPlaneShearKernel c uStar δ (n := n)) := by
  rw [isActioReactio_iff]; intro ξ η
  rw [antiPlaneShearKernel_def, antiPlaneShearKernel_def,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg,
    deformedBondDir_neg_neg]
  split_ifs <;> simp

/-- Collinearity (`IsCollinearWithDeformedBond`) of `antiPlaneShearKernel c uStar δ` with the
deformed bond vector. -/
theorem isCollinearWithDeformedBond_antiPlaneShearKernel {n : ℕ} (c uStar δ : ℝ) :
    IsCollinearWithDeformedBond (antiPlaneShearKernel c uStar δ (n := n)) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ if ‖ξ + η‖ - ‖ξ‖ ≤ uStar ∧ ‖ξ‖ ≤ δ then
      c * (‖ξ + η‖ - ‖ξ‖) * ‖ξ + η‖⁻¹ else 0, fun ξ η ↦ ?_⟩
  rw [antiPlaneShearKernel_def, deformedBondDir_def]; dsimp only; split_ifs with h
  · rw [smul_smul, smul_smul, mul_assoc]
  · rw [zero_smul]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `antiPlaneShearKernel c uStar δ`. -/
theorem isIsotropicKernel_antiPlaneShearKernel {n : ℕ} (c uStar δ : ℝ) :
    IsIsotropicKernel (antiPlaneShearKernel c uStar δ (n := n)) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [antiPlaneShearKernel_def, antiPlaneShearKernel_def, map_deformedBondDir,
    ← map_add, Q.norm_map, Q.norm_map]
  split_ifs
  · rw [map_smul, map_smul]
  · simp

/-- Outside the horizon ($\|\xi\| > \delta$), `antiPlaneShearKernel c uStar δ ξ η` vanishes. -/
theorem antiPlaneShearKernel_eq_zero_of_gt {n : ℕ} (c uStar δ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hδ : δ < ‖ξ‖) (η : EuclideanSpace ℝ (Fin n)) :
    antiPlaneShearKernel c uStar δ ξ η = 0 :=
  antiPlaneShearKernel_of_not_le c uStar δ (fun h ↦ not_le_of_gt hδ h.2)

/-- Globally for all $(\xi, \eta)$ (including collapsed bonds $\xi + \eta = 0$), the cubic pairwise
force `quarticBondKernel (fun r ↦ 4 * α r)` is hyperelastic with potential
`quarticBondPotential α`. -/
theorem isHyperelasticWith_quarticBondKernel {n : ℕ} (α : ℝ → ℝ) :
    IsHyperelasticWith (quarticBondKernel (fun r ↦ 4 * α r) (n := n))
      (quarticBondPotential α) := by
  rw [isHyperelasticWith_iff]; intro ξ η
  have hg : HasGradientAt (fun y ↦ ‖ξ + y‖ ^ 2 - ‖ξ‖ ^ 2) ((2 : ℝ) • (ξ + η)) η := by
    simpa only [sub_zero] using
      hasGradientAt_sub (hasGradientAt_norm_sq_add ξ η) (hasGradientAt_const_real (‖ξ‖ ^ 2) η)
  have hφ : HasDerivAt (fun t : ℝ ↦ α ‖ξ‖ * t ^ 2)
      (α ‖ξ‖ * ((2 : ℕ) * (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2) ^ 1)) (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2) := by
    simpa using (hasDerivAt_pow 2 (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2)).const_mul (α ‖ξ‖)
  have hcomp := hasGradientAt_comp_hasDerivAt hg hφ
  have hfun : (fun y ↦ α ‖ξ‖ * (‖ξ + y‖ ^ 2 - ‖ξ‖ ^ 2) ^ 2) = quarticBondPotential α ξ := by
    ext y; exact (quarticBondPotential_def α ξ y).symm
  rw [hfun, smul_smul] at hcomp; rw [quarticBondKernel_def]
  convert hcomp using 2; push_cast; ring

/-- Every `quarticBondKernel a` is a hyperelastic pairwise force kernel. -/
theorem isHyperelasticKernel_quarticBondKernel {n : ℕ} (a : ℝ → ℝ) :
    IsHyperelasticKernel (quarticBondKernel a (n := n)) := by
  have h := isHyperelasticWith_quarticBondKernel (n := n) (fun r ↦ a r / 4)
  have heq : (fun r ↦ 4 * (a r / 4)) = a := by ext r; ring
  rw [heq] at h; exact h.isHyperelasticKernel

/-- Action-reaction antisymmetry (`IsActioReactio`) of `quarticBondKernel a`. -/
theorem isActioReactio_quarticBondKernel {n : ℕ} (a : ℝ → ℝ) :
    IsActioReactio (quarticBondKernel a (n := n)) := by
  rw [isActioReactio_iff]; exact quarticBondKernel_neg_neg a

/-- Collinearity (`IsCollinearWithDeformedBond`) of `quarticBondKernel a` with the deformed bond
vector. -/
theorem isCollinearWithDeformedBond_quarticBondKernel {n : ℕ} (a : ℝ → ℝ) :
    IsCollinearWithDeformedBond (quarticBondKernel a (n := n)) := by
  rw [isCollinearWithDeformedBond_iff]
  exact ⟨fun ξ η ↦ a ‖ξ‖ * (‖ξ + η‖ ^ 2 - ‖ξ‖ ^ 2), quarticBondKernel_def a⟩

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `quarticBondKernel a`. -/
theorem isIsotropicKernel_quarticBondKernel {n : ℕ} (a : ℝ → ℝ) :
    IsIsotropicKernel (quarticBondKernel a (n := n)) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [quarticBondKernel_def, quarticBondKernel_def, ← map_add, Q.norm_map, Q.norm_map, map_smul]

/-- For $\xi \neq 0$ and $\xi + \eta \neq 0$, the gradient of `pmbUnbrokenPotential c δ ξ` with
respect to $\eta$ equals `pmbKernel c δ 1 ξ η`. -/
theorem hasGradientAt_pmbUnbrokenPotential {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (h : ξ + η ≠ 0) :
    HasGradientAt (pmbUnbrokenPotential c δ ξ) (pmbKernel c δ 1 ξ η) η := by
  have hg : HasGradientAt (fun y ↦ ‖ξ + y‖ - ‖ξ‖) (deformedBondDir ξ η) η := by
    simpa only [sub_zero] using
      hasGradientAt_sub (hasGradientAt_norm_add h) (hasGradientAt_const_real ‖ξ‖ η)
  have hφ : HasDerivAt (fun t : ℝ ↦ (c ξ δ / (2 * ‖ξ‖)) * t ^ 2)
      ((c ξ δ / (2 * ‖ξ‖)) * ((2 : ℕ) * (‖ξ + η‖ - ‖ξ‖) ^ 1)) (‖ξ + η‖ - ‖ξ‖) := by
    simpa using (hasDerivAt_pow 2 (‖ξ + η‖ - ‖ξ‖)).const_mul (c ξ δ / (2 * ‖ξ‖))
  have hcomp := hasGradientAt_comp_hasDerivAt hg hφ
  have hfun : (fun y ↦ (c ξ δ / (2 * ‖ξ‖)) * (‖ξ + y‖ - ‖ξ‖) ^ 2) =
      pmbUnbrokenPotential c δ ξ := by ext y; rw [pmbUnbrokenPotential_def]; ring
  rw [hfun] at hcomp; rw [pmbKernel_def, bondStretch_def]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  convert hcomp using 2; push_cast; field_simp [hnorm]

/-- Every value of `pmbDamage` belongs to $\{0, 1\}$. -/
theorem pmbDamage_mem_pair (sHist : ℝ → ℝ) (s₀ t : ℝ) :
    pmbDamage sHist s₀ t ∈ ({0, 1} : Set ℝ) := by
  classical
  rw [pmbDamage_def]
  split_ifs <;> simp

/-- Nonnegativity $0 \le \mu$ of the bond-breaking indicator `pmbDamage`. -/
theorem pmbDamage_nonneg (sHist : ℝ → ℝ) (s₀ t : ℝ) : 0 ≤ pmbDamage sHist s₀ t := by
  rcases pmbDamage_mem_pair sHist s₀ t with h | h
  · rw [h]
  · simp only [Set.mem_singleton_iff] at h; linarith

/-- Upper bound $\mu \le 1$ on the bond-breaking indicator `pmbDamage`. -/
theorem pmbDamage_le_one (sHist : ℝ → ℝ) (s₀ t : ℝ) : pmbDamage sHist s₀ t ≤ 1 := by
  rcases pmbDamage_mem_pair sHist s₀ t with h | h
  · rw [h]; exact zero_le_one
  · simp only [Set.mem_singleton_iff] at h; linarith

/-- Monotone non-increasing (antitone) time dependence of `pmbDamage sHist s₀`. -/
theorem antitone_pmbDamage (sHist : ℝ → ℝ) (s₀ : ℝ) : Antitone (pmbDamage sHist s₀) := by
  intro t₁ t₂ hle
  classical
  rw [pmbDamage_def, pmbDamage_def]
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · exact absurd (fun t' ht' ↦ h₂ t' ⟨ht'.1, ht'.2.trans hle⟩) h₁
  · exact zero_le_one
  · exact le_rfl

/-- Pointwise monotonicity `pmbDamage sHist s₀ t₂ ≤ pmbDamage sHist s₀ t₁` for $t_1 \le t_2$. -/
theorem pmbDamage_le_of_le (sHist : ℝ → ℝ) (s₀ : ℝ) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    pmbDamage sHist s₀ t₂ ≤ pmbDamage sHist s₀ t₁ := antitone_pmbDamage sHist s₀ hle

/-- Collinearity (`IsCollinearWithDeformedBond`) of `pmbKernel c δ μ` with the deformed bond
vector. -/
theorem isCollinearWithDeformedBond_pmbKernel {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ μ : ℝ) :
    IsCollinearWithDeformedBond (pmbKernel c δ μ) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ c ξ δ * bondStretch ξ η * μ * ‖ξ + η‖⁻¹, fun ξ η ↦ ?_⟩
  rw [pmbKernel_def, deformedBondDir_def, smul_smul]

/-- Action-reaction antisymmetry (`IsActioReactio`) of `pmbKernel c δ μ` when the micro-modulus
profile $c(\cdot, \delta)$ is even. -/
theorem isActioReactio_pmbKernel {n : ℕ} {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (δ μ : ℝ)
    (hc : ∀ ξ, c (-ξ) δ = c ξ δ) : IsActioReactio (pmbKernel c δ μ) := by
  rw [isActioReactio_iff]; intro ξ η
  rw [pmbKernel_def, pmbKernel_def, hc ξ, bondStretch_neg_neg, deformedBondDir_neg_neg, smul_neg]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `pmbKernel c δ μ` when $c(\cdot, \delta)$ is
orthogonally invariant. -/
theorem isIsotropicKernel_pmbKernel {n : ℕ} {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (δ μ : ℝ)
    (hc : ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (ξ : EuclideanSpace ℝ (Fin n)), c (Q ξ) δ = c ξ δ) :
    IsIsotropicKernel (pmbKernel c δ μ) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [pmbKernel_def, pmbKernel_def, hc Q ξ, bondStretch_linearIsometryEquiv,
    map_deformedBondDir, map_smul]

/-- Micro-elastic potential generating `blatzKoKernel c g μ`. -/
noncomputable def blatzKoPotential {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * ((‖ξ + η‖ / ‖ξ‖) ^ 2 + (‖ξ + η‖ / ‖ξ‖) ^ (-2 : ℤ) - 2) * g ‖ξ‖ * μ
theorem blatzKoPotential_def {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    blatzKoPotential c g μ ξ η =
      c * ((‖ξ + η‖ / ‖ξ‖) ^ 2 + (‖ξ + η‖ / ‖ξ‖) ^ (-2 : ℤ) - 2) * g ‖ξ‖ * μ := by rfl
@[simp, grind =]
theorem blatzKoPotential_zero_right {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) : blatzKoPotential c g μ ξ 0 = 0 := by
  rw [blatzKoPotential_def, add_zero, div_self (norm_ne_zero_iff.mpr hξ)]; norm_num

/-- Micro-elastic potential combining `blatzKoPotential` with the 12-6 van der Waals term. -/
noncomputable def vanDerWaalsNanofiberPotential {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  blatzKoPotential c g μ ξ η + α * (δ / ‖ξ + η‖) ^ 12 - β * (δ / ‖ξ + η‖) ^ 6
theorem vanDerWaalsNanofiberPotential_def {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    vanDerWaalsNanofiberPotential c α β δ g μ ξ η =
      blatzKoPotential c g μ ξ η + α * (δ / ‖ξ + η‖) ^ 12 - β * (δ / ‖ξ + η‖) ^ 6 := by rfl
@[simp, grind =]
theorem vanDerWaalsNanofiberPotential_zero_vdW {n : ℕ} (c δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    vanDerWaalsNanofiberPotential c 0 0 δ g μ ξ η = blatzKoPotential c g μ ξ η := by
  simp [vanDerWaalsNanofiberPotential]

/-- On $\xi \neq 0$ and $\xi + \eta \neq 0$, the gradient of `blatzKoPotential c g μ ξ` with
respect to $\eta$ is `blatzKoKernel c g μ ξ η`. -/
theorem hasGradientAt_blatzKoPotential {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (h : ξ + η ≠ 0) :
    HasGradientAt (blatzKoPotential c g μ ξ) (blatzKoKernel c g μ ξ η) η := by
  set r₀ := ‖ξ‖; set r := ‖ξ + η‖
  have hr₀ : r₀ ≠ 0 := norm_ne_zero_iff.mpr hξ; have hr : r ≠ 0 := norm_ne_zero_iff.mpr h
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / r₀) (1 / r₀) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id r).mul_const r₀⁻¹
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * (r / r₀) ^ 1) (r / r₀) :=
    hasDerivAt_pow 2 (r / r₀)
  have hzpow : HasDerivAt (fun t : ℝ ↦ t ^ (-2 : ℤ))
      ((-2 : ℤ) * (r / r₀) ^ (-2 - 1 : ℤ)) (r / r₀) :=
    hasDerivAt_zpow (-2) (r / r₀) (Or.inl (div_ne_zero hr hr₀))
  have hsum : HasDerivAt (fun s : ℝ ↦ (s / r₀) ^ 2 + (s / r₀) ^ (-2 : ℤ) - 2)
      (((2 : ℕ) * (r / r₀) ^ 1 + (-2 : ℤ) * (r / r₀) ^ (-2 - 1 : ℤ)) * (1 / r₀)) r := by
    simpa using ((hsq.add hzpow).comp r hdiv).sub_const 2
  have hφ : HasDerivAt (fun s : ℝ ↦ c * ((s / r₀) ^ 2 + (s / r₀) ^ (-2 : ℤ) - 2) * g r₀ * μ)
      (c * (((2 : ℕ) * (r / r₀) ^ 1 + (-2 : ℤ) * (r / r₀) ^ (-2 - 1 : ℤ)) * (1 / r₀)) *
        g r₀ * μ) r := by
    simpa [mul_assoc] using (hsum.const_mul c).mul_const (g r₀ * μ)
  have hcomp := hasGradientAt_comp_hasDerivAt (hasGradientAt_norm_add h) hφ
  have hfun : (fun y ↦ c * ((‖ξ + y‖ / r₀) ^ 2 + (‖ξ + y‖ / r₀) ^ (-2 : ℤ) - 2) * g r₀ * μ) =
      blatzKoPotential c g μ ξ := by ext y; exact (blatzKoPotential_def c g μ ξ y).symm
  rw [hfun] at hcomp; rw [blatzKoKernel_def]; convert hcomp using 2
  have hexp : (-2 - 1 : ℤ) = -3 := by norm_num
  rw [hexp]; push_cast; field_simp [hr₀]; ring

/-- Action-reaction antisymmetry (`IsActioReactio`) of `blatzKoKernel c g μ`. -/
theorem isActioReactio_blatzKoKernel {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    IsActioReactio (blatzKoKernel c g μ (n := n)) := by
  rw [isActioReactio_iff]; exact blatzKoKernel_neg_neg c g μ

/-- Collinearity (`IsCollinearWithDeformedBond`) of `blatzKoKernel c g μ` with the deformed bond
vector. -/
theorem isCollinearWithDeformedBond_blatzKoKernel {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    IsCollinearWithDeformedBond (blatzKoKernel c g μ (n := n)) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ (2 * c / ‖ξ‖) * (‖ξ + η‖ / ‖ξ‖ - (‖ξ + η‖ / ‖ξ‖) ^ (-3 : ℤ)) *
      g ‖ξ‖ * μ * ‖ξ + η‖⁻¹, fun ξ η ↦ ?_⟩
  rw [blatzKoKernel_def, deformedBondDir_def, smul_smul]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `blatzKoKernel c g μ`. -/
theorem isIsotropicKernel_blatzKoKernel {n : ℕ} (c : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    IsIsotropicKernel (blatzKoKernel c g μ (n := n)) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [blatzKoKernel_def, blatzKoKernel_def, map_deformedBondDir, ← map_add,
    Q.norm_map, Q.norm_map, map_smul]

/-- For $\delta > 0$, $\xi \neq 0$, and $\xi + \eta \neq 0$, the gradient of
`vanDerWaalsNanofiberPotential c α β δ g μ ξ` with respect to $\eta$ is
`vanDerWaalsNanofiberKernel c α β δ g μ ξ η`. -/
theorem hasGradientAt_vanDerWaalsNanofiberPotential {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ)
    (hδ : 0 < δ) {ξ η : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (h : ξ + η ≠ 0) :
    HasGradientAt (vanDerWaalsNanofiberPotential c α β δ g μ ξ)
      (vanDerWaalsNanofiberKernel c α β δ g μ ξ η) η := by
  set r := ‖ξ + η‖; have hr : r ≠ 0 := norm_ne_zero_iff.mpr h
  have hinv : HasDerivAt (fun s : ℝ ↦ δ / s) (δ * (-(r ^ 2)⁻¹)) r := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hr).const_mul δ
  have hp12 : HasDerivAt (fun s : ℝ ↦ α * (δ / s) ^ 12)
      (α * (((12 : ℕ) * (δ / r) ^ 11) * (δ * (-(r ^ 2)⁻¹)))) r :=
    ((hasDerivAt_pow 12 (δ / r)).comp r hinv).const_mul α
  have hp6 : HasDerivAt (fun s : ℝ ↦ β * (δ / s) ^ 6)
      (β * (((6 : ℕ) * (δ / r) ^ 5) * (δ * (-(r ^ 2)⁻¹)))) r :=
    ((hasDerivAt_pow 6 (δ / r)).comp r hinv).const_mul β
  have htot := hasGradientAt_add (hasGradientAt_blatzKoPotential c g μ hξ h)
    (hasGradientAt_comp_hasDerivAt (hasGradientAt_norm_add h) (hp12.sub hp6))
  have hfun : (fun y ↦ blatzKoPotential c g μ ξ y +
      (α * (δ / ‖ξ + y‖) ^ 12 - β * (δ / ‖ξ + y‖) ^ 6)) =
      vanDerWaalsNanofiberPotential c α β δ g μ ξ := by
    ext y; rw [vanDerWaalsNanofiberPotential_def, add_sub_assoc]
  rw [← hfun]; convert htot using 2
  · rw [blatzKoKernel_def, ← add_smul, vanDerWaalsNanofiberKernel_def]; congr 1
    have h13 : (12 * α / δ) * (δ / ‖ξ + η‖) ^ 13 =
        (12 * α / ‖ξ + η‖) * (δ / ‖ξ + η‖) ^ 12 := by
      rw [pow_succ', ← mul_assoc, div_mul_div_cancel₀ hδ.ne']
    have h7 : (6 * β / δ) * (δ / ‖ξ + η‖) ^ 7 =
        (6 * β / ‖ξ + η‖) * (δ / ‖ξ + η‖) ^ 6 := by
      rw [pow_succ', ← mul_assoc, div_mul_div_cancel₀ hδ.ne']
    rw [h13, h7]; push_cast; field_simp [hr]; ring

/-- Action-reaction antisymmetry (`IsActioReactio`) of
`vanDerWaalsNanofiberKernel c α β δ g μ`. -/
theorem isActioReactio_vanDerWaalsNanofiberKernel {n : ℕ} (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    IsActioReactio (vanDerWaalsNanofiberKernel c α β δ g μ (n := n)) := by
  rw [isActioReactio_iff]; exact vanDerWaalsNanofiberKernel_neg_neg c α β δ g μ

/-- Collinearity (`IsCollinearWithDeformedBond`) of `vanDerWaalsNanofiberKernel c α β δ g μ` with
the deformed bond vector. -/
theorem isCollinearWithDeformedBond_vanDerWaalsNanofiberKernel {n : ℕ}
    (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    IsCollinearWithDeformedBond (vanDerWaalsNanofiberKernel c α β δ g μ (n := n)) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ ((2 * c / ‖ξ‖) * (‖ξ + η‖ / ‖ξ‖ - (‖ξ + η‖ / ‖ξ‖) ^ (-3 : ℤ)) * g ‖ξ‖ * μ -
      (12 * α / δ) * (δ / ‖ξ + η‖) ^ 13 +
      (6 * β / δ) * (δ / ‖ξ + η‖) ^ 7) * ‖ξ + η‖⁻¹, fun ξ η ↦ ?_⟩
  rw [vanDerWaalsNanofiberKernel_def, deformedBondDir_def, smul_smul]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `vanDerWaalsNanofiberKernel c α β δ g μ`. -/
theorem isIsotropicKernel_vanDerWaalsNanofiberKernel {n : ℕ}
    (c α β δ : ℝ) (g : ℝ → ℝ) (μ : ℝ) :
    IsIsotropicKernel (vanDerWaalsNanofiberKernel c α β δ g μ (n := n)) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [vanDerWaalsNanofiberKernel_def, vanDerWaalsNanofiberKernel_def, map_deformedBondDir,
    ← map_add, Q.norm_map, Q.norm_map, map_smul]

/-- For $\xi \neq 0$ and $\xi + \eta \neq 0$, the gradient of `constructiveRodPotential c δ ξ` with
respect to $\eta$ equals `constructiveRodKernel c δ ξ η`. -/
theorem hasGradientAt_constructiveRodPotential {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ)
    {ξ η : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (h : ξ + η ≠ 0) :
    HasGradientAt (constructiveRodPotential c δ ξ) (constructiveRodKernel c δ ξ η) η := by
  have hg : HasGradientAt (fun y ↦ ‖ξ + y‖ - ‖ξ‖) (deformedBondDir ξ η) η := by
    simpa only [sub_zero] using
      hasGradientAt_sub (hasGradientAt_norm_add h) (hasGradientAt_const_real ‖ξ‖ η)
  have hφ : HasDerivAt (fun t : ℝ ↦ (c ξ δ / (2 * ‖ξ‖ ^ 2)) * t ^ 2)
      ((c ξ δ / (2 * ‖ξ‖ ^ 2)) * ((2 : ℕ) * (‖ξ + η‖ - ‖ξ‖) ^ 1)) (‖ξ + η‖ - ‖ξ‖) := by
    simpa using (hasDerivAt_pow 2 (‖ξ + η‖ - ‖ξ‖)).const_mul (c ξ δ / (2 * ‖ξ‖ ^ 2))
  have hcomp := hasGradientAt_comp_hasDerivAt hg hφ
  have hfun : (fun y ↦ (c ξ δ / (2 * ‖ξ‖ ^ 2)) * (‖ξ + y‖ - ‖ξ‖) ^ 2) =
      constructiveRodPotential c δ ξ := by ext y; rw [constructiveRodPotential_def]; ring
  rw [hfun] at hcomp; rw [constructiveRodKernel_def]
  have hnorm : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  convert hcomp using 2; push_cast; field_simp [hnorm]

/-- Collinearity (`IsCollinearWithDeformedBond`) of `constructiveRodKernel c δ` with the deformed
bond vector. -/
theorem isCollinearWithDeformedBond_constructiveRodKernel {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (δ : ℝ) :
    IsCollinearWithDeformedBond (constructiveRodKernel c δ) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ c ξ δ * ((‖ξ + η‖ - ‖ξ‖) / ‖ξ‖ ^ 2) * ‖ξ + η‖⁻¹, fun ξ η ↦ ?_⟩
  rw [constructiveRodKernel_def, deformedBondDir_def, smul_smul]

/-- Action-reaction antisymmetry (`IsActioReactio`) of `constructiveRodKernel c δ` when
$c(\cdot, \delta)$ is even. -/
theorem isActioReactio_constructiveRodKernel {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (δ : ℝ) (hc : ∀ ξ, c (-ξ) δ = c ξ δ) :
    IsActioReactio (constructiveRodKernel c δ) := by
  rw [isActioReactio_iff]; intro ξ η
  rw [constructiveRodKernel_def, constructiveRodKernel_def, hc ξ, deformedBondDir_neg_neg,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, norm_neg, norm_neg, smul_neg]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `constructiveRodKernel c δ` when
$c(\cdot, \delta)$ is orthogonally invariant. -/
theorem isIsotropicKernel_constructiveRodKernel {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (δ : ℝ)
    (hc : ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (ξ : EuclideanSpace ℝ (Fin n)), c (Q ξ) δ = c ξ δ) :
    IsIsotropicKernel (constructiveRodKernel c δ) := by
  rw [isIsotropicKernel_iff]; intro Q ξ η
  rw [constructiveRodKernel_def, constructiveRodKernel_def, hc Q ξ, map_deformedBondDir,
    ← map_add, Q.norm_map, Q.norm_map, map_smul]

@[simp, grind =]
theorem deriv_oddPowerPotential1D (C : ℝ → ℝ) (r : ℕ) (ξ η : ℝ) :
    deriv (oddPowerPotential1D C r ξ) η = oddPowerKernel1D C r ξ η :=
  (hasDerivAt_oddPowerPotential1D C r ξ η).deriv

/-- One-dimensional *actio et reactio* for `oddPowerKernel1D C r` when $C$ is even and $r$ is odd.
-/
theorem oddPowerKernel1D_neg_neg {C : ℝ → ℝ} {r : ℕ}
    (hC : ∀ ξ, C (-ξ) = C ξ) (hr : Odd r) (ξ η : ℝ) :
    oddPowerKernel1D C r (-ξ) (-η) = -oddPowerKernel1D C r ξ η := by
  rw [oddPowerKernel1D_def, oddPowerKernel1D_def, hC ξ,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, hr.neg_pow, mul_neg]

/-- Inversion symmetry of `oddPowerPotential1D C r` under $(\xi, \eta) \mapsto (-\xi, -\eta)$ when
$C$ is even and $r$ is odd. -/
theorem oddPowerPotential1D_neg_neg {C : ℝ → ℝ} {r : ℕ}
    (hC : ∀ ξ, C (-ξ) = C ξ) (hr : Odd r) (ξ η : ℝ) :
    oddPowerPotential1D C r (-ξ) (-η) = oddPowerPotential1D C r ξ η := by
  rw [oddPowerPotential1D_def, oddPowerPotential1D_def, hC ξ,
    show -ξ + -η = -(ξ + η) from (neg_add ξ η).symm, (hr.add_odd odd_one).neg_pow]

/-- For $p \ge 2$, $\xi \neq 0$, and perturbation $\Psi$ with $\eta$-gradient $\psi$,
`singularPowerPotential κ p α Ψ ξ` has gradient `singularPowerKernel κ p α ψ ξ η` globally at
**every** $\eta$ (including $\xi + \eta = 0$). -/
theorem hasGradientAt_singularPowerPotential {n : ℕ} (κ : ℝ) {p : ℝ} (hp : 2 ≤ p) (α : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ η : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (hΨ : HasGradientAt (Ψ ξ) (ψ ξ η) η) :
    HasGradientAt (singularPowerPotential κ p α Ψ ξ) (singularPowerKernel κ p α ψ ξ η) η := by
  have hdenom : 0 < ‖ξ‖ ^ ((n : ℝ) + α * p) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) _
  have hp1 : 1 < p := by linarith
  have hpow := hasGradientAt_const_mul (κ / ‖ξ‖ ^ ((n : ℝ) + α * p))
    (hasGradientAt_norm_rpow_add ξ η hp1)
  have htot := hasGradientAt_add hpow hΨ
  have hfun : (fun y ↦ (κ / ‖ξ‖ ^ ((n : ℝ) + α * p)) * ‖ξ + y‖ ^ p + Ψ ξ y) =
      singularPowerPotential κ p α Ψ ξ := by ext y; rw [singularPowerPotential_def]; ring
  rw [hfun, smul_smul] at htot; rw [singularPowerKernel_def]
  convert htot using 2; field_simp [hdenom.ne']

/-- For $p \ge 2$ and $\xi \neq 0$, the unperturbed potential `singularPowerPotential κ p α 0 ξ`
has gradient `singularPowerKernel κ p α 0 ξ η` at every $\eta$. -/
theorem hasGradientAt_singularPowerPotential_zero {n : ℕ} (κ : ℝ) {p : ℝ} (hp : 2 ≤ p) (α : ℝ)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (η : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (singularPowerPotential κ p α 0 ξ) (singularPowerKernel κ p α 0 ξ η) η :=
  hasGradientAt_singularPowerPotential κ hp α hξ (hasGradientAt_const_real 0 η)

/-- Collinearity (`IsCollinearWithDeformedBond`) of the unperturbed `singularPowerKernel κ p α 0`
with the deformed bond vector. -/
theorem isCollinearWithDeformedBond_singularPowerKernel_zero {n : ℕ} (κ p α : ℝ) :
    IsCollinearWithDeformedBond (singularPowerKernel κ p α 0 (n := n)) := by
  rw [isCollinearWithDeformedBond_iff]
  refine ⟨fun ξ η ↦ κ * p * (‖ξ + η‖ ^ (p - 2) / ‖ξ‖ ^ ((n : ℝ) + α * p)), fun ξ η ↦ ?_⟩
  simp [singularPowerKernel_def]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of `singularPowerKernel κ p α ψ` whenever the
perturbation $\psi$ is isotropic. -/
theorem isIsotropicKernel_singularPowerKernel {n : ℕ} (κ p α : ℝ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsIsotropicKernel ψ) : IsIsotropicKernel (singularPowerKernel κ p α ψ) := by
  rw [isIsotropicKernel_iff] at hψ ⊢; intro Q ξ η
  rw [singularPowerKernel_def, singularPowerKernel_def, ← map_add, Q.norm_map, Q.norm_map,
    hψ Q ξ η, ← map_smul, ← map_add]

/-- Orthogonal equivariance (`IsIsotropicKernel`) of the unperturbed
`singularPowerKernel κ p α 0`. -/
theorem isIsotropicKernel_singularPowerKernel_zero {n : ℕ} (κ p α : ℝ) :
    IsIsotropicKernel (singularPowerKernel κ p α 0 (n := n)) :=
  isIsotropicKernel_singularPowerKernel κ p α isIsotropicKernel_zero

/-! ### 2. Three-Dimensional Silling–Askari Bulk-Modulus Calibration -/

/-- Exact radial evaluation $\int_{\overline{B}_\delta(0)} \|\xi\|\,d\xi = \pi \delta^4$ on
`EuclideanSpace ℝ (Fin 3)` for $\delta \ge 0$. -/
theorem integral_norm_closedBall_3D {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ, ‖ξ‖) = Real.pi * δ ^ 4 := by
  rw [← integral_indicator measurableSet_closedBall]
  have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ).indicator (fun ξ ↦ ‖ξ‖) =
      fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (Set.Iic δ).indicator id ‖ξ‖ := by
    ext ξ; by_cases h : ‖ξ‖ ≤ δ <;> simp [Metric.mem_closedBall, dist_zero_right, h]
  rw [hind, integral_fun_norm_addHaar volume ((Set.Iic δ).indicator id)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hdim, hball]
  have hrad : (∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • (Set.Iic δ).indicator id y) =
      ∫ y in Set.Ioc (0 : ℝ) δ, y ^ 3 := by
    have hcongr : EqOn (fun y : ℝ ↦ y ^ 2 • (Set.Iic δ).indicator id y)
        ((Set.Iic δ).indicator fun y : ℝ ↦ y ^ 3) (Set.Ioi 0) := by
      intro y _; by_cases hy : y ≤ δ <;> simp [hy, pow_succ]
    rw [show (3 - 1 : ℕ) = 2 from rfl, setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  rw [hrad, ← intervalIntegral.integral_of_le hδ, integral_pow]
  simp only [nsmul_eq_mul, smul_eq_mul]; norm_num; ring

/-- Exact three-dimensional PMB strain energy density under uniform isotropic expansion
$u(x) = \varepsilon x$ ($\varepsilon \ge 0$, $\delta \ge 0$). -/
theorem strainEnergyDensity_pmb_isotropicExpansion_3D (c : ℝ) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    (1 / 2) * (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ,
        pmbUnbrokenPotential (fun _ _ ↦ c) δ ξ (ε • ξ)) =
      (Real.pi * c * δ ^ 4 / 4) * ε ^ 2 := by
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 3),
      pmbUnbrokenPotential (fun _ _ ↦ c) δ ξ (ε • ξ) = (c * ε ^ 2 / 2) * ‖ξ‖ := by
    intro ξ
    rw [pmbUnbrokenPotential_def, show ξ + ε • ξ = (1 + ε) • ξ by rw [add_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (by linarith),
      show (1 + ε) * ‖ξ‖ - ‖ξ‖ = ε * ‖ξ‖ by ring]
    by_cases hξ : ‖ξ‖ = 0
    · simp [hξ]
    · field_simp [hξ]
  simp_rw [hpt]; rw [integral_const_mul, integral_norm_closedBall_3D hδ]; ring

/-- Three-dimensional Silling–Askari calibration theorem: the PMB strain energy density matches the
classical bulk-modulus density $\frac{9}{2} k \varepsilon^2$ iff $c = 18 k / (\pi \delta^4)$. -/
theorem pmbMicroModulusConst_calibration_iff_3D {c k δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (1 / 2) * (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) δ,
        pmbUnbrokenPotential (fun _ _ ↦ c) δ ξ (ε • ξ)) = (9 / 2) * k * ε ^ 2 ↔
      c = pmbMicroModulusConst k δ := by
  rw [strainEnergyDensity_pmb_isotropicExpansion_3D c hδ.le hε.le, pmbMicroModulusConst_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'; have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  constructor
  · intro h
    have h' : Real.pi * c * δ ^ 4 / 4 = (9 / 2) * k := mul_right_cancel₀ hε2 h
    field_simp [hpi, hδ4] at h' ⊢; linarith
  · rintro rfl; field_simp [hpi, hδ4]; ring

/-! ### 3. Micro-Modulus Shape Functions and Dirac-Delta Approximate Identity -/

/-- Orthogonal invariance $k(\delta, Q\xi) = k(\delta, \xi)$ of `cylindricalModulus`. -/
@[simp, grind =]
theorem cylindricalModulus_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    cylindricalModulus δ (Q ξ) = cylindricalModulus δ ξ := by
  rw [cylindricalModulus_def, cylindricalModulus_def, Q.norm_map]

/-- Orthogonal invariance $k(\delta, Q\xi) = k(\delta, \xi)$ of `triangularModulus`. -/
@[simp, grind =]
theorem triangularModulus_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    triangularModulus δ (Q ξ) = triangularModulus δ ξ := by
  rw [triangularModulus_def, triangularModulus_def, Q.norm_map]

/-- Orthogonal invariance $k(\delta, Q\xi) = k(\delta, \xi)$ of `normalModulus`. -/
@[simp, grind =]
theorem normalModulus_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    normalModulus δ (Q ξ) = normalModulus δ ξ := by
  rw [normalModulus_def, normalModulus_def, Q.norm_map]

/-- Orthogonal invariance $k(\delta, Q\xi) = k(\delta, \xi)$ of `quarticModulus`. -/
@[simp, grind =]
theorem quarticModulus_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quarticModulus δ (Q ξ) = quarticModulus δ ξ := by
  rw [quarticModulus_def, quarticModulus_def, Q.norm_map]

/-- Nonnegativity of `cylindricalModulus δ`. -/
theorem cylindricalModulus_nonneg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cylindricalModulus δ ξ := by rw [cylindricalModulus_def]; split_ifs <;> norm_num

/-- Upper bound `cylindricalModulus δ ξ ≤ 1` for all $\xi$. -/
theorem cylindricalModulus_le_one {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    cylindricalModulus δ ξ ≤ 1 := by rw [cylindricalModulus_def]; split_ifs <;> norm_num

/-- At the origin $\xi = 0$, `cylindricalModulus δ 0 = 1` for $\delta \ge 0$. -/
theorem cylindricalModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    cylindricalModulus δ (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [cylindricalModulus_def, norm_zero]; simp [hδ]

/-- Global maximum `IsGreatest (Set.range (cylindricalModulus δ)) 1` for $\delta \ge 0$. -/
theorem isGreatest_range_cylindricalModulus {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    IsGreatest (Set.range (cylindricalModulus δ (n := n))) 1 :=
  ⟨⟨0, cylindricalModulus_zero hδ⟩, by rintro _ ⟨ξ, rfl⟩; exact cylindricalModulus_le_one δ ξ⟩

/-- Origin limit $\lim_{\xi \to 0} \mathbf{1}_{\{\|\xi\| \le \delta\}} = 1$ for $\delta > 0$. -/
theorem tendsto_cylindricalModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (cylindricalModulus δ (n := n)) (𝓝 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with ξ hξ
  exact (cylindricalModulus_of_le (mem_closedBall_zero_iff.mp hξ)).symm

/-- Nonnegativity of `triangularModulus δ` for $\delta > 0$. -/
theorem triangularModulus_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ triangularModulus δ ξ := by
  rw [triangularModulus_def]; split_ifs with h
  · exact sub_nonneg.mpr ((div_le_one hδ).mpr h)
  · exact le_rfl

/-- Upper bound `triangularModulus δ ξ ≤ 1` for $\delta > 0$. -/
theorem triangularModulus_le_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin n)) :
    triangularModulus δ ξ ≤ 1 := by
  rw [triangularModulus_def]; split_ifs with h
  · exact sub_le_self 1 (div_nonneg (norm_nonneg ξ) hδ.le)
  · exact zero_le_one

/-- At the origin $\xi = 0$, `triangularModulus δ 0 = 1` for $\delta > 0$. -/
theorem triangularModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    triangularModulus δ (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [triangularModulus_def, norm_zero, zero_div, sub_zero]; simp [hδ.le]

/-- Global maximum `IsGreatest (Set.range (triangularModulus δ)) 1` for $\delta > 0$. -/
theorem isGreatest_range_triangularModulus {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsGreatest (Set.range (triangularModulus δ (n := n))) 1 :=
  ⟨⟨0, triangularModulus_zero hδ⟩, by rintro _ ⟨ξ, rfl⟩; exact triangularModulus_le_one hδ ξ⟩

/-- Continuity of `triangularModulus δ` on `EuclideanSpace ℝ (Fin n)` for $\delta > 0$. -/
theorem continuous_triangularModulus {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (triangularModulus δ (n := n)) := by
  have heq : triangularModulus δ (n := n) = fun ξ ↦ max (1 - ‖ξ‖ / δ) 0 := by
    ext ξ; rw [triangularModulus_def]; split_ifs with h
    · exact (max_eq_left (sub_nonneg.mpr ((div_le_one hδ).mpr h))).symm
    · exact (max_eq_right (sub_nonpos.mpr ((one_le_div hδ).mpr (lt_of_not_ge h).le))).symm
  rw [heq]; exact ((continuous_const.sub (continuous_norm.div_const δ)).max continuous_const)

/-- Origin limit $\lim_{\xi \to 0} k_{\mathrm{tri}}(\delta, \xi) = 1$ for $\delta > 0$. -/
theorem tendsto_triangularModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (triangularModulus δ (n := n)) (𝓝 0) (𝓝 1) := by
  have h :=
    (continuous_triangularModulus hδ).continuousAt.tendsto (x := (0 : EuclideanSpace ℝ (Fin n)))
  rwa [triangularModulus_zero hδ] at h

/-- Horizon-boundary vanishing `triangularModulus δ ξ = 0` when $\|\xi\| = \delta$
($\delta > 0$). -/
theorem triangularModulus_of_norm_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ = δ) : triangularModulus δ ξ = 0 := by
  rw [triangularModulus_of_le h.le, h, div_self hδ.ne', sub_self]

/-- Nonnegativity of `normalModulus δ`. -/
theorem normalModulus_nonneg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ normalModulus δ ξ := by
  rw [normalModulus_def]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- Upper bound `normalModulus δ ξ ≤ 1` for all $\xi$. -/
theorem normalModulus_le_one {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    normalModulus δ ξ ≤ 1 := by
  rw [normalModulus_def]; split_ifs
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  · exact zero_le_one

/-- At the origin $\xi = 0$, `normalModulus δ 0 = 1` for $\delta > 0$. -/
theorem normalModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    normalModulus δ (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [normalModulus_def, norm_zero, zero_div, sq, mul_zero, neg_zero, Real.exp_zero]
  simp [hδ.le]

/-- Global maximum `IsGreatest (Set.range (normalModulus δ)) 1` for $\delta > 0$. -/
theorem isGreatest_range_normalModulus {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsGreatest (Set.range (normalModulus δ (n := n))) 1 :=
  ⟨⟨0, normalModulus_zero hδ⟩, by rintro _ ⟨ξ, rfl⟩; exact normalModulus_le_one δ ξ⟩

/-- Origin limit $\lim_{\xi \to 0} k_{\mathrm{norm}}(\delta, \xi) = 1$ for $\delta > 0$. -/
theorem tendsto_normalModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (normalModulus δ (n := n)) (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖ξ‖ / δ) ^ 2)) 0 :=
    ((continuous_norm.div_const δ).pow 2).neg.rexp.continuousAt
  have hlim : Tendsto (fun ξ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(‖ξ‖ / δ) ^ 2)) (𝓝 0)
      (𝓝 1) := by simpa [Real.exp_zero] using hcont.tendsto
  refine hlim.congr' ?_
  filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with ξ hξ
  exact (normalModulus_of_le (mem_closedBall_zero_iff.mp hξ)).symm

/-- `normalModulus` stays nonzero ($\exp(-1)$) on the horizon sphere $\|\xi\| = \delta$
($\delta > 0$). -/
theorem normalModulus_of_norm_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ = δ) : normalModulus δ ξ = Real.exp (-1) := by
  rw [normalModulus_of_le h.le, h, div_self hδ.ne', one_pow]

/-- Nonnegativity of `quarticModulus δ`. -/
theorem quarticModulus_nonneg {n : ℕ} (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quarticModulus δ ξ := by
  rw [quarticModulus_def]; split_ifs; exacts [sq_nonneg _, le_rfl]

/-- Upper bound `quarticModulus δ ξ ≤ 1` for $\delta > 0$. -/
theorem quarticModulus_le_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quarticModulus δ ξ ≤ 1 := by
  rw [quarticModulus_def]; split_ifs with h
  · have h0 : 0 ≤ (‖ξ‖ / δ) ^ 2 := sq_nonneg _
    have h1 : (‖ξ‖ / δ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (norm_nonneg ξ) hδ.le)]
      exact (div_le_one hδ).mpr h
    nlinarith
  · exact zero_le_one

/-- At the origin $\xi = 0$, `quarticModulus δ 0 = 1` for $\delta > 0$. -/
theorem quarticModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    quarticModulus δ (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [quarticModulus_def, norm_zero, zero_div, zero_pow two_ne_zero, sub_zero, one_pow]
  simp [hδ.le]

/-- Global maximum `IsGreatest (Set.range (quarticModulus δ)) 1` for $\delta > 0$. -/
theorem isGreatest_range_quarticModulus {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    IsGreatest (Set.range (quarticModulus δ (n := n))) 1 :=
  ⟨⟨0, quarticModulus_zero hδ⟩, by rintro _ ⟨ξ, rfl⟩; exact quarticModulus_le_one hδ ξ⟩

/-- Continuity of `quarticModulus δ` on `EuclideanSpace ℝ (Fin n)` for $\delta > 0$. -/
theorem continuous_quarticModulus {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (quarticModulus δ (n := n)) := by
  have heq : quarticModulus δ (n := n) = fun ξ ↦ (max (1 - (‖ξ‖ / δ) ^ 2) 0) ^ 2 := by
    ext ξ; rw [quarticModulus_def]; split_ifs with h
    · have h1 : (‖ξ‖ / δ) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (norm_nonneg ξ) hδ.le)]
        exact (div_le_one hδ).mpr h
      rw [max_eq_left (sub_nonneg.mpr h1)]
    · have h1 : 1 ≤ (‖ξ‖ / δ) ^ 2 := by
        have hdiv : 1 ≤ ‖ξ‖ / δ := (one_le_div hδ).mpr (le_of_not_ge h)
        nlinarith
      rw [max_eq_right (sub_nonpos.mpr h1), zero_pow two_ne_zero]
  rw [heq]
  exact ((continuous_const.sub ((continuous_norm.div_const δ).pow 2)).max continuous_const).pow 2

/-- Origin limit $\lim_{\xi \to 0} k_{\mathrm{quart}}(\delta, \xi) = 1$ for $\delta > 0$. -/
theorem tendsto_quarticModulus_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (quarticModulus δ (n := n)) (𝓝 0) (𝓝 1) := by
  have h :=
    (continuous_quarticModulus hδ).continuousAt.tendsto (x := (0 : EuclideanSpace ℝ (Fin n)))
  rwa [quarticModulus_zero hδ] at h

/-- Horizon-boundary vanishing `quarticModulus δ ξ = 0` when $\|\xi\| = \delta$ ($\delta > 0$). -/
theorem quarticModulus_of_norm_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {ξ : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ = δ) : quarticModulus δ ξ = 0 := by
  rw [quarticModulus_of_le h.le, h, div_self hδ.ne', one_pow, sub_self, zero_pow two_ne_zero]

/-- Volume-normalized micro-modulus kernel
$\tilde{k}(\delta, \xi) = \left(\int_{\mathbb{R}^n} k(\delta, z)\,dz\right)^{-1} k(\delta, \xi)$.
-/
noncomputable def normalizedModulus {n : ℕ}
    (k : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ z, k δ z)⁻¹ * k δ ξ

theorem normalizedModulus_def {n : ℕ}
    (k : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    normalizedModulus k δ ξ = (∫ z, k δ z)⁻¹ * k δ ξ := by rfl

/-- Unit total Bochner integral $\int_{\mathbb{R}^n} \tilde{k}(\delta, \xi)\,d\xi = 1$ whenever
$\int_{\mathbb{R}^n} k(\delta, z)\,dz > 0$. -/
theorem integral_normalizedModulus {n : ℕ}
    {k : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ} (hpos : 0 < ∫ z, k δ z) :
    (∫ ξ, normalizedModulus k δ ξ) = 1 := by
  simp_rw [normalizedModulus_def]; rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Nonnegativity of `normalizedModulus k δ` for any nonnegative micro-modulus profile $k(\delta,
\cdot) \ge 0$. -/
theorem normalizedModulus_nonneg {n : ℕ} {k : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
    (hk : ∀ ξ, 0 ≤ k δ ξ) (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ normalizedModulus k δ ξ := by
  rw [normalizedModulus_def]; exact mul_nonneg (inv_nonneg.mpr (integral_nonneg hk)) (hk ξ)

section MicroModulusPositivity
private lemma measurable_cylindricalModulus {n : ℕ} (δ : ℝ) :
    Measurable (cylindricalModulus δ (n := n)) := by
  have heq : cylindricalModulus δ (n := n) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ξ; by_cases h : ‖ξ‖ ≤ δ
    · simp [cylindricalModulus_of_le h, Metric.mem_closedBall, dist_zero_right, h]
    · simp [cylindricalModulus_of_gt (lt_of_not_ge h), Metric.mem_closedBall, dist_zero_right, h]
  rw [heq]; exact measurable_const.indicator measurableSet_closedBall
private lemma measurable_normalModulus {n : ℕ} (δ : ℝ) :
    Measurable (normalModulus δ (n := n)) := by
  have heq : normalModulus δ (n := n) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ).indicator
        (fun ξ ↦ Real.exp (-(‖ξ‖ / δ) ^ 2)) := by
    ext ξ; by_cases h : ‖ξ‖ ≤ δ
    · simp [normalModulus_of_le h, Metric.mem_closedBall, dist_zero_right, h]
    · simp [normalModulus_of_gt (lt_of_not_ge h), Metric.mem_closedBall, dist_zero_right, h]
  rw [heq]
  exact ((continuous_norm.div_const δ).pow 2).neg.rexp.measurable.indicator measurableSet_closedBall
private lemma integral_pos_of_support_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ ξ, 0 ≤ f ξ) (hf_le1 : ∀ ξ, f ξ ≤ 1)
    (δ : ℝ) (hf_supp : Function.support f ⊆ Metric.closedBall 0 δ)
    {r c₀ : ℝ} (hr : 0 < r) (hc₀ : 0 < c₀)
    (hf_ball : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, c₀ ≤ f ξ) : 0 < ∫ ξ, f ξ := by
  have hind : f = (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ).indicator f := by
    ext ξ; by_cases h : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ
    · simp [h]
    · have h0 : f ξ = 0 := by by_contra hne; exact h (hf_supp (Function.mem_support.mpr hne))
      simp [h, h0]
  have hf_int : Integrable f := by
    rw [hind, integrable_indicator_iff measurableSet_closedBall]
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have hfin :
        IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall 0 δ).measure_lt_top⟩
    exact HasFiniteIntegral.of_bounded (ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (hf_nonneg ξ)]; exact hf_le1 ξ)
  have hvol_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
  have hvol_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) < ⊤ :=
    measure_ball_lt_top
  have hind_int : Integrable
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ c₀)) := by
    rw [integrable_indicator_iff measurableSet_ball]; exact integrableOn_const hvol_lt_top.ne
  have hle : ∀ ξ,
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ c₀) ξ ≤ f ξ := by
    intro ξ; by_cases hξ : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
    · simpa [hξ] using hf_ball ξ hξ
    · simpa [hξ] using hf_nonneg ξ
  have hpos_ind :
      0 < ∫ ξ, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ c₀) ξ := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne) hc₀
  exact lt_of_lt_of_le hpos_ind (integral_mono hind_int hf_int hle)
end MicroModulusPositivity

/-- Strict positivity of the total Bochner integral of `cylindricalModulus δ` for $\delta > 0$. -/
theorem integral_cylindricalModulus_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ z, cylindricalModulus δ (n := n) z :=
  integral_pos_of_support_ball (measurable_cylindricalModulus δ) (cylindricalModulus_nonneg δ)
    (cylindricalModulus_le_one δ) δ
    (fun ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (cylindricalModulus_of_gt (lt_of_not_ge hgt)))
    hδ zero_lt_one (fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hξ; rw [cylindricalModulus_of_le hξ.le])

/-- Strict positivity of the total Bochner integral of `triangularModulus δ` for $\delta > 0$. -/
theorem integral_triangularModulus_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ z, triangularModulus δ (n := n) z :=
  integral_pos_of_support_ball (continuous_triangularModulus hδ).measurable
    (triangularModulus_nonneg hδ) (triangularModulus_le_one hδ) δ
    (fun ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (triangularModulus_of_gt (lt_of_not_ge hgt)))
    (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2) (fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hξ
      rw [triangularModulus_of_le (le_trans hξ.le (half_le_self hδ.le))]
      have hdiv : ‖ξ‖ / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
      linarith)

/-- Strict positivity of the total Bochner integral of `normalModulus δ` for $\delta > 0$. -/
theorem integral_normalModulus_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ z, normalModulus δ (n := n) z :=
  integral_pos_of_support_ball (measurable_normalModulus δ) (normalModulus_nonneg δ)
    (normalModulus_le_one δ) δ
    (fun ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (normalModulus_of_gt (lt_of_not_ge hgt)))
    hδ (Real.exp_pos (-1)) (fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hξ; rw [normalModulus_of_le hξ.le]
      refine Real.exp_le_exp.mpr ?_
      have hq : (‖ξ‖ / δ) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (norm_nonneg ξ) hδ.le)]
        exact (div_le_one hδ).mpr hξ.le
      linarith)

/-- Strict positivity of the total Bochner integral of `quarticModulus δ` for $\delta > 0$. -/
theorem integral_quarticModulus_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ z, quarticModulus δ (n := n) z :=
  integral_pos_of_support_ball (continuous_quarticModulus hδ).measurable
    (quarticModulus_nonneg δ) (quarticModulus_le_one hδ) δ
    (fun ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (quarticModulus_of_gt (lt_of_not_ge hgt)))
    (half_pos hδ) (by norm_num : (0 : ℝ) < (3 / 4 : ℝ) ^ 2) (fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hξ
      rw [quarticModulus_of_le (le_trans hξ.le (half_le_self hδ.le))]
      have hdiv : ‖ξ‖ / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
      have hsq : (‖ξ‖ / δ) ^ 2 ≤ 1 / 4 := by nlinarith [div_nonneg (norm_nonneg ξ) hδ.le]
      nlinarith)

/-- General approximate-identity / Dirac-delta convergence theorem: for any kernel family
$k(\delta, \xi)$ that for each $\delta > 0$ is nonnegative, supported in $\overline{B}_\delta(0)$,
and has positive Bochner integral $0 < \int k(\delta, z)\,dz$, and any bounded measurable test
function $\varphi$ continuous at $0$,
$\lim_{\delta \to 0^+} \int \tilde{k}(\delta, \xi) \varphi(\xi)\,d\xi = \varphi(0)$. -/
theorem tendsto_integral_normalizedModulus_mul {n : ℕ}
    {k : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk_nonneg : ∀ δ > 0, ∀ ξ, 0 ≤ k δ ξ)
    (hk_supp : ∀ δ > 0, Function.support (k δ) ⊆ Metric.closedBall 0 δ)
    (hk_pos : ∀ δ > 0, 0 < ∫ z, k δ z)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ ξ, |φ ξ| ≤ C) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun δ ↦ ∫ ξ, normalizedModulus k δ ξ * φ ξ) (𝓝[>] 0) (𝓝 (φ 0)) := by
  rcases hφ_bdd with ⟨C, hC⟩; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with δ hδ
  have hδ_pos : 0 < δ := hδ.1; have hδ_lt : δ < r := hδ.2
  have hk_int : Integrable (k δ) := Integrable.of_integral_ne_zero (hk_pos δ hδ_pos).ne'
  have hnk_int : Integrable (normalizedModulus k δ) := by
    have heq : normalizedModulus k δ = fun ξ ↦ (∫ z, k δ z)⁻¹ * k δ ξ := by
      ext ξ; exact normalizedModulus_def k δ ξ
    rw [heq]; exact hk_int.const_mul (∫ z, k δ z)⁻¹
  have hnk_mul_int : Integrable (fun ξ ↦ normalizedModulus k δ ξ * φ ξ) :=
    hnk_int.mul_bdd hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using hC ξ)
  have hnk_const_int : Integrable (fun ξ ↦ normalizedModulus k δ ξ * φ 0) :=
    hnk_int.mul_const (φ 0)
  have hdiff_eq : (∫ ξ, normalizedModulus k δ ξ * φ ξ) - φ 0 =
      ∫ ξ, normalizedModulus k δ ξ * (φ ξ - φ 0) := by
    have h1 : (∫ ξ, normalizedModulus k δ ξ * φ 0) = φ 0 := by
      rw [integral_mul_const, integral_normalizedModulus (hk_pos δ hδ_pos), one_mul]
    conv_lhs => rhs; rw [← h1]
    rw [← integral_sub hnk_mul_int hnk_const_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  rw [Real.dist_eq, hdiff_eq]
  have hsupp_diff : ∀ ξ,
      ‖normalizedModulus k δ ξ * (φ ξ - φ 0)‖ ≤ normalizedModulus k δ ξ * (ε / 2) := by
    intro ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (normalizedModulus_nonneg (hk_nonneg δ hδ_pos) ξ)]
    by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ
    · have hdist : dist ξ 0 < r := (Metric.mem_closedBall.mp hξ).trans_lt hδ_lt
      have hφξ := hr hdist; rw [Real.dist_eq] at hφξ
      exact mul_le_mul_of_nonneg_left hφξ.le (normalizedModulus_nonneg (hk_nonneg δ hδ_pos) ξ)
    · have hk0 : k δ ξ = 0 := by
        by_contra hne; exact hξ (hk_supp δ hδ_pos (Function.mem_support.mpr hne))
      simp [normalizedModulus_def, hk0]
  have hle_int : ‖∫ ξ, normalizedModulus k δ ξ * (φ ξ - φ 0)‖ ≤
      ∫ ξ, normalizedModulus k δ ξ * (ε / 2) :=
    norm_integral_le_of_norm_le (hnk_int.mul_const (ε / 2)) (ae_of_all _ hsupp_diff)
  rw [Real.norm_eq_abs] at hle_int
  have hind_ball : (∫ ξ, normalizedModulus k δ ξ * (ε / 2)) = ε / 2 := by
    rw [integral_mul_const, integral_normalizedModulus (hk_pos δ hδ_pos), one_mul]
  rw [hind_ball] at hle_int; linarith

/-- Dirac-delta approximate-identity convergence for the normalized cylindrical micro-modulus. -/
theorem tendsto_integral_normalizedCylindricalModulus_mul {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ ξ, |φ ξ| ≤ C) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun δ ↦ ∫ ξ, normalizedModulus cylindricalModulus δ ξ * φ ξ)
      (𝓝[>] 0) (𝓝 (φ 0)) :=
  tendsto_integral_normalizedModulus_mul (fun δ _ ξ ↦ cylindricalModulus_nonneg δ ξ)
    (fun δ _ ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (cylindricalModulus_of_gt (lt_of_not_ge hgt)))
    (fun _ hδ ↦ integral_cylindricalModulus_pos hδ) hφ_meas hφ_bdd hφ_cont

/-- Dirac-delta approximate-identity convergence for the normalized triangular micro-modulus. -/
theorem tendsto_integral_normalizedTriangularModulus_mul {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ ξ, |φ ξ| ≤ C) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun δ ↦ ∫ ξ, normalizedModulus triangularModulus δ ξ * φ ξ)
      (𝓝[>] 0) (𝓝 (φ 0)) :=
  tendsto_integral_normalizedModulus_mul (fun δ hδ ξ ↦ triangularModulus_nonneg hδ ξ)
    (fun δ _ ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (triangularModulus_of_gt (lt_of_not_ge hgt)))
    (fun _ hδ ↦ integral_triangularModulus_pos hδ) hφ_meas hφ_bdd hφ_cont

/-- Dirac-delta approximate-identity convergence for the normalized normal micro-modulus. -/
theorem tendsto_integral_normalizedNormalModulus_mul {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ ξ, |φ ξ| ≤ C) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun δ ↦ ∫ ξ, normalizedModulus normalModulus δ ξ * φ ξ)
      (𝓝[>] 0) (𝓝 (φ 0)) :=
  tendsto_integral_normalizedModulus_mul (fun δ _ ξ ↦ normalModulus_nonneg δ ξ)
    (fun δ _ ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (normalModulus_of_gt (lt_of_not_ge hgt)))
    (fun _ hδ ↦ integral_normalModulus_pos hδ) hφ_meas hφ_bdd hφ_cont

/-- Dirac-delta approximate-identity convergence for the normalized quartic micro-modulus. -/
theorem tendsto_integral_normalizedQuarticModulus_mul {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ ξ, |φ ξ| ≤ C) (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun δ ↦ ∫ ξ, normalizedModulus quarticModulus δ ξ * φ ξ)
      (𝓝[>] 0) (𝓝 (φ 0)) :=
  tendsto_integral_normalizedModulus_mul (fun δ _ ξ ↦ quarticModulus_nonneg δ ξ)
    (fun δ _ ξ hξ ↦ by
      rw [Function.mem_support] at hξ; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hξ (quarticModulus_of_gt (lt_of_not_ge hgt)))
    (fun _ hδ ↦ integral_quarticModulus_pos hδ) hφ_meas hφ_bdd hφ_cont

/-! ### 4. Finite Initial Energy of the Singular Power-Law Potential -/

section SingularEnergyIntegrability

private lemma integrableOn_rpow_norm_closedBall {n : ℕ} [NeZero n] {δ s : ℝ}
    (hδ : 0 < δ) (hs : -(n : ℝ) < s) :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ s)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hae : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ =ᵐ[volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
    rw [← Metric.ball_union_sphere (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := δ)]
    exact union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.mpr (Measure.addHaar_sphere_of_ne_zero volume 0 hδ.ne'))
  rw [IntegrableOn, Measure.restrict_congr_set hae, ← IntegrableOn]
  refine (integrableOn_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) volume
    (f := fun r : ℝ ↦ r ^ s) (r := δ)).mpr ?_
  rw [hdim]
  have h1 : (-1 : ℝ) < ((n - 1 : ℕ) : ℝ) + s := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]; linarith
  refine ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr h1).congr_fun ?_
    measurableSet_Ioo
  intro y hy; change y ^ (((n - 1 : ℕ) : ℝ) + s) = y ^ (n - 1) • y ^ s
  rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1]

/-- Finite initial elastic energy of `singularPowerPotential` for a $K$-Lipschitz displacement
$u_0$ on a bounded measurable domain $\Omega_0 \subset \mathbb{R}^n$ with $\alpha \in (0, 1)$ and
$p \ge 2$. -/
theorem integrableOn_singularPowerPotential_prod {n : ℕ} [NeZero n]
    {κ p α δ : ℝ} (hκ : 0 ≤ κ) (hp : 2 ≤ p) (hα : α ∈ Set.Ioo 0 1) (hδ : 0 < δ)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀_meas : MeasurableSet Ω₀)
    (hΩ₀_bdd : Bornology.IsBounded Ω₀)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu₀ : LipschitzOnWith K u₀ Ω₀) :
    IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        singularPowerPotential κ p α 0 (q.2 - q.1) (u₀ q.2 - u₀ q.1))
      ((Ω₀ ×ˢ Ω₀) ∩ {q | ‖q.2 - q.1‖ ≤ δ}) := by
  have hφ_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      κ * (1 + (K : ℝ)) ^ p * ‖ξ‖ ^ (p * (1 - α) - (n : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ) := by
    have hs : -(n : ℝ) < p * (1 - α) - (n : ℝ) := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα.2
      have hp0 : 0 < p := by linarith
      have hprod : 0 < p * (1 - α) := mul_pos hp0 h1α
      linarith
    exact (integrableOn_rpow_norm_closedBall hδ hs).const_mul (κ * (1 + (K : ℝ)) ^ p)
  have hdom : IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        κ * (1 + (K : ℝ)) ^ p * ‖q.2 - q.1‖ ^ (p * (1 - α) - (n : ℝ)))
      ((Ω₀ ×ˢ Ω₀) ∩ {q | ‖q.2 - q.1‖ ≤ δ}) := by
    have hprod_int : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          κ * (1 + (K : ℝ)) ^ p * ‖z.2‖ ^ (p * (1 - α) - (n : ℝ)))
        (Ω₀ ×ˢ Metric.closedBall 0 δ) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (volume.restrict Ω₀) :=
        integrableOn_const hΩ₀_bdd.measure_lt_top.ne
      exact (h1.mul_prod hφ_int).congr (ae_of_all _ fun z ↦ by simp)
    have hshear : MeasurePreserving
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (q.1, q.2 - q.1))
        volume volume := by
      rw [Measure.volume_eq_prod]; exact measurePreserving_prod_sub volume volume
    have hemb : MeasurableEmbedding
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (q.1, q.2 - q.1)) :=
      (MeasurableEquiv.shearSubRight (EuclideanSpace ℝ (Fin n))).measurableEmbedding
    have hpre := (hshear.integrableOn_comp_preimage hemb (s := Ω₀ ×ˢ Metric.closedBall 0 δ)
      (f := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        κ * (1 + (K : ℝ)) ^ p * ‖z.2‖ ^ (p * (1 - α) - (n : ℝ)))).mpr hprod_int
    refine hpre.mono_set fun q hq ↦
      ⟨hq.1.1, by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2⟩
  have hm_set : MeasurableSet ((Ω₀ ×ˢ Ω₀) ∩ {q | ‖q.2 - q.1‖ ≤ δ}) :=
    (hΩ₀_meas.prod hΩ₀_meas).inter
      (measurableSet_le (measurable_snd.sub measurable_fst).norm measurable_const)
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          singularPowerPotential κ p α 0 (q.2 - q.1) (u₀ q.2 - u₀ q.1))
        ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) := by
      intro q hq
      have hu1 : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          u₀ q.1) ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) q :=
        (hu₀.continuousOn q.1 hq.1.1).comp continuous_fst.continuousWithinAt fun _ hp ↦ hp.1.1
      have hu2 : ContinuousWithinAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          u₀ q.2) ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) q :=
        (hu₀.continuousOn q.2 hq.1.2).comp continuous_snd.continuousWithinAt fun _ hp ↦ hp.1.2
      have hnum : ContinuousWithinAt
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖(q.2 - q.1) + (u₀ q.2 - u₀ q.1)‖ ^ p)
          ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) q :=
        ((continuous_snd.sub continuous_fst).continuousWithinAt.add
          (hu2.sub hu1)).norm.rpow_const (Or.inr (by linarith))
      have hden : ContinuousWithinAt
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖q.2 - q.1‖ ^ ((n : ℝ) + α * p))
          ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) q :=
        (continuous_snd.sub continuous_fst).continuousWithinAt.norm.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hq.2))
      have hden_ne : ‖q.2 - q.1‖ ^ ((n : ℝ) + α * p) ≠ 0 :=
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hq.2) _).ne'
      have hmul : ContinuousWithinAt
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            κ * (‖(q.2 - q.1) + (u₀ q.2 - u₀ q.1)‖ ^ p / ‖q.2 - q.1‖ ^ ((n : ℝ) + α * p)))
          ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) q :=
        ContinuousWithinAt.mul continuousWithinAt_const (hnum.div hden hden_ne)
      exact hmul.congr (fun _ _ ↦ by simp [singularPowerPotential_def])
        (by simp [singularPowerPotential_def])
    have hdiag_null : volume ({q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        q.2 - q.1 = 0}) = 0 := by
      rw [Measure.volume_eq_prod]
      have hmeas_diag : MeasurableSet
          {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.2 - q.1 = 0} :=
        measurableSet_eq_fun (measurable_snd.sub measurable_fst) measurable_const
      rw [Measure.prod_apply hmeas_diag]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_diag)).mpr ?_
      refine ae_of_all _ fun x ↦ ?_
      have hpre : Prod.mk x ⁻¹'
          {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.2 - q.1 = 0} = {x} := by
        ext y; simp [sub_eq_zero]
      change volume (Prod.mk x ⁻¹'
          {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.2 - q.1 = 0}) = 0
      rw [hpre, measure_singleton]
    have hm_ne : MeasurableSet ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) :=
      (hΩ₀_meas.prod hΩ₀_meas).inter
        (measurableSet_eq_fun (measurable_snd.sub measurable_fst) measurable_const).compl
    have haes := hcont.aestronglyMeasurable (μ := volume) hm_ne
    have hdiff_set :
        ((Ω₀ ×ˢ Ω₀) ∩ {q | ‖q.2 - q.1‖ ≤ δ}) \ ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) ⊆
          {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.2 - q.1 = 0} := by
      intro q hq; by_contra hne; exact hq.2 ⟨hq.1.1, hne⟩
    have hae_le :
        ((Ω₀ ×ˢ Ω₀) ∩ {q | ‖q.2 - q.1‖ ≤ δ}) ≤ᵐ[volume] ((Ω₀ ×ˢ Ω₀) ∩ {q | q.2 - q.1 ≠ 0}) := by
      rw [MeasureTheory.ae_subset]; exact measure_mono_null hdiff_set hdiag_null
    exact haes.mono_measure (Measure.restrict_mono_ae hae_le)
  · filter_upwards [ae_restrict_mem hm_set] with q hq
    rw [singularPowerPotential_def, Real.norm_of_nonneg]
    · simp only [Pi.zero_apply, add_zero]
      by_cases hzero : q.2 - q.1 = 0
      · have hqeq : q.2 = q.1 := sub_eq_zero.mp hzero
        have hn_pos : ((n : ℝ) + α * p) ≠ 0 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
          have hprod : 0 < α * p := mul_pos hα.1 (by linarith)
          linarith
        simp only [hqeq, sub_self, norm_zero, Real.zero_rpow hn_pos, div_zero, mul_zero]
        have h1K : 0 ≤ κ * (1 + (K : ℝ)) ^ p :=
          mul_nonneg hκ (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (K : ℝ)) p)
        exact mul_nonneg h1K (Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (p * (1 - α) - (n : ℝ)))
      · have hpos : 0 < ‖q.2 - q.1‖ := norm_pos_iff.mpr hzero
        have hlip : ‖u₀ q.2 - u₀ q.1‖ ≤ (K : ℝ) * ‖q.2 - q.1‖ := by
          simpa [dist_eq_norm] using hu₀.dist_le_mul q.2 hq.1.2 q.1 hq.1.1
        have hsum : ‖(q.2 - q.1) + (u₀ q.2 - u₀ q.1)‖ ≤ (1 + (K : ℝ)) * ‖q.2 - q.1‖ := by
          calc ‖(q.2 - q.1) + (u₀ q.2 - u₀ q.1)‖
              ≤ ‖q.2 - q.1‖ + ‖u₀ q.2 - u₀ q.1‖ := norm_add_le _ _
            _ ≤ ‖q.2 - q.1‖ + (K : ℝ) * ‖q.2 - q.1‖ := by linarith
            _ = (1 + (K : ℝ)) * ‖q.2 - q.1‖ := by ring
        have hrpow : ‖(q.2 - q.1) + (u₀ q.2 - u₀ q.1)‖ ^ p ≤
            ((1 + (K : ℝ)) * ‖q.2 - q.1‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hsum (by linarith)
        rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at hrpow
        calc κ * (‖(q.2 - q.1) + (u₀ q.2 - u₀ q.1)‖ ^ p / ‖q.2 - q.1‖ ^ ((n : ℝ) + α * p))
            ≤ κ * ((1 + (K : ℝ)) ^ p * ‖q.2 - q.1‖ ^ p / ‖q.2 - q.1‖ ^ ((n : ℝ) + α * p)) := by
              gcongr
          _ = κ * (1 + (K : ℝ)) ^ p * ‖q.2 - q.1‖ ^ (p * (1 - α) - (n : ℝ)) := by
              have hexp : p - ((n : ℝ) + α * p) = p * (1 - α) - (n : ℝ) := by ring
              rw [mul_assoc, mul_div_assoc, ← Real.rpow_sub hpos, hexp]
    · simp only [Pi.zero_apply, add_zero]
      exact mul_nonneg hκ (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))

end SingularEnergyIntegrability

end Papers.arxiv_2207_06194

end

