module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.MvPolynomial.SphericalLayerPotential
public import Papers.arxiv_2211_01967.BlockCompactOperators
public import Papers.arxiv_2211_01967.HeadPotential
public import Papers.arxiv_2211_01967.SphericalCalderonForm

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Continuous Block Operator $\mathcal{Z}$ Splitting and Compactness of $\mathcal{K}_{\mathcal{Z}}$

This module formalizes Section 3.1 (Eqs. 472–537) of Giunzioni, Ortiz G., Merlini, Adrian, and
Andriulli (`arXiv:2211.01967v1`) on the exterior-flux-eliminated $(2N - 1)$-block Hilbert space
`SymmTraceBlockSpace N` (potential traces on all $N$ interfaces `Fin N` and flux traces on the
$N - 1$ interior interfaces `Fin (N - 1)`, per Section 2.3, `jcomp-template.tex:396`, and Eqs.
530–537, `jcomp-template.tex:534–536`, avoiding any inversion of the exterior conductivity
$\sigma_{N+1} = 0$) over concentric spherical interfaces $\Gamma_i = S^2(0, R_i)$ with radii
`R : Fin N → ℝ` (following the row-target / column-source convention
$(i, j) : \Gamma_j \to \Gamma_i$ matching Eqs. 261–267, 366–369, and 647–651):

* exact bounded-kernel / Hilbert–Schmidt continuous operators on `UnitSphereL2` for all
  off-diagonal $\mathcal{S}_{ij}$ ($i \ne j$), all $\mathcal{D}_{ij}$ and $\mathcal{D}^*_{ij}$
  (including `-MvPolynomial.sphereDoubleLayerOp` on $i = j$), and all off-diagonal
  $\mathcal{N}_{ij}$ ($i \ne j$);
* uniform Sobolev $H^{1/2} \oplus H^{-1/2} \to H^{-1/2} \oplus H^{1/2}$ trace-coordinate
  representations on `SphericalTraceSeq` across all four blocks via `sobolevNegHalfWeightCLM`
  (multiplier $(2l + 1)^{-1/2}$), including:
  - diagonal and off-diagonal hypersingular trace operators
    `concentricHypersingularDiagTraceOp` and `concentricHypersingularOffDiagTraceOp`;
  - exact commutation of `sobolevNegHalfWeightCLM` with all double-layer and adjoint double-layer
    blocks (`sobolevNegHalfWeightCLM_comp_concentricDoubleLayerTraceOp` and
    `sobolevNegHalfWeightCLM_comp_concentricAdjointDoubleLayerTraceOp`);
  - diagonal `sphereSingleLayerTraceOp` and off-diagonal `concentricSingleLayerOffDiagTraceOp`
    with exact $H^{-1/2} \to H^{1/2}$ Sobolev intertwining
    (`sobolev_intertwine_sphereSingleLayerDiag`,
    `sobolev_intertwine_concentricSingleLayerOffDiag`) and compactness via
    `lp.isCompactOperator_diagonalCLM`;
* explicit block operators `continuousSymmetricDiagTraceCLM`, `continuousSymmetricK_Z`,
  `continuousSymmetricK_Z_Trace`, and the directly assembled full operator
  `continuousSymmetricZ_Trace`, together with the Eq. (508) splitting theorem
  `continuousSymmetricZ_Trace_eq_diag_add`, compactness theorems
  `isCompactOperator_continuousSymmetricK_Z` and `isCompactOperator_continuousSymmetricK_Z_Trace`,
  and the three-sphere witness `exists_canonicalThreeSphere_continuousSymmetricSplitting_witness`
  on `Fin 3` potential × `Fin 2` flux blocks.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section ContinuousBlockSplitting

/-- Unit sphere $L^2(S^2(0, 1), \mathrm{volume.toSphere})$ carrying normalized traces on each
concentric spherical interface $\Gamma_i = S^2(0, R_i)$. -/
abbrev UnitSphereL2 : Type :=
  Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

private local instance instIsFiniteMeasureToSphereFinThree :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere :=
  ⟨by rw [MvPolynomial.toSphere_volume_fin_three_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma finite_sphericalHarmonicIdx_fst_lt (D : ℕ) :
    {idx : SphericalHarmonicIdx | idx.1 < D}.Finite :=
  @Set.toFinite _ _ (Finite.of_injective (fun ⟨idx, hlt⟩ ↦ (⟨⟨idx.1, hlt⟩, idx.2⟩ : Σ k :
      Fin D, Fin (Module.finrank ℝ
        (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) k.1)))) fun
      ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ he ↦ by
    simp only [Sigma.mk.inj_iff, Fin.mk.injEq] at he
    rcases he with ⟨rfl, hk⟩; exact Subtype.ext (Sigma.ext rfl hk))

private lemma concentric_norm_ge_abs_sub {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    |R_i - R_j| ≤ ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) -
      R_j • (y : EuclideanSpace ℝ (Fin 3))‖ := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere y
  have h1 : ‖R_i • (x : EuclideanSpace ℝ (Fin 3))‖ = R_i := by
    rw [norm_smul, Real.norm_of_nonneg hRi, hx, mul_one]
  have h2 : ‖R_j • (y : EuclideanSpace ℝ (Fin 3))‖ = R_j := by
    rw [norm_smul, Real.norm_of_nonneg hRj, hy, mul_one]
  simpa only [h1, h2] using
    abs_norm_sub_norm_le (R_i • (x : EuclideanSpace ℝ (Fin 3)))
      (R_j • (y : EuclideanSpace ℝ (Fin 3)))

private lemma concentric_dist_pos_of_ne {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3))‖ :=
  (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le (concentric_norm_ge_abs_sub hRi hRj x y)

private lemma concentric_norm_eq_sqrt (R_i R_j : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (R_i ^ 2 - 2 * R_i * R_j * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ + R_j ^ 2) := by
  have hsq : ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      R_i ^ 2 - 2 * R_i * R_j * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ + R_j ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, mul_one,
      sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma concentric_quad_pos_on_uIcc {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) {t : ℝ} (ht : t ∈ uIcc (-1 : ℝ) 1) :
    0 < R_i ^ 2 - 2 * R_i * R_j * t + R_j ^ 2 := by
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hsq : 0 < (R_i - R_j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hprod : 0 ≤ R_i * R_j * (1 - t) := mul_nonneg (mul_nonneg hRi hRj) h1t
  linarith [show R_i ^ 2 - 2 * R_i * R_j * t + R_j ^ 2 =
    (R_i - R_j) ^ 2 + 2 * (R_i * R_j * (1 - t)) by ring]

private lemma intervalIntegrable_concentric_profile {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) {num : ℝ → ℝ} (hnum : Continuous num) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦
        num t / (4 * Real.pi * (Real.sqrt (R_i ^ 2 - 2 * R_i * R_j * t + R_j ^ 2)) ^ k))
      volume (-1) 1 := by
  have hq : Continuous (fun t : ℝ ↦ R_i ^ 2 - 2 * R_i * R_j * t + R_j ^ 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const
  have hden : ContinuousOn (fun t : ℝ ↦
      4 * Real.pi * (Real.sqrt (R_i ^ 2 - 2 * R_i * R_j * t + R_j ^ 2)) ^ k) (uIcc (-1) 1) :=
    continuousOn_const.mul ((hq.sqrt.pow k).continuousOn)
  refine (hnum.continuousOn.div hden fun t ht ↦ ?_).intervalIntegrable
  exact mul_ne_zero (by positivity)
    (pow_ne_zero k (Real.sqrt_pos.mpr (concentric_quad_pos_on_uIcc hRi hRj hne ht)).ne')

private lemma sphere_integral_kernel_bounds
    (k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hk : Continuous k) :
    ∃ B : ℝ≥0,
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∫⁻ y, ‖k (x, y) • ContinuousLinearMap.id ℝ ℝ‖ₑ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤ B) ∧
      (∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∫⁻ x, ‖k (x, y) • ContinuousLinearMap.id ℝ ℝ‖ₑ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≤ B) := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hk.norm.continuousOn
  let C0 := max C 0
  have hC0 : ∀ p, ‖k p‖ ≤ C0 := fun p ↦ (hC ⟨p, mem_univ p, rfl⟩).trans (le_max_left _ _)
  have hC0_nonneg : 0 ≤ C0 := le_max_right _ _
  let B : ℝ≥0 := ⟨4 * Real.pi * C0, mul_nonneg (by positivity) hC0_nonneg⟩
  have hpt_bound : ∀ p, ‖k p • ContinuousLinearMap.id ℝ ℝ‖ₑ ≤ ENNReal.ofReal C0 := fun p ↦ by
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_id,
      ENNReal.coe_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (hC0 p)
  have hconst_le : ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal C0 ≤ (B : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal le_rfl
  refine ⟨B, fun x ↦ ?_, fun y ↦ ?_⟩
  · refine (lintegral_mono fun y ↦ hpt_bound (x, y)).trans ?_
    rw [lintegral_const, MvPolynomial.toSphere_volume_fin_three_univ, mul_comm]
    exact hconst_le
  · refine (lintegral_mono fun x ↦ hpt_bound (x, y)).trans ?_
    rw [lintegral_const, MvPolynomial.toSphere_volume_fin_three_univ, mul_comm]
    exact hconst_le

/-- Helper constructing a compact continuous linear operator on `UnitSphereL2` from any
continuous scalar kernel on `S² × S²`. -/
private def continuousSphereIntegralCLM
    (k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hk : Continuous k) : UnitSphereL2 →L[ℝ] UnitSphereL2 :=
  let B := (sphere_integral_kernel_bounds k hk).choose
  let hB := (sphere_integral_kernel_bounds k hk).choose_spec
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  TauCeti.integralOperatorLp (fun x y ↦ k (x, y) • ContinuousLinearMap.id ℝ ℝ) 2
    (hk.aestronglyMeasurable.smul aestronglyMeasurable_const) (A := B) (B := B)
    (ae_of_all _ hB.1) (ae_of_all _ hB.2)

private lemma isCompactOperator_continuousSphereIntegralCLM
    (k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hk : Continuous k) :
    IsCompactOperator (continuousSphereIntegralCLM k hk) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hk.norm.continuousOn
  refine MeasureTheory.isCompactOperator_of_ae_eq_integral_of_bounded (μ := μ) (ν := μ)
    hk.aestronglyMeasurable ⟨C, ae_of_all _ fun p ↦ hC ⟨p, mem_univ p, rfl⟩⟩ fun u ↦ ?_
  let B := (sphere_integral_kernel_bounds k hk).choose
  let hB := (sphere_integral_kernel_bounds k hk).choose_spec
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (K := fun x y ↦ k (x, y) • ContinuousLinearMap.id ℝ ℝ) (p := 2) (μ := μ) (ν := μ)
    (hK := hk.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (hA := ae_of_all _ hB.1) (hB := ae_of_all _ hB.2) u] with x hx
  simpa only [continuousSphereIntegralCLM, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using hx

private lemma continuousSphereIntegralCLM_apply_of_zonal
    (k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (hk : Continuous k) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume (-1) 1)
    (hkg : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      k (x, y) = g ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ)
    {n : ℕ} {f : UnitSphereL2}
    (hf : f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) n) :
    continuousSphereIntegralCLM k hk f = MvPolynomial.funkHeckeEigenvalue n g • f := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  rcases MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hf with ⟨Y, hY, rfl⟩
  let B := (sphere_integral_kernel_bounds k hk).choose
  let hB := (sphere_integral_kernel_bounds k hk).choose_spec
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine Lp.ext ?_
  filter_upwards [TauCeti.coeFn_integralOperatorLp
      (K := fun x y ↦ k (x, y) • ContinuousLinearMap.id ℝ ℝ) (p := 2) (μ := μ) (ν := μ)
      (hK := hk.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (hA := ae_of_all _ hB.1) (hB := ae_of_all _ hB.2) (ContinuousMap.toLp 2 μ ℝ Y),
    Lp.coeFn_smul (MvPolynomial.funkHeckeEigenvalue n g) (ContinuousMap.toLp 2 μ ℝ Y),
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) Y] with x hx hsmul hYx
  change (continuousSphereIntegralCLM k hk (ContinuousMap.toLp 2 μ ℝ Y)) x =
    (MvPolynomial.funkHeckeEigenvalue n g • ContinuousMap.toLp 2 μ ℝ Y) x
  rw [continuousSphereIntegralCLM, hx, hsmul, Pi.smul_apply, smul_eq_mul, hYx]
  have hae : (fun y ↦ (k (x, y) • ContinuousLinearMap.id ℝ ℝ)
      ((ContinuousMap.toLp 2 μ ℝ Y) y)) =ᵐ[μ]
      fun y ↦ g ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ * Y y := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) Y] with y hy
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      hkg x y, hy]
  rw [integral_congr_ae hae]
  exact MvPolynomial.integral_toSphere_funkHecke_fin_three x hg ⟨Y, hY⟩

/-- Off-diagonal ($i \ne j$) concentric spherical single-layer integral kernel between spheres
of radii $R_i \ne R_j$, written in normalized $S^2(0, 1)$ coordinates:
$$K^{\mathcal{S}}_{ij}(x, y) = \frac{R_j^2}{4\pi \|R_i x - R_j y\|}.$$ -/
def concentricSingleLayerKernel (R_i R_j : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  R_j ^ 2 / (4 * Real.pi * ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) -
    R_j • (y : EuclideanSpace ℝ (Fin 3))‖)

/-- Off-diagonal ($i \ne j$) concentric spherical double-layer integral kernel between spheres
of radii $R_i \ne R_j$ (normal on source $\Gamma_j$):
$$K^{\mathcal{D}}_{ij}(x, y) = \frac{R_j^2 \langle R_i x - R_j y, y\rangle}
{4\pi \|R_i x - R_j y\|^3}.$$ -/
def concentricDoubleLayerKernel (R_i R_j : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  R_j ^ 2 * ⟪R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ /
    (4 * Real.pi * ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) -
      R_j • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 3)

/-- Off-diagonal ($i \ne j$) concentric spherical adjoint double-layer integral kernel between
spheres of radii $R_i \ne R_j$ (normal on target $\Gamma_i$):
$$K^{\mathcal{D}^*}_{ij}(x, y) = -\frac{R_j^2 \langle R_i x - R_j y, x\rangle}
{4\pi \|R_i x - R_j y\|^3}.$$ -/
def concentricAdjointDoubleLayerKernel (R_i R_j : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  -(R_j ^ 2 * ⟪R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3)),
      x⟫_ℝ) /
    (4 * Real.pi * ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) -
      R_j • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 3)

/-- Off-diagonal ($i \ne j$) concentric spherical hypersingular integral kernel between spheres
of radii $R_i \ne R_j$:
$$K^{\mathcal{N}}_{ij}(x, y) = \frac{R_j^2}{4\pi} \left(
  \frac{\langle x, y\rangle}{\|R_i x - R_j y\|^3}
  - \frac{3\langle R_i x - R_j y, y\rangle \langle R_i x - R_j y, x\rangle}
    {\|R_i x - R_j y\|^5} \right).$$ -/
def concentricHypersingularKernel (R_i R_j : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  (R_j ^ 2 / (4 * Real.pi)) *
    (⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ /
      ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 3 -
      3 * ⟪R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ *
        ⟪R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ /
      ‖R_i • (x : EuclideanSpace ℝ (Fin 3)) - R_j • (y : EuclideanSpace ℝ (Fin 3))‖ ^ 5)

private lemma continuous_concentric_diff (R_i R_j : ℝ) :
    Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) - R_j • (p.2 : EuclideanSpace ℝ (Fin 3))) := by
  have h1 : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      R_i • (p.1 : EuclideanSpace ℝ (Fin 3))) :=
    (continuous_subtype_val.comp continuous_fst).const_smul R_i
  have h2 : Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      R_j • (p.2 : EuclideanSpace ℝ (Fin 3))) :=
    (continuous_subtype_val.comp continuous_snd).const_smul R_j
  exact h1.sub h2

private lemma continuous_concentric_dist_inv_pow {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) (k : ℕ) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (4 * Real.pi * ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ k)⁻¹ := by
  refine Continuous.inv₀
    (continuous_const.mul ((continuous_concentric_diff R_i R_j).norm.pow k)) fun p ↦ ?_
  exact mul_ne_zero (by positivity)
    (pow_ne_zero k (concentric_dist_pos_of_ne hRi hRj hne p.1 p.2).ne')

private lemma continuous_concentricSingleLayerKernel {R_i R_j : ℝ} (hRi : 0 ≤ R_i)
    (hRj : 0 ≤ R_j) (hne : R_i ≠ R_j) :
    Continuous (Function.uncurry (concentricSingleLayerKernel R_i R_j)) := by
  have heq : Function.uncurry (concentricSingleLayerKernel R_i R_j) = fun p ↦
      R_j ^ 2 * (4 * Real.pi * ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 1)⁻¹ := by
    ext p; simp only [Function.uncurry_def, concentricSingleLayerKernel, pow_one, div_eq_mul_inv]
  rw [heq]
  exact continuous_const.mul (continuous_concentric_dist_inv_pow hRi hRj hne 1)

private lemma continuous_concentricDoubleLayerKernel {R_i R_j : ℝ} (hRi : 0 ≤ R_i)
    (hRj : 0 ≤ R_j) (hne : R_i ≠ R_j) :
    Continuous (Function.uncurry (concentricDoubleLayerKernel R_i R_j)) := by
  have heq : Function.uncurry (concentricDoubleLayerKernel R_i R_j) = fun p ↦
      (R_j ^ 2 * ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) *
      (4 * Real.pi * ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 3)⁻¹ := by
    ext p; simp only [Function.uncurry_def, concentricDoubleLayerKernel, div_eq_mul_inv]
  rw [heq]
  have hnum : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      R_j ^ 2 * ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ :=
    continuous_const.mul ((continuous_concentric_diff R_i R_j).inner
      (continuous_subtype_val.comp continuous_snd))
  exact hnum.mul (continuous_concentric_dist_inv_pow hRi hRj hne 3)

private lemma continuous_concentricAdjointDoubleLayerKernel {R_i R_j : ℝ} (hRi : 0 ≤ R_i)
    (hRj : 0 ≤ R_j) (hne : R_i ≠ R_j) :
    Continuous (Function.uncurry (concentricAdjointDoubleLayerKernel R_i R_j)) := by
  have heq : Function.uncurry (concentricAdjointDoubleLayerKernel R_i R_j) = fun p ↦
      -(R_j ^ 2 * ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) *
      (4 * Real.pi * ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 3)⁻¹ := by
    ext p; simp only [Function.uncurry_def, concentricAdjointDoubleLayerKernel, div_eq_mul_inv]
  rw [heq]
  have hnum : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      -(R_j ^ 2 * ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :=
    (continuous_const.mul ((continuous_concentric_diff R_i R_j).inner
      (continuous_subtype_val.comp continuous_fst))).neg
  exact hnum.mul (continuous_concentric_dist_inv_pow hRi hRj hne 3)

private lemma continuous_concentricHypersingularKernel {R_i R_j : ℝ} (hRi : 0 ≤ R_i)
    (hRj : 0 ≤ R_j) (hne : R_i ≠ R_j) :
    Continuous (Function.uncurry (concentricHypersingularKernel R_i R_j)) := by
  have heq : Function.uncurry (concentricHypersingularKernel R_i R_j) = fun p ↦
      (R_j ^ 2 / (4 * Real.pi)) *
        (⟪(p.1 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ /
          ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
            R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 3 -
          (3 * ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
            R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
            ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
            R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) /
          ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
            R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 5) := by
    ext p; simp only [Function.uncurry_def, concentricHypersingularKernel]
  rw [heq]
  have hdiff := continuous_concentric_diff R_i R_j
  have hp3 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 3 := hdiff.norm.pow 3
  have hp5 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 5 := hdiff.norm.pow 5
  have ht1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟪(p.1 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ /
        ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
          R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 3 :=
    ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)).div hp3 fun p ↦
      pow_ne_zero 3 (concentric_dist_pos_of_ne hRi hRj hne p.1 p.2).ne'
  have ht2 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (3 * ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ *
        ⟪R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
        R_j • (p.2 : EuclideanSpace ℝ (Fin 3)), (p.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) /
        ‖R_i • (p.1 : EuclideanSpace ℝ (Fin 3)) -
          R_j • (p.2 : EuclideanSpace ℝ (Fin 3))‖ ^ 5 :=
    ((continuous_const.mul (hdiff.inner (continuous_subtype_val.comp continuous_snd))).mul
      (hdiff.inner (continuous_subtype_val.comp continuous_fst))).div hp5 fun p ↦
      pow_ne_zero 5 (concentric_dist_pos_of_ne hRi hRj hne p.1 p.2).ne'
  exact continuous_const.mul (ht1.sub ht2)

/-- Continuous single-layer block operator $\mathcal{S}_{ij} : L^2(S^2) \to L^2(S^2)$ on the
concentric spherical head model (`sphereSingleLayerL2Op (R i)` for $i = j$; Hilbert–Schmidt
smooth-kernel operator `continuousSphereIntegralCLM` for $i \ne j$). -/
def concentricSingleLayerL2Op {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hRmono : StrictMono R) (i j : Fin N) : UnitSphereL2 →L[ℝ] UnitSphereL2 :=
  if h : i = j then sphereSingleLayerL2Op (R i)
  else continuousSphereIntegralCLM (Function.uncurry (concentricSingleLayerKernel (R i) (R j)))
    (continuous_concentricSingleLayerKernel (hR0 i) (hR0 j) (hRmono.injective.ne h))

/-- Compactness of every off-diagonal single-layer block $\mathcal{S}_{ij}$ ($i \ne j$, Section 3.1,
`jcomp-template.tex:504–510`). -/
theorem isCompactOperator_concentricSingleLayerL2Op_of_ne {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    IsCompactOperator (concentricSingleLayerL2Op R hR0 hRmono i j) := by
  rw [concentricSingleLayerL2Op, dite_eq_right hij]
  exact isCompactOperator_continuousSphereIntegralCLM _ _

/-- Continuous double-layer block operator $\mathcal{D}_{ij} : L^2(S^2) \to L^2(S^2)$ on the
concentric spherical head model: `-MvPolynomial.sphereDoubleLayerOp` on $i = j$ and smooth-kernel
operator for $i \ne j$ (compact for ALL $i, j$). -/
def concentricDoubleLayerL2Op {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hRmono : StrictMono R) (i j : Fin N) : UnitSphereL2 →L[ℝ] UnitSphereL2 :=
  if h : i = j then -MvPolynomial.sphereDoubleLayerOp
  else continuousSphereIntegralCLM (Function.uncurry (concentricDoubleLayerKernel (R i) (R j)))
    (continuous_concentricDoubleLayerKernel (hR0 i) (hR0 j) (hRmono.injective.ne h))

/-- Compactness of `MvPolynomial.sphereDoubleLayerOp` on $L^2(S^2)$ via
`lp.isCompactOperator_diagonalCLM` intertwined by `repr_neg_sphereDoubleLayerOp`. -/
theorem isCompactOperator_sphereDoubleLayerOp :
    IsCompactOperator MvPolynomial.sphereDoubleLayerOp := by
  let w : SphericalHarmonicIdx → ℝ := fun idx ↦ -(1 / (2 * (2 * (idx.1 : ℝ) + 1)))
  have hw : ∀ idx, |w idx| ≤ (1 / 2 : ℝ) := fun idx ↦ by
    rw [abs_neg, abs_of_pos (by positivity)]
    have : (1 : ℝ) ≤ 2 * (idx.1 : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ idx.1 from Nat.cast_nonneg _]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  let d : lp (fun _ : SphericalHarmonicIdx ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty ⟨1 / 2, by rintro _ ⟨idx, rfl⟩; exact hw idx⟩⟩
  have hcomp_trace : IsCompactOperator sphereDoubleLayerTraceOp := by
    rw [show sphereDoubleLayerTraceOp = lp.diagonalCLM (p := 2) d from by
      ext x i; simp [lp.diagonalCLM_apply, w, d]]
    refine lp.isCompactOperator_diagonalCLM d ?_
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨D, hD⟩ := exists_nat_gt (1 / (4 * ε))
    rw [Filter.eventually_cofinite]
    refine (finite_sphericalHarmonicIdx_fst_lt D).subset fun idx hnot ↦ ?_
    by_contra hlt
    have hge : D ≤ idx.1 := Nat.le_of_not_lt hlt
    have h1 : (1 / (4 * ε) : ℝ) < idx.1 := hD.trans_le (Nat.cast_le.mpr hge)
    have hpos : (0 : ℝ) < 2 * (2 * (idx.1 : ℝ) + 1) := by positivity
    have hlt_ε : |w idx| < ε := by
      dsimp only [w]
      rw [abs_neg, abs_of_pos (by positivity), div_lt_iff₀ hpos]
      have : 1 < 4 * ε * (idx.1 : ℝ) := by
        calc 1 = 4 * ε * (1 / (4 * ε)) := by field_simp [hε.ne']
          _ < 4 * ε * (idx.1 : ℝ) := mul_lt_mul_of_pos_left h1 (by positivity)
      nlinarith [show (0 : ℝ) ≤ idx.1 from Nat.cast_nonneg _]
    exact hnot (by simpa [d, w, Real.dist_eq, sub_zero, Real.norm_eq_abs,
      dist_zero_right] using hlt_ε)
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  let L₁ : UnitSphereL2 →L[ℝ] SphericalTraceSeq := b.repr.toLinearIsometry.toContinuousLinearMap
  let L₂ : SphericalTraceSeq →L[ℝ] UnitSphereL2 :=
    b.repr.symm.toLinearIsometry.toContinuousLinearMap
  have hinter : -MvPolynomial.sphereDoubleLayerOp =
      L₂.comp (sphereDoubleLayerTraceOp.comp L₁) := by
    ext1 f
    exact (b.repr.symm_apply_apply _).symm.trans
      (congrArg b.repr.symm (repr_neg_sphereDoubleLayerOp f))
  have hcomp_neg : IsCompactOperator (-MvPolynomial.sphereDoubleLayerOp) := by
    rw [hinter]
    exact (hcomp_trace.comp_clm L₁).clm_comp L₂
  have heq : (MvPolynomial.sphereDoubleLayerOp : UnitSphereL2 → UnitSphereL2) =
      -⇑(-MvPolynomial.sphereDoubleLayerOp) := by
    ext x; simp
  rw [heq]
  exact hcomp_neg.neg

/-- Compactness of every double-layer block $\mathcal{D}_{ij}$ for ALL $i, j$ (Section 3.1,
`jcomp-template.tex:504`). -/
theorem isCompactOperator_concentricDoubleLayerL2Op {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) (i j : Fin N) :
    IsCompactOperator (concentricDoubleLayerL2Op R hR0 hRmono i j) := by
  rw [concentricDoubleLayerL2Op]
  split_ifs
  · exact isCompactOperator_sphereDoubleLayerOp.neg
  · exact isCompactOperator_continuousSphereIntegralCLM _ _

/-- Continuous adjoint double-layer block operator $\mathcal{D}^*_{ij} : L^2(S^2) \to L^2(S^2)$
(compact for ALL $i, j$). -/
def concentricAdjointDoubleLayerL2Op {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hRmono : StrictMono R) (i j : Fin N) : UnitSphereL2 →L[ℝ] UnitSphereL2 :=
  if h : i = j then -MvPolynomial.sphereDoubleLayerOp
  else continuousSphereIntegralCLM
    (Function.uncurry (concentricAdjointDoubleLayerKernel (R i) (R j)))
    (continuous_concentricAdjointDoubleLayerKernel (hR0 i) (hR0 j) (hRmono.injective.ne h))

/-- Compactness of every adjoint double-layer block $\mathcal{D}^*_{ij}$ for ALL $i, j$
(Section 3.1, `jcomp-template.tex:504`). -/
theorem isCompactOperator_concentricAdjointDoubleLayerL2Op {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) (i j : Fin N) :
    IsCompactOperator (concentricAdjointDoubleLayerL2Op R hR0 hRmono i j) := by
  rw [concentricAdjointDoubleLayerL2Op]
  split_ifs
  · exact isCompactOperator_sphereDoubleLayerOp.neg
  · exact isCompactOperator_continuousSphereIntegralCLM _ _

/-- Off-diagonal ($i \ne j$) concentric spherical hypersingular operator $\mathcal{N}_{ij}$ on
$L^2(S^2)$, compact since its kernel `concentricHypersingularKernel (R i) (R j)` is continuous on
the compact product $S^2 \times S^2$ whenever $R_i \ne R_j$ (Section 3.1, lines 504–505). -/
def concentricHypersingularOffDiagL2Op {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) : UnitSphereL2 →L[ℝ] UnitSphereL2 :=
  continuousSphereIntegralCLM (Function.uncurry (concentricHypersingularKernel (R i) (R j)))
    (continuous_concentricHypersingularKernel (hR0 i) (hR0 j) (hRmono.injective.ne hij))

theorem isCompactOperator_concentricHypersingularOffDiagL2Op {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    IsCompactOperator (concentricHypersingularOffDiagL2Op R hR0 hRmono hij) :=
  isCompactOperator_continuousSphereIntegralCLM _ _

/-- Unitary Hilbert-basis conjugation sending a bounded operator on `UnitSphereL2` to
`SphericalTraceSeq →L[ℝ] SphericalTraceSeq`. -/
def sphereL2ToTraceCLM (T : UnitSphereL2 →L[ℝ] UnitSphereL2) :
    SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  b.repr.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp b.repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem isCompactOperator_sphereL2ToTraceCLM {T : UnitSphereL2 →L[ℝ] UnitSphereL2}
    (hT : IsCompactOperator T) : IsCompactOperator (sphereL2ToTraceCLM T) := by
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  exact (hT.comp_clm b.repr.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    b.repr.toLinearIsometry.toContinuousLinearMap

private lemma hilbertBasis_repr_comp_diag {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)
    (T : H →L[ℝ] H) (d : ι → ℝ) (hmode : ∀ j : ι, T (b j) = d j • b j)
    (v : lp (fun _ : ι ↦ ℝ) 2) (idx : ι) :
    b.repr (T (b.repr.symm v)) idx = d idx * v idx := by
  have htsum := ((b.hasSum_repr (b.repr.symm v)).mapL
    ((innerSL ℝ (b idx)).comp T)).tsum_eq
  rw [tsum_eq_single idx] at htsum
  · simp only [ContinuousLinearMap.comp_apply, map_smul, hmode idx, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, b.orthonormal.1 idx, one_pow, mul_one, smul_eq_mul,
      LinearIsometryEquiv.apply_symm_apply] at htsum
    rw [HilbertBasis.repr_apply_apply, ← htsum, mul_comm]
  · intro j hj
    simp only [ContinuousLinearMap.comp_apply, map_smul, hmode j, innerSL_apply_apply,
      b.orthonormal.2 hj.symm, smul_zero]

private lemma sphereL2ToTraceCLM_apply_of_modal
    (T : UnitSphereL2 →L[ℝ] UnitSphereL2) (μ : ℕ → ℝ)
    (hT : ∀ (n : ℕ) (f : UnitSphereL2),
      f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) n → T f = μ n • f)
    (v : SphericalTraceSeq) (idx : SphericalHarmonicIdx) :
    sphereL2ToTraceCLM T v idx = μ idx.1 * v idx := by
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin 3)
  have hmode : ∀ j : SphericalHarmonicIdx, T (b j) = μ j.1 • b j := fun j ↦
    hT j.1 (b j) (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem j)
  exact hilbertBasis_repr_comp_diag b T (fun j ↦ μ j.1) hmode v idx

/-- Sobolev embedding weight $\Lambda^{-1/2} : \ell^2 \to \ell^2$ on `SphericalTraceSeq` with
modal multiplier $(2l + 1)^{-1/2}$ (bounded by $1$), representing both $H^{1/2}(S^2) \hookrightarrow
L^2(S^2)$ and $L^2(S^2) \hookrightarrow H^{-1/2}(S^2)$ in Sobolev-weighted trace coordinates. -/
def sobolevNegHalfWeightCLM : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  MvPolynomial.lpDiagMulOp (fun idx : SphericalHarmonicIdx ↦
      (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹)
    zero_le_one fun idx ↦ by
      rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
        linarith [show (0 : ℝ) ≤ idx.1 from Nat.cast_nonneg idx.1]))

@[simp, grind =]
theorem sobolevNegHalfWeightCLM_apply (v : SphericalTraceSeq) (idx : SphericalHarmonicIdx) :
    sobolevNegHalfWeightCLM v idx = (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ * v idx := by
  rw [sobolevNegHalfWeightCLM, MvPolynomial.lpDiagMulOp_apply]

/-- Diagonal hypersingular operator $\mathcal{N}_{ii}$ on a sphere of radius $R_i$ in
Sobolev-weighted $H^{1/2} \to H^{-1/2}$ trace coordinates (`SphericalTraceSeq`), with multiplier
$-\frac{l(l+1)}{R_i(2l+1)^2}$ (`-sphereNegHypersingularTraceOp R_i`). -/
def concentricHypersingularDiagTraceOp (R_i : ℝ) : SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  -sphereNegHypersingularTraceOp R_i

theorem concentricHypersingularDiagTraceOp_apply (R_i : ℝ) (v : SphericalTraceSeq)
    (idx : SphericalHarmonicIdx) :
    concentricHypersingularDiagTraceOp R_i v idx =
      -((idx.1 : ℝ) * ((idx.1 : ℝ) + 1) / (R_i * (2 * (idx.1 : ℝ) + 1) ^ 2)) * v idx := by
  rw [concentricHypersingularDiagTraceOp, neg_apply, lp.coeFn_neg,
    Pi.neg_apply, sphereNegHypersingularTraceOp_apply]; ring

/-- Off-diagonal ($i \ne j$) concentric spherical hypersingular operator $\mathcal{N}_{ij}$ in
Sobolev-weighted $H^{1/2} \to H^{-1/2}$ trace coordinates (`SphericalTraceSeq`), formed by
sandwiching the $L^2$ operator between `sobolevNegHalfWeightCLM` on both sides. -/
def concentricHypersingularOffDiagTraceOp {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  sobolevNegHalfWeightCLM.comp
    ((sphereL2ToTraceCLM (concentricHypersingularOffDiagL2Op R hR0 hRmono hij)).comp
      sobolevNegHalfWeightCLM)

/-- Compactness of the Sobolev-scaled off-diagonal hypersingular operator
`concentricHypersingularOffDiagTraceOp`. -/
theorem isCompactOperator_concentricHypersingularOffDiagTraceOp {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    IsCompactOperator (concentricHypersingularOffDiagTraceOp R hR0 hRmono hij) :=
  ((isCompactOperator_sphereL2ToTraceCLM
      (isCompactOperator_concentricHypersingularOffDiagL2Op R hR0 hRmono hij)).comp_clm
    sobolevNegHalfWeightCLM).clm_comp sobolevNegHalfWeightCLM

private lemma sobolevNegHalfWeightCLM_comm_of_modal
    (T : UnitSphereL2 →L[ℝ] UnitSphereL2) (μ : ℕ → ℝ)
    (hT : ∀ (n : ℕ) (f : UnitSphereL2),
      f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) n → T f = μ n • f) :
    sobolevNegHalfWeightCLM.comp (sphereL2ToTraceCLM T) =
      (sphereL2ToTraceCLM T).comp sobolevNegHalfWeightCLM := by
  ext v idx
  simp only [ContinuousLinearMap.comp_apply, sobolevNegHalfWeightCLM_apply,
    sphereL2ToTraceCLM_apply_of_modal T μ hT]
  ring

/-- Exact commutation $\Lambda^{-1/2} \mathcal{D}_{ij} = \mathcal{D}_{ij} \Lambda^{-1/2}$ for all
$i, j$, showing that $\Lambda^{+1/2} \mathcal{D}_{ij} \Lambda^{-1/2} = \mathcal{D}_{ij}$ in
Sobolev-weighted $H^{1/2} \to H^{1/2}$ trace coordinates. -/
theorem sobolevNegHalfWeightCLM_comp_concentricDoubleLayerTraceOp {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) (i j : Fin N) :
    sobolevNegHalfWeightCLM.comp
        (sphereL2ToTraceCLM (concentricDoubleLayerL2Op R hR0 hRmono i j)) =
      (sphereL2ToTraceCLM (concentricDoubleLayerL2Op R hR0 hRmono i j)).comp
        sobolevNegHalfWeightCLM := by
  by_cases hij : i = j
  · refine sobolevNegHalfWeightCLM_comm_of_modal _
      (fun n ↦ -(1 / (2 * (2 * (n : ℝ) + 1)))) fun n f hf ↦ ?_
    rw [concentricDoubleLayerL2Op, dite_eq_left hij, neg_apply,
      MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hf, neg_smul]
  · let g : ℝ → ℝ := fun t ↦
      R j ^ 2 * (R i * t - R j) /
        (4 * Real.pi * (Real.sqrt (R i ^ 2 - 2 * R i * R j * t + R j ^ 2)) ^ 3)
    have hne : R i ≠ R j := hRmono.injective.ne hij
    have hg : IntervalIntegrable g volume (-1) 1 :=
      intervalIntegrable_concentric_profile (hR0 i) (hR0 j) hne
        (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)) 3
    refine sobolevNegHalfWeightCLM_comm_of_modal _ (fun n ↦ MvPolynomial.funkHeckeEigenvalue n g)
      fun n f hf ↦ ?_
    rw [concentricDoubleLayerL2Op, dite_eq_right hij]
    refine continuousSphereIntegralCLM_apply_of_zonal _ _ g hg (fun x y ↦ ?_) hf
    simp only [Function.uncurry_def, concentricDoubleLayerKernel, g,
      concentric_norm_eq_sqrt (R i) (R j) x y]
    have hinner : ⟪R i • (x : EuclideanSpace ℝ (Fin 3)) - R j • (y : EuclideanSpace ℝ (Fin 3)),
        (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        R i * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ - R j := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow, mul_one]
    rw [hinner]

/-- Exact commutation $\Lambda^{-1/2} \mathcal{D}^*_{ij} = \mathcal{D}^*_{ij} \Lambda^{-1/2}$ for
all $i, j$, showing that $\Lambda^{-1/2} \mathcal{D}^*_{ij} \Lambda^{+1/2} = \mathcal{D}^*_{ij}$
in Sobolev-weighted $H^{-1/2} \to H^{-1/2}$ trace coordinates. -/
theorem sobolevNegHalfWeightCLM_comp_concentricAdjointDoubleLayerTraceOp {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) (i j : Fin N) :
    sobolevNegHalfWeightCLM.comp
        (sphereL2ToTraceCLM (concentricAdjointDoubleLayerL2Op R hR0 hRmono i j)) =
      (sphereL2ToTraceCLM (concentricAdjointDoubleLayerL2Op R hR0 hRmono i j)).comp
        sobolevNegHalfWeightCLM := by
  by_cases hij : i = j
  · refine sobolevNegHalfWeightCLM_comm_of_modal _
      (fun n ↦ -(1 / (2 * (2 * (n : ℝ) + 1)))) fun n f hf ↦ ?_
    rw [concentricAdjointDoubleLayerL2Op, dite_eq_left hij, neg_apply,
      MvPolynomial.sphereDoubleLayerOp_apply_of_mem_sphericalHarmonic hf, neg_smul]
  · let g : ℝ → ℝ := fun t ↦
      -(R j ^ 2 * (R i - R j * t)) /
        (4 * Real.pi * (Real.sqrt (R i ^ 2 - 2 * R i * R j * t + R j ^ 2)) ^ 3)
    have hne : R i ≠ R j := hRmono.injective.ne hij
    have hg : IntervalIntegrable g volume (-1) 1 :=
      intervalIntegrable_concentric_profile (hR0 i) (hR0 j) hne
        ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).neg) 3
    refine sobolevNegHalfWeightCLM_comm_of_modal _ (fun n ↦ MvPolynomial.funkHeckeEigenvalue n g)
      fun n f hf ↦ ?_
    rw [concentricAdjointDoubleLayerL2Op, dite_eq_right hij]
    refine continuousSphereIntegralCLM_apply_of_zonal _ _ g hg (fun x y ↦ ?_) hf
    simp only [Function.uncurry_def, concentricAdjointDoubleLayerKernel, g,
      concentric_norm_eq_sqrt (R i) (R j) x y]
    have hinner : ⟪R i • (x : EuclideanSpace ℝ (Fin 3)) - R j • (y : EuclideanSpace ℝ (Fin 3)),
        (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        R i - R j * ⟪(x : EuclideanSpace ℝ (Fin 3)), y⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow, mul_one,
        real_inner_comm (y : EuclideanSpace ℝ (Fin 3))]
    rw [hinner]

/-- Exact $H^{-1/2} \to H^{1/2}$ Sobolev intertwining for the diagonal single-layer operator
`sphereSingleLayerTraceOp R_i`:
$$\Lambda^{-1/2} \circ \mathcal{S}^{\mathrm{trace}}_{R_i} \circ \Lambda^{-1/2} =
  \mathcal{S}^{L^2}_{R_i}.$$ -/
theorem sobolev_intertwine_sphereSingleLayerDiag (R_i : ℝ) :
    sobolevNegHalfWeightCLM.comp
        ((sphereSingleLayerTraceOp R_i).comp sobolevNegHalfWeightCLM) =
      sphereL2ToTraceCLM (sphereSingleLayerL2Op R_i) := by
  ext v idx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sobolevNegHalfWeightCLM_apply, sphereSingleLayerTraceOp_apply, sobolevNegHalfWeightCLM_apply,
    sphereL2ToTraceCLM_apply_of_modal (sphereSingleLayerL2Op R_i)
      (fun n ↦ R_i / (2 * (n : ℝ) + 1))
      (fun _ _ hf ↦ sphereSingleLayerL2Op_apply_of_mem_sphericalHarmonic R_i hf)]
  have hsq : (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ * (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ =
      (2 * (idx.1 : ℝ) + 1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ *
        (R_i * ((Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ * v idx))
      = R_i * ((Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ *
          (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹) * v idx := by ring
    _ = R_i / (2 * (idx.1 : ℝ) + 1) * v idx := by rw [hsq, div_eq_mul_inv]

private lemma concentric_max_pos {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) : 0 < max R_i R_j := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]; linarith
  · rw [max_eq_left h.le]; linarith

private lemma concentric_min_div_max_nonneg {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) : 0 ≤ min R_i R_j / max R_i R_j :=
  div_nonneg (le_min hRi hRj) (concentric_max_pos hRi hRj hne).le

private lemma concentric_min_div_max_lt_one {R_i R_j : ℝ} (hRi : 0 ≤ R_i) (hRj : 0 ≤ R_j)
    (hne : R_i ≠ R_j) : min R_i R_j / max R_i R_j < 1 := by
  rw [div_lt_one (concentric_max_pos hRi hRj hne)]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  · rw [min_eq_right h.le, max_eq_left h.le]; exact h

/-- Off-diagonal ($i \ne j$) concentric spherical single-layer operator $\mathcal{S}_{ij}$ in
Sobolev-weighted $H^{-1/2} \to H^{1/2}$ trace coordinates (`SphericalTraceSeq`), with modal
multiplier
$$\frac{R_j^2}{\max(R_i, R_j)} \left(\frac{\min(R_i, R_j)}{\max(R_i, R_j)}\right)^l.$$ -/
def concentricSingleLayerOffDiagTraceOp {N : ℕ} (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    SphericalTraceSeq →L[ℝ] SphericalTraceSeq :=
  MvPolynomial.lpDiagMulOp
    (fun idx : SphericalHarmonicIdx ↦
      (R j ^ 2 / max (R i) (R j)) * (min (R i) (R j) / max (R i) (R j)) ^ idx.1)
    (div_nonneg (sq_nonneg _) (concentric_max_pos (hR0 i) (hR0 j) (hRmono.injective.ne hij)).le)
    fun idx ↦ by
      have hne : R i ≠ R j := hRmono.injective.ne hij
      have hC0 : 0 ≤ R j ^ 2 / max (R i) (R j) :=
        div_nonneg (sq_nonneg _) (concentric_max_pos (hR0 i) (hR0 j) hne).le
      have hr0 : 0 ≤ min (R i) (R j) / max (R i) (R j) :=
        concentric_min_div_max_nonneg (hR0 i) (hR0 j) hne
      have hr1 : min (R i) (R j) / max (R i) (R j) ≤ 1 :=
        (concentric_min_div_max_lt_one (hR0 i) (hR0 j) hne).le
      rw [abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hr0 _))]
      exact mul_le_of_le_one_right hC0 (pow_le_one₀ hr0 hr1)

@[simp, grind =]
theorem concentricSingleLayerOffDiagTraceOp_apply {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j)
    (v : SphericalTraceSeq) (idx : SphericalHarmonicIdx) :
    concentricSingleLayerOffDiagTraceOp R hR0 hRmono hij v idx =
      (R j ^ 2 / max (R i) (R j)) *
        (min (R i) (R j) / max (R i) (R j)) ^ idx.1 * v idx := by
  rw [concentricSingleLayerOffDiagTraceOp, MvPolynomial.lpDiagMulOp_apply]

/-- Compactness of the Sobolev-scaled off-diagonal single-layer trace operator
`concentricSingleLayerOffDiagTraceOp` via `lp.isCompactOperator_diagonalCLM` and geometric decay
of $(\min(R_i, R_j) / \max(R_i, R_j))^l \to 0$. -/
theorem isCompactOperator_concentricSingleLayerOffDiagTraceOp {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    IsCompactOperator (concentricSingleLayerOffDiagTraceOp R hR0 hRmono hij) := by
  have hne : R i ≠ R j := hRmono.injective.ne hij
  let C : ℝ := R j ^ 2 / max (R i) (R j)
  let r : ℝ := min (R i) (R j) / max (R i) (R j)
  have hC0 : 0 ≤ C := div_nonneg (sq_nonneg _) (concentric_max_pos (hR0 i) (hR0 j) hne).le
  have hr0 : 0 ≤ r := concentric_min_div_max_nonneg (hR0 i) (hR0 j) hne
  have hr1 : r < 1 := concentric_min_div_max_lt_one (hR0 i) (hR0 j) hne
  let w : SphericalHarmonicIdx → ℝ := fun idx ↦ C * r ^ idx.1
  have hw : ∀ idx, |w idx| ≤ C := fun idx ↦ by
    rw [abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hr0 _))]
    exact mul_le_of_le_one_right hC0 (pow_le_one₀ hr0 hr1.le)
  let d : lp (fun _ : SphericalHarmonicIdx ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty ⟨C, by rintro _ ⟨idx, rfl⟩; exact hw idx⟩⟩
  rw [show concentricSingleLayerOffDiagTraceOp R hR0 hRmono hij = lp.diagonalCLM (p := 2) d from by
    ext v idx; simp [lp.diagonalCLM_apply, d, w, C, r]]
  refine lp.isCompactOperator_diagonalCLM d ?_
  have htend : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D, hD⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  rw [Filter.eventually_cofinite]
  refine (finite_sphericalHarmonicIdx_fst_lt D).subset fun idx hnot ↦ ?_
  by_contra hlt
  have hge : D ≤ idx.1 := Nat.le_of_not_lt hlt
  exact hnot (by simpa [d, w, dist_zero_right, Real.norm_eq_abs] using hD idx.1 hge)

/-- Exact $H^{-1/2} \to H^{1/2}$ Sobolev intertwining for every off-diagonal single-layer block
$\mathcal{S}_{ij}$ ($i \ne j$), proved via the 3D Funk–Hecke theorem
`MvPolynomial.integral_toSphere_funkHecke_fin_three` and the Legendre generating-function integral
`MvPolynomial.integral_legendre_inv_sqrt_gen`:
$$\Lambda^{-1/2} \circ \mathcal{S}^{\mathrm{trace}}_{ij} \circ \Lambda^{-1/2} =
  \mathcal{S}^{L^2}_{ij}.$$ -/
theorem sobolev_intertwine_concentricSingleLayerOffDiag {N : ℕ} (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) {i j : Fin N} (hij : i ≠ j) :
    sobolevNegHalfWeightCLM.comp
        ((concentricSingleLayerOffDiagTraceOp R hR0 hRmono hij).comp sobolevNegHalfWeightCLM) =
      sphereL2ToTraceCLM (concentricSingleLayerL2Op R hR0 hRmono i j) := by
  have hne : R i ≠ R j := hRmono.injective.ne hij
  let a : ℝ := min (R i) (R j)
  let b : ℝ := max (R i) (R j)
  let r : ℝ := a / b
  have hb_pos : 0 < b := concentric_max_pos (hR0 i) (hR0 j) hne
  have hr0 : 0 ≤ r := concentric_min_div_max_nonneg (hR0 i) (hR0 j) hne
  have hr1 : r < 1 := concentric_min_div_max_lt_one (hR0 i) (hR0 j) hne
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  let g : ℝ → ℝ := fun t ↦
    R j ^ 2 / (4 * Real.pi * Real.sqrt (R i ^ 2 - 2 * R i * R j * t + R j ^ 2))
  have hg : IntervalIntegrable g volume (-1) 1 := by
    simpa only [pow_one] using
      intervalIntegrable_concentric_profile (hR0 i) (hR0 j) hne continuous_const 1
  have hsqrt : ∀ t : ℝ,
      Real.sqrt (R i ^ 2 - 2 * R i * R j * t + R j ^ 2) =
        b * Real.sqrt (1 - 2 * r * t + r ^ 2) := fun t ↦ by
    have hab_sum : R i ^ 2 + R j ^ 2 = a ^ 2 + b ^ 2 := by
      rcases le_total (R i) (R j) with h | h
      · simp only [a, b, min_eq_left h, max_eq_right h]
      · simp only [a, b, min_eq_right h, max_eq_left h]; ring
    have hab_mul : R i * R j = a * b := by
      rcases le_total (R i) (R j) with h | h
      · simp only [a, b, min_eq_left h, max_eq_right h]
      · simp only [a, b, min_eq_right h, max_eq_left h]; ring
    have hbr : b * r = a := mul_div_cancel₀ a hb_pos.ne'
    have hquad : R i ^ 2 - 2 * R i * R j * t + R j ^ 2 = b ^ 2 * (1 - 2 * r * t + r ^ 2) := by
      have h1 : b ^ 2 * r ^ 2 = a ^ 2 := by rw [← mul_pow, hbr]
      have h2 : b ^ 2 * r = a * b := by
        calc b ^ 2 * r = b * (b * r) := by ring
          _ = b * a := by rw [hbr]
          _ = a * b := mul_comm _ _
      calc R i ^ 2 - 2 * R i * R j * t + R j ^ 2
          = (R i ^ 2 + R j ^ 2) - 2 * (R i * R j) * t := by ring
        _ = (a ^ 2 + b ^ 2) - 2 * (a * b) * t := by rw [hab_sum, hab_mul]
        _ = (b ^ 2 * r ^ 2 + b ^ 2) - 2 * (b ^ 2 * r) * t := by rw [← h1, ← h2]
        _ = b ^ 2 * (1 - 2 * r * t + r ^ 2) := by ring
    rw [hquad, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_pos.le]
  have hfhe : ∀ n : ℕ, MvPolynomial.funkHeckeEigenvalue n g =
      (R j ^ 2 / b) * r ^ n / (2 * (n : ℝ) + 1) := fun n ↦ by
    rw [MvPolynomial.funkHeckeEigenvalue_def]
    have hfun : (fun t : ℝ ↦ (Polynomial.legendre n).eval t * g t) =
        fun t ↦ (R j ^ 2 / (4 * Real.pi * b)) *
          ((Polynomial.legendre n).eval t / Real.sqrt (1 - 2 * r * t + r ^ 2)) := by
      ext t; dsimp only [g]; rw [hsqrt t]; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      MvPolynomial.integral_legendre_inv_sqrt_gen n hr_abs]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpi, hb_pos.ne', hden]
    ring
  have hmodal : ∀ (n : ℕ) (f : UnitSphereL2),
      f ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) n →
        concentricSingleLayerL2Op R hR0 hRmono i j f =
          ((R j ^ 2 / b) * r ^ n / (2 * (n : ℝ) + 1)) • f := fun n f hf ↦ by
    rw [concentricSingleLayerL2Op, dite_eq_right hij, ← hfhe n]
    refine continuousSphereIntegralCLM_apply_of_zonal _ _ g hg (fun x y ↦ ?_) hf
    simp only [Function.uncurry_def, concentricSingleLayerKernel, g,
      concentric_norm_eq_sqrt (R i) (R j) x y]
  ext v idx
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sobolevNegHalfWeightCLM_apply, concentricSingleLayerOffDiagTraceOp_apply,
    sobolevNegHalfWeightCLM_apply,
    sphereL2ToTraceCLM_apply_of_modal _ _ hmodal]
  have hsq : (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ * (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ =
      (2 * (idx.1 : ℝ) + 1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ *
        ((R j ^ 2 / max (R i) (R j)) * (min (R i) (R j) / max (R i) (R j)) ^ idx.1 *
          ((Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ * v idx))
      = ((R j ^ 2 / b) * r ^ idx.1) *
          ((Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹ *
            (Real.sqrt (2 * (idx.1 : ℝ) + 1))⁻¹) * v idx := by dsimp only [a, b, r]; ring
    _ = (R j ^ 2 / b) * r ^ idx.1 / (2 * (idx.1 : ℝ) + 1) * v idx := by
        rw [hsq]; simp only [div_eq_mul_inv]

/-- Exterior-flux-eliminated ambient block space `WithLp 2 (PiLp 2 X × PiLp 2 Y)` for the
$(2N - 1)$-block operator $\mathcal{Z}$ in Section 2.3 (`jcomp-template.tex:396`) and Eqs.
(472), (508), (530–537), where `X : Fin N → Type*` carries potential traces on all $N$ interfaces
and `Y : Fin (N - 1) → Type*` carries flux traces on the $N - 1$ interior interfaces. -/
abbrev SymmTraceBlockSpace (N : ℕ) (X : Fin N → Type*) (Y : Fin (N - 1) → Type*) : Type _ :=
  WithLp 2 (PiLp 2 X × PiLp 2 Y)

/-- Coefficient-weighted tridiagonal off-diagonal hypersingular block entry $\mathcal{N}_b^{ij}$
(Eq. 480) for $i, j \in \mathrm{Fin}\,N$. -/
def symmNOffDiagEntry {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin (N + 1) → ℝ)
    (Noff : ∀ i j : Fin N, i ≠ j → E →L[ℝ] E) (i j : Fin N) : E →L[ℝ] E :=
  if h : i = j then 0
  else if i.1 + 1 = j.1 then -(σ (Fin.castSucc j)) • Noff i j h
  else if j.1 + 1 = i.1 then -(σ (Fin.castSucc i)) • Noff i j h
  else 0

/-- Coefficient-weighted tridiagonal single-layer off-diagonal block entry $\mathcal{S}_b^{ij}$
(Eq. 497, exterior flux eliminated per Eq. 536) for $i, j \in \mathrm{Fin}\,(N - 1)$, strictly
avoiding `Fin.last N`. -/
def symmSOffDiagEntry {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin (N + 1) → ℝ)
    (S : ∀ i j : Fin N, i ≠ j → E →L[ℝ] E) (i j : Fin (N - 1)) : E →L[ℝ] E :=
  if h : i = j then 0
  else if i.1 + 1 = j.1 then
    -(σ ⟨j.1, by omega⟩)⁻¹ •
      S ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun heq ↦ h (Fin.ext (Fin.mk.inj heq)))
  else if j.1 + 1 = i.1 then
    -(σ ⟨i.1, by omega⟩)⁻¹ •
      S ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun heq ↦ h (Fin.ext (Fin.mk.inj heq)))
  else 0

/-- Coefficient-weighted tridiagonal adjoint double-layer block entry $\mathcal{D}_b^{*ij}$
(Eq. 487, exterior flux eliminated) for $i \in \mathrm{Fin}\,N$ and
$j \in \mathrm{Fin}\,(N - 1)$. -/
def symmDstarEntry {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dstar : Fin N → Fin N → E →L[ℝ] E) (i : Fin N) (j : Fin (N - 1)) : E →L[ℝ] E :=
  if i.1 = j.1 then (-2 : ℝ) • Dstar i ⟨j.1, by omega⟩
  else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then Dstar i ⟨j.1, by omega⟩
  else 0

/-- Coefficient-weighted tridiagonal double-layer block entry $\mathcal{D}_b^{ij}$ (Eq. 492,
exterior flux eliminated) for $i \in \mathrm{Fin}\,(N - 1)$ and $j \in \mathrm{Fin}\,N$. -/
def symmDEntry {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Fin N → Fin N → E →L[ℝ] E) (i : Fin (N - 1)) (j : Fin N) : E →L[ℝ] E :=
  if i.1 = j.1 then (-2 : ℝ) • D ⟨i.1, by omega⟩ j
  else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then D ⟨i.1, by omega⟩ j
  else 0

/-- Diagonal block principal operator in uniform Sobolev $H^{1/2} \oplus H^{-1/2} \to H^{-1/2}
\oplus H^{1/2}$ trace coordinates (`SphericalTraceSeq`) with exterior flux eliminated:
$$\mathrm{diag}\bigl((\sigma_1 + \sigma_2)\mathcal{N}_{11}, \dots,
  (\sigma_N + \sigma_{N+1})\mathcal{N}_{NN},
  (\sigma_1^{-1} + \sigma_2^{-1})\mathcal{S}_{11}, \dots,
  (\sigma_{N-1}^{-1} + \sigma_N^{-1})\mathcal{S}_{N-1,N-1}\bigr).$$ -/
def continuousSymmetricDiagTraceCLM {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ) :
    SymmTraceBlockSpace N (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) →L[ℝ]
      SymmTraceBlockSpace N (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) :=
  diagBlockCLM
    (piBlockCLM fun i j ↦
      if i = j then (σ i.castSucc + σ i.succ) • concentricHypersingularDiagTraceOp (R i) else 0)
    (piBlockCLM fun (i j : Fin (N - 1)) ↦
      if i = j then
        ((σ ⟨i.1, by omega⟩)⁻¹ + (σ ⟨i.1 + 1, by omega⟩)⁻¹) •
          sphereSingleLayerTraceOp (R ⟨i.1, by omega⟩)
      else 0)

theorem continuousSymmetricDiagTraceCLM_def {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ) :
    continuousSymmetricDiagTraceCLM σ R =
      diagBlockCLM
        (piBlockCLM fun i j ↦
          if i = j then (σ i.castSucc + σ i.succ) • concentricHypersingularDiagTraceOp (R i)
          else 0)
        (piBlockCLM fun (i j : Fin (N - 1)) ↦
          if i = j then
            ((σ ⟨i.1, by omega⟩)⁻¹ + (σ ⟨i.1 + 1, by omega⟩)⁻¹) •
              sphereSingleLayerTraceOp (R ⟨i.1, by omega⟩)
          else 0) := by rfl

/-- Compact off-diagonal / double-layer remainder $\mathcal{K}_{\mathcal{Z}}$ in Eq. (508)
(`jcomp-template.tex:507–512`) on concentric spherical boundaries `R : Fin N → ℝ` in
exterior-flux-eliminated `UnitSphereL2` block coordinates. -/
def continuousSymmetricK_Z {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) :
    SymmTraceBlockSpace N (fun _ ↦ UnitSphereL2) (fun _ ↦ UnitSphereL2) →L[ℝ]
      SymmTraceBlockSpace N (fun _ ↦ UnitSphereL2) (fun _ ↦ UnitSphereL2) :=
  twoByTwoBlockCLM
    (piBlockCLM (symmNOffDiagEntry σ fun _ _ hij ↦
      concentricHypersingularOffDiagL2Op R hR0 hRmono hij))
    (piBlockCLM (symmDstarEntry (concentricAdjointDoubleLayerL2Op R hR0 hRmono)))
    (piBlockCLM (symmDEntry (concentricDoubleLayerL2Op R hR0 hRmono)))
    (piBlockCLM (symmSOffDiagEntry σ fun i j _ ↦ concentricSingleLayerL2Op R hR0 hRmono i j))

/-- Compact off-diagonal / double-layer remainder $\mathcal{K}_{\mathcal{Z}}$ in uniform Sobolev
$H^{1/2} \oplus H^{-1/2} \to H^{-1/2} \oplus H^{1/2}$ trace coordinates (`SphericalTraceSeq`),
matching `continuousSymmetricDiagTraceCLM` on the exterior-flux-eliminated block space. -/
def continuousSymmetricK_Z_Trace {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) :
    SymmTraceBlockSpace N (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) →L[ℝ]
      SymmTraceBlockSpace N (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) :=
  twoByTwoBlockCLM
    (piBlockCLM (symmNOffDiagEntry σ fun _ _ hij ↦
      concentricHypersingularOffDiagTraceOp R hR0 hRmono hij))
    (piBlockCLM (symmDstarEntry fun i j ↦
      sphereL2ToTraceCLM (concentricAdjointDoubleLayerL2Op R hR0 hRmono i j)))
    (piBlockCLM (symmDEntry fun i j ↦
      sphereL2ToTraceCLM (concentricDoubleLayerL2Op R hR0 hRmono i j)))
    (piBlockCLM (symmSOffDiagEntry σ fun _ _ hij ↦
      concentricSingleLayerOffDiagTraceOp R hR0 hRmono hij))

/-- Full concrete continuous block integral operator $\mathcal{Z}$ in Eq. (472) / Eqs. (508,
530–537) on concentric spherical interfaces in uniform Sobolev $H^{1/2} \oplus H^{-1/2} \to
H^{-1/2} \oplus H^{1/2}$ trace coordinates (`SphericalTraceSeq`), assembled directly from the
combined tridiagonal blocks $(\mathcal{N}_b, \mathcal{D}_b^*, \mathcal{D}_b, \mathcal{S}_b)$ with
the $N$-th flux block eliminated. -/
def continuousSymmetricZ_Trace {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) :
    SymmTraceBlockSpace N (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) →L[ℝ]
      SymmTraceBlockSpace N (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) :=
  twoByTwoBlockCLM
    (piBlockCLM fun (i j : Fin N) ↦
      if h : i = j then
        (σ i.castSucc + σ i.succ) • concentricHypersingularDiagTraceOp (R i)
      else if i.1 + 1 = j.1 then
        -(σ (Fin.castSucc j)) • concentricHypersingularOffDiagTraceOp R hR0 hRmono h
      else if j.1 + 1 = i.1 then
        -(σ (Fin.castSucc i)) • concentricHypersingularOffDiagTraceOp R hR0 hRmono h
      else 0)
    (piBlockCLM (symmDstarEntry fun i j ↦
      sphereL2ToTraceCLM (concentricAdjointDoubleLayerL2Op R hR0 hRmono i j)))
    (piBlockCLM (symmDEntry fun i j ↦
      sphereL2ToTraceCLM (concentricDoubleLayerL2Op R hR0 hRmono i j)))
    (piBlockCLM fun (i j : Fin (N - 1)) ↦
      if h : i = j then
        ((σ ⟨i.1, by omega⟩)⁻¹ + (σ ⟨i.1 + 1, by omega⟩)⁻¹) •
          sphereSingleLayerTraceOp (R ⟨i.1, by omega⟩)
      else if i.1 + 1 = j.1 then
        -(σ ⟨j.1, by omega⟩)⁻¹ •
          concentricSingleLayerOffDiagTraceOp R hR0 hRmono
            (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩)
            (fun heq ↦ h (Fin.ext (Fin.mk.inj heq)))
      else if j.1 + 1 = i.1 then
        -(σ ⟨i.1, by omega⟩)⁻¹ •
          concentricSingleLayerOffDiagTraceOp R hR0 hRmono
            (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩)
            (fun heq ↦ h (Fin.ext (Fin.mk.inj heq)))
      else 0)

/-- **Eq. (508) / Eqs. (530–537) decomposition** (`jcomp-template.tex:506–509, 534–536`):
$\mathcal{Z} = \mathrm{diag}\bigl((\sigma_1+\sigma_2)\mathcal{N}_{11}, \dots,
(\sigma_N+\sigma_{N+1})\mathcal{N}_{NN},
(\sigma_1^{-1}+\sigma_2^{-1})\mathcal{S}_{11}, \dots,
(\sigma_{N-1}^{-1}+\sigma_N^{-1})\mathcal{S}_{N-1,N-1}\bigr) + \mathcal{K}_{\mathcal{Z}}$
in uniform Sobolev trace coordinates. -/
theorem continuousSymmetricZ_Trace_eq_diag_add {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) :
    continuousSymmetricZ_Trace σ R hR0 hRmono =
      continuousSymmetricDiagTraceCLM σ R + continuousSymmetricK_Z_Trace σ R hR0 hRmono := by
  ext1 u
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · ext i : 1
    simp only [continuousSymmetricZ_Trace, continuousSymmetricDiagTraceCLM,
      continuousSymmetricK_Z_Trace, add_apply, WithLp.ofLp_add,
      Prod.fst_add, fst_ofLp_twoByTwoBlockCLM, fst_ofLp_diagBlockCLM, PiLp.add_apply,
      piBlockCLM_apply]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symmNOffDiagEntry]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · ext i : 1
    simp only [continuousSymmetricZ_Trace, continuousSymmetricDiagTraceCLM,
      continuousSymmetricK_Z_Trace, add_apply, WithLp.ofLp_add,
      Prod.snd_add, snd_ofLp_twoByTwoBlockCLM, snd_ofLp_diagBlockCLM, PiLp.add_apply,
      piBlockCLM_apply]
    rw [add_left_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symmSOffDiagEntry]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]

private lemma isCompactOperator_symmNOffDiagEntry {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : Fin (N + 1) → ℝ)
    (Noff : ∀ i j : Fin N, i ≠ j → E →L[ℝ] E)
    (hNoff : ∀ i j (hij : i ≠ j), IsCompactOperator (Noff i j hij)) (i j : Fin N) :
    IsCompactOperator (symmNOffDiagEntry σ Noff i j) := by
  rw [symmNOffDiagEntry]
  split_ifs with h1 _ _
  · exact isCompactOperator_zero
  · exact (hNoff i j h1).smul (-(σ (Fin.castSucc j)))
  · exact (hNoff i j h1).smul (-(σ (Fin.castSucc i)))
  · exact isCompactOperator_zero

private lemma isCompactOperator_symmDstarEntry {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Dstar : Fin N → Fin N → E →L[ℝ] E)
    (hDstar : ∀ i j, IsCompactOperator (Dstar i j)) (i : Fin N) (j : Fin (N - 1)) :
    IsCompactOperator (symmDstarEntry Dstar i j) := by
  rw [symmDstarEntry]
  split_ifs
  · exact (hDstar i ⟨j.1, by omega⟩).smul (-2 : ℝ)
  · exact hDstar i ⟨j.1, by omega⟩
  · exact isCompactOperator_zero

private lemma isCompactOperator_symmDEntry {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Fin N → Fin N → E →L[ℝ] E)
    (hD : ∀ i j, IsCompactOperator (D i j)) (i : Fin (N - 1)) (j : Fin N) :
    IsCompactOperator (symmDEntry D i j) := by
  rw [symmDEntry]
  split_ifs
  · exact (hD ⟨i.1, by omega⟩ j).smul (-2 : ℝ)
  · exact hD ⟨i.1, by omega⟩ j
  · exact isCompactOperator_zero

private lemma isCompactOperator_symmSOffDiagEntry {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : Fin (N + 1) → ℝ)
    (S : ∀ i j : Fin N, i ≠ j → E →L[ℝ] E)
    (hS : ∀ i j (hij : i ≠ j), IsCompactOperator (S i j hij)) (i j : Fin (N - 1)) :
    IsCompactOperator (symmSOffDiagEntry σ S i j) := by
  rw [symmSOffDiagEntry]
  split_ifs with h1 _ _
  · exact isCompactOperator_zero
  · exact (hS ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      (fun heq ↦ h1 (Fin.ext (Fin.mk.inj heq)))).smul (-(σ ⟨j.1, by omega⟩)⁻¹)
  · exact (hS ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      (fun heq ↦ h1 (Fin.ext (Fin.mk.inj heq)))).smul (-(σ ⟨i.1, by omega⟩)⁻¹)
  · exact isCompactOperator_zero

/-- **Compactness of $\mathcal{K}_{\mathcal{Z}}$ in $L^2(S^2)$ coordinates (Section 3.1,
lines 504–512)**: every block of `continuousSymmetricK_Z` is compact, so by
`isCompactOperator_twoByTwoBlockCLM` and `isCompactOperator_piBlockCLM` (Theorem 1 & Corollary 1
of Appendix A), `continuousSymmetricK_Z` is a compact operator. -/
theorem isCompactOperator_continuousSymmetricK_Z {N : ℕ} (σ : Fin (N + 1) → ℝ) (R : Fin N → ℝ)
    (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) :
    IsCompactOperator (continuousSymmetricK_Z σ R hR0 hRmono) := by
  rw [continuousSymmetricK_Z]
  exact isCompactOperator_twoByTwoBlockCLM
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmNOffDiagEntry σ _ fun _ _ hij ↦
        isCompactOperator_concentricHypersingularOffDiagL2Op R hR0 hRmono hij))
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmDstarEntry _
        (isCompactOperator_concentricAdjointDoubleLayerL2Op R hR0 hRmono)))
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmDEntry _
        (isCompactOperator_concentricDoubleLayerL2Op R hR0 hRmono)))
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmSOffDiagEntry σ _ fun _ _ hij ↦
        isCompactOperator_concentricSingleLayerL2Op_of_ne R hR0 hRmono hij))

/-- **Compactness of $\mathcal{K}_{\mathcal{Z}}$ in Sobolev trace coordinates (Section 3.1,
lines 504–512)**: `continuousSymmetricK_Z_Trace` is compact on the exterior-flux-eliminated
`SymmTraceBlockSpace`. -/
theorem isCompactOperator_continuousSymmetricK_Z_Trace {N : ℕ} (σ : Fin (N + 1) → ℝ)
    (R : Fin N → ℝ) (hR0 : ∀ i, 0 ≤ R i) (hRmono : StrictMono R) :
    IsCompactOperator (continuousSymmetricK_Z_Trace σ R hR0 hRmono) := by
  rw [continuousSymmetricK_Z_Trace]
  exact isCompactOperator_twoByTwoBlockCLM
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmNOffDiagEntry σ _ fun _ _ hij ↦
        isCompactOperator_concentricHypersingularOffDiagTraceOp R hR0 hRmono hij))
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmDstarEntry _ fun i j ↦
        isCompactOperator_sphereL2ToTraceCLM
          (isCompactOperator_concentricAdjointDoubleLayerL2Op R hR0 hRmono i j)))
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmDEntry _ fun i j ↦
        isCompactOperator_sphereL2ToTraceCLM
          (isCompactOperator_concentricDoubleLayerL2Op R hR0 hRmono i j)))
    (isCompactOperator_piBlockCLM
      (isCompactOperator_symmSOffDiagEntry σ _ fun _ _ hij ↦
        isCompactOperator_concentricSingleLayerOffDiagTraceOp R hR0 hRmono hij))

/-- Concrete three-sphere witness for the continuous symmetric splitting Eq. (508) / Eqs.
(530–537) on `canonicalThreeSphereRadii` and `canonicalThreeSphereConductivities` (`Fin 3`
potential blocks × `Fin 2` interior flux blocks, never inverting $\sigma_4 = 0$):
`continuousSymmetricK_Z_Trace` is compact, `continuousSymmetricDiagTraceCLM` is non-zero on both
a hypersingular diagonal block and a single-layer diagonal block on `Fin 2`, and
`continuousSymmetricZ_Trace = continuousSymmetricDiagTraceCLM + continuousSymmetricK_Z_Trace`. -/
theorem exists_canonicalThreeSphere_continuousSymmetricSplitting_witness :
    let σ := canonicalThreeSphereConductivities
    let R := canonicalThreeSphereRadii
    let D := continuousSymmetricDiagTraceCLM σ R
    let K := continuousSymmetricK_Z_Trace σ R (fun i ↦ (canonicalThreeSphereRadii_pos i).le)
      strictMono_canonicalThreeSphereRadii
    let Z := continuousSymmetricZ_Trace σ R (fun i ↦ (canonicalThreeSphereRadii_pos i).le)
      strictMono_canonicalThreeSphereRadii
    IsCompactOperator K ∧ D ≠ 0 ∧ Z = D + K ∧
      ∃ u : SymmTraceBlockSpace 3 (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq),
        (D u).ofLp.1 0 oneModeIdx ≠ 0 ∧ (D u).ofLp.2 0 oneModeIdx ≠ 0 := by
  let x₁ : SphericalTraceSeq := lp.single 2 oneModeIdx (1 : ℝ)
  let u₁ : SymmTraceBlockSpace 3 (fun _ ↦ SphericalTraceSeq) (fun _ ↦ SphericalTraceSeq) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 3 ↦ x₁), WithLp.toLp 2 (fun _ : Fin 2 ↦ x₁))
  have hN_ne :
      ((continuousSymmetricDiagTraceCLM canonicalThreeSphereConductivities
          canonicalThreeSphereRadii u₁).ofLp.1 0) oneModeIdx ≠ 0 := by
    rw [continuousSymmetricDiagTraceCLM_def, fst_ofLp_diagBlockCLM, piBlockCLM_apply]
    have hsum : (∑ x : Fin 3, (if (0 : Fin 3) = x then
        (canonicalThreeSphereConductivities (0 : Fin 3).castSucc +
          canonicalThreeSphereConductivities (0 : Fin 3).succ) •
          concentricHypersingularDiagTraceOp (canonicalThreeSphereRadii 0) else 0)
          ((u₁.ofLp.1) x)) =
        (canonicalThreeSphereConductivities (0 : Fin 3).castSucc +
          canonicalThreeSphereConductivities (0 : Fin 3).succ) •
          concentricHypersingularDiagTraceOp (canonicalThreeSphereRadii 0) x₁ := by
      rw [Fintype.sum_eq_single (0 : Fin 3)]
      · simp only [↓reduceIte]; rfl
      · intro j hj; simp [hj.symm]
    rw [hsum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      concentricHypersingularDiagTraceOp_apply, oneModeIdx_fst, lp.single_apply_self,
      canonicalThreeSphereConductivities_def, canonicalThreeSphereRadii_def]
    norm_num
  have hS_ne :
      ((continuousSymmetricDiagTraceCLM canonicalThreeSphereConductivities
          canonicalThreeSphereRadii u₁).ofLp.2 0) oneModeIdx ≠ 0 := by
    rw [continuousSymmetricDiagTraceCLM_def, snd_ofLp_diagBlockCLM, piBlockCLM_apply]
    have hsum : (∑ x : Fin 2, (if (0 : Fin 2) = x then
        ((canonicalThreeSphereConductivities ⟨(0 : Fin 2).1, by omega⟩)⁻¹ +
          (canonicalThreeSphereConductivities ⟨(0 : Fin 2).1 + 1, by omega⟩)⁻¹) •
          sphereSingleLayerTraceOp (canonicalThreeSphereRadii ⟨(0 : Fin 2).1, by omega⟩) else 0)
          ((u₁.ofLp.2) x)) =
        ((canonicalThreeSphereConductivities ⟨(0 : Fin 2).1, by omega⟩)⁻¹ +
          (canonicalThreeSphereConductivities ⟨(0 : Fin 2).1 + 1, by omega⟩)⁻¹) •
          sphereSingleLayerTraceOp (canonicalThreeSphereRadii ⟨(0 : Fin 2).1, by omega⟩) x₁ := by
      rw [Fintype.sum_eq_single (0 : Fin 2)]
      · simp only [↓reduceIte]; rfl
      · intro j hj; simp [hj.symm]
    rw [hsum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      sphereSingleLayerTraceOp_apply, lp.single_apply_self]
    simp only [Fin.val_zero, zero_add, canonicalThreeSphereConductivities_def,
      canonicalThreeSphereRadii_def]
    norm_num
  refine ⟨isCompactOperator_continuousSymmetricK_Z_Trace _ _ _ _, fun h0 ↦ hN_ne ?_,
    continuousSymmetricZ_Trace_eq_diag_add _ _ _ _, ⟨u₁, hN_ne, hS_ne⟩⟩
  have hval := congrArg (fun T : SymmTraceBlockSpace 3 (fun _ ↦ SphericalTraceSeq)
      (fun _ ↦ SphericalTraceSeq) →L[ℝ] SymmTraceBlockSpace 3 (fun _ ↦ SphericalTraceSeq)
      (fun _ ↦ SphericalTraceSeq) ↦ ((T u₁).ofLp.1 0) oneModeIdx) h0
  exact hval

end ContinuousBlockSplitting

end Papers.arxiv_2211_01967

end
