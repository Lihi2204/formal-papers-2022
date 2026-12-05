module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2209_11850.RotorCone

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Spherical Heat Kernel Approximation and Hemisphere Coordinates

On the unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ (`RotorSphere (d + 1)`), equipped with
the normalized uniform sphere measure `rotorSphereMeasure (d + 1)`, we construct Ira Herbst's
single-site spherical heat-kernel integral approximation $U(t)$ (Section 2, lines 428–450):
$$U(t) f(\sigma) = c(t) \int_{\mathbb{S}^d} e^{-|\sigma - \sigma'|^2 / (4t)} f(\sigma')\, d\sigma'
  \qquad (t > 0),$$
where $c(t)$ is chosen so that $U(t) 1 = 1$.

We prove:
1. Basepoint independence of $\int_{\mathbb{S}^d} e^{-|\sigma - \sigma'|^2/(4t)}\, d\sigma'$ by
   orthogonal transitivity (`LinearIsometryEquiv.isPretransitive_unitSphere`) and isometry
   invariance of `uniformSphereMeasure`, together with positivity of $c(t)$.
2. Boundedness of $U(t)$ as a self-adjoint, positivity-preserving contraction on
   $L^2(\mathbb{S}^d, d\sigma)$ via Cauchy–Schwarz and Fubini's theorem, establishing
   `TauCeti.Semigroups.IsChernoffPowerBounded (sphericalHeatKernelCLM d) 0 1`.
3. Hemisphere coordinate representation ($d \ge 1$) around any pole $\sigma \in \mathbb{S}^d$:
   the chordal distance identity
   $|\sigma' - \sigma|^2 = 2(1 - \sqrt{1 - |x|^2}) = |x|^2(1 + |x|^2(\sqrt{1 - |x|^2} + 1)^{-2})$
   (together with a counterexample to the literal $|x|^4$ typo in `main.tex` line 446) and
   the hemisphere surface measure formula with density $A_d^{-1} (1 - |x|^2)^{-1/2}$ on the
   unit ball of $\mathbb{R}^d$, where $A_d = 2\pi^{(d+1)/2} / \Gamma((d+1)/2)$.

The small-time normalization asymptotic for $c(t)$ and small-time generator consistency on
spherical harmonics are formalized downstream in `SphericalHeatNormAsymptotic.lean`,
`SphericalHeatGenerator.lean`, and `SphericalHeatSemigroup.lean`.

## Main declarations

- `northPole`, `heatKernelUnnorm`, `heatKernelNormConst`, `integral_heatKernelUnnorm_eq`,
  `heatKernelNormConst_pos`: north pole, single-site unnormalized kernel, and normalization
  constant $c(t)$.
- `sphericalHeatKernelOp`, `sphericalHeatKernelCLM`, `sphericalHeatKernelCLM_zero`,
  `sphericalHeatKernelCLM_const_one`, `norm_sphericalHeatKernelCLM_le_one`,
  `isChernoffPowerBounded_sphericalHeatKernelCLM`, `inner_sphericalHeatKernelCLM_eq`:
  single-site integral operator and self-adjoint contraction family on $L^2(\mathbb{S}^d)$.
- `sphereArea`, `openHemisphere`, `hemisphereChart`, `norm_sub_hemisphere_sq`,
  `hemisphere_chordal_sq_source_counterexample`, `setIntegral_hemisphere_eq_ball`: hemisphere
  coordinates, chordal distance identity (and source-formula counterexample), and surface measure.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 2, lines 428–450):
  - Definition of $U(t)$ and $c(t)$ (lines 429–431): `heatKernelUnnorm`, `heatKernelNormConst`,
    `sphericalHeatKernelOp`, `sphericalHeatKernelCLM`.
  - Contraction property $\|U(t)\|_2 \le 1$ (line 435): `norm_sphericalHeatKernelCLM_le_one`,
    `isChernoffPowerBounded_sphericalHeatKernelCLM`.
  - Hemisphere coordinates, chordal distance identity, and surface measure (lines 445–450):
    `openHemisphere`, `hemisphereChart`, `norm_sub_hemisphere_sq`,
    `setIntegral_hemisphere_eq_ball`.

## Formalization notes

- `main.tex`, lines 446, 450, and 453 (`arXiv:2209.11850v1`):
  the source writes $|\sigma' - \sigma|^2 = |x|^2 (1 + |x|^4 (\sqrt{1 - |x|^2} + 1)^{-2})$ in
  line 446 and repeats the $|x|^4$ exponent inside the kernel in lines 450 and 453. Since
  $(1 - \sqrt{1 - |x|^2})^2 = |x|^4 (\sqrt{1 - |x|^2} + 1)^{-2}$, factoring out $|x|^2$ gives
  $|\sigma' - \sigma|^2 = 2(1 - \sqrt{1 - |x|^2}) = |x|^2 (1 + |x|^2 (\sqrt{1 - |x|^2} + 1)^{-2})$,
  as proved in `norm_sub_hemisphere_sq`. The literal $|x|^4$ expression disagrees with
  $|\sigma' - \sigma|^2$ already for $d = 1$, $\sigma = e_0$, and $x = (1/2) \in B_1(0)$, as
  verified in `hemisphere_chordal_sq_source_counterexample`. The paper's downstream small-time
  estimates hold with the corrected $|x|^2$ identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Laplacian ContDiff

namespace Papers.arxiv_2209_11850

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Unnormalized Spherical Heat Kernel and Normalization Constant -/

/-- Canonical north pole $e_0 = (1, 0, \dots, 0) \in \mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
def northPole (d : ℕ) : RotorSphere (d + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Single-site unnormalized spherical heat kernel
$\exp(-|\sigma - \sigma'|^2 / (4t))$ on $\mathbb{S}^d \times \mathbb{S}^d$. -/
def heatKernelUnnorm (d : ℕ) (t : ℝ) (σ σ' : RotorSphere (d + 1)) : ℝ :=
  Real.exp (-‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
    (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t))

/-- Definitional unfolding of `heatKernelUnnorm`. -/
theorem heatKernelUnnorm_def (d : ℕ) (t : ℝ) (σ σ' : RotorSphere (d + 1)) :
    heatKernelUnnorm d t σ σ' =
      Real.exp (-‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)) := rfl

theorem heatKernelUnnorm_pos (d : ℕ) (t : ℝ) (σ σ' : RotorSphere (d + 1)) :
    0 < heatKernelUnnorm d t σ σ' :=
  Real.exp_pos _

theorem heatKernelUnnorm_nonneg (d : ℕ) (t : ℝ) (σ σ' : RotorSphere (d + 1)) :
    0 ≤ heatKernelUnnorm d t σ σ' :=
  (heatKernelUnnorm_pos d t σ σ').le

theorem heatKernelUnnorm_le_one (d : ℕ) {t : ℝ} (ht : 0 < t) (σ σ' : RotorSphere (d + 1)) :
    heatKernelUnnorm d t σ σ' ≤ 1 := by
  rw [heatKernelUnnorm_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem heatKernelUnnorm_symm (d : ℕ) (t : ℝ) (σ σ' : RotorSphere (d + 1)) :
    heatKernelUnnorm d t σ σ' = heatKernelUnnorm d t σ' σ := by
  simp only [heatKernelUnnorm_def, norm_sub_rev]

theorem continuous_heatKernelUnnorm (d : ℕ) (t : ℝ) :
    Continuous (Function.uncurry (heatKernelUnnorm d t)) := by
  unfold heatKernelUnnorm
  fun_prop

theorem integrable_heatKernelUnnorm (d : ℕ) (t : ℝ) (σ : RotorSphere (d + 1)) :
    Integrable (heatKernelUnnorm d t σ) (rotorSphereMeasure (d + 1)) := by
  refine Integrable.of_bound
    (((continuous_heatKernelUnnorm d t).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Real.exp (4 / |4 * t|)) (Filter.Eventually.of_forall fun σ' ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (heatKernelUnnorm_pos d t σ σ'), heatKernelUnnorm_def,
    Real.exp_le_exp]
  have hnorm : ‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
      (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ 2 := by
    calc ‖(σ : EuclideanSpace ℝ (Fin (d + 1))) - (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖
        ≤ ‖(σ : EuclideanSpace ℝ (Fin (d + 1)))‖ + ‖(σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_eq_of_mem_sphere]
      _ = 2 := by norm_num
  have hsq : ‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
      (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg ((σ : EuclideanSpace ℝ (Fin (d + 1))) -
      (σ' : EuclideanSpace ℝ (Fin (d + 1))))]
  calc -‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)
      ≤ |-‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / (4 * t)| := le_abs_self _
    _ = ‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 / |4 * t| := by
        rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _)]
    _ ≤ 4 / |4 * t| := div_le_div_of_nonneg_right hsq (abs_nonneg _)

/-- By orthogonal transitivity on $\mathbb{S}^d$ and isometry invariance of `rotorSphereMeasure`,
$\int_{\mathbb{S}^d} e^{-|\sigma - \sigma'|^2/(4t)}\, d\sigma'$ is independent of $\sigma$. -/
theorem integral_heatKernelUnnorm_eq (d : ℕ) (t : ℝ) (σ₁ σ₂ : RotorSphere (d + 1)) :
    ∫ σ', heatKernelUnnorm d t σ₁ σ' ∂rotorSphereMeasure (d + 1) =
      ∫ σ', heatKernelUnnorm d t σ₂ σ' ∂rotorSphereMeasure (d + 1) := by
  obtain ⟨T, hT⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) σ₁ σ₂
  have hcont : Continuous (heatKernelUnnorm d t σ₂) := by
    unfold heatKernelUnnorm
    fun_prop
  have hmap : (rotorSphereMeasure (d + 1)).map
      (Subtype.map T fun x hx ↦ by simpa using hx) = rotorSphereMeasure (d + 1) := by
    rw [rotorSphereMeasure_def]
    exact T.map_uniformSphereMeasure
  have hint :
      ∫ σ', heatKernelUnnorm d t σ₂ σ' ∂rotorSphereMeasure (d + 1) =
        ∫ σ', heatKernelUnnorm d t σ₁ σ' ∂rotorSphereMeasure (d + 1) := by
    calc ∫ σ', heatKernelUnnorm d t σ₂ σ' ∂rotorSphereMeasure (d + 1)
        = ∫ σ', heatKernelUnnorm d t σ₂ σ'
            ∂(rotorSphereMeasure (d + 1)).map
              (Subtype.map T fun x hx ↦ by simpa using hx) :=
          congrArg (∫ σ', heatKernelUnnorm d t σ₂ σ' ∂·) hmap.symm
      _ = ∫ σ', heatKernelUnnorm d t σ₂ (Subtype.map T (fun x hx ↦ by simpa using hx) σ')
            ∂rotorSphereMeasure (d + 1) :=
          integral_map (T.continuous.measurable.subtype_map _).aemeasurable
            hcont.aestronglyMeasurable
      _ = ∫ σ', heatKernelUnnorm d t σ₁ σ' ∂rotorSphereMeasure (d + 1) := by
          refine integral_congr_ae (ae_of_all _ fun σ' ↦ ?_)
          dsimp only
          have hσ₂ : (σ₂ : EuclideanSpace ℝ (Fin (d + 1))) =
              T (σ₁ : EuclideanSpace ℝ (Fin (d + 1))) := by
            rw [← hT]
            exact LinearIsometryEquiv.coe_smul_unitSphere T σ₁
          simp only [heatKernelUnnorm_def, Subtype.map_coe, hσ₂, ← map_sub,
            LinearIsometryEquiv.norm_map]
  exact hint.symm

/-- Normalization constant
$c(t) = (\int_{\mathbb{S}^d} e^{-|e_0 - \sigma'|^2/(4t)}\, d\sigma')^{-1}$ for $t > 0$,
and $1$ for $t \le 0$. -/
def heatKernelNormConst (d : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then
    (∫ σ', heatKernelUnnorm d t (northPole d) σ' ∂rotorSphereMeasure (d + 1))⁻¹
  else 1

/-- Definitional unfolding of `heatKernelNormConst`. -/
theorem heatKernelNormConst_def (d : ℕ) (t : ℝ) :
    heatKernelNormConst d t =
      if 0 < t then
        (∫ σ', heatKernelUnnorm d t (northPole d) σ' ∂rotorSphereMeasure (d + 1))⁻¹
      else 1 := rfl

theorem heatKernelNormConst_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t) :
    heatKernelNormConst d t =
      (∫ σ', heatKernelUnnorm d t (northPole d) σ' ∂rotorSphereMeasure (d + 1))⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem heatKernelNormConst_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0) :
    heatKernelNormConst d t = 1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

theorem heatKernelNormConst_pos (d : ℕ) (t : ℝ) :
    0 < heatKernelNormConst d t := by
  by_cases ht : 0 < t
  · rw [heatKernelNormConst_of_pos d ht, inv_pos]
    exact integral_exp_pos (integrable_heatKernelUnnorm d t (northPole d))
  · rw [heatKernelNormConst_of_nonpos d (not_lt.mp ht)]
    exact zero_lt_one

theorem heatKernelNormConst_mul_integral_eq_one (d : ℕ) {t : ℝ} (ht : 0 < t)
    (σ : RotorSphere (d + 1)) :
    heatKernelNormConst d t *
      ∫ σ', heatKernelUnnorm d t σ σ' ∂rotorSphereMeasure (d + 1) = 1 := by
  rw [heatKernelNormConst_of_pos d ht, integral_heatKernelUnnorm_eq d t σ (northPole d)]
  exact inv_mul_cancel₀
    (integral_exp_pos (integrable_heatKernelUnnorm d t (northPole d))).ne'

/-! ### 2. Single-Site Integral Operator and Contraction Family on $L^2(\mathbb{S}^d)$ -/

/-- Single-site spherical heat kernel integral operator
$U(t) f(\sigma) = c(t) \int_{\mathbb{S}^d} e^{-|\sigma - \sigma'|^2/(4t)} f(\sigma')\, d\sigma'$
for $t > 0$, and $f(\sigma)$ for $t \le 0$. -/
def sphericalHeatKernelOp (d : ℕ) (t : ℝ) (f : RotorSphere (d + 1) → ℝ)
    (σ : RotorSphere (d + 1)) : ℝ :=
  if 0 < t then
    heatKernelNormConst d t *
      ∫ σ', heatKernelUnnorm d t σ σ' * f σ' ∂rotorSphereMeasure (d + 1)
  else f σ

/-- Definitional unfolding of `sphericalHeatKernelOp`. -/
theorem sphericalHeatKernelOp_def (d : ℕ) (t : ℝ) (f : RotorSphere (d + 1) → ℝ)
    (σ : RotorSphere (d + 1)) :
    sphericalHeatKernelOp d t f σ =
      if 0 < t then
        heatKernelNormConst d t *
          ∫ σ', heatKernelUnnorm d t σ σ' * f σ' ∂rotorSphereMeasure (d + 1)
      else f σ := rfl

theorem sphericalHeatKernelOp_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : RotorSphere (d + 1) → ℝ) (σ : RotorSphere (d + 1)) :
    sphericalHeatKernelOp d t f σ =
      heatKernelNormConst d t *
        ∫ σ', heatKernelUnnorm d t σ σ' * f σ' ∂rotorSphereMeasure (d + 1) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem sphericalHeatKernelOp_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0)
    (f : RotorSphere (d + 1) → ℝ) (σ : RotorSphere (d + 1)) :
    sphericalHeatKernelOp d t f σ = f σ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

@[simp]
theorem sphericalHeatKernelOp_zero (d : ℕ) (f : RotorSphere (d + 1) → ℝ) :
    sphericalHeatKernelOp d 0 f = f :=
  funext fun σ ↦ sphericalHeatKernelOp_of_nonpos d le_rfl f σ

@[simp]
theorem sphericalHeatKernelOp_const_one (d : ℕ) (t : ℝ) (σ : RotorSphere (d + 1)) :
    sphericalHeatKernelOp d t (fun _ ↦ 1) σ = 1 := by
  by_cases ht : 0 < t
  · rw [sphericalHeatKernelOp_of_pos d ht]
    simpa only [mul_one] using heatKernelNormConst_mul_integral_eq_one d ht σ
  · rw [sphericalHeatKernelOp_of_nonpos d (not_lt.mp ht)]

theorem integrable_heatKernelUnnorm_mul (d : ℕ) {t : ℝ} (ht : 0 < t)
    (σ : RotorSphere (d + 1)) {f : RotorSphere (d + 1) → ℝ}
    (hf : Integrable f (rotorSphereMeasure (d + 1))) :
    Integrable (fun σ' ↦ heatKernelUnnorm d t σ σ' * f σ') (rotorSphereMeasure (d + 1)) := by
  refine hf.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun σ' ↦ ?_)
  · exact ((continuous_heatKernelUnnorm d t).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (heatKernelUnnorm_pos d t σ σ')]
    exact heatKernelUnnorm_le_one d ht σ σ'

theorem continuous_sphericalHeatKernelOp_of_integrable (d : ℕ) {t : ℝ} (ht : 0 < t)
    {f : RotorSphere (d + 1) → ℝ} (hf : Integrable f (rotorSphereMeasure (d + 1))) :
    Continuous (sphericalHeatKernelOp d t f) := by
  rw [Metric.continuous_iff]
  intro σ ε hε
  let c : ℝ := heatKernelNormConst d t
  have hc : 0 < c := heatKernelNormConst_pos d t
  let M : ℝ := ∫ σ', ‖f σ'‖ ∂rotorSphereMeasure (d + 1)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (4 * t))
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    fun_prop
  have huc : UniformContinuousOn φ (Icc (0 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (c * (M + 1))) (by positivity)
  have hmem : ∀ a b : RotorSphere (d + 1),
      ‖(a : EuclideanSpace ℝ (Fin (d + 1))) -
        (b : EuclideanSpace ℝ (Fin (d + 1)))‖ ∈ Icc (0 : ℝ) 2 := fun a b ↦ by
    refine ⟨norm_nonneg _, ?_⟩
    calc ‖(a : EuclideanSpace ℝ (Fin (d + 1))) - (b : EuclideanSpace ℝ (Fin (d + 1)))‖
        ≤ ‖(a : EuclideanSpace ℝ (Fin (d + 1)))‖ + ‖(b : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_eq_of_mem_sphere]
      _ = 2 := by norm_num
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  rw [Real.dist_eq, sphericalHeatKernelOp_of_pos d ht, sphericalHeatKernelOp_of_pos d ht,
    ← mul_sub, abs_mul, abs_of_pos hc,
    ← integral_sub (integrable_heatKernelUnnorm_mul d ht τ hf)
      (integrable_heatKernelUnnorm_mul d ht σ hf)]
  have hbound : ‖∫ σ', (heatKernelUnnorm d t τ σ' * f σ' - heatKernelUnnorm d t σ σ' * f σ')
      ∂rotorSphereMeasure (d + 1)‖ ≤ (ε / (c * (M + 1))) * M := by
    calc ‖∫ σ', (heatKernelUnnorm d t τ σ' * f σ' - heatKernelUnnorm d t σ σ' * f σ')
          ∂rotorSphereMeasure (d + 1)‖
      _ ≤ ∫ σ', ‖heatKernelUnnorm d t τ σ' * f σ' - heatKernelUnnorm d t σ σ' * f σ'‖
          ∂rotorSphereMeasure (d + 1) := norm_integral_le_integral_norm _
      _ ≤ ∫ σ', (ε / (c * (M + 1))) * ‖f σ'‖ ∂rotorSphereMeasure (d + 1) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hf.norm.const_mul _) (ae_of_all _ fun σ' ↦ ?_)
          dsimp only
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, ← Real.dist_eq]
          refine mul_le_mul_of_nonneg_right (le_of_lt (hδ _ (hmem τ σ') _ (hmem σ σ') ?_))
            (norm_nonneg _)
          rw [Real.dist_eq]
          calc |‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
                  (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖ -
                ‖(σ : EuclideanSpace ℝ (Fin (d + 1))) -
                  (σ' : EuclideanSpace ℝ (Fin (d + 1)))‖|
              ≤ ‖((τ : EuclideanSpace ℝ (Fin (d + 1))) -
                    (σ' : EuclideanSpace ℝ (Fin (d + 1)))) -
                  ((σ : EuclideanSpace ℝ (Fin (d + 1))) -
                    (σ' : EuclideanSpace ℝ (Fin (d + 1))))‖ := abs_norm_sub_norm_le _ _
            _ = ‖(τ : EuclideanSpace ℝ (Fin (d + 1))) -
                  (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ := by rw [sub_sub_sub_cancel_right]
            _ = dist τ σ := (Subtype.dist_eq τ σ).symm
            _ < δ := hτ
      _ = (ε / (c * (M + 1))) * M := integral_const_mul _ _
  calc c * |∫ σ', (heatKernelUnnorm d t τ σ' * f σ' - heatKernelUnnorm d t σ σ' * f σ')
        ∂rotorSphereMeasure (d + 1)|
    _ ≤ c * ((ε / (c * (M + 1))) * M) :=
        mul_le_mul_of_nonneg_left hbound hc.le
    _ < c * ((ε / (c * (M + 1))) * (M + 1)) := by
        gcongr
        linarith
    _ = ε := by
        have hcne : c ≠ 0 := hc.ne'
        have hMne : M + 1 ≠ 0 := by linarith
        field_simp

/-- Pointwise Jensen / Cauchy–Schwarz inequality for `sphericalHeatKernelOp`:
`(U(t) f σ) ^ 2 ≤ U(t) (f ^ 2) σ` for `f ∈ L²`. -/
theorem sphericalHeatKernelOp_sq_le (d : ℕ) {t : ℝ} (ht : 0 < t)
    {f : RotorSphere (d + 1) → ℝ}
    (hf2 : Integrable (fun σ' ↦ f σ' ^ 2) (rotorSphereMeasure (d + 1)))
    (σ : RotorSphere (d + 1)) :
    (sphericalHeatKernelOp d t f σ) ^ 2 ≤
      sphericalHeatKernelOp d t (fun σ' ↦ f σ' ^ 2) σ := by
  let μ := rotorSphereMeasure (d + 1)
  by_cases hf_meas : AEStronglyMeasurable f μ
  · let p : RotorSphere (d + 1) → ℝ := fun σ' ↦ heatKernelNormConst d t * heatKernelUnnorm d t σ σ'
    have hp_nonneg : ∀ σ', 0 ≤ p σ' := fun σ' ↦
      mul_nonneg (heatKernelNormConst_pos d t).le (heatKernelUnnorm_nonneg d t σ σ')
    have hp_int : ∫ σ', p σ' ∂μ = 1 := by
      rw [integral_const_mul]
      exact heatKernelNormConst_mul_integral_eq_one d ht σ
    have hp_bdd : ∀ σ', ‖p σ'‖ ≤ heatKernelNormConst d t := fun σ' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg σ')]
      exact mul_le_of_le_one_right (heatKernelNormConst_pos d t).le
        (heatKernelUnnorm_le_one d ht σ σ')
    have hp_meas : AEStronglyMeasurable p μ :=
      (((continuous_heatKernelUnnorm d t).comp
        (continuous_const.prodMk continuous_id)).const_mul _).aestronglyMeasurable
    have hsqrt_meas : AEStronglyMeasurable (fun σ' ↦ Real.sqrt (p σ')) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hp_meas
    let u : RotorSphere (d + 1) → ℝ := fun σ' ↦ Real.sqrt (p σ')
    let v : RotorSphere (d + 1) → ℝ := fun σ' ↦ Real.sqrt (p σ') * f σ'
    have hu_mem : MemLp u 2 μ := by
      refine MemLp.of_bound hsqrt_meas (Real.sqrt (heatKernelNormConst d t))
        (ae_of_all _ fun σ' ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt
        (by simpa [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg σ')] using hp_bdd σ')
    have hv_mem : MemLp v 2 μ := by
      have hv_meas : AEStronglyMeasurable (fun σ' ↦ Real.sqrt (p σ') * f σ') μ :=
        hsqrt_meas.mul hf_meas
      dsimp only [v]
      rw [memLp_two_iff_integrable_sq hv_meas]
      have hv_sq : (fun σ' ↦ v σ' ^ 2) = fun σ' ↦ p σ' * f σ' ^ 2 := by
        ext σ'
        dsimp only [v]
        rw [mul_pow, Real.sq_sqrt (hp_nonneg σ')]
      rw [hv_sq]
      exact hf2.bdd_mul hp_meas (ae_of_all _ hp_bdd)
    let uL2 : Lp ℝ 2 μ := hu_mem.toLp u
    let vL2 : Lp ℝ 2 μ := hv_mem.toLp v
    have hu_norm_sq : ‖uL2‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun σ' ↦ inner ℝ (uL2 σ') (uL2 σ')) =ᵐ[μ] p := by
        filter_upwards [hu_mem.coeFn_toLp] with σ' hσ'
        rw [hσ', RCLike.inner_apply, starRingEnd_apply, star_trivial]
        exact Real.mul_self_sqrt (hp_nonneg σ')
      rw [integral_congr_ae hcongr, hp_int]
    have hv_norm_sq : ‖vL2‖ ^ 2 = sphericalHeatKernelOp d t (fun σ' ↦ f σ' ^ 2) σ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, sphericalHeatKernelOp_of_pos d ht,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hv_mem.coeFn_toLp] with σ' hσ'
      rw [hσ', RCLike.inner_apply, starRingEnd_apply, star_trivial]
      dsimp only [v, p]
      calc Real.sqrt (heatKernelNormConst d t * heatKernelUnnorm d t σ σ') * f σ' *
            (Real.sqrt (heatKernelNormConst d t * heatKernelUnnorm d t σ σ') * f σ')
          = (Real.sqrt (p σ') * Real.sqrt (p σ')) * f σ' ^ 2 := by ring
        _ = heatKernelNormConst d t * (heatKernelUnnorm d t σ σ' * f σ' ^ 2) := by
            rw [Real.mul_self_sqrt (hp_nonneg σ')]
            ring
    have huv_inner : ⟪uL2, vL2⟫ = sphericalHeatKernelOp d t f σ := by
      rw [L2.inner_def, sphericalHeatKernelOp_of_pos d ht, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hu_mem.coeFn_toLp, hv_mem.coeFn_toLp] with σ' huσ' hvσ'
      rw [huσ', hvσ', RCLike.inner_apply, starRingEnd_apply, star_trivial]
      dsimp only [v, u, p]
      calc Real.sqrt (p σ') * f σ' * Real.sqrt (p σ')
          = (Real.sqrt (p σ') * Real.sqrt (p σ')) * f σ' := by ring
        _ = heatKernelNormConst d t * (heatKernelUnnorm d t σ σ' * f σ') := by
            rw [Real.mul_self_sqrt (hp_nonneg σ')]
            ring
    have hcs : |⟪uL2, vL2⟫| ≤ ‖uL2‖ * ‖vL2‖ := abs_real_inner_le_norm uL2 vL2
    calc (sphericalHeatKernelOp d t f σ) ^ 2
        = |⟪uL2, vL2⟫| ^ 2 := by rw [huv_inner, sq_abs]
      _ ≤ (‖uL2‖ * ‖vL2‖) ^ 2 := sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hcs
      _ = ‖uL2‖ ^ 2 * ‖vL2‖ ^ 2 := by ring
      _ = sphericalHeatKernelOp d t (fun σ' ↦ f σ' ^ 2) σ := by
          rw [hu_norm_sq, hv_norm_sq, one_mul]
  · have hnot : ¬ AEStronglyMeasurable (fun σ' ↦ heatKernelUnnorm d t σ σ' * f σ') μ := by
      intro hprod_meas
      apply hf_meas
      have hinv : AEStronglyMeasurable
          (fun σ' ↦ (heatKernelUnnorm d t σ σ')⁻¹ * (heatKernelUnnorm d t σ σ' * f σ')) μ :=
        (((continuous_heatKernelUnnorm d t).comp
          (continuous_const.prodMk continuous_id)).inv₀
          (fun σ' ↦ (heatKernelUnnorm_pos d t σ σ').ne')).aestronglyMeasurable.mul hprod_meas
      refine hinv.congr (ae_of_all _ fun σ' ↦ ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (heatKernelUnnorm_pos d t σ σ').ne', one_mul]
    rw [sphericalHeatKernelOp_of_pos d ht,
      integral_undef (fun h_int ↦ hnot h_int.aestronglyMeasurable), mul_zero]
    norm_num
    rw [sphericalHeatKernelOp_of_pos d ht]
    exact mul_nonneg (heatKernelNormConst_pos d t).le
      (integral_nonneg fun σ' ↦ mul_nonneg (heatKernelUnnorm_nonneg d t σ σ') (sq_nonneg _))

/-- Total integral invariance of `sphericalHeatKernelOp`:
$\int U(t) g\, d\sigma = \int g\, d\sigma$. -/
theorem integral_sphericalHeatKernelOp (d : ℕ) {t : ℝ} (ht : 0 < t)
    {g : RotorSphere (d + 1) → ℝ} (hg : Integrable g (rotorSphereMeasure (d + 1))) :
    ∫ σ, sphericalHeatKernelOp d t g σ ∂rotorSphereMeasure (d + 1) =
      ∫ σ', g σ' ∂rotorSphereMeasure (d + 1) := by
  let μ := rotorSphereMeasure (d + 1)
  have hprod : Integrable (fun q : RotorSphere (d + 1) × RotorSphere (d + 1) ↦
      heatKernelUnnorm d t q.1 q.2 * g q.2) (μ.prod μ) := by
    refine (hg.comp_snd μ).bdd_mul (c := 1)
      (continuous_heatKernelUnnorm d t).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (heatKernelUnnorm_pos d t q.1 q.2)]
    exact heatKernelUnnorm_le_one d ht q.1 q.2
  simp_rw [sphericalHeatKernelOp_of_pos d ht]
  rw [integral_const_mul, integral_integral_swap hprod, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ' ↦ ?_)
  dsimp only
  have hsymm : (fun σ ↦ heatKernelUnnorm d t σ σ' * g σ') =
      fun σ ↦ heatKernelUnnorm d t σ' σ * g σ' :=
    funext fun σ ↦ by rw [heatKernelUnnorm_symm]
  rw [hsymm, integral_mul_const, ← mul_assoc,
    heatKernelNormConst_mul_integral_eq_one d ht σ', one_mul]

/-- `sphericalHeatKernelOp d t f` belongs to `L²(rotorSphereMeasure (d + 1))` for `f ∈ L²`. -/
theorem memLp_sphericalHeatKernelOp (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    MemLp (sphericalHeatKernelOp d t f) 2 (rotorSphereMeasure (d + 1)) := by
  have hcont := continuous_sphericalHeatKernelOp_of_integrable d ht
    ((Lp.memLp f).integrable one_le_two)
  exact ContinuousMap.memLp (rotorSphereMeasure (d + 1)) ℝ ⟨sphericalHeatKernelOp d t f, hcont⟩

/-- `L²` contraction bound `‖U(t) f‖₂ ≤ ‖f‖₂` for `t > 0`. -/
theorem norm_toLp_sphericalHeatKernelOp_le (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    ‖(memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t f)‖ ≤ ‖f‖ := by
  let μ := rotorSphereMeasure (d + 1)
  have hf2 : Integrable (fun σ' ↦ (f : RotorSphere (d + 1) → ℝ) σ' ^ 2) μ :=
    (Lp.memLp f).integrable_sq
  have hU2 :
      Integrable (sphericalHeatKernelOp d t (fun σ' ↦ (f : RotorSphere (d + 1) → ℝ) σ' ^ 2)) μ :=
    (ContinuousMap.memLp μ ℝ (p := 1)
      ⟨_, continuous_sphericalHeatKernelOp_of_integrable d ht hf2⟩).integrable le_rfl
  have hLHS : ‖(memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t f)‖ ^ 2 =
      ∫ σ, (sphericalHeatKernelOp d t f σ) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sphericalHeatKernelOp d ht f).coeFn_toLp] with σ hσ
    rw [hσ, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  have hRHS : ‖f‖ ^ 2 = ∫ σ', (f : RotorSphere (d + 1) → ℝ) σ' ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun σ' ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hLHS, hRHS,
    ← integral_sphericalHeatKernelOp d ht hf2]
  exact integral_mono ((memLp_sphericalHeatKernelOp d ht f).integrable_sq) hU2
    (sphericalHeatKernelOp_sq_le d ht hf2)

theorem sphericalHeatKernelOp_toLp_add (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f g : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    (memLp_sphericalHeatKernelOp d ht (f + g)).toLp (sphericalHeatKernelOp d t ⇑(f + g)) =
      (memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t ⇑f) +
        (memLp_sphericalHeatKernelOp d ht g).toLp (sphericalHeatKernelOp d t ⇑g) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_sphericalHeatKernelOp d ht (f + g)).coeFn_toLp,
    (memLp_sphericalHeatKernelOp d ht f).coeFn_toLp,
    (memLp_sphericalHeatKernelOp d ht g).coeFn_toLp,
    Lp.coeFn_add ((memLp_sphericalHeatKernelOp d ht f).toLp _)
      ((memLp_sphericalHeatKernelOp d ht g).toLp _)] with σ hfg hf hg hadd1
  rw [hfg, hadd1, Pi.add_apply, hf, hg, sphericalHeatKernelOp_of_pos d ht,
    sphericalHeatKernelOp_of_pos d ht, sphericalHeatKernelOp_of_pos d ht, ← mul_add,
    ← integral_add
      (integrable_heatKernelUnnorm_mul d ht σ ((Lp.memLp f).integrable one_le_two))
      (integrable_heatKernelUnnorm_mul d ht σ ((Lp.memLp g).integrable one_le_two))]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with σ' hσ'
  rw [hσ', Pi.add_apply, mul_add]

theorem sphericalHeatKernelOp_toLp_smul (d : ℕ) {t : ℝ} (ht : 0 < t) (c : ℝ)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    (memLp_sphericalHeatKernelOp d ht (c • f)).toLp (sphericalHeatKernelOp d t ⇑(c • f)) =
      c • (memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t ⇑f) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_sphericalHeatKernelOp d ht (c • f)).coeFn_toLp,
    (memLp_sphericalHeatKernelOp d ht f).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_sphericalHeatKernelOp d ht f).toLp _)] with σ hcf hf hsmul1
  rw [hcf, hsmul1, Pi.smul_apply, hf, sphericalHeatKernelOp_of_pos d ht,
    sphericalHeatKernelOp_of_pos d ht, smul_eq_mul, ← mul_assoc, mul_comm c, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with σ' hσ'
  rw [hσ', Pi.smul_apply, smul_eq_mul]
  ring

theorem sphericalHeatKernelOp_toLp_bound (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    ‖(memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t f)‖ ≤ 1 * ‖f‖ := by
  simpa only [one_mul] using norm_toLp_sphericalHeatKernelOp_le d ht f

/-- Single-site spherical heat kernel operator $U(t)$ as a bounded linear operator on
$L^2(\mathbb{S}^d, d\sigma)$ (`ContinuousLinearMap.id` for $t \le 0$). -/
def sphericalHeatKernelCLM (d : ℕ) (t : ℝ) :
    Lp ℝ 2 (rotorSphereMeasure (d + 1)) →L[ℝ] Lp ℝ 2 (rotorSphereMeasure (d + 1)) :=
  if ht : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun f ↦ (memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t f)
        map_add' := sphericalHeatKernelOp_toLp_add d ht
        map_smul' := sphericalHeatKernelOp_toLp_smul d ht }
      1 (sphericalHeatKernelOp_toLp_bound d ht)
  else ContinuousLinearMap.id ℝ _

theorem sphericalHeatKernelCLM_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    sphericalHeatKernelCLM d t f =
      (memLp_sphericalHeatKernelOp d ht f).toLp (sphericalHeatKernelOp d t f) := by
  rw [sphericalHeatKernelCLM, dite_eq_left_of_eq_true (eq_true ht)]
  rfl

theorem sphericalHeatKernelCLM_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0) :
    sphericalHeatKernelCLM d t = ContinuousLinearMap.id ℝ _ := by
  rw [sphericalHeatKernelCLM, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]

@[simp]
theorem sphericalHeatKernelCLM_zero (d : ℕ) :
    sphericalHeatKernelCLM d 0 = ContinuousLinearMap.id ℝ _ :=
  sphericalHeatKernelCLM_of_nonpos d le_rfl

theorem sphericalHeatKernelCLM_coeFn_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    (sphericalHeatKernelCLM d t f : RotorSphere (d + 1) → ℝ) =ᵐ[rotorSphereMeasure (d + 1)]
      sphericalHeatKernelOp d t f := by
  rw [sphericalHeatKernelCLM_of_pos d ht]
  exact (memLp_sphericalHeatKernelOp d ht f).coeFn_toLp

theorem sphericalHeatKernelCLM_toLp_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : C(RotorSphere (d + 1), ℝ)) :
    sphericalHeatKernelCLM d t (ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ f) =
      ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ
        ⟨sphericalHeatKernelOp d t f,
          continuous_sphericalHeatKernelOp_of_integrable d ht
            ((ContinuousMap.memLp (rotorSphereMeasure (d + 1)) ℝ (p := 1) f).integrable
              le_rfl)⟩ := by
  have hf_int : Integrable f (rotorSphereMeasure (d + 1)) :=
    (ContinuousMap.memLp (rotorSphereMeasure (d + 1)) ℝ (p := 1) f).integrable le_rfl
  let Uf : C(RotorSphere (d + 1), ℝ) :=
    ⟨sphericalHeatKernelOp d t f, continuous_sphericalHeatKernelOp_of_integrable d ht hf_int⟩
  refine Lp.ext ?_
  filter_upwards [sphericalHeatKernelCLM_coeFn_of_pos d ht _,
    ContinuousMap.coeFn_toLp (p := 2) (μ := rotorSphereMeasure (d + 1)) (𝕜 := ℝ) Uf] with σ h1 h2
  rw [h1, h2]
  simp only [Uf, ContinuousMap.coe_mk, sphericalHeatKernelOp_of_pos d ht]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards
    [ContinuousMap.coeFn_toLp (p := 2) (μ := rotorSphereMeasure (d + 1)) (𝕜 := ℝ) f] with σ' hσ'
  rw [hσ']

@[simp]
theorem sphericalHeatKernelCLM_const_one (d : ℕ) (t : ℝ) :
    sphericalHeatKernelCLM d t (ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ 1) =
      ContinuousMap.toLp 2 (rotorSphereMeasure (d + 1)) ℝ 1 := by
  by_cases ht : 0 < t
  · rw [sphericalHeatKernelCLM_toLp_of_pos d ht]
    congr 1
    ext σ
    exact sphericalHeatKernelOp_const_one d t σ
  · rw [sphericalHeatKernelCLM_of_nonpos d (not_lt.mp ht), ContinuousLinearMap.id_apply]

/-- Contraction bound `‖U(t)‖ ≤ 1` on $L^2(\mathbb{S}^d, d\sigma)$ for all $t \in \mathbb{R}$. -/
theorem norm_sphericalHeatKernelCLM_le_one (d : ℕ) (t : ℝ) :
    ‖sphericalHeatKernelCLM d t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [sphericalHeatKernelCLM, dite_eq_left_of_eq_true (eq_true ht)]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · rw [sphericalHeatKernelCLM_of_nonpos d (not_lt.mp ht)]
    exact ContinuousLinearMap.norm_id_le

/-- Chernoff `(0, 1)`-power-boundedness of `t ↦ sphericalHeatKernelCLM d t` on `ℝ≥0`. -/
theorem isChernoffPowerBounded_sphericalHeatKernelCLM (d : ℕ) :
    TauCeti.Semigroups.IsChernoffPowerBounded (fun t : ℝ≥0 ↦ sphericalHeatKernelCLM d t) 0 1 :=
  TauCeti.Semigroups.IsChernoffPowerBounded.of_norm_le_one (sphericalHeatKernelCLM_zero d)
    fun t ↦ norm_sphericalHeatKernelCLM_le_one d t

/-- Self-adjointness of `sphericalHeatKernelCLM d t` on $L^2(\mathbb{S}^d, d\sigma)$. -/
theorem inner_sphericalHeatKernelCLM_eq (d : ℕ) (t : ℝ)
    (f g : Lp ℝ 2 (rotorSphereMeasure (d + 1))) :
    ⟪sphericalHeatKernelCLM d t f, g⟫ = ⟪f, sphericalHeatKernelCLM d t g⟫ := by
  by_cases ht : 0 < t
  · let μ := rotorSphereMeasure (d + 1)
    let c := heatKernelNormConst d t
    have hprod : Integrable (fun q : RotorSphere (d + 1) × RotorSphere (d + 1) ↦
        heatKernelUnnorm d t q.1 q.2 * ((g : RotorSphere (d + 1) → ℝ) q.1 *
          (f : RotorSphere (d + 1) → ℝ) q.2)) (μ.prod μ) := by
      have hfg : Integrable (fun q : RotorSphere (d + 1) × RotorSphere (d + 1) ↦
          (g : RotorSphere (d + 1) → ℝ) q.1 * (f : RotorSphere (d + 1) → ℝ) q.2) (μ.prod μ) :=
        ((Lp.memLp g).integrable one_le_two).mul_prod ((Lp.memLp f).integrable one_le_two)
      refine hfg.bdd_mul (c := 1) (continuous_heatKernelUnnorm d t).aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (heatKernelUnnorm_pos d t q.1 q.2)]
      exact heatKernelUnnorm_le_one d ht q.1 q.2
    have hLHS : ⟪sphericalHeatKernelCLM d t f, g⟫ =
        c * ∫ σ, ∫ σ', heatKernelUnnorm d t σ σ' * ((g : _ → ℝ) σ * (f : _ → ℝ) σ') ∂μ ∂μ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [sphericalHeatKernelCLM_coeFn_of_pos d ht f] with σ hσ
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hσ,
        sphericalHeatKernelOp_of_pos d ht, ← mul_assoc, mul_comm ((g : _ → ℝ) σ), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ' ↦ ?_)
      dsimp only
      ring
    have hRHS : ⟪f, sphericalHeatKernelCLM d t g⟫ =
        c * ∫ σ', ∫ σ, heatKernelUnnorm d t σ σ' * ((g : _ → ℝ) σ * (f : _ → ℝ) σ') ∂μ ∂μ := by
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [sphericalHeatKernelCLM_coeFn_of_pos d ht g] with σ' hσ'
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hσ',
        sphericalHeatKernelOp_of_pos d ht, mul_assoc]
      congr 1
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
      dsimp only
      rw [heatKernelUnnorm_symm d t σ σ']
      ring
    rw [hLHS, hRHS, integral_integral_swap hprod]
  · simp [sphericalHeatKernelCLM_of_nonpos d (not_lt.mp ht)]

/-! ### 3. Hemisphere Coordinate Representation Around Any Pole $\sigma \in \mathbb{S}^d$ -/

/-- Surface area $A_d = 2 \pi^{(d+1)/2} / \Gamma((d+1)/2)$ of the unit $d$-sphere
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
def sphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d + 1 : ℝ) / 2) / Real.Gamma ((d + 1 : ℝ) / 2)

theorem sphereArea_pos (d : ℕ) : 0 < sphereArea d := by
  dsimp only [sphereArea]
  have hpi : 0 < Real.pi ^ ((d + 1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgam : 0 < Real.Gamma ((d + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Open hemisphere $\{ \sigma' \in \mathbb{S}^d \mid \langle \sigma, \sigma' \rangle > 0 \}$
centered at $\sigma \in \mathbb{S}^d$. -/
def openHemisphere (d : ℕ) (σ : RotorSphere (d + 1)) : Set (RotorSphere (d + 1)) :=
  {σ' : RotorSphere (d + 1) |
    0 < ⟪(σ : EuclideanSpace ℝ (Fin (d + 1))), (σ' : EuclideanSpace ℝ (Fin (d + 1)))⟫}

theorem isOpen_openHemisphere (d : ℕ) (σ : RotorSphere (d + 1)) :
    IsOpen (openHemisphere d σ) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

theorem measurableSet_openHemisphere (d : ℕ) (σ : RotorSphere (d + 1)) :
    MeasurableSet (openHemisphere d σ) :=
  (isOpen_openHemisphere d σ).measurableSet

/-- Isometric embedding of $\mathbb{R}^d$ into $\{0\} \times \mathbb{R}^d \subset \mathbb{R}^{d+1}$,
orthogonal to `northPole d`. -/
def embedOrthNorth (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (Fin.cons 0 x.ofLp)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

@[simp]
theorem embedOrthNorth_apply_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (embedOrthNorth d x).ofLp 0 = 0 := rfl

@[simp]
theorem embedOrthNorth_apply_succ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (embedOrthNorth d x).ofLp i.succ = x.ofLp i := rfl

/-- Orthogonal transformation of $\mathbb{R}^{d+1}$ mapping `northPole d` to `σ`
(and the identity when `σ = northPole d`). -/
def poleAlign (d : ℕ) (σ : RotorSphere (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  if _ : σ = northPole d then LinearIsometryEquiv.refl ℝ _
  else Classical.choose
    (MulAction.exists_smul_eq
      (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
      (northPole d) σ)

theorem poleAlign_northPole_self (d : ℕ) :
    poleAlign d (northPole d) = LinearIsometryEquiv.refl ℝ _ := by
  simp [poleAlign]

theorem poleAlign_northPole (d : ℕ) (σ : RotorSphere (d + 1)) :
    poleAlign d σ (northPole d : EuclideanSpace ℝ (Fin (d + 1))) =
      (σ : EuclideanSpace ℝ (Fin (d + 1))) := by
  by_cases h : σ = northPole d
  · subst h
    simp [poleAlign_northPole_self]
  · have halign : poleAlign d σ = Classical.choose
        (MulAction.exists_smul_eq
          (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
          (northPole d) σ) := by
      rw [poleAlign, dite_eq_right_of_eq_false (eq_false h)]
    rw [halign, ← LinearIsometryEquiv.coe_smul_unitSphere]
    have hspec := Classical.choose_spec
      (MulAction.exists_smul_eq
        (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
        (northPole d) σ)
    exact congrArg Subtype.val hspec

/-- Isometric embedding of $\mathbb{R}^d$ onto the hyperplane $(\mathbb{R}\sigma)^\perp$
orthogonal to $\sigma \in \mathbb{S}^d$. -/
def embedOrth (d : ℕ) (σ : RotorSphere (d + 1)) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (poleAlign d σ).toLinearIsometry.comp (embedOrthNorth d)

theorem embedOrth_northPole (d : ℕ) :
    embedOrth d (northPole d) = embedOrthNorth d := by
  ext x i
  simp [embedOrth, poleAlign_northPole_self]

theorem inner_pole_embedOrth (d : ℕ) (σ : RotorSphere (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪(σ : EuclideanSpace ℝ (Fin (d + 1))), embedOrth d σ x⟫ = 0 := by
  rw [← poleAlign_northPole d σ]
  change ⟪poleAlign d σ (northPole d : _), poleAlign d σ (embedOrthNorth d x)⟫ = 0
  rw [LinearIsometryEquiv.inner_map_map, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [northPole]

/-- Hemisphere chart $x \mapsto \sqrt{1 - |x|^2}\,\sigma + \mathrm{embedOrth}_d(\sigma)(x)$
parametrizing `openHemisphere d σ` over the unit ball of $\mathbb{R}^d$. -/
def hemisphereChart (d : ℕ) (σ : RotorSphere (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) : RotorSphere (d + 1) :=
  if hx : ‖x‖ ≤ 1 then
    ⟨Real.sqrt (1 - ‖x‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) + embedOrth d σ x, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.sqrt (1 - ‖x‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) +
          embedOrth d σ x‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_eq_of_mem_sphere σ, mul_one,
          Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hx)),
          LinearIsometry.norm_map, inner_smul_left, inner_pole_embedOrth]
        ring
      nlinarith [norm_nonneg (Real.sqrt (1 - ‖x‖ ^ 2) •
        (σ : EuclideanSpace ℝ (Fin (d + 1))) + embedOrth d σ x)]⟩
  else σ

theorem coe_hemisphereChart_of_norm_le_one (d : ℕ) (σ : RotorSphere (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    (hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) =
      Real.sqrt (1 - ‖x‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) + embedOrth d σ x := by
  simp [hemisphereChart, hx]

theorem coe_hemisphereChart_of_mem_ball (d : ℕ) (σ : RotorSphere (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) :
    (hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) =
      Real.sqrt (1 - ‖x‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) + embedOrth d σ x :=
  coe_hemisphereChart_of_norm_le_one d σ (le_of_lt (mem_ball_zero_iff.mp hx))

@[simp]
theorem hemisphereChart_zero (d : ℕ) (σ : RotorSphere (d + 1)) :
    hemisphereChart d σ 0 = σ := by
  ext1
  rw [coe_hemisphereChart_of_norm_le_one d σ (by simp)]
  simp

theorem hemisphereChart_mem_openHemisphere (d : ℕ) (σ : RotorSphere (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) :
    hemisphereChart d σ x ∈ openHemisphere d σ := by
  dsimp only [openHemisphere]
  rw [mem_ofPred_eq, coe_hemisphereChart_of_mem_ball d σ hx, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere σ,
    inner_pole_embedOrth, add_zero, one_pow, mul_one, Real.sqrt_pos]
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  nlinarith [norm_nonneg x]

theorem image_ball_hemisphereChart (d : ℕ) (σ : RotorSphere (d + 1)) :
    hemisphereChart d σ '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = openHemisphere d σ := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hx ↦
    hemisphereChart_mem_openHemisphere d σ hx) fun σ' hσ' ↦ ?_
  let u : EuclideanSpace ℝ (Fin (d + 1)) :=
    (poleAlign d σ).symm (σ' : EuclideanSpace ℝ (Fin (d + 1)))
  have hu_norm : ‖u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere σ']
  have hu0 : 0 < u.ofLp 0 := by
    have hinner : ⟪(northPole d : EuclideanSpace ℝ (Fin (d + 1))), u⟫ =
        ⟪(σ : EuclideanSpace ℝ (Fin (d + 1))), (σ' : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      rw [← poleAlign_northPole d σ, ← LinearIsometryEquiv.inner_map_map (poleAlign d σ),
        LinearIsometryEquiv.apply_symm_apply]
    have hcoord : ⟪(northPole d : EuclideanSpace ℝ (Fin (d + 1))), u⟫ = u.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp [northPole]
    rw [← hcoord, hinner]
    exact hσ'
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Fin.tail u.ofLp)
  have hu_sq : u.ofLp 0 ^ 2 + ‖x‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow, Fin.sum_univ_succ] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin d, u.ofLp i.succ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    linarith
  have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff]
    have hlt : ‖x‖ ^ 2 < 1 ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hlt
  refine ⟨x, hx_ball, Subtype.ext ?_⟩
  rw [coe_hemisphereChart_of_mem_ball d σ hx_ball]
  have hsqrt : Real.sqrt (1 - ‖x‖ ^ 2) = u.ofLp 0 := by
    rw [show 1 - ‖x‖ ^ 2 = u.ofLp 0 ^ 2 by linarith, Real.sqrt_sq hu0.le]
  rw [hsqrt, ← poleAlign_northPole d σ]
  have hemb : embedOrth d σ x = poleAlign d σ (embedOrthNorth d x) := rfl
  rw [hemb, ← map_smul, ← map_add]
  have hsum :
      u.ofLp 0 • (northPole d : EuclideanSpace ℝ (Fin (d + 1))) + embedOrthNorth d x = u := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [northPole]
    · intro j
      simp [northPole]
      rfl
  rw [hsum]
  exact (poleAlign d σ).apply_symm_apply _

theorem injOn_hemisphereChart (d : ℕ) (σ : RotorSphere (d + 1)) :
    Set.InjOn (hemisphereChart d σ) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro x hx y hy hxy
  have hcoe := congrArg ((poleAlign d σ).symm ∘ Subtype.val) hxy
  dsimp only [Function.comp_apply] at hcoe
  rw [coe_hemisphereChart_of_mem_ball d σ hx, coe_hemisphereChart_of_mem_ball d σ hy] at hcoe
  have h1 : ∀ z : EuclideanSpace ℝ (Fin d),
      (poleAlign d σ).symm
        (Real.sqrt (1 - ‖z‖ ^ 2) • (σ : EuclideanSpace ℝ (Fin (d + 1))) + embedOrth d σ z) =
      Real.sqrt (1 - ‖z‖ ^ 2) • (northPole d : EuclideanSpace ℝ (Fin (d + 1))) +
        embedOrthNorth d z := fun z ↦ by
    have hemb : embedOrth d σ z = poleAlign d σ (embedOrthNorth d z) := rfl
    rw [map_add, map_smul, ← poleAlign_northPole d σ, hemb,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [h1 x, h1 y] at hcoe
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp i.succ) hcoe
  simpa [northPole] using hi

/-- Chordal distance identity on the hemisphere (line 446):
$|\sigma'(x) - \sigma|^2 = 2(1 - \sqrt{1 - |x|^2})
  = |x|^2 (1 + |x|^2 (\sqrt{1 - |x|^2} + 1)^{-2})$. -/
theorem norm_sub_hemisphere_sq (d : ℕ) (σ : RotorSphere (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) :
    ‖(hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
        (σ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      2 * (1 - Real.sqrt (1 - ‖x‖ ^ 2)) ∧
    2 * (1 - Real.sqrt (1 - ‖x‖ ^ 2)) =
      ‖x‖ ^ 2 * (1 + ‖x‖ ^ 2 * (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s := Real.sqrt (1 - ‖x‖ ^ 2)
  have hs_sq : s ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt h1x
  have hs1 : s + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖x‖ ^ 2)]
  refine ⟨?_, ?_⟩
  · have hsplit :
        (hemisphereChart d σ x : EuclideanSpace ℝ (Fin (d + 1))) -
          (σ : EuclideanSpace ℝ (Fin (d + 1))) =
        (s - 1) • (σ : EuclideanSpace ℝ (Fin (d + 1))) + embedOrth d σ x := by
      rw [coe_hemisphereChart_of_mem_ball d σ hx, sub_smul, one_smul]
      abel
    rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere σ, mul_one, LinearIsometry.norm_map,
      inner_smul_left, inner_pole_embedOrth]
    nlinarith [sq_abs (s - 1)]
  · have hx_sq : ‖x‖ ^ 2 = (1 - s) * (s + 1) := by linarith
    rw [hx_sq]
    field_simp
    ring

/-- Counterexample to the literal $|x|^4$ exponent in `main.tex` lines 446, 450, and 453
(`arXiv:2209.11850v1`): for $d = 1$, $\sigma = e_0$, and $x = (1/2)$, $x \in B_1(0)$ yet
$|\sigma'(x) - \sigma|^2 \ne |x|^2 (1 + |x|^4 (\sqrt{1 - |x|^2} + 1)^{-2})$. -/
theorem hemisphere_chordal_sq_source_counterexample :
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    x ∈ Metric.ball 0 1 ∧
      ‖(hemisphereChart 1 (northPole 1) x : EuclideanSpace ℝ (Fin 2)) -
          (northPole 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≠
        ‖x‖ ^ 2 * (1 + ‖x‖ ^ 4 * (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ^ 2) := by
  intro x
  have hnorm : ‖x‖ = 1 / 2 := by
    have hx_eq : x = PiLp.single 2 (β := fun _ : Fin 1 ↦ ℝ) 0 (1 / 2 : ℝ) := rfl
    rw [hx_eq, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_ball_zero_iff, hnorm]
    norm_num
  refine ⟨hx, ?_⟩
  have hexact := norm_sub_hemisphere_sq 1 (northPole 1) hx
  rw [hexact.1, hexact.2]
  have hsq : ‖x‖ ^ 2 = 1 / 4 := by rw [hnorm]; norm_num
  have hpow4 : ‖x‖ ^ 4 = 1 / 16 := by rw [hnorm]; norm_num
  have hden_pos : 0 < (Real.sqrt (1 - ‖x‖ ^ 2) + 1)⁻¹ ^ 2 := by
    have hs : 0 ≤ Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_nonneg _
    positivity
  intro heq
  rw [hsq, hpow4] at heq
  rw [hsq] at hden_pos
  linarith

private def prodSplitLIE (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.fst p.snd.ofLp)
  invFun y := WithLp.toLp 2 (y.ofLp 0, WithLp.toLp 2 (Fin.tail y.ofLp))
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext1
    · rfl
    · ext i
      rfl
  right_inv y := by
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs]

private lemma hasFDerivAt_northHemisphere {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (1 - ‖y‖ ^ 2) • (northPole d : EuclideanSpace ℝ (Fin (d + 1))) +
          embedOrthNorth d y)
      ((prodSplitLIE d).toContinuousLinearMap.comp
        ((-(1 / Real.sqrt (1 - ‖x‖ ^ 2))) • innerSL ℝ x).normalGraphL) x := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hs_ne : Real.sqrt (1 - ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 - ‖y‖ ^ 2))
      ((-(1 / Real.sqrt (1 - ‖x‖ ^ 2))) • innerSL ℝ x) x := by
    refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).sqrt h1x.ne').congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp
  have htot := (hsqrt.smul_const (northPole d : EuclideanSpace ℝ (Fin (d + 1)))).add
    (embedOrthNorth d).toContinuousLinearMap.hasFDerivAt
  refine htot.congr_fderiv ?_
  ext v i
  refine Fin.cases ?_ ?_ i
  · simp [prodSplitLIE, northPole, smul_eq_mul]
  · intro j
    simp [prodSplitLIE, northPole]

private lemma normDet_fderiv_northHemisphere {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball 0 1) :
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (1 - ‖y‖ ^ 2) • (northPole d : EuclideanSpace ℝ (Fin (d + 1))) +
          embedOrthNorth d y) x).normDet =
      (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hs_pos : 0 < Real.sqrt (1 - ‖x‖ ^ 2) := Real.sqrt_pos.mpr h1x
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (-(1 / Real.sqrt (1 - ‖x‖ ^ 2))) • innerSL ℝ x
  rw [(hasFDerivAt_northHemisphere hx).fderiv]
  change ((prodSplitLIE d).toLinearIsometry.toLinearMap ∘ₗ A.normalGraphL.toLinearMap).normDet = _
  rw [LinearMap.normDet_comp]
  have hiso :
      ((prodSplitLIE d).toLinearIsometry.domRestrict
        (LinearMap.range A.normalGraphL.toLinearMap)).normDet = 1 :=
    LinearIsometry.normDet_eq_one
      ((prodSplitLIE d).toLinearIsometry.comp
        (LinearMap.range A.normalGraphL.toLinearMap).subtypeₗᵢ)
  rw [hiso, one_mul, ContinuousLinearMap.normDet_normalGraphL]
  have hAnorm : ‖A‖ ^ 2 = (1 - ‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), innerSL_apply_norm,
      mul_pow, one_div, inv_pow, Real.sq_sqrt h1x.le]
  have heq : 1 + ‖A‖ ^ 2 = (1 - ‖x‖ ^ 2)⁻¹ := by
    rw [hAnorm]
    have hne : 1 - ‖x‖ ^ 2 ≠ 0 := h1x.ne'
    field_simp
    ring
  rw [heq, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg h1x.le]
  ring_nf

/-- Hemisphere surface integral representation (line 448): for every pole $\sigma \in \mathbb{S}^d$
and function $g : \mathbb{S}^d \to \mathbb{R}$,
$\int_{\langle \sigma, \sigma'\rangle > 0} g(\sigma')\, d\sigma'
  = A_d^{-1} \int_{|x| < 1} g(\sigma'(x)) (1 - |x|^2)^{-1/2}\, dx$. -/
theorem setIntegral_hemisphere_eq_ball (d : ℕ) (σ : RotorSphere (d + 1))
    (g : RotorSphere (d + 1) → ℝ) :
    ∫ σ' in openHemisphere d σ, g σ' ∂rotorSphereMeasure (d + 1) =
      (sphereArea d)⁻¹ *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          g (hemisphereChart d σ x) * (1 - ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
  classical
  let T := poleAlign d σ
  let g₀ : RotorSphere (d + 1) → ℝ := fun τ ↦ g (T.unitSphereEquiv τ)
  have hchart_T : ∀ x : EuclideanSpace ℝ (Fin d),
      hemisphereChart d σ x = T.unitSphereEquiv (hemisphereChart d (northPole d) x) := by
    intro x
    ext1
    by_cases hx : ‖x‖ ≤ 1
    · rw [coe_hemisphereChart_of_norm_le_one d σ hx, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        coe_hemisphereChart_of_norm_le_one d (northPole d) hx, embedOrth_northPole,
        map_add, map_smul, poleAlign_northPole]
      rfl
    · simp [hemisphereChart, hx, T, poleAlign_northPole]
  have himg_hemi : T.unitSphereEquiv '' openHemisphere d (northPole d) = openHemisphere d σ := by
    ext σ'
    dsimp only [openHemisphere]
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      have h1 : (T.unitSphereEquiv τ : EuclideanSpace ℝ (Fin (d + 1))) = T (τ : _) :=
        LinearIsometryEquiv.coe_unitSphereEquiv_apply T τ
      have h2 : (σ : EuclideanSpace ℝ (Fin (d + 1))) = T (northPole d : _) :=
        (poleAlign_northPole d σ).symm
      rw [h1, h2, LinearIsometryEquiv.inner_map_map]
      exact hτ
    · intro hσ'
      refine ⟨T.unitSphereEquiv.symm σ', ?_, Equiv.apply_symm_apply _ _⟩
      have hinner : ⟪(northPole d : EuclideanSpace ℝ (Fin (d + 1))),
          (T.unitSphereEquiv.symm σ' : _)⟫ =
          ⟪(σ : EuclideanSpace ℝ (Fin (d + 1))), (σ' : _)⟫ := by
        rw [← poleAlign_northPole d σ, LinearIsometryEquiv.unitSphereEquiv_symm,
          LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          ← LinearIsometryEquiv.inner_map_map (poleAlign d σ),
          LinearIsometryEquiv.apply_symm_apply]
      rwa [hinner]
  let hT_meas : MeasurableEquiv (RotorSphere (d + 1)) (RotorSphere (d + 1)) :=
    (T.unitSphereIsometryEquiv.toHomeomorph).toMeasurableEquiv
  have hT_coe : (hT_meas : RotorSphere (d + 1) → RotorSphere (d + 1)) = T.unitSphereEquiv := by
    funext x
    ext1
    exact (LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply T x).trans
      (LinearIsometryEquiv.coe_unitSphereEquiv_apply T x).symm
  have hT_sub : (hT_meas : RotorSphere (d + 1) → RotorSphere (d + 1)) =
      Subtype.map T fun x hx ↦ by simpa using hx := by
    funext x
    ext1
    exact LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply T x
  have hmap_T : (rotorSphereMeasure (d + 1)).map hT_meas = rotorSphereMeasure (d + 1) := by
    rw [hT_sub, rotorSphereMeasure_def]
    exact T.map_uniformSphereMeasure
  have hstep1 : ∫ σ' in openHemisphere d σ, g σ' ∂rotorSphereMeasure (d + 1) =
      ∫ τ in openHemisphere d (northPole d), g₀ τ ∂rotorSphereMeasure (d + 1) := by
    calc ∫ σ' in openHemisphere d σ, g σ' ∂rotorSphereMeasure (d + 1)
        = ∫ σ' in hT_meas '' openHemisphere d (northPole d), g σ'
            ∂(rotorSphereMeasure (d + 1)).map hT_meas := by
          rw [hT_coe, himg_hemi, ← hT_coe, hmap_T]
      _ = ∫ τ in openHemisphere d (northPole d), g (hT_meas τ)
            ∂rotorSphereMeasure (d + 1) := by
          rw [hT_meas.measurableEmbedding.setIntegral_map, hT_meas.injective.preimage_image]
      _ = ∫ τ in openHemisphere d (northPole d), g₀ τ ∂rotorSphereMeasure (d + 1) := by
          simp_rw [hT_coe]
          rfl
  rw [hstep1, rotorSphereMeasure_def, TauCeti.Probability.uniformSphereMeasure_def,
    Measure.restrict_smul, integral_smul_measure, TauCeti.toSphere_volume_apply_univ]
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) = (d + 1 : ℝ) := by
    simp
  rw [hfinrank]
  change (ENNReal.ofReal (sphereArea d))⁻¹.toReal •
      ∫ τ in openHemisphere d (northPole d), g₀ τ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = _
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (sphereArea_pos d).le, smul_eq_mul]
  congr 1
  let G₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦
    if hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 then g₀ ⟨y, hy⟩ else 0
  have hemb_coe :
      MeasurableEmbedding ((↑) : RotorSphere (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hstep2 : ∫ τ in openHemisphere d (northPole d), g₀ τ
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      ∫ y in ((↑) : RotorSphere (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) ''
        openHemisphere d (northPole d), G₀ y ∂μHE[d] := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by simp
    have hsub : ((↑) : RotorSphere (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) ''
        openHemisphere d (northPole d) ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      Subtype.coe_image_subset _ _
    have hmu :
        (μHE[d] : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.map (↑) := by
      rw [← TauCeti.euclideanHausdorffMeasure_restrict_sphere, hdim]
    rw [← Measure.restrict_restrict_of_subset hsub, hmu,
      hemb_coe.setIntegral_map, hemb_coe.injective.preimage_image]
    refine setIntegral_congr_fun (measurableSet_openHemisphere d (northPole d)) fun τ _ ↦ ?_
    simp [G₀]
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y ↦
    Real.sqrt (1 - ‖y‖ ^ 2) • (northPole d : EuclideanSpace ℝ (Fin (d + 1))) + embedOrthNorth d y
  have hψ_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ψ x = (hemisphereChart d (northPole d) x : EuclideanSpace ℝ (Fin (d + 1))) := by
    intro x hx
    rw [coe_hemisphereChart_of_mem_ball d (northPole d) hx, embedOrth_northPole]
  have himg_ψ :
      ((↑) : RotorSphere (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) ''
        openHemisphere d (northPole d) =
      ψ '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [← image_ball_hemisphereChart d (northPole d), image_image]
    exact image_congr fun x hx ↦ (hψ_eq x hx).symm
  have hψ_inj : Set.InjOn ψ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro x hx y hy hxy
    rw [hψ_eq x hx, hψ_eq y hy] at hxy
    exact injOn_hemisphereChart d (northPole d) hx hy (Subtype.ext hxy)
  have hψ_fderiv_inj : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      Function.Injective (fderiv ℝ ψ x) := by
    intro x hx
    change Function.Injective (fderiv ℝ ψ x).toLinearMap
    rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.normDet_eq_zero_iff_ker_ne_bot.not]
    have hnd := normDet_fderiv_northHemisphere hx
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    change (fderiv ℝ ψ x).normDet ≠ 0
    rw [hnd]
    exact (Real.rpow_pos_of_pos h1x _).ne'
  have hdim_d : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    isOpen_ball.measurableSet (fun x hx ↦ (hasFDerivAt_northHemisphere hx).differentiableAt)
    hψ_fderiv_inj hψ_inj G₀
  rw [hdim_d] at harea
  rw [hstep2, himg_ψ, harea]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
  have hG₀ : G₀ (ψ x) = g (hemisphereChart d σ x) := by
    rw [hψ_eq x hx]
    simp [G₀, g₀, hchart_T x]
  rw [hG₀, smul_eq_mul, normDet_fderiv_northHemisphere hx, mul_comm]

end Papers.arxiv_2209_11850
end

