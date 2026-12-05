module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.IntegrodifferenceOperators
public import Papers.arxiv_2205_05556.PullbackConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spatial Ricker Operators: Regularity, Pullback Attractors, and Semilinear Decomposition

Operator-theoretic core of the spatial Ricker integrodifference equation from Section 5 (Example
5.6) of `arXiv:2205.05556v1`, formalized under standard Lean axioms on canonical `Mathlib`
carriers (`C(Ω, EucSpace 1)` and Bochner integrals).

## Main declarations

* `mul_exp_neg_nonneg`, `mul_exp_neg_le_exp_neg_one`, `abs_mul_exp_neg_sub_le`,
  `abs_exp_neg_sub_one_mul_sub_le`: scalar Ricker hump and global Lipschitz estimates on
  `[0, ∞)`.
* `rickerSet`, `rickerCone`, `rickerKernelGamma`, `spatialRickerKernel`, `spatialRickerDom`,
  `spatialRickerOp`: nonnegative state cone, maximal kernel mass $\gamma$, spatial Ricker Urysohn
  kernel, scalar majorant, and Urysohn operator.
* `hypH2_spatialRickerKernel`, `hypH3_spatialRickerKernel`, `hypH4At_spatialRickerKernel`,
  `hypH4_spatialRickerKernel`, `spatialRickerOp_apply_eq`, `spatialRickerOp_apply_zero`,
  `mapsTo_spatialRickerOp`, `norm_spatialRickerOp_sub_le`, `norm_spatialRickerOp_le`,
  `norm_spatialRickerOp_diff_param_le`, `existsUnique_pullbackAttractor_spatialRicker`: kernel
  hypotheses, cone invariance, Lipschitz and parameter-difference bounds, and pullback attractor
  existence and uniqueness.
* `spatialRickerLinOp`, `norm_spatialRickerLinOp`, `spatialRickerNonlinOp`,
  `spatialRickerOp_eq_lin_add_nonlin`, `norm_spatialRickerNonlinOp_sub_le`,
  `norm_spatialRickerNonlinOp_diff_param_le`: semilinear decomposition, exact linear operator
  norm $\|\mathscr{L}_t\| = \alpha_t \gamma$, and nonlinearity Lipschitz bounds.

## Source correspondence

* `ForwardPullbackDynamics.tex`, Section 5 (,
  Example 5.6, L1410--1445):
  * Spatial Ricker equation (, L1411--1424) and pullback attractor existence
    (L1424): `rickerSet`, `rickerCone`, `spatialRickerKernel`, `spatialRickerDom`,
    `spatialRickerOp`, `spatialRickerOp_apply_eq`, `spatialRickerOp_apply_zero`,
    `mapsTo_spatialRickerOp`, `hypH2_spatialRickerKernel`, `hypH3_spatialRickerKernel`,
    `existsUnique_pullbackAttractor_spatialRicker`.
  * Kernel mass $\gamma$, $(H_4)$, and global Lipschitz condition (,
    L1426--1432): `rickerKernelGamma`, `hypH4At_spatialRickerKernel`,
    `hypH4_spatialRickerKernel`, `norm_spatialRickerOp_sub_le`,
    `norm_spatialRickerOp_diff_param_le`.
  * Semilinear representation, exact operator norm $\|\mathscr{L}_t\| = \alpha_t \gamma$, and
    nonlinearity Lipschitz estimate (, L1433--1445): `spatialRickerLinOp`,
    `norm_spatialRickerLinOp`, `spatialRickerNonlinOp`, `spatialRickerOp_eq_lin_add_nonlin`,
    `norm_spatialRickerNonlinOp_sub_le`, `norm_spatialRickerNonlinOp_diff_param_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology MeasureTheory
open scoped NNReal ENNReal

/-! ### Scalar Ricker calculus & Lipschitz estimates -/

section ScalarRicker

/-- Nonnegativity `0 ≤ z * Real.exp (-z)` for `z ≥ 0`. -/
lemma mul_exp_neg_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ z * Real.exp (-z) :=
  mul_nonneg hz (Real.exp_pos (-z)).le

private lemma sub_mul_exp_neg_le (z c : ℝ) :
    (z - c) * Real.exp (-z) ≤ Real.exp (-(c + 1)) := by
  have h := mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (z - (c + 1))] : z - c ≤ Real.exp (z - (c + 1)))
    (Real.exp_pos (-z)).le
  rwa [show z - (c + 1) = z + (-(c + 1)) by ring, Real.exp_add, mul_right_comm, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul] at h

/-- Global Ricker hump bound `z * Real.exp (-z) ≤ Real.exp (-1)`. -/
lemma mul_exp_neg_le_exp_neg_one (z : ℝ) : z * Real.exp (-z) ≤ Real.exp (-1) := by
  simpa using sub_mul_exp_neg_le z 0

private lemma hasDerivAt_mul_exp_neg (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) ((1 - z) * Real.exp (-z)) z :=
  ((hasDerivAt_id z).mul ((hasDerivAt_id z).neg.exp)).congr_deriv (by dsimp; ring)

private lemma deriv_mul_exp_neg_bounds {z : ℝ} (hz : 0 ≤ z) :
    -Real.exp (-2) ≤ (1 - z) * Real.exp (-z) ∧ (1 - z) * Real.exp (-z) ≤ 1 := by
  have h1 := sub_mul_exp_neg_le z 1; norm_num at h1
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - z ≤ 1) (Real.exp_pos (-z)).le
  exact ⟨by linarith, by linarith [Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)]⟩

/-- Global `1`-Lipschitz estimate for `z ↦ z * Real.exp (-z)` on `[0, ∞)`. -/
theorem abs_mul_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u * Real.exp (-u) - v * Real.exp (-v)| ≤ |u - v| := by
  have hexp2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hbd : ∀ x ∈ Set.Ici (0 : ℝ), ‖deriv (fun t : ℝ ↦ t * Real.exp (-t)) x‖ ≤ 1 := fun x hx ↦ by
    rw [(hasDerivAt_mul_exp_neg x).deriv, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(deriv_mul_exp_neg_bounds hx).1], (deriv_mul_exp_neg_bounds hx).2⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hasDerivAt_mul_exp_neg x).differentiableAt) hbd (convex_Ici 0) hv hu

/-- Global `(1 + e^{-2})`-Lipschitz estimate for `z ↦ (Real.exp (-z) - 1) * z` on `[0, ∞)`. -/
theorem abs_exp_neg_sub_one_mul_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(Real.exp (-u) - 1) * u - (Real.exp (-v) - 1) * v| ≤ (1 + Real.exp (-2)) * |u - v| := by
  let g : ℝ → ℝ := fun t ↦ (Real.exp (-t) - 1) * t
  have hgd : ∀ x : ℝ, HasDerivAt g ((1 - x) * Real.exp (-x) - 1) x := fun x ↦
    ((hasDerivAt_mul_exp_neg x).sub (hasDerivAt_id x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; ring)
  have hbd : ∀ x ∈ Set.Ici (0 : ℝ), ‖deriv g x‖ ≤ 1 + Real.exp (-2) := fun x hx ↦ by
    rw [(hgd x).deriv, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(deriv_mul_exp_neg_bounds hx).1],
      by linarith [(deriv_mul_exp_neg_bounds hx).2, Real.exp_pos (-2)]⟩
  simpa [g, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hgd x).differentiableAt) hbd (convex_Ici 0) hv hu

private lemma abs_exp_neg_sub_one_mul_le {z : ℝ} (hz : 0 ≤ z) :
    |(Real.exp (-z) - 1) * z| ≤ z := by
  rw [abs_le]
  exact ⟨by nlinarith [Real.exp_pos (-z), Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)],
    by nlinarith [Real.exp_pos (-z), Real.exp_le_one_iff.mpr (by linarith : -z ≤ 0)]⟩

private noncomputable def eucUnit1 : EucSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private lemma norm_eucUnit1 : ‖eucUnit1‖ = 1 := by simp [eucUnit1]
private lemma eucSpace1_eq_smul (v : EucSpace 1) : v = (v 0) • eucUnit1 := by
  ext i; fin_cases i; simp [eucUnit1]
private lemma norm_smul_eucUnit1 (c : ℝ) : ‖c • eucUnit1‖ = |c| := by
  rw [norm_smul, norm_eucUnit1, mul_one, Real.norm_eq_abs]
private lemma norm_eucSpace1 (v : EucSpace 1) : ‖v‖ = |v 0| := by
  conv_lhs => rw [eucSpace1_eq_smul v]
  exact norm_smul_eucUnit1 (v 0)

end ScalarRicker

/-! ### Spatial Ricker kernel, regularity, pullback attractor, and Lipschitz bounds -/

section SpatialRickerPullback

/-- Nonnegative half-line cone $Z := \{z \in \mathbb{R}^1 : 0 \le z_0\}$ in `EucSpace 1`. -/
def rickerSet : Set (EucSpace 1) := {z : EucSpace 1 | 0 ≤ z 0}
lemma rickerSet_def : rickerSet = {z : EucSpace 1 | 0 ≤ z 0} := by rfl
@[simp] lemma mem_rickerSet_iff {z : EucSpace 1} : z ∈ rickerSet ↔ 0 ≤ z 0 := by rfl
lemma isClosed_rickerSet : IsClosed rickerSet :=
  isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- Cone $U := C(\Omega, \mathbb{R}_+)$ modeled on `ideStateSet Ω rickerSet`. -/
def rickerCone (Ω : Type*) [TopologicalSpace Ω] : Set C(Ω, EucSpace 1) :=
  ideStateSet Ω rickerSet
lemma rickerCone_def (Ω : Type*) [TopologicalSpace Ω] :
    rickerCone Ω = ideStateSet Ω rickerSet := by rfl
@[simp] lemma mem_rickerCone_iff {Ω : Type*} [TopologicalSpace Ω] {u : C(Ω, EucSpace 1)} :
    u ∈ rickerCone Ω ↔ ∀ x : Ω, 0 ≤ u x 0 := by
  rw [rickerCone_def, mem_ideStateSet_iff]; rfl
lemma isClosed_rickerCone {Ω : Type*} [TopologicalSpace Ω] : IsClosed (rickerCone Ω) :=
  isClosed_ideStateSet isClosed_rickerSet
lemma zero_mem_rickerCone {Ω : Type*} [TopologicalSpace Ω] :
    (0 : C(Ω, EucSpace 1)) ∈ rickerCone Ω := mem_rickerCone_iff.mpr fun _ ↦ le_rfl

/-- Maximal kernel mass $\gamma := \sup_{x \in \Omega} \int_\Omega k(x, y)\,d\mu(y)$. -/
noncomputable def rickerKernelGamma {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (k : C(Ω × Ω, ℝ)) : ℝ := ⨆ x : Ω, ∫ y, k (x, y) ∂μ
lemma rickerKernelGamma_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (k : C(Ω × Ω, ℝ)) :
    rickerKernelGamma μ k = ⨆ x : Ω, ∫ y, k (x, y) ∂μ := by rfl
lemma rickerKernelGamma_nonneg {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) : 0 ≤ rickerKernelGamma μ k :=
  Real.iSup_nonneg fun x ↦ integral_nonneg fun y ↦ hk (x, y)

/-- Spatial Ricker Urysohn kernel
$k_t(x, y, z) = (\alpha_t k(x, y) z_0 e^{-z_0} + b_t(x) / \mu(\Omega)) e_0$. -/
noncomputable def spatialRickerKernel {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ))
    (x y : Ω) (z : EucSpace 1) : EucSpace 1 :=
  (α_t * k (x, y) * z 0 * Real.exp (-z 0) + b_t x / (μ Set.univ).toReal) • eucUnit1
lemma spatialRickerKernel_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ)) :
    spatialRickerKernel μ α_t k b_t = fun x y z ↦
      (α_t * k (x, y) * z 0 * Real.exp (-z 0) + b_t x / (μ Set.univ).toReal) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

/-- Dominating majorant $\kappa_t(x, y) := |\alpha_t| e^{-1} k(x, y) + \|b_t\| / \mu(\Omega)$ for
`spatialRickerKernel`. -/
noncomputable def spatialRickerDom {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ))
    (x y : Ω) : ℝ := |α_t| * Real.exp (-1) * k (x, y) + ‖b_t‖ / (μ Set.univ).toReal
lemma spatialRickerDom_def {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] (μ : Measure Ω) (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ)) :
    spatialRickerDom μ α_t k b_t = fun x y ↦
      |α_t| * Real.exp (-1) * k (x, y) + ‖b_t‖ / (μ Set.univ).toReal := by rfl

/-- Spatial Ricker Urysohn operator $\mathscr{K}_t$ defined via `urysohnOp` on `rickerCone Ω`. -/
noncomputable def spatialRickerOp {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ))
    (u : C(Ω, EucSpace 1)) : C(Ω, EucSpace 1) :=
  urysohnOp μ (spatialRickerKernel μ α_t k b_t) rickerSet u
lemma spatialRickerOp_def {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ)) :
    spatialRickerOp μ α_t k b_t =
      urysohnOp μ (spatialRickerKernel μ α_t k b_t) rickerSet := by rfl

section KernelProps

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma integrable_kernelSlice (k : C(Ω × Ω, ℝ)) (x : Ω) :
    Integrable (fun y ↦ k (x, y)) μ :=
  (k.continuous.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_rickerSlice (k : C(Ω × Ω, ℝ)) (u : C(Ω, EucSpace 1)) (x : Ω) :
    Integrable (fun y ↦ k (x, y) * (u y 0) * Real.exp (-(u y 0))) μ := by
  have hu0 := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp u.continuous
  exact (((k.continuous.comp (Continuous.prodMk_right x)).mul hu0).mul
    (Real.continuous_exp.comp hu0.neg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma bddAbove_integral_kernelSlice (k : C(Ω × Ω, ℝ)) :
    BddAbove (Set.range fun x : Ω ↦ ∫ y, k (x, y) ∂μ) := by
  refine ⟨‖k‖ * (μ Set.univ).toReal, ?_⟩; rintro _ ⟨x, rfl⟩
  refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (integrable_kernelSlice k x).norm (integrable_const ‖k‖)
      fun y ↦ ContinuousMap.norm_coe_le_norm k (x, y)).trans_eq
      (by simp [Measure.real_def, mul_comm]))

lemma integral_le_rickerKernelGamma (k : C(Ω × Ω, ℝ)) (x : Ω) :
    ∫ y, k (x, y) ∂μ ≤ rickerKernelGamma μ k :=
  le_ciSup (bddAbove_integral_kernelSlice k) x

private lemma exists_delta_integral_sub_lt (f : C(Ω × Ω, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x x₀ : Ω, dist x x₀ < δ → ∫ y, ‖f (x, y) - f (x₀, y)‖ ∂μ < ε := by
  let M : ℝ := (μ Set.univ).toReal + 1
  have hM : 0 < M := by dsimp [M]; positivity
  rcases Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / M) (by positivity) with
    ⟨δ, hδ, hf⟩
  refine ⟨δ, hδ, fun x x₀ hx ↦ ?_⟩
  refine (integral_mono ((integrable_kernelSlice f x).sub (integrable_kernelSlice f x₀)).norm
    (integrable_const (ε / M)) fun y ↦ ?_).trans_lt ?_
  · have hd : dist ((x, y) : Ω × Ω) (x₀, y) < δ := by simpa [Prod.dist_eq] using hx
    simpa [dist_eq_norm] using (hf hd).le
  · simp only [integral_const, Measure.real_def, smul_eq_mul]
    exact (mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)).trans_eq
      (mul_div_cancel₀ ε hM.ne')

/-- Kernel regularity predicate `HypH2` holds for `spatialRickerKernel` on `rickerSet`. -/
theorem hypH2_spatialRickerKernel (α_t : ℝ) (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ)) :
    HypH2 μ (spatialRickerKernel μ α_t k b_t) rickerSet := by
  rw [hypH2_iff]
  refine ⟨fun x z _ ↦ ?_, Filter.Eventually.of_forall fun _ _ ↦ ?_, fun r hr ε hε ↦ ?_⟩
  · exact ((((continuous_const.mul (k.continuous.comp (Continuous.prodMk_right x))).mul
      continuous_const).mul continuous_const |>.add continuous_const).smul
      continuous_const).measurable
  · have hp : Continuous (fun z : EucSpace 1 ↦ z 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    exact (((continuous_const.mul hp).mul (Real.continuous_exp.comp hp.neg)).add
      continuous_const).smul continuous_const |>.continuousOn
  · let k₁ : C(Ω × Ω, ℝ) := (|α_t| * Real.exp (-1)) • k
    let k₂ : C(Ω × Ω, ℝ) := (1 / (μ Set.univ).toReal) • b_t.comp ⟨Prod.fst, continuous_fst⟩
    rcases exists_delta_integral_sub_lt (μ := μ) k₁ (half_pos hε) with ⟨δ₁, hδ₁, hk₁⟩
    rcases exists_delta_integral_sub_lt (μ := μ) k₂ (half_pos hε) with ⟨δ₂, hδ₂, hk₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x x₀ hx ↦ ?_⟩
    have h1i : Integrable (fun y ↦ ‖k₁ (x, y) - k₁ (x₀, y)‖) μ :=
      ((integrable_kernelSlice (μ := μ) k₁ x).sub (integrable_kernelSlice k₁ x₀)).norm
    have h2i : Integrable (fun y ↦ ‖k₂ (x, y) - k₂ (x₀, y)‖) μ :=
      ((integrable_kernelSlice (μ := μ) k₂ x).sub (integrable_kernelSlice k₂ x₀)).norm
    have hsSup : ∀ y : Ω, sSup ((fun z ↦ ‖spatialRickerKernel μ α_t k b_t x y z -
          spatialRickerKernel μ α_t k b_t x₀ y z‖) ''
          (rickerSet ∩ Metric.closedBall 0 r)) ≤
        ‖k₁ (x, y) - k₁ (x₀, y)‖ + ‖k₂ (x, y) - k₂ (x₀, y)‖ := fun y ↦
      csSup_le ⟨_, ⟨0, ⟨by simp, Metric.mem_closedBall_self hr.le⟩, rfl⟩⟩
        (by rintro _ ⟨z, hz, rfl⟩
            dsimp [spatialRickerKernel, k₁, k₂]; rw [← sub_smul, norm_smul_eucUnit1]
            have hze : |z 0 * Real.exp (-z 0)| ≤ Real.exp (-1) := by
              rw [abs_of_nonneg (mul_exp_neg_nonneg hz.1)]; exact mul_exp_neg_le_exp_neg_one (z 0)
            rw [show (α_t * k (x, y) * z 0 * Real.exp (-z 0) + b_t x / (μ Set.univ).toReal) -
                (α_t * k (x₀, y) * z 0 * Real.exp (-z 0) + b_t x₀ / (μ Set.univ).toReal) =
                α_t * (k (x, y) - k (x₀, y)) * (z 0 * Real.exp (-z 0)) +
                  (1 / (μ Set.univ).toReal * b_t x - 1 / (μ Set.univ).toReal * b_t x₀) by ring]
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            rw [← mul_sub, abs_mul, abs_mul, abs_mul (|α_t| * Real.exp (-1)),
              abs_of_nonneg (by positivity : 0 ≤ |α_t| * Real.exp (-1))]
            exact (mul_le_mul_of_nonneg_left hze (by positivity)).trans_eq (by ring))
    have hint : ∫ y, sSup ((fun z ↦ ‖spatialRickerKernel μ α_t k b_t x y z -
          spatialRickerKernel μ α_t k b_t x₀ y z‖) ''
          (rickerSet ∩ Metric.closedBall 0 r)) ∂μ ≤
        ∫ y, (‖k₁ (x, y) - k₁ (x₀, y)‖ + ‖k₂ (x, y) - k₂ (x₀, y)‖) ∂μ := by
      by_cases hi : Integrable (fun y ↦ sSup ((fun z ↦ ‖spatialRickerKernel μ α_t k b_t x y z -
          spatialRickerKernel μ α_t k b_t x₀ y z‖) '' (rickerSet ∩ Metric.closedBall 0 r))) μ
      · exact integral_mono hi (h1i.add h2i) hsSup
      · rw [integral_undef hi]; exact integral_nonneg fun y ↦ by positivity
    refine hint.trans_lt ?_
    rw [integral_add h1i h2i]
    linarith [hk₁ x x₀ (lt_of_lt_of_le hx (min_le_left _ _)),
      hk₂ x x₀ (lt_of_lt_of_le hx (min_le_right _ _))]

/-- Growth-majorant predicate `HypH3` holds for `spatialRickerKernel` with majorant
`spatialRickerDom` when `0 ≤ k`. -/
theorem hypH3_spatialRickerKernel (α_t : ℝ) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p)
    (b_t : C(Ω, ℝ)) :
    HypH3 μ (spatialRickerKernel μ α_t k b_t) rickerSet (spatialRickerDom μ α_t k b_t) := by
  rw [hypH3_iff]
  refine ⟨fun x y ↦ by have := hk (x, y); dsimp [spatialRickerDom]; positivity,
    fun x ↦ ((integrable_kernelSlice k x).const_mul _).add (integrable_const _), ?_,
    Filter.Eventually.of_forall fun y x z hz ↦ ?_⟩
  · rcases bddAbove_integral_kernelSlice (μ := μ) k with ⟨Mk, hMk⟩
    refine ⟨|α_t| * Real.exp (-1) * Mk + ‖b_t‖ / (μ Set.univ).toReal * (μ Set.univ).toReal, ?_⟩
    rintro _ ⟨x, rfl⟩; dsimp [spatialRickerDom]
    rw [integral_add ((integrable_kernelSlice k x).const_mul _) (integrable_const _),
      integral_const_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (hMk ⟨x, rfl⟩) (by positivity)) ?_
    simp [Measure.real_def, mul_comm]
  · dsimp [spatialRickerKernel, spatialRickerDom]; rw [norm_smul_eucUnit1]
    have hze : |z 0 * Real.exp (-z 0)| ≤ Real.exp (-1) := by
      rw [abs_of_nonneg (mul_exp_neg_nonneg hz)]; exact mul_exp_neg_le_exp_neg_one (z 0)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show α_t * k (x, y) * z 0 * Real.exp (-z 0) =
        (α_t * k (x, y)) * (z 0 * Real.exp (-z 0)) by ring, abs_mul, abs_mul,
        abs_of_nonneg (hk (x, y))]
      exact (mul_le_mul_of_nonneg_left hze (mul_nonneg (abs_nonneg _) (hk (x, y)))).trans_eq
        (by ring)
    · rw [abs_div, abs_of_nonneg ENNReal.toReal_nonneg]
      exact div_le_div_of_nonneg_right (ContinuousMap.norm_coe_le_norm b_t x)
        ENNReal.toReal_nonneg

lemma urysohnBound_spatialRickerDom_le [Nonempty Ω] {α_t : ℝ} (k : C(Ω × Ω, ℝ))
    (b_t : C(Ω, ℝ)) :
    urysohnBound μ (spatialRickerDom μ α_t k b_t) ≤
      |α_t| * Real.exp (-1) * rickerKernelGamma μ k + ‖b_t‖ := by
  rw [urysohnBound_def]; refine ciSup_le fun x ↦ ?_; dsimp [spatialRickerDom]
  rw [integral_add ((integrable_kernelSlice k x).const_mul _) (integrable_const _),
    integral_const_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (integral_le_rickerKernelGamma k x)
    (by positivity)) ?_
  simp only [integral_const, Measure.real_def, smul_eq_mul]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (μ Set.univ).toReal) with h0 | hpos
  · rw [← h0, zero_mul]; exact norm_nonneg b_t
  · rw [mul_div_cancel₀ _ hpos.ne']

/-- Pointwise vector evaluation formula for `spatialRickerOp` on `rickerCone Ω` when
`μ Set.univ ≠ 0` and `0 ≤ k`. -/
theorem spatialRickerOp_apply_eq (hμ : μ Set.univ ≠ 0) (α_t : ℝ) {k : C(Ω × Ω, ℝ)}
    (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ)) {u : C(Ω, EucSpace 1)} (hu : u ∈ rickerCone Ω) (x : Ω) :
    spatialRickerOp μ α_t k b_t u x =
      (α_t * ∫ y, k (x, y) * (u y 0) * Real.exp (-(u y 0)) ∂μ + b_t x) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have hm : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)
  rw [spatialRickerOp_def, urysohnOp_apply_of_mem (hypH2_spatialRickerKernel α_t k b_t)
    (hypH3_spatialRickerKernel α_t hk b_t) hu x]
  dsimp [spatialRickerKernel]; rw [integral_smul_const]; congr 1
  have hint := integrable_rickerSlice (μ := μ) k u x
  have hrew : (fun y ↦ α_t * k (x, y) * u y 0 * Real.exp (-u y 0) + b_t x / (μ Set.univ).toReal) =
      fun y ↦ α_t * (k (x, y) * u y 0 * Real.exp (-u y 0)) + b_t x / (μ Set.univ).toReal := by
    ext y; ring
  rw [hrew, integral_add (hint.const_mul α_t) (integrable_const _), integral_const_mul]
  simp [Measure.real_def, mul_div_cancel₀ _ hm.ne']

/-- Scalar coordinate evaluation formula for `spatialRickerOp` on `rickerCone Ω` when
`μ Set.univ ≠ 0` and `0 ≤ k`. -/
theorem spatialRickerOp_apply_zero (hμ : μ Set.univ ≠ 0) (α_t : ℝ) {k : C(Ω × Ω, ℝ)}
    (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ)) {u : C(Ω, EucSpace 1)} (hu : u ∈ rickerCone Ω) (x : Ω) :
    spatialRickerOp μ α_t k b_t u x 0 =
      α_t * ∫ y, k (x, y) * (u y 0) * Real.exp (-(u y 0)) ∂μ + b_t x := by
  rw [spatialRickerOp_apply_eq hμ α_t hk b_t hu x]; simp

/-- Cone invariance: when `μ Set.univ ≠ 0` and `α_t`, `k`, `b_t` are nonnegative,
`spatialRickerOp` maps `rickerCone Ω` into `rickerCone Ω`. -/
theorem mapsTo_spatialRickerOp (hμ : μ Set.univ ≠ 0) {α_t : ℝ} (hα : 0 ≤ α_t)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) {b_t : C(Ω, ℝ)} (hb : ∀ x, 0 ≤ b_t x) :
    MapsTo (spatialRickerOp μ α_t k b_t) (rickerCone Ω) (rickerCone Ω) :=
  fun u hu ↦ mem_rickerCone_iff.mpr fun x ↦ by
    rw [spatialRickerOp_apply_zero hμ α_t hk b_t hu x]
    exact add_nonneg (mul_nonneg hα (integral_nonneg fun y ↦ by
      have h1 : 0 ≤ u y 0 * Real.exp (-(u y 0)) :=
        mul_exp_neg_nonneg (mem_rickerCone_iff.mp hu y)
      rw [mul_assoc]; exact mul_nonneg (hk (x, y)) h1)) (hb x)

/-- Local Lipschitz kernel predicate `HypH4At` at any radius `r` holds for `spatialRickerKernel`
with majorant $\lambda_t(x, y) = \alpha_t k(x, y)$ when `0 ≤ α_t` and `0 ≤ k`. -/
theorem hypH4At_spatialRickerKernel {α_t : ℝ} (hα : 0 ≤ α_t) {k : C(Ω × Ω, ℝ)}
    (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ)) (r : ℝ) :
    HypH4At μ (spatialRickerKernel μ α_t k b_t) rickerSet r (fun x y ↦ α_t * k (x, y)) := by
  rw [hypH4At_iff]
  refine ⟨fun x y ↦ mul_nonneg hα (hk (x, y)), fun x ↦ (integrable_kernelSlice k x).const_mul α_t,
    ?_, Filter.Eventually.of_forall fun y x z hz z' hz' ↦ ?_⟩
  · rcases bddAbove_integral_kernelSlice (μ := μ) k with ⟨Mk, hMk⟩
    exact ⟨α_t * Mk, by rintro _ ⟨x, rfl⟩; dsimp; rw [integral_const_mul]; exact
      mul_le_mul_of_nonneg_left (hMk ⟨x, rfl⟩) hα⟩
  · dsimp [spatialRickerKernel]; rw [← sub_smul, norm_smul_eucUnit1, norm_eucSpace1]
    rw [show (α_t * k (x, y) * z 0 * Real.exp (-z 0) + b_t x / (μ Set.univ).toReal) -
      (α_t * k (x, y) * z' 0 * Real.exp (-z' 0) + b_t x / (μ Set.univ).toReal) =
      (α_t * k (x, y)) * (z 0 * Real.exp (-z 0) - z' 0 * Real.exp (-z' 0)) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg hα (hk (x, y)))]
    exact mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sub_le hz.1 hz'.1)
      (mul_nonneg hα (hk (x, y)))

/-- Global Lipschitz kernel predicate `HypH4` holds for `spatialRickerKernel` when `0 ≤ α_t` and
`0 ≤ k`. -/
theorem hypH4_spatialRickerKernel {α_t : ℝ} (hα : 0 ≤ α_t) {k : C(Ω × Ω, ℝ)}
    (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ)) :
    HypH4 μ (spatialRickerKernel μ α_t k b_t) rickerSet :=
  hypH4_iff.mpr fun r _ ↦ ⟨fun x y ↦ α_t * k (x, y), hypH4At_spatialRickerKernel hα hk b_t r⟩

/-- Global Lipschitz estimate on `rickerCone Ω` with constant `α_t * rickerKernelGamma μ k` when
`0 ≤ α_t` and `0 ≤ k`. -/
theorem norm_spatialRickerOp_sub_le [Nonempty Ω] {α_t : ℝ} (hα : 0 ≤ α_t) {k : C(Ω × Ω, ℝ)}
    (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ)) {u v : C(Ω, EucSpace 1)}
    (hu : u ∈ rickerCone Ω) (hv : v ∈ rickerCone Ω) :
    ‖spatialRickerOp μ α_t k b_t u - spatialRickerOp μ α_t k b_t v‖ ≤
      α_t * rickerKernelGamma μ k * ‖u - v‖ := by
  have hu_r : u ∈ ideStateSet Ω rickerSet ∩ Metric.closedBall 0 (max ‖u‖ ‖v‖) :=
    ⟨hu, mem_closedBall_zero_iff.mpr (le_max_left _ _)⟩
  have hv_r : v ∈ ideStateSet Ω rickerSet ∩ Metric.closedBall 0 (max ‖u‖ ‖v‖) :=
    ⟨hv, mem_closedBall_zero_iff.mpr (le_max_right _ _)⟩
  refine (norm_urysohnOp_sub_le (hypH2_spatialRickerKernel α_t k b_t)
    (hypH3_spatialRickerKernel α_t hk b_t)
    (hypH4At_spatialRickerKernel hα hk b_t (max ‖u‖ ‖v‖)) hu_r hv_r).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [urysohnBound_def]; refine ciSup_le fun x ↦ ?_
  rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_le_rickerKernelGamma k x) hα

/-- Uniform one-step supremum-norm bound on `spatialRickerOp` over `rickerCone Ω`. -/
lemma norm_spatialRickerOp_le [Nonempty Ω] {α_t : ℝ} (hα : 0 ≤ α_t) {k : C(Ω × Ω, ℝ)}
    (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ)) {u : C(Ω, EucSpace 1)} (hu : u ∈ rickerCone Ω) :
    ‖spatialRickerOp μ α_t k b_t u‖ ≤
      α_t * Real.exp (-1) * rickerKernelGamma μ k + ‖b_t‖ := by
  have hle := (norm_urysohnOp_le (hypH2_spatialRickerKernel α_t k b_t)
    (hypH3_spatialRickerKernel α_t hk b_t) hu).trans
    (urysohnBound_spatialRickerDom_le (μ := μ) (α_t := α_t) k b_t)
  rwa [abs_of_nonneg hα] at hle

/-- Parameter-difference supremum-norm bound on `spatialRickerOp` over `rickerCone Ω`. -/
lemma norm_spatialRickerOp_diff_param_le (hμ : μ Set.univ ≠ 0) (α₁ α₂ : ℝ)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) (b₁ b₂ : C(Ω, ℝ)) {u : C(Ω, EucSpace 1)}
    (hu : u ∈ rickerCone Ω) :
    ‖spatialRickerOp μ α₁ k b₁ u - spatialRickerOp μ α₂ k b₂ u‖ ≤
      |α₁ - α₂| * Real.exp (-1) * rickerKernelGamma μ k + ‖b₁ - b₂‖ := by
  have hγ0 := rickerKernelGamma_nonneg (μ := μ) hk
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, spatialRickerOp_apply_eq hμ α₁ hk b₁ hu x,
    spatialRickerOp_apply_eq hμ α₂ hk b₂ hu x, ← sub_smul, norm_smul,
    show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp, mul_one, Real.norm_eq_abs]
  let J : ℝ := ∫ y, k (x, y) * (u y 0) * Real.exp (-(u y 0)) ∂μ
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦ by
    rw [mul_assoc]
    exact mul_nonneg (hk (x, y)) (mul_exp_neg_nonneg (mem_rickerCone_iff.mp hu y))
  have hJle : J ≤ Real.exp (-1) * rickerKernelGamma μ k := by
    refine (integral_mono (integrable_rickerSlice k u x)
      ((integrable_kernelSlice k x).const_mul (Real.exp (-1))) fun y ↦ ?_).trans ?_
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one (u y 0))
        (hk (x, y))).trans_eq (mul_comm _ _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_le_rickerKernelGamma k x) (Real.exp_pos (-1)).le
  rw [show (α₁ * J + b₁ x) - (α₂ * J + b₂ x) = (α₁ - α₂) * J + (b₁ x - b₂ x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hJ0]
    exact (mul_le_mul_of_nonneg_left hJle (abs_nonneg _)).trans_eq (by ring)
  · simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (b₁ - b₂) x

/-- When `I` is unbounded below, `μ Set.univ ≠ 0`, `0 ≤ k`, and nonnegative sequences `α_t` and
`b_t` are bounded in norm on `stepSet I`, the nonautonomous spatial Ricker equation possesses a
unique bounded pullback attractor $\mathcal{A}^\ast \subseteq \mathbb{I} \times U$. -/
theorem existsUnique_pullbackAttractor_spatialRicker [Nonempty Ω] (hμ : μ Set.univ ≠ 0)
    {I : Set ℤ} (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I)
    {α : ℤ → ℝ} (hα_nonneg : ∀ t ∈ stepSet I, 0 ≤ α t) (hα_bdd : BddAbove (α '' stepSet I))
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p)
    {b : ℤ → C(Ω, ℝ)} (hb_nonneg : ∀ t ∈ stepSet I, ∀ x, 0 ≤ b t x)
    (hb_bdd : BddAbove ((fun t ↦ ‖b t‖) '' stepSet I)) :
    ∃! 𝒜 : Set (ℤ × C(Ω, EucSpace 1)),
      IsPullbackAttractor I (fun _ ↦ rickerCone Ω)
        (fun t ↦ spatialRickerOp μ (α t) k (b t)) 𝒜 ∧ IsBoundedNonaut I 𝒜 := by
  let g₀ : ℤ → Ω → EucSpace 1 → EucSpace 1 := fun _ _ _ ↦ 0
  let kSeq := fun t ↦ spatialRickerKernel μ (α t) k (b t)
  let κSeq := fun t ↦ spatialRickerDom μ (α t) k (b t)
  let F := fun t ↦ spatialRickerOp μ (α t) k (b t)
  have hg₀_op : ∀ t : ℤ, ∀ u : C(Ω, EucSpace 1),
      nemytskiiOp (g₀ t) rickerSet u = 0 := fun t u ↦ by
    rw [nemytskiiOp_def]; ext x i; split_ifs <;> rfl
  have hIdeEq : ideRhs μ g₀ kSeq rickerSet = F := by
    funext t u; rw [ideRhs_def, hg₀_op t u, zero_add]; rfl
  have hg_H1 : ∀ t ∈ stepSet I, HypH1 (g₀ t) rickerSet 0 0 := fun _ _ ↦
    hypH1_iff.mpr ⟨fun _ _ ↦ continuous_const, le_rfl, le_rfl,
      fun _ _ _ ↦ by simp [g₀], fun _ _ _ _ _ ↦ by simp [g₀]⟩
  rcases hα_bdd with ⟨Mα, hMα⟩; rcases hb_bdd with ⟨Mb, hMb⟩
  have hρ_bdd : BddAbove ((fun t ↦ urysohnBound μ (κSeq t)) '' stepSet I) := by
    refine ⟨max 0 Mα * Real.exp (-1) * rickerKernelGamma μ k + Mb, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hle := urysohnBound_spatialRickerDom_le (μ := μ) (α_t := α t) k (b t)
    rw [abs_of_nonneg (hα_nonneg t ht)] at hle
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hMα ⟨t, ht, rfl⟩).trans (le_max_right 0 Mα))
        (Real.exp_pos (-1)).le) (rickerKernelGamma_nonneg hk)) (hMb ⟨t, ht, rfl⟩))
  have hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (rickerCone Ω) (rickerCone Ω) := fun t ht ↦
    mapsTo_spatialRickerOp hμ (hα_nonneg t ht) hk (hb_nonneg t ht)
  have hpb := ((prop_ide_dissipativity hI isClosed_rickerSet hg_H1
    (fun t _ ↦ hypH2_spatialRickerKernel (α t) k (b t))
    (fun t _ ↦ hypH3_spatialRickerKernel (α t) hk (b t))
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ hρ_bdd
    (fun t ht ↦ by rw [hIdeEq]; exact hMaps t ht)).2.2.2.2 hbot).2.1
  rw [hIdeEq] at hpb
  let G : ℤ → C(Ω, EucSpace 1) → C(Ω, EucSpace 1) := fun _ _ ↦ 0
  have hLip0 := (LipschitzWith.const (0 : C(Ω, EucSpace 1))).lipschitzOnWith (s := rickerCone Ω)
  have hdar0 : ∀ s : ℤ, darboConst (G s) (rickerCone Ω) = 0 := fun s ↦
    le_antisymm (darboConst_le_of_lipschitzOnWith hLip0) (darboConst_nonneg _ _)
  have hNe : ∃ ℬ₀ ⊆ extDomain I (fun _ ↦ rickerCone Ω),
      IsBoundedNonaut I ℬ₀ ∧ IsFibreNonempty I ℬ₀ :=
    ⟨I ×ˢ {(0 : C(Ω, EucSpace 1))},
      fun ⟨t, u⟩ ⟨ht, hu⟩ ↦ mem_extDomain_iff.mpr
        ⟨ht, by rw [show u = 0 from mem_singleton_iff.mp hu]; exact zero_mem_rickerCone⟩,
      isBoundedNonaut_iff.mpr ⟨1, 0, zero_lt_one, fun t ht u hu ↦ by
        have hu0 : u = 0 := by simpa [ht] using mem_nonautFibre_iff.mp hu
        subst hu0; simp⟩,
      isFibreNonempty_iff.mpr fun t ht ↦ ⟨0, by simp [ht]⟩⟩
  exact existsUnique_isPullbackAttractor_of_additive hI hbot (fun _ _ ↦ isClosed_rickerCone)
    hMaps (fun _ _ _ _ ↦ (zero_add _).symm) (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ hasDarboCondition_iff.mpr ⟨0, HasDarboWith.lipschitzOnWith hLip0⟩)
    (fun t _ ↦ isCompletelyContinuousOn_urysohnOp
      (hypH2_spatialRickerKernel (α t) k (b t)) (hypH3_spatialRickerKernel (α t) hk (b t)))
    (isUniformlyPullbackDissipative_iff.mpr ⟨_, hpb⟩) hNe
    (fun T _ ↦ tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      Finset.prod_eq_zero (i := T - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (hdar0 (T - 1)))

end KernelProps
end SpatialRickerPullback

/-! ### Semilinear decomposition and exact linear operator norm -/

section SemilinearRicker

private noncomputable def rickerPhi {Ω : Type*} [TopologicalSpace Ω]
    (u : C(Ω, EucSpace 1)) : C(Ω, EucSpace 1) :=
  ⟨fun y ↦ ((Real.exp (-(u y 0)) - 1) * (u y 0)) • eucUnit1, by
    have hu0 := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp u.continuous
    exact (((Real.continuous_exp.comp hu0.neg).sub continuous_const).mul hu0).smul
      continuous_const⟩

private lemma rickerPhi_apply {Ω : Type*} [TopologicalSpace Ω]
    (u : C(Ω, EucSpace 1)) (y : Ω) :
    rickerPhi u y = ((Real.exp (-(u y 0)) - 1) * (u y 0)) • eucUnit1 := by rfl

private noncomputable def rickerConstVec {Ω : Type*} [TopologicalSpace Ω]
    (b_t : C(Ω, ℝ)) : C(Ω, EucSpace 1) :=
  ⟨fun x ↦ (b_t x) • eucUnit1, b_t.continuous.smul continuous_const⟩

private lemma rickerConstVec_apply {Ω : Type*} [TopologicalSpace Ω]
    (b_t : C(Ω, ℝ)) (x : Ω) :
    rickerConstVec b_t x = (b_t x) • eucUnit1 := by rfl

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

private lemma integrable_kernelSmul (μ : Measure Ω) [IsFiniteMeasure μ] (k : C(Ω × Ω, ℝ))
    (u : C(Ω, EucSpace 1)) (x : Ω) : Integrable (fun y ↦ k (x, y) • u y) μ :=
  ((k.continuous.comp (Continuous.prodMk_right x)).smul
    u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_linearKernelIntegral (μ : Measure Ω) [IsFiniteMeasure μ] (α_t : ℝ)
    (k : C(Ω × Ω, ℝ)) (u : C(Ω, EucSpace 1)) :
    Continuous (fun x : Ω ↦ α_t • ∫ y, k (x, y) • u y ∂μ) := by
  have hc : Continuous (fun x : Ω ↦ ∫ y, k (x, y) • u y ∂μ) := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    rcases exists_delta_integral_sub_lt (μ := μ) k (div_pos hε (by positivity : 0 < ‖u‖ + 1)) with
      ⟨δ, hδ, hk_d⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [dist_eq_norm, ← integral_sub (integrable_kernelSmul μ k u x)
      (integrable_kernelSmul μ k u x₀)]
    calc ‖∫ y, (k (x, y) • u y - k (x₀, y) • u y) ∂μ‖
        ≤ ∫ y, ‖k (x, y) • u y - k (x₀, y) • u y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖k (x, y) - k (x₀, y)‖ * (‖u‖ + 1) ∂μ := integral_mono
            ((integrable_kernelSmul μ k u x).sub (integrable_kernelSmul μ k u x₀)).norm
            ((((integrable_kernelSlice k x).sub (integrable_kernelSlice k x₀)).norm).mul_const _)
            fun y ↦ by
              rw [← sub_smul, norm_smul]
              exact mul_le_mul_of_nonneg_left
                ((ContinuousMap.norm_coe_le_norm u y).trans (by linarith)) (norm_nonneg _)
      _ = (∫ y, ‖k (x, y) - k (x₀, y)‖ ∂μ) * (‖u‖ + 1) := integral_mul_const _ _
      _ < (ε / (‖u‖ + 1)) * (‖u‖ + 1) := mul_lt_mul_of_pos_right (hk_d x x₀ hx) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact hc.const_smul α_t

/-- Continuous linear integral operator
$\mathscr{L}_t u(x) = \alpha_t \int_\Omega k(x, y) u(y)\,d\mu(y)$ on `C(Ω, EucSpace 1)`. -/
noncomputable def spatialRickerLinOp (μ : Measure Ω) [IsFiniteMeasure μ] (α_t : ℝ)
    (k : C(Ω × Ω, ℝ)) : C(Ω, EucSpace 1) →L[ℝ] C(Ω, EucSpace 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun x ↦ α_t • ∫ y, k (x, y) • u y ∂μ,
        continuous_linearKernelIntegral μ α_t k u⟩
      map_add' := fun u v ↦ by
        refine ContinuousMap.ext fun x ↦ ?_
        change α_t • ∫ y, k (x, y) • (u y + v y) ∂μ =
          α_t • ∫ y, k (x, y) • u y ∂μ + α_t • ∫ y, k (x, y) • v y ∂μ
        have hrew : (fun y ↦ k (x, y) • (u y + v y)) =
            fun y ↦ k (x, y) • u y + k (x, y) • v y := funext fun y ↦ smul_add _ _ _
        rw [hrew, integral_add (integrable_kernelSmul μ k u x) (integrable_kernelSmul μ k v x),
          smul_add]
      map_smul' := fun c u ↦ by
        refine ContinuousMap.ext fun x ↦ ?_
        change α_t • ∫ y, k (x, y) • (c • u y) ∂μ = c • (α_t • ∫ y, k (x, y) • u y ∂μ)
        have hrew : (fun y ↦ k (x, y) • (c • u y)) = fun y ↦ c • (k (x, y) • u y) :=
          funext fun y ↦ smul_comm _ _ _
        rw [hrew, integral_smul, smul_comm α_t c] }
    (|α_t| * ‖k‖ * (μ Set.univ).toReal) fun u ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      change ‖α_t • ∫ y, k (x, y) • u y ∂μ‖ ≤ |α_t| * ‖k‖ * (μ Set.univ).toReal * ‖u‖
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : ‖∫ y, k (x, y) • u y ∂μ‖ ≤ ‖k‖ * (μ Set.univ).toReal * ‖u‖ :=
        (norm_integral_le_integral_norm _).trans ((integral_mono
          (integrable_kernelSmul μ k u x).norm (integrable_const (‖k‖ * ‖u‖)) fun y ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm k (x, y))
              (ContinuousMap.norm_coe_le_norm u y) (norm_nonneg _) (norm_nonneg _)).trans_eq
          (by simp [Measure.real_def]; ring))
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg α_t)).trans_eq (by ring)

@[simp] lemma spatialRickerLinOp_apply (μ : Measure Ω) [IsFiniteMeasure μ] (α_t : ℝ)
    (k : C(Ω × Ω, ℝ)) (u : C(Ω, EucSpace 1)) (x : Ω) :
    spatialRickerLinOp μ α_t k u x = α_t • ∫ y, k (x, y) • u y ∂μ := by rfl

lemma spatialRickerLinOp_sub (μ : Measure Ω) [IsFiniteMeasure μ] (α₁ α₂ : ℝ) (k : C(Ω × Ω, ℝ)) :
    spatialRickerLinOp μ α₁ k - spatialRickerLinOp μ α₂ k =
      spatialRickerLinOp μ (α₁ - α₂) k := by ext u x i; simp [sub_smul]

lemma norm_spatialRickerLinOp_le {μ : Measure Ω} [IsFiniteMeasure μ] (α_t : ℝ)
    {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) :
    ‖spatialRickerLinOp μ α_t k‖ ≤ |α_t| * rickerKernelGamma μ k := by
  have hγ0 := rickerKernelGamma_nonneg (μ := μ) hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [spatialRickerLinOp_apply, norm_smul, Real.norm_eq_abs]
  have h1 : ‖∫ y, k (x, y) • u y ∂μ‖ ≤ rickerKernelGamma μ k * ‖u‖ :=
    (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_kernelSmul μ k u x).norm
      ((integrable_kernelSlice k x).mul_const ‖u‖) fun y ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk (x, y))]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u y) (hk (x, y))).trans
      ((integral_mul_const _ _).le.trans (mul_le_mul_of_nonneg_right
        (integral_le_rickerKernelGamma k x) (norm_nonneg u))))
  exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg α_t)).trans_eq (by ring)

/-- Exact operator norm identity `‖spatialRickerLinOp μ α_t k‖ = α_t * rickerKernelGamma μ k` on
nonempty compact `Ω` when `0 ≤ α_t` and `0 ≤ k`. -/
theorem norm_spatialRickerLinOp [Nonempty Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {α_t : ℝ}
    (hα : 0 ≤ α_t) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) :
    ‖spatialRickerLinOp μ α_t k‖ = α_t * rickerKernelGamma μ k := by
  refine le_antisymm ?_ ?_
  · simpa [abs_of_nonneg hα] using norm_spatialRickerLinOp_le (μ := μ) α_t hk
  let u₁ : C(Ω, EucSpace 1) := ContinuousMap.const Ω eucUnit1
  have hu₁ : ‖u₁‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ norm_eucUnit1.le
  have hx_le : ∀ x : Ω, α_t * ∫ y, k (x, y) ∂μ ≤ ‖spatialRickerLinOp μ α_t k‖ := fun x ↦ by
    have hval : spatialRickerLinOp μ α_t k u₁ x = (α_t * ∫ y, k (x, y) ∂μ) • eucUnit1 := by
      rw [spatialRickerLinOp_apply]; dsimp [u₁]; rw [integral_smul_const, smul_smul]
    calc α_t * ∫ y, k (x, y) ∂μ
        = ‖spatialRickerLinOp μ α_t k u₁ x‖ := by
          rw [hval, norm_smul_eucUnit1,
            abs_of_nonneg (mul_nonneg hα (integral_nonneg fun y ↦ hk (x, y)))]
      _ ≤ ‖spatialRickerLinOp μ α_t k‖ * ‖u₁‖ :=
          (ContinuousMap.norm_coe_le_norm _ x).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖spatialRickerLinOp μ α_t k‖ := by nlinarith [norm_nonneg (spatialRickerLinOp μ α_t k)]
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [zero_mul]; exact norm_nonneg (spatialRickerLinOp μ 0 k)
  · rw [rickerKernelGamma_def]
    exact (le_div_iff₀' hα_pos).mp
      (ciSup_le fun x ↦ (le_div_iff₀ hα_pos).mpr (by linarith [hx_le x]))

/-- Semilinear remainder operator
$\mathscr{N}_t(u)(x) = \alpha_t \int_\Omega k(x, y) (e^{-u(y)_0} - 1) u(y)_0\,d\mu(y) e_0 +
b_t(x) e_0$ on `C(Ω, EucSpace 1)`. -/
noncomputable def spatialRickerNonlinOp (μ : Measure Ω) [IsFiniteMeasure μ] (α_t : ℝ)
    (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ)) (u : C(Ω, EucSpace 1)) : C(Ω, EucSpace 1) :=
  spatialRickerLinOp μ α_t k (rickerPhi u) + rickerConstVec b_t

@[simp] lemma spatialRickerNonlinOp_apply_zero (μ : Measure Ω) [IsFiniteMeasure μ] (α_t : ℝ)
    (k : C(Ω × Ω, ℝ)) (b_t : C(Ω, ℝ)) (u : C(Ω, EucSpace 1)) (x : Ω) :
    spatialRickerNonlinOp μ α_t k b_t u x 0 =
      α_t * ∫ y, k (x, y) * ((Real.exp (-(u y 0)) - 1) * (u y 0)) ∂μ + b_t x := by
  dsimp [spatialRickerNonlinOp]
  rw [rickerConstVec_apply, spatialRickerLinOp_apply,
    show (fun y ↦ k (x, y) • rickerPhi u y) =
      fun y ↦ (k (x, y) * ((Real.exp (-(u y 0)) - 1) * (u y 0))) • eucUnit1 from
        funext fun y ↦ by rw [rickerPhi_apply, smul_smul],
    integral_smul_const, smul_smul]; simp [eucUnit1]

/-- Semilinear decomposition `spatialRickerOp = spatialRickerLinOp + spatialRickerNonlinOp` on
`rickerCone Ω` when `μ Set.univ ≠ 0` and `0 ≤ k`. -/
theorem spatialRickerOp_eq_lin_add_nonlin {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ Set.univ ≠ 0) (α_t : ℝ) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ))
    {u : C(Ω, EucSpace 1)} (hu : u ∈ rickerCone Ω) :
    spatialRickerOp μ α_t k b_t u =
      spatialRickerLinOp μ α_t k u + spatialRickerNonlinOp μ α_t k b_t u := by
  dsimp [spatialRickerNonlinOp]; rw [← add_assoc, ← map_add]
  refine ContinuousMap.ext fun x ↦ ?_
  rw [spatialRickerOp_apply_eq hμ α_t hk b_t hu x, ContinuousMap.add_apply,
    spatialRickerLinOp_apply, rickerConstVec_apply]
  have hsum : (fun y ↦ k (x, y) • (u + rickerPhi u) y) =
      fun y ↦ (k (x, y) * u y 0 * Real.exp (-u y 0)) • eucUnit1 := funext fun y ↦ by
    ext j; fin_cases j; rw [ContinuousMap.add_apply, rickerPhi_apply]; simp [eucUnit1]; ring
  rw [hsum, integral_smul_const, smul_smul, ← add_smul]; rfl

/-- Global Lipschitz bound on `rickerCone Ω` with constant
`α_t * (1 + Real.exp (-2)) * rickerKernelGamma μ k` for `spatialRickerNonlinOp`. -/
theorem norm_spatialRickerNonlinOp_sub_le [Nonempty Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α_t : ℝ} (hα : 0 ≤ α_t) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) (b_t : C(Ω, ℝ))
    {u v : C(Ω, EucSpace 1)} (hu : u ∈ rickerCone Ω) (hv : v ∈ rickerCone Ω) :
    ‖spatialRickerNonlinOp μ α_t k b_t u - spatialRickerNonlinOp μ α_t k b_t v‖ ≤
      α_t * (1 + Real.exp (-2)) * rickerKernelGamma μ k * ‖u - v‖ := by
  have hsub : spatialRickerNonlinOp μ α_t k b_t u - spatialRickerNonlinOp μ α_t k b_t v =
      spatialRickerLinOp μ α_t k (rickerPhi u - rickerPhi v) := by
    dsimp [spatialRickerNonlinOp]; rw [add_sub_add_right_eq_sub, ← map_sub]
  have hphi : ‖rickerPhi u - rickerPhi v‖ ≤ (1 + Real.exp (-2)) * ‖u - v‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
    rw [ContinuousMap.sub_apply, rickerPhi_apply, rickerPhi_apply, ← sub_smul, norm_smul_eucUnit1]
    refine (abs_exp_neg_sub_one_mul_sub_le (mem_rickerCone_iff.mp hu y)
      (mem_rickerCone_iff.mp hv y)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := ContinuousMap.norm_coe_le_norm (u - v) y
    rwa [ContinuousMap.sub_apply, norm_eucSpace1] at h1
  rw [hsub]
  calc ‖spatialRickerLinOp μ α_t k (rickerPhi u - rickerPhi v)‖
      ≤ ‖spatialRickerLinOp μ α_t k‖ * ‖rickerPhi u - rickerPhi v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (α_t * rickerKernelGamma μ k) * ((1 + Real.exp (-2)) * ‖u - v‖) := by
        rw [norm_spatialRickerLinOp hα hk]
        exact mul_le_mul_of_nonneg_left hphi (mul_nonneg hα (rickerKernelGamma_nonneg hk))
    _ = α_t * (1 + Real.exp (-2)) * rickerKernelGamma μ k * ‖u - v‖ := by ring

/-- Parameter-difference supremum-norm bound for `spatialRickerNonlinOp` on bounded cone balls. -/
lemma norm_spatialRickerNonlinOp_diff_param_le {μ : Measure Ω}
    [IsFiniteMeasure μ] (α₁ α₂ : ℝ) {k : C(Ω × Ω, ℝ)} (hk : ∀ p, 0 ≤ k p) (b₁ b₂ : C(Ω, ℝ))
    {u : C(Ω, EucSpace 1)} {r : ℝ} (hr : 0 < r) (hu : u ∈ rickerCone Ω ∩ Metric.ball 0 r) :
    ‖spatialRickerNonlinOp μ α₁ k b₁ u - spatialRickerNonlinOp μ α₂ k b₂ u‖ ≤
      |α₁ - α₂| * rickerKernelGamma μ k * r + ‖b₁ - b₂‖ := by
  have hsub : spatialRickerNonlinOp μ α₁ k b₁ u - spatialRickerNonlinOp μ α₂ k b₂ u =
      spatialRickerLinOp μ (α₁ - α₂) k (rickerPhi u) + rickerConstVec (b₁ - b₂) := by
    ext x i; dsimp [spatialRickerNonlinOp, rickerConstVec]
    rw [← spatialRickerLinOp_sub]; simp; ring
  have hphi_r : ‖rickerPhi u‖ ≤ r := (ContinuousMap.norm_le _ hr.le).mpr fun y ↦ by
    rw [rickerPhi_apply, norm_smul_eucUnit1]
    have huy : u y 0 ≤ ‖u‖ := by
      have h1 := ContinuousMap.norm_coe_le_norm u y
      rwa [norm_eucSpace1, abs_of_nonneg (mem_rickerCone_iff.mp hu.1 y)] at h1
    have hur : ‖u‖ ≤ r := by simpa [dist_zero_right] using (Metric.mem_ball.mp hu.2).le
    exact (abs_exp_neg_sub_one_mul_le (mem_rickerCone_iff.mp hu.1 y)).trans (huy.trans hur)
  have hb_norm : ‖rickerConstVec (b₁ - b₂)‖ ≤ ‖b₁ - b₂‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ by
      rw [rickerConstVec_apply, norm_smul_eucUnit1, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (b₁ - b₂) x
  rw [hsub]; refine (norm_add_le _ _).trans (add_le_add ?_ hb_norm)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul (norm_spatialRickerLinOp_le (μ := μ) (α₁ - α₂) hk) hphi_r (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (rickerKernelGamma_nonneg hk))).trans_eq (by ring))

end SemilinearRicker

end Papers.arxiv_2205_05556

end
