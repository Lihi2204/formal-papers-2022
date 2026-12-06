module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsStability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Star.Real

/-!
# Hellinger Stability of Trajectory Bayesian Posteriors

Formalization of the Hellinger-$L^2$ density expectation bound and local Lipschitz continuity
of the Bayesian posterior measure in Hellinger distance with respect to observation trajectories
from `arXiv:2206.02986v1`, together with a bivariate Gaussian state-space witness, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_02986.densityHellingerDist`,
  `Papers.arxiv_2206_02986.densityHellingerDist_triangle`,
  `Papers.arxiv_2206_02986.densityHellingerDist_le_two_mul`: Hellinger distance between
  nonnegative real density functions and its triangle inequality.
* `Papers.arxiv_2206_02986.abs_integral_mul_sub_le_hellingerDist`,
  `Papers.arxiv_2206_02986.abs_integral_mul_sub_le_two_mul_hellingerDist`: weighted $L^1$–$L^2$
  difference bounds controlled by `densityHellingerDist`.
* `Papers.arxiv_2206_02986.trajectoryObsPotential`,
  `Papers.arxiv_2206_02986.trajectoryPriorWeight`,
  `Papers.arxiv_2206_02986.trajectoryObsPosterior`: quadratic trajectory observation
  log-likelihood potential, prior integrability weight, and Bayesian posterior measure.
* `Papers.arxiv_2206_02986.isProbabilityMeasure_trajectoryObsPosterior`,
  `Papers.arxiv_2206_02986.hellingerDist_trajectoryObsPosterior_le`,
  `Papers.arxiv_2206_02986.hellingerDist_stateSeqObsPosterior_le`: probability normalization
  and local Lipschitz well-posedness of the Bayesian posterior in Hellinger distance.
* `Papers.arxiv_2206_02986.trajectoryObsPosterior_gaussian_witness`: bivariate standard
  Gaussian prior witness on $\mathbb{R}^2$ with coordinate observations.

## Source correspondence

* `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:
  `S3 Appendix`, `Theorem 2`, and `S4 Appendix`.
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02986

/-! ### Density Hellinger distance and weighted expectation bounds -/

section DensityHellinger

/-- Hellinger distance $d_{\mathrm{H}}(p_1 \nu, p_2 \nu)$ between two nonnegative real-valued
densities $p_1, p_2$ with respect to a reference measure $\nu$.

Note on normalization (`(R4)` in `arXiv:2206.02986v1`): `InformationTheory.hellingerDist` is
defined as $\sqrt{\int (\sqrt{p_1} - \sqrt{p_2})^2\,d\nu}$, which equals $\sqrt{2}$ times the
$\frac{1}{\sqrt{2}}$-normalized convention in `(R4)` while preserving all asymptotic limits and
Lipschitz bounds up to the constant factor $\sqrt{2}$. -/
@[nolint defsWithUnderscore]
noncomputable def densityHellingerDist {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p₁ p₂ : Y → ℝ) : ℝ :=
  InformationTheory.hellingerDist
    (ν.withDensity fun y ↦ ENNReal.ofReal (p₁ y))
    (ν.withDensity fun y ↦ ENNReal.ofReal (p₂ y))

/-- Unfolding equation for `densityHellingerDist`. -/
theorem densityHellingerDist_def {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p₁ p₂ : Y → ℝ) :
    densityHellingerDist ν p₁ p₂ =
      InformationTheory.hellingerDist
        (ν.withDensity fun y ↦ ENNReal.ofReal (p₁ y))
        (ν.withDensity fun y ↦ ENNReal.ofReal (p₂ y))  := by rfl

/-- The density Hellinger distance from a density to itself is zero. -/
@[simp, grind =]
theorem densityHellingerDist_self {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p : Y → ℝ) :
    densityHellingerDist ν p p = 0 := by
  rw [densityHellingerDist_def, InformationTheory.hellingerDist_self]

/-- Symmetry of `densityHellingerDist`. -/
theorem densityHellingerDist_comm {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p₁ p₂ : Y → ℝ) :
    densityHellingerDist ν p₁ p₂ = densityHellingerDist ν p₂ p₁ := by
  rw [densityHellingerDist_def, densityHellingerDist_def, InformationTheory.hellingerDist_comm]

/-- Nonnegativity of `densityHellingerDist`. -/
theorem densityHellingerDist_nonneg {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (p₁ p₂ : Y → ℝ) :
    0 ≤ densityHellingerDist ν p₁ p₂ :=
  InformationTheory.hellingerDist_nonneg _ _

private lemma isFiniteMeasure_withDensity_ofReal {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {p : Y → ℝ} (hp_nn : ∀ y, 0 ≤ p y) (hp_int : Integrable p ν) :
    IsFiniteMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (p y)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn)]
  exact ENNReal.ofReal_lt_top

/-- Triangle inequality for `densityHellingerDist` on nonnegative integrable densities. -/
theorem densityHellingerDist_triangle {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {p₁ p₂ p₃ : Y → ℝ}
    (hp₁_nn : ∀ y, 0 ≤ p₁ y) (hp₂_nn : ∀ y, 0 ≤ p₂ y) (hp₃_nn : ∀ y, 0 ≤ p₃ y)
    (hp₁_int : Integrable p₁ ν) (hp₂_int : Integrable p₂ ν) (hp₃_int : Integrable p₃ ν) :
    densityHellingerDist ν p₁ p₃ ≤
      densityHellingerDist ν p₁ p₂ + densityHellingerDist ν p₂ p₃ := by
  have := isFiniteMeasure_withDensity_ofReal ν hp₁_nn hp₁_int
  have := isFiniteMeasure_withDensity_ofReal ν hp₂_nn hp₂_int
  have := isFiniteMeasure_withDensity_ofReal ν hp₃_nn hp₃_int
  exact InformationTheory.hellingerDist_triangle _ _ _

/-- Two-step Hellinger bound: if both `p₁` and `p₂` lie within `ε` of a common integrable reference
density `pLim` in `densityHellingerDist`, then `densityHellingerDist ν p₁ p₂ ≤ 2 * ε`. -/
theorem densityHellingerDist_le_two_mul {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {p₁ p₂ pLim : Y → ℝ} {ε : ℝ}
    (hp₁_nn : ∀ y, 0 ≤ p₁ y) (hp₂_nn : ∀ y, 0 ≤ p₂ y) (hpLim_nn : ∀ y, 0 ≤ pLim y)
    (hp₁_int : Integrable p₁ ν) (hp₂_int : Integrable p₂ ν) (hpLim_int : Integrable pLim ν)
    (h₁ : densityHellingerDist ν p₁ pLim ≤ ε)
    (h₂ : densityHellingerDist ν p₂ pLim ≤ ε) :
    densityHellingerDist ν p₁ p₂ ≤ 2 * ε := by
  have htri := densityHellingerDist_triangle ν hp₁_nn hpLim_nn hp₂_nn hp₁_int hpLim_int hp₂_int
  rw [densityHellingerDist_comm ν pLim p₂] at htri
  linarith

private lemma withDensity_ofReal_props {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {p f : Y → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ y, 0 ≤ p y) (hp_int : Integrable p ν)
    (hf_meas : Measurable f) (hf2p : Integrable (fun y ↦ f y ^ 2 * p y) ν) :
    let π := ν.withDensity fun y ↦ ENNReal.ofReal (p y)
    IsFiniteMeasure π ∧
      MemLp f 2 π ∧
      Integrable (fun y ↦ f y * p y) ν ∧
      ∫ y, f y ∂π = ∫ y, f y * p y ∂ν ∧
      ∫ y, ‖f y‖ ^ 2 ∂π = ∫ y, f y ^ 2 * p y ∂ν := by
  intro π
  have hπ_fin : IsFiniteMeasure π := isFiniteMeasure_withDensity_ofReal ν hp_nn hp_int
  have hf2_smul : Integrable (fun y ↦ (Real.toNNReal (p y) : ℝ) • f y ^ 2) ν := by
    refine hf2p.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, Real.coe_toNNReal (p y) (hp_nn y), mul_comm]
  have hf2_π : Integrable (fun y ↦ f y ^ 2) π :=
    (integrable_withDensity_iff_integrable_smul hp_meas.real_toNNReal).mpr hf2_smul
  have hf_l2 : MemLp f 2 π :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr hf2_π
  have hf_int_π : Integrable f π := hf_l2.integrable one_le_two
  have hfp_int : Integrable (fun y ↦ f y * p y) ν := by
    refine ((integrable_withDensity_iff_integrable_smul hp_meas.real_toNNReal).mp
      hf_int_π).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal (p y) (hp_nn y), mul_comm]
  have hint_f : ∫ y, f y ∂π = ∫ y, f y * p y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn y), mul_comm]
  have hint_f2 : ∫ y, ‖f y‖ ^ 2 ∂π = ∫ y, f y ^ 2 * p y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun y ↦ ‖f y‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn y), Real.norm_eq_abs, sq_abs, mul_comm]
  exact ⟨hπ_fin, hf_l2, hfp_int, hint_f, hint_f2⟩

/-- Sharp Hellinger-$L^2$ expectation difference bound for nonnegative integrable densities:
$\bigl|\int f (p_1 - p_2)\,\mathrm{d}\nu\bigr| \le
\sqrt{2 \int f^2 p_1\,\mathrm{d}\nu + 2 \int f^2 p_2\,\mathrm{d}\nu}\,
d_{\mathrm{H}}(p_1 \nu, p_2 \nu)$. -/
theorem abs_integral_mul_sub_le_hellingerDist {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {p₁ p₂ f : Y → ℝ}
    (hp₁_meas : Measurable p₁) (hp₂_meas : Measurable p₂)
    (hp₁_nn : ∀ y, 0 ≤ p₁ y) (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₁_int : Integrable p₁ ν) (hp₂_int : Integrable p₂ ν)
    (hf_meas : Measurable f)
    (hf2p₁ : Integrable (fun y ↦ f y ^ 2 * p₁ y) ν)
    (hf2p₂ : Integrable (fun y ↦ f y ^ 2 * p₂ y) ν) :
    |∫ y, f y * (p₁ y - p₂ y) ∂ν| ≤
      √(2 * ∫ y, f y ^ 2 * p₁ y ∂ν + 2 * ∫ y, f y ^ 2 * p₂ y ∂ν) *
        densityHellingerDist ν p₁ p₂ := by
  obtain ⟨hπ₁_fin, hf_l2₁, hfp₁_int, hint_f₁, hint_f2₁⟩ :=
    withDensity_ofReal_props ν hp₁_meas hp₁_nn hp₁_int hf_meas hf2p₁
  obtain ⟨hπ₂_fin, hf_l2₂, hfp₂_int, hint_f₂, hint_f2₂⟩ :=
    withDensity_ofReal_props ν hp₂_meas hp₂_nn hp₂_int hf_meas hf2p₂
  have h_sub : ∫ y, f y * (p₁ y - p₂ y) ∂ν =
      ∫ y, f y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p₁ y)) -
        ∫ y, f y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (p₂ y)) := by
    rw [show (fun y ↦ f y * (p₁ y - p₂ y)) = fun y ↦ f y * p₁ y - f y * p₂ y from
        funext fun _ ↦ by ring,
      integral_sub hfp₁_int hfp₂_int, hint_f₁, hint_f₂]
  rw [h_sub, ← Real.norm_eq_abs, densityHellingerDist_def, ← hint_f2₁, ← hint_f2₂]
  exact ProbabilityTheory.norm_integral_sub_integral_le_mul_hellingerDist hf_l2₁ hf_l2₂

/-- Hellinger-$L^2$ expectation difference bound with prefactor $2$ for nonnegative integrable
densities:
$\bigl|\int f (p_1 - p_2)\,\mathrm{d}\nu\bigr| \le
2 \sqrt{\int f^2 p_1\,\mathrm{d}\nu + \int f^2 p_2\,\mathrm{d}\nu}\,
d_{\mathrm{H}}(p_1 \nu, p_2 \nu)$. -/
theorem abs_integral_mul_sub_le_two_mul_hellingerDist {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {p₁ p₂ f : Y → ℝ}
    (hp₁_meas : Measurable p₁) (hp₂_meas : Measurable p₂)
    (hp₁_nn : ∀ y, 0 ≤ p₁ y) (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₁_int : Integrable p₁ ν) (hp₂_int : Integrable p₂ ν)
    (hf_meas : Measurable f)
    (hf2p₁ : Integrable (fun y ↦ f y ^ 2 * p₁ y) ν)
    (hf2p₂ : Integrable (fun y ↦ f y ^ 2 * p₂ y) ν) :
    |∫ y, f y * (p₁ y - p₂ y) ∂ν| ≤
      2 * √(∫ y, f y ^ 2 * p₁ y ∂ν + ∫ y, f y ^ 2 * p₂ y ∂ν) *
        densityHellingerDist ν p₁ p₂ := by
  have h1 := abs_integral_mul_sub_le_hellingerDist hp₁_meas hp₂_meas hp₁_nn hp₂_nn
    hp₁_int hp₂_int hf_meas hf2p₁ hf2p₂
  set I := ∫ y, f y ^ 2 * p₁ y ∂ν + ∫ y, f y ^ 2 * p₂ y ∂ν
  have hI_nn : 0 ≤ I := add_nonneg
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp₁_nn y))
    (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp₂_nn y))
  have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2) |>.mpr (by norm_num)
  have hpre : √(2 * ∫ y, f y ^ 2 * p₁ y ∂ν + 2 * ∫ y, f y ^ 2 * p₂ y ∂ν) ≤ 2 * √I := by
    rw [show 2 * ∫ y, f y ^ 2 * p₁ y ∂ν + 2 * ∫ y, f y ^ 2 * p₂ y ∂ν = 2 * I by ring,
      Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg I)
  exact h1.trans (mul_le_mul_of_nonneg_right hpre (densityHellingerDist_nonneg ν p₁ p₂))

end DensityHellinger

/-! ### Trajectory observation potential, prior weight, and Bayesian posterior -/

section TrajectoryPosterior

/-- Quadratic trajectory observation log-likelihood potential
$\varrho(x) = \frac{1}{2} \sum_{t=0}^{T-1} (Y_t - H_t(x))^\top \Gamma^{-1} (Y_t - H_t(x))$. -/
@[nolint defsWithUnderscore]
noncomputable def trajectoryObsPotential {T q : ℕ} {X : Type*}
    (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) (x : X) : ℝ :=
  (1 / 2) * ∑ t : Fin T, (Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp)

/-- Unfolding equation for `trajectoryObsPotential`. -/
theorem trajectoryObsPotential_def {T q : ℕ} {X : Type*}
    (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) :
    trajectoryObsPotential ΓInv H Y = fun x ↦
      (1 / 2) * ∑ t : Fin T, (Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp)  := by rfl

/-- Pointwise evaluation of `trajectoryObsPotential`. -/
@[simp, grind =]
theorem trajectoryObsPotential_apply {T q : ℕ} {X : Type*}
    (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) (x : X) :
    trajectoryObsPotential ΓInv H Y x =
      (1 / 2) * ∑ t : Fin T, (Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp)  := by rfl

/-- Measurability of `trajectoryObsPotential` when each observation map `H t` is measurable. -/
@[fun_prop]
theorem measurable_trajectoryObsPotential {T q : ℕ} {X : Type*} [MeasurableSpace X]
    (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    {H : Fin T → X → EuclideanSpace ℝ (Fin q)} (hH : ∀ t, Measurable (H t))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) :
    Measurable (trajectoryObsPotential ΓInv H Y) := by
  rw [trajectoryObsPotential_def]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun t _ ↦ ?_) _
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hi : Measurable (fun x : X ↦ (Y t - H t x).ofLp i) := by
    have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin q) ↦ v i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) i).measurable
    exact (measurable_const.sub (hcoord.comp (hH t)))
  refine hi.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hj : Measurable (fun x : X ↦ (Y t - H t x).ofLp j) := by
    have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin q) ↦ v j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).measurable
    exact (measurable_const.sub (hcoord.comp (hH t)))
  exact measurable_const.mul hj

/-- Nonnegativity of `trajectoryObsPotential` when `ΓInv` is positive definite. -/
theorem trajectoryObsPotential_nonneg {T q : ℕ} {X : Type*}
    {ΓInv : Matrix (Fin q) (Fin q) ℝ} (hΓ : ΓInv.PosDef)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) (x : X) :
    0 ≤ trajectoryObsPotential ΓInv H Y x := by
  rw [trajectoryObsPotential_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
  simpa using hΓ.posSemidef.dotProduct_mulVec_nonneg (Y t - H t x).ofLp

/-- Zero-misfit evaluation of `trajectoryObsPotential` when $Y_t = H_t(x)$ for all $t$. -/
theorem trajectoryObsPotential_self {T q : ℕ} {X : Type*}
    (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q)) (x : X) :
    trajectoryObsPotential ΓInv H (fun t ↦ H t x) x = 0 := by
  simp [trajectoryObsPotential_apply]

/-- Prior integrability weight function $w(x) = \sum_{t=0}^{T-1} (1 + \|H_t(x)\|^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def trajectoryPriorWeight {T q : ℕ} {X : Type*}
    (H : Fin T → X → EuclideanSpace ℝ (Fin q)) (x : X) : ℝ :=
  ∑ t : Fin T, (1 + ‖H t x‖ ^ 2)

/-- Unfolding equation for `trajectoryPriorWeight`. -/
theorem trajectoryPriorWeight_def {T q : ℕ} {X : Type*}
    (H : Fin T → X → EuclideanSpace ℝ (Fin q)) :
    trajectoryPriorWeight H = fun x ↦ ∑ t : Fin T, (1 + ‖H t x‖ ^ 2)  := by rfl

/-- Pointwise evaluation of `trajectoryPriorWeight`. -/
@[simp, grind =]
theorem trajectoryPriorWeight_apply {T q : ℕ} {X : Type*}
    (H : Fin T → X → EuclideanSpace ℝ (Fin q)) (x : X) :
    trajectoryPriorWeight H x = ∑ t : Fin T, (1 + ‖H t x‖ ^ 2)  := by rfl

/-- Measurability of `trajectoryPriorWeight` when each observation map `H t` is measurable. -/
@[fun_prop]
theorem measurable_trajectoryPriorWeight {T q : ℕ} {X : Type*} [MeasurableSpace X]
    {H : Fin T → X → EuclideanSpace ℝ (Fin q)} (hH : ∀ t, Measurable (H t)) :
    Measurable (trajectoryPriorWeight H) := by
  rw [trajectoryPriorWeight_def]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    measurable_const.add ((continuous_norm.measurable.comp (hH t)).pow_const 2)

/-- Nonnegativity of `trajectoryPriorWeight`. -/
theorem trajectoryPriorWeight_nonneg {T q : ℕ} {X : Type*}
    (H : Fin T → X → EuclideanSpace ℝ (Fin q)) (x : X) :
    0 ≤ trajectoryPriorWeight H x := by
  rw [trajectoryPriorWeight_apply]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Bayesian posterior measure on state space $X$ induced by prior $\mu_0$, observation precision
$\Gamma^{-1}$, observation operators $H$, and observation trajectory $Y$. -/
@[nolint defsWithUnderscore]
noncomputable def trajectoryObsPosterior {T q : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) : Measure X :=
  ProbabilityTheory.gibbsPosterior μ₀ (trajectoryObsPotential ΓInv H Y)

/-- Unfolding equation for `trajectoryObsPosterior`. -/
theorem trajectoryObsPosterior_def {T q : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) :
    trajectoryObsPosterior μ₀ ΓInv H Y =
      ProbabilityTheory.gibbsPosterior μ₀ (trajectoryObsPotential ΓInv H Y)  := by rfl

/-- Evaluation of `trajectoryObsPosterior` on a measurable set. -/
theorem trajectoryObsPosterior_apply {T q : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) {s : Set X} (hs : MeasurableSet s) :
    trajectoryObsPosterior μ₀ ΓInv H Y s =
      ∫⁻ x in s, ENNReal.ofReal
        (ProbabilityTheory.gibbsDensity μ₀ (trajectoryObsPotential ΓInv H Y) x) ∂μ₀ :=
  ProbabilityTheory.gibbsPosterior_apply μ₀ (trajectoryObsPotential ΓInv H Y) hs

/-- For any probability prior $\mu_0$, positive-definite precision $\Gamma^{-1}$, and measurable
observation maps $H_t$, `trajectoryObsPosterior μ₀ ΓInv H Y` is a probability measure. -/
theorem isProbabilityMeasure_trajectoryObsPosterior {T q : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    {ΓInv : Matrix (Fin q) (Fin q) ℝ} (hΓ : ΓInv.PosDef)
    {H : Fin T → X → EuclideanSpace ℝ (Fin q)} (hH : ∀ t, Measurable (H t))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) :
    IsProbabilityMeasure (trajectoryObsPosterior μ₀ ΓInv H Y) := by
  rw [trajectoryObsPosterior_def]
  have hL : Integrable (fun x ↦ Real.exp (-trajectoryObsPotential ΓInv H Y x)) μ₀ := by
    have h1 := ProbabilityTheory.integrable_weightedGibbsLikelihood
      (integrable_const (1 : ℝ) (μ := μ₀))
      (measurable_trajectoryObsPotential ΓInv hH Y).aestronglyMeasurable
      (ae_of_all _ (trajectoryObsPotential_nonneg hΓ H Y))
    simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using h1
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL

end TrajectoryPosterior

/-! ### Local Lipschitz continuity of posterior in Hellinger distance -/

section HellingerLipschitz

private lemma abs_dotProduct_mulVec_le {q : ℕ}
    (ΓInv : Matrix (Fin q) (Fin q) ℝ) (u w : EuclideanSpace ℝ (Fin q)) :
    |u.ofLp ⬝ᵥ (ΓInv *ᵥ w.ofLp)| ≤
      (∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|) * ‖u‖ * ‖w‖ := by
  have hsum : u.ofLp ⬝ᵥ (ΓInv *ᵥ w.ofLp) =
      ∑ i : Fin q, ∑ j : Fin q, ΓInv i j * u i * w j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  calc |∑ i : Fin q, ∑ j : Fin q, ΓInv i j * u i * w j|
      ≤ ∑ i : Fin q, |∑ j : Fin q, ΓInv i j * u i * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin q, ∑ j : Fin q, |ΓInv i j * u i * w j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin q, ∑ j : Fin q, |ΓInv i j| * ‖u‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hui : |u i| ≤ ‖u‖ := PiLp.norm_apply_le u i
        have hwj : |w j| ≤ ‖w‖ := PiLp.norm_apply_le w j
        exact mul_le_mul (mul_le_mul_of_nonneg_left hui (abs_nonneg _)) hwj
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = (∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|) * ‖u‖ * ‖w‖ := by
        simp_rw [← Finset.sum_mul]

private lemma exists_sublevel_measureReal_pos {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] {g : X → ℝ} (hg : Measurable g) :
    ∃ M : ℝ, 0 ≤ M ∧ MeasurableSet {x | g x ≤ M} ∧ 0 < μ₀.real {x | g x ≤ M} := by
  let B : ℕ → Set X := fun n ↦ {x | g x ≤ (n : ℝ)}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ measurableSet_le hg measurable_const
  have hB_univ : (⋃ n : ℕ, B n) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true, B]
    exact exists_nat_ge (g x)
  have h_exists : ∃ n : ℕ, μ₀ (B n) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h0 : μ₀ (⋃ n : ℕ, B n) = 0 := measure_iUnion_null h_all
    rw [hB_univ, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨n, hn⟩ := h_exists
  refine ⟨(n : ℝ), Nat.cast_nonneg n, hB_meas n, ?_⟩
  exact ENNReal.toReal_pos hn (measure_ne_top μ₀ (B n))

private lemma trajectoryObsPotential_le_of_mem_sublevel {T q : ℕ} {X : Type*}
    (ΓInv : Matrix (Fin q) (Fin q) ℝ)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y : Fin T → EuclideanSpace ℝ (Fin q)) {r M : ℝ} (_hr : 0 < r)
    (hY : √(∑ t : Fin T, ‖Y t‖ ^ 2) < r)
    {x : X} (hx : ∑ t : Fin T, ‖H t x‖ ^ 2 ≤ M) :
    trajectoryObsPotential ΓInv H Y x ≤
      (∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|) * (r ^ 2 + M) := by
  set C : ℝ := ∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hY_sq : ∑ t : Fin T, ‖Y t‖ ^ 2 ≤ r ^ 2 := by
    have hnn : 0 ≤ ∑ t : Fin T, ‖Y t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (∑ t : Fin T, ‖Y t‖ ^ 2)]
  rw [trajectoryObsPotential_apply]
  calc (1 / 2) * ∑ t : Fin T, (Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp)
      ≤ (1 / 2) * ∑ t : Fin T, C * (2 * ‖Y t‖ ^ 2 + 2 * ‖H t x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
        have h1 : (Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp) ≤
            C * ‖Y t - H t x‖ * ‖Y t - H t x‖ :=
          (le_abs_self _).trans (abs_dotProduct_mulVec_le ΓInv (Y t - H t x) (Y t - H t x))
        have h2 : ‖Y t - H t x‖ * ‖Y t - H t x‖ ≤ 2 * ‖Y t‖ ^ 2 + 2 * ‖H t x‖ ^ 2 := by
          have hn : ‖Y t - H t x‖ ≤ ‖Y t‖ + ‖H t x‖ := norm_sub_le (Y t) (H t x)
          have hsq : ‖Y t - H t x‖ ^ 2 ≤ (‖Y t‖ + ‖H t x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖Y t‖ - ‖H t x‖)]
        exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hC_nn)
    _ = C * (∑ t : Fin T, ‖Y t‖ ^ 2 + ∑ t : Fin T, ‖H t x‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ C * (r ^ 2 + M) := mul_le_mul_of_nonneg_left (add_le_add hY_sq hx) hC_nn

private lemma abs_trajectoryObsPotential_sub_le {T q : ℕ} {X : Type*}
    {ΓInv : Matrix (Fin q) (Fin q) ℝ} (hΓ : ΓInv.PosDef)
    (H : Fin T → X → EuclideanSpace ℝ (Fin q))
    (Y Y' : Fin T → EuclideanSpace ℝ (Fin q)) {r : ℝ} (_hr : 0 < r)
    (hY : √(∑ t : Fin T, ‖Y t‖ ^ 2) < r) (hY' : √(∑ t : Fin T, ‖Y' t‖ ^ 2) < r) (x : X) :
    |trajectoryObsPotential ΓInv H Y x - trajectoryObsPotential ΓInv H Y' x| ≤
      ((∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|) *
        √(2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2)) *
        √(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) := by
  set C : ℝ := ∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hY_sq : ∑ t : Fin T, ‖Y t‖ ^ 2 ≤ r ^ 2 := by
    have hnn : 0 ≤ ∑ t : Fin T, ‖Y t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (∑ t : Fin T, ‖Y t‖ ^ 2)]
  have hY'_sq : ∑ t : Fin T, ‖Y' t‖ ^ 2 ≤ r ^ 2 := by
    have hnn : 0 ≤ ∑ t : Fin T, ‖Y' t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (∑ t : Fin T, ‖Y' t‖ ^ 2)]
  have hsym : ∀ a b : Fin q → ℝ, a ⬝ᵥ (ΓInv *ᵥ b) = b ⬝ᵥ (ΓInv *ᵥ a) := fun a b ↦ by
    have hT : ΓInvᵀ = ΓInv := hΓ.isHermitian.eq
    calc a ⬝ᵥ (ΓInv *ᵥ b)
        = (a ᵥ* ΓInv) ⬝ᵥ b := dotProduct_mulVec a ΓInv b
      _ = (ΓInvᵀ *ᵥ a) ⬝ᵥ b := by rw [mulVec_transpose]
      _ = (ΓInv *ᵥ a) ⬝ᵥ b := by rw [hT]
      _ = b ⬝ᵥ (ΓInv *ᵥ a) := dotProduct_comm _ _
  have hdiff_id : ∀ t : Fin T,
      (Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp) -
        (Y' t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y' t - H t x).ofLp) =
        (Y t - Y' t).ofLp ⬝ᵥ (ΓInv *ᵥ ((Y t - H t x) + (Y' t - H t x)).ofLp) := fun t ↦ by
    set a := (Y t - H t x).ofLp
    set b := (Y' t - H t x).ofLp
    have hab : (Y t - Y' t).ofLp = a - b := by ext i; dsimp [a, b]; ring
    have hab_add : ((Y t - H t x) + (Y' t - H t x)).ofLp = a + b := rfl
    rw [hab, hab_add, sub_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, hsym b a]
    ring
  rw [trajectoryObsPotential_apply, trajectoryObsPotential_apply, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h_term : ∀ t : Fin T,
      |(Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp) -
        (Y' t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y' t - H t x).ofLp)| ≤
        C * ‖Y t - Y' t‖ * (‖Y t - H t x‖ + ‖Y' t - H t x‖) := fun t ↦ by
    rw [hdiff_id t]
    exact (abs_dotProduct_mulVec_le ΓInv (Y t - Y' t) ((Y t - H t x) + (Y' t - H t x))).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hC_nn (norm_nonneg _)))
  have h_sum1 : (1 / 2) * |∑ t : Fin T,
      ((Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp) -
        (Y' t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y' t - H t x).ofLp))| ≤
      C * ∑ t : Fin T, ‖Y t - Y' t‖ * ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) := by
    refine (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ h_term t))
      (by positivity)).trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h_cs : ∑ t : Fin T, ‖Y t - Y' t‖ * ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) ≤
      √(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) *
        √(∑ t : Fin T, ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun t : Fin T ↦ ‖Y t - Y' t‖)
      (fun t : Fin T ↦ (‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2)
    have h1 : 0 ≤ ∑ t : Fin T, ‖Y t - Y' t‖ * ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
    have h2 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq h1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
  have h_quad : ∑ t : Fin T, ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) ^ 2 ≤
      2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2 := by
    calc ∑ t : Fin T, ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) ^ 2
        ≤ ∑ t : Fin T, (‖Y t‖ ^ 2 + ‖Y' t‖ ^ 2 + 2 * ‖H t x‖ ^ 2) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hn1 : ‖Y t - H t x‖ ≤ ‖Y t‖ + ‖H t x‖ := norm_sub_le (Y t) (H t x)
          have hn2 : ‖Y' t - H t x‖ ≤ ‖Y' t‖ + ‖H t x‖ := norm_sub_le (Y' t) (H t x)
          have hsq1 : ‖Y t - H t x‖ ^ 2 ≤ (‖Y t‖ + ‖H t x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn1 2
          have hsq2 : ‖Y' t - H t x‖ ^ 2 ≤ (‖Y' t‖ + ‖H t x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn2 2
          nlinarith [sq_nonneg (‖Y t - H t x‖ - ‖Y' t - H t x‖),
            sq_nonneg (‖Y t‖ - ‖H t x‖), sq_nonneg (‖Y' t‖ - ‖H t x‖)]
      _ = ∑ t : Fin T, ‖Y t‖ ^ 2 + ∑ t : Fin T, ‖Y' t‖ ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2 := by linarith
  calc (1 / 2) * |∑ t : Fin T,
          ((Y t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y t - H t x).ofLp) -
            (Y' t - H t x).ofLp ⬝ᵥ (ΓInv *ᵥ (Y' t - H t x).ofLp))|
      ≤ C * ∑ t : Fin T, ‖Y t - Y' t‖ * ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) := h_sum1
    _ ≤ C * (√(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) *
          √(∑ t : Fin T, ((‖Y t - H t x‖ + ‖Y' t - H t x‖) / 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left h_cs hC_nn
    _ ≤ C * (√(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) *
          √(2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_quad) (Real.sqrt_nonneg _)) hC_nn
    _ = (C * √(2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2)) *
          √(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) := by ring

/-- **Local Lipschitz continuity of the trajectory Bayesian posterior in Hellinger distance**:
for a probability prior $\mu_0$, symmetric positive-definite precision matrix $\Gamma^{-1}$,
measurable observation maps $H_t$ satisfying $\mathbb{E}_{\mu_0}[w(x)] < \infty$, and any
radius $r \in \mathbb{R}$, there exists $c > 0$ such that for all observation trajectories $Y, Y'$
with $\|Y\|_2 < r$ and $\|Y'\|_2 < r$,
$$d_{\mathrm{H}}(\mu^Y, \mu^{Y'}) \le c \|Y - Y'\|_2.$$ -/
theorem hellingerDist_trajectoryObsPosterior_le {T q : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    {ΓInv : Matrix (Fin q) (Fin q) ℝ} (hΓ : ΓInv.PosDef)
    {H : Fin T → X → EuclideanSpace ℝ (Fin q)} (hH : ∀ t, Measurable (H t))
    (hInt : Integrable (trajectoryPriorWeight H) μ₀)
    (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ Y Y' : Fin T → EuclideanSpace ℝ (Fin q),
        √(∑ t : Fin T, ‖Y t‖ ^ 2) < r →
        √(∑ t : Fin T, ‖Y' t‖ ^ 2) < r →
        InformationTheory.hellingerDist
          (trajectoryObsPosterior μ₀ ΓInv H Y)
          (trajectoryObsPosterior μ₀ ΓInv H Y') ≤
          c * √(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) := by
  rcases le_or_gt r 0 with hr_le | hr
  · refine ⟨1, zero_lt_one, fun Y _ hY _ ↦ ?_⟩
    exact absurd (lt_of_lt_of_le hY hr_le) (not_lt_of_ge (Real.sqrt_nonneg _))
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨1, zero_lt_one, fun Y Y' _ _ ↦ ?_⟩
    have hpot : ∀ Z : Fin 0 → EuclideanSpace ℝ (Fin q),
        trajectoryObsPotential ΓInv H Z = 0 := fun Z ↦ by
      ext x
      rw [trajectoryObsPotential_apply, Fin.sum_univ_zero, mul_zero]
      rfl
    rw [trajectoryObsPosterior_def, trajectoryObsPosterior_def, hpot Y, hpot Y',
      InformationTheory.hellingerDist_self]
    positivity
  let g : X → ℝ := fun x ↦ ∑ t : Fin T, ‖H t x‖ ^ 2
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun t _ ↦ (continuous_norm.measurable.comp (hH t)).pow_const 2
  obtain ⟨M, _, hB_meas, hB_pos⟩ := exists_sublevel_measureReal_pos μ₀ hg_meas
  set B : Set X := {x | g x ≤ M}
  set C : ℝ := ∑ i : Fin q, ∑ j : Fin q, |ΓInv i j|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set M₀ : ℝ := C * (r ^ 2 + M)
  let M₂ : X → ℝ := fun x ↦ C * √(2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2)
  have hM₂_sq_int : Integrable (fun x ↦ M₂ x ^ 2) μ₀ := by
    have h_meas : AEStronglyMeasurable (fun x ↦ M₂ x ^ 2) μ₀ :=
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.add (hg_meas.const_mul 2)))).pow_const 2).aestronglyMeasurable
    refine (hInt.const_mul (C ^ 2 * (2 * r ^ 2 + 2))).mono' h_meas ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h_nonneg : 0 ≤ 2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2 := by positivity
    have h_one_le : 1 ≤ trajectoryPriorWeight H x := by
      rw [trajectoryPriorWeight_apply]
      have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      calc (1 : ℝ) ≤ (T : ℝ) := hT_ge
        _ = ∑ _ : Fin T, (1 : ℝ) := by simp
        _ ≤ ∑ t : Fin T, (1 + ‖H t x‖ ^ 2) :=
            Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (sq_nonneg _)
    have h_sum_le : ∑ t : Fin T, ‖H t x‖ ^ 2 ≤ trajectoryPriorWeight H x := by
      rw [trajectoryPriorWeight_apply]
      exact Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_left zero_le_one
    have h_r_le : 2 * r ^ 2 ≤ 2 * r ^ 2 * trajectoryPriorWeight H x := by
      calc 2 * r ^ 2 = (2 * r ^ 2) * 1 := (mul_one _).symm
        _ ≤ (2 * r ^ 2) * trajectoryPriorWeight H x :=
            mul_le_mul_of_nonneg_left h_one_le (by positivity)
    calc M₂ x ^ 2
        = C ^ 2 * (2 * r ^ 2 + 2 * ∑ t : Fin T, ‖H t x‖ ^ 2) := by
          dsimp [M₂]; rw [mul_pow, Real.sq_sqrt h_nonneg]
      _ ≤ C ^ 2 * (2 * r ^ 2 * trajectoryPriorWeight H x + 2 * trajectoryPriorWeight H x) :=
          mul_le_mul_of_nonneg_left
            (add_le_add h_r_le (mul_le_mul_of_nonneg_left h_sum_le zero_le_two)) (sq_nonneg C)
      _ = C ^ 2 * (2 * r ^ 2 + 2) * trajectoryPriorWeight H x := by ring
  set c₀ : ℝ :=
    ProbabilityTheory.gibbsDataStabilityConst μ₀ B M₀ * √(∫ x, M₂ x ^ 2 ∂μ₀)
  refine ⟨max c₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right c₀ 1), fun Y Y' hY hY' ↦ ?_⟩
  have h_stab := (ProbabilityTheory.hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst
    (π₀ := μ₀) (Φy := trajectoryObsPotential ΓInv H Y)
    (Φy' := trajectoryObsPotential ΓInv H Y') (M₂ := M₂) (B := B) (M₀ := M₀)
    (dY := √(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2))
    hB_meas hB_pos
    (measurable_trajectoryObsPotential ΓInv hH Y).aestronglyMeasurable
    (measurable_trajectoryObsPotential ΓInv hH Y').aestronglyMeasurable
    (ae_of_all _ (trajectoryObsPotential_nonneg hΓ H Y))
    (ae_of_all _ (trajectoryObsPotential_nonneg hΓ H Y'))
    (fun x hx ↦ trajectoryObsPotential_le_of_mem_sublevel ΓInv H Y hr hY hx)
    (Real.sqrt_nonneg _)
    hM₂_sq_int
    (ae_of_all _ fun x ↦ abs_trajectoryObsPotential_sub_le hΓ H Y Y' hr hY hY' x)).1
  rw [trajectoryObsPosterior_def, trajectoryObsPosterior_def]
  exact h_stab.trans
    (mul_le_mul_of_nonneg_right (le_max_left c₀ 1) (Real.sqrt_nonneg _))

/-- State-sequence specialization of `hellingerDist_trajectoryObsPosterior_le` for a path space
`Fin T → E` and time-homogeneous observation operator `Hobs : E → EuclideanSpace ℝ (Fin q)` with
weight $w(x_{1:T}) = \sum_{t=0}^{T-1} (1 + \|H_{\mathrm{obs}}(x_t)\|^2)$. -/
theorem hellingerDist_stateSeqObsPosterior_le {T q : ℕ} {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure (Fin T → E)) [IsProbabilityMeasure μ₀]
    {ΓInv : Matrix (Fin q) (Fin q) ℝ} (hΓ : ΓInv.PosDef)
    {Hobs : E → EuclideanSpace ℝ (Fin q)} (hHobs : Measurable Hobs)
    (hInt : Integrable (fun x : Fin T → E ↦ ∑ t : Fin T, (1 + ‖Hobs (x t)‖ ^ 2)) μ₀)
    (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ Y Y' : Fin T → EuclideanSpace ℝ (Fin q),
        √(∑ t : Fin T, ‖Y t‖ ^ 2) < r →
        √(∑ t : Fin T, ‖Y' t‖ ^ 2) < r →
        InformationTheory.hellingerDist
          (trajectoryObsPosterior μ₀ ΓInv (fun t x ↦ Hobs (x t)) Y)
          (trajectoryObsPosterior μ₀ ΓInv (fun t x ↦ Hobs (x t)) Y') ≤
          c * √(∑ t : Fin T, ‖Y t - Y' t‖ ^ 2) :=
  hellingerDist_trajectoryObsPosterior_le μ₀ hΓ
    (fun t ↦ hHobs.comp (measurable_pi_apply t)) hInt r

end HellingerLipschitz

/-! ### Concrete bivariate Gaussian state-space witness -/

section GaussianWitness

/-- Concrete non-degenerate intended-domain witness: on $X = \mathbb{R}^2$ equipped with the
standard bivariate Gaussian prior $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ pushed forward
along a measurable equivalence, $T = 2$, $q = 1$, $\Gamma^{-1} = I_1$, and coordinate observation
maps $H_t(x) = x_t$, the prior weight is integrable, the Bayesian posteriors are probability
measures, and the posterior map is locally Lipschitz in Hellinger distance. -/
theorem trajectoryObsPosterior_gaussian_witness :
    ∃ (e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2))
      (H : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map e
      let ΓInv : Matrix (Fin 1) (Fin 1) ℝ := 1
      (∀ t x i, H t x i = x t) ∧
      IsProbabilityMeasure μ₀ ∧
      Integrable (trajectoryPriorWeight fun t x ↦ H t x) μ₀ ∧
      (∀ Y, IsProbabilityMeasure (trajectoryObsPosterior μ₀ ΓInv (fun t x ↦ H t x) Y)) ∧
      (∀ r : ℝ, ∃ c : ℝ, 0 < c ∧
        ∀ Y Y' : Fin 2 → EuclideanSpace ℝ (Fin 1),
          √(∑ t, ‖Y t‖ ^ 2) < r → √(∑ t, ‖Y' t‖ ^ 2) < r →
          InformationTheory.hellingerDist
            (trajectoryObsPosterior μ₀ ΓInv (fun t x ↦ H t x) Y)
            (trajectoryObsPosterior μ₀ ΓInv (fun t x ↦ H t x) Y') ≤
            c * √(∑ t, ‖Y t - Y' t‖ ^ 2)) := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ !₂[p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      measurable_toFun :=
        ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).measurable
      measurable_invFun :=
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurable }
  let H : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun t ↦
    { toFun := fun x ↦ !₂[x t]
      map_add' := fun x y ↦ by ext i; fin_cases i; simp
      map_smul' := fun a x ↦ by ext i; fin_cases i; simp
      cont := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by
          fin_cases i; exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) t) }
  have hH_meas : ∀ t, Measurable (fun x ↦ H t x) := fun t ↦ (H t).continuous.measurable
  have hInt : Integrable (trajectoryPriorWeight fun t x ↦ H t x)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map e) := by
    rw [integrable_map_measure (measurable_trajectoryPriorWeight hH_meas).aestronglyMeasurable
      e.measurable.aemeasurable]
    have h_sq_gauss : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      have h2 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num)
      refine h2.congr (ae_of_all _ fun x ↦ ?_)
      simp [Real.norm_eq_abs]
    have h_fst : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      h_sq_gauss.comp_fst (gaussianReal 0 1)
    have h_snd : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      h_sq_gauss.comp_snd (gaussianReal 0 1)
    have h_eq : (fun p : ℝ × ℝ ↦ trajectoryPriorWeight (fun t x ↦ H t x) (e p)) =
        fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2) + (1 + p.2 ^ 2) := by
      ext p
      rw [trajectoryPriorWeight_apply, Fin.sum_univ_two]
      have h0 : ‖H 0 (e p)‖ ^ 2 = p.1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [H, e]
      have h1 : ‖H 1 (e p)‖ ^ 2 = p.2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [H, e]
      rw [h0, h1]
    change Integrable (fun p : ℝ × ℝ ↦ trajectoryPriorWeight (fun t x ↦ H t x) (e p))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
    rw [h_eq]
    exact ((integrable_const (1 : ℝ)).add h_fst).add ((integrable_const (1 : ℝ)).add h_snd)
  refine ⟨e, H, ?_, inferInstance, hInt, ?_, ?_⟩
  · intro t x i
    fin_cases i
    rfl
  · intro Y
    exact isProbabilityMeasure_trajectoryObsPosterior
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map e)
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
      hH_meas Y
  · intro r
    exact hellingerDist_trajectoryObsPosterior_le
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map e)
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
      hH_meas hInt r

end GaussianWitness

end Papers.arxiv_2206_02986
