module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abdullah Naeem, Miroslav Pajic,
   "Transportation-Inequalities, Lyapunov Stability and Sampling for Dynamical Systems on
   Continuous State Space", arXiv:2205.12448 (v2), https://arxiv.org/abs/2205.12448. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2205_12448.LyapunovAndHarris

import PaperLib.InformationTheory.KullbackLeibler.MarkovTensorization
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Switched Linear Dynamical Systems and Stationary i.i.d. Sampling Concentration

This module formalizes Section 3.2 and Section 3.3 of Muhammad Abdullah Naeem and Miroslav Pajic,
*Transportation-Inequalities, Lyapunov Stability and Sampling for Dynamical Systems on Continuous
State Space* (`arXiv:2205.12448v2`), establishing Harris ergodicity, exponential Lyapunov
integrability, stationary transportation–entropy bounds, and Gaussian tail concentration of
empirical averages under i.i.d. sampling from the stationary distribution for switched linear
dynamical systems (SLDS) on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **SLDS model and Gaussian moment identities**:
   `sldsDrift` and `sldsKernel` model `x_{t+1} = ∑_{j=1}^M (A_j x_t + w_t^j) 1_{M_j}(x_t)` with
   pairwise-disjoint measurable state-space partition `(reg j)_{j : Fin M}` and standard Gaussian
   innovations `N(0, I_n)`, identifying `sldsKernel reg A hmeas x` with
   `multivariateGaussian (A_j x) 1` on `reg j`. Exact second-moment (`∫ ‖y‖² = n + ‖m‖²`) and
   quadratic exponential-moment (`∫ exp(α ‖y‖²) = (1 - 2α)^(-n/2) exp(‖m‖² α / (1 - 2α))` for
   `α < 1/2`) formulas are proved for `multivariateGaussian m 1`.
2. **Lemma 4 (Harris ergodicity of SLDS)**:
   `sldsKernel_sq_drift_of_mem_bdd`, `sldsKernel_sq_drift_of_notMem_bdd`, `sldsKernel_sq_drift`,
   and `sldsKernel_linear_drift` establish quadratic and linear Foster–Lyapunov drift for
   `V(x) = ‖x‖`, `sldsKernel_smallSetDoeblinMinorized` proves small-set Doeblin minorization on
   every norm ball directly from the multivariate Gaussian Lebesgue density, and
   `sldsKernel_harris_ergodic` (together with `sldsKernel_harris_ergodic_strict` for the paper's
   `{k | reg k ⊂ closedBall 0 ϱ}` index set) proves existence, uniqueness, and geometric
   Hairer–Mattingly `1`-Wasserstein mixing of the stationary distribution `μ_π`.
3. **Theorem 3 (exponential integrability and stationary `T₁` for SLDS)**:
   for every `αhat ∈ (0, (1 - γ²) / 2)`, `sldsKernel_hasExponentialLyapunov` proves the
   exponential Lyapunov condition with explicit `(β, C)`, and
   `sldsKernel_invariant_expLyapunov_and_transportEntropy` deduces `∫ exp(αhat ‖x‖²) dμ_π < ∞` and
   `HasTransportEntropy μ_π L_γ` with `0 < L_γ`.
4. **Section 3.3 (stationary i.i.d. sampling concentration)**:
   `iid_empirical_average_hasSubgaussianMGF` and
   `iid_empirical_average_deviation_of_hasTransportEntropy` prove sub-Gaussian concentration of
   `(1/N) ∑_{i=1}^N r(Y_i)` under `Measure.pi (fun _ : Fin N ↦ μ_π)` for any `K`-Lipschitz `r`,
   instantiated on Harris chains with `HasExponentialLyapunov` (`expLyapunov_iid_sampling_tail`)
   and on SLDS (`slds_iid_empirical_average_deviation_lipschitz`,
   `slds_iid_empirical_average_deviation_norm`, and the `n > 1` dimensional choice
   `αhat = (1 - γ²) / (2n)` in `slds_iid_empirical_average_deviation_norm_dim`).
5. **Concrete `2 × 2`, `2`-mode SLDS witness**:
   `sldsWitnessRegions` (`closedBall 0 1` with unstable `A₀ = 2 I₂`, complement with contracting
   `A₁ = (1/2) I₂`) instantiates Harris ergodicity, `HasExponentialLyapunov`, stationary `T₁`, and
   the i.i.d. norm-average concentration bound without vacuity.

## Main declarations

* `Papers.arxiv_2205_12448.sldsDrift`, `Papers.arxiv_2205_12448.sldsKernel`,
  `Papers.arxiv_2205_12448.sldsKernel_eq_multivariateGaussian_of_mem`
* `Papers.arxiv_2205_12448.integral_norm_sq_multivariateGaussian_one`,
  `Papers.arxiv_2205_12448.integrable_and_integral_exp_mul_norm_sq_multivariateGaussian_one`
* `Papers.arxiv_2205_12448.sldsKernel_sq_drift_of_mem_bdd`,
  `Papers.arxiv_2205_12448.sldsKernel_sq_drift_of_notMem_bdd`,
  `Papers.arxiv_2205_12448.sldsKernel_sq_drift`,
  `Papers.arxiv_2205_12448.sldsKernel_linear_drift`,
  `Papers.arxiv_2205_12448.sldsKernel_smallSetDoeblinMinorized`,
  `Papers.arxiv_2205_12448.sldsKernel_harris_ergodic`,
  `Papers.arxiv_2205_12448.sldsKernel_harris_ergodic_strict`
* `Papers.arxiv_2205_12448.sldsKernel_exp_moment_of_mem`,
  `Papers.arxiv_2205_12448.sldsKernel_hasExponentialLyapunov`,
  `Papers.arxiv_2205_12448.sldsKernel_invariant_expLyapunov_and_transportEntropy`
* `Papers.arxiv_2205_12448.iid_empirical_average_hasSubgaussianMGF`,
  `Papers.arxiv_2205_12448.iid_empirical_average_deviation_of_hasTransportEntropy`,
  `Papers.arxiv_2205_12448.expLyapunov_iid_sampling_tail`,
  `Papers.arxiv_2205_12448.slds_iid_empirical_average_deviation_lipschitz`,
  `Papers.arxiv_2205_12448.slds_iid_empirical_average_deviation_norm`,
  `Papers.arxiv_2205_12448.slds_iid_empirical_average_deviation_norm_dim`
* `Papers.arxiv_2205_12448.sldsWitnessRegions`, `Papers.arxiv_2205_12448.sldsWitnessMatrices`,
  `Papers.arxiv_2205_12448.sldsWitness_ergodic_and_sampling_concentration`

## Source correspondence

* `l4dc2023-sample.tex` (`arXiv:2205.12448v2`, Sections 3.2–3.3,
  lines 373–452):
  - SLDS model: `sldsDrift`, `sldsKernel`,
    `sldsKernel_eq_multivariateGaussian_of_mem`.
  - Lemma 4:
    `sldsKernel_sq_drift_of_mem_bdd`, `sldsKernel_sq_drift_of_notMem_bdd`, `sldsKernel_sq_drift`,
    `sldsKernel_linear_drift`, `sldsKernel_smallSetDoeblinMinorized`, `sldsKernel_harris_ergodic`,
    `sldsKernel_harris_ergodic_strict`.
  - Theorem 3: `sldsKernel_exp_moment_of_mem`,
    `sldsKernel_hasExponentialLyapunov`, `sldsKernel_invariant_expLyapunov_and_transportEntropy`.
  - Section 3.3 stationary sampling tail:
    `iid_empirical_average_deviation_of_hasTransportEntropy`, `expLyapunov_iid_sampling_tail`,
    `slds_iid_empirical_average_deviation_lipschitz`, `slds_iid_empirical_average_deviation_norm`,
    `slds_iid_empirical_average_deviation_norm_dim`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2205_12448

/-! ### 1. SLDS Transition Kernel and Multivariate Gaussian Moment Identities -/

section SLDSModelAndMoments

/-- Deterministic switched linear drift `∑_{j : Fin M} 1_{reg j}(x) (A_j x)` on
`EuclideanSpace ℝ (Fin n)`. -/
def sldsDrift {n M : ℕ} (reg : Fin M → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin M, (reg j).indicator (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) y) x

/-- Measurability of `sldsDrift reg A` when every region `reg j` is Borel measurable. -/
theorem measurable_sldsDrift {n M : ℕ} {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j)) :
    Measurable (sldsDrift reg A) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).continuous.measurable.indicator (hmeas j)

/-- On a pairwise-disjoint family `reg`, `sldsDrift reg A x = A_j x` whenever `x ∈ reg j`. -/
theorem sldsDrift_eq_of_mem {n M : ℕ} {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hdisj : Pairwise (Disjoint on reg)) {j : Fin M} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ reg j) :
    sldsDrift reg A x = Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x := by
  rw [sldsDrift, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k _ hkj
    have hnot : x ∉ reg k := fun hxk ↦ Set.disjoint_left.mp (hdisj hkj.symm) hx hxk
    exact Set.indicator_of_notMem hnot _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **SLDS Markov transition kernel** for `x_{t+1} = ∑_{j=1}^M (A_j x_t + w_t^j) 1_{M_j}(x_t)`
with `w_t^j ~ N(0, I_n)`. Because `1_{M_j}(x_t)` selects a single active region on any disjoint
partition of `ℝ^n`, the one-step conditional distribution given `x_t = x` is the pushforward of
`stdGaussian (EuclideanSpace ℝ (Fin n))` by `ε ↦ sldsDrift reg A x + ε`. -/
def sldsKernel {n M : ℕ} (reg : Fin M → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j)) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun x := (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun ε ↦ sldsDrift reg A x + ε)
  measurable' := by
    rw [Measure.measurable_measure]
    intro s hs
    simp_rw [Measure.map_apply (measurable_const_add _) hs]
    have hjoint : Measurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          sldsDrift reg A p.1 + p.2) :=
      ((measurable_sldsDrift A hmeas).comp measurable_fst).add measurable_snd
    exact measurable_measure_prodMk_left (hs.preimage hjoint)

/-- Pointwise evaluation of `sldsKernel`. -/
@[simp]
theorem sldsKernel_apply {n M : ℕ} (reg : Fin M → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j))
    (x : EuclideanSpace ℝ (Fin n)) :
    sldsKernel reg A hmeas x =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun ε ↦ sldsDrift reg A x + ε) := rfl

/-- Identification of `sldsKernel reg A hmeas x` with
`multivariateGaussian (sldsDrift reg A x) 1`. -/
theorem sldsKernel_eq_multivariateGaussian_drift {n M : ℕ}
    (reg : Fin M → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j))
    (x : EuclideanSpace ℝ (Fin n)) :
    sldsKernel reg A hmeas x = multivariateGaussian (sldsDrift reg A x) 1 := by
  simp [sldsKernel_apply, multivariateGaussian]

/-- `sldsKernel reg A hmeas` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelSldsKernel {n M : ℕ} (reg : Fin M → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j)) :
    IsMarkovKernel (sldsKernel reg A hmeas) :=
  ⟨fun x ↦ by
    rw [sldsKernel_eq_multivariateGaussian_drift]
    infer_instance⟩

/-- When `reg` is pairwise disjoint and `x ∈ reg j`, `sldsKernel reg A hmeas x` is the isotropic
Gaussian `multivariateGaussian (A_j x) 1`. -/
theorem sldsKernel_eq_multivariateGaussian_of_mem {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) {j : Fin M} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ reg j) :
    sldsKernel reg A hmeas x =
      multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x) 1 := by
  rw [sldsKernel_eq_multivariateGaussian_drift, sldsDrift_eq_of_mem A hdisj hx]

/-- Sum-of-indicators decomposition `sldsKernel reg A hmeas x s =
∑ j, (reg j).indicator (fun y ↦ multivariateGaussian (A_j y) 1 s) x` on a pairwise-disjoint cover
`⋃ j, reg j = univ`. -/
theorem sldsKernel_apply_eq_sum_indicator {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    (x : EuclideanSpace ℝ (Fin n)) (s : Set (EuclideanSpace ℝ (Fin n))) :
    sldsKernel reg A hmeas x s =
      ∑ j : Fin M, (reg j).indicator
        (fun y ↦ multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) y) 1 s) x := by
  have hx_univ : x ∈ ⋃ j, reg j := by rw [hcov]; exact mem_univ x
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_univ
  rw [sldsKernel_eq_multivariateGaussian_of_mem A hmeas hdisj hxj, Finset.sum_eq_single j]
  · exact (Set.indicator_of_mem hxj (fun y ↦
      multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) y) 1 s)).symm
  · intro k _ hkj
    have hnot : x ∉ reg k := fun hxk ↦ Set.disjoint_left.mp (hdisj hkj.symm) hxj hxk
    exact Set.indicator_of_notMem hnot (fun y ↦
      multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) y) 1 s)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma multivariateGaussian_one_eq_map_pi {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussian m (1 : Matrix (Fin n) (Fin n) ℝ) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun u : Fin n → ℝ ↦ m + WithLp.toLp 2 u) := by
  have hstd := (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin n)).symm
  have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ m + y) := measurable_const_add m
  have hm2 : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    WithLp.measurable_toLp 2 _
  calc multivariateGaussian m (1 : Matrix (Fin n) (Fin n) ℝ)
      = (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun y ↦ m + y) := by
        simp [multivariateGaussian]
    _ = ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map (fun y ↦ m + y) :=
        by rw [hstd]
    _ = (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun u ↦ m + WithLp.toLp 2 u) := by
        rw [Measure.map_map hm1 hm2]; rfl

/-- **Second raw moment of an isotropic Gaussian `N(m, I_n)`**:
`∫ y, ‖y‖ ^ 2 ∂(multivariateGaussian m 1) = n + ‖m‖ ^ 2`, and `y ↦ ‖y‖ ^ 2` (as well as `y ↦ ‖y‖`)
is integrable. -/
theorem integral_norm_sq_multivariateGaussian_one {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (multivariateGaussian m 1) ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) (multivariateGaussian m 1) ∧
      ∫ y, ‖y‖ ^ 2 ∂(multivariateGaussian m 1) = (n : ℝ) + ‖m‖ ^ 2 := by
  let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ m + WithLp.toLp 2 u
  have hφ_meas : Measurable φ := (measurable_const_add m).comp (WithLp.measurable_toLp 2 _)
  have hcoord_sq_int : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ ↦ (m i + u i) ^ 2) γn := by
    intro i
    have h1d : Integrable (fun z : ℝ ↦ (m i + z) ^ 2) (gaussianReal 0 1) := by
      have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ m i + z) = gaussianReal (m i) 1 := by
        simp [gaussianReal_map_const_add]
      have hid2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal (m i) 1) := by
        simpa using
          (memLp_id_gaussianReal' (μ := m i) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
      rw [← hmap] at hid2
      exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hid2
    exact MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 1) h1d
  have hsum_eq : ∀ u : Fin n → ℝ, ‖φ u‖ ^ 2 = ∑ i : Fin n, (m i + u i) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [φ, Real.norm_eq_abs, sq_abs]
  have hsq_γ : Integrable (fun u : Fin n → ℝ ↦ ‖φ u‖ ^ 2) γn := by
    have hsum_int : ∀ s : Finset (Fin n),
        Integrable (fun u : Fin n → ℝ ↦ ∑ i ∈ s, (m i + u i) ^ 2) γn := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hcoord_sq_int a).add ih
    exact (hsum_int Finset.univ).congr (ae_of_all _ fun u ↦ (hsum_eq u).symm)
  have hsq_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (multivariateGaussian m 1) := by
    rw [multivariateGaussian_one_eq_map_pi m]
    exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hφ_meas.aemeasurable).mpr hsq_γ
  have hnorm_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (multivariateGaussian m 1) := by
    refine (hsq_int.add (integrable_const 1)).mono' continuous_norm.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
    change ‖y‖ ≤ ‖y‖ ^ 2 + 1
    nlinarith [sq_nonneg (‖y‖ - 1)]
  refine ⟨hnorm_int, hsq_int, ?_⟩
  rw [multivariateGaussian_one_eq_map_pi m,
    integral_map hφ_meas.aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) _)]
  simp_rw [hsum_eq]
  have h1d_val : ∀ i : Fin n, ∫ u : Fin n → ℝ, (m i + u i) ^ 2 ∂γn = 1 + (m i) ^ 2 := fun i ↦ by
    have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    calc ∫ u : Fin n → ℝ, (m i + u i) ^ 2 ∂γn
        = ∫ z : ℝ, (m i + z) ^ 2 ∂(γn.map (Function.eval i)) := by
          rw [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      _ = ∫ z : ℝ, (m i + z) ^ 2 ∂(gaussianReal 0 1) := by
          rw [hpres.map_eq]
      _ = ∫ w : ℝ, w ^ 2 ∂((gaussianReal 0 1).map (fun z : ℝ ↦ m i + z)) := by
          rw [integral_map (measurable_const_add _).aemeasurable (by fun_prop)]
      _ = ∫ w : ℝ, w ^ 2 ∂(gaussianReal (m i) 1) := by simp [gaussianReal_map_const_add]
      _ = 1 + (m i) ^ 2 := by simpa using TauCeti.Probability.integral_sq_gaussianReal (m i) 1
  have hsum_int : ∀ r : Finset (Fin n),
      Integrable (fun u : Fin n → ℝ ↦ ∑ i ∈ r, (m i + u i) ^ 2) γn := by
    intro r
    induction r using Finset.induction_on with
    | empty => simp
    | @insert b r hb ihr =>
      simp_rw [Finset.sum_insert hb]
      exact (hcoord_sq_int b).add ihr
  have hsum_int_val : ∀ s : Finset (Fin n),
      ∫ u : Fin n → ℝ, ∑ i ∈ s, (m i + u i) ^ 2 ∂γn =
        ∑ i ∈ s, ∫ u : Fin n → ℝ, (m i + u i) ^ 2 ∂γn := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hcoord_sq_int a) (hsum_int t), ih]
  rw [hsum_int_val Finset.univ]
  simp_rw [h1d_val, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_exp_mul_shift_sq_gaussianReal_zero_one (a α : ℝ) (hα : α < 2⁻¹) :
    Integrable (fun z : ℝ ↦ Real.exp (α * (a + z) ^ 2)) (gaussianReal 0 1) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (α * (a + z) ^ 2)) (gaussianReal 0 1) :=
    by fun_prop
  by_cases hα0 : α ≤ 0
  · refine Integrable.of_bound hmeas 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hα0 (sq_nonneg _))
  · push Not at hα0
    let α' : ℝ := (α + 2⁻¹) / 2
    have hα_lt : α < α' := by dsimp [α']; linarith
    have hα'_lt : α' < 2⁻¹ := by dsimp [α']; linarith
    have hδ : 0 < α' - α := sub_pos.mpr hα_lt
    let K : ℝ := α * α' / (α' - α) * a ^ 2
    have hquad : ∀ z : ℝ, α * (a + z) ^ 2 ≤ K + α' * z ^ 2 := fun z ↦ by
      have hdiff : K + α' * z ^ 2 - α * (a + z) ^ 2 =
          (α' - α) * (z - α / (α' - α) * a) ^ 2 := by
        dsimp [K]
        field_simp [hδ.ne']
        ring
      linarith [mul_nonneg hδ.le (sq_nonneg (z - α / (α' - α) * a))]
    have hbase : Integrable (fun z : ℝ ↦ Real.exp (α' * z ^ 2)) (gaussianReal 0 1) := by
      have hmem : (1 : ℝ) ∈ integrableExpSet (fun z : ℝ ↦ α' * z ^ 2) (gaussianReal 0 1) := by
        rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]
        linarith
      simpa [integrableExpSet] using hmem
    have hdom : Integrable (fun z : ℝ ↦ Real.exp K * Real.exp (α' * z ^ 2)) (gaussianReal 0 1) :=
      hbase.const_mul (Real.exp K)
    refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (hquad z)

/-- **Exact quadratic exponential moment (noncentral Stein/chi-squared MGF) of `N(m, I_n)`**:
for any `m : EuclideanSpace ℝ (Fin n)` and `α < 1 / 2`, `y ↦ exp (α * ‖y‖ ^ 2)` is integrable under
`multivariateGaussian m 1` with
`∫ y, exp (α * ‖y‖ ^ 2) ∂(multivariateGaussian m 1) =
  (1 - 2 * α) ^ (-(n : ℝ) / 2) * exp (‖m‖ ^ 2 * α / (1 - 2 * α))`. -/
theorem integrable_and_integral_exp_mul_norm_sq_multivariateGaussian_one {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α < 2⁻¹) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (α * ‖y‖ ^ 2))
        (multivariateGaussian m 1) ∧
      ∫ y, Real.exp (α * ‖y‖ ^ 2) ∂(multivariateGaussian m 1) =
        (1 - 2 * α) ^ (-(n : ℝ) / 2) * Real.exp (‖m‖ ^ 2 * α / (1 - 2 * α)) := by
  let γn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let φ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun u ↦ m + WithLp.toLp 2 u
  have hφ_meas : Measurable φ := (measurable_const_add m).comp (WithLp.measurable_toLp 2 _)
  let f : Fin n → ℝ → ℝ := fun i z ↦ Real.exp (α * (m i + z) ^ 2)
  have hf_int : ∀ i : Fin n, Integrable (f i) (gaussianReal 0 1) := fun i ↦
    integrable_exp_mul_shift_sq_gaussianReal_zero_one (m i) α hα
  have hprod_eq : ∀ u : Fin n → ℝ, Real.exp (α * ‖φ u‖ ^ 2) = ∏ i : Fin n, f i (u i) := fun u ↦ by
    have hnorm : ‖φ u‖ ^ 2 = ∑ i : Fin n, (m i + u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [φ, Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum, Real.exp_sum]
  have hprod_int : Integrable (fun u : Fin n → ℝ ↦ ∏ i : Fin n, f i (u i)) γn :=
    MeasureTheory.Integrable.fintype_prod hf_int
  have hexp_meas : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (α * ‖y‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hint_map : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (α * ‖y‖ ^ 2))
      (multivariateGaussian m 1) := by
    rw [multivariateGaussian_one_eq_map_pi m]
    refine (integrable_map_measure hexp_meas.aestronglyMeasurable hφ_meas.aemeasurable).mpr ?_
    exact hprod_int.congr (ae_of_all _ fun u ↦ (hprod_eq u).symm)
  refine ⟨hint_map, ?_⟩
  rw [multivariateGaussian_one_eq_map_pi m,
    integral_map hφ_meas.aemeasurable hexp_meas.aestronglyMeasurable]
  simp_rw [hprod_eq]
  rw [MeasureTheory.integral_fintype_prod_eq_prod f]
  have h1d_mgf : ∀ i : Fin n, ∫ z : ℝ, f i z ∂(gaussianReal 0 1) =
      (1 - 2 * α) ^ (-1 / 2 : ℝ) * Real.exp ((m i) ^ 2 * α / (1 - 2 * α)) := fun i ↦ by
    have hshift : (gaussianReal 0 1).map (fun z : ℝ ↦ m i + z) = gaussianReal (m i) 1 := by
      simp [gaussianReal_map_const_add]
    calc ∫ z : ℝ, Real.exp (α * (m i + z) ^ 2) ∂(gaussianReal 0 1)
        = ∫ w : ℝ, Real.exp (α * w ^ 2) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ m i + z)) := by
          rw [integral_map (measurable_const_add _).aemeasurable (by fun_prop)]
      _ = ProbabilityTheory.mgf (fun w : ℝ ↦ w ^ 2) (gaussianReal (m i) 1) α := by
          rw [hshift, ProbabilityTheory.mgf]
      _ = (1 - 2 * α) ^ (-1 / 2 : ℝ) * Real.exp ((m i) ^ 2 * α / (1 - 2 * α)) :=
          TauCeti.Probability.mgf_sq_gaussianReal_one (m i) hα
  simp_rw [h1d_mgf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hb : 0 < 1 - 2 * α := by linarith
  have hpow : ((1 - 2 * α) ^ (-1 / 2 : ℝ)) ^ n = (1 - 2 * α) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((1 - 2 * α) ^ (-1 / 2 : ℝ)) n, ← Real.rpow_mul hb.le]
    congr 1
    ring
  have hsum_m : ∑ i : Fin n, (m i) ^ 2 * α / (1 - 2 * α) = ‖m‖ ^ 2 * α / (1 - 2 * α) := by
    rw [← Finset.sum_div, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hpow, hsum_m]

end SLDSModelAndMoments

/-! ### 2. Lemma 4: Foster–Lyapunov Drift, Doeblin Minorization, and Harris Ergodicity -/

section SLDSHarrisErgodicity

/-- **Equation**: for `k ∈ Kbdd` with `reg k ⊆ closedBall 0 ϱ` and `‖A k‖ ≤ L`
(`0 ≤ ϱ`, `0 ≤ L`), any initial state `x ∈ reg k` satisfies the bounded quadratic drift bound
`∫ y, ‖y‖ ^ 2 ∂(sldsKernel reg A hmeas x) ≤ n + L ^ 2 * ϱ ^ 2`. -/
theorem sldsKernel_sq_drift_of_mem_bdd {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg))
    {Kbdd : Set (Fin M)} {ϱ L : ℝ} (hL : 0 ≤ L)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    {k : Fin M} (hk : k ∈ Kbdd) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ reg k) :
    ∫ y, ‖y‖ ^ 2 ∂(sldsKernel reg A hmeas x) ≤ (n : ℝ) + L ^ 2 * ϱ ^ 2 := by
  rw [sldsKernel_eq_multivariateGaussian_of_mem A hmeas hdisj hx,
    (integral_norm_sq_multivariateGaussian_one _).2.2]
  obtain ⟨hsub, hAk⟩ := h_bdd k hk
  have hx_norm : ‖x‖ ≤ ϱ := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
  have hAx_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) x‖ ≤ L * ϱ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) x‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)‖ * ‖x‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)).le_opNorm x
      _ = ‖A k‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def]
      _ ≤ L * ϱ := mul_le_mul hAk hx_norm (norm_nonneg x) hL
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) x‖ ^ 2 ≤ L ^ 2 * ϱ ^ 2 := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k) x‖ ^ 2
        ≤ (L * ϱ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAx_norm 2
      _ = L ^ 2 * ϱ ^ 2 := mul_pow L ϱ 2
  linarith

/-- **Equation**: for `j ∉ Kbdd` with `‖A j‖ ≤ γ` (`0 ≤ γ`), any initial state
`x ∈ reg j` satisfies the contracting quadratic drift bound
`∫ y, ‖y‖ ^ 2 ∂(sldsKernel reg A hmeas x) ≤ n + γ ^ 2 * ‖x‖ ^ 2`. -/
theorem sldsKernel_sq_drift_of_notMem_bdd {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg))
    {Kbdd : Set (Fin M)} {γ : ℝ}
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    {j : Fin M} (hj : j ∉ Kbdd) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ reg j) :
    ∫ y, ‖y‖ ^ 2 ∂(sldsKernel reg A hmeas x) ≤ (n : ℝ) + γ ^ 2 * ‖x‖ ^ 2 := by
  rw [sldsKernel_eq_multivariateGaussian_of_mem A hmeas hdisj hx,
    (integral_norm_sq_multivariateGaussian_one _).2.2]
  have hAj := h_contr j hj
  have hAx_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ≤ γ * ‖x‖ := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)‖ * ‖x‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).le_opNorm x
      _ = ‖A j‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def]
      _ ≤ γ * ‖x‖ := mul_le_mul_of_nonneg_right hAj (norm_nonneg x)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 ≤ γ ^ 2 * ‖x‖ ^ 2 := by
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2
        ≤ (γ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAx_norm 2
      _ = γ ^ 2 * ‖x‖ ^ 2 := mul_pow γ ‖x‖ 2
  linarith

/-- Global quadratic drift bound across all regions `x ∈ ℝ^n`:
`∫ y, ‖y‖ ^ 2 ∂(sldsKernel reg A hmeas x) ≤ γ ^ 2 * ‖x‖ ^ 2 + (n + L ^ 2 * ϱ ^ 2)`. -/
theorem sldsKernel_sq_drift {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖y‖ ^ 2) (sldsKernel reg A hmeas x) ∧
      ∫ y, ‖y‖ ^ 2 ∂(sldsKernel reg A hmeas x) ≤
        γ ^ 2 * ‖x‖ ^ 2 + ((n : ℝ) + L ^ 2 * ϱ ^ 2) := by
  have hx_univ : x ∈ ⋃ j, reg j := by rw [hcov]; exact mem_univ x
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_univ
  have hint : Integrable (fun y ↦ ‖y‖ ^ 2) (sldsKernel reg A hmeas x) := by
    rw [sldsKernel_eq_multivariateGaussian_of_mem A hmeas hdisj hxj]
    exact (integral_norm_sq_multivariateGaussian_one _).2.1
  refine ⟨hint, ?_⟩
  by_cases hj : j ∈ Kbdd
  · have hb := sldsKernel_sq_drift_of_mem_bdd hmeas hdisj hL h_bdd hj hxj
    linarith [mul_nonneg (sq_nonneg γ) (sq_nonneg ‖x‖)]
  · have hc := sldsKernel_sq_drift_of_notMem_bdd hmeas hdisj h_contr hj hxj
    linarith [mul_nonneg (sq_nonneg L) (sq_nonneg ϱ)]

/-- **Equation**: Jensen's inequality turns the quadratic SLDS drift into the
linear Foster–Lyapunov drift `∫ y, ‖y‖ ∂(sldsKernel reg A hmeas x) ≤ γ * ‖x‖ + √(n + L² ϱ²)`. -/
theorem sldsKernel_linear_drift {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L) (hγ0 : 0 ≤ γ)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ‖y‖) (sldsKernel reg A hmeas x) ∧
      ∫ y, ‖y‖ ∂(sldsKernel reg A hmeas x) ≤
        γ * ‖x‖ + Real.sqrt ((n : ℝ) + L ^ 2 * ϱ ^ 2) := by
  have hint_norm : Integrable (fun y ↦ ‖y‖) (sldsKernel reg A hmeas x) := by
    rw [sldsKernel_eq_multivariateGaussian_drift]
    exact (integral_norm_sq_multivariateGaussian_one _).1
  obtain ⟨hint_sq, hsq_drift⟩ := sldsKernel_sq_drift hmeas hdisj hcov hL h_bdd h_contr x
  refine ⟨hint_norm, ?_⟩
  let μx := sldsKernel reg A hmeas x
  let m₁ : ℝ := ∫ y, ‖y‖ ∂μx
  have hm₁_nn : 0 ≤ m₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hjensen : m₁ ^ 2 ≤ ∫ y, ‖y‖ ^ 2 ∂μx := by
    have hnonneg : 0 ≤ ∫ y, (‖y‖ - m₁) ^ 2 ∂μx := integral_nonneg fun y ↦ sq_nonneg _
    have hexpand : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ - m₁) ^ 2) =
        fun y ↦ ‖y‖ ^ 2 + (-2 * m₁ * ‖y‖ + m₁ ^ 2) := by
      ext y; ring
    have hint_lin : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ -2 * m₁ * ‖y‖ + m₁ ^ 2) μx :=
      (hint_norm.const_mul (-2 * m₁)).add (integrable_const (m₁ ^ 2))
    rw [hexpand, integral_add hint_sq hint_lin,
      integral_add (hint_norm.const_mul (-2 * m₁)) (integrable_const (m₁ ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
    change 0 ≤ (∫ y, ‖y‖ ^ 2 ∂μx) + (-2 * m₁ * m₁ + m₁ ^ 2) at hnonneg
    linarith
  let K : ℝ := Real.sqrt ((n : ℝ) + L ^ 2 * ϱ ^ 2)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK_sq : K ^ 2 = (n : ℝ) + L ^ 2 * ϱ ^ 2 :=
    Real.sq_sqrt (add_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg L) (sq_nonneg ϱ)))
  have hsq_rhs : m₁ ^ 2 ≤ (γ * ‖x‖ + K) ^ 2 := by
    calc m₁ ^ 2 ≤ ∫ y, ‖y‖ ^ 2 ∂μx := hjensen
      _ ≤ γ ^ 2 * ‖x‖ ^ 2 + K ^ 2 := by rw [hK_sq]; exact hsq_drift
      _ ≤ (γ * ‖x‖ + K) ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg hγ0 (norm_nonneg x)) hK0]
  exact (sq_le_sq₀ hm₁_nn (add_nonneg (mul_nonneg hγ0 (norm_nonneg x)) hK0)).mp hsq_rhs

/-- **Small-set Doeblin minorization for SLDS on any norm ball**: for any radius `R ≥ 0` and any
measurable drift family (`reg`, `A`), `sldsKernel reg A hmeas` satisfies
`IsSmallSetDoeblinMinorized` on `{x | ‖x‖ ≤ R}` with respect to the normalized Lebesgue measure on
`Metric.closedBall 0 1` and strictly positive minorization weight `α ∈ (0, 1)`. -/
theorem sldsKernel_smallSetDoeblinMinorized {n M : ℕ}
    (reg : Fin M → Set (EuclideanSpace ℝ (Fin n)))
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j))
    (R : ℝ) (hR0 : 0 ≤ R) :
    ∃ (α : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))),
      0 < α ∧ ProbabilityTheory.IsSmallSetDoeblinMinorized
        (sldsKernel reg A hmeas) {x | ‖x‖ ≤ R} α ν := by
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hB₀_meas : MeasurableSet B₀ := Metric.isClosed_closedBall.measurableSet
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) B₀ :=
    Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hvol_lt_top : (volume : Measure (EuclideanSpace ℝ (Fin n))) B₀ < ∞ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (volume B₀)⁻¹ • volume.restrict B₀
  have hν_prob : IsProbabilityMeasure ν :=
    { measure_univ := by
        rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt_top.ne }
  let M_norm : ℝ := ∑ j : Fin M, ‖A j‖ * R
  have hM_nn : 0 ≤ M_norm := Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (A j)) hR0
  have hdrift_bound : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ‖sldsDrift reg A x‖ ≤ M_norm :=
    fun x hx ↦ by
      calc ‖sldsDrift reg A x‖
          ≤ ∑ j : Fin M,
              ‖(reg j).indicator (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) y) x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin M, ‖A j‖ * R := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hxj : x ∈ reg j
            · rw [Set.indicator_of_mem hxj]
              calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖
                  ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)‖ * ‖x‖ :=
                    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).le_opNorm x
                _ = ‖A j‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def]
                _ ≤ ‖A j‖ * R := mul_le_mul_of_nonneg_left hx (norm_nonneg (A j))
            · rw [Set.indicator_of_notMem hxj, norm_zero]
              exact mul_nonneg (norm_nonneg (A j)) hR0
  let c_min : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-((1 + M_norm) ^ 2 / 2))
  have hc_pos : 0 < c_min :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hpdf_lower : ∀ (m y : EuclideanSpace ℝ (Fin n)), ‖m‖ ≤ M_norm → y ∈ B₀ →
      ENNReal.ofReal c_min ≤
        TauCeti.Probability.multivariateGaussianPDF m (1 : Matrix (Fin n) (Fin n) ℝ) y := by
    intro m y hm hy
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, inv_one]
    have hid_quad : ⟪y - m, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (y - m)⟫ =
        ‖y - m‖ ^ 2 := by
      simp
    rw [hid_quad]
    have hy_norm : ‖y‖ ≤ 1 := by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hy
    have hym_norm : ‖y - m‖ ≤ 1 + M_norm :=
      (norm_sub_le y m).trans (add_le_add hy_norm hm)
    have hym_sq : ‖y - m‖ ^ 2 ≤ (1 + M_norm) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hym_norm 2
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg (by positivity) _)
    linarith
  have hvol_real_pos : 0 < (volume B₀).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  let α : ℝ := min (1 / 2) (c_min * (volume B₀).toReal)
  have hα_pos : 0 < α := lt_min (by norm_num) (mul_pos hc_pos hvol_real_pos)
  refine ⟨α, ν, hα_pos, ?_⟩
  rw [ProbabilityTheory.isSmallSetDoeblinMinorized_iff]
  refine ⟨hα_pos.le, hν_prob, fun x hx s hs ↦ ?_⟩
  have hα_le : α ≤ c_min * (volume B₀).toReal := min_le_right _ _
  have hprod_le : ENNReal.ofReal α * ν s ≤ ENNReal.ofReal c_min * volume (s ∩ B₀) := by
    have hcoeff : ENNReal.ofReal α * (volume B₀)⁻¹ ≤ ENNReal.ofReal c_min := by
      calc ENNReal.ofReal α * (volume B₀)⁻¹
          ≤ ENNReal.ofReal (c_min * (volume B₀).toReal) * (volume B₀)⁻¹ :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hα_le) zero_le
        _ = ENNReal.ofReal c_min * (ENNReal.ofReal (volume B₀).toReal * (volume B₀)⁻¹) := by
            rw [ENNReal.ofReal_mul hc_pos.le, mul_assoc]
        _ = ENNReal.ofReal c_min := by
            rw [ENNReal.ofReal_toReal hvol_lt_top.ne,
              ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt_top.ne, mul_one]
    rw [show ν s = (volume B₀)⁻¹ * volume (s ∩ B₀) by
      rw [smul_apply, Measure.restrict_apply hs, smul_eq_mul], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff zero_le
  refine hprod_le.trans ?_
  rw [sldsKernel_eq_multivariateGaussian_drift,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one,
    withDensity_apply _ hs]
  have hm_le : ‖sldsDrift reg A x‖ ≤ M_norm := hdrift_bound x hx
  calc ENNReal.ofReal c_min * volume (s ∩ B₀)
      = ∫⁻ _ in s ∩ B₀, ENNReal.ofReal c_min ∂volume := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in s ∩ B₀,
          TauCeti.Probability.multivariateGaussianPDF (sldsDrift reg A x) 1 y ∂volume :=
        setLIntegral_mono' (hs.inter hB₀_meas) fun y hy ↦ hpdf_lower _ y hm_le hy.2
    _ ≤ ∫⁻ y in s,
          TauCeti.Probability.multivariateGaussianPDF (sldsDrift reg A x) 1 y ∂volume :=
        lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl

/-- **Lemma 4 (`\label{lm:prvs}`, general subset form)**: if `reg : Fin M → Set ℝ^n` is a
pairwise-disjoint Borel partition of `ℝ^n`, every region in `Kbdd` is contained in
`Metric.closedBall 0 ϱ` with `‖A k‖ ≤ L`, and every region outside `Kbdd` contracts with
`‖A j‖ ≤ γ < 1`, then `sldsKernel reg A hmeas` admits a unique invariant probability measure `μ_π`
and mixes geometrically to `μ_π` in the Hairer–Mattingly `1`-Wasserstein metric. -/
theorem sldsKernel_harris_ergodic {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ) :
    ∃ β_star > 0, ∃ μ_π : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure μ_π ∧ (sldsKernel reg A hmeas).Invariant μ_π ∧
      (∀ μ' : Measure (EuclideanSpace ℝ (Fin n)),
        IsProbabilityMeasure μ' → (sldsKernel reg A hmeas).Invariant μ' → μ' = μ_π) ∧
      ∃ C > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
        ∀ (x : EuclideanSpace ℝ (Fin n)) (m : ℕ), 1 ≤ m →
          (TauCeti.wassersteinEDist 1
              (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star ((sldsKernel reg A hmeas ^ m) x))
              (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star μ_π)).toReal ≤
            C * κ ^ m *
              (TauCeti.wassersteinEDist 1
                  (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star (sldsKernel reg A hmeas x))
                  (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star μ_π)).toReal := by
  let K : ℝ := Real.sqrt ((n : ℝ) + L ^ 2 * ϱ ^ 2)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  let R : ℝ := 2 * K / (1 - γ) + 1
  have hR_gt : 2 * K / (1 - γ) < R := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (div_nonneg (mul_nonneg zero_le_two hK0) (sub_pos.mpr hγ1).le) zero_le_one
  obtain ⟨α, ν, hα0, hmin⟩ := sldsKernel_smallSetDoeblinMinorized reg A hmeas R hR0
  have hdrift := sldsKernel_linear_drift hmeas hdisj hcov hL hγ0 h_bdd h_contr
  obtain ⟨β_star, hβ_pos, μ_π, hμ_prob, hμ_inv, hμ_uniq, C, hC, κ, hκ, hW1, -⟩ :=
    harris_ergodic_wasserstein_contraction continuous_norm.measurable (fun z ↦ norm_nonneg z)
      hγ0 hγ1 hK0 hR_gt hα0 hdrift hmin
  exact ⟨β_star, hβ_pos, μ_π, hμ_prob, hμ_inv, hμ_uniq, C, hC, κ, hκ, hW1⟩

/-- **Lemma 4 (`\label{lm:prvs}`, literal strict-subset index set)**: specialization of
`sldsKernel_harris_ergodic` to `Kbdd = {k : Fin M | reg k ⊂ Metric.closedBall 0 ϱ}`. -/
theorem sldsKernel_harris_ergodic_strict {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {ϱ L γ : ℝ} (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h_bdd : ∀ k : Fin M, reg k ⊂ Metric.closedBall 0 ϱ → ‖A k‖ ≤ L)
    (h_contr : ∀ j : Fin M, ¬ (reg j ⊂ Metric.closedBall 0 ϱ) → ‖A j‖ ≤ γ) :
    ∃ β_star > 0, ∃ μ_π : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure μ_π ∧ (sldsKernel reg A hmeas).Invariant μ_π ∧
      (∀ μ' : Measure (EuclideanSpace ℝ (Fin n)),
        IsProbabilityMeasure μ' → (sldsKernel reg A hmeas).Invariant μ' → μ' = μ_π) ∧
      ∃ C > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
        ∀ (x : EuclideanSpace ℝ (Fin n)) (m : ℕ), 1 ≤ m →
          (TauCeti.wassersteinEDist 1
              (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star ((sldsKernel reg A hmeas ^ m) x))
              (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star μ_π)).toReal ≤
            C * κ ^ m *
              (TauCeti.wassersteinEDist 1
                  (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star (sldsKernel reg A hmeas x))
                  (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star μ_π)).toReal :=
  sldsKernel_harris_ergodic hmeas hdisj hcov hL hγ0 hγ1
    (Kbdd := {k : Fin M | reg k ⊂ Metric.closedBall 0 ϱ})
    (fun k hk ↦ ⟨hk.subset, h_bdd k hk⟩) h_contr

end SLDSHarrisErgodicity

/-! ### 3. Theorem 3: Exponential Lyapunov Condition and Stationary `T₁` for SLDS -/

section SLDSExponentialLyapunov

/-- **Theorem 3 proof identity (Stein / Gaussian quadratic MGF on active mode `reg j`)**:
for `α < 1 / 2` and `x ∈ reg j` on a pairwise-disjoint family `reg`,
`∫ y, exp (α * ‖y‖ ^ 2) ∂(sldsKernel reg A hmeas x) =
  (1 - 2 * α) ^ (-n / 2) * exp (‖A_j x‖ ^ 2 * α / (1 - 2 * α))`. -/
theorem sldsKernel_exp_moment_of_mem {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) {j : Fin M} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ reg j) {α : ℝ} (hα : α < 2⁻¹) :
    Integrable (expLyapunovWeight α) (sldsKernel reg A hmeas x) ∧
      ∫ y, expLyapunovWeight α y ∂(sldsKernel reg A hmeas x) =
        (1 - 2 * α) ^ (-(n : ℝ) / 2) *
          Real.exp (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * α / (1 - 2 * α)) := by
  rw [sldsKernel_eq_multivariateGaussian_of_mem A hmeas hdisj hx]
  simpa only [expLyapunovWeight_def] using
    integrable_and_integral_exp_mul_norm_sq_multivariateGaussian_one
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x) hα

/-- **Theorem 3 (exponential Lyapunov step)**: under the SLDS bounded/contracting assumptions, for
every `αhat ∈ Ioo 0 ((1 - γ ^ 2) / 2)`, `sldsKernel reg A hmeas` satisfies
`HasExponentialLyapunov` with explicit rate `β = (γ² αhat / (1 - 2 αhat) + αhat) / 2 ∈ (0, αhat)`
and constant `C = (1 - 2 αhat)^(-n/2) * exp(L² ϱ² αhat / (1 - 2 αhat))`. -/
theorem sldsKernel_hasExponentialLyapunov {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    {αhat : ℝ} (hαhat : αhat ∈ Ioo 0 ((1 - γ ^ 2) / 2)) :
    let β : ℝ := (γ ^ 2 * αhat / (1 - 2 * αhat) + αhat) / 2
    let C : ℝ := (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
      Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat))
    HasExponentialLyapunov (sldsKernel reg A hmeas) αhat β C := by
  intro β C
  obtain ⟨hα0, hα_hi⟩ := hαhat
  have hα_half : αhat < 2⁻¹ := by nlinarith [sq_nonneg γ]
  have hden : 0 < 1 - 2 * αhat := by linarith
  have hrate_lt : γ ^ 2 * αhat / (1 - 2 * αhat) < αhat := by
    rw [div_lt_iff₀ hden]
    have h1 : γ ^ 2 < 1 - 2 * αhat := by linarith
    calc γ ^ 2 * αhat = αhat * γ ^ 2 := mul_comm _ _
      _ < αhat * (1 - 2 * αhat) := mul_lt_mul_of_pos_left h1 hα0
  have hrate_nn : 0 ≤ γ ^ 2 * αhat / (1 - 2 * αhat) :=
    div_nonneg (mul_nonneg (sq_nonneg γ) hα0.le) hden.le
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < αhat := by dsimp [β]; linarith
  have hC0 : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos hden _) (Real.exp_pos _)
  refine ⟨hα0, hβ0, hβ_lt, hC0, fun x ↦ ?_⟩
  have hx_univ : x ∈ ⋃ j, reg j := by rw [hcov]; exact mem_univ x
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx_univ
  obtain ⟨hint, hval⟩ := sldsKernel_exp_moment_of_mem A hmeas hdisj hxj hα_half
  refine ⟨hint, ?_⟩
  rw [hval]
  have hpre_nn : 0 ≤ (1 - 2 * αhat) ^ (-(n : ℝ) / 2) := Real.rpow_nonneg hden.le _
  by_cases hj : j ∈ Kbdd
  · obtain ⟨hsub, hAj⟩ := h_bdd j hj
    have hx_norm : ‖x‖ ≤ ϱ := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hxj
    have hAx_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ≤ L * ϱ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)‖ * ‖x‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).le_opNorm x
        _ = ‖A j‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def]
        _ ≤ L * ϱ := mul_le_mul hAj hx_norm (norm_nonneg x) hL
    have hAx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 ≤ L ^ 2 * ϱ ^ 2 := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2
          ≤ (L * ϱ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAx_norm 2
        _ = L ^ 2 * ϱ ^ 2 := mul_pow L ϱ 2
    have hexp_le : Real.exp (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat)) ≤
        Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat)) * Real.exp (β * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat) ≤
          L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAx_sq hα0.le) hden.le
      linarith [mul_nonneg hβ0.le (sq_nonneg ‖x‖)]
    calc (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
            Real.exp (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat))
        ≤ (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
            (Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat)) * Real.exp (β * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le hpre_nn
      _ = C * Real.exp (β * ‖x‖ ^ 2) := by dsimp [C]; ring
  · have hAj := h_contr j hj
    have hAx_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ≤ γ * ‖x‖ := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)‖ * ‖x‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (A j)).le_opNorm x
        _ = ‖A j‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def]
        _ ≤ γ * ‖x‖ := mul_le_mul_of_nonneg_right hAj (norm_nonneg x)
    have hAx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 ≤ γ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2
          ≤ (γ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAx_norm 2
        _ = γ ^ 2 * ‖x‖ ^ 2 := mul_pow γ ‖x‖ 2
    have hexp_le : Real.exp (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat)) ≤
        Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat)) * Real.exp (β * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat) ≤
          (γ ^ 2 * αhat / (1 - 2 * αhat)) * ‖x‖ ^ 2 := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat)
            ≤ (γ ^ 2 * ‖x‖ ^ 2) * αhat / (1 - 2 * αhat) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAx_sq hα0.le) hden.le
          _ = (γ ^ 2 * αhat / (1 - 2 * αhat)) * ‖x‖ ^ 2 := by ring
      have h2 : (γ ^ 2 * αhat / (1 - 2 * αhat)) * ‖x‖ ^ 2 ≤ β * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) (sq_nonneg ‖x‖)
      have h3 : 0 ≤ L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat) :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg ϱ)) hα0.le) hden.le
      linarith
    calc (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
            Real.exp (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) x‖ ^ 2 * αhat / (1 - 2 * αhat))
        ≤ (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
            (Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat)) * Real.exp (β * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le hpre_nn
      _ = C * Real.exp (β * ‖x‖ ^ 2) := by dsimp [C]; ring

/-- **Theorem 3**: under the SLDS hypotheses, there exists a unique invariant
probability measure `μ_π`, and for every `αhat ∈ (0, (1 - γ²) / 2)`, `exp (αhat * ‖x‖ ^ 2)` is
`μ_π`-integrable and `μ_π` satisfies `HasTransportEntropy μ_π L_γ` for a strictly positive finite
constant `L_γ : ℝ≥0`. -/
theorem sldsKernel_invariant_expLyapunov_and_transportEntropy {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ) :
    ∃ μ_π : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure μ_π ∧ (sldsKernel reg A hmeas).Invariant μ_π ∧
      (∀ μ' : Measure (EuclideanSpace ℝ (Fin n)),
        IsProbabilityMeasure μ' → (sldsKernel reg A hmeas).Invariant μ' → μ' = μ_π) ∧
      ∀ αhat ∈ Ioo 0 ((1 - γ ^ 2) / 2),
        Integrable (fun x ↦ Real.exp (αhat * ‖x‖ ^ 2)) μ_π ∧
          ∃ L_γ : ℝ≥0, 0 < L_γ ∧ InformationTheory.HasTransportEntropy μ_π L_γ := by
  obtain ⟨_, _, μ_π, hμ_prob, hμ_inv, hμ_uniq, _⟩ :=
    sldsKernel_harris_ergodic hmeas hdisj hcov hL hγ0 hγ1 h_bdd h_contr
  refine ⟨μ_π, hμ_prob, hμ_inv, hμ_uniq, fun αhat hαhat ↦ ?_⟩
  have hLyap := sldsKernel_hasExponentialLyapunov hmeas hdisj hcov hL h_bdd h_contr hαhat
  obtain ⟨hint, -, hL_pos, hTE⟩ :=
    invariant_expLyapunov_integrable_and_hasTransportEntropy hLyap hμ_inv
  exact ⟨by simpa only [expLyapunovWeight_def] using hint, _, hL_pos, hTE⟩

end SLDSExponentialLyapunov

/-! ### 4. Section 3.3: Stationary i.i.d. Sampling Concentration -/

section StationaryIIDSampling

/-- Centered empirical averages `(1 / N) ∑_{i : Fin N} r(y_i) - ∫ r dμ` of a `K`-Lipschitz
observable `r` under `N` i.i.d. draws `Measure.pi (fun _ : Fin N ↦ μ)` from `μ ∈ T₁(L)` have
`(K ^ 2 * L / N)`-sub-Gaussian moment-generating function whenever `0 < N`. -/
theorem iid_empirical_average_hasSubgaussianMGF {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L K : ℝ≥0}
    (hT : InformationTheory.HasTransportEntropy μ L)
    {r : X → ℝ} (hr : LipschitzWith K r) {N : ℕ} (hN : 0 < N) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun y : Fin N → X ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (y i) - ∫ x, r x ∂μ)
      ⟨((K : ℝ) ^ 2 * (L : ℝ)) / (N : ℝ), by positivity⟩
      (Measure.pi fun _ : Fin N ↦ μ) := by
  let g : X → ℝ := fun x ↦ r x - ∫ z, r z ∂μ
  have hsub_1d : ProbabilityTheory.HasSubgaussianMGF g (K ^ 2 * L) μ :=
    InformationTheory.HasTransportEntropy.hasSubgaussianMGF_of_lipschitzWith' hT hr
  let Z : (Fin N → X) → ℝ := fun y ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (y i) - ∫ x, r x ∂μ
  have hZ_eq : ∀ y : Fin N → X, Z y = ∑ i : Fin N, ((1 / (N : ℝ)) * g (y i)) := fun y ↦ by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Z, g, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  have hexp_eq : ∀ (t : ℝ) (y : Fin N → X),
      Real.exp (t * Z y) = ∏ i : Fin N, Real.exp ((t / (N : ℝ)) * g (y i)) := fun t y ↦ by
    rw [hZ_eq y, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ring
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1d : Integrable (fun x : X ↦ Real.exp ((t / (N : ℝ)) * g x)) μ :=
      hsub_1d.integrable_exp_mul (t / (N : ℝ))
    have hprod := MeasureTheory.Integrable.fintype_prod (ι := Fin N) (μ := fun _ ↦ μ)
      (fun _ ↦ h1d)
    exact hprod.congr (ae_of_all _ fun y ↦ (hexp_eq t y).symm)
  · have hexp_fun : (fun y : Fin N → X ↦ Real.exp (t * Z y)) =
        (fun y : Fin N → X ↦ ∏ i : Fin N, Real.exp ((t / (N : ℝ)) * g (y i))) :=
      funext (hexp_eq t)
    rw [ProbabilityTheory.mgf, hexp_fun]
    rw [MeasureTheory.integral_fintype_prod_eq_pow (fun x : X ↦ Real.exp ((t / (N : ℝ)) * g x)),
      Fintype.card_fin]
    have h1d_le : ∫ x : X, Real.exp ((t / (N : ℝ)) * g x) ∂μ ≤
        Real.exp (((K ^ 2 * L : ℝ≥0) : ℝ) * (t / (N : ℝ)) ^ 2 / 2) :=
      hsub_1d.mgf_le (t / (N : ℝ))
    have hpow_le : (∫ x : X, Real.exp ((t / (N : ℝ)) * g x) ∂μ) ^ N ≤
        (Real.exp (((K ^ 2 * L : ℝ≥0) : ℝ) * (t / (N : ℝ)) ^ 2 / 2)) ^ N :=
      pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) h1d_le N
    refine hpow_le.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    calc (N : ℝ) * (((K : ℝ) ^ 2 * (L : ℝ)) * (t / (N : ℝ)) ^ 2 / 2)
        = (((K : ℝ) ^ 2 * (L : ℝ)) / (N : ℝ)) * t ^ 2 / 2 := by field_simp [hN_ne]
      _ = _ := rfl

/-- **General i.i.d. empirical-average concentration under `HasTransportEntropy`**: if `μ`
satisfies `HasTransportEntropy μ L`, `r : X → ℝ` is `K`-Lipschitz, `0 < N`, and `0 ≤ ε`, then
under `Measure.pi (fun _ : Fin N ↦ μ)`,
`ℙ(|(1/N) ∑_{i=1}^N r(Y_i) - ∫ r dμ| > ε) ≤ 2 * exp(-N * ε ^ 2 / (2 * L * K ^ 2))`. -/
theorem iid_empirical_average_deviation_of_hasTransportEntropy {X : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {L K : ℝ≥0}
    (hT : InformationTheory.HasTransportEntropy μ L)
    {r : X → ℝ} (hr : LipschitzWith K r) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {y | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (y i) - ∫ x, r x ∂μ|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (L : ℝ) * (K : ℝ) ^ 2)) := by
  let P := Measure.pi fun _ : Fin N ↦ μ
  let Z : (Fin N → X) → ℝ := fun y ↦ (1 / (N : ℝ)) * ∑ i : Fin N, r (y i) - ∫ x, r x ∂μ
  let cN : ℝ≥0 := ⟨((K : ℝ) ^ 2 * (L : ℝ)) / (N : ℝ), by positivity⟩
  have hsub : ProbabilityTheory.HasSubgaussianMGF Z cN P :=
    iid_empirical_average_hasSubgaussianMGF hT hr hN
  have hsub_set : {y | ε < |Z y|} ⊆ {y | ε ≤ Z y} ∪ {y | ε ≤ -Z y} := by
    intro y hy
    change ε < |Z y| at hy
    rcases lt_abs.mp hy with h1 | h1
    · exact Or.inl h1.le
    · exact Or.inr h1.le
  have hpos := hsub.measure_ge_le hε
  have hneg := hsub.neg.measure_ge_le hε
  calc P.real {y | ε < |Z y|}
      ≤ P.real ({y | ε ≤ Z y} ∪ {y | ε ≤ -Z y}) := measureReal_mono hsub_set
    _ ≤ P.real {y | ε ≤ Z y} + P.real {y | ε ≤ -Z y} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * (cN : ℝ))) + Real.exp (-ε ^ 2 / (2 * (cN : ℝ))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * (L : ℝ) * (K : ℝ) ^ 2)) := by
        have hexp : -ε ^ 2 / (2 * (cN : ℝ)) =
            -(N : ℝ) * ε ^ 2 / (2 * (L : ℝ) * (K : ℝ) ^ 2) := by
          change -ε ^ 2 / (2 * (((K : ℝ) ^ 2 * (L : ℝ)) / (N : ℝ))) = _
          by_cases hLK : (L : ℝ) * (K : ℝ) ^ 2 = 0
          · rcases mul_eq_zero.mp hLK with hL0 | hK0
            · simp [hL0]
            · simp [hK0]
          · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            field_simp [hN_ne]
        rw [hexp]; ring

/-- **Equation for any Markov chain with `HasExponentialLyapunov`**: if `P`
satisfies `HasExponentialLyapunov P αhat β C` and `μ_π` is `P`-invariant, then for every
`1`-Lipschitz observable `r`, `0 < N`, and `0 ≤ ε`, `N` i.i.d. draws from `μ_π` satisfy
`ℙ(|(1/N) ∑ r(Y_i) - ∫ r dμ_π| > ε) ≤ 2 exp(-N ε² αhat / (2 + 2 log (Chat / (1 - ηhat))))`. -/
theorem expLyapunov_iid_sampling_tail {X : Type*} [NormedAddCommGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {αhat β C : ℝ}
    (hP : HasExponentialLyapunov P αhat β C)
    {μ_π : Measure X} [IsProbabilityMeasure μ_π] (hinv : P.Invariant μ_π)
    {r : X → ℝ} (hr : LipschitzWith 1 r) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    let Chat := expLyapunovDriftConst αhat β C
    let ηhat : ℝ := 1 / 2
    (Measure.pi fun _ : Fin N ↦ μ_π).real
        {y | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (y i) - ∫ x, r x ∂μ_π|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * αhat / (2 + 2 * Real.log (Chat / (1 - ηhat)))) := by
  intro Chat ηhat
  obtain ⟨-, -, hL_pos, hTE⟩ := invariant_expLyapunov_integrable_and_hasTransportEntropy hP hinv
  let L : ℝ := (1 + Real.log (Chat / (1 - ηhat))) / αhat
  have hL0 : 0 < L := Real.toNNReal_pos.mp hL_pos
  have hdev := iid_empirical_average_deviation_of_hasTransportEntropy hTE hr hN hε
  refine hdev.trans_eq ?_
  congr 2
  rw [NNReal.coe_one, one_pow, mul_one, Real.coe_toNNReal L hL0.le]
  dsimp only [L]
  have hα_ne : αhat ≠ 0 := hP.αhat_pos.ne'
  have hden_pos : 0 < 1 + Real.log (Chat / (1 - ηhat)) :=
    (div_pos_iff_of_pos_right hP.αhat_pos).mp hL0
  field_simp [hα_ne, hden_pos.ne']

/-- Explicit exponential tail upper bound for `N` i.i.d. stationary draws of an SLDS with
contraction rate `γ`, bounded-core radius `ϱ`, bounded-core norm `L`, and exponent `αhat`. -/
def sldsSamplingTailBound (n N : ℕ) (ϱ L γ αhat ε : ℝ) : ℝ :=
  let β : ℝ := (γ ^ 2 * αhat / (1 - 2 * αhat) + αhat) / 2
  let C : ℝ := (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
    Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat))
  let Chat := expLyapunovDriftConst αhat β C
  let ηhat : ℝ := 1 / 2
  2 * Real.exp (-(N : ℝ) * ε ^ 2 * αhat / (2 + 2 * Real.log (Chat / (1 - ηhat))))

/-- Definitional unfolding of `sldsSamplingTailBound`. -/
theorem sldsSamplingTailBound_def (n N : ℕ) (ϱ L γ αhat ε : ℝ) :
    sldsSamplingTailBound n N ϱ L γ αhat ε =
      let β : ℝ := (γ ^ 2 * αhat / (1 - 2 * αhat) + αhat) / 2
      let C : ℝ := (1 - 2 * αhat) ^ (-(n : ℝ) / 2) *
        Real.exp (L ^ 2 * ϱ ^ 2 * αhat / (1 - 2 * αhat))
      let Chat := expLyapunovDriftConst αhat β C
      let ηhat : ℝ := 1 / 2
      2 * Real.exp (-(N : ℝ) * ε ^ 2 * αhat / (2 + 2 * Real.log (Chat / (1 - ηhat)))) := rfl

/-- **Section 3.3 SLDS i.i.d. sampling tail for `1`-Lipschitz observables**:
under the SLDS hypotheses, for any invariant probability measure `μ_π`, any
`αhat ∈ (0, (1 - γ²) / 2)`, `1`-Lipschitz `r`, `0 < N`, and `0 ≤ ε`, `N` i.i.d. samples from `μ_π`
satisfy the explicit exponential deviation bound. -/
theorem slds_iid_empirical_average_deviation_lipschitz {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    {μ_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ_π]
    (hinv : (sldsKernel reg A hmeas).Invariant μ_π)
    {αhat : ℝ} (hαhat : αhat ∈ Ioo 0 ((1 - γ ^ 2) / 2))
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr : LipschitzWith 1 r)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin N ↦ μ_π).real
        {y | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, r (y i) - ∫ x, r x ∂μ_π|} ≤
      sldsSamplingTailBound n N ϱ L γ αhat ε :=
  expLyapunov_iid_sampling_tail
    (sldsKernel_hasExponentialLyapunov hmeas hdisj hcov hL h_bdd h_contr hαhat)
    hinv hr hN hε

private lemma lipschitzWith_euclidean_norm (n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le x y

/-- **Section 3.3 SLDS i.i.d. sampling tail for the unbounded norm observable `r(x) = ‖x‖`**:
specialization of `slds_iid_empirical_average_deviation_lipschitz` to
`r(x) = ‖x‖`. -/
theorem slds_iid_empirical_average_deviation_norm {n M : ℕ}
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    {μ_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ_π]
    (hinv : (sldsKernel reg A hmeas).Invariant μ_π)
    {αhat : ℝ} (hαhat : αhat ∈ Ioo 0 ((1 - γ ^ 2) / 2))
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin N ↦ μ_π).real
        {y | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, ‖y i‖ - ∫ x, ‖x‖ ∂μ_π|} ≤
      sldsSamplingTailBound n N ϱ L γ αhat ε :=
  slds_iid_empirical_average_deviation_lipschitz hmeas hdisj hcov hL h_bdd h_contr hinv
    hαhat (lipschitzWith_euclidean_norm n) hN hε

/-- **Section 3.3 dimensional parameter choice `αhat = (1 - γ ^ 2) / (2 * n)` (`n > 1`)**: when
`1 < n` and `0 ≤ γ < 1`, `(1 - γ ^ 2) / (2 * n)` belongs to `Ioo 0 ((1 - γ ^ 2) / 2)` and yields
an explicit `O(N ε² (1 - γ²) / n)` exponential tail rate for `r(x) = ‖x‖`. -/
theorem slds_iid_empirical_average_deviation_norm_dim {n M : ℕ} (hn : 1 < n)
    {reg : Fin M → Set (EuclideanSpace ℝ (Fin n))}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} (hmeas : ∀ j, MeasurableSet (reg j))
    (hdisj : Pairwise (Disjoint on reg)) (hcov : (⋃ j, reg j) = Set.univ)
    {Kbdd : Set (Fin M)} {ϱ L γ : ℝ} (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h_bdd : ∀ k ∈ Kbdd, reg k ⊆ Metric.closedBall 0 ϱ ∧ ‖A k‖ ≤ L)
    (h_contr : ∀ j ∉ Kbdd, ‖A j‖ ≤ γ)
    {μ_π : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ_π]
    (hinv : (sldsKernel reg A hmeas).Invariant μ_π)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin N ↦ μ_π).real
        {y | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, ‖y i‖ - ∫ x, ‖x‖ ∂μ_π|} ≤
      sldsSamplingTailBound n N ϱ L γ ((1 - γ ^ 2) / (2 * (n : ℝ))) ε := by
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hα_mem : (1 - γ ^ 2) / (2 * (n : ℝ)) ∈ Ioo 0 ((1 - γ ^ 2) / 2) := by
    refine ⟨div_pos h1γ2 (by positivity), ?_⟩
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  exact slds_iid_empirical_average_deviation_norm hmeas hdisj hcov hL h_bdd h_contr
    hinv hα_mem hN hε

end StationaryIIDSampling

/-! ### 5. Concrete Non-Degenerate `2 × 2`, `2`-Mode SLDS Witness -/

section NonVacuityWitness

/-- Two-region state-space partition of `ℝ²`: `M₀ = Metric.closedBall 0 1` and
`M₁ = (Metric.closedBall 0 1)ᶜ`. -/
def sldsWitnessRegions : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![Metric.closedBall 0 1, (Metric.closedBall 0 1)ᶜ]

/-- Mode matrices on `ℝ²`: unstable `A₀ = 2 • 1` on the bounded ball `M₀` and contracting
`A₁ = (1 / 2) • 1` on the unbounded exterior `M₁`. -/
def sldsWitnessMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)]

/-- Borel measurability of `sldsWitnessRegions`. -/
theorem measurableSet_sldsWitnessRegions (j : Fin 2) : MeasurableSet (sldsWitnessRegions j) := by
  fin_cases j
  · exact Metric.isClosed_closedBall.measurableSet
  · exact Metric.isClosed_closedBall.measurableSet.compl

private lemma pairwise_disjoint_sldsWitnessRegions :
    Pairwise (Disjoint on sldsWitnessRegions) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact disjoint_compl_right
  · exact disjoint_compl_left
  · exact absurd rfl hij

private lemma iUnion_sldsWitnessRegions : (⋃ j, sldsWitnessRegions j) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  · exact ⟨0, hx⟩
  · exact ⟨1, hx⟩

private lemma norm_smul_one_le (c : ℝ) (hc : 0 ≤ c) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp
  exact mul_le_of_le_one_right hc hone

private lemma sldsWitnessMatrices_zero :
    sldsWitnessMatrices ⟨0, by decide⟩ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

private lemma sldsWitnessMatrices_one :
    sldsWitnessMatrices ⟨1, by decide⟩ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

private lemma sldsWitnessRegions_zero_ssubset :
    sldsWitnessRegions 0 ⊂ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  refine ⟨Metric.closedBall_subset_closedBall (by norm_num), ?_⟩
  intro hsub
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 0]
  have hv2 : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    simp [v, EuclideanSpace.norm_sq_eq]
    norm_num
  have hv1 : v ∈ sldsWitnessRegions 0 := hsub hv2
  change v ∈ Metric.closedBall 0 1 at hv1
  rw [Metric.mem_closedBall, dist_zero_right] at hv1
  have hsq : ‖v‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv1 2
  have hv_val : ‖v‖ ^ 2 = 9 / 4 := by
    simp [v, EuclideanSpace.norm_sq_eq]
    norm_num
  linarith

private lemma sldsWitnessRegions_one_not_ssubset :
    ¬ (sldsWitnessRegions 1 ⊂ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  intro hsub
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 0]
  have hw_not1 : w ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    intro hle
    have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hw_val : ‖w‖ ^ 2 = 9 := by simp [w, EuclideanSpace.norm_sq_eq]; norm_num
    linarith
  have hw2 : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := hsub.subset hw_not1
  rw [Metric.mem_closedBall, dist_zero_right] at hw2
  have hsq2 : ‖w‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw2 2
  have hw_val : ‖w‖ ^ 2 = 9 := by simp [w, EuclideanSpace.norm_sq_eq]; norm_num
  linarith

private lemma norm_sldsWitnessMatrices_le_two (k : Fin 2)
    (hk : sldsWitnessRegions k ⊂ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    ‖sldsWitnessMatrices k‖ ≤ 2 := by
  fin_cases k
  · dsimp only
    rw [sldsWitnessMatrices_zero]
    exact norm_smul_one_le 2 (by norm_num)
  · exact absurd hk sldsWitnessRegions_one_not_ssubset

private lemma norm_sldsWitnessMatrices_le_half (j : Fin 2)
    (hj : ¬ (sldsWitnessRegions j ⊂ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)) :
    ‖sldsWitnessMatrices j‖ ≤ 1 / 2 := by
  fin_cases j
  · exact absurd sldsWitnessRegions_zero_ssubset hj
  · dsimp only
    rw [sldsWitnessMatrices_one]
    exact norm_smul_one_le (1 / 2) (by norm_num)

/-- **Joint non-vacuity theorem for Lemma 4, Theorem 3, and Section 3.3**: the concrete `2 × 2`,
`2`-mode SLDS with unstable bounded core (`A₀ = 2 I₂` on `closedBall 0 1 ⊂ closedBall 0 2`) and
contracting exterior (`A₁ = (1 / 2) I₂` on `(closedBall 0 1)ᶜ`) satisfies the literal strict-subset
hypotheses of Lemma 4, admits a unique invariant probability measure `μ_π` with geometric
Hairer–Mattingly Wasserstein mixing, satisfies `HasTransportEntropy μ_π L_γ` with `0 < L_γ` and
finite exponential-square moment at `αhat = (1 - (1/2)²) / (2 * 2) = 3 / 16`, and satisfies the
Gaussian i.i.d. empirical-average concentration bound for `r(x) = ‖x‖`. -/
theorem sldsWitness_ergodic_and_sampling_concentration :
    let P := sldsKernel sldsWitnessRegions sldsWitnessMatrices measurableSet_sldsWitnessRegions
    ∃ β_star > 0, ∃ μ_π : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ_π ∧ P.Invariant μ_π ∧
      (∀ μ' : Measure (EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure μ' → P.Invariant μ' → μ' = μ_π) ∧
      (∃ C > 0, ∃ κ ∈ Ioo (0 : ℝ) 1,
        ∀ (x : EuclideanSpace ℝ (Fin 2)) (m : ℕ), 1 ≤ m →
          (TauCeti.wassersteinEDist 1
              (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star ((P ^ m) x))
              (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star μ_π)).toReal ≤
            C * κ ^ m *
              (TauCeti.wassersteinEDist 1
                  (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star (P x))
                  (toHairerMattinglyMeasure (fun z ↦ ‖z‖) β_star μ_π)).toReal) ∧
      Integrable (fun x ↦ Real.exp ((3 / 16 : ℝ) * ‖x‖ ^ 2)) μ_π ∧
      (∃ L_γ : ℝ≥0, 0 < L_γ ∧ InformationTheory.HasTransportEntropy μ_π L_γ) ∧
      ∀ {N : ℕ}, 0 < N → ∀ {ε : ℝ}, 0 ≤ ε →
        ∃ K_rate > 0,
          (Measure.pi fun _ : Fin N ↦ μ_π).real
              {y | ε < |(1 / (N : ℝ)) * ∑ i : Fin N, ‖y i‖ - ∫ x, ‖x‖ ∂μ_π|} ≤
            2 * Real.exp (-(N : ℝ) * ε ^ 2 * K_rate) := by
  intro P
  have h_bdd : ∀ k ∈ ({0} : Set (Fin 2)),
      sldsWitnessRegions k ⊆ Metric.closedBall 0 2 ∧ ‖sldsWitnessMatrices k‖ ≤ 2 := by
    intro k hk
    rw [mem_singleton_iff.mp hk]
    exact ⟨sldsWitnessRegions_zero_ssubset.subset,
      norm_sldsWitnessMatrices_le_two 0 sldsWitnessRegions_zero_ssubset⟩
  have h_contr : ∀ j ∉ ({0} : Set (Fin 2)), ‖sldsWitnessMatrices j‖ ≤ 1 / 2 := by
    intro j hj
    fin_cases j
    · exact absurd (mem_singleton 0) hj
    · exact norm_sldsWitnessMatrices_le_half 1 sldsWitnessRegions_one_not_ssubset
  obtain ⟨β_star, hβ_pos, μ_π, hμ_prob, hμ_inv, hμ_uniq, hW1⟩ :=
    sldsKernel_harris_ergodic_strict measurableSet_sldsWitnessRegions
      pairwise_disjoint_sldsWitnessRegions iUnion_sldsWitnessRegions
      (ϱ := 2) (L := 2) (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      norm_sldsWitnessMatrices_le_two norm_sldsWitnessMatrices_le_half
  have hα_mem : (3 / 16 : ℝ) ∈ Ioo 0 ((1 - (1 / 2 : ℝ) ^ 2) / 2) := ⟨by norm_num, by norm_num⟩
  have hLyap := sldsKernel_hasExponentialLyapunov measurableSet_sldsWitnessRegions
    pairwise_disjoint_sldsWitnessRegions iUnion_sldsWitnessRegions
    (Kbdd := {0}) (ϱ := 2) (L := 2) (γ := 1 / 2)
    (by norm_num) h_bdd h_contr hα_mem
  obtain ⟨hint, -, hL_pos, hTE⟩ :=
    invariant_expLyapunov_integrable_and_hasTransportEntropy hLyap hμ_inv
  have hTE_ex : ∃ L_γ : ℝ≥0, 0 < L_γ ∧ InformationTheory.HasTransportEntropy μ_π L_γ :=
    ⟨_, hL_pos, hTE⟩
  obtain ⟨L_γ, hL_pos', hTE'⟩ := hTE_ex
  refine ⟨β_star, hβ_pos, μ_π, hμ_prob, hμ_inv, hμ_uniq, hW1,
    by simpa only [expLyapunovWeight_def] using hint, ⟨L_γ, hL_pos', hTE'⟩,
    fun {N} hN {ε} hε ↦ ?_⟩
  let K_rate : ℝ := 1 / (2 * (L_γ : ℝ))
  have hK_pos : 0 < K_rate := div_pos zero_lt_one (mul_pos zero_lt_two hL_pos')
  refine ⟨K_rate, hK_pos, ?_⟩
  have htail := iid_empirical_average_deviation_of_hasTransportEntropy hTE'
    (lipschitzWith_euclidean_norm 2) hN hε
  refine htail.trans_eq ?_
  congr 2
  dsimp [K_rate]
  simp only [one_pow, mul_one]
  ring

end NonVacuityWitness

end Papers.arxiv_2205_12448
