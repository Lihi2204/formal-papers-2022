module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11031.Defs
public import Papers.arxiv_2212_11031.MatrixBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Credible Radius Bounds and Exact Quantile Attainment

This module formalizes Section 4, Theorem `t:radius` (eq. `def:credible`), and Appendix A.3
(`sec:proof:radius`) of Nieman, Szabo, and van Zanten (`arXiv:2212.11031`):

- **Centering invariance, pushforward ball probability, and measurability**: the variational
  posterior closed-ball probability around `varPostMean` depends only on the design points `x`,
  so `credibleRadius` is independent of `y` and measurable in `x` (and in `(x, y)`).
- **Sphere nullity and exact quantile attainment**: whenever `spreadTerm` is strictly positive,
  spheres centered at `varPostMean` have variational posterior measure zero, yielding
  `0 < credibleRadius` and exact attainment
  $\Psi(C_\gamma \mid \boldsymbol{x}, \boldsymbol{y}) = 1 - \gamma$.
- **Deterministic upper bound** (eq. `e:rUpper`): Markov's inequality yields
  $\rho_n^2 \le \gamma^{-1}(\mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j)$, and hence
  $\rho_n^2 \le \gamma^{-1} \max(2\sigma^2, 1) V_n$ on the good Gram event $\Omega_m^c$.
- **Laplace transform and Vivarelli deterministic lower bounds** (Appendix A.3): Gaussian
  quadratic-form moment-generating bounds on the head and tail components combine with Markov's
  inequality and Vivarelli's trace bound to give
  $\rho_n^2 \ge c(\sigma, C_\varphi, \gamma) V_n$ deterministically.
- **Theorem `t:radius`**: under $m_n^2 n^{-1} \log n \to 0$, there exists $C > 0$ independent of
  $f_0$ such that $C^{-1} V_n \le \rho_n^2 \le C V_n$ with $\mathrm{P}_0$-probability tending
  to $1$ for every measurable $f_0 : \mathcal{X} \to \mathbb{R}$, proved for both $n$-dependent
  and fixed eigenvalue sequences.

## Main declarations

- `Papers.arxiv_2212_11031.varPostMeasure_closedBall_eq`, `credibleRadius_eq_zero_y`,
  `credibleRadius_nonneg`, `varPostMeasure_credibleBall_ge`, `credibleRadius_le_iff`,
  `measurable_credibleRadius`, `measurable_credibleRadius_uncurry`
- `Papers.arxiv_2212_11031.varPostMeasure_sphere_eq_zero_of_exists_pos`,
  `varPostMeasure_sphere_eq_zero`, `credibleRadius_pos`, `varPostMeasure_credibleBall_eq`,
  `varPostMeasure_compl_credibleBall_eq`
- `Papers.arxiv_2212_11031.credibleRadius_sq_le_of_pos`, `credibleRadiusUpperConst`,
  `credibleRadius_sq_le_of_not_mem_gramBadEvent`
- `Papers.arxiv_2212_11031.prod_one_add_ge_one_add_sum`,
  `integral_exp_neg_mul_norm_sq_sqrt_stdGaussian`,
  `integral_exp_neg_mul_norm_sq_tailGaussian`,
  `integral_exp_neg_mul_norm_sq_varPostMeasure`, `credibleRadius_sq_ge_trace`,
  `credibleRadiusLowerConst`, `credibleRadius_sq_ge_spreadTerm`
- `Papers.arxiv_2212_11031.credibleRadiusConst`, `theorem_radius_upper_event_tendsto`,
  `theorem_radius_general_with_const`, `theorem_radius_general`, `theorem_radius`

## Source correspondence

- Eq. `def:credible`, Theorem `t:radius` (Section 4), and Appendix A.3 (`sec:proof:radius`,
  eq. `e:rUpper`) in `variationalUQ.tex` (`arXiv:2212.11031`).
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter
open scoped InnerProductSpace BigOperators ENNReal NNReal MatrixOrder Topology

section PrivateHelpers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma tailEigenvalues_nonneg {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (m j : ℕ) :
    0 ≤ tailEigenvalues lam m j := by
  rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; rfl]

private lemma tsum_tailEigenvalues_nonneg {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (m : ℕ) :
    0 ≤ ∑' j : ℕ, tailEigenvalues lam m j :=
  tsum_nonneg fun j ↦ tailEigenvalues_nonneg hlam_nn m j

private lemma isGaussian_tailGaussianMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (m : ℕ) :
    IsGaussian (tailGaussianMeasure b lam m) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [tailGaussianMeasure_def]
  exact ProbabilityTheory.instIsGaussianHilbertGaussian _ _

private lemma mean_tailGaussianMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (m : ℕ) :
    (tailGaussianMeasure b lam m)[id] = 0 := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [tailGaussianMeasure_def]
  exact ProbabilityTheory.integral_id_hilbertGaussian _ _

private lemma cov_tailGaussianMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (m : ℕ) :
    centeredCovarianceOperator (tailGaussianMeasure b lam m) =
      ProbabilityTheory.hilbertBasisDiagCLM b (tailEigenvalues lam m) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [tailGaussianMeasure_def]
  exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
    (ProbabilityTheory.isPositive_hilbertBasisDiagCLM b fun k ↦ tailEigenvalues_nonneg hlam_nn m k)
    (ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass b
      (summable_abs_tailEigenvalues hlam_nn hlam_sum m))

private lemma exp_two_div_one_sub_sq_sub_one_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < Real.exp 2 / (1 - γ) ^ 2 - 1 := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsq_lt : (1 - γ) ^ 2 < 1 := by nlinarith
  have hexp_gt : (1 : ℝ) < Real.exp 2 := by
    have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hdiv_gt : 1 < Real.exp 2 / (1 - γ) ^ 2 :=
    (one_lt_div (sq_pos_of_pos h1mγ)).mpr (lt_trans hsq_lt hexp_gt)
  linarith

private lemma tendsto_sub_div_add_two (ρ : ℝ) :
    Tendsto (fun k : ℕ ↦ ρ - ρ / ((k : ℝ) + 2)) atTop (𝓝 ρ) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  have hmul : Tendsto (fun k : ℕ ↦ ρ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using hinv.const_mul ρ
  simpa only [sub_zero] using tendsto_const_nhds.sub hmul

end PrivateHelpers

section PushforwardAndMeasurability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pushforward representation of centered closed-ball probabilities under `varPostMeasure`:
the centered ball probability depends on the data `(x, y)` only through `varCovMatrix` at `x`. -/
theorem varPostMeasure_closedBall_eq [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (r : ℝ) :
    (varPostMeasure b lam σ φ m x y).real
        (Metric.closedBall (varPostMean b lam σ φ m x y) r) =
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (tailGaussianMeasure b lam m)).real
        {p | ‖headEmbedCLM b m ((CFC.sqrt (varCovMatrix lam σ φ m x)).toEuclideanLin p.1) +
          p.2‖ ≤ r} := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  set S := CFC.sqrt (varCovMatrix lam σ φ m x)
  set T : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ → Lp ℝ 2 μ := fun p ↦
    varPostMean b lam σ φ m x y + headEmbedCLM b m (S.toEuclideanLin p.1) + p.2
  have hT_cont : Continuous T :=
    (continuous_const.add ((headEmbedCLM b m).continuous.comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.comp continuous_fst))).add continuous_snd
  rw [varPostMeasure_eq_map_stdGaussian_prod_tail b hlam_nn hlam_sum σ φ m x y, Measure.real_def,
    Measure.map_apply hT_cont.measurable Metric.isClosed_closedBall.measurableSet,
    ← Measure.real_def]
  congr 1; ext p
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq, T]
  have hsub :
      varPostMean b lam σ φ m x y + headEmbedCLM b m (S.toEuclideanLin p.1) + p.2 -
        varPostMean b lam σ φ m x y =
      headEmbedCLM b m (S.toEuclideanLin p.1) + p.2 := by abel
  rw [hsub]

/-- Centering invariance: `credibleRadius` is independent of the response vector `y`. -/
theorem credibleRadius_eq_zero_y [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) :
    credibleRadius b lam σ φ m x y γ = credibleRadius b lam σ φ m x 0 γ := by
  simp only [credibleRadius_def,
    varPostMeasure_closedBall_eq b hlam_nn hlam_sum σ φ m x y,
    varPostMeasure_closedBall_eq b hlam_nn hlam_sum σ φ m x 0]

/-- `credibleRadius` is always nonnegative. -/
theorem credibleRadius_nonneg [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) :
    0 ≤ credibleRadius b lam σ φ m x y γ := by
  rw [credibleRadius_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1

private lemma tendsto_measureReal_closedBall_atTop {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] (c : E) :
    Tendsto (fun k : ℕ ↦ P.real (Metric.closedBall c (k : ℝ))) atTop (𝓝 1) := by
  have hmono : Monotone fun k : ℕ ↦ Metric.closedBall c (k : ℝ) :=
    fun _ _ hij ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
  have hunion : (⋃ k : ℕ, Metric.closedBall c (k : ℝ)) = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Metric.mem_closedBall, Set.mem_univ, iff_true]
    exact exists_nat_ge (dist z c)
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion, measure_univ] at ht
  exact ((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht).congr fun _ ↦ rfl

private lemma tendsto_measureReal_closedBall_right {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsFiniteMeasure P] (c : E) (r : ℝ) :
    Tendsto (fun k : ℕ ↦ P.real (Metric.closedBall c (r + 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (P.real (Metric.closedBall c r))) := by
  have hanti : Antitone fun k : ℕ ↦ Metric.closedBall c (r + 1 / ((k : ℝ) + 1)) := fun i j hij ↦
    Metric.closedBall_subset_closedBall (by
      have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith)
  have hinter : (⋂ k : ℕ, Metric.closedBall c (r + 1 / ((k : ℝ) + 1))) = Metric.closedBall c r := by
    ext z; simp only [Set.mem_iInter, Metric.mem_closedBall]
    refine ⟨fun hz ↦ ?_, fun hz k ↦ by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
    have hlim : Tendsto (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim hz
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun _ ↦ Metric.isClosed_closedBall.nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
  rw [hinter] at ht
  exact ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht).congr fun _ ↦ rfl

private lemma nonempty_credibleRadius_set [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    {r : ℝ | 0 ≤ r ∧ 1 - γ ≤ (varPostMeasure b lam σ φ m x y).real
      (Metric.closedBall (varPostMean b lam σ φ m x y) r)}.Nonempty := by
  have ht := tendsto_measureReal_closedBall_atTop (varPostMeasure b lam σ φ m x y)
    (varPostMean b lam σ φ m x y)
  obtain ⟨k, hk⟩ := (ht.eventually (lt_mem_nhds (by linarith : 1 - γ < 1))).exists
  exact ⟨(k : ℝ), Nat.cast_nonneg k, hk.le⟩

/-- Right-continuity of closed-ball probabilities ensures that `credibleBall` always has
variational posterior probability at least `1 - γ` for every `γ > 0`. -/
theorem varPostMeasure_credibleBall_ge [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    1 - γ ≤ (varPostMeasure b lam σ φ m x y).real (credibleBall b lam σ φ m x y γ) := by
  rw [credibleBall_def, credibleRadius_def]
  set P := varPostMeasure b lam σ φ m x y
  set c := varPostMean b lam σ φ m x y
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ 1 - γ ≤ P.real (Metric.closedBall c r)}
  set ρ := sInf S
  have hne : S.Nonempty := nonempty_credibleRadius_set b lam σ φ m x y hγ
  have hle_seq : ∀ k : ℕ, 1 - γ ≤ P.real (Metric.closedBall c (ρ + 1 / ((k : ℝ) + 1))) := fun k ↦ by
    obtain ⟨r, hrS, hrl⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right ρ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact hrS.2.trans (measureReal_mono (Metric.closedBall_subset_closedBall hrl.le))
  exact ge_of_tendsto' (tendsto_measureReal_closedBall_right P c ρ) hle_seq

/-- Left-closedness characterization of `credibleRadius`: for `γ > 0`, `credibleRadius ≤ r` iff
`0 ≤ r` and the closed ball of radius `r` has probability at least `1 - γ`. -/
theorem credibleRadius_le_iff [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    credibleRadius b lam σ φ m x y γ ≤ r ↔
      0 ≤ r ∧ 1 - γ ≤ (varPostMeasure b lam σ φ m x y).real
        (Metric.closedBall (varPostMean b lam σ φ m x y) r) := by
  constructor
  · intro hle
    refine ⟨(credibleRadius_nonneg b lam σ φ m x y γ).trans hle, ?_⟩
    have hge := varPostMeasure_credibleBall_ge b lam σ φ m x y hγ
    rw [credibleBall_def] at hge
    exact hge.trans (measureReal_mono (Metric.closedBall_subset_closedBall hle))
  · rintro ⟨hr0, hprob⟩
    rw [credibleRadius_def]
    exact csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨hr0, hprob⟩

private lemma measurable_cfc_sqrt_varCovMatrix (lam : ℕ → ℝ) (σ : ℝ) {φ : ℕ → X → ℝ}
    (hφ_meas : ∀ j, Measurable (φ j)) (n m : ℕ) :
    Measurable (fun x : Fin n → X ↦ CFC.sqrt (varCovMatrix lam σ φ m x)) := by
  have hsqrt_cont :
      ContinuousOn (CFC.sqrt : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ)
        {A | 0 ≤ A} := by
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := Fin m) (𝕜 := ℝ)
    exact CFC.continuousOn_sqrt
  have hrestrict_meas :
      Measurable ({A : Matrix (Fin m) (Fin m) ℝ | 0 ≤ A}.domRestrict CFC.sqrt) :=
    (continuousOn_iff_continuous_domRestrict.mp hsqrt_cont).measurable
  have hvar_sub :
      Measurable (fun x : Fin n → X ↦
        (⟨varCovMatrix lam σ φ m x,
          Matrix.nonneg_iff_posSemidef.mpr (posSemidef_varCovMatrix lam σ φ m x)⟩ :
          {A : Matrix (Fin m) (Fin m) ℝ | 0 ≤ A})) :=
    (measurable_varCovMatrix lam σ hφ_meas n m).subtype_mk
  exact hrestrict_meas.comp hvar_sub

private lemma measurable_norm_headEmbedCLM_add {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (m : ℕ)
    {M : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ j k : Fin m, Measurable fun ω ↦ M ω j k) :
    Measurable (fun q : Ω × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) ↦
      ‖headEmbedCLM b m ((M q.1).toEuclideanLin q.2.1) + q.2.2‖) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have heq :
      (fun q : Ω × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) ↦
          headEmbedCLM b m ((M q.1).toEuclideanLin q.2.1)) =
        fun q ↦ ∑ j : Fin m, (∑ k : Fin m, M q.1 j k * q.2.1.ofLp k) • b j.1 := by
    ext q; rw [headEmbedCLM_apply]; rfl
  have hhead : Measurable (fun q : Ω × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) ↦
      headEmbedCLM b m ((M q.1).toEuclideanLin q.2.1)) := by
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).smul_const (b j.1)
    exact ((hM j k).comp measurable_fst).mul
      ((EuclideanSpace.proj k).continuous.measurable.comp (measurable_fst.comp measurable_snd))
  exact (hhead.add (measurable_snd.comp measurable_snd)).norm

private lemma measurable_measureReal_closedBall_prod {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (m : ℕ) (ν : Measure (Lp ℝ 2 μ))
    [SFinite ν] {M : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ j k : Fin m, Measurable fun ω ↦ M ω j k) (r : ℝ) :
    Measurable (fun ω : Ω ↦
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod ν).real
        {p | ‖headEmbedCLM b m ((M ω).toEuclideanLin p.1) + p.2‖ ≤ r}) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have hset : MeasurableSet
      {q : Ω × (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ) |
        ‖headEmbedCLM b m ((M q.1).toEuclideanLin q.2.1) + q.2.2‖ ≤ r} :=
    measurableSet_le (measurable_norm_headEmbedCLM_add b m hM) measurable_const
  simpa [Measure.real_def] using
    (measurable_measure_prodMk_left
      (ν := (stdGaussian (EuclideanSpace ℝ (Fin m))).prod ν) hset).ennreal_toReal

/-- Measurability of the credible radius as a function of the design points `x : Fin n → X`. -/
theorem measurable_credibleRadius [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (n m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Measurable (fun x : Fin n → X ↦ credibleRadius b lam σ φ m x 0 γ) := by
  have hsqrt_m := measurable_cfc_sqrt_varCovMatrix lam σ hφ_meas n m
  refine measurable_of_Iic fun r ↦ ?_
  let F : (Fin n → X) → ℝ := fun x ↦
    (varPostMeasure b lam σ φ m x 0).real
      (Metric.closedBall (varPostMean b lam σ φ m x 0) r)
  have hpre :
      (fun x : Fin n → X ↦ credibleRadius b lam σ φ m x 0 γ) ⁻¹' Set.Iic r =
        {x : Fin n → X | 0 ≤ r ∧ 1 - γ ≤ F x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, F,
      credibleRadius_le_iff b lam σ φ m x 0 hγ]
  rw [hpre]
  by_cases hr : 0 ≤ r
  · have hF_eq : F = fun x ↦
        ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (tailGaussianMeasure b lam m)).real
          {p | ‖headEmbedCLM b m ((CFC.sqrt (varCovMatrix lam σ φ m x)).toEuclideanLin p.1) +
            p.2‖ ≤ r} := by
      ext x; exact varPostMeasure_closedBall_eq b hlam_nn hlam_sum σ φ m x 0 r
    have hF_meas : Measurable F := by
      have : IsGaussian (tailGaussianMeasure b lam m) := isGaussian_tailGaussianMeasure b lam m
      rw [hF_eq]
      exact measurable_measureReal_closedBall_prod b m (tailGaussianMeasure b lam m)
        (fun j k ↦ (measurable_pi_apply k).comp ((measurable_pi_apply j).comp hsqrt_m)) r
    have heq : {x : Fin n → X | 0 ≤ r ∧ 1 - γ ≤ F x} = {x : Fin n → X | 1 - γ ≤ F x} := by
      ext x; simp [hr]
    rw [heq]
    exact measurableSet_le measurable_const hF_meas
  · have heq : {x : Fin n → X | 0 ≤ r ∧ 1 - γ ≤ F x} = ∅ := by ext x; simp [hr]
    rw [heq]; exact MeasurableSet.empty

/-- Joint measurability of `credibleRadius` on the observation space `(Fin n → X) × (Fin n → ℝ)`. -/
theorem measurable_credibleRadius_uncurry [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) {φ : ℕ → X → ℝ} (hφ_meas : ∀ j, Measurable (φ j))
    (n m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Measurable (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ credibleRadius b lam σ φ m ω.1 ω.2 γ) := by
  have heq : (fun ω : (Fin n → X) × (Fin n → ℝ) ↦ credibleRadius b lam σ φ m ω.1 ω.2 γ) =
      fun ω ↦ credibleRadius b lam σ φ m ω.1 0 γ := by
    ext ω; exact credibleRadius_eq_zero_y b hlam_nn hlam_sum σ φ m ω.1 ω.2 γ
  rw [heq]
  exact (measurable_credibleRadius b hlam_nn hlam_sum σ hφ_meas n m hγ).comp measurable_fst

end PushforwardAndMeasurability

section ExactQuantileAttainment

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma measure_mul_sq_add_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hlaw : HasLaw X (gaussianReal 0 1) P) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    P {ω | a * (X ω) ^ 2 + Y ω = t} = 0 := by
  let S : Set (ℝ × ℝ) := {q | a * q.1 ^ 2 + q.2 = t}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (gaussianReal 0 1).prod (P.map Y) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
      hlaw.map_eq]
  have : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY .univ, Set.preimage_univ, measure_univ]⟩
  rw [show {ω | a * (X ω) ^ 2 + Y ω = t} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S from rfl,
    ← Measure.map_apply (hX.prodMk hY) hS, hmap, Measure.prod_apply_symm hS]
  have hslice : ∀ y : ℝ, gaussianReal 0 1 ((fun z : ℝ ↦ (z, y)) ⁻¹' S) = 0 := fun y ↦ by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    let s : ℝ := Real.sqrt ((t - y) / a)
    have hsub : (fun z : ℝ ↦ (z, y)) ⁻¹' S ⊆ ({s} : Set ℝ) ∪ {-s} := fun z hz ↦ by
      have hsq : z ^ 2 = (t - y) / a := by
        have hz' : a * z ^ 2 + y = t := hz
        field_simp [ha.ne']; linarith
      have habs : |z| = s := by rw [← Real.sqrt_sq_eq_abs, hsq]
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> simp
    exact measure_mono_null hsub (measure_union_null (measure_singleton s) (measure_singleton (-s)))
  simp_rw [hslice]
  exact lintegral_zero

private lemma measure_sphere_eq_zero_of_exists_pos_eigenvalue {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure H} [IsGaussian P] {u : H} (hu : ‖u‖ = 1)
    {a : ℝ} (ha : 0 < a) (heig : centeredCovarianceOperator P u = a • u) (r : ℝ) :
    P {f : H | ‖f - P[id]‖ = r} = 0 := by
  by_cases hr : r < 0
  · have hemp : {f : H | ‖f - P[id]‖ = r} = ∅ := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith [norm_nonneg (f - P[id])]
    rw [hemp, measure_empty]
  push Not at hr
  let Pu : H →L[ℝ] ℝ := innerSL ℝ u
  let Qu : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - (innerSL ℝ u).smulRight u
  have hPQ_gauss : HasGaussianLaw (fun f : H ↦ (Pu f, Qu f)) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun (Pu.prod Qu)
  have hPQ_indep : IndepFun Pu Qu P := by
    refine hPQ_gauss.indepFun_of_covariance_inner fun s y ↦ ?_
    have h1 : (fun f : H ↦ ⟪s, Pu f⟫_ℝ) = fun f ↦ ⟪s • u, f⟫_ℝ := by
      ext f; simp [Pu, inner_smul_left, mul_comm]
    have h2 : (fun f : H ↦ ⟪y, Qu f⟫_ℝ) = fun f ↦ ⟪y - ⟪y, u⟫_ℝ • u, f⟫_ℝ := by
      ext f
      simp only [Qu, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real]
      ring
    rw [h1, h2, ← covarianceBilin_apply_eq_cov (IsGaussian.memLp_two_id (μ := P)),
      ← ProbabilityTheory.inner_centeredCovarianceOperator, map_smul, heig, inner_smul_left,
      inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp [real_inner_comm]
  let X : H → ℝ := fun f ↦ (Real.sqrt a)⁻¹ * ⟪f - P[id], u⟫_ℝ
  let Y : H → ℝ := fun f ↦ ‖Qu (f - P[id])‖ ^ 2
  have hX_comp : X = (fun t : ℝ ↦ (Real.sqrt a)⁻¹ * (t - ⟪u, P[id]⟫_ℝ)) ∘ Pu := by
    ext f
    simp only [X, Pu, Function.comp_apply, innerSL_apply_apply]
    rw [inner_sub_left, real_inner_comm f u, real_inner_comm (∫ x, id x ∂P) u]
  have hY_comp : Y = (fun w : H ↦ ‖w - Qu (P[id])‖ ^ 2) ∘ Qu := by ext f; simp [Y, map_sub]
  have hXY_indep : IndepFun X Y P := by
    rw [hX_comp, hY_comp]; exact hPQ_indep.comp (by fun_prop) (by fun_prop)
  have hpyth : ∀ f : H, ‖f - P[id]‖ ^ 2 = a * (X f) ^ 2 + Y f := fun f ↦ by
    set v : H := f - P[id]
    have hv_eq : v = ⟪u, v⟫_ℝ • u + Qu v := by simp [Qu]
    have horth : ⟪⟪u, v⟫_ℝ • u, Qu v⟫_ℝ = 0 := by
      simp only [Qu, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left, inner_sub_right, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu]
      ring
    have hnorm := norm_add_sq_real (⟪u, v⟫_ℝ • u) (Qu v)
    rw [← hv_eq, horth, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs] at hnorm
    have haX : a * (X f) ^ 2 = ⟪u, v⟫_ℝ ^ 2 := by
      simp only [X, v, mul_pow, inv_pow, Real.sq_sqrt ha.le, real_inner_comm (f - P[id]) u]
      field_simp [ha.ne']
    rw [haX]; dsimp only [Y]; linarith
  have hset : {f : H | ‖f - P[id]‖ = r} = {f : H | a * (X f) ^ 2 + Y f = r ^ 2} := by
    ext f; simp only [Set.mem_ofPred_eq, ← hpyth f]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have habs : |‖f - P[id]‖| = |r| := by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, h]
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr] at habs
  rw [hset]
  exact measure_mul_sq_add_eq_zero (by fun_prop) (by fun_prop) hXY_indep
    (IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector hu ha heig) ha (r ^ 2)

private lemma inner_basis_headEmbedCLM (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin m)) (j : ℕ) :
    ⟪b j, headEmbedCLM b m v⟫_ℝ = if h : j < m then v ⟨j, h⟩ else 0 := by
  rw [headEmbedCLM_apply, inner_sum]
  have horth : ∀ k : Fin m, ⟪b j, v k • b k.1⟫_ℝ = if j = k.1 then v k else 0 := fun k ↦ by
    rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j k.1]; split_ifs <;> simp
  simp_rw [horth]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk; simp [Ne.symm (Fin.ext_iff.not.mp hk)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun k _ ↦ by
      have hne : j ≠ k.1 := fun heq ↦ h (heq ▸ k.2); simp [hne]

private lemma norm_headEmbedCLM (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖headEmbedCLM b m v‖ = ‖v‖ := by
  have hsq : ‖headEmbedCLM b m v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    have hinner : ⟪headEmbedCLM b m v, headEmbedCLM b m v⟫_ℝ =
        ∑ j : Fin m, v j * ⟪b j.1, headEmbedCLM b m v⟫_ℝ := by
      calc ⟪headEmbedCLM b m v, headEmbedCLM b m v⟫_ℝ
          = ⟪∑ j : Fin m, v j • b j.1, headEmbedCLM b m v⟫_ℝ := by rw [headEmbedCLM_apply]
        _ = ∑ j : Fin m, v j * ⟪b j.1, headEmbedCLM b m v⟫_ℝ := by
            rw [sum_inner]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
    rw [hinner]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_basis_headEmbedCLM b m v j.1, dite_eq_left j.2]
  have habs : |‖headEmbedCLM b m v‖| = |‖v‖| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hsq]
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma varPostCovOp_apply_headEmbedCLM (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (v : EuclideanSpace ℝ (Fin m)) :
    varPostCovOp b lam σ φ m x (headEmbedCLM b m v) =
      headEmbedCLM b m ((varCovMatrix lam σ φ m x).toEuclideanLin v) := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_varPostCovOp_apply b hlam_nn hlam_sum]
  have htail_term : ∀ j : ℕ,
      tailEigenvalues lam m j * ⟪b j, headEmbedCLM b m v⟫_ℝ * ⟪b j, g⟫_ℝ = 0 := fun j ↦ by
    rw [tailEigenvalues_apply, inner_basis_headEmbedCLM]
    by_cases h1 : m ≤ j
    · rw [ite_eq_left h1, dite_eq_right (not_lt.mpr h1), mul_zero, zero_mul]
    · rw [ite_eq_right h1, zero_mul, zero_mul]
  simp_rw [htail_term, tsum_zero, add_zero]
  conv_rhs => rw [headEmbedCLM_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real]
  change (∑ l : Fin m,
      varCovMatrix lam σ φ m x j l * ⟪b l.1, headEmbedCLM b m v⟫_ℝ * ⟪b j.1, g⟫_ℝ) =
    ((varCovMatrix lam σ φ m x *ᵥ v.ofLp) j) * ⟪b j.1, g⟫_ℝ
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [inner_basis_headEmbedCLM b m v l.1, dite_eq_left l.2]

private lemma varPostCovOp_apply_basis_of_ge (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) {j : ℕ} (hj : m ≤ j) :
    varPostCovOp b lam σ φ m x (b j) = lam j • b j := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_varPostCovOp_apply b hlam_nn hlam_sum]
  have hhead : (∑ k : Fin m, ∑ l : Fin m,
      varCovMatrix lam σ φ m x k l * ⟪b l.1, b j⟫_ℝ * ⟪b k.1, g⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [orthonormal_iff_ite.mp b.orthonormal l.1 j, ite_eq_right (by omega)]; ring
  rw [hhead, zero_add, tsum_eq_single j]
  · rw [tailEigenvalues_apply, ite_eq_left hj, orthonormal_iff_ite.mp b.orthonormal j j,
      ite_eq_left rfl, mul_one, inner_smul_left, RCLike.conj_to_real]
  · intro k hk; rw [orthonormal_iff_ite.mp b.orthonormal k j, ite_eq_right hk]; ring

/-- Every sphere centered at `varPostMean` has variational posterior measure zero whenever at least
one prior eigenvalue `lam j` is strictly positive. -/
theorem varPostMeasure_sphere_eq_zero_of_exists_pos [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (hpos : ∃ j, 0 < lam j) (r : ℝ) :
    (varPostMeasure b lam σ φ m x y).real {f | ‖f - varPostMean b lam σ φ m x y‖ = r} = 0 := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have hmean : (varPostMeasure b lam σ φ m x y)[id] = varPostMean b lam σ φ m x y := by
    rw [varPostMeasure_def]; exact ProbabilityTheory.integral_id_hilbertGaussian _ _
  have hcov : centeredCovarianceOperator (varPostMeasure b lam σ φ m x y) =
      varPostCovOp b lam σ φ m x := by
    rw [varPostMeasure_def]
    exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian _
      (isPositive_varPostCovOp b hlam_nn hlam_sum σ φ m x)
      (varPostCovOp_mem_traceClass b hlam_nn hlam_sum σ φ m x)
  have heig_exists : ∃ (u : Lp ℝ 2 μ) (a : ℝ), ‖u‖ = 1 ∧ 0 < a ∧
      centeredCovarianceOperator (varPostMeasure b lam σ φ m x y) u = a • u := by
    obtain ⟨j, hj_pos⟩ := hpos
    by_cases hjm : j < m
    · set C := varCovMatrix lam σ φ m x
      have hC : C.PosSemidef := posSemidef_varCovMatrix lam σ φ m x
      have htr_pos : 0 < C.trace := by
        let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i : Fin m ↦ Real.sqrt (lam i.1)
        let A := 1 + σ⁻¹ ^ 2 • (D * ((designMatrix φ m x)ᵀ * designMatrix φ m x) * D)
        have hA : A.PosDef := posDef_one_add_scaled_gram lam σ φ m x
        have hCjj : C ⟨j, hjm⟩ ⟨j, hjm⟩ = lam j * A⁻¹ ⟨j, hjm⟩ ⟨j, hjm⟩ := by
          simp only [C, varCovMatrix_def, D, A, Matrix.mul_diagonal, Matrix.diagonal_mul]
          calc Real.sqrt (lam j) * A⁻¹ ⟨j, hjm⟩ ⟨j, hjm⟩ * Real.sqrt (lam j)
              = (Real.sqrt (lam j) * Real.sqrt (lam j)) * A⁻¹ ⟨j, hjm⟩ ⟨j, hjm⟩ := by ring
            _ = lam j * A⁻¹ ⟨j, hjm⟩ ⟨j, hjm⟩ := by rw [Real.mul_self_sqrt (hlam_nn j)]
        have hdiag_nn : ∀ i : Fin m, 0 ≤ C i i := fun i ↦ by
          simpa [Matrix.mulVec_single] using hC.dotProduct_mulVec_nonneg (Pi.single i 1)
        rw [Matrix.trace]
        exact lt_of_lt_of_le (hCjj ▸ mul_pos hj_pos hA.inv.diag_pos)
          (Finset.single_le_sum (f := fun i : Fin m ↦ C i i) (fun i _ ↦ hdiag_nn i)
            (Finset.mem_univ (⟨j, hjm⟩ : Fin m)))
      have htr_sum : C.trace = ∑ k : Fin m, hC.isHermitian.eigenvalues k := by
        simpa using hC.isHermitian.trace_eq_sum_eigenvalues
      rw [htr_sum] at htr_pos
      have hk_exists : ∃ k : Fin m, 0 < hC.isHermitian.eigenvalues k := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hall k]
      obtain ⟨k, hk_pos⟩ := hk_exists
      let v : EuclideanSpace ℝ (Fin m) := hC.isHermitian.eigenvectorBasis k
      refine ⟨headEmbedCLM b m v, hC.isHermitian.eigenvalues k, ?_, hk_pos, ?_⟩
      · rw [norm_headEmbedCLM, hC.isHermitian.eigenvectorBasis.norm_eq_one k]
      · rw [hcov, varPostCovOp_apply_headEmbedCLM b hlam_nn hlam_sum]
        have hv_eig : C.toEuclideanLin v = hC.isHermitian.eigenvalues k • v := by
          ext i; simp [v]
        rw [hv_eig, map_smul]
    · refine ⟨b j, lam j, b.orthonormal.1 j, hj_pos, ?_⟩
      rw [hcov]; exact varPostCovOp_apply_basis_of_ge b hlam_nn hlam_sum σ φ m x (not_lt.mp hjm)
  obtain ⟨u, a, hu, ha, heig⟩ := heig_exists
  rw [Measure.real_def, ← hmean,
    measure_sphere_eq_zero_of_exists_pos_eigenvalue hu ha heig r, ENNReal.toReal_zero]

/-- Whenever `0 < spreadTerm lam σ n m`, every sphere centered at `varPostMean` has variational
posterior measure zero. -/
theorem varPostMeasure_sphere_eq_zero [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    (hV : 0 < spreadTerm lam σ n m) (r : ℝ) :
    (varPostMeasure b lam σ φ m x y).real {f | ‖f - varPostMean b lam σ φ m x y‖ = r} = 0 := by
  have hpos : ∃ j, 0 < lam j := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ j, lam j = 0 := fun j ↦ le_antisymm (hnone j) (hlam_nn j)
    have hV0 : spreadTerm lam σ n m = 0 := by
      simp [spreadTerm_def, nuWeight_def, tailEigenvalues_apply, hzero]
    linarith
  exact varPostMeasure_sphere_eq_zero_of_exists_pos b hlam_nn hlam_sum σ φ m x y hpos r

/-- Whenever `0 < spreadTerm lam σ n m` and `0 < γ < 1`, the credible radius is strictly
positive. -/
theorem credibleRadius_pos [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    (hV : 0 < spreadTerm lam σ n m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < credibleRadius b lam σ φ m x y γ := by
  refine lt_of_le_of_ne (credibleRadius_nonneg b lam σ φ m x y γ) ?_
  intro h0
  have hge := varPostMeasure_credibleBall_ge b lam σ φ m x y hγ0
  rw [credibleBall_def, ← h0] at hge
  have hball0 : Metric.closedBall (varPostMean b lam σ φ m x y) 0 =
      {f | ‖f - varPostMean b lam σ φ m x y‖ = 0} := by
    ext f; simp [sub_eq_zero]
  rw [hball0, varPostMeasure_sphere_eq_zero b hlam_nn hlam_sum σ φ m x y hV 0] at hge
  linarith

/-- **Exact quantile attainment** (eq. `def:credible`): whenever `0 < spreadTerm lam σ n m` and
`0 < γ < 1`, the variational credible ball has exact posterior probability `1 - γ`. -/
theorem varPostMeasure_credibleBall_eq [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    (hV : 0 < spreadTerm lam σ n m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (varPostMeasure b lam σ φ m x y).real (credibleBall b lam σ φ m x y γ) = 1 - γ := by
  refine le_antisymm ?_ (varPostMeasure_credibleBall_ge b lam σ φ m x y hγ0)
  rw [credibleBall_def]
  set P := varPostMeasure b lam σ φ m x y
  set c := varPostMean b lam σ φ m x y
  set ρ := credibleRadius b lam σ φ m x y γ
  have hρ_pos : 0 < ρ := credibleRadius_pos b hlam_nn hlam_sum σ φ m x y hV hγ0 hγ1
  let r : ℕ → ℝ := fun k ↦ ρ - ρ / ((k : ℝ) + 2)
  have hr_mono : Monotone fun k : ℕ ↦ Metric.closedBall c (r k) := fun i j hij ↦
    Metric.closedBall_subset_closedBall (by
      have hden : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by
        have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
        linarith
      have := div_le_div_of_nonneg_left hρ_pos.le (by positivity) hden
      dsimp only [r]; linarith)
  have hr_union : (⋃ k : ℕ, Metric.closedBall c (r k)) = Metric.ball c ρ := by
    ext f; simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    refine ⟨fun ⟨k, hk⟩ ↦ by
      have : 0 < ρ / ((k : ℝ) + 2) := div_pos hρ_pos (by positivity)
      dsimp only [r] at hk; linarith, fun hf ↦ ?_⟩
    obtain ⟨k, hk⟩ := ((tendsto_sub_div_add_two ρ).eventually (lt_mem_nhds hf)).exists
    exact ⟨k, hk.le⟩
  have hr_le : ∀ k : ℕ, P.real (Metric.closedBall c (r k)) ≤ 1 - γ := fun k ↦ by
    have hr0 : 0 ≤ r k := by
      have : ρ / ((k : ℝ) + 2) ≤ ρ :=
        div_le_self hρ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp only [r]; linarith
    have hr_lt : r k < ρ := by
      dsimp only [r]; linarith [div_pos hρ_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    by_contra hgt; push Not at hgt
    have hle_r : ρ ≤ r k := (credibleRadius_le_iff b lam σ φ m x y hγ0 (r k)).mpr ⟨hr0, hgt.le⟩
    linarith
  have hopen_lim : Tendsto (fun k : ℕ ↦ P.real (Metric.closedBall c (r k))) atTop
      (𝓝 (P.real (Metric.ball c ρ))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P) hr_mono
    rw [hr_union] at ht
    exact ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht).congr fun _ ↦ rfl
  have hopen_le : P.real (Metric.ball c ρ) ≤ 1 - γ := le_of_tendsto' hopen_lim hr_le
  have hdecomp : Metric.closedBall c ρ ⊆ Metric.ball c ρ ∪ {f | ‖f - c‖ = ρ} := fun f hf ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hf
    rcases lt_or_eq_of_le hf with hlt | heq
    · exact Or.inl (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    · exact Or.inr heq
  calc P.real (Metric.closedBall c ρ)
      ≤ P.real (Metric.ball c ρ ∪ {f | ‖f - c‖ = ρ}) := measureReal_mono hdecomp
    _ ≤ P.real (Metric.ball c ρ) + P.real {f | ‖f - c‖ = ρ} := measureReal_union_le _ _
    _ = P.real (Metric.ball c ρ) + 0 := by
        rw [varPostMeasure_sphere_eq_zero b hlam_nn hlam_sum σ φ m x y hV ρ]
    _ ≤ 1 - γ := by linarith

/-- Complement probability of the variational credible ball:
$\Psi(C_\gamma^c \mid \boldsymbol{x}, \boldsymbol{y}) = \gamma$. -/
theorem varPostMeasure_compl_credibleBall_eq [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    (hV : 0 < spreadTerm lam σ n m) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (varPostMeasure b lam σ φ m x y).real (credibleBall b lam σ φ m x y γ)ᶜ = γ := by
  rw [credibleBall_def, probReal_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet,
    ← credibleBall_def, varPostMeasure_credibleBall_eq b hlam_nn hlam_sum σ φ m x y hV hγ0 hγ1]
  ring

end ExactQuantileAttainment

section DeterministicUpperBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Deterministic upper bound on the credible radius** (eq. `e:rUpper`):
$\rho_n^2 \le \gamma^{-1}(\mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j)$. -/
theorem credibleRadius_sq_le_of_pos [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) {γ : ℝ} (hγ0 : 0 < γ) :
    credibleRadius b lam σ φ m x y γ ^ 2 ≤
      γ⁻¹ * ((varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  set P := varPostMeasure b lam σ φ m x y
  set c := varPostMean b lam σ φ m x y
  set ρ := credibleRadius b lam σ φ m x y γ
  set T := (varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j
  have hT_nn : 0 ≤ T := add_nonneg (posSemidef_varCovMatrix lam σ φ m x).trace_nonneg
    (tsum_tailEigenvalues_nonneg hlam_nn m)
  rcases eq_or_lt_of_le (show 0 ≤ ρ from credibleRadius_nonneg b lam σ φ m x y γ) with hρ0 | hρ_pos
  · rw [← hρ0, zero_pow two_ne_zero]; exact mul_nonneg (inv_nonneg.mpr hγ0.le) hT_nn
  have hint : Integrable (fun f : Lp ℝ 2 μ ↦ ‖f - c‖ ^ 2) P :=
    ((IsGaussian.memLp_id P 2 (by simp)).sub (memLp_const c)).integrable_norm_pow (by norm_num)
  have hEq : ∫ f, ‖f - c‖ ^ 2 ∂P = T :=
    integral_norm_sq_sub_varPostMean b hlam_nn hlam_sum σ φ m x y
  have hr_bound : ∀ r : ℝ, 0 < r → r < ρ → r ^ 2 ≤ γ⁻¹ * T := fun r hr0 hrl ↦ by
    have hnot : ¬ (1 - γ ≤ P.real (Metric.closedBall c r)) := fun hge ↦
      not_le_of_gt hrl ((credibleRadius_le_iff b lam σ φ m x y hγ0 r).mpr ⟨hr0.le, hge⟩)
    push Not at hnot
    let A : Set (Lp ℝ 2 μ) := (Metric.closedBall c r)ᶜ
    have hPA : γ ≤ P.real A := by
      rw [show P.real A = 1 - P.real (Metric.closedBall c r) from
        probReal_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet]; linarith
    have hmarkov : r ^ 2 * P.real A ≤ T := by
      rw [show r ^ 2 * P.real A = ∫ _ in A, r ^ 2 ∂P by
        rw [setIntegral_const, smul_eq_mul, mul_comm], ← hEq]
      refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A))
        hint.integrableOn Metric.isClosed_closedBall.measurableSet.compl fun f hf ↦ ?_).trans
        (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _))
      have hgt : r < ‖f - c‖ := by simpa [A, Metric.mem_closedBall, dist_eq_norm] using hf
      exact sq_le_sq' (by linarith [norm_nonneg (f - c)]) hgt.le
    have hmul : r ^ 2 * γ ≤ T := (mul_le_mul_of_nonneg_left hPA (sq_nonneg r)).trans hmarkov
    calc r ^ 2 = (r ^ 2 * γ) * γ⁻¹ := by field_simp [hγ0.ne']
      _ ≤ T * γ⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hγ0.le)
      _ = γ⁻¹ * T := mul_comm _ _
  refine le_of_tendsto' ((tendsto_sub_div_add_two ρ).pow 2) fun k ↦ hr_bound _ ?_ ?_
  · linarith [div_lt_self hρ_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) < (k : ℝ) + 2)]
  · linarith [div_pos hρ_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]

/-- Explicit upper-bound constant $\gamma^{-1} \max(2\sigma^2, 1)$ for $\rho_n^2 / V_n$ on the good
empirical Gram event $\Omega_m^c$. -/
noncomputable def credibleRadiusUpperConst (σ γ : ℝ) : ℝ :=
  γ⁻¹ * max (2 * σ ^ 2) 1

/-- Definitional unfolding lemma for `credibleRadiusUpperConst`. -/
lemma credibleRadiusUpperConst_def (σ γ : ℝ) :
    credibleRadiusUpperConst σ γ = γ⁻¹ * max (2 * σ ^ 2) 1 := by rfl

/-- Positivity of `credibleRadiusUpperConst` for `γ > 0`. -/
lemma credibleRadiusUpperConst_pos (σ : ℝ) {γ : ℝ} (hγ0 : 0 < γ) :
    0 < credibleRadiusUpperConst σ γ :=
  mul_pos (inv_pos.mpr hγ0) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

/-- Deterministic upper bound on $\rho_n^2$ in terms of `spreadTerm` on the good empirical Gram
event $\Omega_m^c$. -/
theorem credibleRadius_sq_le_of_not_mem_gramBadEvent [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) {σ : ℝ} (hσ : 0 < σ)
    (φ : ℕ → X → ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) {C : ℝ} {x : Fin n → X}
    (hx : x ∉ gramBadEvent φ m n C)
    (hm_small : (m : ℝ) * Real.sqrt (C * Real.log n / n) ≤ 1 / 2)
    (y : Fin n → ℝ) {γ : ℝ} (hγ0 : 0 < γ) :
    credibleRadius b lam σ φ m x y γ ^ 2 ≤
      credibleRadiusUpperConst σ γ * spreadTerm lam σ n m := by
  refine (credibleRadius_sq_le_of_pos b hlam_nn hlam_sum σ φ m x y hγ0).trans ?_
  rw [credibleRadiusUpperConst_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hγ0.le)
  have htr := trace_varCovMatrix_le_of_not_mem_gramBadEvent hlam_nn hσ φ hn m hx hm_small
  have hhead_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ nuWeight_nonneg hlam_nn σ n j)
  have htr' : (varCovMatrix lam σ φ m x).trace ≤
      max (2 * σ ^ 2) 1 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j) := by
    rw [show 2 * (σ ^ 2 / (n : ℝ)) * ∑ j ∈ Finset.range m, nuWeight lam σ n j =
      (2 * σ ^ 2) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j) by ring] at htr
    exact htr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hhead_nn)
  rw [spreadTerm_def, mul_add]
  exact add_le_add htr'
    (le_mul_of_one_le_left (tsum_tailEigenvalues_nonneg hlam_nn m) (le_max_right _ _))

end DeterministicUpperBound

section LaplaceAndLowerBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Elementary product-sum inequality: for nonnegative weights `a i ≥ 0`,
$1 + \sum_{i \in s} a_i \le \prod_{i \in s} (1 + a_i)$. -/
theorem prod_one_add_ge_one_add_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hmul := mul_le_mul_of_nonneg_left (ih has) (by linarith : 0 ≤ 1 + a i)
    nlinarith [mul_nonneg hai (Finset.sum_nonneg has)]

/-- Head Gaussian quadratic-form Laplace bound (lines 691–698 of `variationalUQ.tex`):
for any positive semidefinite matrix `C` and `v ≥ 0`,
$\mathrm{E}[\exp(-v \|C^{1/2} Z\|^2)] \le (1 + 2 v \mathrm{tr}(C))^{-1/2}$. -/
theorem integral_exp_neg_mul_norm_sq_sqrt_stdGaussian {m : ℕ}
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosSemidef) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, Real.exp (-v * ‖(CFC.sqrt C).toEuclideanLin z‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      (1 + 2 * v * C.trace) ^ (-(1 / 2 : ℝ)) := by
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin m),
      ‖(CFC.sqrt C).toEuclideanLin z‖ ^ 2 = ⟪z, C.toEuclideanLin z⟫_ℝ := fun z ↦ by
    have hsq : CFC.sqrt C * CFC.sqrt C = C :=
      CFC.sqrt_mul_sqrt_self C (Matrix.nonneg_iff_posSemidef.mpr hC)
    rw [← real_inner_self_eq_norm_sq]
    have h := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin (𝕜 := ℝ) C 1 z
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) z) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) z := by
      ext i; change ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ _) i = _; simp
    rw [h1, Matrix.mul_one, hsq] at h
    simpa only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using h
  simp_rw [hnorm_sq]
  have hmgf_eq :
      (∫ z, Real.exp (-v * ⟪z, C.toEuclideanLin z⟫_ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) =
        mgf (fun z ↦ ⟪z, C.toEuclideanLin z⟫_ℝ) (stdGaussian (EuclideanSpace ℝ (Fin m))) (-v) := rfl
  rw [hmgf_eq, TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hC.isHermitian fun j ↦ by
    nlinarith [hC.eigenvalues_nonneg j]]
  have hpos_fac : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ 1 - 2 * -v * hC.isHermitian.eigenvalues j := fun j _ ↦ by
    nlinarith [hC.eigenvalues_nonneg j]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.finsetProd_rpow Finset.univ _ hpos_fac]
  have hprod_ge :
      1 + 2 * v * C.trace ≤ ∏ j : Fin m, (1 - 2 * -v * hC.isHermitian.eigenvalues j) := by
    have htr : C.trace = ∑ j : Fin m, hC.isHermitian.eigenvalues j := by
      simpa using hC.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, Finset.mul_sum, show (∏ j : Fin m, (1 - 2 * -v * hC.isHermitian.eigenvalues j)) =
      ∏ j : Fin m, (1 + 2 * v * hC.isHermitian.eigenvalues j) from
      Finset.prod_congr rfl fun _ _ ↦ by ring]
    exact prod_one_add_ge_one_add_sum Finset.univ fun j _ ↦
      mul_nonneg (by positivity) (hC.eigenvalues_nonneg j)
  exact Real.rpow_le_rpow_of_nonpos
    (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) hC.trace_nonneg])
    hprod_ge (by norm_num)

private lemma ae_inner_basis_tailGaussian_eq_zero [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (m j : ℕ)
    (hj0 : tailEigenvalues lam m j = 0) :
    ∀ᵐ w ∂(tailGaussianMeasure b lam m), ⟪b j, w⟫_ℝ = 0 := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have : IsGaussian (tailGaussianMeasure b lam m) := isGaussian_tailGaussianMeasure b lam m
  set ν := tailGaussianMeasure b lam m
  have hint_sq : Integrable (fun w : Lp ℝ 2 μ ↦ ⟪b j, w⟫_ℝ ^ 2) ν := by
    have hlp : MemLp (fun w : Lp ℝ 2 μ ↦ ⟪b j, w⟫_ℝ) 2 ν :=
      (IsGaussian.memLp_two_id (μ := ν)).const_inner (𝕜 := ℝ) (b j)
    simpa only [Real.norm_eq_abs, sq_abs] using hlp.integrable_norm_pow (p := 2) (by norm_num)
  have hint0 : ∫ w, ⟪b j, w⟫_ℝ ^ 2 ∂ν = 0 := by
    have hcov_int := ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral
      (IsGaussian.memLp_two_id (μ := ν)) (b j) (b j)
    rw [mean_tailGaussianMeasure b lam m, cov_tailGaussianMeasure b hlam_nn hlam_sum m,
      ProbabilityTheory.hilbertBasisDiagCLM_apply_basis b
        (memℓp_infty_tailEigenvalues hlam_nn hlam_sum m) j,
      hj0, zero_smul, inner_zero_left] at hcov_int
    rw [show (fun w : Lp ℝ 2 μ ↦ ⟪b j, w⟫_ℝ ^ 2) = fun w ↦ ⟪w - 0, b j⟫_ℝ * ⟪w - 0, b j⟫_ℝ by
      ext w; simp [sq, real_inner_comm], ← hcov_int]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq).mp hint0
  filter_upwards [hae] with w hw
  exact sq_eq_zero_iff.mp hw

private lemma finset_sum_inner_sq_le_norm_sq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (F : Finset ℕ)
    (w : Lp ℝ 2 μ) :
    ∑ j ∈ F, ⟪w, b j⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 := by
  have htsum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr w)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two, b.repr.norm_map] at htsum
  have hterm : ∀ j : ℕ, ‖b.repr w j‖ ^ (2 : ℝ) = ⟪w, b j⟫_ℝ ^ 2 := fun j ↦ by
    rw [b.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  simp_rw [hterm] at htsum
  have hsum : Summable fun j : ℕ ↦ ⟪w, b j⟫_ℝ ^ 2 := by
    have hmem := lp.memℓp (b.repr w)
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2] at hmem
    simpa only [hterm] using hmem
  rw [htsum]
  exact hsum.sum_le_tsum F fun _ _ ↦ sq_nonneg _

/-- Tail Gaussian Laplace bound (lines 705–707 of `variationalUQ.tex`): for `v ≥ 0`,
$\mathrm{E}[\exp(-v \|W\|^2)] \le (1 + 2 v \sum_{j \ge m} \lambda_j)^{-1/2}$. -/
theorem integral_exp_neg_mul_norm_sq_tailGaussian [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ w, Real.exp (-v * ‖w‖ ^ 2) ∂(tailGaussianMeasure b lam m) ≤
      (1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have : IsGaussian (tailGaussianMeasure b lam m) := isGaussian_tailGaussianMeasure b lam m
  set ν := tailGaussianMeasure b lam m
  have hmean : ν[id] = 0 := mean_tailGaussianMeasure b lam m
  have heig : ∀ j : ℕ, centeredCovarianceOperator ν (b j) = tailEigenvalues lam m j • b j :=
    fun j ↦ by
      rw [cov_tailGaussianMeasure b hlam_nn hlam_sum m]
      exact ProbabilityTheory.hilbertBasisDiagCLM_apply_basis b
        (memℓp_infty_tailEigenvalues hlam_nn hlam_sum m) j
  have hfac : ∀ j : ℕ, m ≤ j →
      ∫ w, Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2) ∂ν = (1 + 2 * v * lam j) ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    rcases eq_or_lt_of_le (hlam_nn j) with h0 | hpos
    · have htail0 : tailEigenvalues lam m j = 0 := by
        rw [tailEigenvalues_apply, ite_eq_left hj, ← h0]
      have hae := ae_inner_basis_tailGaussian_eq_zero b hlam_nn hlam_sum m j htail0
      have hcongr : (fun w : Lp ℝ 2 μ ↦ Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2)) =ᵐ[ν] fun _ ↦ 1 := by
        filter_upwards [hae] with w hw; rw [real_inner_comm, hw]; simp
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul, ← h0]; simp
    · have heig_j : centeredCovarianceOperator ν (b j) = lam j • b j := by
        simpa [tailEigenvalues_apply, hj] using heig j
      have hlaw := IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
        (b.orthonormal.1 j) hpos heig_j
      simp_rw [hmean, sub_zero] at hlaw
      let Z : Lp ℝ 2 μ → ℝ := fun w ↦ (Real.sqrt (lam j))⁻¹ * ⟪w, b j⟫_ℝ
      have hpt : ∀ w : Lp ℝ 2 μ,
          Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2) = Real.exp (-v * (lam j * (Z w) ^ 2)) := fun w ↦ by
        simp only [Z, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
        congr 1; field_simp [hpos.ne']
      simp_rw [hpt]
      rw [← integral_map hlaw.aemeasurable
        (f := fun u : ℝ ↦ Real.exp (-v * (lam j * u ^ 2)))
        (Continuous.aestronglyMeasurable (by fun_prop)), hlaw.map_eq]
      have hmgf : (∫ u : ℝ, Real.exp (-v * (lam j * u ^ 2)) ∂(gaussianReal 0 1)) =
          mgf (fun u : ℝ ↦ lam j * u ^ 2) (gaussianReal 0 1) (-v) := rfl
      rw [hmgf, TauCeti.Probability.mgf_mul_sq_gaussianReal (by nlinarith)]
      congr 1 <;> ring
  have hcutoff : ∀ N : ℕ,
      ∫ w, Real.exp (-v * ‖w‖ ^ 2) ∂ν ≤
        (1 + 2 * v * ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)) := by
    intro N
    let F : Finset ℕ := Finset.Ico m (N + m)
    have hint_lhs : Integrable (fun w : Lp ℝ 2 μ ↦ Real.exp (-v * ‖w‖ ^ 2)) ν :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [sq_nonneg ‖w‖])
    have hint_rhs :
        Integrable (fun w : Lp ℝ 2 μ ↦ ∏ j ∈ F, Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2)) ν :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun w ↦ by
        rw [← Real.exp_sum, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact Finset.sum_nonpos fun j _ ↦ by nlinarith [sq_nonneg ⟪w, b j⟫_ℝ])
    have hmono :
        ∫ w, Real.exp (-v * ‖w‖ ^ 2) ∂ν ≤
          ∫ w, (∏ j ∈ F, Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2)) ∂ν :=
      integral_mono hint_lhs hint_rhs fun w ↦ by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (by nlinarith [finset_sum_inner_sq_le_norm_sq b F w])
    have hind : iIndepFun (fun (j : F) (w : Lp ℝ 2 μ) ↦ Real.exp (-v * ⟪w, b j.1⟫_ℝ ^ 2)) ν := by
      have hbase := IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho heig b.orthonormal.2
      simp_rw [hmean, sub_zero] at hbase
      exact (hbase.precomp Subtype.val_injective).comp
        (fun _ (u : ℝ) ↦ Real.exp (-v * u ^ 2)) (fun _ ↦ by fun_prop)
    have hprod_eq :
        ∫ w, (∏ j ∈ F, Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2)) ∂ν =
          ∏ j ∈ F, (1 + 2 * v * lam j) ^ (-(1 / 2 : ℝ)) := by
      rw [show (fun w : Lp ℝ 2 μ ↦ ∏ j ∈ F, Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2)) =
          fun w ↦ ∏ j : F, Real.exp (-v * ⟪w, b j.1⟫_ℝ ^ 2) by
        ext w; exact (Finset.prod_coe_sort F fun j ↦ Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2)).symm,
        hind.integral_fun_prod_eq_prod_integral
          (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)),
        Finset.prod_coe_sort F (fun j ↦ ∫ w, Real.exp (-v * ⟪w, b j⟫_ℝ ^ 2) ∂ν)]
      exact Finset.prod_congr rfl fun j hj ↦ hfac j (Finset.mem_Ico.mp hj).1
    have hpos_fac : ∀ j ∈ F, 0 ≤ 1 + 2 * v * lam j := fun j _ ↦ by nlinarith [hlam_nn j]
    have hsum_eq : ∑ j ∈ F, (2 * v * lam j) =
        2 * v * ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j := by
      rw [← Finset.mul_sum]; congr 1
      have hsplit : Finset.range (N + m) = Finset.range m ∪ F := by
        ext j; simp only [F, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range m) F := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [F, Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      have hzero : ∑ j ∈ Finset.range m, tailEigenvalues lam m j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [tailEigenvalues_apply, ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))]
      rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
      exact (Finset.sum_congr rfl fun j hj ↦ by
        rw [tailEigenvalues_apply, ite_eq_left (Finset.mem_Ico.mp hj).1]).symm
    have hprod_ge :
        1 + 2 * v * ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j ≤
          ∏ j ∈ F, (1 + 2 * v * lam j) := by
      rw [← hsum_eq]
      exact prod_one_add_ge_one_add_sum F fun j _ ↦ mul_nonneg (by positivity) (hlam_nn j)
    have hbase_pos : 0 < 1 + 2 * v * ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j :=
        Finset.sum_nonneg fun j _ ↦ tailEigenvalues_nonneg hlam_nn m j
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) hsum_nn]
    calc ∫ w, Real.exp (-v * ‖w‖ ^ 2) ∂ν
        ≤ ∏ j ∈ F, (1 + 2 * v * lam j) ^ (-(1 / 2 : ℝ)) := hprod_eq ▸ hmono
      _ = (∏ j ∈ F, (1 + 2 * v * lam j)) ^ (-(1 / 2 : ℝ)) :=
          Real.finsetProd_rpow F _ hpos_fac _
      _ ≤ (1 + 2 * v * ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hbase_pos hprod_ge (by norm_num)
  have hsum_tail : Summable (tailEigenvalues lam m) :=
    (summable_abs_tailEigenvalues hlam_nn hlam_sum m).of_abs
  have hlim_sum :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j) atTop
        (𝓝 (∑' j : ℕ, tailEigenvalues lam m j)) :=
    hsum_tail.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat m)
  have hlim_rpow :
      Tendsto (fun N : ℕ ↦
        (1 + 2 * v * ∑ j ∈ Finset.range (N + m), tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 ((1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)))) :=
    (tendsto_const_nhds.add (hlim_sum.const_mul (2 * v))).rpow_const (Or.inl <| by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) (tsum_tailEigenvalues_nonneg hlam_nn m)])
  exact ge_of_tendsto' hlim_rpow hcutoff

/-- Combined Laplace transform bound for `varPostMeasure` (lines 704–707 of `variationalUQ.tex`):
for `v ≥ 0`,
$\int \exp(-v \|f - \hat{f}_m^{\mathrm{v}}\|^2)\, d\Psi(f \mid \boldsymbol{x}, \boldsymbol{y}) \le
(1 + 2 v (\mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j))^{-1/2}$. -/
theorem integral_exp_neg_mul_norm_sq_varPostMeasure [MeasurableSpace (Lp ℝ 2 μ)]
    [BorelSpace (Lp ℝ 2 μ)] (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ f, Real.exp (-v * ‖f - varPostMean b lam σ φ m x y‖ ^ 2)
        ∂(varPostMeasure b lam σ φ m x y) ≤
      (1 + 2 * v * ((varCovMatrix lam σ φ m x).trace +
        ∑' j : ℕ, tailEigenvalues lam m j)) ^ (-(1 / 2 : ℝ)) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have : IsGaussian (tailGaussianMeasure b lam m) := isGaussian_tailGaussianMeasure b lam m
  set C := varCovMatrix lam σ φ m x
  set S := CFC.sqrt C
  set ν := tailGaussianMeasure b lam m
  set T : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ → Lp ℝ 2 μ := fun p ↦
    varPostMean b lam σ φ m x y + headEmbedCLM b m (S.toEuclideanLin p.1) + p.2
  have hT_cont : Continuous T :=
    (continuous_const.add ((headEmbedCLM b m).continuous.comp
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.comp continuous_fst))).add continuous_snd
  rw [varPostMeasure_eq_map_stdGaussian_prod_tail b hlam_nn hlam_sum σ φ m x y,
    integral_map hT_cont.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hae_orth : ∀ᵐ w ∂ν, ∀ j : Fin m, ⟪b j.1, w⟫_ℝ = 0 :=
    ae_all_iff.mpr fun j ↦ ae_inner_basis_tailGaussian_eq_zero b hlam_nn hlam_sum m j.1
      (by rw [tailEigenvalues_apply, ite_eq_right (not_le.mpr j.2)])
  have hae_prod : ∀ᵐ p ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).prod ν),
      Real.exp (-v * ‖T p - varPostMean b lam σ φ m x y‖ ^ 2) =
        Real.exp (-v * ‖S.toEuclideanLin p.1‖ ^ 2) * Real.exp (-v * ‖p.2‖ ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_orth] with p hp
    have hsub : T p - varPostMean b lam σ φ m x y = headEmbedCLM b m (S.toEuclideanLin p.1) + p.2 :=
      by dsimp only [T]; abel
    have horth : ⟪headEmbedCLM b m (S.toEuclideanLin p.1), p.2⟫_ℝ = 0 := by
      rw [headEmbedCLM_apply, sum_inner]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, hp j, mul_zero]
    have hpyth := norm_add_sq_real (headEmbedCLM b m (S.toEuclideanLin p.1)) p.2
    rw [horth, norm_headEmbedCLM] at hpyth
    rw [hsub, hpyth, ← Real.exp_add]; congr 1; ring
  rw [integral_congr_ae hae_prod,
    integral_prod_mul (f := fun z ↦ Real.exp (-v * ‖S.toEuclideanLin z‖ ^ 2))
      (g := fun w ↦ Real.exp (-v * ‖w‖ ^ 2))]
  have htr_nn : 0 ≤ C.trace := (posSemidef_varCovMatrix lam σ φ m x).trace_nonneg
  have htsum_nn : 0 ≤ ∑' j : ℕ, tailEigenvalues lam m j := tsum_tailEigenvalues_nonneg hlam_nn m
  have h1_pos : 0 < 1 + 2 * v * C.trace := by
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) htr_nn]
  have h2_pos : 0 < 1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j := by
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) htsum_nn]
  have hcomb_pos : 0 < 1 + 2 * v * (C.trace + ∑' j : ℕ, tailEigenvalues lam m j) := by
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) (add_nonneg htr_nn htsum_nn)]
  calc (∫ z, Real.exp (-v * ‖S.toEuclideanLin z‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))) *
          (∫ w, Real.exp (-v * ‖w‖ ^ 2) ∂ν)
      ≤ (1 + 2 * v * C.trace) ^ (-(1 / 2 : ℝ)) *
          (1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul (integral_exp_neg_mul_norm_sq_sqrt_stdGaussian
            (posSemidef_varCovMatrix lam σ φ m x) hv)
          (integral_exp_neg_mul_norm_sq_tailGaussian b hlam_nn hlam_sum m hv)
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (Real.rpow_nonneg h1_pos.le _)
    _ = ((1 + 2 * v * C.trace) *
          (1 + 2 * v * ∑' j : ℕ, tailEigenvalues lam m j)) ^ (-(1 / 2 : ℝ)) :=
        (Real.mul_rpow h1_pos.le h2_pos.le).symm
    _ ≤ (1 + 2 * v * (C.trace + ∑' j : ℕ, tailEigenvalues lam m j)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hcomb_pos
          (by nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * v) htr_nn,
            mul_nonneg (by positivity : 0 ≤ 2 * v) htsum_nn]) (by norm_num)

/-- **Deterministic trace lower bound on the credible radius** (line 710 of `variationalUQ.tex`):
$\rho_n^2 \ge \frac{2}{e^2 (1 - \gamma)^{-2} - 1}(\mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j)$. -/
theorem credibleRadius_sq_ge_trace [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (2 / (Real.exp 2 / (1 - γ) ^ 2 - 1)) *
        ((varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j) ≤
      credibleRadius b lam σ φ m x y γ ^ 2 := by
  set P := varPostMeasure b lam σ φ m x y
  set c := varPostMean b lam σ φ m x y
  set ρ := credibleRadius b lam σ φ m x y γ
  set T := (varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hdenom_pos : 0 < Real.exp 2 / (1 - γ) ^ 2 - 1 := exp_two_div_one_sub_sq_sub_one_pos hγ0 hγ1
  have hT_nn : 0 ≤ T := add_nonneg (posSemidef_varCovMatrix lam σ φ m x).trace_nonneg
    (tsum_tailEigenvalues_nonneg hlam_nn m)
  have hmarkov : ∀ v : ℝ, 0 ≤ v → v * ρ ^ 2 ≤ 1 →
      1 + 2 * v * T ≤ Real.exp 2 / (1 - γ) ^ 2 := fun v hv hvρ ↦ by
    have hint : Integrable (fun f : Lp ℝ 2 μ ↦ Real.exp (-v * ‖f - c‖ ^ 2)) P :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun f ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [sq_nonneg ‖f - c‖])
    let B : Set (Lp ℝ 2 μ) := Metric.closedBall c ρ
    have h1 : Real.exp (-1) * (1 - γ) ≤ (1 + 2 * v * T) ^ (-(1 / 2 : ℝ)) := by
      have hprob : 1 - γ ≤ P.real B := by
        simpa [B, credibleBall_def] using varPostMeasure_credibleBall_ge b lam σ φ m x y hγ0
      have hmono : Real.exp (-1) * P.real B ≤ ∫ f, Real.exp (-v * ‖f - c‖ ^ 2) ∂P := by
        rw [show Real.exp (-1) * P.real B = ∫ _ in B, Real.exp (-1) ∂P by
          rw [setIntegral_const, smul_eq_mul, mul_comm]]
        refine (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P B))
          hint.integrableOn Metric.isClosed_closedBall.measurableSet fun f hf ↦ ?_).trans
          (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
        have hle : ‖f - c‖ ≤ ρ := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hf
        exact Real.exp_le_exp.mpr
          (by nlinarith [sq_le_sq' (by linarith [norm_nonneg (f - c)]) hle])
      exact (mul_le_mul_of_nonneg_left hprob (Real.exp_pos (-1)).le).trans
        (hmono.trans (integral_exp_neg_mul_norm_sq_varPostMeasure b hlam_nn hlam_sum σ φ m x y hv))
    have hbase_pos : 0 < 1 + 2 * v * T := by linarith [mul_nonneg (by positivity : 0 ≤ 2 * v) hT_nn]
    have hsq : (Real.exp (-1) * (1 - γ)) ^ 2 ≤ ((1 + 2 * v * T) ^ (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le h1mγ.le) h1 2
    have hrhs_sq : ((1 + 2 * v * T) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + 2 * v * T)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]; norm_num [Real.rpow_neg_one]
    have hlhs_sq : (Real.exp (-1) * (1 - γ)) ^ 2 = (Real.exp 2)⁻¹ * (1 - γ) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-1 : ℝ) = -2 by norm_num, Real.exp_neg]
    rw [hrhs_sq, hlhs_sq] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq hbase_pos.le
    rw [inv_mul_cancel₀ hbase_pos.ne'] at hmul
    have hdiv := mul_le_mul_of_nonneg_left hmul (div_nonneg (Real.exp_pos 2).le (sq_nonneg (1 - γ)))
    have hcancel : Real.exp 2 / (1 - γ) ^ 2 * ((Real.exp 2)⁻¹ * (1 - γ) ^ 2 * (1 + 2 * v * T)) =
        1 + 2 * v * T := by field_simp [(Real.exp_pos 2).ne', (sq_pos_of_pos h1mγ).ne']
    linarith
  rcases eq_or_lt_of_le (show 0 ≤ ρ from credibleRadius_nonneg b lam σ φ m x y γ) with hρ0 | hρ_pos
  · have hT0 : T = 0 := by
      by_contra hT_ne
      have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT_ne)
      let v : ℝ := (Real.exp 2 / (1 - γ) ^ 2) / T
      have hbd := hmarkov v (div_nonneg (div_nonneg (Real.exp_pos 2).le (sq_nonneg _)) hT_pos.le)
        (by rw [← hρ0]; norm_num)
      have hvT : 2 * v * T = 2 * (Real.exp 2 / (1 - γ) ^ 2) := by
        dsimp only [v]; field_simp [hT_pos.ne']
      linarith [div_pos (Real.exp_pos 2) (sq_pos_of_pos h1mγ)]
    rw [hT0, mul_zero]; exact sq_nonneg _
  · have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    have hbd := hmarkov (ρ ^ 2)⁻¹ (inv_nonneg.mpr hρ2_pos.le) (by rw [inv_mul_cancel₀ hρ2_pos.ne'])
    have hmul := mul_le_mul_of_nonneg_right (show 2 * (ρ ^ 2)⁻¹ * T ≤
      Real.exp 2 / (1 - γ) ^ 2 - 1 by linarith) hρ2_pos.le
    have hsimp : 2 * (ρ ^ 2)⁻¹ * T * ρ ^ 2 = 2 * T := by
      rw [mul_assoc, mul_comm T, ← mul_assoc, mul_assoc 2, inv_mul_cancel₀ hρ2_pos.ne', mul_one]
    rw [hsimp] at hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]; linarith

/-- Explicit Vivarelli lower-bound constant for $\rho_n^2 / V_n$ (lines 710–712 of
`variationalUQ.tex`). -/
noncomputable def credibleRadiusLowerConst (σ Cφ γ : ℝ) : ℝ :=
  (2 / (Real.exp 2 / (1 - γ) ^ 2 - 1)) * min (min (Cφ⁻¹ ^ 2) 1 * σ ^ 2) 1

/-- Definitional unfolding lemma for `credibleRadiusLowerConst`. -/
lemma credibleRadiusLowerConst_def (σ Cφ γ : ℝ) :
    credibleRadiusLowerConst σ Cφ γ =
      (2 / (Real.exp 2 / (1 - γ) ^ 2 - 1)) * min (min (Cφ⁻¹ ^ 2) 1 * σ ^ 2) 1 := by rfl

/-- Positivity of `credibleRadiusLowerConst` for `σ > 0`, `Cφ > 0`, and `0 < γ < 1`. -/
lemma credibleRadiusLowerConst_pos {σ Cφ γ : ℝ} (hσ : 0 < σ) (hCφ : 0 < Cφ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < credibleRadiusLowerConst σ Cφ γ := by
  rw [credibleRadiusLowerConst_def]
  exact mul_pos (div_pos two_pos (exp_two_div_one_sub_sq_sub_one_pos hγ0 hγ1))
    (lt_min (mul_pos (lt_min (by positivity) zero_lt_one) (sq_pos_of_pos hσ)) zero_lt_one)

/-- **Deterministic Vivarelli lower bound on the credible radius** (line 712 of
`variationalUQ.tex`): for every `x` and `y` with `1 ≤ n`,
$\frac{2}{e^2 (1 - \gamma)^{-2} - 1} \min(\min(C_\varphi^{-2}, 1) \sigma^2, 1) V_n \le \rho_n^2$. -/
theorem credibleRadius_sq_ge_spreadTerm [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) {σ : ℝ} (hσ : 0 < σ) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (2 / (Real.exp 2 / (1 - γ) ^ 2 - 1)) * min (min (Cφ⁻¹ ^ 2) 1 * σ ^ 2) 1 *
        spreadTerm lam σ n m ≤
      credibleRadius b lam σ φ m x y γ ^ 2 := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hdenom_pos := exp_two_div_one_sub_sq_sub_one_pos hγ0 hγ1
  have hviv_eq : min (Cφ⁻¹ ^ 2) 1 * σ ^ 2 = σ ^ 2 / max 1 (Cφ ^ 2) := by
    rcases le_total 1 (Cφ ^ 2) with hge | hle
    · have hinv : Cφ⁻¹ ^ 2 ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ hge
      rw [min_eq_left hinv, max_eq_right hge, inv_pow, div_eq_inv_mul]
    · have hinv : 1 ≤ Cφ⁻¹ ^ 2 := by rw [inv_pow]; exact (one_le_inv₀ (sq_pos_of_pos hCφ)).mpr hle
      rw [min_eq_right hinv, max_eq_left hle, one_mul, div_one]
  set c := min (min (Cφ⁻¹ ^ 2) 1 * σ ^ 2) 1
  have hhead_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ nuWeight_nonneg hlam_nn σ n j)
  have hspread_le : c * spreadTerm lam σ n m ≤
      (varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j := by
    rw [spreadTerm_def, mul_add]
    refine add_le_add ?_
      ((mul_le_mul_of_nonneg_right (min_le_right _ _)
        (tsum_tailEigenvalues_nonneg hlam_nn m)).trans (by rw [one_mul]))
    calc c * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j)
        ≤ (σ ^ 2 / max 1 (Cφ ^ 2)) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, nuWeight lam σ n j) := by
          rw [← hviv_eq]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hhead_nn
      _ ≤ (varCovMatrix lam σ φ m x).trace :=
          trace_varCovMatrix_ge_vivarelli hlam_nn hσ hφ_bdd hn_pos m x
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hspread_le (div_nonneg zero_le_two hdenom_pos.le)).trans
    (credibleRadius_sq_ge_trace b hlam_nn hlam_sum σ φ m x y hγ0 hγ1)

end LaplaceAndLowerBound

section TheoremRadius

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Explicit two-sided constant $C(\sigma, C_\varphi, \gamma)$ for Theorem `t:radius`,
independent of the true regression function $f_0$, the eigenvalues $\lambda$, and the inducing
dimension $m_n$. -/
noncomputable def credibleRadiusConst (σ Cφ γ : ℝ) : ℝ :=
  max (credibleRadiusUpperConst σ γ) (credibleRadiusLowerConst σ Cφ γ)⁻¹

/-- Definitional unfolding lemma for `credibleRadiusConst`. -/
lemma credibleRadiusConst_def (σ Cφ γ : ℝ) :
    credibleRadiusConst σ Cφ γ =
      max (credibleRadiusUpperConst σ γ) (credibleRadiusLowerConst σ Cφ γ)⁻¹ := by rfl

/-- Positivity of `credibleRadiusConst` for `γ > 0`. -/
lemma credibleRadiusConst_pos (σ Cφ : ℝ) {γ : ℝ} (hγ0 : 0 < γ) :
    0 < credibleRadiusConst σ Cφ γ :=
  lt_of_lt_of_le (credibleRadiusUpperConst_pos σ hγ0) (le_max_left _ _)

private lemma obsMeasure_goodGramEvent_tendsto [IsProbabilityMeasure μ]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    (σ : ℝ) {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {f₀ : X → ℝ} (hf₀ : Measurable f₀) :
    Tendsto (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω : (Fin n → X) × (Fin n → ℝ) | ω.1 ∉ gramBadEvent φ (m n) n (4 * Cφ ^ 4)})
      atTop (𝓝 1) := by
  let C : ℝ := 4 * Cφ ^ 4
  have hC_pos : 0 < C := by positivity
  have hlower_lim : Tendsto (fun n : ℕ ↦ 1 - 2 * ((m n : ℝ) ^ 2 * Real.log n / n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hm_tendsto.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hge3
    have hn_ge1 : 1 ≤ n := by omega
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge3
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    let Ω : Set (Fin n → X) := gramBadEvent φ (m n) n C
    have hΩ_meas : MeasurableSet Ω := measurableSet_gramBadEvent hφ_meas (m n) n C
    have hG_meas : MeasurableSet {ω : (Fin n → X) × (Fin n → ℝ) | ω.1 ∉ Ω} :=
      hΩ_meas.compl.preimage measurable_fst
    have hobs_eq : (obsMeasure μ σ f₀ n).real {ω | ω.1 ∉ Ω} = (designMeasure μ n).real Ωᶜ := by
      rw [obsMeasure_def, Measure.real_def, Measure.map_apply (measurable_obsMap hf₀ n) hG_meas]
      have hpre : obsMap f₀ ⁻¹' {ω | ω.1 ∉ Ω} = Ωᶜ ×ˢ Set.univ := by
        ext ⟨x, ε⟩; simp [obsMap_apply]
      rw [hpre, dataMeasure_def, Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]
    rw [hobs_eq, probReal_compl_eq_one_sub hΩ_meas]
    have hPΩ := designMeasure_gramBadEvent_le b hCφ hφ_meas hφ_ae hφ_bdd (m n) hn_ge1 hC_pos.le
    have hexp : -(C / (2 * Cφ ^ 4)) = -2 := by simp [C]; field_simp [hCφ.ne']; ring
    rw [hexp, Real.rpow_neg hn_rpos.le, Real.rpow_two] at hPΩ
    have hle_rate : (m n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ ≤ (m n : ℝ) ^ 2 * Real.log n / n := by
      have hinv : ((n : ℝ) ^ 2)⁻¹ ≤ Real.log (n : ℝ) / (n : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hn_rpos) hn_rpos]; nlinarith
      calc (m n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹
          ≤ (m n : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = (m n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by ring
    linarith
  · filter_upwards with n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    simp

/-- High-probability upper-bound event for the squared credible radius (for $n$-dependent
eigenvalues $\lambda_{n,j}$ and any measurable $f_0 : \mathcal{X} \to \mathbb{R}$). -/
theorem theorem_radius_upper_event_tendsto [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_sum : ∀ n, Summable (lam n))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ)
    {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {f₀ : X → ℝ} (hf₀ : Measurable f₀) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
          credibleRadiusUpperConst σ γ * spreadTerm (lam n) σ n (m n)})
      atTop (𝓝 1) := by
  let C : ℝ := 4 * Cφ ^ 4
  have hC_pos : 0 < C := by positivity
  have hev_small : ∀ᶠ n : ℕ in atTop, C * ((m n : ℝ) ^ 2 * Real.log n / n) ≤ 1 / 4 := by
    have hlim : Tendsto (fun n : ℕ ↦ C * ((m n : ℝ) ^ 2 * Real.log n / n)) atTop (𝓝 0) := by
      simpa using hm_tendsto.const_mul C
    exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (obsMeasure_goodGramEvent_tendsto b hCφ hφ_meas hφ_ae hφ_bdd σ hm_tendsto hf₀)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_small, eventually_ge_atTop 1] with n hsmall hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hm_small : (m n : ℝ) * Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      have hsq : ((m n : ℝ) * Real.sqrt (C * Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hC_pos.le hlog_nn) hn_rpos.le),
          show (m n : ℝ) ^ 2 * (C * Real.log (n : ℝ) / (n : ℝ)) =
            C * ((m n : ℝ) ^ 2 * Real.log (n : ℝ) / (n : ℝ)) by ring]
        linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m n))
        (Real.sqrt_nonneg (C * Real.log (n : ℝ) / (n : ℝ)))]
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    exact measureReal_mono fun ω hω ↦
      credibleRadius_sq_le_of_not_mem_gramBadEvent b (hlam_nn n) (hlam_sum n) hσ φ hn_pos
        (m n) hω hm_small ω.2 hγ0
  · filter_upwards with n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    simp

/-- **Theorem `t:radius` (explicit constant, $n$-dependent eigenvalues)**: with the explicit
constant `C = credibleRadiusConst σ Cφ γ` (independent of `f₀`),
$C^{-1} V_n \le \rho_n^2 \le C V_n$ holds with $\mathrm{P}_0$-probability tending to $1$ for
every measurable $f_0 : \mathcal{X} \to \mathbb{R}$. -/
theorem theorem_radius_general_with_const [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_sum : ∀ n, Summable (lam n))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0))
    {f₀ : X → ℝ} (hf₀ : Measurable f₀) :
    Tendsto
      (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
        {ω | (credibleRadiusConst σ Cφ γ)⁻¹ * spreadTerm (lam n) σ n (m n) ≤
            credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ∧
          credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
            credibleRadiusConst σ Cφ γ * spreadTerm (lam n) σ n (m n)})
      atTop (𝓝 1) := by
  set C := credibleRadiusConst σ Cφ γ
  have hc_low_pos := credibleRadiusLowerConst_pos hσ hCφ hγ0 hγ1
  have hC_inv_le : C⁻¹ ≤ credibleRadiusLowerConst σ Cφ γ := by
    rw [show C = max (credibleRadiusUpperConst σ γ) (credibleRadiusLowerConst σ Cφ γ)⁻¹ from rfl]
    calc (max (credibleRadiusUpperConst σ γ) (credibleRadiusLowerConst σ Cφ γ)⁻¹)⁻¹
        ≤ ((credibleRadiusLowerConst σ Cφ γ)⁻¹)⁻¹ :=
          inv_anti₀ (inv_pos.mpr hc_low_pos) (le_max_right _ _)
      _ = credibleRadiusLowerConst σ Cφ γ := inv_inv _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (theorem_radius_upper_event_tendsto b hCφ hφ_meas hφ_ae hφ_bdd hlam_nn hlam_sum hσ hγ0
      hm_tendsto hf₀)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    refine measureReal_mono fun ω hω ↦ ?_
    have hV_nn : 0 ≤ spreadTerm (lam n) σ n (m n) := spreadTerm_nonneg (hlam_nn n) σ n (m n)
    exact ⟨(mul_le_mul_of_nonneg_right hC_inv_le hV_nn).trans
      (credibleRadius_sq_ge_spreadTerm b (hlam_nn n) (hlam_sum n) hσ hCφ hφ_bdd hn1 (m n)
        ω.1 ω.2 hγ0 hγ1),
      hω.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hV_nn)⟩
  · filter_upwards with n
    have : IsProbabilityMeasure (obsMeasure μ σ f₀ n) := isProbabilityMeasure_obsMeasure μ σ hf₀ n
    simp

/-- **Theorem `t:radius` ($n$-dependent eigenvalues)**: if $m_n^2 n^{-1} \log n \to 0$, then
there exists $C > 0$ (independent of $f_0$) such that $C^{-1} V_n \le \rho_n^2 \le C V_n$ with
$\mathrm{P}_0$-probability tending to $1$ for any measurable $f_0 : \mathcal{X} \to \mathbb{R}$. -/
theorem theorem_radius_general [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {lam : ℕ → ℕ → ℝ} (hlam_nn : ∀ n j, 0 ≤ lam n j)
    (hlam_sum : ∀ n, Summable (lam n))
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0)) :
    ∃ C > 0, ∀ (f₀ : X → ℝ), Measurable f₀ →
      Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
          {ω | C⁻¹ * spreadTerm (lam n) σ n (m n) ≤
              credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ∧
            credibleRadius b (lam n) σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
              C * spreadTerm (lam n) σ n (m n)})
        atTop (𝓝 1) :=
  ⟨credibleRadiusConst σ Cφ γ, credibleRadiusConst_pos σ Cφ hγ0, fun _ hf₀ ↦
    theorem_radius_general_with_const b hCφ hφ_meas hφ_ae hφ_bdd hlam_nn hlam_sum hσ hγ0 hγ1
      hm_tendsto hf₀⟩

/-- **Credible ball radius asymptotics (`t:radius`, fixed eigenvalues)**: if
$m_n^2 n^{-1} \log n \to 0$, then there exists $C > 0$ such that the $(1 - \gamma)$-credible ball
$C_\gamma$ defined in eq. `def:credible` has radius satisfying $C^{-1} V_n \le \rho_n^2 \le C V_n$
with $\mathrm{P}_0$-probability tending to $1$ for any measurable $f_0 : \mathcal{X} \to
\mathbb{R}$. -/
theorem theorem_radius [IsProbabilityMeasure μ]
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hCφ : 0 < Cφ) (hφ_meas : ∀ j, Measurable (φ j))
    (hφ_ae : ∀ j, (b j : X → ℝ) =ᵐ[μ] φ j) (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ)
    {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam)
    {σ : ℝ} (hσ : 0 < σ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ → ℕ}
    (hm_tendsto : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * Real.log n / n) atTop (𝓝 0)) :
    ∃ C > 0, ∀ (f₀ : X → ℝ), Measurable f₀ →
      Tendsto
        (fun n : ℕ ↦ (obsMeasure μ σ f₀ n).real
          {ω | C⁻¹ * spreadTerm lam σ n (m n) ≤
              credibleRadius b lam σ φ (m n) ω.1 ω.2 γ ^ 2 ∧
            credibleRadius b lam σ φ (m n) ω.1 ω.2 γ ^ 2 ≤
              C * spreadTerm lam σ n (m n)})
        atTop (𝓝 1) :=
  theorem_radius_general b hCφ hφ_meas hφ_ae hφ_bdd (fun _ ↦ hlam_nn) (fun _ ↦ hlam_sum)
    hσ hγ0 hγ1 hm_tendsto

end TheoremRadius

end Papers.arxiv_2212_11031
