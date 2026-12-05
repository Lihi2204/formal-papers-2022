module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nafy Ngom, Aladji Babacar Niang, Soumaila
   Dembele, Gane Samb Lo, "Elements of Randoms Analysis about the Gamma Generalized Hyperbolic
   Distribution Levy Stochastic Process", arXiv:2212.06268 (v1), https://arxiv.org/abs/2212.06268.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2212_06268.Empirical
public import Papers.arxiv_2212_06268.Variation
public import TauCeti.Probability.BrownianMotion.QuadraticVariation

import Mathlib.Probability.Moments.Variance

/-!
# Quadratic Variation, Brownian Dichotomy, and Finite-Dimensional Convergence Bridges

This module formalizes Section 3 and completes the cross-section Brownian comparison and Section 4
finite-dimensional weak convergence bridges of Nafy Ngom, Aladji Babacar Niang, Soumaila Dembelé,
and Gane Samb Lo, *Elements of Random Analysis about the Gamma Generalized Hyperbolic Distribution
Lévy Stochastic Process* (`arXiv:2212.06268v1`), under standard Lean axioms.

1. **Quadratic variation of `gamma-gh` Lévy processes**: exact centered (`μ = 0`) expectation,
   variance, vanishing-mesh variance limit `3 * a * σ ^ 4 * T / b ^ 2`, Huygens' mean-square
   identity, strict positive lower bound `3 * a * σ ^ 4 * T / b ^ 2 < E[(V_Q(T, π) - c)^2]`,
   exact arbitrary-drift (`μ : ℝ`) $L^2$ centering error and mean-square limit, and the
   non-convergence of `partitionQuadVar` in $L^2$ (both mean-square integral and `eLpNorm · 2 P`)
   to any real constant `c` along any vanishing-mesh sequence.
2. **Comparison with standard Brownian motion**: $L^2$ and in-probability convergence of Brownian
   `partitionQuadVar` to the constant `T`, subsequence extraction along dyadic partitions proving
   that any `IsBrownianReal` process (and `stdBrownianProcess` in particular) almost surely lacks
   both `HasAsymptoticBoundedVariation` and `BoundedVariationOn` on `[0, T]` (`P(V_T < ∞) = 0`),
   and the joint `gammaGH_vs_brownian_dichotomy` theorem.
3. **Direct finite-dimensional weak convergence bridges and joint benchmark**: identification of
   the `cumSumVec` pushforward of product increment laws with the finite-dimensional marginal law
   of any `IsGammaGHLevyProcess` and of `stdBrownianProcess`, direct weak convergence of
   `empiricalFDDProbMeasure` and `empiricalBrownianFDDProbMeasure` to those process marginals, and
   the concrete joint benchmark `gammaGH_main_results_benchmark` at
   `a = 1, b = 1, μ = 1, σ = 1 / 2, T = 1`.

## Main declarations

* `IsGammaGHLevyProcess.measurable_partitionQuadVar`,
  `IsGammaGHLevyProcess.memLp_sq_partition_step`, `IsGammaGHLevyProcess.memLp_partitionQuadVar_two`,
  `IsGammaGHLevyProcess.integral_partitionQuadVar_zero`,
  `IsGammaGHLevyProcess.variance_partitionQuadVar_zero`,
  `IsGammaGHLevyProcess.tendsto_variance_partitionQuadVar_zero`,
  `IsGammaGHLevyProcess.integral_sq_partitionQuadVar_sub_const_zero`,
  `IsGammaGHLevyProcess.three_mul_lt_integral_sq_partitionQuadVar_sub_const_zero`,
  `IsGammaGHLevyProcess.three_mul_le_integral_sq_partitionQuadVar_sub_const_zero`.
* `partitionQuadVar_sub_centeredProcess_eq`,
  `IsGammaGHLevyProcess.integral_sq_partitionQuadVar_sub_centered`,
  `IsGammaGHLevyProcess.tendsto_integral_sq_partitionQuadVar_sub_centered`,
  `IsGammaGHLevyProcess.tendsto_eLpNorm_two_partitionQuadVar_sub_centered`,
  `IsGammaGHLevyProcess.tendsto_integral_sq_partitionQuadVar_sub_const`,
  `IsGammaGHLevyProcess.tendsto_eLpNorm_two_partitionQuadVar_sub_const`,
  `IsGammaGHLevyProcess.not_tendsto_L2_const_partitionQuadVar`,
  `IsGammaGHLevyProcess.not_tendsto_eLpNorm_two_const_partitionQuadVar`,
  `IsGammaGHLevyProcess.not_tendsto_L2_const_partitionQuadVar_of_vanishing`,
  `IsGammaGHLevyProcess.not_tendsto_eLpNorm_two_const_partitionQuadVar_of_vanishing`.
* `partitionQuadVar_toNNReal_eq_quadraticSum`, `tendsto_L2_partitionQuadVar_of_isPreBrownianReal`,
  `tendsto_eLpNorm_two_partitionQuadVar_of_isPreBrownianReal`,
  `tendstoInMeasure_partitionQuadVar_of_isPreBrownianReal`,
  `tendsto_L2_partitionQuadVar_stdBrownianProcess`,
  `tendstoInMeasure_partitionQuadVar_stdBrownianProcess`,
  `ae_not_hasAsymptoticBoundedVariation_of_isBrownianReal`,
  `ae_not_boundedVariationOn_of_isBrownianReal`,
  `measure_totalVariationSup_lt_top_eq_zero_of_isBrownianReal`,
  `ae_not_hasAsymptoticBoundedVariation_stdBrownianProcess`,
  `ae_not_boundedVariationOn_stdBrownianProcess`,
  `measure_totalVariationSup_lt_top_stdBrownianProcess_eq_zero`, `gammaGH_vs_brownian_dichotomy`.
* `HasLevyMarginalLaws.map_cumSumVec_pi_eq_map_fdd`,
  `IsGammaGHLevyProcess.map_cumSumVec_pi_eq_map_fdd`,
  `IsGammaGHLevyProcess.tendsto_empiricalFDDProbMeasure`,
  `tendsto_empiricalFDDProbMeasure_to_canonicalGammaGHProcess`,
  `map_cumSumVec_pi_gaussianReal_eq_map_stdBrownianProcess`,
  `tendsto_empiricalBrownianFDDProbMeasure_to_stdBrownianProcess`, `gammaGH_main_results_benchmark`.

## Source correspondence

* `2022_12_10_gmma-ghd-levy_stocchastic_process_NafyNiangSouma.tex`:
  * Section 3 (`\label{nafy_02}`, lines 724–812): centered moments, variance, vanishing-mesh
    variance limit, Huygens' identity, arbitrary-drift reduction, and $L^2$ non-convergence.
  * Section 2 (lines 427–434) and Section 3 (line 813): comparison with Brownian motion (`V_Q → T`,
    asymptotic bounded variation, and `P(V_T < ∞) = 0`).
  * Section 4 (lines 853–867): direct finite-dimensional weak convergence to the `gamma-gh` Lévy
    process and to standard Brownian motion.

## Formalization Notes

None for Section 3.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2212_06268

/-! ### 1. Local probability, $L^2$-norm, and partition step-sum helpers -/

private theorem hasLaw_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν : Measure ℝ} {p : ℝ≥0∞} (hlaw : HasLaw X ν P) {f : ℝ → ℝ} (hf : Measurable f)
    (hLp : MemLp f p ν) : MemLp (fun ω ↦ f (X ω)) p P :=
  (memLp_map_measure_iff hf.aestronglyMeasurable hlaw.aemeasurable).mp (hlaw.map_eq.symm ▸ hLp)

private theorem hasLaw_integral_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {ν : Measure ℝ} (hlaw : HasLaw X ν P) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = ∫ x, f x ∂ν := by
  have hm := integral_map hlaw.aemeasurable hf.aestronglyMeasurable
  rw [hlaw.map_eq] at hm; exact hm.symm

private theorem hasLaw_variance_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {ν : Measure ℝ} (hlaw : HasLaw X ν P) {f : ℝ → ℝ}
    (hf : Measurable f) (hLp : MemLp f 2 ν) : Var[fun ω ↦ f (X ω); P] = Var[f; ν] := by
  let := hlaw.isProbabilityMeasure_iff.mp (inferInstance : IsProbabilityMeasure P)
  rw [variance_eq_sub (hasLaw_memLp hlaw hf hLp), variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [hasLaw_integral_comp hlaw (hf.pow_const 2), hasLaw_integral_comp hlaw hf]

private theorem memLp_sq_gammaGHMeasure (a β μ σ : ℝ) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gammaGHMeasure a β μ σ) := by
  have h4 := (memLp_id_gammaGHMeasure_four a β μ σ).integrable_norm_pow (by norm_num)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr (h4.congr (ae_of_all _ fun x ↦ ?_))
  dsimp only [id_eq]; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]

private theorem huygens_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = Var[X; P] + (c - ∫ ω, X ω ∂P) ^ 2 := by
  have hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  have hX1 : Integrable X P := hX.integrable one_le_two
  have hexp : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ ((X ω) ^ 2 - 2 * c * X ω) + c ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add (f := fun ω ↦ (X ω) ^ 2 - 2 * c * X ω) (g := fun _ ↦ c ^ 2)
      (hX2.sub (hX1.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub (f := fun ω ↦ (X ω) ^ 2) (g := fun ω ↦ 2 * c * X ω) hX2 (hX1.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul, variance_eq_sub hX]
  simp only [Pi.pow_apply]; ring

private theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← one_div, ← Real.sqrt_eq_rpow]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem tendsto_eLpNorm_two_of_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {L : ℝ} (hf : ∀ k, MemLp (f k) 2 P)
    (hlim : Tendsto (fun k ↦ ∫ ω, (f k ω) ^ 2 ∂P) atTop (𝓝 L)) :
    Tendsto (fun k ↦ eLpNorm (f k) 2 P) atTop (𝓝 (ENNReal.ofReal (Real.sqrt L))) := by
  have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt x)) :=
    ENNReal.continuous_ofReal.comp Real.continuous_sqrt
  exact (hcont.tendsto L).comp hlim |>.congr fun k ↦
    (eLpNorm_two_eq_ofReal_sqrt_integral_sq (hf k)).symm

private theorem tendsto_integral_sq_add_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B R : ℕ → Ω → ℝ} {L : ℝ}
    (hB : ∀ k, MemLp (B k) 2 P) (hR : ∀ k, MemLp (R k) 2 P)
    (hB_lim : Tendsto (fun k ↦ ∫ ω, (B k ω) ^ 2 ∂P) atTop (𝓝 L))
    (hR_lim : Tendsto (fun k ↦ ∫ ω, (R k ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, (B k ω + R k ω) ^ 2 ∂P) atTop (𝓝 L) := by
  suffices hdiff : Tendsto (fun k ↦ ∫ ω, ((B k ω + R k ω) ^ 2 - (B k ω) ^ 2) ∂P) atTop (𝓝 0) by
    have hsum := hB_lim.add hdiff
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    rw [← integral_add (f := fun ω ↦ (B k ω) ^ 2) (g := fun ω ↦ (B k ω + R k ω) ^ 2 - (B k ω) ^ 2)
      (hB k).integrable_sq (((hB k).add (hR k)).integrable_sq.sub (hB k).integrable_sq)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max L 0 + 1
  have hM : 0 < M := by positivity
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (mul_pos two_pos hM)
  have hevB : ∀ᶠ k in atTop, ∫ ω, (B k ω) ^ 2 ∂P < M :=
    (tendsto_order.mp hB_lim).2 M (by dsimp only [M]; linarith [le_max_left L 0])
  have hlimR' : Tendsto (fun k ↦ (1 + η⁻¹) * ∫ ω, (R k ω) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using hR_lim.const_mul (1 + η⁻¹)
  have hevR : ∀ᶠ k in atTop, (1 + η⁻¹) * ∫ ω, (R k ω) ^ 2 ∂P < ε / 2 :=
    (tendsto_order.mp hlimR').2 (ε / 2) (half_pos hε)
  filter_upwards [hevB, hevR] with k hkB hkR
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  have hint_diff : Integrable (fun ω ↦ (B k ω + R k ω) ^ 2 - (B k ω) ^ 2) P :=
    ((hB k).add (hR k)).integrable_sq.sub (hB k).integrable_sq
  have hint_maj : Integrable (fun ω ↦ η * (B k ω) ^ 2 + (1 + η⁻¹) * (R k ω) ^ 2) P :=
    ((hB k).integrable_sq.const_mul η).add ((hR k).integrable_sq.const_mul (1 + η⁻¹))
  have hpt : ∀ ω, ‖(B k ω + R k ω) ^ 2 - (B k ω) ^ 2‖ ≤
      η * (B k ω) ^ 2 + (1 + η⁻¹) * (R k ω) ^ 2 := fun ω ↦ by
    rw [Real.norm_eq_abs]
    set x := B k ω; set y := R k ω
    have h1 : η * (2 * x * y) ≤ η ^ 2 * x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (η * x - y)]
    have h2 : η * (-(2 * x * y)) ≤ η ^ 2 * x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (η * x + y)]
    have hxy : |2 * x * y| ≤ η * x ^ 2 + η⁻¹ * y ^ 2 := by
      have hdiv : (η ^ 2 * x ^ 2 + y ^ 2) / η = η * x ^ 2 + η⁻¹ * y ^ 2 := by field_simp [hη.ne']
      exact abs_le.mpr ⟨by linarith [(le_div_iff₀' hη).mpr h2],
        by linarith [(le_div_iff₀' hη).mpr h1]⟩
    rw [show (x + y) ^ 2 - x ^ 2 = 2 * x * y + y ^ 2 by ring]
    linarith [abs_add_le (2 * x * y) (y ^ 2), abs_of_nonneg (sq_nonneg y)]
  calc ‖∫ ω, ((B k ω + R k ω) ^ 2 - (B k ω) ^ 2) ∂P‖
      ≤ ∫ ω, ‖(B k ω + R k ω) ^ 2 - (B k ω) ^ 2‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (η * (B k ω) ^ 2 + (1 + η⁻¹) * (R k ω) ^ 2) ∂P :=
        integral_mono hint_diff.norm hint_maj hpt
    _ = η * (∫ ω, (B k ω) ^ 2 ∂P) + (1 + η⁻¹) * (∫ ω, (R k ω) ^ 2 ∂P) := by
        rw [integral_add ((hB k).integrable_sq.const_mul η)
          ((hR k).integrable_sq.const_mul (1 + η⁻¹)), integral_const_mul, integral_const_mul]
    _ < η * M + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hkB hη) hkR
    _ = ε := by dsimp only [η]; field_simp [hM.ne']; ring

private theorem sum_step_sq_pos {T : ℝ} (π : IntervalPartition T) :
    0 < ∑ j : Fin π.len, (π.step j) ^ 2 := by
  let j₀ : Fin π.len := ⟨0, π.len_pos⟩
  exact (sq_pos_of_pos (π.step_pos j₀)).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (π.step j)) (Finset.mem_univ j₀))

private theorem sum_step_pow_three_le_mesh_sq_mul {T : ℝ} (π : IntervalPartition T) :
    ∑ j : Fin π.len, (π.step j) ^ 3 ≤ π.mesh ^ 2 * T := by
  calc ∑ j : Fin π.len, (π.step j) ^ 3
      = ∑ j : Fin π.len, π.step j * (π.step j) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ j : Fin π.len, π.mesh * (π.step j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (π.step_le_mesh j) (sq_nonneg (π.step j))
    _ = π.mesh * ∑ j : Fin π.len, (π.step j) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ π.mesh * (π.mesh * T) :=
        mul_le_mul_of_nonneg_left π.sum_step_sq_le_mesh_mul π.mesh_nonneg
    _ = π.mesh ^ 2 * T := by ring

private theorem tendsto_sum_step_sq_zero {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ j : Fin (π k).len, ((π k).step j) ^ 2) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hmesh.mul_const T)
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg ((π k).step j))
    (fun k ↦ (π k).sum_step_sq_le_mesh_mul)

private theorem tendsto_sum_step_pow_three_zero {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ j : Fin (π k).len, ((π k).step j) ^ 3) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hmesh.pow 2).mul_const T)
    (fun k ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg ((π k).step_nonneg j) 3)
    (fun k ↦ sum_step_pow_three_le_mesh_sq_mul (π k))

/-! ### 2. Section 3: Centered moments, variance, Huygens bound, and $L^2$ non-convergence -/

/-- Exact algebraic decomposition relating `partitionQuadVar` of `Y` to `partitionQuadVar` of
`centeredProcess Y μ` along any `π : IntervalPartition T`. -/
theorem partitionQuadVar_sub_centeredProcess_eq {Ω : Type*} (Y : ℝ → Ω → ℝ) (μ : ℝ)
    {T : ℝ} (π : IntervalPartition T) (ω : Ω) :
    partitionQuadVar (fun t ↦ Y t ω) π -
        partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) π =
      (∑ j : Fin π.len, 2 * μ * π.step j *
          (centeredProcess Y μ (π.pts j.succ) ω -
            centeredProcess Y μ (π.pts j.castSucc) ω)) +
        μ ^ 2 * ∑ j : Fin π.len, (π.step j) ^ 2 := by
  rw [partitionQuadVar_def, partitionQuadVar_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [centeredProcess_apply, π.step_def j]
  ring

namespace IsGammaGHLevyProcess

section CenteredMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ}

/-- Measurability of `ω ↦ partitionQuadVar (fun t ↦ Y t ω) π` for any `π : IntervalPartition T`. -/
theorem measurable_partitionQuadVar (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    Measurable (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π) := by
  simp_rw [partitionQuadVar_def]
  exact Finset.measurable_sum _ fun j _ ↦
    ((hY.measurable_eval (π.pts_nonneg j.succ)).sub
      (hY.measurable_eval (π.pts_nonneg j.castSucc))).pow_const 2

/-- Every squared partition increment of `Y` belongs to `L^2(P)` for arbitrary drift `μ : ℝ`. -/
theorem memLp_sq_partition_step (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) (j : Fin π.len) :
    MemLp (fun ω ↦ (Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) ^ 2) 2 P :=
  hasLaw_memLp (hY.hasLaw_partition_step π j) (measurable_id.pow_const 2)
    (memLp_sq_gammaGHMeasure (a * π.step j) b (μ * π.step j) σ)

/-- For any `IsGammaGHLevyProcess P Y a b μ σ` and any `π : IntervalPartition T`,
`ω ↦ partitionQuadVar (fun t ↦ Y t ω) π` belongs to `L^2(P)`. -/
theorem memLp_partitionQuadVar_two (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    MemLp (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π) 2 P := by
  rw [show (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π) =
      ∑ j : Fin π.len, fun ω ↦ (Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) ^ 2 by
    ext ω; simp [partitionQuadVar_def]]
  exact memLp_finsetSum' _ fun j _ ↦ hY.memLp_sq_partition_step π j

/-- Integrability of `partitionQuadVar` under `P` for any `IsGammaGHLevyProcess`. -/
theorem integrable_partitionQuadVar (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ}
    (π : IntervalPartition T) :
    Integrable (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π) P :=
  let := hY.isProbabilityMeasure
  (hY.memLp_partitionQuadVar_two π).integrable one_le_two

/-- Second moment of each partition increment of a centered `gamma-gh(a, b, 0, 0, σ)` Lévy
process. -/
theorem integral_sq_step_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) (j : Fin π.len) :
    ∫ ω, (Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) ^ 2 ∂P =
      σ ^ 2 * (a * π.step j / b) := by
  have hlaw := hY.hasLaw_partition_step π j; rw [zero_mul] at hlaw
  rw [hasLaw_integral_comp hlaw (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
    integral_sq_gammaGHMeasure_zero (mul_pos hY.a_pos (π.step_pos j)) hY.b_pos hY.sigma_pos]

/-- Fourth moment of each partition increment of a centered `gamma-gh(a, b, 0, 0, σ)` Lévy
process. -/
theorem integral_pow_four_step_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) (j : Fin π.len) :
    ∫ ω, (Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) ^ 4 ∂P =
      3 * σ ^ 4 * ((a * π.step j) ^ 2 / b ^ 2) + 3 * σ ^ 4 * (a * π.step j / b ^ 2) := by
  have hlaw := hY.hasLaw_partition_step π j; rw [zero_mul] at hlaw
  rw [hasLaw_integral_comp hlaw (f := fun x : ℝ ↦ x ^ 4) (by fun_prop),
    integral_pow_four_gammaGHMeasure_zero (mul_pos hY.a_pos (π.step_pos j)) hY.b_pos hY.sigma_pos]
  ring

/-- Variance of each squared partition increment of a centered `gamma-gh(a, b, 0, 0, σ)` Lévy
process. -/
theorem variance_sq_step_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) (j : Fin π.len) :
    Var[fun ω ↦ (Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) ^ 2; P] =
      2 * σ ^ 4 * (a * π.step j) ^ 2 / b ^ 2 + 3 * σ ^ 4 * (a * π.step j) / b ^ 2 := by
  let := hY.isProbabilityMeasure
  have hlaw := hY.hasLaw_partition_step π j; rw [zero_mul] at hlaw
  rw [hasLaw_variance_comp hlaw (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      (memLp_sq_gammaGHMeasure (a * π.step j) b 0 σ),
    variance_sq_gammaGHMeasure_zero (mul_pos hY.a_pos (π.step_pos j)) hY.b_pos hY.sigma_pos]

/-- **Exact expectation of quadratic variation** for a centered `gamma-gh(a, b, 0, 0, σ)` Lévy
process over any `π : IntervalPartition T`. -/
theorem integral_partitionQuadVar_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) :
    ∫ ω, partitionQuadVar (fun t ↦ Y t ω) π ∂P = a * σ ^ 2 * T / b := by
  let := hY.isProbabilityMeasure
  simp_rw [partitionQuadVar_def]
  rw [integral_finsetSum _ fun j _ ↦ (hY.memLp_sq_partition_step π j).integrable one_le_two]
  simp_rw [hY.integral_sq_step_zero π]
  have hfactor : (∑ j : Fin π.len, σ ^ 2 * (a * π.step j / b)) =
      (a * σ ^ 2 / b) * ∑ j : Fin π.len, π.step j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, π.sum_step]; ring

/-- **Exact variance of quadratic variation** for a centered `gamma-gh(a, b, 0, 0, σ)` Lévy process
over any `π : IntervalPartition T`. -/
theorem variance_partitionQuadVar_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ}
    (π : IntervalPartition T) :
    Var[fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π; P] =
      2 * σ ^ 4 * a ^ 2 / b ^ 2 * (∑ j : Fin π.len, (π.step j) ^ 2) +
        3 * a * σ ^ 4 * T / b ^ 2 := by
  let := hY.isProbabilityMeasure
  let Δ2 : Fin π.len → Ω → ℝ := fun j ω ↦ (Y (π.pts j.succ) ω - Y (π.pts j.castSucc) ω) ^ 2
  have hsum : (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π) = ∑ j : Fin π.len, Δ2 j := by
    ext ω; simp [partitionQuadVar_def, Δ2]
  have hind : iIndepFun Δ2 P :=
    (hY.iIndepFun_partition_increments π).comp (fun _ x ↦ x ^ 2) (fun _ ↦ by fun_prop)
  rw [hsum, IndepFun.variance_sum (fun j _ ↦ hY.memLp_sq_partition_step π j)
    (fun i _ j _ hij ↦ hind.indepFun hij)]
  simp_rw [hY.variance_sq_step_zero π, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin π.len, 2 * σ ^ 4 * (a * π.step j) ^ 2 / b ^ 2) =
      2 * σ ^ 4 * a ^ 2 / b ^ 2 * ∑ j : Fin π.len, (π.step j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j : Fin π.len, 3 * σ ^ 4 * (a * π.step j) / b ^ 2) =
      (3 * a * σ ^ 4 / b ^ 2) * ∑ j : Fin π.len, π.step j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, π.sum_step]; ring

/-- **Vanishing-mesh variance limit**: for a centered `gamma-gh(a, b, 0, 0, σ)` Lévy process and
any partition sequence `π : ℕ → IntervalPartition T` with `(π k).mesh → 0`,
`Var[V_Q(T, π_k); P] → 3 * a * σ ^ 4 * T / b ^ 2`. -/
theorem tendsto_variance_partitionQuadVar_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Var[fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) (π k); P])
      atTop (𝓝 (3 * a * σ ^ 4 * T / b ^ 2)) := by
  have hsq := (tendsto_sum_step_sq_zero hmesh).const_mul (2 * σ ^ 4 * a ^ 2 / b ^ 2)
  rw [mul_zero] at hsq
  have hlim := hsq.add (tendsto_const_nhds (x := 3 * a * σ ^ 4 * T / b ^ 2))
  rw [zero_add] at hlim
  exact hlim.congr fun k ↦ (hY.variance_partitionQuadVar_zero (π k)).symm

/-- **Huygens' mean-square identity** for `partitionQuadVar` of a centered `gamma-gh(a, b, 0, 0, σ)`
Lévy process against any constant `c : ℝ`. -/
theorem integral_sq_partitionQuadVar_sub_const_zero (hY : IsGammaGHLevyProcess P Y a b 0 σ)
    {T : ℝ} (π : IntervalPartition T) (c : ℝ) :
    ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) π - c) ^ 2 ∂P =
      Var[fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) π; P] +
        (c - a * σ ^ 2 * T / b) ^ 2 := by
  let := hY.isProbabilityMeasure
  rw [huygens_integral_sq_sub (hY.memLp_partitionQuadVar_two π) c,
    hY.integral_partitionQuadVar_zero π]

/-- **Strict uniform positive lower bound** on `∫ ω, (partitionQuadVar (Y · ω) π - c) ^ 2 ∂P` for
every centered `gamma-gh(a, b, 0, 0, σ)` Lévy process, partition `π`, and constant `c : ℝ`. -/
theorem three_mul_lt_integral_sq_partitionQuadVar_sub_const_zero
    (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ} (π : IntervalPartition T) (c : ℝ) :
    3 * a * σ ^ 4 * T / b ^ 2 < ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) π - c) ^ 2 ∂P := by
  rw [hY.integral_sq_partitionQuadVar_sub_const_zero π c, hY.variance_partitionQuadVar_zero π]
  have ha := hY.a_pos; have hb := hY.b_pos; have hσ := hY.sigma_pos
  have hpos : 0 < 2 * σ ^ 4 * a ^ 2 / b ^ 2 * ∑ j : Fin π.len, (π.step j) ^ 2 :=
    mul_pos (by positivity) (sum_step_sq_pos π)
  linarith [sq_nonneg (c - a * σ ^ 2 * T / b)]

/-- Non-strict form of `three_mul_lt_integral_sq_partitionQuadVar_sub_const_zero`. -/
theorem three_mul_le_integral_sq_partitionQuadVar_sub_const_zero
    (hY : IsGammaGHLevyProcess P Y a b 0 σ) {T : ℝ} (π : IntervalPartition T) (c : ℝ) :
    3 * a * σ ^ 4 * T / b ^ 2 ≤ ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) π - c) ^ 2 ∂P :=
  (hY.three_mul_lt_integral_sq_partitionQuadVar_sub_const_zero π c).le

end CenteredMoments

section ArbitraryDriftAndNonConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {a b μ σ : ℝ}

/-- **Exact finite-partition $L^2$ drift-centering identity**: for any
`IsGammaGHLevyProcess P Y a b μ σ` and `π : IntervalPartition T`, the mean-square difference
between `partitionQuadVar` of `Y` and of `centeredProcess Y μ` equals
`4 * μ ^ 2 * a * σ ^ 2 / b * (∑ j, δ_j ^ 3) + μ ^ 4 * (∑ j, δ_j ^ 2) ^ 2`. -/
theorem integral_sq_partitionQuadVar_sub_centered (hY : IsGammaGHLevyProcess P Y a b μ σ)
    {T : ℝ} (π : IntervalPartition T) :
    ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) π -
        partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) π) ^ 2 ∂P =
      4 * μ ^ 2 * a * σ ^ 2 / b * (∑ j : Fin π.len, (π.step j) ^ 3) +
        μ ^ 4 * (∑ j : Fin π.len, (π.step j) ^ 2) ^ 2 := by
  let := hY.isProbabilityMeasure
  have hY0 : IsGammaGHLevyProcess P (centeredProcess Y μ) a b 0 σ :=
    isGammaGHLevyProcess_centeredProcess_iff.mpr hY
  let ξ : Fin π.len → Ω → ℝ := fun j ω ↦
    2 * μ * π.step j *
      (centeredProcess Y μ (π.pts j.succ) ω - centeredProcess Y μ (π.pts j.castSucc) ω)
  let L : Ω → ℝ := fun ω ↦ ∑ j : Fin π.len, ξ j ω
  let D : ℝ := μ ^ 2 * ∑ j : Fin π.len, (π.step j) ^ 2
  have hξ_L2 : ∀ j : Fin π.len, MemLp (ξ j) 2 P := fun j ↦
    (hasLaw_memLp (hY0.hasLaw_partition_step π j) measurable_id
      (memLp_id_gammaGHMeasure_two (a * π.step j) b (0 * π.step j) σ)).const_mul (2 * μ * π.step j)
  have hL_L2 : MemLp L 2 P := by
    rw [show L = ∑ j : Fin π.len, ξ j by ext ω; simp [L]]
    exact memLp_finsetSum' _ fun j _ ↦ hξ_L2 j
  have hL_mean : ∫ ω, L ω ∂P = 0 := by
    dsimp only [L]
    rw [integral_finsetSum _ fun j _ ↦ (hξ_L2 j).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [ξ]; rw [integral_const_mul]
    have hlaw := hY0.hasLaw_partition_step π j; rw [zero_mul] at hlaw
    rw [hasLaw_integral_comp hlaw (f := fun x : ℝ ↦ x) measurable_id',
      integral_id_gammaGHMeasure 0 (mul_pos hY0.a_pos (π.step_pos j)) hY0.b_pos hY0.sigma_pos,
      mul_zero]
  have hL_var : Var[L; P] =
      4 * μ ^ 2 * a * σ ^ 2 / b * ∑ j : Fin π.len, (π.step j) ^ 3 := by
    have hind : iIndepFun ξ P :=
      (hY0.iIndepFun_partition_increments π).comp
        (fun j x ↦ 2 * μ * π.step j * x) (fun _ ↦ by fun_prop)
    rw [show L = ∑ j : Fin π.len, ξ j by ext ω; simp [L],
      IndepFun.variance_sum (fun j _ ↦ hξ_L2 j) (fun i _ j _ hij ↦ hind.indepFun hij),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ξ]; rw [variance_const_mul]
    have hlaw := hY0.hasLaw_partition_step π j; rw [zero_mul] at hlaw
    change (2 * μ * π.step j) ^ 2 *
      Var[fun ω ↦ id (centeredProcess Y μ (π.pts j.succ) ω -
        centeredProcess Y μ (π.pts j.castSucc) ω); P] = _
    rw [hasLaw_variance_comp hlaw measurable_id
        (memLp_id_gammaGHMeasure_two (a * π.step j) b 0 σ),
      variance_id_gammaGHMeasure 0 (mul_pos hY0.a_pos (π.step_pos j)) hY0.b_pos hY0.sigma_pos]
    ring
  have hrew : (fun ω ↦ (partitionQuadVar (fun t ↦ Y t ω) π -
      partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) π) ^ 2) =
      fun ω ↦ (L ω - (-D)) ^ 2 := by
    ext ω; rw [partitionQuadVar_sub_centeredProcess_eq Y μ π ω, sub_neg_eq_add]
  rw [hrew, huygens_integral_sq_sub hL_L2 (-D), hL_mean, hL_var]
  dsimp only [D]; ring

/-- **Mean-square drift reduction**: as `(π k).mesh → 0`, the quadratic variation of `Y` and of
`centeredProcess Y μ` have vanishing mean-square difference. -/
theorem tendsto_integral_sq_partitionQuadVar_sub_centered
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) (π k) -
      partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) (π k)) ^ 2 ∂P) atTop (𝓝 0) := by
  have h1 := (tendsto_sum_step_pow_three_zero hmesh).const_mul (4 * μ ^ 2 * a * σ ^ 2 / b)
  rw [mul_zero] at h1
  have h2 := ((tendsto_sum_step_sq_zero hmesh).pow 2).const_mul (μ ^ 4)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
  have hlim := h1.add h2; rw [add_zero] at hlim
  exact hlim.congr fun k ↦ (hY.integral_sq_partitionQuadVar_sub_centered (π k)).symm

/-- **$L^2$ (`eLpNorm · 2 P`) drift reduction**: as `(π k).mesh → 0`, the `L^2(P)` distance between
`partitionQuadVar` of `Y` and of `centeredProcess Y μ` tends to `0`. -/
theorem tendsto_eLpNorm_two_partitionQuadVar_sub_centered
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) (π k) -
      partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) (π k)) 2 P) atTop (𝓝 0) := by
  have hY0 : IsGammaGHLevyProcess P (centeredProcess Y μ) a b 0 σ :=
    isGammaGHLevyProcess_centeredProcess_iff.mpr hY
  have hlim := tendsto_eLpNorm_two_of_tendsto_integral_sq
    (fun k ↦ (hY.memLp_partitionQuadVar_two (π k)).sub (hY0.memLp_partitionQuadVar_two (π k)))
    (hY.tendsto_integral_sq_partitionQuadVar_sub_centered hmesh)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at hlim
  exact hlim.congr fun _ ↦ rfl

/-- **Exact vanishing-mesh mean-square limit** of `partitionQuadVar (Y · ω) (π k) - c` for any
`IsGammaGHLevyProcess P Y a b μ σ` (arbitrary drift `μ : ℝ`) and any `c : ℝ`. -/
theorem tendsto_integral_sq_partitionQuadVar_sub_const
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) (π k) - c) ^ 2 ∂P)
      atTop (𝓝 (3 * a * σ ^ 4 * T / b ^ 2 + (c - a * σ ^ 2 * T / b) ^ 2)) := by
  let := hY.isProbabilityMeasure
  have hY0 : IsGammaGHLevyProcess P (centeredProcess Y μ) a b 0 σ :=
    isGammaGHLevyProcess_centeredProcess_iff.mpr hY
  let B (k : ℕ) (ω : Ω) : ℝ := partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) (π k) - c
  let R (k : ℕ) (ω : Ω) : ℝ := partitionQuadVar (fun t ↦ Y t ω) (π k) -
    partitionQuadVar (fun t ↦ centeredProcess Y μ t ω) (π k)
  have hB_lim : Tendsto (fun k ↦ ∫ ω, (B k ω) ^ 2 ∂P)
      atTop (𝓝 (3 * a * σ ^ 4 * T / b ^ 2 + (c - a * σ ^ 2 * T / b) ^ 2)) :=
    ((hY0.tendsto_variance_partitionQuadVar_zero hmesh).add
      (tendsto_const_nhds (x := (c - a * σ ^ 2 * T / b) ^ 2))).congr fun k ↦
      (hY0.integral_sq_partitionQuadVar_sub_const_zero (π k) c).symm
  have hadd := tendsto_integral_sq_add_of_tendsto_zero
    (fun k ↦ (hY0.memLp_partitionQuadVar_two (π k)).sub (memLp_const c))
    (fun k ↦ (hY.memLp_partitionQuadVar_two (π k)).sub (hY0.memLp_partitionQuadVar_two (π k)))
    hB_lim (hY.tendsto_integral_sq_partitionQuadVar_sub_centered hmesh)
  refine hadd.congr fun k ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.sub_apply]; ring

/-- **Exact vanishing-mesh `eLpNorm · 2 P` limit** of `partitionQuadVar (Y · ω) (π k) - c` for
arbitrary drift `μ : ℝ` and any `c : ℝ`. -/
theorem tendsto_eLpNorm_two_partitionQuadVar_sub_const
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) (π k) - c) 2 P)
      atTop (𝓝 (ENNReal.ofReal
        (Real.sqrt (3 * a * σ ^ 4 * T / b ^ 2 + (c - a * σ ^ 2 * T / b) ^ 2)))) := by
  let := hY.isProbabilityMeasure
  exact (tendsto_eLpNorm_two_of_tendsto_integral_sq
    (fun k ↦ (hY.memLp_partitionQuadVar_two (π k)).sub (memLp_const c))
    (hY.tendsto_integral_sq_partitionQuadVar_sub_const hmesh c)).congr fun _ ↦ rfl

/-- **Non-convergence of quadratic variation to a constant in $L^2$ (mean-square form)**: for any
`IsGammaGHLevyProcess P Y a b μ σ` (arbitrary drift `μ : ℝ`), any partition sequence
`π : ℕ → IntervalPartition T` with `(π k).mesh → 0`, and any `c : ℝ`, the mean-square error
`∫ ω, (partitionQuadVar (Y · ω) (π k) - c) ^ 2 ∂P` does not converge to `0`. -/
theorem not_tendsto_L2_const_partitionQuadVar
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) (c : ℝ) :
    ¬ Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) (π k) - c) ^ 2 ∂P)
      atTop (𝓝 0) := by
  intro h0
  have heq := tendsto_nhds_unique (hY.tendsto_integral_sq_partitionQuadVar_sub_const hmesh c) h0
  have ha := hY.a_pos; have hb := hY.b_pos; have hσ := hY.sigma_pos; have hT := (π 0).pos_T
  have hpos : 0 < 3 * a * σ ^ 4 * T / b ^ 2 := by positivity
  linarith [sq_nonneg (c - a * σ ^ 2 * T / b)]

/-- **Non-convergence of quadratic variation to a constant in $L^2$ (`eLpNorm · 2 P` form)**: for
any `IsGammaGHLevyProcess P Y a b μ σ` (arbitrary drift `μ : ℝ`), any partition sequence
`π : ℕ → IntervalPartition T` with `(π k).mesh → 0`, and any `c : ℝ`,
`eLpNorm (fun ω ↦ partitionQuadVar (Y · ω) (π k) - c) 2 P` does not converge to `0`. -/
theorem not_tendsto_eLpNorm_two_const_partitionQuadVar
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) (c : ℝ) :
    ¬ Tendsto (fun k ↦ eLpNorm (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) (π k) - c) 2 P)
      atTop (𝓝 0) := by
  intro h0
  have heq := tendsto_nhds_unique (hY.tendsto_eLpNorm_two_partitionQuadVar_sub_const hmesh c) h0
  have ha := hY.a_pos; have hb := hY.b_pos; have hσ := hY.sigma_pos; have hT := (π 0).pos_T
  have hL : 0 < 3 * a * σ ^ 4 * T / b ^ 2 + (c - a * σ ^ 2 * T / b) ^ 2 :=
    add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hL)).ne' heq

/-- Specialization of `not_tendsto_L2_const_partitionQuadVar` to `IsVanishingPartitionSeq`. -/
theorem not_tendsto_L2_const_partitionQuadVar_of_vanishing
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hπ : IsVanishingPartitionSeq π) (c : ℝ) :
    ¬ Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) (π k) - c) ^ 2 ∂P)
      atTop (𝓝 0) :=
  hY.not_tendsto_L2_const_partitionQuadVar (isVanishingPartitionSeq_iff.mp hπ).2 c

/-- Specialization of `not_tendsto_eLpNorm_two_const_partitionQuadVar` to
`IsVanishingPartitionSeq`. -/
theorem not_tendsto_eLpNorm_two_const_partitionQuadVar_of_vanishing
    (hY : IsGammaGHLevyProcess P Y a b μ σ) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hπ : IsVanishingPartitionSeq π) (c : ℝ) :
    ¬ Tendsto (fun k ↦ eLpNorm (fun ω ↦ partitionQuadVar (fun t ↦ Y t ω) (π k) - c) 2 P)
      atTop (𝓝 0) :=
  hY.not_tendsto_eLpNorm_two_const_partitionQuadVar (isVanishingPartitionSeq_iff.mp hπ).2 c

end ArbitraryDriftAndNonConvergence

end IsGammaGHLevyProcess

/-! ### 3. Brownian quadratic variation, unbounded variation, and Gamma-GH vs Brownian dichotomy -/

/-- Exact bridge identifying `partitionQuadVar` of `t ↦ B t.toNNReal ω` along `π` with
`TauCeti.Probability.quadraticSum B (fun i ↦ (π.pts i).toNNReal) ω`. -/
theorem partitionQuadVar_toNNReal_eq_quadraticSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {T : ℝ} (π : IntervalPartition T) (ω : Ω) :
    partitionQuadVar (fun t ↦ B t.toNNReal ω) π =
      TauCeti.Probability.quadraticSum B (fun i ↦ (π.pts i).toNNReal) ω := by
  rw [partitionQuadVar_def, TauCeti.Probability.quadraticSum_def]

private theorem stdBrownianProcess_eq_gluedWienerProcess_toNNReal (t : ℝ)
    (ω : ℕ → C(unitInterval, ℝ)) :
    stdBrownianProcess t ω = ProbabilityTheory.gluedWienerProcess t.toNNReal ω := by
  rcases le_or_gt 0 t with ht | ht
  · exact stdBrownianProcess_of_nonneg ht ω
  · rw [stdBrownianProcess_of_neg ht ω, Real.toNNReal_of_nonpos ht.le,
      ProbabilityTheory.gluedWienerProcess_zero]

private theorem toNNReal_pts_step_le_mesh {T : ℝ} (π : IntervalPartition T) (i : Fin π.len) :
    ((π.pts i.succ).toNNReal : ℝ) - (π.pts i.castSucc).toNNReal ≤ π.mesh := by
  rw [Real.coe_toNNReal _ (π.pts_nonneg i.succ), Real.coe_toNNReal _ (π.pts_nonneg i.castSucc),
    ← π.step_def i]
  exact π.step_le_mesh i

/-- **Brownian mean-square quadratic-variation convergence**: for any `IsPreBrownianReal B P` and
any partition sequence `π : ℕ → IntervalPartition T` with `(π k).mesh → 0`,
`∫ ω, (partitionQuadVar (fun t ↦ B t.toNNReal ω) (π k) - T) ^ 2 ∂P → 0`. -/
theorem tendsto_L2_partitionQuadVar_of_isPreBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B P) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ B t.toNNReal ω) (π k) - T) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hT : 0 < T := (π 0).pos_T
  have hlim := hB.tendsto_integral_sq_quadraticSum_sub
    (grid := fun k i ↦ ((π k).pts i).toNNReal) (a := 0) (b := T.toNNReal)
    (fun k _ _ hij ↦ Real.toNNReal_mono ((π k).monotone hij))
    (fun k ↦ by simp [(π k).zero_eq]) (fun k ↦ by simp [(π k).last_eq])
    (fun k i ↦ toNNReal_pts_step_le_mesh (π k) i) hmesh
  simpa only [NNReal.coe_zero, sub_zero, Real.coe_toNNReal T hT.le,
    ← partitionQuadVar_toNNReal_eq_quadraticSum] using hlim

/-- **Brownian `eLpNorm · 2 P` quadratic-variation convergence** to constant `T`. -/
theorem tendsto_eLpNorm_two_partitionQuadVar_of_isPreBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B P) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ partitionQuadVar (fun t ↦ B t.toNNReal ω) (π k) - T) 2 P)
      atTop (𝓝 0) := by
  let := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hLp (k : ℕ) :
      MemLp (fun ω ↦ partitionQuadVar (fun t ↦ B t.toNNReal ω) (π k) - T) 2 P := by
    simp_rw [partitionQuadVar_toNNReal_eq_quadraticSum]
    exact (hB.memLp_quadraticSum (fun i ↦ ((π k).pts i).toNNReal)).sub (memLp_const T)
  simpa using tendsto_eLpNorm_two_of_tendsto_integral_sq hLp
    (tendsto_L2_partitionQuadVar_of_isPreBrownianReal hB hmesh)

/-- **Brownian convergence in probability of `partitionQuadVar`** to constant `T` along any
vanishing-mesh partition sequence. -/
theorem tendstoInMeasure_partitionQuadVar_of_isPreBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B P) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ partitionQuadVar (fun t ↦ B t.toNNReal ω) (π k))
      atTop (fun _ ↦ T) := by
  have hT : 0 < T := (π 0).pos_T
  have hlim := hB.tendstoInMeasure_quadraticSum
    (grid := fun k i ↦ ((π k).pts i).toNNReal) (a := 0) (b := T.toNNReal)
    (fun k _ _ hij ↦ Real.toNNReal_mono ((π k).monotone hij))
    (fun k ↦ by simp [(π k).zero_eq]) (fun k ↦ by simp [(π k).last_eq])
    (fun k i ↦ toNNReal_pts_step_le_mesh (π k) i) hmesh
  have hfn : (fun k ω ↦ partitionQuadVar (fun t ↦ B t.toNNReal ω) (π k)) =
      fun k ↦ TauCeti.Probability.quadraticSum B (fun i ↦ ((π k).pts i).toNNReal) :=
    funext fun k ↦ funext (partitionQuadVar_toNNReal_eq_quadraticSum B (π k))
  rw [hfn]
  simpa only [NNReal.coe_zero, sub_zero, Real.coe_toNNReal T hT.le] using hlim

/-- Mean-square quadratic-variation convergence to `T` for `stdBrownianProcess`. -/
theorem tendsto_L2_partitionQuadVar_stdBrownianProcess {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ stdBrownianProcess t ω) (π k) - T) ^ 2
        ∂ProbabilityTheory.stdWienerInfinitePi) atTop (𝓝 0) := by
  simp_rw [stdBrownianProcess_eq_gluedWienerProcess_toNNReal]
  exact tendsto_L2_partitionQuadVar_of_isPreBrownianReal
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess hmesh

/-- `eLpNorm · 2` quadratic-variation convergence to `T` for `stdBrownianProcess`. -/
theorem tendsto_eLpNorm_two_partitionQuadVar_stdBrownianProcess {T : ℝ}
    {π : ℕ → IntervalPartition T} (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun ω ↦ partitionQuadVar (fun t ↦ stdBrownianProcess t ω) (π k) - T)
        2 ProbabilityTheory.stdWienerInfinitePi) atTop (𝓝 0) := by
  simp_rw [stdBrownianProcess_eq_gluedWienerProcess_toNNReal]
  exact tendsto_eLpNorm_two_partitionQuadVar_of_isPreBrownianReal
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess hmesh

/-- In-probability quadratic-variation convergence to `T` for `stdBrownianProcess`. -/
theorem tendstoInMeasure_partitionQuadVar_stdBrownianProcess {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    TendstoInMeasure ProbabilityTheory.stdWienerInfinitePi
      (fun k ω ↦ partitionQuadVar (fun t ↦ stdBrownianProcess t ω) (π k)) atTop (fun _ ↦ T) := by
  simp_rw [stdBrownianProcess_eq_gluedWienerProcess_toNNReal]
  exact tendstoInMeasure_partitionQuadVar_of_isPreBrownianReal
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess hmesh

/-- **Sequence-wise almost-sure failure of asymptotic bounded variation for Brownian motion**: for
any `IsBrownianReal B P` and any partition sequence `π : ℕ → IntervalPartition T` with
`(π k).mesh → 0`, almost no sample path has asymptotic bounded variation along `π`. -/
theorem ae_not_hasAsymptoticBoundedVariationOnSeq_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsBrownianReal B P) {T : ℝ} {π : ℕ → IntervalPartition T}
    (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ¬ HasAsymptoticBoundedVariationOnSeq (fun t ↦ B t.toNNReal ω) π := by
  have hT : 0 < T := (π 0).pos_T
  obtain ⟨φ, hφ, hae_lim⟩ :=
    (tendstoInMeasure_partitionQuadVar_of_isPreBrownianReal
      hB.toIsPreBrownianReal hmesh).exists_seq_tendsto_ae
  have hvanish_sub : IsVanishingPartitionSeq (fun m ↦ π (φ m)) :=
    isVanishingPartitionSeq_of_tendsto_mesh_zero hT (hmesh.comp hφ.tendsto_atTop)
  filter_upwards [hae_lim, hB.cont] with ω hω_lim hω_cont habv
  obtain ⟨M, hBS⟩ := (hasAsymptoticBoundedVariationOnSeq_iff_exists_forall_le _ π).mp habv
  have habv_sub :
      HasAsymptoticBoundedVariationOnSeq (fun t ↦ B t.toNNReal ω) (fun m ↦ π (φ m)) :=
    (hasAsymptoticBoundedVariationOnSeq_iff_exists_forall_le _ _).mpr ⟨M, fun m ↦ hBS (φ m)⟩
  have hcont_on : ContinuousOn (fun t : ℝ ↦ B t.toNNReal ω) (Set.Icc 0 T) :=
    (hω_cont.comp continuous_real_toNNReal).continuousOn
  have h0 := tendsto_partitionQuadVar_zero_of_continuousOn_abv hcont_on hvanish_sub habv_sub
  exact hT.ne' (tendsto_nhds_unique hω_lim h0)

/-- **Almost-sure failure of uniform asymptotic bounded variation for Brownian motion**: for any
`IsBrownianReal B P` and `0 < T`, `∀ᵐ ω ∂P, ¬ HasAsymptoticBoundedVariation (B ·.toNNReal ω) T`. -/
theorem ae_not_hasAsymptoticBoundedVariation_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsBrownianReal B P) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ¬ HasAsymptoticBoundedVariation (fun t ↦ B t.toNNReal ω) T := by
  have hdyad := isVanishingPartitionSeq_dyadicIntervalPartition hT
  filter_upwards [ae_not_hasAsymptoticBoundedVariationOnSeq_of_isBrownianReal hB
    (isVanishingPartitionSeq_iff.mp hdyad).2] with ω hω habv
  exact hω (habv.onSeq hdyad)

/-- **Almost-sure failure of classical bounded variation for Brownian motion** on `[0, T]`
(`0 < T`). -/
theorem ae_not_boundedVariationOn_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsBrownianReal B P) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ¬ BoundedVariationOn (fun t ↦ B t.toNNReal ω) (Set.Icc 0 T) := by
  filter_upwards [ae_not_hasAsymptoticBoundedVariation_of_isBrownianReal hB hT] with ω hω hbv
  exact hω (BoundedVariationOn.hasAsymptoticBoundedVariation hbv)

/-- **Zero-probability bounded total variation (`P(V_T < ∞) = 0`) for Brownian motion** (`0 < T`).
-/
theorem measure_totalVariationSup_lt_top_eq_zero_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsBrownianReal B P) {T : ℝ} (hT : 0 < T) :
    P {ω | totalVariationSup (fun t ↦ B t.toNNReal ω) T < ⊤} = 0 := by
  have hae := ae_not_boundedVariationOn_of_isBrownianReal hB hT
  rw [ae_iff] at hae
  have heq : {ω | totalVariationSup (fun t ↦ B t.toNNReal ω) T < ⊤} =
      {ω | ¬ ¬ BoundedVariationOn (fun t ↦ B t.toNNReal ω) (Set.Icc 0 T)} := by
    ext ω; simp [totalVariationSup_lt_top_iff_boundedVariationOn _ hT]
  rw [heq]; exact hae

/-- Almost-sure failure of `HasAsymptoticBoundedVariation` on `[0, T]` (`0 < T`) for
`stdBrownianProcess`. -/
theorem ae_not_hasAsymptoticBoundedVariation_stdBrownianProcess {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂ProbabilityTheory.stdWienerInfinitePi,
      ¬ HasAsymptoticBoundedVariation (fun t ↦ stdBrownianProcess t ω) T := by
  simp_rw [stdBrownianProcess_eq_gluedWienerProcess_toNNReal]
  exact ae_not_hasAsymptoticBoundedVariation_of_isBrownianReal
    ProbabilityTheory.isBrownianReal_gluedWienerProcess hT

/-- Almost-sure failure of `BoundedVariationOn` on `Set.Icc 0 T` (`0 < T`) for
`stdBrownianProcess`. -/
theorem ae_not_boundedVariationOn_stdBrownianProcess {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂ProbabilityTheory.stdWienerInfinitePi,
      ¬ BoundedVariationOn (fun t ↦ stdBrownianProcess t ω) (Set.Icc 0 T) := by
  simp_rw [stdBrownianProcess_eq_gluedWienerProcess_toNNReal]
  exact ae_not_boundedVariationOn_of_isBrownianReal
    ProbabilityTheory.isBrownianReal_gluedWienerProcess hT

/-- `P(V_T < ∞) = 0` (`0 < T`) for `stdBrownianProcess` under `stdWienerInfinitePi`. -/
theorem measure_totalVariationSup_lt_top_stdBrownianProcess_eq_zero {T : ℝ} (hT : 0 < T) :
    ProbabilityTheory.stdWienerInfinitePi
      {ω | totalVariationSup (fun t ↦ stdBrownianProcess t ω) T < ⊤} = 0 := by
  simp_rw [stdBrownianProcess_eq_gluedWienerProcess_toNNReal]
  exact measure_totalVariationSup_lt_top_eq_zero_of_isBrownianReal
    ProbabilityTheory.isBrownianReal_gluedWienerProcess hT

/-- **Gamma-GH vs Brownian path-variation and quadratic-variation dichotomy** on `[0, T]` along any
vanishing-mesh partition sequence `π`:
1. `canonicalGammaGHProcess a b μ σ` has both classical bounded variation and uniform asymptotic
   bounded variation almost surely (`P(V_T < ∞) = 1`), whereas `stdBrownianProcess` has neither
   almost surely (`P(V_T < ∞) = 0`);
2. `stdBrownianProcess`'s `partitionQuadVar` converges in $L^2$ to the constant `T`, whereas
   `canonicalGammaGHProcess`'s `partitionQuadVar` does not converge in $L^2$ to any constant
   `c : ℝ`. -/
theorem gammaGH_vs_brownian_dichotomy {a b : ℝ} (μ : ℝ) {σ T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ)
    {π : ℕ → IntervalPartition T} (hmesh : Tendsto (fun k ↦ (π k).mesh) atTop (𝓝 0)) :
    ((∀ᵐ ω ∂canonicalGammaGHLaw a b σ,
        BoundedVariationOn (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) (Set.Icc 0 T) ∧
          HasAsymptoticBoundedVariation (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) T) ∧
      canonicalGammaGHLaw a b σ
        {ω | totalVariationSup (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) T < ⊤} = 1) ∧
    ((∀ᵐ ω ∂ProbabilityTheory.stdWienerInfinitePi,
        ¬ BoundedVariationOn (fun t ↦ stdBrownianProcess t ω) (Set.Icc 0 T) ∧
          ¬ HasAsymptoticBoundedVariation (fun t ↦ stdBrownianProcess t ω) T) ∧
      ProbabilityTheory.stdWienerInfinitePi
        {ω | totalVariationSup (fun t ↦ stdBrownianProcess t ω) T < ⊤} = 0) ∧
    Tendsto (fun k ↦ ∫ ω, (partitionQuadVar (fun t ↦ stdBrownianProcess t ω) (π k) - T) ^ 2
        ∂ProbabilityTheory.stdWienerInfinitePi) atTop (𝓝 0) ∧
    ∀ c : ℝ, ¬ Tendsto (fun k ↦
        ∫ ω, (partitionQuadVar (fun t ↦ canonicalGammaGHProcess a b μ σ t ω) (π k) - c) ^ 2
          ∂canonicalGammaGHLaw a b σ) atTop (𝓝 0) := by
  have hT : 0 < T := (π 0).pos_T
  have hY := isGammaGHLevyProcess_canonicalGammaGHProcess μ ha hb hσ
  have hL := isLevyProcess_canonicalGammaGHProcess μ ha hb hσ
  refine ⟨⟨?_, (measure_totalVariationSup_lt_top_canonicalGammaGHProcess_eq_one μ ha hb hσ hT).1⟩,
    ⟨?_, measure_totalVariationSup_lt_top_stdBrownianProcess_eq_zero hT⟩,
    tendsto_L2_partitionQuadVar_stdBrownianProcess hmesh,
    fun c ↦ hY.not_tendsto_L2_const_partitionQuadVar hmesh c⟩
  · filter_upwards [hY.ae_boundedVariationOn_of_isLevyProcess hL hT,
      hY.ae_hasAsymptoticBoundedVariation_of_isLevyProcess hL hT] with _ hbv habv
    exact ⟨hbv, habv⟩
  · filter_upwards [ae_not_boundedVariationOn_stdBrownianProcess hT,
      ae_not_hasAsymptoticBoundedVariation_stdBrownianProcess hT] with _ hnbv hnabv
    exact ⟨hnbv, hnabv⟩

/-! ### 4. Direct finite-dimensional weak convergence bridges to Lévy and Brownian processes -/

/-- **Finite-dimensional marginal identification for `HasLevyMarginalLaws`**: along any grid
`0 = t 0 < t 1 < ⋯ < t k`, the `cumSumVec` pushforward of the product of increment laws
`K (t j.succ - t j.castSucc)` coincides with `P_lim.map (fun ω j ↦ L (t j.succ) ω)`. -/
theorem HasLevyMarginalLaws.map_cumSumVec_pi_eq_map_fdd
    {Ω_lim : Type*} [MeasurableSpace Ω_lim] {P_lim : Measure Ω_lim}
    {L : ℝ → Ω_lim → ℝ} {K : ℝ → Measure ℝ} (h : HasLevyMarginalLaws P_lim L K)
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) :
    (Measure.pi fun j : Fin k ↦ K (t j.succ - t j.castSucc)).map cumSumVec =
      P_lim.map (fun ω (j : Fin k) ↦ L (t j.succ) ω) := by
  let := h.isProbabilityMeasure
  let Δ : Fin k → Ω_lim → ℝ := fun j ω ↦ L (t j.succ) ω - L (t j.castSucc) ω
  have hΔ_meas (j : Fin k) : Measurable (Δ j) :=
    (h.measurable_eval (ht0 ▸ ht.monotone (Fin.zero_le j.succ))).sub
      (h.measurable_eval (ht0 ▸ ht.monotone (Fin.zero_le j.castSucc)))
  have hΔ_map (j : Fin k) : P_lim.map (Δ j) = K (t j.succ - t j.castSucc) :=
    (h.hasLaw_sub_of_lt (ht0 ▸ ht.monotone (Fin.zero_le j.castSucc))
      (ht j.castSucc_lt_succ)).map_eq
  have hind : iIndepFun Δ P_lim := h.iIndepFun_increments k t ht0 ht
  have hpi : P_lim.map (fun ω j ↦ Δ j ω) =
      Measure.pi (fun j : Fin k ↦ K (t j.succ - t j.castSucc)) := by
    rw [hind.map_fun_eq_pi_map (fun j ↦ (hΔ_meas j).aemeasurable)]; simp_rw [hΔ_map]
  rw [← hpi, Measure.map_map continuous_cumSumVec.measurable (measurable_pi_iff.mpr hΔ_meas)]
  refine Measure.map_congr ?_
  filter_upwards [h.ae_zero] with ω hω0
  ext j; rw [Function.comp_apply, cumSumVec_sub_eq (fun i ↦ L (t i) ω) j, ht0, hω0, sub_zero]

/-- **Finite-dimensional marginal identification for `IsGammaGHLevyProcess`**: along any grid
`0 = t 0 < t 1 < ⋯ < t k`, the `cumSumVec` pushforward of the product of gamma-GH increment laws
equals `P_lim.map (fun ω j ↦ Y (t j.succ) ω)`. -/
theorem IsGammaGHLevyProcess.map_cumSumVec_pi_eq_map_fdd
    {Ω_lim : Type*} [MeasurableSpace Ω_lim] {P_lim : Measure Ω_lim}
    {Y : ℝ → Ω_lim → ℝ} {a b μ σ : ℝ} (hY : IsGammaGHLevyProcess P_lim Y a b μ σ)
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) :
    (Measure.pi fun j : Fin k ↦
        gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ).map
      cumSumVec = P_lim.map (fun ω (j : Fin k) ↦ Y (t j.succ) ω) := by
  have heq : (fun j : Fin k ↦
      gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ) =
      fun j : Fin k ↦ gammaGHSemigroupLaw a b μ σ (t j.succ - t j.castSucc) :=
    funext fun j ↦ (gammaGHSemigroupLaw_of_pos a b μ σ (sub_pos.mpr (ht j.castSucc_lt_succ))).symm
  rw [heq]; exact hY.hasLevyMarginalLaws.map_cumSumVec_pi_eq_map_fdd ht0 ht

/-- **Direct finite-dimensional weak convergence of `empiricalGammaGHProcess` to any
`IsGammaGHLevyProcess`**: for `0 = t 0 < t 1 < ⋯ < t k ≤ T`, `empiricalFDDProbMeasure` converges
weakly in `ProbabilityMeasure (Fin k → ℝ)` to the finite-dimensional law of `Y`. -/
theorem IsGammaGHLevyProcess.tendsto_empiricalFDDProbMeasure
    {Ω_lim : Type*} [MeasurableSpace Ω_lim] {P_lim : Measure Ω_lim}
    {Y : ℝ → Ω_lim → ℝ} {a b μ σ T : ℝ} (hY : IsGammaGHLevyProcess P_lim Y a b μ σ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, ℕ → Ω n → ℝ} {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n)) :
    let := hY.isProbabilityMeasure
    Tendsto (fun n ↦ empiricalFDDProbMeasure (P n) T n (X n) t) atTop
      (𝓝 ((P_lim.map (fun ω (j : Fin k) ↦ Y (t j.succ) ω)).toProbabilityMeasure)) := by
  let := hY.isProbabilityMeasure
  have hlim := Papers.arxiv_2212_06268.tendsto_empiricalFDDProbMeasure
    hY.a_pos hY.b_pos hY.sigma_pos ht0 ht htT hrow
  have htarget : (⟨(Measure.pi fun j : Fin k ↦
        gammaGHMeasure (a * (t j.succ - t j.castSucc)) b (μ * (t j.succ - t j.castSucc)) σ).map
        cumSumVec,
      by let := isProbabilityMeasure_pi_gammaGHMeasure μ hY.a_pos hY.b_pos hY.sigma_pos ht
         infer_instance⟩ : ProbabilityMeasure (Fin k → ℝ)) =
      (P_lim.map (fun ω (j : Fin k) ↦ Y (t j.succ) ω)).toProbabilityMeasure :=
    Subtype.ext (hY.map_cumSumVec_pi_eq_map_fdd ht0 ht)
  rwa [htarget] at hlim

/-- For `0 < a`, `0 < b`, and `0 < σ`, `canonicalGammaGHLaw a b σ` is a probability measure. -/
theorem isProbabilityMeasure_canonicalGammaGHLaw {a b σ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    IsProbabilityMeasure (canonicalGammaGHLaw a b σ) :=
  (isGammaGHLevyProcess_canonicalGammaGHProcess 0 ha hb hσ).isProbabilityMeasure

/-- Direct finite-dimensional weak convergence of `empiricalFDDProbMeasure` to the canonical càdlàg
realization `canonicalGammaGHProcess a b μ σ`. -/
theorem tendsto_empiricalFDDProbMeasure_to_canonicalGammaGHProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {a b μ σ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ)
    {X : ∀ n, ℕ → Ω n → ℝ} {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalGammaGHRow (P n) a b μ σ T n (X n)) :
    let := isProbabilityMeasure_canonicalGammaGHLaw ha hb hσ
    Tendsto (fun n ↦ empiricalFDDProbMeasure (P n) T n (X n) t) atTop
      (𝓝 (((canonicalGammaGHLaw a b σ).map
        (fun ω (j : Fin k) ↦
          canonicalGammaGHProcess a b μ σ (t j.succ) ω)).toProbabilityMeasure)) :=
  (isGammaGHLevyProcess_canonicalGammaGHProcess μ ha hb hσ).tendsto_empiricalFDDProbMeasure
    ht0 ht htT hrow

/-- Identification of the `cumSumVec` pushforward of product Gaussian increment laws with the
finite-dimensional marginal law of `stdBrownianProcess` under `stdWienerInfinitePi`. -/
theorem map_cumSumVec_pi_gaussianReal_eq_map_stdBrownianProcess
    {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) :
    (Measure.pi fun j : Fin k ↦
        ProbabilityTheory.gaussianReal 0 (t j.succ - t j.castSucc).toNNReal).map cumSumVec =
      ProbabilityTheory.stdWienerInfinitePi.map
        (fun ω (j : Fin k) ↦ stdBrownianProcess (t j.succ) ω) :=
  hasLevyMarginalLaws_stdBrownianProcess.map_cumSumVec_pi_eq_map_fdd ht0 ht

/-- **Direct finite-dimensional weak convergence of `empiricalBrownianProcess` to
`stdBrownianProcess`**: for `0 = t 0 < t 1 < ⋯ < t k ≤ T`, `empiricalBrownianFDDProbMeasure`
converges weakly in `ProbabilityMeasure (Fin k → ℝ)` to the finite-dimensional law of
`stdBrownianProcess` under `ProbabilityTheory.stdWienerInfinitePi`. -/
theorem tendsto_empiricalBrownianFDDProbMeasure_to_stdBrownianProcess
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {T : ℝ} {Z : ∀ n, ℕ → Ω n → ℝ} {k : ℕ} {t : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (htT : t (Fin.last k) ≤ T)
    (hrow : ∀ n, 1 ≤ n → IsEmpiricalBrownianRow (P n) T n (Z n)) :
    Tendsto (fun n ↦ empiricalBrownianFDDProbMeasure (P n) T n (Z n) t) atTop
      (𝓝 ((ProbabilityTheory.stdWienerInfinitePi.map
        (fun ω (j : Fin k) ↦ stdBrownianProcess (t j.succ) ω)).toProbabilityMeasure)) := by
  have hlim := tendsto_empiricalBrownianFDDProbMeasure ht0 ht htT hrow
  have htarget : (⟨(Measure.pi fun j : Fin k ↦
        ProbabilityTheory.gaussianReal 0 (t j.succ - t j.castSucc).toNNReal).map cumSumVec,
      inferInstance⟩ : ProbabilityMeasure (Fin k → ℝ)) =
      (ProbabilityTheory.stdWienerInfinitePi.map
        (fun ω (j : Fin k) ↦ stdBrownianProcess (t j.succ) ω)).toProbabilityMeasure :=
    Subtype.ext (map_cumSumVec_pi_gaussianReal_eq_map_stdBrownianProcess ht0 ht)
  rwa [htarget] at hlim

/-! ### 5. Concrete joint non-vacuity benchmark (`a = 1, b = 1, μ = 1, σ = 1 / 2, T = 1`) -/

/-- **Joint concrete benchmark** at `a = 1, b = 1, μ = 1, σ = 1 / 2, T = 1` on
`canonicalGammaGHProcess 1 1 1 (1 / 2)` along `uniformIntervalPartition one_pos` and
`canonicalEmpiricalLaw 1 1 1 (1 / 2) 1`, simultaneously witnessing:
1. `ProbabilityTheory.IsLevyProcess` and `IsGammaGHLevyProcess`;
2. `BoundedVariationOn` and `HasAsymptoticBoundedVariation` on `Set.Icc 0 1` almost surely, with
   `P(V_1 < ∞) = 1`;
3. `L^2` non-convergence of `partitionQuadVar` along `uniformIntervalPartition one_pos` to any
   constant `c : ℝ`;
4. Finite-dimensional weak convergence of `empiricalFDDProbMeasure` on every strictly increasing
   grid `0 = t 0 < t 1 < ⋯ < t k ≤ 1` directly to the finite-dimensional law of
   `canonicalGammaGHProcess 1 1 1 (1 / 2)`. -/
theorem gammaGH_main_results_benchmark :
    let P_lim := canonicalGammaGHLaw 1 1 (1 / 2)
    let Y := canonicalGammaGHProcess 1 1 1 (1 / 2)
    let := isProbabilityMeasure_canonicalGammaGHLaw one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (ProbabilityTheory.IsLevyProcess P_lim Y ∧ IsGammaGHLevyProcess P_lim Y 1 1 1 (1 / 2)) ∧
    ((∀ᵐ ω ∂P_lim,
        BoundedVariationOn (fun t ↦ Y t ω) (Set.Icc 0 1) ∧
          HasAsymptoticBoundedVariation (fun t ↦ Y t ω) 1) ∧
      P_lim {ω | totalVariationSup (fun t ↦ Y t ω) 1 < ⊤} = 1) ∧
    (∀ c : ℝ, ¬ Tendsto (fun m ↦
        ∫ ω, (partitionQuadVar (fun t ↦ Y t ω) (uniformIntervalPartition one_pos m) - c) ^ 2
          ∂P_lim) atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 → StrictMono t → t (Fin.last k) ≤ 1 →
      Tendsto (fun n ↦ empiricalFDDProbMeasure (canonicalEmpiricalLaw 1 1 1 (1 / 2) 1 n) 1 n
          canonicalEmpiricalRow t) atTop
        (𝓝 ((P_lim.map (fun ω (j : Fin k) ↦ Y (t j.succ) ω)).toProbabilityMeasure))) := by
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have hL := isLevyProcess_canonicalGammaGHProcess 1 one_pos one_pos hσ
  have hY := isGammaGHLevyProcess_canonicalGammaGHProcess 1 one_pos one_pos hσ
  have hunif := isVanishingPartitionSeq_uniformIntervalPartition one_pos
  have hdich := gammaGH_vs_brownian_dichotomy 1 one_pos one_pos hσ
    (isVanishingPartitionSeq_iff.mp hunif).2
  exact ⟨⟨hL, hY⟩, hdich.1, hdich.2.2.2, fun k t ht0 ht ht1 ↦
    hY.tendsto_empiricalFDDProbMeasure ht0 ht ht1 fun _ hn ↦
      isEmpiricalGammaGHRow_canonical 1 one_pos one_pos hσ one_pos hn⟩

end Papers.arxiv_2212_06268

end
