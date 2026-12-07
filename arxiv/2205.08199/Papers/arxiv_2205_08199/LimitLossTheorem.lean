module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Amani, Simone Bombari,
   Marco Mondelli, Rattana Pukdee, Stefano Rini, "Sharp asymptotics on the compression of
   two-layer neural networks", arXiv:2205.08199 (v4), https://arxiv.org/abs/2205.08199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08199.Defs
public import Papers.arxiv_2205_08199.LinearAndQuadraticTerms
public import Papers.arxiv_2205_08199.ScalingOptimization

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian

/-!
# Convergence to the Limit Loss and Limit Objective Reduction

Formalizes the Hoeffding concentration bound for the constant Hermite term, the Taylor-series
error decomposition of the cross-correlation vector, the uniform high-probability convergence of
the population $L^2$ loss to the asymptotic limit loss, and the unconditional Moore–Penrose
minimization of the limit loss reducing compressed-weight optimization to the target-independent
limit objective for `arXiv:2205.08199v4` (Section IV).

## Main declarations

* `constant_term_avg_tail`, `constant_term_tail`, `constant_term_prob_ge`: Hoeffding concentration
  bounds for the zero-order target-coefficient average.
* `crossCorrelationVec_apply_eq_taylor`, `abs_crossCorrelationVec_sub_le_taylor_terms`,
  `abs_kernelMatrix_avg_sub_le_taylor_terms`, `higherOrderTaylor_abs_le`: Taylor-series
  decomposition of `[s]_i - μ_a / (2π)` and geometric upper bound on the even-order remainder.
* `approxError`, `approxError_def`, `approxError_nonneg`, `populationLoss_sub_limitLoss_eq`,
  `abs_dotProduct_crossCorrelationVec_sub_le`, `abs_populationLoss_sub_limitLoss_le`.
* `bddAbove_abs_crossCorrelationVec_sub_image`, `sSup_abs_crossCorrelationVec_sub_le_iff`,
  `bddAbove_abs_populationLoss_sub_limitLoss_image`,
  `sSup_abs_populationLoss_sub_limitLoss_le_iff`.
* `crossCorrelationVec_approx_prob_ge`, `crossCorrelationVec_approx_sSup_prob_ge`,
  `populationLoss_sub_limitLoss_prob_ge`, `populationLoss_sub_limitLoss_sSup_prob_ge`,
  `limitLoss_convergence_prob_ge`, `limitLoss_convergence_sSup_prob_ge`,
  `exists_limitLoss_convergence_prob_ge`, `exists_limitLoss_convergence_sSup_prob_ge`,
  `limitLoss_convergence_uniform_prob_ge`, `exists_limitLoss_convergence_uniform_prob_ge`,
  `populationLoss_opt_gap_of_limitLoss_le`, `populationLoss_opt_gap_prob_ge`.
* `integral_relu_inner_stdGaussian`, `dotProduct_one_eq_zero_of_mulVec_eq_zero`,
  `mem_range_toEuclideanLin_one`, `kernelMatrix_mulVec_covariancePseudoInverse_one`,
  `kernelMatrix_mulVec_inv_smul_optimalLimitScaling`, `convexOn_limitLoss`,
  `limitLoss_sub_optimalLimitScaling`, `limitLoss_optimalLimitScaling_le`,
  `isMinOn_limitLoss_optimalLimitScaling`, `limitLoss_eq_optimalLimitScaling_iff`,
  `limitLoss_optimalLimitScaling_eq`, `limitLoss_optimalLimitScaling_le_iff_limitObjective_ge`,
  `isMinOn_limitLoss_optimalLimitScaling_iff_isMaxOn_limitObjective`.

## Source correspondence

From `arxiv_version1.tex` (`arXiv:2205.08199v4`), Section IV:

* `eq:bd1`: `constant_term_avg_tail`, `constant_term_tail`, `constant_term_prob_ge`.
* `eq:bd3` and preceding Taylor decomposition: `crossCorrelationVec_apply_eq_taylor`,
  `abs_crossCorrelationVec_sub_le_taylor_terms`, `abs_kernelMatrix_avg_sub_le_taylor_terms`,
  `higherOrderTaylor_abs_le`.
* Theorem 1 (`lem:approx sv`, `eq:approx sv`, `eq:approx l`, `eq:diffloss`, and the subsequent
  limit-loss optimization-gap consequence): `approxError`, `crossCorrelationVec_approx_prob_ge`,
  `crossCorrelationVec_approx_sSup_prob_ge`, `populationLoss_sub_limitLoss_prob_ge`,
  `populationLoss_sub_limitLoss_sSup_prob_ge`, `limitLoss_convergence_prob_ge`,
  `limitLoss_convergence_sSup_prob_ge`, `exists_limitLoss_convergence_prob_ge`,
  `exists_limitLoss_convergence_sSup_prob_ge`, `limitLoss_convergence_uniform_prob_ge`,
  `exists_limitLoss_convergence_uniform_prob_ge`, `populationLoss_opt_gap_of_limitLoss_le`,
  `populationLoss_opt_gap_prob_ge`.
* `eq:optimal b when g fixed2`, `eq:vec loss simple2`, `eqn:simpleobj`:
  `integral_relu_inner_stdGaussian`, `dotProduct_one_eq_zero_of_mulVec_eq_zero`,
  `mem_range_toEuclideanLin_one`, `kernelMatrix_mulVec_covariancePseudoInverse_one`,
  `limitLoss_sub_optimalLimitScaling`, `limitLoss_optimalLimitScaling_le`,
  `limitLoss_optimalLimitScaling_eq`, `limitLoss_optimalLimitScaling_le_iff_limitObjective_ge`,
  `isMinOn_limitLoss_optimalLimitScaling_iff_isMaxOn_limitObjective`.

## Formalization Notes

None in Theorem 1 (`lem:approx sv`) or the limit-loss reduction: combining the repaired
universal-constant quadratic bound `quadratic_term_prob_ge` with the deterministic bound
`quadratic_term_deterministic_le` recovers the exact universal-constant rate `approxError`
without extra hypotheses. All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08199

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

/-! ### Hoeffding Concentration Bound for the Zero-Order Term -/

section HoeffdingTerm

/-- Hoeffding tail bound for the empirical average of i.i.d. bounded target coefficients: for
`0 < N` and `0 ≤ t`, `P(|N⁻¹ ∑ n, a n - μa| ≥ t A / √N) ≤ 2 exp(-t² / 2)`. -/
theorem constant_term_avg_tail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
    (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {A μa t : ℝ} (ht : 0 ≤ t)
    {w : Fin N → Ω → E} {a : Fin N → Ω → ℝ} (ha : IsBoundedTargetCoeffs P A μa w a) :
    P.real {ω | t * A / Real.sqrt N ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω - μa|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hApos : 0 < A := ha.A_pos hN
  let X : Fin N → Ω → ℝ := fun n ω ↦ a n ω - μa
  let c : ℝ≥0 := ⟨A ^ 2, sq_nonneg A⟩
  have hc_eq : ((‖A - -A‖₊ / 2) ^ 2 : ℝ≥0) = c := by
    apply NNReal.eq
    push_cast
    change (‖A - -A‖ / 2) ^ 2 = A ^ 2
    rw [sub_neg_eq_add, ← two_mul,
      Real.norm_of_nonneg (mul_nonneg zero_le_two ha.A_nonneg)]
    ring
  have hX_indep : iIndepFun X P :=
    ha.iIndepFun.comp (fun _ x ↦ x - μa) (fun _ ↦ measurable_id.sub_const μa)
  have hX_neg_indep : iIndepFun (fun n ω ↦ -X n ω) P :=
    hX_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hX_sg (n : Fin N) : HasSubgaussianMGF (X n) c P := by
    have hmem : ∀ᵐ ω ∂P, a n ω ∈ Set.Icc (-A) A :=
      Filter.Eventually.of_forall fun ω ↦ abs_le.mp (ha.abs_le n ω)
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (ha.measurable n).aemeasurable hmem
    rwa [ha.integral_eq n, hc_eq] at hsg
  have hX_neg_sg (n : Fin N) : HasSubgaussianMGF (fun ω ↦ -X n ω) c P := (hX_sg n).neg
  let ε : ℝ := t * A * Real.sqrt N
  have hε : 0 ≤ ε := by positivity
  have hexp_eq : -ε ^ 2 / (2 * ↑(∑ _n : Fin N, c)) = -t ^ 2 / 2 := by
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change -(t * A * Real.sqrt N) ^ 2 / (2 * ((N : ℝ) * A ^ 2)) = -t ^ 2 / 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le]
    field_simp [hNpos.ne', hApos.ne']
  have hpos_tail : P.real {ω | ε ≤ ∑ n : Fin N, X n ω} ≤ Real.exp (-t ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep (s := Finset.univ)
      (fun n _ ↦ hX_sg n) hε
    rwa [hexp_eq] at h
  have hneg_tail : P.real {ω | ε ≤ ∑ n : Fin N, -X n ω} ≤ Real.exp (-t ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_neg_indep (s := Finset.univ)
      (fun n _ ↦ hX_neg_sg n) hε
    rwa [hexp_eq] at h
  have hsub : {ω | t * A / Real.sqrt N ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω - μa|} ⊆
      {ω | ε ≤ ∑ n : Fin N, X n ω} ∪ {ω | ε ≤ ∑ n : Fin N, -X n ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have havg : (N : ℝ)⁻¹ * ∑ n : Fin N, a n ω - μa = (N : ℝ)⁻¹ * ∑ n : Fin N, X n ω := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hNpos.ne']
    rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hNpos)] at hω
    have hmul : (N : ℝ) * (t * A / Real.sqrt N) ≤ |∑ n : Fin N, X n ω| := by
      have h1 := mul_le_mul_of_nonneg_left hω hNpos.le
      rwa [mul_inv_cancel_left₀ hNpos.ne'] at h1
    have hε_eq : (N : ℝ) * (t * A / Real.sqrt N) = ε := by
      dsimp only [ε]
      apply mul_right_cancel₀ hsqNpos.ne'
      calc (N : ℝ) * (t * A / Real.sqrt N) * Real.sqrt N
          = (N : ℝ) * (t * A) * (Real.sqrt N / Real.sqrt N) := by ring
        _ = (N : ℝ) * (t * A) := by rw [div_self hsqNpos.ne', mul_one]
        _ = (Real.sqrt N * Real.sqrt N) * (t * A) := by rw [Real.mul_self_sqrt hNpos.le]
        _ = t * A * Real.sqrt N * Real.sqrt N := by ring
    rw [hε_eq] at hmul
    rcases le_abs'.mp hmul with hneg | hpos
    · right
      rw [Finset.sum_neg_distrib]
      linarith
    · left
      exact hpos
  calc P.real {ω | t * A / Real.sqrt N ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω - μa|}
      ≤ P.real ({ω | ε ≤ ∑ n : Fin N, X n ω} ∪ {ω | ε ≤ ∑ n : Fin N, -X n ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ε ≤ ∑ n : Fin N, X n ω} + P.real {ω | ε ≤ ∑ n : Fin N, -X n ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / 2) + Real.exp (-t ^ 2 / 2) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-t ^ 2 / 2) := by ring

/-- Hoeffding tail bound for the `(2π)⁻¹`-scaled zero-order Hermite term: for `0 < N` and `0 ≤ t`,
`P(|N⁻¹ ∑ n, a n / (2π) - μa / (2π)| ≥ t A / (2π √N)) ≤ 2 exp(-t² / 2)`. -/
theorem constant_term_tail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
    (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {A μa t : ℝ} (ht : 0 ≤ t)
    {w : Fin N → Ω → E} {a : Fin N → Ω → ℝ} (ha : IsBoundedTargetCoeffs P A μa w a) :
    P.real {ω | t * A / (2 * Real.pi * Real.sqrt N) ≤
        |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsqN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  refine (measureReal_mono fun ω hω ↦ ?_).trans (constant_term_avg_tail hN ht ha)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdiv : (N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi) =
      ((N : ℝ)⁻¹ * ∑ n : Fin N, a n ω - μa) / (2 * Real.pi) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [hdiv, abs_div, abs_of_pos h2pi] at hω
  have hmul := mul_le_mul_of_nonneg_left hω h2pi.le
  rw [mul_div_cancel₀ _ h2pi.ne'] at hmul
  have heq : 2 * Real.pi * (t * A / (2 * Real.pi * Real.sqrt N)) = t * A / Real.sqrt N := by
    field_simp [h2pi.ne', hsqN.ne']
  rwa [heq] at hmul

/-- High-probability form of the Hoeffding bound for the `(2π)⁻¹`-scaled zero-order Hermite
term. -/
theorem constant_term_prob_ge {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {N : ℕ}
    (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {A μa t : ℝ} (ht : 0 ≤ t)
    {w : Fin N → Ω → E} {a : Fin N → Ω → ℝ} (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 2 * Real.exp (-t ^ 2 / 2) ≤
      P.real {ω | |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)| ≤
        t * A / (2 * Real.pi * Real.sqrt N)} := by
  let G : Set Ω := {ω | |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)| ≤
    t * A / (2 * Real.pi * Real.sqrt N)}
  have hcompl : Gᶜ ⊆ {ω | t * A / (2 * Real.pi * Real.sqrt N) ≤
      |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)|} := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_le] at hω
    exact hω.le
  have htail : P.real Gᶜ ≤ 2 * Real.exp (-t ^ 2 / 2) :=
    (measureReal_mono hcompl).trans (constant_term_tail hN ht ha)
  have hunion : (1 : ℝ) ≤ P.real G + P.real Gᶜ := by
    have h := measureReal_union_le (μ := P) G Gᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith

end HoeffdingTerm

/-! ### Taylor-Series Decomposition of the Cross-Correlation Vector -/

section TaylorDecomposition

/-- Coordinatewise Taylor expansion of `crossCorrelationVec` for unit weight vectors into
zero-order, linear, and higher-order even Hermite terms. -/
theorem crossCorrelationVec_apply_eq_taylor {d M N : ℕ} (a : Fin N → ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} {w : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin M}
    (hv : ‖v i‖ = 1) (hw : ∀ n, ‖w n‖ = 1) :
    crossCorrelationVec a v w i =
      (N : ℝ)⁻¹ * ∑ n : Fin N, a n / (2 * Real.pi) +
        (N : ℝ)⁻¹ * ∑ n : Fin N, 1 / 4 * a n * ⟪v i, w n⟫_ℝ +
        (N : ℝ)⁻¹ * ∑ n : Fin N,
          a n * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v i, w n⟫_ℝ ^ (2 * (k + 1)) := by
  rw [crossCorrelationVec_apply_eq_sum]
  have hterm (n : Fin N) :
      kernelMatrix v w i n * a n =
        a n / (2 * Real.pi) + 1 / 4 * a n * ⟪v i, w n⟫_ℝ +
          a n * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v i, w n⟫_ℝ ^ (2 * (k + 1)) := by
    rw [kernelMatrix_apply_eq_tsum hv (hw n)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- Triangle-inequality decomposition of `|crossCorrelationVec a v w i - μa / (2π)|` into the
zero-order (`T₁`), linear (`T₂`), and higher-order even (`T₃`) Taylor error terms. -/
theorem abs_crossCorrelationVec_sub_le_taylor_terms {d M N : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} {w : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin M}
    (hv : ‖v i‖ = 1) (hw : ∀ n, ‖w n‖ = 1) :
    |crossCorrelationVec a v w i - μa / (2 * Real.pi)| ≤
      |(N : ℝ)⁻¹ * ∑ n : Fin N, a n / (2 * Real.pi) - μa / (2 * Real.pi)| +
        1 / 4 * |(N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v i, w n⟫_ℝ| +
        |(N : ℝ)⁻¹ * ∑ n : Fin N,
          a n * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v i, w n⟫_ℝ ^ (2 * (k + 1))| := by
  rw [crossCorrelationVec_apply_eq_taylor a hv hw]
  set t1 : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, a n / (2 * Real.pi) - μa / (2 * Real.pi)
  set t2 : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v i, w n⟫_ℝ
  set t3 : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N,
    a n * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v i, w n⟫_ℝ ^ (2 * (k + 1))
  have hlin : (N : ℝ)⁻¹ * ∑ n : Fin N, 1 / 4 * a n * ⟪v i, w n⟫_ℝ = 1 / 4 * t2 := by
    dsimp only [t2]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hsplit : (N : ℝ)⁻¹ * ∑ n : Fin N, a n / (2 * Real.pi) +
      (N : ℝ)⁻¹ * ∑ n : Fin N, 1 / 4 * a n * ⟪v i, w n⟫_ℝ + t3 - μa / (2 * Real.pi) =
      (t1 + 1 / 4 * t2) + t3 := by
    rw [hlin]
    dsimp only [t1]
    ring
  rw [hsplit]
  calc |(t1 + 1 / 4 * t2) + t3|
      ≤ |t1 + 1 / 4 * t2| + |t3| := abs_add_le _ _
    _ ≤ |t1| + |1 / 4 * t2| + |t3| := by linarith [abs_add_le t1 (1 / 4 * t2)]
    _ = |t1| + 1 / 4 * |t2| + |t3| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-- Single-vector form of the Taylor-series triangle-inequality decomposition for a unit direction
`v : EuclideanSpace ℝ (Fin d)`. -/
theorem abs_kernelMatrix_avg_sub_le_taylor_terms {d N : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hw : ∀ n, ‖w n‖ = 1) :
    |(N : ℝ)⁻¹ * ∑ n : Fin N, kernelMatrix (fun _ : Fin 1 ↦ v) w 0 n * a n -
        μa / (2 * Real.pi)| ≤
      |(N : ℝ)⁻¹ * ∑ n : Fin N, a n / (2 * Real.pi) - μa / (2 * Real.pi)| +
        1 / 4 * |(N : ℝ)⁻¹ * ∑ n : Fin N, a n * ⟪v, w n⟫_ℝ| +
        |(N : ℝ)⁻¹ * ∑ n : Fin N,
          a n * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v, w n⟫_ℝ ^ (2 * (k + 1))| := by
  rw [← crossCorrelationVec_apply_eq_sum]
  exact abs_crossCorrelationVec_sub_le_taylor_terms μa a (i := 0) hv hw

/-- Exact sharp bound on the higher-order Taylor remainder `T₃` in terms of the quadratic average
`N⁻¹ ∑ n, |a n| ⟪v, w n⟫²`, with sharp constant `∑' k, c_{k+1} = 1 / 4 - 1 / (2π)`. -/
theorem higherOrderTaylor_abs_le {d N : ℕ} (a : Fin N → ℝ)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hw : ∀ n, ‖w n‖ = 1) :
    |(N : ℝ)⁻¹ * ∑ n : Fin N,
        a n * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v, w n⟫_ℝ ^ (2 * (k + 1))| ≤
      (1 / 4 - 1 / (2 * Real.pi)) * ((N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * ⟪v, w n⟫_ℝ ^ 2) := by
  let S : Fin N → ℝ := fun n ↦
    ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v, w n⟫_ℝ ^ (2 * (k + 1))
  have hS_nonneg (n : Fin N) : 0 ≤ S n := by
    refine tsum_nonneg fun k ↦ mul_nonneg (Real.reluKernelCoeff_nonneg _) ?_
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hS_le (n : Fin N) : S n ≤ (1 / 4 - 1 / (2 * Real.pi)) * ⟪v, w n⟫_ℝ ^ 2 := by
    have habs : |⟪v, w n⟫_ℝ| ≤ 1 := by
      calc |⟪v, w n⟫_ℝ| ≤ ‖v‖ * ‖w n‖ := abs_real_inner_le_norm v (w n)
        _ = 1 := by rw [hv, hw n, mul_one]
    have hsq_le : ⟪v, w n⟫_ℝ ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hterm_le (k : ℕ) :
        Real.reluKernelCoeff (k + 1) * ⟪v, w n⟫_ℝ ^ (2 * (k + 1)) ≤
          Real.reluKernelCoeff (k + 1) * ⟪v, w n⟫_ℝ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.reluKernelCoeff_nonneg _)
      rw [pow_mul, pow_succ']
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) hsq_le)
    have hsum1 := (summable_reluKernelCoeff_mul_inner_pow hv (hw n)).hasSum
    have hsum2 := (Real.summable_reluKernelCoeff.mul_right (⟪v, w n⟫_ℝ ^ 2)).hasSum
    calc S n ≤ ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪v, w n⟫_ℝ ^ 2 :=
          hasSum_le hterm_le hsum1 hsum2
      _ = (∑' k : ℕ, Real.reluKernelCoeff (k + 1)) * ⟪v, w n⟫_ℝ ^ 2 := tsum_mul_right
      _ = (1 / 4 - 1 / (2 * Real.pi)) * ⟪v, w n⟫_ℝ ^ 2 := by rw [Real.tsum_reluKernelCoeff]
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  calc |(N : ℝ)⁻¹ * ∑ n : Fin N, a n * S n|
      = (N : ℝ)⁻¹ * |∑ n : Fin N, a n * S n| := by rw [abs_mul, abs_of_nonneg hNinv]
    _ ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, |a n * S n| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hNinv
    _ = (N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * S n := by
        congr 1
        exact Finset.sum_congr rfl fun n _ ↦ by rw [abs_mul, abs_of_nonneg (hS_nonneg n)]
    _ ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * ((1 / 4 - 1 / (2 * Real.pi)) * ⟪v, w n⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hS_le n) (abs_nonneg _)) hNinv
    _ = (1 / 4 - 1 / (2 * Real.pi)) * ((N : ℝ)⁻¹ * ∑ n : Fin N, |a n| * ⟪v, w n⟫_ℝ ^ 2) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring

end TaylorDecomposition

/-! ### High-Probability Convergence to the Limit Loss -/

section ConvergenceToLimitLoss

/-- Asymptotic approximation error rate `C * A * (σW² / d + t * (1 + σW) / √N)`. -/
def approxError (C : ℝ) (N d : ℕ) (A σW t : ℝ) : ℝ :=
  C * A * (σW ^ 2 / (d : ℝ) + t * (1 + σW) / Real.sqrt N)

/-- Definitional expansion of `approxError`. -/
theorem approxError_def (C : ℝ) (N d : ℕ) (A σW t : ℝ) :
    approxError C N d A σW t = C * A * (σW ^ 2 / (d : ℝ) + t * (1 + σW) / Real.sqrt N) := by rfl

/-- Nonnegativity of `approxError` for nonnegative parameters. -/
theorem approxError_nonneg {C : ℝ} (hC : 0 ≤ C) (N d : ℕ) {A σW t : ℝ}
    (hA : 0 ≤ A) (hσW : 0 ≤ σW) (ht : 0 ≤ t) :
    0 ≤ approxError C N d A σW t := by
  rw [approxError_def]
  positivity

/-- Exact identity expressing `populationLoss - limitLoss` solely in terms of the deviation of
`crossCorrelationVec` from `(μa / (2π)) • 1`. -/
theorem populationLoss_sub_limitLoss_eq {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w b v - limitLoss μa a w b v =
      -(2 / (M : ℝ)) * (b ⬝ᵥ crossCorrelationVec a v w - (μa / (2 * Real.pi)) * (b ⬝ᵥ 1)) := by
  rw [populationLoss_eq_quadForm, limitLoss_def]
  ring

/-- Deterministic inner-product error bound `|b ⬝ᵥ s - b ⬝ᵥ ((μa / (2π)) • 1)| ≤ M * B * E` under
coordinatewise amplitude bounds `|b m| ≤ B` and `|s m - μa / (2π)| ≤ E`. -/
theorem abs_dotProduct_crossCorrelationVec_sub_le {d N M : ℕ} {μa B E : ℝ}
    (hB : 0 ≤ B) (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (b : Fin M → ℝ) (hb : ∀ m, |b m| ≤ B) (v : Fin M → EuclideanSpace ℝ (Fin d))
    (hs : ∀ m, |crossCorrelationVec a v w m - μa / (2 * Real.pi)| ≤ E) :
    |b ⬝ᵥ crossCorrelationVec a v w - b ⬝ᵥ ((μa / (2 * Real.pi)) • (1 : Fin M → ℝ))| ≤
      (M : ℝ) * B * E := by
  have hdiff : b ⬝ᵥ crossCorrelationVec a v w - b ⬝ᵥ ((μa / (2 * Real.pi)) • (1 : Fin M → ℝ)) =
      ∑ m : Fin M, b m * (crossCorrelationVec a v w m - μa / (2 * Real.pi)) := by
    simp only [dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      ← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  calc |∑ m : Fin M, b m * (crossCorrelationVec a v w m - μa / (2 * Real.pi))|
      ≤ ∑ m : Fin M, |b m * (crossCorrelationVec a v w m - μa / (2 * Real.pi))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin M, |b m| * |crossCorrelationVec a v w m - μa / (2 * Real.pi)| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ _m : Fin M, B * E :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul (hb m) (hs m) (abs_nonneg _) hB
    _ = (M : ℝ) * B * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Deterministic loss-approximation bound `|populationLoss - limitLoss| ≤ 2 * B * E` under
coordinatewise amplitude bounds `|b m| ≤ B` and `|s m - μa / (2π)| ≤ E`. -/
theorem abs_populationLoss_sub_limitLoss_le {d N M : ℕ} {μa B E : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (b : Fin M → ℝ) (hb : ∀ m, |b m| ≤ B) (v : Fin M → EuclideanSpace ℝ (Fin d))
    (hs : ∀ m, |crossCorrelationVec a v w m - μa / (2 * Real.pi)| ≤ E) :
    |populationLoss a w b v - limitLoss μa a w b v| ≤ 2 * B * E := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [populationLoss_sub_limitLoss_eq]
    simp only [Nat.cast_zero, div_zero, neg_zero, zero_mul, abs_zero]
    positivity
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [populationLoss_sub_limitLoss_eq]
    have hdot_eq : (μa / (2 * Real.pi)) * (b ⬝ᵥ 1) =
        b ⬝ᵥ ((μa / (2 * Real.pi)) • (1 : Fin M → ℝ)) := by
      rw [dotProduct_smul, smul_eq_mul]
    rw [hdot_eq, abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two hMpos)]
    calc 2 / (M : ℝ) * |b ⬝ᵥ crossCorrelationVec a v w -
            b ⬝ᵥ ((μa / (2 * Real.pi)) • (1 : Fin M → ℝ))|
        ≤ 2 / (M : ℝ) * ((M : ℝ) * B * E) :=
          mul_le_mul_of_nonneg_left
            (abs_dotProduct_crossCorrelationVec_sub_le hB a w b hb v hs) (by positivity)
      _ = 2 * B * E := by field_simp [hMpos.ne']

private lemma unitFamily_nonempty {d : ℕ} (hd : 0 < d) (M : ℕ) :
    {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}.Nonempty :=
  ⟨fun _ ↦ EuclideanSpace.single ⟨0, hd⟩ 1, fun _ ↦ by simp [PiLp.norm_single]⟩

private lemma abs_crossCorrelationVec_sub_le_deterministic {d M N : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} {w : Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m, ‖v m‖ = 1) (hw : ∀ n, ‖w n‖ = 1) (i : Fin M) :
    |crossCorrelationVec a v w i - μa / (2 * Real.pi)| ≤
      (N : ℝ)⁻¹ * (∑ n : Fin N, 1 / 2 * |a n|) + |μa / (2 * Real.pi)| := by
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hcs : |crossCorrelationVec a v w i| ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, 1 / 2 * |a n| := by
    rw [crossCorrelationVec_apply_eq_sum, abs_mul, abs_of_nonneg hNinv]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hNinv
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [abs_mul, kernelMatrix_apply_eq_reluArcKernel (hv i) (hw n)]
    have hmem : ⟪v i, w n⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp <| by
      simpa only [hv i, hw n, mul_one] using abs_real_inner_le_norm (v i) (w n)
    exact mul_le_mul_of_nonneg_right (Real.abs_reluArcKernel_le_half_of_mem_Icc hmem) (abs_nonneg _)
  linarith [abs_sub (crossCorrelationVec a v w i) (μa / (2 * Real.pi))]

/-- Every cross-correlation deviation image over `{v | ∀ m, ‖v m‖ = 1}` is bounded above whenever
the target weights have unit norm. -/
theorem bddAbove_abs_crossCorrelationVec_sub_image {d M N : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    {w : Fin N → EuclideanSpace ℝ (Fin d)} (hw : ∀ n, ‖w n‖ = 1) (i : Fin M) :
    BddAbove ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
        |crossCorrelationVec a v w i - μa / (2 * Real.pi)|) ''
      {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) := by
  refine ⟨(N : ℝ)⁻¹ * (∑ n : Fin N, 1 / 2 * |a n|) + |μa / (2 * Real.pi)|, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact abs_crossCorrelationVec_sub_le_deterministic μa a hv hw i

/-- Equivalence between `sSup` bounds and universal bounds over unit-norm compressed weight
families for `|crossCorrelationVec a v w i - μa / (2π)|`. -/
theorem sSup_abs_crossCorrelationVec_sub_le_iff {d M N : ℕ} (hd : 0 < d) (μa : ℝ) (a : Fin N → ℝ)
    {w : Fin N → EuclideanSpace ℝ (Fin d)} (hw : ∀ n, ‖w n‖ = 1) (i : Fin M) (R : ℝ) :
    sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
          |crossCorrelationVec a v w i - μa / (2 * Real.pi)|) ''
        {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤ R ↔
      ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
        |crossCorrelationVec a v w i - μa / (2 * Real.pi)| ≤ R := by
  rw [csSup_le_iff (bddAbove_abs_crossCorrelationVec_sub_image μa a hw i)
    ((unitFamily_nonempty hd M).image _)]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Every loss-difference image over `{v | ∀ m, ‖v m‖ = 1}` is bounded above whenever the target
weights have unit norm. -/
theorem bddAbove_abs_populationLoss_sub_limitLoss_image {d M N : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    {w : Fin N → EuclideanSpace ℝ (Fin d)} (hw : ∀ n, ‖w n‖ = 1) (b : Fin M → ℝ) :
    BddAbove ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
        |populationLoss a w b v - limitLoss μa a w b v|) ''
      {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) := by
  let B₀ : ℝ := ∑ m : Fin M, |b m|
  let E₀ : ℝ := (N : ℝ)⁻¹ * (∑ n : Fin N, 1 / 2 * |a n|) + |μa / (2 * Real.pi)|
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  refine ⟨2 * B₀ * E₀, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact abs_populationLoss_sub_limitLoss_le hB₀ hE₀ a w b
    (fun m ↦ Finset.single_le_sum (fun k _ ↦ abs_nonneg (b k)) (Finset.mem_univ m)) v
    (fun m ↦ abs_crossCorrelationVec_sub_le_deterministic μa a hv hw m)

/-- Equivalence between `sSup` bounds and universal bounds over unit-norm compressed weight
families for `|populationLoss a w b v - limitLoss μa a w b v|`. -/
theorem sSup_abs_populationLoss_sub_limitLoss_le_iff {d M N : ℕ} (hd : 0 < d) (μa : ℝ)
    (a : Fin N → ℝ) {w : Fin N → EuclideanSpace ℝ (Fin d)} (hw : ∀ n, ‖w n‖ = 1)
    (b : Fin M → ℝ) (R : ℝ) :
    sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
          |populationLoss a w b v - limitLoss μa a w b v|) ''
        {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤ R ↔
      ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
        |populationLoss a w b v - limitLoss μa a w b v| ≤ R := by
  rw [csSup_le_iff (bddAbove_abs_populationLoss_sub_limitLoss_image μa a hw b)
    ((unitFamily_nonempty hd M).image _)]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

private lemma probReal_inter_three_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ E₃ : Set Ω} {p₁ p₂ p₃ : ℝ}
    (h1 : P.real E₁ᶜ ≤ p₁) (h2 : P.real E₂ᶜ ≤ p₂) (h3 : 1 - p₃ ≤ P.real E₃) :
    1 - (p₁ + p₂) - p₃ ≤ P.real (E₁ ∩ E₂ ∩ E₃) := by
  have hsub : E₃ ⊆ (E₁ ∩ E₂ ∩ E₃) ∪ E₁ᶜ ∪ E₂ᶜ := fun ω hω ↦ by
    by_cases hω1 : ω ∈ E₁
    · by_cases hω2 : ω ∈ E₂
      · exact Or.inl (Or.inl ⟨⟨hω1, hω2⟩, hω⟩)
      · exact Or.inr hω2
    · exact Or.inl (Or.inr hω1)
  have hunion : P.real E₃ ≤ P.real (E₁ ∩ E₂ ∩ E₃) + P.real E₁ᶜ + P.real E₂ᶜ := by
    have hu1 := measureReal_mono (μ := P) hsub
    have hu2 := measureReal_union_le (μ := P) ((E₁ ∩ E₂ ∩ E₃) ∪ E₁ᶜ) E₂ᶜ
    have hu3 := measureReal_union_le (μ := P) (E₁ ∩ E₂ ∩ E₃) E₁ᶜ
    linarith
  linarith

private lemma prob_bound_nonpos_of_le_four {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ 4) (d : ℕ) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤ 0 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2)]
  have hexp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by norm_num) hhalf
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have ht_sq : -1 ≤ -t ^ 2 / 16 := by nlinarith
  have hexp_le : Real.exp (-1) ≤ Real.exp (-t ^ 2 / 16) := Real.exp_le_exp.mpr ht_sq
  have hpos_d : 0 ≤ 2 * Real.exp (-(d : ℝ)) := by positivity
  linarith

/-- Uniform sphere bound on the single-direction cross-correlation deviation with half-constant
`110`, yielding both the cross-correlation and loss-difference bounds at `C = 220`. -/
private lemma single_sphere_approx_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ}
    (ht : 0 ≤ t) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        |(N : ℝ)⁻¹ * ∑ n : Fin N,
            kernelMatrix (fun _ : Fin 1 ↦ u) (fun n ↦ w n ω) 0 n * a n ω -
          μa / (2 * Real.pi)| ≤ 1 / 2 * approxError 220 N d A σW t} := by
  rcases le_or_gt t 4 with ht4 | ht4
  · exact (prob_bound_nonpos_of_le_four ht ht4 d).trans measureReal_nonneg
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have hsqNpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hA : 0 ≤ A := ha.A_nonneg
    have hσW : 0 ≤ σW := hw.sigmaW_nonneg
    let E₁ : Set Ω := {ω |
      |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)| ≤
        t * A / (2 * Real.pi * Real.sqrt N)}
    let E₂ : Set Ω := {ω | ‖weightedAvgWeight a w ω‖ ≤ t * A * σW / Real.sqrt N}
    let E₃ : Set Ω := {ω | ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪u, w n ω⟫_ℝ ^ 2 ≤
        288 * A * σW ^ 2 * ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹)}
    have hE₁ : P.real E₁ᶜ ≤ 2 * Real.exp (-t ^ 2 / 16) := by
      have hc : E₁ᶜ ⊆ {ω | t * A / (2 * Real.pi * Real.sqrt N) ≤
          |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)|} := fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E₁, not_le] at hω ⊢
        exact hω.le
      refine (measureReal_mono hc).trans ((constant_term_tail hN ht ha).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two
    have hE₂ : P.real E₂ᶜ ≤ 2 * Real.exp (-t ^ 2 / 16) := by
      have hc : E₂ᶜ ⊆ {ω | t * A * σW / Real.sqrt N ≤ ‖weightedAvgWeight a w ω‖} := fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E₂, not_le] at hω ⊢
        exact hω.le
      exact (measureReal_mono hc).trans (linear_term_norm_tail hd hN ht hw ha)
    have hE₃ : 1 - 2 * Real.exp (-(d : ℝ)) ≤ P.real E₃ :=
      quadratic_term_prob_ge hd hN hw ha
    have hinter := probReal_inter_three_ge hE₁ hE₂ hE₃
    rw [show (2 * Real.exp (-t ^ 2 / 16) + 2 * Real.exp (-t ^ 2 / 16)) =
      4 * Real.exp (-t ^ 2 / 16) by ring] at hinter
    refine hinter.trans (measureReal_mono fun ω hω u hu ↦ ?_)
    rcases hω with ⟨⟨hω1, hω2⟩, hω3⟩
    have hw_unit : ∀ n : Fin N, ‖w n ω‖ = 1 := fun n ↦ hw.norm_eq_one n ω
    have hdecomp := abs_kernelMatrix_avg_sub_le_taylor_terms μa (fun n ↦ a n ω) hu hw_unit
    have hT3_raw := higherOrderTaylor_abs_le (fun n ↦ a n ω) hu hw_unit
    set Base : ℝ := σW ^ 2 / (d : ℝ) + t * (1 + σW) / Real.sqrt N
    have hBase_nonneg : 0 ≤ Base := by dsimp only [Base]; positivity
    have h2pi_ge_four : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hT1_le : |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω / (2 * Real.pi) - μa / (2 * Real.pi)| ≤
        A * Base := by
      have h1 : t * A / (2 * Real.pi * Real.sqrt N) ≤ t * A / (1 * Real.sqrt N) := by
        gcongr
        linarith
      have h2 : t * A / (1 * Real.sqrt N) ≤ A * (t * (1 + σW) / Real.sqrt N) := by
        rw [one_mul]
        calc t * A / Real.sqrt N = A * (t * 1 / Real.sqrt N) := by ring
          _ ≤ A * (t * (1 + σW) / Real.sqrt N) := by gcongr; linarith
      have h3 : A * (t * (1 + σW) / Real.sqrt N) ≤ A * Base := by
        dsimp only [Base]
        refine mul_le_mul_of_nonneg_left ?_ hA
        linarith [div_nonneg (sq_nonneg σW) hdpos.le]
      exact hω1.trans (h1.trans (h2.trans h3))
    have hT2_le : 1 / 4 * |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω * ⟪u, w n ω⟫_ℝ| ≤ A * Base := by
      have hR : 0 ≤ t * A * σW / Real.sqrt N := by positivity
      have hlin_u : |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω * ⟪u, w n ω⟫_ℝ| ≤
          t * A * σW / Real.sqrt N :=
        (forall_sphere_abs_avg_inner_le_iff (fun n ↦ a n ω) (fun n ↦ w n ω) hR).mpr
          (by simpa only [E₂, Set.mem_ofPred_eq, weightedAvgWeight_apply] using hω2) u hu
      calc 1 / 4 * |(N : ℝ)⁻¹ * ∑ n : Fin N, a n ω * ⟪u, w n ω⟫_ℝ|
          ≤ 1 / 4 * (t * A * σW / Real.sqrt N) :=
            mul_le_mul_of_nonneg_left hlin_u (by norm_num)
        _ ≤ A * (t * (1 + σW) / Real.sqrt N) := by
            have hnum : 1 / 4 * (t * A * σW) ≤ A * (t * (1 + σW)) := by
              nlinarith [mul_nonneg ht hA, mul_nonneg (mul_nonneg ht hA) hσW]
            calc 1 / 4 * (t * A * σW / Real.sqrt N)
                = (1 / 4 * (t * A * σW)) / Real.sqrt N := by ring
              _ ≤ (A * (t * (1 + σW))) / Real.sqrt N := div_le_div_of_nonneg_right hnum hsqNpos.le
              _ = A * (t * (1 + σW) / Real.sqrt N) := by ring
        _ ≤ A * Base := by
            dsimp only [Base]
            refine mul_le_mul_of_nonneg_left ?_ hA
            linarith [div_nonneg (sq_nonneg σW) hdpos.le]
    let Q : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, |a n ω| * ⟪u, w n ω⟫_ℝ ^ 2
    have hQ_nonneg : 0 ≤ Q :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hQ_det : Q ≤ A := quadratic_term_deterministic_le hN hw ha ω hu
    have hQ_conc : Q ≤ 288 * A * σW ^ 2 *
        ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹) := hω3 u hu
    let α : ℝ := σW / Real.sqrt N
    let β : ℝ := σW / Real.sqrt d
    have hα_nn : 0 ≤ α := by positivity
    have hβ_nn : 0 ≤ β := by positivity
    have hQ_rew : 288 * A * σW ^ 2 *
        ((d : ℝ)⁻¹ + (N : ℝ)⁻¹ + (Real.sqrt ((N : ℝ) * (d : ℝ)))⁻¹) =
        288 * A * (β ^ 2 + α ^ 2 + α * β) := by
      dsimp only [α, β]
      rw [Real.sqrt_mul hNpos.le d, div_pow, div_pow, Real.sq_sqrt hNpos.le,
        Real.sq_sqrt hdpos.le]
      field_simp [hsqNpos.ne', hsqdpos.ne', hNpos.ne', hdpos.ne']
    have hQ_432 : Q ≤ 432 * A * (β ^ 2 + α) := by
      rcases le_or_gt α 1 with hα1 | hα1
      · rw [hQ_rew] at hQ_conc
        have hstep : β ^ 2 + α ^ 2 + α * β ≤ 3 / 2 * (β ^ 2 + α) := by
          nlinarith [sq_nonneg (α - β)]
        calc Q ≤ 288 * A * (β ^ 2 + α ^ 2 + α * β) := hQ_conc
          _ ≤ 288 * A * (3 / 2 * (β ^ 2 + α)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 432 * A * (β ^ 2 + α) := by ring
      · nlinarith [sq_nonneg β]
    have hβ_sq : β ^ 2 = σW ^ 2 / (d : ℝ) := by
      dsimp only [β]
      rw [div_pow, Real.sq_sqrt hdpos.le]
    have hα_le : α ≤ t * (1 + σW) / Real.sqrt N := by
      dsimp only [α]
      refine div_le_div_of_nonneg_right ?_ hsqNpos.le
      nlinarith
    have hT3_le : |(N : ℝ)⁻¹ * ∑ n : Fin N,
        a n ω * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪u, w n ω⟫_ℝ ^ (2 * (k + 1))| ≤
        108 * A * Base := by
      have hcoeff_le : 1 / 4 - 1 / (2 * Real.pi) ≤ 1 / 4 := by
        linarith [div_nonneg zero_le_one Real.two_pi_pos.le]
      calc |(N : ℝ)⁻¹ * ∑ n : Fin N,
              a n ω * ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪u, w n ω⟫_ℝ ^ (2 * (k + 1))|
          ≤ (1 / 4 - 1 / (2 * Real.pi)) * Q := hT3_raw
        _ ≤ 1 / 4 * Q := mul_le_mul_of_nonneg_right hcoeff_le hQ_nonneg
        _ ≤ 1 / 4 * (432 * A * (β ^ 2 + α)) :=
            mul_le_mul_of_nonneg_left hQ_432 (by norm_num)
        _ = 108 * A * (σW ^ 2 / (d : ℝ) + α) := by rw [hβ_sq]; ring
        _ ≤ 108 * A * Base := by
            dsimp only [Base]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc |(N : ℝ)⁻¹ * ∑ n : Fin N,
            kernelMatrix (fun _ : Fin 1 ↦ u) (fun n ↦ w n ω) 0 n * a n ω -
          μa / (2 * Real.pi)|
        ≤ A * Base + A * Base + 108 * A * Base := by
          linarith [hdecomp, hT1_le, hT2_le, hT3_le]
      _ = 1 / 2 * approxError 220 N d A σW t := by
          rw [approxError_def]
          dsimp only [Base]
          ring

/-- High-probability uniform convergence of the cross-correlation vector to `μa / (2π)` over all
unit compressed weight families (`C = 220`, universal-unit-family form). -/
theorem crossCorrelationVec_approx_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ}
    (ht : 0 ≤ t) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    (M : ℕ) (i : Fin M) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
        |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i - μa / (2 * Real.pi)| ≤
          approxError 220 N d A σW t} := by
  have herr_nn := approxError_nonneg (by norm_num : (0 : ℝ) ≤ 220) N d
    ha.A_nonneg hw.sigmaW_nonneg ht
  refine (single_sphere_approx_prob_ge hd hN ht hw ha).trans (measureReal_mono fun ω hω v hv ↦ ?_)
  have hi := hω (v i) (hv i)
  rw [crossCorrelationVec_apply_eq_sum]
  have hmat : (∑ n : Fin N, kernelMatrix v (fun n ↦ w n ω) i n * a n ω) =
      ∑ n : Fin N, kernelMatrix (fun _ : Fin 1 ↦ v i) (fun n ↦ w n ω) 0 n * a n ω :=
    Finset.sum_congr rfl fun n _ ↦ by simp only [kernelMatrix_apply]
  rw [hmat]
  linarith

/-- High-probability uniform convergence of the cross-correlation vector to `μa / (2π)` over all
unit compressed weight families (`C = 220`, `sSup` form). -/
theorem crossCorrelationVec_approx_sSup_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ}
    (ht : 0 ≤ t) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    (M : ℕ) (i : Fin M) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
            |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i - μa / (2 * Real.pi)|) ''
          {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
        approxError 220 N d A σW t} := by
  refine (crossCorrelationVec_approx_prob_ge hd hN ht hw ha M i).trans
    (measureReal_mono fun ω hω ↦ ?_)
  exact (sSup_abs_crossCorrelationVec_sub_le_iff hd μa (fun n ↦ a n ω)
    (fun n ↦ hw.norm_eq_one n ω) i _).mpr hω

/-- Simultaneous high-probability uniform convergence of both `crossCorrelationVec` and
`|populationLoss - limitLoss|` on the same event (`C = 220`, universal-unit-family form). -/
theorem limitLoss_convergence_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    {M : ℕ} (b : Fin M → ℝ) (hb : ∀ m, |b m| ≤ B) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω |
        (∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) → ∀ i : Fin M,
          |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i - μa / (2 * Real.pi)| ≤
            approxError 220 N d A σW t) ∧
        (∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
          |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
              limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v| ≤
            B * (M : ℝ) * approxError 220 N d A σW t)} := by
  have herr_nn := approxError_nonneg (by norm_num : (0 : ℝ) ≤ 220) N d
    ha.A_nonneg hw.sigmaW_nonneg ht
  refine (single_sphere_approx_prob_ge hd hN ht hw ha).trans (measureReal_mono fun ω hω ↦ ?_)
  have hs_half (v : Fin M → EuclideanSpace ℝ (Fin d)) (hv : ∀ m, ‖v m‖ = 1) (m : Fin M) :
      |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) m - μa / (2 * Real.pi)| ≤
        1 / 2 * approxError 220 N d A σW t := by
    have hm := hω (v m) (hv m)
    rw [crossCorrelationVec_apply_eq_sum]
    have hmat : (∑ n : Fin N, kernelMatrix v (fun n ↦ w n ω) m n * a n ω) =
        ∑ n : Fin N, kernelMatrix (fun _ : Fin 1 ↦ v m) (fun n ↦ w n ω) 0 n * a n ω :=
      Finset.sum_congr rfl fun n _ ↦ by simp only [kernelMatrix_apply]
    rwa [hmat]
  refine ⟨fun v hv i ↦ by linarith [hs_half v hv i], fun v hv ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [populationLoss_sub_limitLoss_eq]
    simp
  · have hM_ge_one : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hloss := abs_populationLoss_sub_limitLoss_le hB (by positivity)
      (fun n ↦ a n ω) (fun n ↦ w n ω) b hb v (hs_half v hv)
    calc |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
            limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v|
        ≤ 2 * B * (1 / 2 * approxError 220 N d A σW t) := hloss
      _ = B * 1 * approxError 220 N d A σW t := by ring
      _ ≤ B * (M : ℝ) * approxError 220 N d A σW t := by
          gcongr

/-- High-probability uniform convergence of `populationLoss` to `limitLoss` over all unit
compressed weight families (`C = 220`, universal-unit-family form). -/
theorem populationLoss_sub_limitLoss_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    {M : ℕ} (b : Fin M → ℝ) (hb : ∀ m, |b m| ≤ B) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
        |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
            limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v| ≤
          B * (M : ℝ) * approxError 220 N d A σW t} :=
  (limitLoss_convergence_prob_ge hd hN ht hB hw ha b hb).trans
    (measureReal_mono fun _ hω ↦ hω.2)

/-- High-probability uniform convergence of `populationLoss` to `limitLoss` over all unit
compressed weight families (`C = 220`, `sSup` form). -/
theorem populationLoss_sub_limitLoss_sSup_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    {M : ℕ} (b : Fin M → ℝ) (hb : ∀ m, |b m| ≤ B) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω | sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
            |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
              limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v|) ''
          {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
        B * (M : ℝ) * approxError 220 N d A σW t} := by
  refine (populationLoss_sub_limitLoss_prob_ge hd hN ht hB hw ha b hb).trans
    (measureReal_mono fun ω hω ↦ ?_)
  exact (sSup_abs_populationLoss_sub_limitLoss_le_iff hd μa (fun n ↦ a n ω)
    (fun n ↦ hw.norm_eq_one n ω) b _).mpr hω

/-- Simultaneous high-probability uniform convergence of both `crossCorrelationVec` and
`|populationLoss - limitLoss|` on the same event (`C = 220`, `sSup` form). -/
theorem limitLoss_convergence_sSup_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a)
    {M : ℕ} (b : Fin M → ℝ) (hb : ∀ m, |b m| ≤ B) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω |
        (∀ i : Fin M,
          sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
                |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i -
                  μa / (2 * Real.pi)|) ''
              {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
            approxError 220 N d A σW t) ∧
        sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
              |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
                limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v|) ''
            {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
          B * (M : ℝ) * approxError 220 N d A σW t} := by
  refine (limitLoss_convergence_prob_ge hd hN ht hB hw ha b hb).trans
    (measureReal_mono fun ω hω ↦ ⟨fun i ↦ ?_, ?_⟩)
  · exact (sSup_abs_crossCorrelationVec_sub_le_iff hd μa (fun n ↦ a n ω)
      (fun n ↦ hw.norm_eq_one n ω) i _).mpr fun v hv ↦ hω.1 v hv i
  · exact (sSup_abs_populationLoss_sub_limitLoss_le_iff hd μa (fun n ↦ a n ω)
      (fun n ↦ hw.norm_eq_one n ω) b _).mpr hω.2

/-- Universal-constant existential form of high-probability convergence to the limit loss
(universal-unit-family form). -/
theorem exists_limitLoss_convergence_prob_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ}, 0 ≤ t →
          ∀ {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
            IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
            (∀ (M : ℕ) (i : Fin M),
              1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
                P.real {ω | ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
                  |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i -
                      μa / (2 * Real.pi)| ≤ approxError C N d A σW t}) ∧
            (∀ {M : ℕ} {B : ℝ}, 0 ≤ B → ∀ (b : Fin M → ℝ), (∀ m, |b m| ≤ B) →
              1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
                P.real {ω |
                  (∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) → ∀ i : Fin M,
                    |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i -
                        μa / (2 * Real.pi)| ≤ approxError C N d A σW t) ∧
                  (∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
                    |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
                        limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v| ≤
                      B * (M : ℝ) * approxError C N d A σW t)}) := by
  refine ⟨220, by norm_num, ?_⟩
  intro Ω _ d N hd hN P _ σW A μa t ht w a hw ha
  exact ⟨fun M i ↦ crossCorrelationVec_approx_prob_ge hd hN ht hw ha M i,
    fun hB b hb ↦ limitLoss_convergence_prob_ge hd hN ht hB hw ha b hb⟩

/-- Universal-constant existential form of high-probability convergence to the limit loss
(`sSup` over unit compressed weight families form). -/
theorem exists_limitLoss_convergence_sSup_prob_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t : ℝ}, 0 ≤ t →
          ∀ {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
            IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
            (∀ (M : ℕ) (i : Fin M),
              1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
                P.real {ω | sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
                      |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i -
                        μa / (2 * Real.pi)|) ''
                    {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
                  approxError C N d A σW t}) ∧
            (∀ {M : ℕ} {B : ℝ}, 0 ≤ B → ∀ (b : Fin M → ℝ), (∀ m, |b m| ≤ B) →
              1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
                P.real {ω |
                  (∀ i : Fin M,
                    sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
                          |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i -
                            μa / (2 * Real.pi)|) ''
                        {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
                      approxError C N d A σW t) ∧
                  sSup ((fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
                        |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
                          limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v|) ''
                      {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1}) ≤
                    B * (M : ℝ) * approxError C N d A σW t}) := by
  refine ⟨220, by norm_num, ?_⟩
  intro Ω _ d N hd hN P _ σW A μa t ht w a hw ha
  exact ⟨fun M i ↦ crossCorrelationVec_approx_sSup_prob_ge hd hN ht hw ha M i,
    fun hB b hb ↦ limitLoss_convergence_sSup_prob_ge hd hN ht hB hw ha b hb⟩

/-- Simultaneous high-probability uniform convergence of `crossCorrelationVec` and
`|populationLoss - limitLoss|` uniformly over both bounded scalings `b` and unit compressed
weight families `v` (`C = 220`). -/
theorem limitLoss_convergence_uniform_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) (M : ℕ) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω |
        (∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) → ∀ i : Fin M,
          |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i - μa / (2 * Real.pi)| ≤
            approxError 220 N d A σW t) ∧
        (∀ b : Fin M → ℝ, (∀ m, |b m| ≤ B) →
          ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
            |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
                limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v| ≤
              B * (M : ℝ) * approxError 220 N d A σW t)} := by
  have herr_nn := approxError_nonneg (by norm_num : (0 : ℝ) ≤ 220) N d
    ha.A_nonneg hw.sigmaW_nonneg ht
  refine (single_sphere_approx_prob_ge hd hN ht hw ha).trans (measureReal_mono fun ω hω ↦ ?_)
  have hs_half (v : Fin M → EuclideanSpace ℝ (Fin d)) (hv : ∀ m, ‖v m‖ = 1) (m : Fin M) :
      |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) m - μa / (2 * Real.pi)| ≤
        1 / 2 * approxError 220 N d A σW t := by
    have hm := hω (v m) (hv m)
    rw [crossCorrelationVec_apply_eq_sum]
    have hmat : (∑ n : Fin N, kernelMatrix v (fun n ↦ w n ω) m n * a n ω) =
        ∑ n : Fin N, kernelMatrix (fun _ : Fin 1 ↦ v m) (fun n ↦ w n ω) 0 n * a n ω :=
      Finset.sum_congr rfl fun n _ ↦ by simp only [kernelMatrix_apply]
    rwa [hmat]
  refine ⟨fun v hv i ↦ by linarith [hs_half v hv i], fun b hb v hv ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [populationLoss_sub_limitLoss_eq]
    simp
  · have hM_ge_one : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hloss := abs_populationLoss_sub_limitLoss_le hB (by positivity)
      (fun n ↦ a n ω) (fun n ↦ w n ω) b hb v (hs_half v hv)
    calc |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
            limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v|
        ≤ 2 * B * (1 / 2 * approxError 220 N d A σW t) := hloss
      _ = B * 1 * approxError 220 N d A σW t := by ring
      _ ≤ B * (M : ℝ) * approxError 220 N d A σW t := by
          gcongr

/-- Universal-constant existential form of high-probability convergence to the limit loss
uniformly over both bounded scalings `b` and unit compressed weight families `v`. -/
theorem exists_limitLoss_convergence_uniform_prob_ge :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}, 0 < d → 0 < N →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}, 0 ≤ t → 0 ≤ B →
          ∀ {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ},
            IsSubgaussianUnitWeights P σW w → IsBoundedTargetCoeffs P A μa w a →
            ∀ (M : ℕ),
              1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
                P.real {ω |
                  (∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) → ∀ i : Fin M,
                    |crossCorrelationVec (fun n ↦ a n ω) v (fun n ↦ w n ω) i -
                        μa / (2 * Real.pi)| ≤ approxError C N d A σW t) ∧
                  (∀ b : Fin M → ℝ, (∀ m, |b m| ≤ B) →
                    ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
                      |populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b v -
                          limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b v| ≤
                        B * (M : ℝ) * approxError C N d A σW t)} := by
  refine ⟨220, by norm_num, ?_⟩
  intro Ω _ d N hd hN P _ σW A μa t B ht hB w a hw ha M
  exact limitLoss_convergence_uniform_prob_ge hd hN ht hB hw ha M

/-- Deterministic optimization-gap bound: uniform `δ`-approximation between `populationLoss`
and `limitLoss` over bounded scalings and unit compressed weights implies that any feasible
pair with smaller `limitLoss` has `populationLoss` larger by at most `2 * δ`. -/
theorem populationLoss_opt_gap_of_limitLoss_le {d N M : ℕ} {μa B δ : ℝ}
    {a : Fin N → ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d)}
    (hunif : ∀ b : Fin M → ℝ, (∀ m, |b m| ≤ B) →
      ∀ v : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v m‖ = 1) →
        |populationLoss a w b v - limitLoss μa a w b v| ≤ δ)
    {b₁ b₂ : Fin M → ℝ} {v₁ v₂ : Fin M → EuclideanSpace ℝ (Fin d)}
    (hb₁ : ∀ m, |b₁ m| ≤ B) (hv₁ : ∀ m, ‖v₁ m‖ = 1)
    (hb₂ : ∀ m, |b₂ m| ≤ B) (hv₂ : ∀ m, ‖v₂ m‖ = 1)
    (hle : limitLoss μa a w b₁ v₁ ≤ limitLoss μa a w b₂ v₂) :
    populationLoss a w b₁ v₁ ≤ populationLoss a w b₂ v₂ + 2 * δ := by
  have h₁ := (abs_sub_le_iff.mp (hunif b₁ hb₁ v₁ hv₁)).1
  have h₂ := (abs_sub_le_iff.mp (hunif b₂ hb₂ v₂ hv₂)).2
  linarith

/-- High-probability optimization-gap consequence of uniform convergence to `limitLoss`:
optimizing `limitLoss` over bounded scalings and unit compressed weights incurs at most
`2 * (B * M * approxError 220 N d A σW t)` additive suboptimality for `populationLoss`. -/
theorem populationLoss_opt_gap_prob_ge {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) {P : Measure Ω} [IsProbabilityMeasure P] {σW A μa t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) {w : Fin N → Ω → EuclideanSpace ℝ (Fin d)} {a : Fin N → Ω → ℝ}
    (hw : IsSubgaussianUnitWeights P σW w) (ha : IsBoundedTargetCoeffs P A μa w a) (M : ℕ) :
    1 - 4 * Real.exp (-t ^ 2 / 16) - 2 * Real.exp (-(d : ℝ)) ≤
      P.real {ω |
        ∀ b₁ : Fin M → ℝ, (∀ m, |b₁ m| ≤ B) →
          ∀ v₁ : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v₁ m‖ = 1) →
            ∀ b₂ : Fin M → ℝ, (∀ m, |b₂ m| ≤ B) →
              ∀ v₂ : Fin M → EuclideanSpace ℝ (Fin d), (∀ m, ‖v₂ m‖ = 1) →
                limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b₁ v₁ ≤
                    limitLoss μa (fun n ↦ a n ω) (fun n ↦ w n ω) b₂ v₂ →
                  populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b₁ v₁ ≤
                    populationLoss (fun n ↦ a n ω) (fun n ↦ w n ω) b₂ v₂ +
                      2 * (B * (M : ℝ) * approxError 220 N d A σW t)} :=
  (limitLoss_convergence_uniform_prob_ge hd hN ht hB hw ha M).trans
    (measureReal_mono fun _ hω _ hb₁ _ hv₁ _ hb₂ _ hv₂ hle ↦
      populationLoss_opt_gap_of_limitLoss_le hω.2 hb₁ hv₁ hb₂ hv₂ hle)

end ConvergenceToLimitLoss

/-! ### Unconditional Range Membership of `1` and Limit Loss Minimization -/

section LimitLossMinimization

private lemma integral_mul_exp_neg_half_sq_Ioi :
    ∫ r : ℝ in Set.Ioi 0, r * Real.exp (-(r ^ 2) / 2) = 1 := by
  rw [← RCLike.ofReal_inj (K := ℂ), ← integral_ofReal, ← RCLike.algebraMap_eq_ofReal,
    Complex.coe_algebraMap]
  convert integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num) using 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    push_cast
    congr 2
    ring
  · norm_num

/-- Standard Gaussian half-normal expectation of a unit-direction ReLU unit: for `‖u‖ = 1`,
`∫ x, Real.relu ⟪u, x⟫_ℝ ∂stdGaussian E = (√(2π))⁻¹`. -/
theorem integral_relu_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : ‖u‖ = 1) :
    ∫ x : E, Real.relu ⟪u, x⟫_ℝ ∂stdGaussian E = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hmap : (stdGaussian E).map (innerSL ℝ u) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hu, one_pow, Real.toNNReal_one]
  have hpush : ∫ x : E, Real.relu ⟪u, x⟫_ℝ ∂stdGaussian E =
      ∫ t : ℝ, Real.relu t ∂(stdGaussian E).map (innerSL ℝ u) := by
    simpa only [innerSL_apply_apply] using
      (integral_map (innerSL ℝ u).continuous.measurable.aemeasurable
        Real.continuous_relu.aestronglyMeasurable).symm
  rw [hpush, hmap, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hint_prod : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * Real.relu t) := by
    have hdom : Integrable (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
        |t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)|) :=
      (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).norm.const_mul _
    refine hdom.mono' ((measurable_gaussianPDFReal 0 1).mul
      Real.continuous_relu.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.relu_nonneg t), show -(t ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.relu_le_abs t) (Real.exp_pos _).le
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_prod]
  have hneg : ∫ t : ℝ in (Set.Ioi 0)ᶜ, gaussianPDFReal 0 1 t * Real.relu t = 0 := by
    rw [Set.compl_Ioi]
    have hzero : Set.EqOn (fun t : ℝ ↦ gaussianPDFReal 0 1 t * Real.relu t)
        (fun _ ↦ 0) (Set.Iic 0) :=
      fun t ht ↦ by simp [Real.relu_of_nonpos ht]
    rw [setIntegral_congr_fun measurableSet_Iic hzero, integral_zero]
  have hpos : ∫ t : ℝ in Set.Ioi 0, gaussianPDFReal 0 1 t * Real.relu t =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ gaussianPDFReal 0 1 t * Real.relu t)
        (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2) / 2))) (Set.Ioi 0) :=
      fun t ht ↦ by
        dsimp only
        rw [gaussianPDFReal_def]
        dsimp only
        rw [Real.relu_of_nonneg ht.le]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_mul_exp_neg_half_sq_Ioi, mul_one]
  rw [hneg, add_zero, hpos]

/-- Unconditional orthogonality of the all-ones vector `1` to `ker (kernelMatrix v v)` for every
family of unit-norm compressed weights `v`. -/
theorem dotProduct_one_eq_zero_of_mulVec_eq_zero {d M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : ∀ m, ‖v m‖ = 1) (k : Fin M → ℝ)
    (hk : kernelMatrix v v *ᵥ k = 0) :
    k ⬝ᵥ (1 : Fin M → ℝ) = 0 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ m : Fin M, k m * Real.relu ⟪v m, x⟫_ℝ
  have hf_mem : MemLp f 2 μ :=
    memLp_finsetSum Finset.univ fun m _ ↦ (memLp_relu_inner_stdGaussian (v m)).const_mul (k m)
  have hf_sq_int : Integrable (fun x ↦ f x ^ 2) μ := hf_mem.integrable_sq
  have hsq_eq : ∫ x, f x ^ 2 ∂μ = k ⬝ᵥ kernelMatrix v v *ᵥ k := by
    have hint_ij (i j : Fin M) : Integrable
        (fun x ↦ (k i * k j) * (Real.relu ⟪v i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ)) μ :=
      (integrable_relu_inner_mul_relu_inner_stdGaussian (v i) (v j)).const_mul _
    have hpt : (fun x ↦ f x ^ 2) = fun x ↦
        ∑ i : Fin M, ∑ j : Fin M,
          (k i * k j) * (Real.relu ⟪v i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ) := by
      funext x
      dsimp only [f]
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    calc ∑ i : Fin M, ∫ x, ∑ j : Fin M,
            (k i * k j) * (Real.relu ⟪v i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ) ∂μ
        = ∑ i : Fin M, ∑ j : Fin M, (k i * k j) * kernelMatrix v v i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, kernelMatrix_apply]
      _ = k ⬝ᵥ kernelMatrix v v *ᵥ k := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero_sq : ∫ x, f x ^ 2 ∂μ = 0 := by rw [hsq_eq, hk, dotProduct_zero]
  have hae : f =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x))
      hf_sq_int).mp hzero_sq] with x hx
    exact sq_eq_zero_iff.mp hx
  have hint_zero : ∫ x, f x ∂μ = 0 := by rw [integral_congr_ae hae, integral_zero]
  have hint_eval : ∫ x, f x ∂μ = (Real.sqrt (2 * Real.pi))⁻¹ * (k ⬝ᵥ 1) := by
    dsimp only [f]
    rw [integral_finsetSum Finset.univ fun m _ ↦
      ((memLp_relu_inner_stdGaussian (v m)).integrable one_le_two).const_mul (k m)]
    calc ∑ m : Fin M, ∫ x, k m * Real.relu ⟪v m, x⟫_ℝ ∂μ
        = ∑ m : Fin M, k m * (Real.sqrt (2 * Real.pi))⁻¹ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_const_mul, integral_relu_inner_stdGaussian (hv m)]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (k ⬝ᵥ 1) := by
          simp only [dotProduct, Pi.one_apply, mul_one]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hint_eval] at hint_zero
  have hc_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  exact (mul_eq_zero.mp hint_zero).resolve_left hc_ne

/-- Unconditional membership of the all-ones vector `1` in the Euclidean range of `kernelMatrix v v`
for every family of unit-norm compressed weights `v`. -/
theorem mem_range_toEuclideanLin_one {d M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m, ‖v m‖ = 1) :
    WithLp.toLp 2 (1 : Fin M → ℝ) ∈ LinearMap.range (kernelMatrix v v).toEuclideanLin :=
  mem_range_toEuclideanLin_of_orth_ker v 1 (dotProduct_one_eq_zero_of_mulVec_eq_zero hv)

/-- Unconditional Moore–Penrose projection identity `G_{VV} (G_{VV}^+ 1) = 1` for every family of
unit-norm compressed weights `v`. -/
theorem kernelMatrix_mulVec_covariancePseudoInverse_one {d M : ℕ}
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : ∀ m, ‖v m‖ = 1) :
    kernelMatrix v v *ᵥ ((kernelMatrix v v).covariancePseudoInverse *ᵥ 1) = 1 :=
  kernelMatrix_mulVec_covariancePseudoInverse_of_orth_ker v 1
    (dotProduct_one_eq_zero_of_mulVec_eq_zero hv)

/-- First-order normal equation `G_{VV} (M⁻¹ b̃^*) = (μa / (2π)) • 1` for `optimalLimitScaling`. -/
theorem kernelMatrix_mulVec_inv_smul_optimalLimitScaling {d M : ℕ} (μa : ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : ∀ m, ‖v m‖ = 1) :
    kernelMatrix v v *ᵥ ((M : ℝ)⁻¹ • optimalLimitScaling μa v) =
      (μa / (2 * Real.pi)) • (1 : Fin M → ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Subsingleton.elim _ _
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [optimalLimitScaling_def, smul_smul,
      show (M : ℝ)⁻¹ * ((M : ℝ) * μa / (2 * Real.pi)) = μa / (2 * Real.pi) by
        field_simp [hM_ne],
      Matrix.mulVec_smul, kernelMatrix_mulVec_covariancePseudoInverse_one hv]

/-- Convexity of `limitLoss` as a function of the compressed output scaling coefficients `b`. -/
theorem convexOn_limitLoss {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun b : Fin M → ℝ ↦ limitLoss μa a w b v) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul, limitLoss_def]
  set G := kernelMatrix v v
  have hsymm : b₁ ⬝ᵥ G *ᵥ b₂ = b₂ ⬝ᵥ G *ᵥ b₁ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, kernelMatrix_transpose]
    exact dotProduct_comm _ _
  have hpsd : 0 ≤ (b₁ - b₂) ⬝ᵥ G *ᵥ (b₁ - b₂) := by
    simpa using (posSemidef_kernelMatrix v).dotProduct_mulVec_nonneg (b₁ - b₂)
  have hquad : (t₁ • b₁ + t₂ • b₂) ⬝ᵥ G *ᵥ (t₁ • b₁ + t₂ • b₂) ≤
      t₁ * (b₁ ⬝ᵥ G *ᵥ b₁) + t₂ * (b₂ ⬝ᵥ G *ᵥ b₂) := by
    have hdiff_exp : (b₁ - b₂) ⬝ᵥ G *ᵥ (b₁ - b₂) =
        b₁ ⬝ᵥ G *ᵥ b₁ - 2 * (b₁ ⬝ᵥ G *ᵥ b₂) + b₂ ⬝ᵥ G *ᵥ b₂ := by
      simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, hsymm]
      ring
    have hcomb_exp : (t₁ • b₁ + t₂ • b₂) ⬝ᵥ G *ᵥ (t₁ • b₁ + t₂ • b₂) =
        t₁ ^ 2 * (b₁ ⬝ᵥ G *ᵥ b₁) + 2 * t₁ * t₂ * (b₁ ⬝ᵥ G *ᵥ b₂) +
          t₂ ^ 2 * (b₂ ⬝ᵥ G *ᵥ b₂) := by
      simp only [add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, smul_eq_mul, hsymm]
      ring
    have hident : t₁ * (b₁ ⬝ᵥ G *ᵥ b₁) + t₂ * (b₂ ⬝ᵥ G *ᵥ b₂) -
        (t₁ • b₁ + t₂ • b₂) ⬝ᵥ G *ᵥ (t₁ • b₁ + t₂ • b₂) =
        t₁ * t₂ * ((b₁ - b₂) ⬝ᵥ G *ᵥ (b₁ - b₂)) := by
      rw [hcomb_exp, hdiff_exp]
      have ht1_eq : t₁ ^ 2 = t₁ * (1 - t₂) := by linear_combination t₁ * hsum
      have ht2_eq : t₂ ^ 2 = t₂ * (1 - t₁) := by linear_combination t₂ * hsum
      rw [ht1_eq, ht2_eq]
      ring
    linarith [mul_nonneg (mul_nonneg ht₁ ht₂) hpsd]
  have hlin_b : (t₁ • b₁ + t₂ • b₂) ⬝ᵥ (1 : Fin M → ℝ) = t₁ * (b₁ ⬝ᵥ 1) + t₂ * (b₂ ⬝ᵥ 1) := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hconst_split : (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) =
      (t₁ + t₂) * ((N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a)) := by
    rw [hsum, one_mul]
  rw [hlin_b]
  have hquad_scaled := mul_le_mul_of_nonneg_left hquad (sq_nonneg (M : ℝ)⁻¹)
  linarith [hconst_split]

/-- Exact quadratic excess identity for `limitLoss` around `optimalLimitScaling` for any unit
compressed weight family `v`. -/
theorem limitLoss_sub_optimalLimitScaling {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : ∀ m, ‖v m‖ = 1) :
    limitLoss μa a w b v =
      limitLoss μa a w (optimalLimitScaling μa v) v +
        (M : ℝ)⁻¹ ^ 2 *
          ((b - optimalLimitScaling μa v) ⬝ᵥ
            kernelMatrix v v *ᵥ (b - optimalLimitScaling μa v)) := by
  set bStar : Fin M → ℝ := optimalLimitScaling μa v
  set δ : Fin M → ℝ := b - bStar
  have hb : b = bStar + δ := by simp [δ]
  have hsymm : bStar ⬝ᵥ kernelMatrix v v *ᵥ δ = δ ⬝ᵥ kernelMatrix v v *ᵥ bStar := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, kernelMatrix_transpose]
    exact dotProduct_comm _ _
  have hnormal : (M : ℝ)⁻¹ * (δ ⬝ᵥ kernelMatrix v v *ᵥ bStar) =
      (μa / (2 * Real.pi)) * (δ ⬝ᵥ 1) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul,
      kernelMatrix_mulVec_inv_smul_optimalLimitScaling μa hv, dotProduct_smul, smul_eq_mul]
  rw [limitLoss_def μa a w b v, limitLoss_def μa a w bStar v, hb]
  simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsymm]
  linear_combination 2 / (M : ℝ) * hnormal

/-- Global optimality of `optimalLimitScaling` for `limitLoss` over all scaling vectors `b` when
`v` consists of unit vectors. -/
theorem limitLoss_optimalLimitScaling_le {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : ∀ m, ‖v m‖ = 1) :
    limitLoss μa a w (optimalLimitScaling μa v) v ≤ limitLoss μa a w b v := by
  rw [limitLoss_sub_optimalLimitScaling μa a w b hv]
  have hpsd : 0 ≤ (b - optimalLimitScaling μa v) ⬝ᵥ
      kernelMatrix v v *ᵥ (b - optimalLimitScaling μa v) := by
    simpa using (posSemidef_kernelMatrix v).dotProduct_mulVec_nonneg (b - optimalLimitScaling μa v)
  linarith [mul_nonneg (sq_nonneg (M : ℝ)⁻¹) hpsd]

/-- `optimalLimitScaling` is a global minimizer of `limitLoss` on `Set.univ` for any unit
compressed weight family `v`. -/
theorem isMinOn_limitLoss_optimalLimitScaling {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m, ‖v m‖ = 1) :
    IsMinOn (fun b : Fin M → ℝ ↦ limitLoss μa a w b v) Set.univ (optimalLimitScaling μa v) :=
  fun b _ ↦ limitLoss_optimalLimitScaling_le μa a w b hv

/-- Exact characterization of all global minimizers of `limitLoss` in `b` for any unit compressed
weight family `v`. -/
theorem limitLoss_eq_optimalLimitScaling_iff {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    {v : Fin M → EuclideanSpace ℝ (Fin d)} (hv : ∀ m, ‖v m‖ = 1) :
    limitLoss μa a w b v = limitLoss μa a w (optimalLimitScaling μa v) v ↔
      kernelMatrix v v *ᵥ ((M : ℝ)⁻¹ • b) = (μa / (2 * Real.pi)) • (1 : Fin M → ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ?_⟩
    rw [Subsingleton.elim b (optimalLimitScaling μa v)]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hinv_ne : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero hM_ne
    rw [limitLoss_sub_optimalLimitScaling μa a w b hv, add_eq_left,
      mul_eq_zero_iff_left (pow_ne_zero 2 hinv_ne)]
    have hzero_iff : (b - optimalLimitScaling μa v) ⬝ᵥ
          kernelMatrix v v *ᵥ (b - optimalLimitScaling μa v) = 0 ↔
        kernelMatrix v v *ᵥ (b - optimalLimitScaling μa v) = 0 := by
      simpa using (posSemidef_kernelMatrix v).dotProduct_mulVec_zero_iff
        (x := b - optimalLimitScaling μa v)
    rw [hzero_iff, Matrix.mulVec_sub, sub_eq_zero,
      ← kernelMatrix_mulVec_inv_smul_optimalLimitScaling μa hv, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      simpa [smul_smul, mul_inv_cancel₀ hM_ne] using congrArg ((M : ℝ) • ·) h⟩

/-- Closed-form expression for `limitLoss` evaluated at `optimalLimitScaling` in terms of the
target-independent `limitObjective` for any unit compressed weight family `v`. -/
theorem limitLoss_optimalLimitScaling_eq {d N M : ℕ} (μa : ℝ) (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) {v : Fin M → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ m, ‖v m‖ = 1) :
    limitLoss μa a w (optimalLimitScaling μa v) v =
      (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) -
        μa ^ 2 / (4 * Real.pi ^ 2) * limitObjective v := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [limitLoss_def, limitObjective_def]
    simp [dotProduct]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    set G := kernelMatrix v v
    have hpinv_dot : (G.covariancePseudoInverse *ᵥ 1) ⬝ᵥ 1 = limitObjective v := by
      rw [limitObjective_def]
      exact dotProduct_comm _ _
    have hG1 : G *ᵥ (G.covariancePseudoInverse *ᵥ 1) = 1 :=
      kernelMatrix_mulVec_covariancePseudoInverse_one hv
    have hlin : optimalLimitScaling μa v ⬝ᵥ 1 =
        ((M : ℝ) * μa / (2 * Real.pi)) * limitObjective v := by
      rw [optimalLimitScaling_def, smul_dotProduct, smul_eq_mul, hpinv_dot]
    have hquad : optimalLimitScaling μa v ⬝ᵥ G *ᵥ optimalLimitScaling μa v =
        ((M : ℝ) * μa / (2 * Real.pi)) ^ 2 * limitObjective v := by
      rw [optimalLimitScaling_def, Matrix.mulVec_smul, hG1, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hpinv_dot, sq, mul_assoc]
    rw [limitLoss_def, hlin, hquad]
    field_simp [hM_ne, hpi_ne]
    ring

/-- Order-reversing equivalence between minimizing the optimal `limitLoss` and maximizing
`limitObjective` across unit-norm compressed weight families whenever `μa ≠ 0`. -/
theorem limitLoss_optimalLimitScaling_le_iff_limitObjective_ge {d N M : ℕ} {μa : ℝ}
    (hμa : μa ≠ 0) (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    {v₁ v₂ : Fin M → EuclideanSpace ℝ (Fin d)} (hv₁ : ∀ m, ‖v₁ m‖ = 1)
    (hv₂ : ∀ m, ‖v₂ m‖ = 1) :
    limitLoss μa a w (optimalLimitScaling μa v₁) v₁ ≤
        limitLoss μa a w (optimalLimitScaling μa v₂) v₂ ↔
      limitObjective v₂ ≤ limitObjective v₁ := by
  rw [limitLoss_optimalLimitScaling_eq μa a w hv₁, limitLoss_optimalLimitScaling_eq μa a w hv₂]
  have hpos : 0 < μa ^ 2 / (4 * Real.pi ^ 2) :=
    div_pos (sq_pos_of_ne_zero hμa) (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
  constructor <;> intro h
  · exact le_of_mul_le_mul_left (by linarith) hpos
  · linarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- Minimizing the optimal `limitLoss` over unit-norm compressed weight families is equivalent to
maximizing the target-independent `limitObjective` whenever `μa ≠ 0`. -/
theorem isMinOn_limitLoss_optimalLimitScaling_iff_isMaxOn_limitObjective {d N M : ℕ} {μa : ℝ}
    (hμa : μa ≠ 0) (a : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    {v₀ : Fin M → EuclideanSpace ℝ (Fin d)} (hv₀ : ∀ m, ‖v₀ m‖ = 1) :
    IsMinOn (fun v : Fin M → EuclideanSpace ℝ (Fin d) ↦
        limitLoss μa a w (optimalLimitScaling μa v) v)
      {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1} v₀ ↔
    IsMaxOn limitObjective {v : Fin M → EuclideanSpace ℝ (Fin d) | ∀ m, ‖v m‖ = 1} v₀ := by
  constructor
  · intro hmin v hv
    exact (limitLoss_optimalLimitScaling_le_iff_limitObjective_ge hμa a w hv₀ hv).mp (hmin hv)
  · intro hmax v hv
    exact (limitLoss_optimalLimitScaling_le_iff_limitObjective_ge hμa a w hv₀ hv).mpr (hmax hv)

end LimitLossMinimization

end Papers.arxiv_2205_08199

end
